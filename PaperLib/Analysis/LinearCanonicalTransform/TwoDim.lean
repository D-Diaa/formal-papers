/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.Offset
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Fourier.Inversion

/-!
# Two-Dimensional Complex Linear Canonical Transform

This module develops the two-dimensional separable complex Linear Canonical Transform (LCT)
parameterized by canonical matrices `A₁ A₂ : SL(2, ℝ)` on `ℝ × ℝ`, Schwartz space `𝓢(ℝ × ℝ, ℂ)`,
and `Lp ℂ 2 (volume : Measure (ℝ × ℝ))`.

For nondegenerate parameters `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`, the transform is the integral operator
`lct2D A₁ A₂ f (u, v) = ∫ (x, y) : ℝ × ℝ, f (x, y) * lctKernel1D A₁ x u * lctKernel1D A₂ y v`.
Factorizing through `WithLp 2 (ℝ × ℝ)` and the 2D unitary angular Fourier transform yields the
unitary `L²` extension `lct2DLIE`, `L¹ ∩ L²` agreement, Plancherel and Parseval identities,
almost-everywhere and continuous `L¹` inversion, and the Schwartz-space automorphism
`lct2DSchwartzEquiv`.

## Main declarations

* `MeasureTheory.lctDegenerateFactor`, `MeasureTheory.lct2D`: pointwise 2D complex LCT on
  `ℝ × ℝ → ℂ` covering all four `(A₁ 0 1 = 0, A₂ 0 1 = 0)` parameter branches.
* `MeasureTheory.lct2D_apply_of_ne_zero`, `MeasureTheory.lct2D_eq_iterated`,
  `MeasureTheory.integrable_lct2DIntegrand`, `MeasureTheory.norm_lct2D_le`,
  `MeasureTheory.continuous_lct2D`: nondegenerate integral formula, Fubini reduction to `olct1D`,
  uniform `L¹ → L^∞` bound, and continuity.
* `MeasureTheory.lct2DSchwartzEquiv`, `MeasureTheory.lct2DSchwartz`: continuous `ℂ`-linear
  automorphism on `𝓢(ℝ × ℝ, ℂ)` when `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`.
* `MeasureTheory.lct2DLIE`, `MeasureTheory.coeFn_lct2DLIE_toLp`, `MeasureTheory.memLp_lct2D_two`,
  `MeasureTheory.eLpNorm_lct2D_two`, `MeasureTheory.integral_star_mul_lct2D`: unitary `L²`
  equivalence, `L¹ ∩ L²` compatibility, Plancherel isometry, and Parseval identity.
* `MeasureTheory.lct2D_inv_ae`, `MeasureTheory.lct2D_inv_of_continuous`,
  `MeasureTheory.lct2DSchwartz_inv_comp_of_ne_zero`,
  `MeasureTheory.lct2DSchwartzEquiv_symm_apply_of_ne_zero`,
  `MeasureTheory.lct2DLIE_symm_eq_inv_of_ne_zero`: `L¹`, Schwartz, and `L²` inversion.
* `MeasureTheory.lct2DSchwartz_fourier_eq`, `MeasureTheory.exists_fourier2D_canonical_matrices`,
  `MeasureTheory.exists_nonzero_lct2D_inv`: 2D Fourier specialization and non-vacuity witnesses.
-/

public section

noncomputable section

open Filter Matrix SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups NNReal Real Topology

namespace MeasureTheory

namespace LCT2D

private lemma integrable_one_add_norm_sq_prod :
    Integrable (fun z : ℝ × ℝ ↦ (1 + ‖z‖) ^ (-(4 : ℝ))) (volume : Measure (ℝ × ℝ)) := by
  have h1 : Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-(2 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num)
  have hp : Integrable (fun z : ℝ × ℝ ↦ (1 + ‖z.1‖) ^ (-(2 : ℝ)) * (1 + ‖z.2‖) ^ (-(2 : ℝ)))
      volume := by rw [Measure.volume_eq_prod]; exact h1.mul_prod h1
  have hcont : Continuous (fun z : ℝ × ℝ ↦ (1 + ‖z‖) ^ (-(4 : ℝ))) :=
    (continuous_const.add continuous_norm).rpow continuous_const fun z ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne'
  refine hp.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hp1 : 0 < 1 + ‖z.1‖ := by positivity
  have hp2 : 0 < 1 + ‖z.2‖ := by positivity
  have hpz : 0 < 1 + ‖z‖ := by positivity
  have hle : (1 + ‖z.1‖) * (1 + ‖z.2‖) ≤ (1 + ‖z‖) ^ 2 := by
    calc (1 + ‖z.1‖) * (1 + ‖z.2‖) ≤ (1 + ‖z‖) * (1 + ‖z‖) :=
          mul_le_mul (add_le_add_right (norm_fst_le z) 1) (add_le_add_right (norm_snd_le z) 1)
            hp2.le hpz.le
      _ = (1 + ‖z‖) ^ 2 := (sq _).symm
  have hpow2 : (1 + ‖z‖) ^ (4 : ℝ) = ((1 + ‖z‖) ^ (2 : ℝ)) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hpz.le]; norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpz.le _), Real.rpow_neg hpz.le, Real.rpow_neg hp1.le,
    Real.rpow_neg hp2.le, ← mul_inv, ← Real.mul_rpow hp1.le hp2.le, hpow2, Real.rpow_two (1 + ‖z‖)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hp1 hp2) 2)
    (Real.rpow_le_rpow (mul_pos hp1 hp2).le hle (by norm_num))

scoped instance instHasTemperateGrowthProdReal :
    (volume : Measure (ℝ × ℝ)).HasTemperateGrowth :=
  ⟨⟨4, integrable_one_add_norm_sq_prod⟩⟩

end LCT2D

open scoped LCT2D

/-! ### Private helpers and 2D `WithLp` bridge -/

section Helpers

private lemma sl2_inv_zero_zero (A : SL(2, ℝ)) : (A⁻¹ : SL(2, ℝ)) 0 0 = A 1 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_zero_one (A : SL(2, ℝ)) : (A⁻¹ : SL(2, ℝ)) 0 1 = -A 0 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_one_one (A : SL(2, ℝ)) : (A⁻¹ : SL(2, ℝ)) 1 1 = A 0 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma finrank_withLp_prod_real : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma two_pi_rpow_neg_two : (2 * π) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * π)⁻¹ := by
  rw [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

private lemma integral_withLp_prod_real {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ × ℝ → G) :
    ∫ p : WithLp 2 (ℝ × ℝ), g (WithLp.ofLp p) = ∫ p : ℝ × ℝ, g p :=
  (WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).integral_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.measurableEmbedding g

private lemma lp2_eq_of_schwartz2D
    {T₁ T₂ : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ φ : 𝓢(ℝ × ℝ, ℂ), T₁ (φ.toLp 2) = T₂ (φ.toLp 2))
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : T₁ f = T₂ f :=
  (SchwartzMap.denseRange_toLpCLM (E := ℝ × ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) heq

private lemma lctKernel1D_eq_olctKernel1D (A : SL(2, ℝ)) (x u : ℝ) :
    lctKernel1D A x u = olctKernel1D A 0 0 x u := by
  rw [olctKernel1D_apply, sub_zero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul]

private lemma norm_lctKernel1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    ‖lctKernel1D A x u‖ = (Real.sqrt (2 * π * |A 0 1|))⁻¹ := by
  rw [lctKernel1D_eq_olctKernel1D, norm_olctKernel1D hb]

private lemma star_lctKernel1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    star (lctKernel1D A x u) = lctKernel1D A⁻¹ u x := by
  have h := olctKernel1D_inv hb 0 0 x u
  have hp : offsetInvP A 0 0 = 0 := by simp [offsetInvP_def]
  have hq : offsetInvQ A 0 0 = 0 := by simp [offsetInvQ_def]
  have hph : offsetInvPhase A 0 0 = 0 := by simp [offsetInvPhase_def]
  rw [hp, hq, hph, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at h
  rw [lctKernel1D_eq_olctKernel1D, lctKernel1D_eq_olctKernel1D, h]

private lemma star_lctKernel1D_conj {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    star (lctKernel1D A x u) = lctKernel1D (offsetConj A) x u := by
  rw [lctKernel1D_eq_olctKernel1D, lctKernel1D_eq_olctKernel1D, star_olctKernel1D hb, neg_zero]

@[fun_prop]
private lemma continuous_lctKernel1D_fst (A : SL(2, ℝ)) (u : ℝ) :
    Continuous (fun x : ℝ ↦ lctKernel1D A x u) := by
  simp only [lctKernel1D_eq_olctKernel1D]
  exact continuous_olctKernel1D_fst A 0 0 u

@[fun_prop]
private lemma continuous_lctKernel1D_snd (A : SL(2, ℝ)) (x : ℝ) :
    Continuous (fun u : ℝ ↦ lctKernel1D A x u) := by
  simp only [lctKernel1D_eq_olctKernel1D]
  exact continuous_olctKernel1D_snd A 0 0 x

private lemma lctKernel1D_mul_eq {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (p w : ℝ × ℝ) :
    lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2 =
      lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1) *
        (((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        ((2 * π : ℝ) : ℂ)⁻¹ *
        Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((p.1 * (w.1 / A₁ 0 1) + p.2 * (w.2 / A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) := by
  rw [lctKernel1D_def, lctKernel1D_def, lctNormConst_eq hb₁, lctNormConst_eq hb₂]
  have hsqrt : ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ =
      ((2 * π : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt Real.two_pi_pos.le]
  have he (x y : ℝ) : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hen (x y : ℝ) : Complex.exp (-((x : ℂ) * Complex.I)) *
      Complex.exp (-((y : ℂ) * Complex.I)) =
      Complex.exp (-(((x + y : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = (lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1)) *
        (((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹) *
        (Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (-(((w.1 * p.1 / A₁ 0 1 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(((w.2 * p.2 / A₂ 0 1 : ℝ) : ℂ) * Complex.I))) *
        (Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) := by ring
    _ = _ := by
      rw [hsqrt, he, he, hen]
      have hmid : w.1 * p.1 / A₁ 0 1 + w.2 * p.2 / A₂ 0 1 =
          p.1 * (w.1 / A₁ 0 1) + p.2 * (w.2 / A₂ 0 1) := by ring
      rw [hmid]

end Helpers

/-! ### Definition and basic properties of 2D complex LCT -/

section Definition

/-- Scaling-chirp factor `(A 1 1)^{1/2} exp(i A 1 0 * A 1 1 * u² / 2)` appearing in the
degenerate `A 0 1 = 0` branch of the LCT. -/
def lctDegenerateFactor (A : SL(2, ℝ)) (u : ℝ) : ℂ :=
  (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
    Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I)

theorem lctDegenerateFactor_def (A : SL(2, ℝ)) (u : ℝ) :
    lctDegenerateFactor A u =
      (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem lctDegenerateFactor_apply (A : SL(2, ℝ)) (u : ℝ) :
    lctDegenerateFactor A u =
      (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) := by rfl

theorem lctDegenerateFactor_one (u : ℝ) : lctDegenerateFactor 1 u = 1 := by simp

/-- Two-dimensional separable complex Linear Canonical Transform on `ℝ × ℝ → ℂ` for canonical
matrices `A₁ A₂ : SL(2, ℝ)`, covering all four `(A₁ 0 1 = 0, A₂ 0 1 = 0)` parameter branches. -/
def lct2D (A₁ A₂ : SL(2, ℝ)) (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) : ℂ :=
  if A₁ 0 1 = 0 then
    if A₂ 0 1 = 0 then
      lctDegenerateFactor A₁ w.1 * lctDegenerateFactor A₂ w.2 * f (A₁ 1 1 * w.1, A₂ 1 1 * w.2)
    else ∫ y : ℝ, lctDegenerateFactor A₁ w.1 * f (A₁ 1 1 * w.1, y) * lctKernel1D A₂ y w.2
  else if A₂ 0 1 = 0 then
    ∫ x : ℝ, f (x, A₂ 1 1 * w.2) * lctKernel1D A₁ x w.1 * lctDegenerateFactor A₂ w.2
  else ∫ p : ℝ × ℝ, f p * lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2

theorem lct2D_def (A₁ A₂ : SL(2, ℝ)) (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w =
      if A₁ 0 1 = 0 then
        if A₂ 0 1 = 0 then
          lctDegenerateFactor A₁ w.1 * lctDegenerateFactor A₂ w.2 *
            f (A₁ 1 1 * w.1, A₂ 1 1 * w.2)
        else ∫ y : ℝ, lctDegenerateFactor A₁ w.1 * f (A₁ 1 1 * w.1, y) * lctKernel1D A₂ y w.2
      else if A₂ 0 1 = 0 then
        ∫ x : ℝ, f (x, A₂ 1 1 * w.2) * lctKernel1D A₁ x w.1 * lctDegenerateFactor A₂ w.2
      else ∫ p : ℝ × ℝ, f p * lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2 := by rfl

/-- Evaluation of `lct2D` in the nondegenerate regime `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`. -/
theorem lct2D_apply_of_ne_zero {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w = ∫ p : ℝ × ℝ, f p * lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2 := by
  simp [lct2D_def, hb₁, hb₂]

/-- Evaluation of `lct2D` when `A₁ 0 1 = 0` and `A₂ 0 1 ≠ 0`. -/
theorem lct2D_apply_zero_left {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 = 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w =
      ∫ y : ℝ, lctDegenerateFactor A₁ w.1 * f (A₁ 1 1 * w.1, y) * lctKernel1D A₂ y w.2 := by
  simp [lct2D_def, hb₁, hb₂]

/-- Evaluation of `lct2D` when `A₁ 0 1 ≠ 0` and `A₂ 0 1 = 0`. -/
theorem lct2D_apply_zero_right {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 = 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w =
      ∫ x : ℝ, f (x, A₂ 1 1 * w.2) * lctKernel1D A₁ x w.1 * lctDegenerateFactor A₂ w.2 := by
  simp [lct2D_def, hb₁, hb₂]

/-- Evaluation of `lct2D` when `A₁ 0 1 = 0` and `A₂ 0 1 = 0`. -/
theorem lct2D_apply_zero_zero {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 = 0) (hb₂ : A₂ 0 1 = 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w =
      lctDegenerateFactor A₁ w.1 * lctDegenerateFactor A₂ w.2 *
        f (A₁ 1 1 * w.1, A₂ 1 1 * w.2) := by
  simp [lct2D_def, hb₁, hb₂]

/-- The 2D LCT with identity matrices `(1, 1)` is the identity map. -/
@[simp]
theorem lct2D_one_one (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) : lct2D 1 1 f w = f w := by
  rw [lct2D_apply_zero_zero (by simp) (by simp)]; simp

theorem lct2D_congr_ae {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f g : ℝ × ℝ → ℂ} (h : f =ᵐ[volume] g) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w = lct2D A₁ A₂ g w := by
  rw [lct2D_apply_of_ne_zero hb₁ hb₂, lct2D_apply_of_ne_zero hb₁ hb₂]
  exact integral_congr_ae (h.mono fun p hp ↦ by dsimp only; rw [hp])

/-- Integrability of the 2D LCT kernel product integrand for `f ∈ L¹(ℝ × ℝ, ℂ)`. -/
theorem integrable_lct2DIntegrand {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f p * lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2) volume := by
  have hc1 : Continuous fun p : ℝ × ℝ ↦ lctKernel1D A₁ p.1 w.1 :=
    (continuous_lctKernel1D_fst A₁ w.1).comp continuous_fst
  have hc2 : Continuous fun p : ℝ × ℝ ↦ lctKernel1D A₂ p.2 w.2 :=
    (continuous_lctKernel1D_fst A₂ w.2).comp continuous_snd
  refine (hf.norm.const_mul
    ((Real.sqrt (2 * π * |A₁ 0 1|))⁻¹ * (Real.sqrt (2 * π * |A₂ 0 1|))⁻¹)).mono'
    ((hf.aestronglyMeasurable.mul hc1.aestronglyMeasurable).mul hc2.aestronglyMeasurable)
    (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, norm_lctKernel1D hb₁, norm_lctKernel1D hb₂]
  ring_nf; rfl

theorem lct2D_add {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f g : ℝ × ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (f + g) w = lct2D A₁ A₂ f w + lct2D A₁ A₂ g w := by
  rw [lct2D_apply_of_ne_zero hb₁ hb₂, lct2D_apply_of_ne_zero hb₁ hb₂,
    lct2D_apply_of_ne_zero hb₁ hb₂, ← integral_add (integrable_lct2DIntegrand hb₁ hb₂ hf w)
      (integrable_lct2DIntegrand hb₁ hb₂ hg w)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply]; ring

theorem lct2D_smul {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (c : ℂ) (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (c • f) w = c * lct2D A₁ A₂ f w := by
  rw [lct2D_apply_of_ne_zero hb₁ hb₂, lct2D_apply_of_ne_zero hb₁ hb₂, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem lct2D_star {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (fun p ↦ star (f p)) w = star (lct2D (offsetConj A₁) (offsetConj A₂) f w) := by
  have hb₁' : (offsetConj A₁) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb₁
  have hb₂' : (offsetConj A₂) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb₂
  rw [lct2D_apply_of_ne_zero hb₁ hb₂, lct2D_apply_of_ne_zero hb₁' hb₂', Complex.star_def,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Complex.star_def, star_mul, star_mul, star_lctKernel1D_conj hb₁',
    star_lctKernel1D_conj hb₂', offsetConj_offsetConj, offsetConj_offsetConj]; ring

/-- Uniform `L¹ → L^∞` bound for `lct2D` when `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`. -/
theorem norm_lct2D_le {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    ‖lct2D A₁ A₂ f w‖ ≤
      (Real.sqrt (2 * π * |A₁ 0 1|))⁻¹ * (Real.sqrt (2 * π * |A₂ 0 1|))⁻¹ *
        ∫ p : ℝ × ℝ, ‖f p‖ := by
  rw [lct2D_apply_of_ne_zero hb₁ hb₂, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun p ↦ ?_))
  dsimp only; rw [norm_mul, norm_mul, norm_lctKernel1D hb₁, norm_lctKernel1D hb₂]; ring

/-- Fubini factorization of `lct2D` into iterated 1D transforms `olct1D · 0 0`. -/
theorem lct2D_eq_iterated {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf : Integrable f volume) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w = olct1D A₂ 0 0 (fun y : ℝ ↦ olct1D A₁ 0 0 (fun x : ℝ ↦ f (x, y)) w.1) w.2 := by
  rw [lct2D_apply_of_ne_zero hb₁ hb₂, Measure.volume_eq_prod]
  have hint := integrable_lct2DIntegrand hb₁ hb₂ hf w
  rw [Measure.volume_eq_prod] at hint
  rw [integral_prod_symm _ hint]
  simp_rw [olct1D_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_mul_const (olctKernel1D A₂ 0 0 y w.2)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [lctKernel1D_eq_olctKernel1D]

/-- Factorization of `lct2D` through the 2D `bochnerFourier` on `WithLp 2 (ℝ × ℝ)`. -/
theorem lct2D_eq_chirp_bochnerFourier {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ f w =
      lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1) *
        ((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
        bochnerFourier (fun p : WithLp 2 (ℝ × ℝ) ↦
          Complex.exp (((A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) +
            A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * f (p.fst, p.snd))
          (WithLp.toLp 2 (w.1 / A₁ 0 1, w.2 / A₂ 0 1)) := by
  rw [lct2D_apply_of_ne_zero hb₁ hb₂, bochnerFourier_def, finrank_withLp_prod_real,
    two_pi_rpow_neg_two, Complex.real_smul, Complex.ofReal_inv]
  rw [← integral_withLp_prod_real
    (fun p : ℝ × ℝ ↦ f p * lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2)]
  simp only [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hinner : ⟪p, WithLp.toLp 2 (w.1 / A₁ 0 1, w.2 / A₂ 0 1)⟫_ℝ =
      p.fst * (w.1 / A₁ 0 1) + p.snd * (w.2 / A₂ 0 1) := by
    rw [WithLp.prod_inner_apply]
    simp [RCLike.inner_apply, conj_trivial]; ring
  dsimp only [WithLp.ofLp, Equiv.coe_fn_mk]
  change f (p.fst, p.snd) * lctKernel1D A₁ p.fst w.1 * lctKernel1D A₂ p.snd w.2 = _
  have hk := lctKernel1D_mul_eq hb₁ hb₂ (p.fst, p.snd) w
  dsimp only at hk
  have hexp_neg : Complex.exp (-((p.fst * (w.1 / A₁ 0 1) + p.snd * (w.2 / A₂ 0 1) : ℝ) : ℂ) *
      Complex.I) = Complex.exp (-(((p.fst * (w.1 / A₁ 0 1) +
      p.snd * (w.2 / A₂ 0 1) : ℝ) : ℂ) * Complex.I)) := by rw [neg_mul]
  rw [mul_assoc (f (p.fst, p.snd)), hk, hinner, hexp_neg]; ring

/-- Continuity of `w ↦ lct2D A₁ A₂ f w` for integrable `f : ℝ × ℝ → ℂ` when `A₁ 0 1 ≠ 0` and
`A₂ 0 1 ≠ 0`. -/
theorem continuous_lct2D {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf : Integrable f volume) : Continuous (lct2D A₁ A₂ f) := by
  let f₀ : WithLp 2 (ℝ × ℝ) → ℂ := fun p ↦
    Complex.exp (((A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) +
      A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * f (p.fst, p.snd)
  have hf_lp : Integrable (fun p : WithLp 2 (ℝ × ℝ) ↦ f (p.fst, p.snd)) volume :=
    ((WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).integrable_comp_emb
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.measurableEmbedding).mpr hf
  have hf₀_int : Integrable f₀ volume :=
    hf_lp.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf_lp.aestronglyMeasurable)
      (.of_forall fun p ↦ by dsimp only [f₀]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hfour_cont : Continuous (fun ξ : WithLp 2 (ℝ × ℝ) ↦ bochnerFourier f₀ ξ) := by
    have hrew : (fun ξ : WithLp 2 (ℝ × ℝ) ↦ bochnerFourier f₀ ξ) = fun ξ ↦
        ((2 * π : ℝ)⁻¹ : ℂ) * 𝓕 f₀ ((2 * π)⁻¹ • ξ) := by
      funext ξ
      rw [bochnerFourier_eq_smul_fourier, finrank_withLp_prod_real, two_pi_rpow_neg_two,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hrew]
    exact continuous_const.mul (hf₀_int.continuous_fourier.comp (continuous_const_smul _))
  have hmap_cont : Continuous (fun w : ℝ × ℝ ↦
      (WithLp.toLp 2 (w.1 / A₁ 0 1, w.2 / A₂ 0 1) : WithLp 2 (ℝ × ℝ))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
      ((continuous_fst.div_const _).prodMk (continuous_snd.div_const _))
  have hfun : lct2D A₁ A₂ f = fun w : ℝ × ℝ ↦
      lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1) *
        ((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
        bochnerFourier f₀ (WithLp.toLp 2 (w.1 / A₁ 0 1, w.2 / A₂ 0 1)) :=
    funext fun w ↦ lct2D_eq_chirp_bochnerFourier hb₁ hb₂ f w
  rw [hfun]
  exact (continuous_const.mul (by fun_prop)).mul (hfour_cont.comp hmap_cont)

end Definition

/-! ### Unitary operators on `𝓢(ℝ × ℝ, ℂ)` and `Lp ℂ 2 (volume : Measure (ℝ × ℝ))` -/

section UnitaryAndSchwartz

private lemma hasTemperateGrowth_quadChirp2D (r₁ r₂ : ℝ) :
    (fun p : ℝ × ℝ ↦
      Complex.exp (((r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth
    := by
  have hp1 : (fun p : ℝ × ℝ ↦ p.1).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth
  have hp2 : (fun p : ℝ × ℝ ↦ p.2).HasTemperateGrowth :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth
  have hq : (fun p : ℝ × ℝ ↦ r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2).HasTemperateGrowth := by
    have heq : (fun p : ℝ × ℝ ↦ (r₁ / 2) * (p.1 * p.1) + (r₂ / 2) * (p.2 * p.2)) =
        fun p : ℝ × ℝ ↦ r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 := by
      funext p; ring
    rw [← heq]
    exact ((Function.HasTemperateGrowth.const (r₁ / 2)).mul (hp1.mul hp1)).add
      ((Function.HasTemperateGrowth.const (r₂ / 2)).mul (hp2.mul hp2))
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

private lemma chirp2DCLE_comp_neg (r₁ r₂ : ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × ℝ ↦
      Complex.exp (((r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I))
      (SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × ℝ ↦
        Complex.exp ((((-r₁) * p.1 ^ 2 / 2 + (-r₂) * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) f) =
      f := by
  ext p
  simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadChirp2D _ _), smul_eq_mul,
    ← mul_assoc, ← Complex.exp_add]
  rw [show (((r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I) +
      ((((-r₁) * p.1 ^ 2 / 2 + (-r₂) * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

private def chirp2DCLE (r₁ r₂ : ℝ) : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × ℝ ↦
      Complex.exp (((r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I)))
    (SchwartzMap.smulLeftCLM ℂ (fun p : ℝ × ℝ ↦
      Complex.exp ((((-r₁) * p.1 ^ 2 / 2 + (-r₂) * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I)))
    (fun f ↦ by simpa only [neg_neg] using chirp2DCLE_comp_neg (-r₁) (-r₂) f)
    (chirp2DCLE_comp_neg r₁ r₂)

private lemma chirp2DCLE_apply (r₁ r₂ : ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    chirp2DCLE r₁ r₂ f p =
      Complex.exp (((r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f p := by
  simp only [chirp2DCLE, ContinuousLinearEquiv.equivOfInverse_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadChirp2D _ _), smul_eq_mul]

private def scale2DMapCLE (b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.equivOfInverse
    (b₁ • ContinuousLinearMap.id ℝ ℝ) (b₁⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [hb₁]) (fun x ↦ by simp [hb₁])).prodCongr
  (ContinuousLinearEquiv.equivOfInverse
    (b₂ • ContinuousLinearMap.id ℝ ℝ) (b₂⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun y ↦ by simp [hb₂]) (fun y ↦ by simp [hb₂]))

private lemma scale2DMapCLE_apply (b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (p : ℝ × ℝ) :
    scale2DMapCLE b₁ b₂ hb₁ hb₂ p = (b₁ * p.1, b₂ * p.2) := rfl

private lemma scale2DMapCLE_symm_apply (b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (w : ℝ × ℝ) :
    (scale2DMapCLE b₁ b₂ hb₁ hb₂).symm w = (w.1 / b₁, w.2 / b₂) := by
  change (b₁⁻¹ * w.1, b₂⁻¹ * w.2) = (w.1 / b₁, w.2 / b₂); simp [div_eq_inv_mul]

private lemma rpow_neg_half_inv_mul {b : ℝ} (hb : b ≠ 0) :
    |b⁻¹| ^ (-(1 / 2 : ℝ)) * |b| ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), neg_neg,
    ← Real.rpow_add (abs_pos.mpr hb), add_neg_cancel, Real.rpow_zero]

private def scale2DCLE (b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale2DMapCLE b₁ b₂ hb₁ hb₂).symm)
    ((((|b₁⁻¹| ^ (-(1 / 2 : ℝ)) * |b₂⁻¹| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale2DMapCLE b₁ b₂ hb₁ hb₂))
    (fun f ↦ by
      ext w
      simp only [smul_apply, smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, scale2DMapCLE_apply, scale2DMapCLE_symm_apply, ← mul_assoc,
        ← Complex.ofReal_mul]
      rw [show |b₁⁻¹| ^ (-(1 / 2 : ℝ)) * |b₂⁻¹| ^ (-(1 / 2 : ℝ)) *
          |b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) = 1 by
          calc _ = (|b₁⁻¹| ^ (-(1 / 2 : ℝ)) * |b₁| ^ (-(1 / 2 : ℝ))) *
              (|b₂⁻¹| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ))) := by ring
            _ = 1 := by rw [rpow_neg_half_inv_mul hb₁, rpow_neg_half_inv_mul hb₂, mul_one],
        Complex.ofReal_one, one_mul, mul_div_cancel_left₀ _ hb₁, mul_div_cancel_left₀ _ hb₂])
    (fun f ↦ by
      ext w
      simp only [smul_apply, smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, scale2DMapCLE_apply, scale2DMapCLE_symm_apply, ← mul_assoc,
        ← Complex.ofReal_mul]
      rw [show |b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) *
          |b₁⁻¹| ^ (-(1 / 2 : ℝ)) * |b₂⁻¹| ^ (-(1 / 2 : ℝ)) = 1 by
          calc _ = (|b₁⁻¹| ^ (-(1 / 2 : ℝ)) * |b₁| ^ (-(1 / 2 : ℝ))) *
              (|b₂⁻¹| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ))) := by ring
            _ = 1 := by rw [rpow_neg_half_inv_mul hb₁, rpow_neg_half_inv_mul hb₂, mul_one],
        Complex.ofReal_one, one_mul, mul_div_cancel₀ _ hb₁, mul_div_cancel₀ _ hb₂])

private lemma scale2DCLE_apply (b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (f : 𝓢(ℝ × ℝ, ℂ))
    (w : ℝ × ℝ) :
    scale2DCLE b₁ b₂ hb₁ hb₂ f w =
      ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (w.1 / b₁, w.2 / b₂) := by
  simp only [scale2DCLE, ContinuousLinearEquiv.equivOfInverse_apply, smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, scale2DMapCLE_symm_apply]

private def compSchwartzCLE {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : D ≃L[ℝ] E) : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(D, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm)
    (fun f ↦ by ext x; simp) (fun f ↦ by ext x; simp)

private def angularFourier2DCLE : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((compSchwartzCLE (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)).trans
    (angularFourierCLE (E := WithLp 2 (ℝ × ℝ)))).trans
  (compSchwartzCLE (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm)

private lemma angularFourier2DCLE_apply (f : 𝓢(ℝ × ℝ, ℂ)) (ξ : ℝ × ℝ) :
    angularFourier2DCLE f ξ =
      bochnerFourier (fun p : WithLp 2 (ℝ × ℝ) ↦ f (p.fst, p.snd)) (WithLp.toLp 2 ξ) := by
  have h0 : angularFourier2DCLE f ξ = angularFourierCLE (E := WithLp 2 (ℝ × ℝ))
      (compSchwartzCLE (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) f) (WithLp.toLp 2 ξ) := by
    simp only [angularFourier2DCLE, compSchwartzCLE, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.equivOfInverse_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply]
  rw [h0, angularFourierCLE_apply, bochnerFourier_def, finrank_withLp_prod_real]
  have hsqrt : ((Real.sqrt (2 * π) ^ 2 : ℝ) : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by
    rw [Real.sq_sqrt Real.two_pi_pos.le, Complex.ofReal_inv]
  rw [two_pi_rpow_neg_two, Complex.real_smul, show (((Real.sqrt (2 * π)) ^ 2 : ℂ)⁻¹) =
    ((Real.sqrt (2 * π) ^ 2 : ℝ) : ℂ)⁻¹ by push_cast; rfl, hsqrt]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [compSchwartzCLE, ContinuousLinearEquiv.equivOfInverse_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    WithLp.prodContinuousLinearEquiv_apply, smul_eq_mul]
  have hp_eq : p.ofLp = (p.fst, p.snd) := rfl
  rw [mul_comm, hp_eq, neg_mul]

private def smulComplex2DCLE (c : ℂ) (hc : c ≠ 0) : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (c • ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ))
    (c⁻¹ • ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ))
    (fun f ↦ by ext p; simp [hc])
    (fun f ↦ by ext p; simp [hc])

/-- The 2D complex LCT as a continuous `ℂ`-linear equivalence on `𝓢(ℝ × ℝ, ℂ)` when `A₁ 0 1 ≠ 0`
and `A₂ 0 1 ≠ 0`. -/
def lct2DSchwartzEquiv (A₁ A₂ : SL(2, ℝ)) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((((chirp2DCLE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1)).trans angularFourier2DCLE).trans
    (scale2DCLE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂)).trans
    (chirp2DCLE (A₁ 1 1 / A₁ 0 1) (A₂ 1 1 / A₂ 0 1))).trans
    (smulComplex2DCLE (lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1))
      (mul_ne_zero (lctPhaseFactor_ne_zero hb₁) (lctPhaseFactor_ne_zero hb₂)))

/-- The 2D complex LCT as a continuous `ℂ`-linear map on `𝓢(ℝ × ℝ, ℂ)`. -/
def lct2DSchwartz (A₁ A₂ : SL(2, ℝ)) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂).toContinuousLinearMap

theorem lct2DSchwartz_def (A₁ A₂ : SL(2, ℝ)) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    lct2DSchwartz A₁ A₂ hb₁ hb₂ = (lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂).toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem lct2DSchwartzEquiv_apply (A₁ A₂ : SL(2, ℝ)) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂ f = lct2DSchwartz A₁ A₂ hb₁ hb₂ f := by
  rfl

/-- On `𝓢(ℝ × ℝ, ℂ)`, `lct2DSchwartz` agrees everywhere with `lct2D`. -/
theorem lct2DSchwartz_apply_of_ne_zero {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : 𝓢(ℝ × ℝ, ℂ)) (w : ℝ × ℝ) :
    lct2DSchwartz A₁ A₂ hb₁ hb₂ f w = lct2D A₁ A₂ f w := by
  rw [lct2DSchwartz_def, ContinuousLinearEquiv.coe_coe, lct2DSchwartzEquiv,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  change (lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1)) *
    (chirp2DCLE (A₁ 1 1 / A₁ 0 1) (A₂ 1 1 / A₂ 0 1)
      (scale2DCLE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂
        (angularFourier2DCLE (chirp2DCLE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1) f))) w) = _
  rw [chirp2DCLE_apply, scale2DCLE_apply, angularFourier2DCLE_apply,
    lct2D_eq_chirp_bochnerFourier hb₁ hb₂]
  have hch : (fun p : WithLp 2 (ℝ × ℝ) ↦
      chirp2DCLE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1) f (p.fst, p.snd)) =
      fun p : WithLp 2 (ℝ × ℝ) ↦
        Complex.exp (((A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * f (p.fst, p.snd) := by
    funext p
    rw [chirp2DCLE_apply]
    congr 2; push_cast; ring
  rw [hch, Complex.ofReal_mul]
  have hw : Complex.exp (((A₁ 1 1 / A₁ 0 1 * w.1 ^ 2 / 2 +
      A₂ 1 1 / A₂ 0 1 * w.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) := by
    congr 2; push_cast; ring
  rw [hw]; ring

private lemma map_prod_smul_volume {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    Measure.map (Prod.map (fun x : ℝ ↦ b₁⁻¹ • x) (fun y : ℝ ↦ b₂⁻¹ • y))
      (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (|b₁| * |b₂|) • volume := by
  have hm1 : Measure.map (fun x : ℝ ↦ b₁⁻¹ • x) (volume : Measure ℝ) =
      ENNReal.ofReal |b₁| • volume := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hb₁), Module.finrank_self, pow_one, inv_inv]
  have hm2 : Measure.map (fun y : ℝ ↦ b₂⁻¹ • y) (volume : Measure ℝ) =
      ENNReal.ofReal |b₂| • volume := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hb₂), Module.finrank_self, pow_one, inv_inv]
  nth_rw 1 [Measure.volume_eq_prod]
  rw [← Measure.map_prod_map volume volume (measurable_const_smul b₁⁻¹)
      (measurable_const_smul b₂⁻¹),
    hm1, hm2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← Measure.volume_eq_prod, mul_comm |b₁| |b₂|]

private lemma qmp_div_pair {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    QuasiMeasurePreserving (fun w : ℝ × ℝ ↦ (w.1 / b₁, w.2 / b₂))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  have hm1 : QuasiMeasurePreserving (fun x : ℝ ↦ b₁⁻¹ • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb₁)
  have hm2 : QuasiMeasurePreserving (fun y : ℝ ↦ b₂⁻¹ • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb₂)
  have hfun : (fun w : ℝ × ℝ ↦ (w.1 / b₁, w.2 / b₂)) =
      Prod.map (fun x : ℝ ↦ b₁⁻¹ • x) (fun y : ℝ ↦ b₂⁻¹ • y) := by
    ext w <;> simp [div_eq_inv_mul]
  rw [hfun, Measure.volume_eq_prod]
  exact hm1.prodMap hm2

private lemma eLpNorm_scale2D {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {g : ℝ × ℝ → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun w : ℝ × ℝ ↦
        ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (w.1 / b₁, w.2 / b₂))
      2 volume = eLpNorm g 2 volume := by
  let S : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ ↦ b₁⁻¹ • x) (fun y : ℝ ↦ b₂⁻¹ • y)
  have hS_meas : Measurable S :=
    (measurable_const_smul b₁⁻¹).prodMap (measurable_const_smul b₂⁻¹)
  have hmap : Measure.map S (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal (|b₁| * |b₂|) • volume :=
    map_prod_smul_volume hb₁ hb₂
  have hg_map : AEStronglyMeasurable g (Measure.map S volume) := by
    rw [hmap]; exact hg.mono_ac Measure.smul_absolutelyContinuous
  have hcoe : (fun w : ℝ × ℝ ↦
      ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (w.1 / b₁, w.2 / b₂)) =
      ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • (g ∘ S) := by
    funext w; simp [S, div_eq_inv_mul, Prod.map]
  have hpos : 0 < |b₁| * |b₂| := mul_pos (abs_pos.mpr hb₁) (abs_pos.mpr hb₂)
  have h_eq : ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((|b₁| * |b₂|) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hn : ‖(((|b₁| * |b₂|) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal ((|b₁| * |b₂|) ^ (-(1 / 2 : ℝ))) := by
    rw [eNorm_eq_nnNorm, ← Real.eNorm_of_nonneg (Real.rpow_nonneg hpos.le _), eNorm_eq_nnNorm,
      Complex.nnNorm_real]
  rw [hcoe, eLpNorm_const_smul, ← eLpNorm_map_measure hg_map hS_meas.aemeasurable, hmap,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hpos).ne', smul_eq_mul, ← mul_assoc,
    show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by simp,
    ENNReal.ofReal_rpow_of_nonneg hpos.le (by positivity), h_eq, hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

private lemma eLpNorm_lct2DSchwartz_two {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    eLpNorm (lct2DSchwartz A₁ A₂ hb₁ hb₂ f) 2 volume = eLpNorm f 2 volume := by
  have h1 : ∀ r₁ r₂ (g : 𝓢(ℝ × ℝ, ℂ)), eLpNorm (chirp2DCLE r₁ r₂ g) 2 volume = eLpNorm g 2 volume
      := fun r₁ r₂ g ↦
    eLpNorm_congr_norm_ae (chirp2DCLE r₁ r₂ g).continuous.aestronglyMeasurable
      g.continuous.aestronglyMeasurable (.of_forall fun p ↦ by
        rw [chirp2DCLE_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h2 : ∀ (g : 𝓢(ℝ × ℝ, ℂ)), eLpNorm (angularFourier2DCLE g) 2 volume = eLpNorm g 2 volume :=
    fun g ↦ by
      let g' : 𝓢(WithLp 2 (ℝ × ℝ), ℂ) :=
        compSchwartzCLE (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) g
      have hae : (⇑(angularFourier2DCLE g) : ℝ × ℝ → ℂ) =
          (⇑(angularFourierCLE g') : WithLp 2 (ℝ × ℝ) → ℂ) ∘ WithLp.toLp 2 := by
        funext ξ; rfl
      have hg' : (⇑g' : WithLp 2 (ℝ × ℝ) → ℂ) = (g : ℝ × ℝ → ℂ) ∘ WithLp.ofLp := by
        funext p; simp [g', compSchwartzCLE]
      rw [hae, eLpNorm_comp_measurePreserving (angularFourierCLE g').continuous.aestronglyMeasurable
          (WithLp.volume_preserving_toLp ℝ ℝ),
        eLpNorm_angularFourierCLE_two g', hg']
      exact eLpNorm_comp_measurePreserving g.continuous.aestronglyMeasurable
        (WithLp.volume_preserving_ofLp ℝ ℝ)
  have h3 : ∀ (g : 𝓢(ℝ × ℝ, ℂ)),
      eLpNorm (scale2DCLE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂ g) 2 volume = eLpNorm g 2 volume := fun g ↦ by
    rw [show (⇑(scale2DCLE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂ g) : ℝ × ℝ → ℂ) = fun w ↦
        ((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) * |A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          g (w.1 / A₁ 0 1, w.2 / A₂ 0 1) from funext fun w ↦ scale2DCLE_apply _ _ hb₁ hb₂ g w]
    exact eLpNorm_scale2D hb₁ hb₂ g.continuous.aestronglyMeasurable
  have hcomp : lct2DSchwartz A₁ A₂ hb₁ hb₂ f =
      (lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1)) •
        chirp2DCLE (A₁ 1 1 / A₁ 0 1) (A₂ 1 1 / A₂ 0 1)
          (scale2DCLE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂
            (angularFourier2DCLE (chirp2DCLE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1) f))) := by
    simp only [lct2DSchwartz_def, ContinuousLinearEquiv.coe_coe, lct2DSchwartzEquiv,
      ContinuousLinearEquiv.trans_apply]; rfl
  have hph : ‖lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1)‖ₑ = 1 := by
    rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, norm_lctPhaseFactor hb₁,
      norm_lctPhaseFactor hb₂, ENNReal.ofReal_one, one_mul]
  rw [hcomp]
  change eLpNorm ((lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1)) •
    ⇑(chirp2DCLE (A₁ 1 1 / A₁ 0 1) (A₂ 1 1 / A₂ 0 1)
      (scale2DCLE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂
        (angularFourier2DCLE (chirp2DCLE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1) f))))) 2 volume = _
  rw [eLpNorm_const_smul, hph, one_mul, h1, h3, h2, h1]

private lemma norm_lct2DSchwartz_toLp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    ‖(lct2DSchwartz A₁ A₂ hb₁ hb₂ f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, eLpNorm_lct2DSchwartz_two]

/-- The 2D complex LCT extended to `Lp ℂ 2 (volume : Measure (ℝ × ℝ))` as a unitary linear
isometry equivalence when `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`. -/
def lct2DLIE (A₁ A₂ : SL(2, ℝ)) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := ℝ × ℝ) ℂ 2 volume)
    (SchwartzMap.toLpCLM ℂ (E := ℝ × ℝ) ℂ 2 volume)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (norm_lct2DSchwartz_toLp hb₁ hb₂)

@[simp]
theorem lct2DLIE_toLp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    lct2DLIE A₁ A₂ hb₁ hb₂ (f.toLp 2) = (lct2DSchwartz A₁ A₂ hb₁ hb₂ f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

@[simp]
theorem lct2DLIE_symm_toLp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    (lct2DLIE A₁ A₂ hb₁ hb₂).symm (f.toLp 2) =
      ((lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂).symm f).toLp 2 :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ f

theorem norm_lct2DLIE {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ‖lct2DLIE A₁ A₂ hb₁ hb₂ f‖ = ‖f‖ :=
  (lct2DLIE A₁ A₂ hb₁ hb₂).norm_map f

theorem inner_lct2DLIE {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⟪lct2DLIE A₁ A₂ hb₁ hb₂ f, lct2DLIE A₁ A₂ hb₁ hb₂ g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (lct2DLIE A₁ A₂ hb₁ hb₂).inner_map_map f g

end UnitaryAndSchwartz

/-! ### `L¹ ∩ L²` agreement, Plancherel, Parseval, and `L¹` inversion -/

section PlancherelAndInversion

private lemma memLp_chirp2D (r₁ r₂ : ℝ) {g : ℝ × ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun p : ℝ × ℝ ↦
      Complex.exp (((r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * g p)
      2 volume :=
  hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
    (.of_forall fun p ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

private def chirp2DLIE (r₁ r₂ : ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun g := (memLp_chirp2D r₁ r₂ (Lp.memLp g)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_chirp2D r₁ r₂ (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_chirp2D r₁ r₂ (Lp.memLp f)).toLp _)
        ((memLp_chirp2D r₁ r₂ (Lp.memLp g)).toLp _),
      (memLp_chirp2D r₁ r₂ (Lp.memLp f)).coeFn_toLp,
      (memLp_chirp2D r₁ r₂ (Lp.memLp g)).coeFn_toLp, Lp.coeFn_add f g] with p h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_chirp2D r₁ r₂ (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_chirp2D r₁ r₂ (Lp.memLp f)).toLp _),
      (memLp_chirp2D r₁ r₂ (Lp.memLp f)).coeFn_toLp, Lp.coeFn_smul c f] with p h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]; ring
  norm_map' g := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae ((memLp_chirp2D r₁ r₂ (Lp.memLp g)).coeFn_toLp)]
    congr 1
    exact eLpNorm_congr_norm_ae
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable g))
      (Lp.aestronglyMeasurable g)
      (.of_forall fun p ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma memLp_scale2D {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {g : ℝ × ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun w : ℝ × ℝ ↦
      ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (w.1 / b₁, w.2 / b₂))
      2 volume := by
  have hm : AEStronglyMeasurable (fun w : ℝ × ℝ ↦
      ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (w.1 / b₁, w.2 / b₂))
      volume :=
    (Continuous.aestronglyMeasurable continuous_const).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_div_pair hb₁ hb₂))
  rw [memLp_iff, eLpNorm_scale2D hb₁ hb₂ hg.aestronglyMeasurable]
  exact hg.eLpNorm_lt_top

private def scale2DLIE (b₁ b₂ : ℝ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun g := (memLp_scale2D hb₁ hb₂ (Lp.memLp g)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_scale2D hb₁ hb₂ (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_scale2D hb₁ hb₂ (Lp.memLp f)).toLp _)
        ((memLp_scale2D hb₁ hb₂ (Lp.memLp g)).toLp _),
      (memLp_scale2D hb₁ hb₂ (Lp.memLp f)).coeFn_toLp,
      (memLp_scale2D hb₁ hb₂ (Lp.memLp g)).coeFn_toLp,
      (qmp_div_pair hb₁ hb₂).ae_eq_comp (Lp.coeFn_add f g)] with w h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_scale2D hb₁ hb₂ (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_scale2D hb₁ hb₂ (Lp.memLp f)).toLp _),
      (memLp_scale2D hb₁ hb₂ (Lp.memLp f)).coeFn_toLp,
      (qmp_div_pair hb₁ hb₂).ae_eq_comp (Lp.coeFn_smul c f)] with w h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]; ring
  norm_map' g := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae ((memLp_scale2D hb₁ hb₂ (Lp.memLp g)).coeFn_toLp),
      eLpNorm_scale2D hb₁ hb₂ (Lp.aestronglyMeasurable g)]

private lemma coeFn_chirp2DLIE (r₁ r₂ : ℝ) (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⇑(chirp2DLIE r₁ r₂ g) =ᵐ[volume] fun p : ℝ × ℝ ↦
      Complex.exp (((r₁ * p.1 ^ 2 / 2 + r₂ * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * g p :=
  (memLp_chirp2D r₁ r₂ (Lp.memLp g)).coeFn_toLp

private lemma coeFn_scale2DLIE {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⇑(scale2DLIE b₁ b₂ hb₁ hb₂ g) =ᵐ[volume] fun w : ℝ × ℝ ↦
      ((|b₁| ^ (-(1 / 2 : ℝ)) * |b₂| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (w.1 / b₁, w.2 / b₂) :=
  (memLp_scale2D hb₁ hb₂ (Lp.memLp g)).coeFn_toLp

private noncomputable def lct2DModel (A₁ A₂ : SL(2, ℝ)) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1)) •
    chirp2DLIE (A₁ 1 1 / A₁ 0 1) (A₂ 1 1 / A₂ 0 1)
      (scale2DLIE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂
        (Lp.compMeasurePreserving (WithLp.toLp 2) (WithLp.volume_preserving_toLp ℝ ℝ)
          ((Lp.bochnerPlancherelEquiv (WithLp 2 (ℝ × ℝ)) ℂ)
            (Lp.compMeasurePreserving WithLp.ofLp (WithLp.volume_preserving_ofLp ℝ ℝ)
              (chirp2DLIE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1) g)))))

private lemma continuous_lct2DModel {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    Continuous (lct2DModel A₁ A₂ hb₁ hb₂) :=
  (continuous_const_smul _).comp ((chirp2DLIE _ _).continuous.comp
    ((scale2DLIE _ _ hb₁ hb₂).continuous.comp
      ((Lp.isometry_compMeasurePreserving (p := 2)
          (WithLp.volume_preserving_toLp ℝ ℝ)).continuous.comp
        ((Lp.bochnerPlancherelEquiv (WithLp 2 (ℝ × ℝ)) ℂ).continuous.comp
          ((Lp.isometry_compMeasurePreserving (p := 2)
              (WithLp.volume_preserving_ofLp ℝ ℝ)).continuous.comp
            (chirp2DLIE _ _).continuous)))))

private lemma coeFn_lct2DModel_toLp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (hg : ⇑g =ᵐ[volume] f)
    (hf₁ : Integrable f volume) :
    ⇑(lct2DModel A₁ A₂ hb₁ hb₂ g) =ᵐ[volume] lct2D A₁ A₂ f := by
  let f₀ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (((A₁ 0 0 / A₁ 0 1 * p.1 ^ 2 / 2 + A₂ 0 0 / A₂ 0 1 * p.2 ^ 2 / 2 : ℝ) : ℂ) *
      Complex.I) * f p
  have hf₀_int : Integrable f₀ volume :=
    hf₁.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf₁.aestronglyMeasurable)
      (.of_forall fun p ↦ by dsimp only [f₀]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hf₀_mem : MemLp f₀ 2 volume :=
    memLp_chirp2D _ _ ((Lp.memLp g).ae_eq hg)
  have hchirp1 : chirp2DLIE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1) g = hf₀_mem.toLp f₀ := by
    apply Lp.ext
    filter_upwards [coeFn_chirp2DLIE (A₁ 0 0 / A₁ 0 1) (A₂ 0 0 / A₂ 0 1) g, hg,
      hf₀_mem.coeFn_toLp] with p h1 h2 h3
    rw [h1, h2, h3]
  have hf₀_lp_int : Integrable (f₀ ∘ WithLp.ofLp) (volume : Measure (WithLp 2 (ℝ × ℝ))) :=
    ((WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).integrable_comp_emb
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.measurableEmbedding).mpr hf₀_int
  have hf₀_lp_mem : MemLp (f₀ ∘ WithLp.ofLp) 2 (volume : Measure (WithLp 2 (ℝ × ℝ))) :=
    hf₀_mem.comp_measurePreserving (WithLp.volume_preserving_ofLp ℝ ℝ)
  have hwith : Lp.compMeasurePreserving WithLp.ofLp (WithLp.volume_preserving_ofLp ℝ ℝ)
      (hf₀_mem.toLp f₀) = hf₀_lp_mem.toLp (f₀ ∘ WithLp.ofLp) := rfl
  have hF_ae := hf₀_lp_int.coeFn_bochnerPlancherelEquiv_toLp hf₀_lp_mem
  have hcomp_to := Lp.coeFn_compMeasurePreserving
    ((Lp.bochnerPlancherelEquiv (WithLp 2 (ℝ × ℝ)) ℂ) (hf₀_lp_mem.toLp (f₀ ∘ WithLp.ofLp)))
    (WithLp.volume_preserving_toLp ℝ ℝ)
  dsimp only [lct2DModel]
  rw [hchirp1, hwith]
  set M₀ := Lp.compMeasurePreserving (WithLp.toLp 2) (WithLp.volume_preserving_toLp ℝ ℝ)
    ((Lp.bochnerPlancherelEquiv (WithLp 2 (ℝ × ℝ)) ℂ) (hf₀_lp_mem.toLp (f₀ ∘ WithLp.ofLp)))
  filter_upwards [Lp.coeFn_smul (lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1))
      (chirp2DLIE (A₁ 1 1 / A₁ 0 1) (A₂ 1 1 / A₂ 0 1) (scale2DLIE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂ M₀)),
    coeFn_chirp2DLIE (A₁ 1 1 / A₁ 0 1) (A₂ 1 1 / A₂ 0 1)
      (scale2DLIE (A₁ 0 1) (A₂ 0 1) hb₁ hb₂ M₀),
    (qmp_div_pair hb₁ hb₂).ae_eq_comp
      (hcomp_to.trans ((WithLp.volume_preserving_toLp ℝ ℝ).quasiMeasurePreserving.ae_eq_comp
        hF_ae)),
    coeFn_scale2DLIE hb₁ hb₂ M₀] with w hsm hch2 hfour hsc
  dsimp only [Function.comp_apply] at hfour
  rw [lct2D_eq_chirp_bochnerFourier hb₁ hb₂ f w, hsm, Pi.smul_apply, smul_eq_mul, hch2, hsc, hfour]
  have hf₀_eq : (f₀ ∘ WithLp.ofLp) = fun p : WithLp 2 (ℝ × ℝ) ↦
      Complex.exp (((A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * f (p.fst, p.snd) := by
    funext p; dsimp only [Function.comp_apply, f₀]
    have h1 : p.ofLp.1 = p.fst := rfl
    have h2 : p.ofLp.2 = p.snd := rfl
    have heq : A₁ 0 0 / A₁ 0 1 * p.ofLp.1 ^ 2 / 2 + A₂ 0 0 / A₂ 0 1 * p.ofLp.2 ^ 2 / 2 =
        A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) + A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) := by
      rw [h1, h2]; ring
    rw [heq]; rfl
  have hw_eq : Complex.exp (((A₁ 1 1 / A₁ 0 1 * w.1 ^ 2 / 2 +
      A₂ 1 1 / A₂ 0 1 * w.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) := by
    congr 2; push_cast; ring
  rw [hf₀_eq, hw_eq, Complex.ofReal_mul]; ring

private lemma lct2DLIE_eq_model {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) :
    ⇑(lct2DLIE A₁ A₂ hb₁ hb₂) = lct2DModel A₁ A₂ hb₁ hb₂ := by
  funext g
  refine lp2_eq_of_schwartz2D (lct2DLIE A₁ A₂ hb₁ hb₂).continuous
    (continuous_lct2DModel hb₁ hb₂) (fun φ ↦ ?_) g
  rw [lct2DLIE_toLp]
  apply Lp.ext
  filter_upwards [(lct2DSchwartz A₁ A₂ hb₁ hb₂ φ).coeFn_toLp 2 volume,
    coeFn_lct2DModel_toLp hb₁ hb₂ (φ.toLp 2) (φ.coeFn_toLp 2 volume) φ.integrable] with w h1 h2
  rw [h1, h2, lct2DSchwartz_apply_of_ne_zero hb₁ hb₂]

/-- On `L¹(ℝ × ℝ, ℂ) ∩ L²(ℝ × ℝ, ℂ)`, the `L²` unitary operator `lct2DLIE A₁ A₂ hb₁ hb₂` agrees
almost everywhere with the pointwise integral `lct2D A₁ A₂ f`. -/
theorem coeFn_lct2DLIE_toLp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ (hf₂.toLp f)) =ᵐ[volume] lct2D A₁ A₂ f := by
  rw [lct2DLIE_eq_model hb₁ hb₂]
  exact coeFn_lct2DModel_toLp hb₁ hb₂ (hf₂.toLp f) hf₂.coeFn_toLp hf₁

/-- The 2D complex LCT of a function in `L¹(ℝ × ℝ, ℂ) ∩ L²(ℝ × ℝ, ℂ)` lies in `L²(ℝ × ℝ, ℂ)`. -/
theorem memLp_lct2D_two {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (lct2D A₁ A₂ f) 2 volume :=
  (Lp.memLp (lct2DLIE A₁ A₂ hb₁ hb₂ (hf₂.toLp f))).ae_eq
    (coeFn_lct2DLIE_toLp hb₁ hb₂ hf₁ hf₂)

/-- **Plancherel's theorem on `L¹ ∩ L²` for the 2D complex LCT**:
`eLpNorm (lct2D A₁ A₂ f) 2 = eLpNorm f 2`. -/
theorem eLpNorm_lct2D_two {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (lct2D A₁ A₂ f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (coeFn_lct2DLIE_toLp hb₁ hb₂ hf₁ hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_lct2DLIE]

/-- **Parseval's identity on `L¹ ∩ L²` for the 2D complex LCT**:
`∫ w, star (lct2D A₁ A₂ f w) * lct2D A₁ A₂ g w = ∫ p, star (f p) * g p`. -/
theorem integral_star_mul_lct2D {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f g : ℝ × ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ w : ℝ × ℝ, star (lct2D A₁ A₂ f w) * lct2D A₁ A₂ g w = ∫ p : ℝ × ℝ, star (f p) * g p := by
  have hinner :
      ⟪lct2DLIE A₁ A₂ hb₁ hb₂ (hf₂.toLp f), lct2DLIE A₁ A₂ hb₁ hb₂ (hg₂.toLp g)⟫_ℂ =
        ⟪hf₂.toLp f, hg₂.toLp g⟫_ℂ :=
    inner_lct2DLIE hb₁ hb₂ _ _
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL :
      ∫ w : ℝ × ℝ,
          ⟪(lct2DLIE A₁ A₂ hb₁ hb₂ (hf₂.toLp f)) w,
            (lct2DLIE A₁ A₂ hb₁ hb₂ (hg₂.toLp g)) w⟫_ℂ =
        ∫ w : ℝ × ℝ, star (lct2D A₁ A₂ f w) * lct2D A₁ A₂ g w := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lct2DLIE_toLp hb₁ hb₂ hf₁ hf₂,
      coeFn_lct2DLIE_toLp hb₁ hb₂ hg₁ hg₂] with w hw1 hw2
    rw [hw1, hw2, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hR : ∫ p : ℝ × ℝ, ⟪(hf₂.toLp f) p, (hg₂.toLp g) p⟫_ℂ = ∫ p : ℝ × ℝ, star (f p) * g p := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, Complex.star_def, mul_comm]
  rwa [hL, hR] at hinner

/-- Energy-conservation form of Plancherel's theorem on `L¹ ∩ L²` for the 2D complex LCT. -/
theorem integral_norm_sq_lct2D {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ w : ℝ × ℝ, ‖lct2D A₁ A₂ f w‖ ^ 2 = ∫ p : ℝ × ℝ, ‖f p‖ ^ 2 := by
  have hp := integral_star_mul_lct2D hb₁ hb₂ hf₁ hf₂ hf₁ hf₂
  have hL : (fun w : ℝ × ℝ ↦ star (lct2D A₁ A₂ f w) * lct2D A₁ A₂ f w) =
      fun w : ℝ × ℝ ↦ (RCLike.ofReal (‖lct2D A₁ A₂ f w‖ ^ 2) : ℂ) := by
    funext w; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]; rfl
  have hR : (fun p : ℝ × ℝ ↦ star (f p) * f p) =
      fun p : ℝ × ℝ ↦ (RCLike.ofReal (‖f p‖ ^ 2) : ℂ) := by
    funext p; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]; rfl
  rw [hL, hR, integral_ofReal (𝕜 := ℂ), integral_ofReal (𝕜 := ℂ)] at hp
  exact RCLike.ofReal_injective hp

private lemma integrable_fourier_of_bochnerFourier {f₀ : WithLp 2 (ℝ × ℝ) → ℂ}
    (hg_int : Integrable (bochnerFourier f₀) volume) : Integrable (𝓕 f₀) volume := by
  have heq : 𝓕 f₀ = fun η : WithLp 2 (ℝ × ℝ) ↦
      ((2 * π : ℝ) : ℂ) * bochnerFourier f₀ ((2 * π) • η) := by
    funext η
    have hgb : bochnerFourier f₀ ((2 * π) • η) =
        ((2 * π : ℝ) : ℂ)⁻¹ * 𝓕 f₀ ((2 * π)⁻¹ • ((2 * π) • η)) := by
      rw [bochnerFourier_eq_smul_fourier, finrank_withLp_prod_real, two_pi_rpow_neg_two,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hgb, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]
  rw [heq]
  exact (hg_int.comp_smul Real.two_pi_pos.ne').const_mul _

private lemma fourierInv_fourier_eq_bochnerFourier_inv (f₀ : WithLp 2 (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    𝓕⁻ (𝓕 f₀) (WithLp.toLp 2 p) =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ ξ : WithLp 2 (ℝ × ℝ),
          bochnerFourier f₀ ξ * Complex.exp (((p.1 * ξ.fst + p.2 * ξ.snd : ℝ) : ℂ) * Complex.I)
    := by
  rw [Real.fourierInv_eq']
  have hsc := Measure.integral_comp_smul (volume : Measure (WithLp 2 (ℝ × ℝ)))
    (fun ω : WithLp 2 (ℝ × ℝ) ↦
      Complex.exp (((2 * π * ⟪ω, WithLp.toLp 2 p⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f₀ ω)
    (2 * π)⁻¹
  rw [finrank_withLp_prod_real, inv_pow, inv_inv, abs_of_pos (pow_pos Real.two_pi_pos 2)] at hsc
  have hsc' : ∫ ω : WithLp 2 (ℝ × ℝ),
        Complex.exp (((2 * π * ⟪ω, WithLp.toLp 2 p⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f₀ ω =
      ((2 * π) ^ 2)⁻¹ • ∫ ξ : WithLp 2 (ℝ × ℝ),
        Complex.exp (((2 * π * ⟪(2 * π)⁻¹ • ξ, WithLp.toLp 2 p⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          𝓕 f₀ ((2 * π)⁻¹ • ξ) := by
    calc _ = ((2 * π) ^ 2)⁻¹ • (((2 * π) ^ 2) • _) := by
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 Real.two_pi_pos.ne'), one_smul]
      _ = _ := by rw [hsc]
  rw [hsc', Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    show (((2 * π : ℝ) : ℂ) ^ 2)⁻¹ = ((2 * π : ℝ) : ℂ)⁻¹ * ((2 * π : ℝ) : ℂ)⁻¹ by ring,
    mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hg_xi : bochnerFourier f₀ ξ = ((2 * π : ℝ) : ℂ)⁻¹ * 𝓕 f₀ ((2 * π)⁻¹ • ξ) := by
    rw [bochnerFourier_eq_smul_fourier, finrank_withLp_prod_real, two_pi_rpow_neg_two,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hinner : ⟪(2 * π)⁻¹ • ξ, WithLp.toLp 2 p⟫_ℝ =
      (2 * π)⁻¹ * (p.1 * ξ.fst + p.2 * ξ.snd) := by
    rw [real_inner_smul_left, WithLp.prod_inner_apply]
    simp [RCLike.inner_apply, conj_trivial]
  have hexp_eq : Complex.exp (((2 * π * ((2 * π)⁻¹ * (p.1 * ξ.fst + p.2 * ξ.snd)) : ℝ) : ℂ) *
      Complex.I) = Complex.exp (((p.1 * ξ.fst + p.2 * ξ.snd : ℝ) : ℂ) * Complex.I) := by
    congr 1; have hpiC : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [hpiC]
  rw [smul_eq_mul, hg_xi, hinner, hexp_eq]; ring

private lemma lct2D_inv_kernel_mul_eq {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (p : ℝ × ℝ) (ξ : WithLp 2 (ℝ × ℝ)) :
    lctKernel1D A₁⁻¹ (A₁ 0 1 * ξ.fst) p.1 * lctKernel1D A₂⁻¹ (A₂ 0 1 * ξ.snd) p.2 =
      (lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1))⁻¹ *
        ((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((2 * π : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((p.1 * ξ.fst + p.2 * ξ.snd : ℝ) : ℂ) * Complex.I) := by
  have hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb₁
  have hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb₂
  rw [lctKernel1D_mul_eq hb₁' hb₂' (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd) p,
    sl2_inv_zero_zero, sl2_inv_zero_one, sl2_inv_one_one,
    sl2_inv_zero_zero, sl2_inv_zero_one, sl2_inv_one_one,
    lctPhaseFactor_neg hb₁, lctPhaseFactor_neg hb₂, abs_neg, abs_neg]
  have h1 : -((A₁ 0 1 * ξ.fst * (p.1 / -A₁ 0 1) + A₂ 0 1 * ξ.snd * (p.2 / -A₂ 0 1))) =
      p.1 * ξ.fst + p.2 * ξ.snd := by field_simp [hb₁, hb₂]; ring
  have h2 : Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * -A₁ 0 1) +
        A₂ 0 0 * p.2 ^ 2 / (2 * -A₂ 0 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) := by
    congr 1; push_cast; ring
  have h3 : Complex.exp (((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * -A₁ 0 1) +
        A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * -A₂ 0 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) := by
    congr 1; push_cast; ring
  have hexpm : Complex.exp (-(((A₁ 0 1 * ξ.fst * (p.1 / -A₁ 0 1) +
        A₂ 0 1 * ξ.snd * (p.2 / -A₂ 0 1) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((p.1 * ξ.fst + p.2 * ξ.snd : ℝ) : ℂ) * Complex.I) := by
    congr 1; rw [← neg_mul, ← Complex.ofReal_neg, h1]
  rw [h2, h3, hexpm, mul_inv]; ring

/-- Almost-everywhere inverse-matrix inversion for `lct2D`: when `f ∈ L¹(ℝ × ℝ, ℂ)` and
`lct2D A₁ A₂ f ∈ L¹(ℝ × ℝ, ℂ)` with `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`,
`lct2D A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) =ᵐ[volume] f`. -/
theorem lct2D_inv_ae {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hf : Integrable f volume) (hF : Integrable (lct2D A₁ A₂ f) volume) :
    lct2D A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) =ᵐ[volume] f := by
  have hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb₁
  have hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb₂
  let f₀ : WithLp 2 (ℝ × ℝ) → ℂ := fun p ↦
    Complex.exp (((A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) +
      A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * f (p.fst, p.snd)
  have hf₀_int : Integrable f₀ volume := by
    have hf' : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * f p) volume :=
      hf.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
        (.of_forall fun p ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact ((WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).integrable_comp_emb
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.measurableEmbedding).mpr hf'
  let c₀ : ℂ := lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1) *
    ((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hc₀_ne : c₀ ≠ 0 := by
    have ha₁ : ((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hb₁) _).ne'
    have ha₂ : ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hb₂) _).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (lctPhaseFactor_ne_zero hb₁)
      (lctPhaseFactor_ne_zero hb₂)) ha₁) ha₂
  have hg_eq : ∀ ξ : WithLp 2 (ℝ × ℝ),
      bochnerFourier f₀ ξ = c₀⁻¹ *
        (Complex.exp (-(((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        lct2D A₁ A₂ f (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd)) := fun ξ ↦ by
    have hL := lct2D_eq_chirp_bochnerFourier hb₁ hb₂ f (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd)
    rw [mul_div_cancel_left₀ _ hb₁, mul_div_cancel_left₀ _ hb₂] at hL
    have hto : WithLp.toLp 2 (ξ.fst, ξ.snd) = ξ := rfl
    rw [hto] at hL
    have hL' : lct2D A₁ A₂ f (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd) =
        c₀ * Complex.exp (((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
        bochnerFourier f₀ ξ := by simpa only [c₀, f₀] using hL
    have hexp :
        Complex.exp (-(((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hL']
    calc bochnerFourier f₀ ξ
        = (c₀⁻¹ * c₀) * (Complex.exp _ * Complex.exp _) * bochnerFourier f₀ ξ := by
          rw [inv_mul_cancel₀ hc₀_ne, hexp, one_mul, one_mul]
      _ = _ := by ring
  let S_inv : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ ↦ A₁ 0 1 • x) (fun y : ℝ ↦ A₂ 0 1 • y)
  have hS_meas : Measurable S_inv :=
    (measurable_const_smul (A₁ 0 1)).prodMap (measurable_const_smul (A₂ 0 1))
  have hmap_inv : Measure.map S_inv (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (|(A₁ 0 1)⁻¹| * |(A₂ 0 1)⁻¹|) • volume := by
    simpa only [S_inv, inv_inv] using map_prod_smul_volume (inv_ne_zero hb₁) (inv_ne_zero hb₂)
  have hF_comp : Integrable (fun ξ : WithLp 2 (ℝ × ℝ) ↦
      lct2D A₁ A₂ f (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd)) volume := by
    have hF_map : Integrable (lct2D A₁ A₂ f) (Measure.map S_inv volume) := by
      rw [hmap_inv]; exact hF.smul_measure ENNReal.ofReal_ne_top
    have hF_aesm : AEStronglyMeasurable (lct2D A₁ A₂ f) (Measure.map S_inv volume) := by
      rw [hmap_inv]; exact hF.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
    have hF_r2 : Integrable (fun ξ : ℝ × ℝ ↦ lct2D A₁ A₂ f (A₁ 0 1 * ξ.1, A₂ 0 1 * ξ.2))
        (volume : Measure (ℝ × ℝ)) :=
      ((integrable_map_measure hF_aesm hS_meas.aemeasurable).mp hF_map).congr
        (.of_forall fun ξ ↦ by simp only [Function.comp_apply, S_inv, smul_eq_mul]; rfl)
    exact ((WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).integrable_comp_emb
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.measurableEmbedding).mpr hF_r2
  have hg_int : Integrable (bochnerFourier f₀) volume := by
    rw [show bochnerFourier f₀ = fun ξ : WithLp 2 (ℝ × ℝ) ↦ c₀⁻¹ *
        (Complex.exp (-(((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        lct2D A₁ A₂ f (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd)) from funext hg_eq]
    refine (hF_comp.norm.const_mul ‖c₀⁻¹‖).mono'
      ((Continuous.aestronglyMeasurable continuous_const).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hF_comp.aestronglyMeasurable))
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      one_mul]
  have hF_four : Integrable (𝓕 f₀) volume := integrable_fourier_of_bochnerFourier hg_int
  have hinv_f₀ : 𝓕⁻ (𝓕 f₀) =ᵐ[volume] f₀ := by
    have hdist : 𝓕 ((hf₀_int.toL1 f₀ : Lp ℂ 1 (volume : Measure (WithLp 2 (ℝ × ℝ)))) :
          𝓢'(WithLp 2 (ℝ × ℝ), ℂ)) =
        (hF_four.toL1 (𝓕 f₀) : Lp ℂ 1 (volume : Measure (WithLp 2 (ℝ × ℝ)))) := by
      ext φ
      rw [Lp.fourier_toTemperedDistribution_apply (hf₀_int.toL1 f₀) hf₀_int hf₀_int.coeFn_toL1 φ,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hF_four.coeFn_toL1.mono fun _ hx ↦ by dsimp only; rw [hx])
    filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hdist, hf₀_int.coeFn_toL1] with p hp hpo
    rw [← Real.fourierInv_congr_ae hF_four.coeFn_toL1 p, ← hp, hpo]
  have hboch_inv : ∀ p : ℝ × ℝ,
      lct2D A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) p =
        Complex.exp (-(((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
          𝓕⁻ (𝓕 f₀) (WithLp.toLp 2 p) := fun p ↦ by
    rw [lct2D_apply_of_ne_zero hb₁' hb₂']
    let K : ℝ × ℝ → ℂ := fun w ↦
      lct2D A₁ A₂ f w * lctKernel1D A₁⁻¹ w.1 p.1 * lctKernel1D A₂⁻¹ w.2 p.2
    have hK_int : Integrable K volume := integrable_lct2DIntegrand hb₁' hb₂' hF p
    have hK_map : AEStronglyMeasurable K (Measure.map S_inv volume) := by
      rw [hmap_inv]; exact hK_int.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
    have hmap_int : ∫ w : ℝ × ℝ, K w = (|A₁ 0 1| * |A₂ 0 1|) • ∫ ξ : ℝ × ℝ, K (S_inv ξ) := by
      have hm := integral_map hS_meas.aemeasurable hK_map
      have hpos : 0 < |(A₁ 0 1)⁻¹| * |(A₂ 0 1)⁻¹| :=
        mul_pos (abs_pos.mpr (inv_ne_zero hb₁)) (abs_pos.mpr (inv_ne_zero hb₂))
      rw [hmap_inv, integral_smul_measure, ENNReal.toReal_ofReal hpos.le, abs_inv, abs_inv] at hm
      have hmul1 : (|A₁ 0 1| * |A₂ 0 1|) * (|A₁ 0 1|⁻¹ * |A₂ 0 1|⁻¹) = 1 := by
        field_simp [abs_ne_zero.mpr hb₁, abs_ne_zero.mpr hb₂]
      calc ∫ w : ℝ × ℝ, K w
          = (|A₁ 0 1| * |A₂ 0 1|) • ((|A₁ 0 1|⁻¹ * |A₂ 0 1|⁻¹) • ∫ w : ℝ × ℝ, K w) := by
            rw [smul_smul, hmul1, one_smul]
        _ = (|A₁ 0 1| * |A₂ 0 1|) • ∫ ξ : ℝ × ℝ, K (S_inv ξ) := by rw [hm]
    have hlp_int : ∫ ξ : ℝ × ℝ, K (S_inv ξ) =
        ∫ ξ : WithLp 2 (ℝ × ℝ), K (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd) := by
      rw [← integral_withLp_prod_real (fun ξ : ℝ × ℝ ↦ K (S_inv ξ))]
      simp only [S_inv, smul_eq_mul]; rfl
    rw [hmap_int, hlp_int, Complex.real_smul, fourierInv_fourier_eq_bochnerFourier_inv f₀ p,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [K]
    rw [mul_assoc (lct2D A₁ A₂ f _), lct2D_inv_kernel_mul_eq hb₁ hb₂ p ξ, hg_eq,
      Complex.ofReal_mul]
    have h_abs (b : ℝ) (hb : b ≠ 0) : ((|b| : ℝ) : ℂ) * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)⁻¹ := by
      have hp := abs_pos.mpr hb
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
      rw [← Real.rpow_neg hp.le, neg_neg]; nth_rw 1 [← Real.rpow_one |b|]
      rw [← Real.rpow_add hp]; norm_num
    have hc0 : ((|A₁ 0 1| : ℝ) : ℂ) * ((|A₂ 0 1| : ℝ) : ℂ) *
        (((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        (((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹ := by
      rw [mul_inv, ← h_abs _ hb₁, ← h_abs _ hb₂]; ring
    calc _ = (((|A₁ 0 1| : ℝ) : ℂ) * ((|A₂ 0 1| : ℝ) : ℂ) *
            (((|A₁ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|A₂ 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
            ((lctPhaseFactor (A₁ 0 1) * lctPhaseFactor (A₂ 0 1))⁻¹ * ((2 * π : ℝ) : ℂ)⁻¹ *
              Complex.exp (-(((A₁ 1 1 * (A₁ 0 1 * ξ.fst) ^ 2 / (2 * A₁ 0 1) +
                A₂ 1 1 * (A₂ 0 1 * ξ.snd) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (-(((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
                A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((p.1 * ξ.fst + p.2 * ξ.snd : ℝ) : ℂ) * Complex.I) *
              lct2D A₁ A₂ f (A₁ 0 1 * ξ.fst, A₂ 0 1 * ξ.snd)) := by ring
      _ = _ := by rw [hc0]; dsimp only [c₀]; simp only [mul_inv]; ring
  filter_upwards [(WithLp.volume_preserving_toLp ℝ ℝ).quasiMeasurePreserving.ae_eq_comp hinv_f₀]
    with p hp
  dsimp only [Function.comp_apply] at hp
  rw [hboch_inv p, hp]
  dsimp only [f₀]
  have hp1 : (WithLp.toLp 2 p).fst = p.1 := rfl
  have hp2 : (WithLp.toLp 2 p).snd = p.2 := rfl
  rw [hp1, hp2, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Pointwise inverse-matrix inversion for `lct2D`: if `f : ℝ × ℝ → ℂ` is continuous and
integrable with `lct2D A₁ A₂ f` integrable and `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`, then
`lct2D A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) p = f p` for every `p : ℝ × ℝ`. -/
theorem lct2D_inv_of_continuous {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f : ℝ × ℝ → ℂ} (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (lct2D A₁ A₂ f) volume) (p : ℝ × ℝ) :
    lct2D A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) p = f p := by
  have hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb₁
  have hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb₂
  exact congrFun (((continuous_lct2D hb₁' hb₂' hF).ae_eq_iff_eq volume hcont).mp
    (lct2D_inv_ae hb₁ hb₂ hf hF)) p

/-- Exact left inversion `lct2DSchwartz A₁⁻¹ A₂⁻¹ _ _ (lct2DSchwartz A₁ A₂ _ _ f) = f` on
`𝓢(ℝ × ℝ, ℂ)` when `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`. -/
theorem lct2DSchwartz_inv_comp_of_ne_zero {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa [sl2_inv_zero_one] using neg_ne_zero.mpr hb₁)
    (hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa [sl2_inv_zero_one] using neg_ne_zero.mpr hb₂)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    lct2DSchwartz A₁⁻¹ A₂⁻¹ hb₁' hb₂' (lct2DSchwartz A₁ A₂ hb₁ hb₂ f) = f := by
  ext p
  rw [lct2DSchwartz_apply_of_ne_zero hb₁' hb₂']
  have hF_eq : (⇑(lct2DSchwartz A₁ A₂ hb₁ hb₂ f) : ℝ × ℝ → ℂ) = lct2D A₁ A₂ f :=
    funext fun w ↦ lct2DSchwartz_apply_of_ne_zero hb₁ hb₂ f w
  have hF_int : Integrable (lct2D A₁ A₂ f) volume := by
    rw [← hF_eq]; exact (lct2DSchwartz A₁ A₂ hb₁ hb₂ f).integrable
  rw [hF_eq]
  exact lct2D_inv_of_continuous hb₁ hb₂ f.continuous f.integrable hF_int p

/-- Inverse evaluation of `lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂` on `𝓢(ℝ × ℝ, ℂ)`. -/
theorem lct2DSchwartzEquiv_symm_apply_of_ne_zero {A₁ A₂ : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa [sl2_inv_zero_one] using neg_ne_zero.mpr hb₁)
    (hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa [sl2_inv_zero_one] using neg_ne_zero.mpr hb₂)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    (lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂).symm f = lct2DSchwartz A₁⁻¹ A₂⁻¹ hb₁' hb₂' f :=
  (lct2DSchwartzEquiv A₁ A₂ hb₁ hb₂).injective <| by
    rw [ContinuousLinearEquiv.apply_symm_apply, lct2DSchwartzEquiv_apply]
    have hb₁'' : (A₁⁻¹⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa using hb₁
    have hb₂'' : (A₂⁻¹⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa using hb₂
    simpa only [inv_inv] using (lct2DSchwartz_inv_comp_of_ne_zero hb₁' hb₂' hb₁'' hb₂'' f).symm

/-- On `Lp ℂ 2 (volume : Measure (ℝ × ℝ))`, `(lct2DLIE A₁ A₂ hb₁ hb₂).symm` equals
`lct2DLIE A₁⁻¹ A₂⁻¹ _ _` when `A₁ 0 1 ≠ 0` and `A₂ 0 1 ≠ 0`. -/
theorem lct2DLIE_symm_eq_inv_of_ne_zero {A₁ A₂ : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (A₁⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa [sl2_inv_zero_one] using neg_ne_zero.mpr hb₁)
    (hb₂' : (A₂⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by simpa [sl2_inv_zero_one] using neg_ne_zero.mpr hb₂) :
    (lct2DLIE A₁ A₂ hb₁ hb₂).symm = lct2DLIE A₁⁻¹ A₂⁻¹ hb₁' hb₂' :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz2D (lct2DLIE A₁ A₂ hb₁ hb₂).symm.continuous
    (lct2DLIE A₁⁻¹ A₂⁻¹ hb₁' hb₂').continuous fun φ ↦ by
      rw [lct2DLIE_symm_toLp, lct2DSchwartzEquiv_symm_apply_of_ne_zero hb₁ hb₂ hb₁' hb₂',
        lct2DLIE_toLp]

/-! ### Special cases and non-vacuity witnesses -/

section Witnesses

/-- In the Fourier specialization `Aᵢ 0 0 = 0`, `Aᵢ 0 1 = 1`, `Aᵢ 1 1 = 0`, `lct2DSchwartz`
reduces to `-i` times the 2D unitary angular Fourier transform. -/
theorem lct2DSchwartz_fourier_eq {A₁ A₂ : SL(2, ℝ)}
    (h100 : A₁ 0 0 = 0) (h101 : A₁ 0 1 = 1) (h111 : A₁ 1 1 = 0)
    (h200 : A₂ 0 0 = 0) (h201 : A₂ 0 1 = 1) (h211 : A₂ 1 1 = 0)
    (hb₁ : A₁ 0 1 ≠ 0 := by rw [h101]; exact one_ne_zero)
    (hb₂ : A₂ 0 1 ≠ 0 := by rw [h201]; exact one_ne_zero)
    (f : 𝓢(ℝ × ℝ, ℂ)) (w : ℝ × ℝ) :
    lct2DSchwartz A₁ A₂ hb₁ hb₂ f w =
      -Complex.I * bochnerFourier (fun p : WithLp 2 (ℝ × ℝ) ↦ f (p.fst, p.snd))
        (WithLp.toLp 2 w) := by
  rw [lct2DSchwartz_apply_of_ne_zero hb₁ hb₂, lct2D_eq_chirp_bochnerFourier hb₁ hb₂]
  simp only [h100, h101, h111, h200, h201, h211, abs_one, Real.one_rpow, Complex.ofReal_one,
    mul_one, one_mul, zero_mul, zero_div, add_zero, Complex.ofReal_zero, Complex.exp_zero, div_one]
  rw [lctPhaseFactor_of_pos one_pos, ← Complex.exp_add,
    show -(((π / 4 : ℝ) : ℂ) * Complex.I) + -(((π / 4 : ℝ) : ℂ) * Complex.I) =
      -((π / 2 : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Non-vacuity witness: the quarter-turn matrices `(J, J)` in `SL(2, ℝ)` satisfy the Fourier
special-case hypotheses. -/
theorem exists_fourier2D_canonical_matrices :
    ∃ A₁ A₂ : SL(2, ℝ),
      A₁ 0 0 = 0 ∧ A₁ 0 1 = 1 ∧ A₁ 1 1 = 0 ∧
      A₂ 0 0 = 0 ∧ A₂ 0 1 = 1 ∧ A₂ 1 1 = 0 :=
  let J : SL(2, ℝ) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩
  ⟨J, J, by simp [J], by simp [J], by simp [J], by simp [J], by simp [J], by simp [J]⟩

/-- Non-vacuity witness for `lct2D_inv_of_continuous` and `memLp_lct2D_two`: there exist
nondegenerate `A₁, A₂ : SL(2, ℝ)` and a continuous `f ∈ L¹(ℝ × ℝ, ℂ) ∩ L²(ℝ × ℝ, ℂ)` with
`f (0, 0) ≠ 0`, `lct2D A₁ A₂ f ∈ L¹(ℝ × ℝ, ℂ) ∩ L²(ℝ × ℝ, ℂ)`, and
`lct2D A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) = f`. -/
theorem exists_nonzero_lct2D_inv :
    ∃ (A₁ A₂ : SL(2, ℝ)) (_ : A₁ 0 1 ≠ 0) (_ : A₂ 0 1 ≠ 0) (f : ℝ × ℝ → ℂ),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ f (0, 0) ≠ 0 ∧
        Integrable (lct2D A₁ A₂ f) volume ∧
        lct2D A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) (0, 0) = f (0, 0) := by
  let J : SL(2, ℝ) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩
  have hJ : J 0 1 ≠ 0 := by simp [J]
  let g1 : ℝ → ℂ := fun x ↦ (Real.exp (-(x ^ 2) / 2) : ℂ)
  let f : ℝ × ℝ → ℂ := fun p ↦ g1 p.1 * g1 p.2
  have hg1_cont : Continuous g1 := by dsimp only [g1]; fun_prop
  have hg1_int : Integrable g1 volume := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    exact (Complex.ofRealCLM.integrable_comp h1).congr (.of_forall fun x ↦ by
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply, g1]; congr 2; ring)
  have hf_int : Integrable f volume := by
    rw [Measure.volume_eq_prod]; exact hg1_int.mul_prod hg1_int
  have hf_mem : MemLp f 2 volume := by
    have hsq : Integrable (fun p : ℝ × ℝ ↦ ‖f p‖ ^ 2) volume := by
      have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      rw [Measure.volume_eq_prod]
      exact (h1.mul_prod h1).congr (.of_forall fun p ↦ by
        dsimp only [f, g1]
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul,
          ← Real.exp_nat_mul]
        congr 1 <;> congr 1 <;> ring)
    exact (memLp_two_iff_integrable_sq_norm hf_int.aestronglyMeasurable).mpr hsq
  have hF_eq : lct2D J J f = fun w : ℝ × ℝ ↦ -Complex.I * f w := by
    funext w
    rw [lct2D_eq_chirp_bochnerFourier hJ hJ]
    simp only [J, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_one,
      Real.one_rpow, Complex.ofReal_one, mul_one, one_mul, zero_mul, zero_div, add_zero,
      Complex.ofReal_zero, Complex.exp_zero, div_one]
    rw [lctPhaseFactor_of_pos one_pos, ← Complex.exp_add,
      show -(((π / 4 : ℝ) : ℂ) * Complex.I) + -(((π / 4 : ℝ) : ℂ) * Complex.I) =
        -((π / 2 : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have h1d (u : ℝ) : ∫ x : ℝ, Complex.exp (-(x * u : ℂ) * Complex.I) * g1 x =
        ((Real.sqrt (2 * π) : ℝ) : ℂ) * g1 u := by
      have hbg := bochnerFourier_gaussian_real (1 : ℂ) u
      rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one, neg_div,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Complex.real_smul,
        Complex.ofReal_inv] at hbg
      have heq : (fun x : ℝ ↦ Complex.exp (-(⟪x, u⟫_ℝ : ℂ) * Complex.I) •
          (Real.exp (-(x ^ 2) / 2) • (1 : ℂ))) =
          fun x : ℝ ↦ Complex.exp (-(x * u : ℂ) * Complex.I) * g1 x := by
        funext x
        rw [smul_eq_mul, Complex.real_smul, mul_one, RCLike.inner_apply, conj_trivial,
          mul_comm u x]
        simp only [g1, Complex.ofReal_mul]
      rw [heq] at hbg
      have hne : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
      calc ∫ x : ℝ, Complex.exp (-(x * u : ℂ) * Complex.I) * g1 x
          = ((Real.sqrt (2 * π) : ℝ) : ℂ) * (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
              ∫ x : ℝ, Complex.exp (-(x * u : ℂ) * Complex.I) * g1 x) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = ((Real.sqrt (2 * π) : ℝ) : ℂ) * g1 u := by
            rw [hbg]; simp [g1, Complex.real_smul]
    have hprod : ∫ p : ℝ × ℝ, Complex.exp (-(p.1 * w.1 + p.2 * w.2 : ℂ) * Complex.I) * f p =
        ((2 * π : ℝ) : ℂ) * f w := by
      have hsplit : ∫ p : ℝ × ℝ, Complex.exp (-(p.1 * w.1 + p.2 * w.2 : ℂ) * Complex.I) * f p =
          (∫ x : ℝ, Complex.exp (-(x * w.1 : ℂ) * Complex.I) * g1 x) *
            (∫ y : ℝ, Complex.exp (-(y * w.2 : ℂ) * Complex.I) * g1 y) := by
        rw [Measure.volume_eq_prod, ← integral_prod_mul]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [f]
        rw [show Complex.exp (-(p.1 * w.1 + p.2 * w.2 : ℂ) * Complex.I) =
          Complex.exp (-(p.1 * w.1 : ℂ) * Complex.I) *
            Complex.exp (-(p.2 * w.2 : ℂ) * Complex.I) by rw [← Complex.exp_add]; congr 1; ring]
        ring
      have hsq : ((Real.sqrt (2 * π) : ℝ) : ℂ) * ((Real.sqrt (2 * π) : ℝ) : ℂ) =
          ((2 * π : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]
      rw [hsplit, h1d w.1, h1d w.2]
      calc _ = (((Real.sqrt (2 * π) : ℝ) : ℂ) * ((Real.sqrt (2 * π) : ℝ) : ℂ)) *
            (g1 w.1 * g1 w.2) := by ring
        _ = ((2 * π : ℝ) : ℂ) * f w := by rw [hsq]
    have hboch : bochnerFourier (fun p : WithLp 2 (ℝ × ℝ) ↦ f (p.fst, p.snd))
        (WithLp.toLp 2 w) = f w := by
      rw [bochnerFourier_def, finrank_withLp_prod_real, two_pi_rpow_neg_two, Complex.real_smul,
        Complex.ofReal_inv]
      have heq_lp : (fun p : WithLp 2 (ℝ × ℝ) ↦
          Complex.exp (-(⟪p, WithLp.toLp 2 w⟫_ℝ : ℂ) * Complex.I) • f (p.fst, p.snd)) =
          fun p : WithLp 2 (ℝ × ℝ) ↦
            Complex.exp (-(p.ofLp.1 * w.1 + p.ofLp.2 * w.2 : ℂ) * Complex.I) * f p.ofLp := by
        funext p; rw [smul_eq_mul, WithLp.prod_inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
      have hne : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      rw [heq_lp, integral_withLp_prod_real
        (fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 * w.1 + p.2 * w.2 : ℂ) * Complex.I) * f p),
        hprod, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hboch]
  have hF_int : Integrable (lct2D J J f) volume := by
    rw [hF_eq]; exact hf_int.const_mul (-Complex.I)
  refine ⟨J, J, hJ, hJ, f, (hg1_cont.comp continuous_fst).mul (hg1_cont.comp continuous_snd),
    hf_int, hf_mem, by simp [f, g1], hF_int, lct2D_inv_of_continuous hJ hJ
      ((hg1_cont.comp continuous_fst).mul (hg1_cont.comp continuous_snd)) hf_int hF_int (0, 0)⟩

end Witnesses

end PlancherelAndInversion

end MeasureTheory

end
