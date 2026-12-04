module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceBootstrapStep

import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Spectral Domain Constants, Vertical Lattice, and Deterministic Self-Consistent Closure

Under standard Lean axioms, deterministic foundations for the vertical continuity descent on
sample covariance
resolvents:

* Uniform spectral-domain constants (`mpTopIm`, `mpMaxNorm`, `mpMaxStieltjes`, `mpMinStieltjes`,
  `mpCoarseThresh`) together with strict-positivity and monotonicity helpers.
* Bundled Stieltjes, control-parameter, and stability-denominator bounds (`mpDomainBounds`,
  `mpControl_le_rpow`, `norm_mpStieltjesScaled_le_inv_im`, `mpControl_antitone_im`,
  `norm_mpStabilityDenom_step_le`).
* Vertical lattice `mpVerticalGrid` descending from `mpTopIm γMax τ` to `η_end` with step
  `≤ n⁻⁴`, plus `vertical_step_entry_diff_le` and `one_row_removed_diag_le_of_coarse`.
* Deterministic self-consistent closure lemmas at the large-`η` anchor
  (`mp_selfConsistent_closure_large_im`) and on the coarse entrywise region
  (`mp_selfConsistent_closure_coarse`), plus asymptotic absorption and finite union bounds.
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Uniform spectral domain constants and positivity helpers -/

section SpectralDomainConstants

/-- Large-imaginary anchor height `η_top(γMax, τ) = max (τ⁻¹) (16 (1 + γMax + τ⁻¹))`. -/
def mpTopIm (γMax τ : ℝ) : ℝ :=
  max τ⁻¹ (16 * (1 + γMax + τ⁻¹))

/-- Definitional expansion of `ProbabilityTheory.mpTopIm`. -/
theorem mpTopIm_def (γMax τ : ℝ) :
    mpTopIm γMax τ = max τ⁻¹ (16 * (1 + γMax + τ⁻¹)) := by rfl

/-- Uniform upper norm bound `W_max(γMax, τ) = 2 * mpTopIm γMax τ` on vertical segments. -/
def mpMaxNorm (γMax τ : ℝ) : ℝ :=
  2 * mpTopIm γMax τ

/-- Definitional expansion of `ProbabilityTheory.mpMaxNorm`. -/
theorem mpMaxNorm_def (γMax τ : ℝ) :
    mpMaxNorm γMax τ = 2 * mpTopIm γMax τ := by rfl

/-- Uniform upper bound `C_m(γMin, τ) = (1 + (√γMin)⁻¹) / τ` on `‖mpStieltjesScaled 1 γ w‖`. -/
def mpMaxStieltjes (γMin τ : ℝ) : ℝ :=
  (1 + (Real.sqrt γMin)⁻¹) / τ

/-- Definitional expansion of `ProbabilityTheory.mpMaxStieltjes`. -/
theorem mpMaxStieltjes_def (γMin τ : ℝ) :
    mpMaxStieltjes γMin τ = (1 + (Real.sqrt γMin)⁻¹) / τ := by rfl

/-- Uniform lower bound `c_m(γMax, τ) = (mpMaxNorm γMax τ + 1 + √γMax)⁻¹` on
`‖mpStieltjesScaled 1 γ w‖`. -/
def mpMinStieltjes (γMax τ : ℝ) : ℝ :=
  (mpMaxNorm γMax τ + 1 + Real.sqrt γMax)⁻¹

/-- Definitional expansion of `ProbabilityTheory.mpMinStieltjes`. -/
theorem mpMinStieltjes_def (γMax τ : ℝ) :
    mpMinStieltjes γMax τ = (mpMaxNorm γMax τ + 1 + Real.sqrt γMax)⁻¹ := by rfl

/-- Coarse entrywise error threshold guaranteeing `‖G_{ii}‖ ∈ [c_m / 2, 2 C_m]` and
`‖A₀‖ ≥ (2 C_m)⁻¹`. -/
def mpCoarseThresh (γMin γMax τ : ℝ) : ℝ :=
  min (mpMinStieltjes γMax τ / 2)
    ((2 * mpMaxStieltjes γMin τ * γMax * mpMaxNorm γMax τ)⁻¹) / 2

/-- Definitional expansion of `ProbabilityTheory.mpCoarseThresh`. -/
theorem mpCoarseThresh_def (γMin γMax τ : ℝ) :
    mpCoarseThresh γMin γMax τ =
      min (mpMinStieltjes γMax τ / 2)
        ((2 * mpMaxStieltjes γMin τ * γMax * mpMaxNorm γMax τ)⁻¹) / 2 := by rfl

/-- Number of vertical lattice steps `K(γMax, τ, n) = ⌈η_top · n⁴⌉ + 1`. -/
def mpVerticalSteps (γMax τ : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (mpTopIm γMax τ * (n : ℝ) ^ 4) + 1

/-- Definitional expansion of `ProbabilityTheory.mpVerticalSteps`. -/
theorem mpVerticalSteps_def (γMax τ : ℝ) (n : ℕ) :
    mpVerticalSteps γMax τ n = Nat.ceil (mpTopIm γMax τ * (n : ℝ) ^ 4) + 1 := by rfl

/-- Vertical lattice point `w_k = E + i η_k` linearly interpolating from `η_top` (`k = 0`) down
to `η_end` (`k = K`). -/
def mpVerticalGrid (E η_end γMax τ : ℝ) (n k : ℕ) : ℂ :=
  (E : ℂ) +
    ((mpTopIm γMax τ -
      ((k : ℝ) / (mpVerticalSteps γMax τ n : ℝ)) * (mpTopIm γMax τ - η_end) : ℝ) : ℂ) * I

/-- Definitional expansion of `ProbabilityTheory.mpVerticalGrid`. -/
theorem mpVerticalGrid_def (E η_end γMax τ : ℝ) (n k : ℕ) :
    mpVerticalGrid E η_end γMax τ n k =
      (E : ℂ) +
        ((mpTopIm γMax τ -
          ((k : ℝ) / (mpVerticalSteps γMax τ n : ℝ)) *
            (mpTopIm γMax τ - η_end) : ℝ) : ℂ) * I := by rfl

/-- The real part of every vertical lattice point `mpVerticalGrid E η_end γMax τ n k` is `E`. -/
@[simp] theorem mpVerticalGrid_re (E η_end γMax τ : ℝ) (n k : ℕ) :
    (mpVerticalGrid E η_end γMax τ n k).re = E := by
  rw [mpVerticalGrid_def]; simp

/-- The top anchor of the vertical lattice is `E + i · mpTopIm γMax τ`. -/
@[simp] theorem mpVerticalGrid_zero (E η_end γMax τ : ℝ) (n : ℕ) :
    mpVerticalGrid E η_end γMax τ n 0 = (E : ℂ) + (mpTopIm γMax τ : ℂ) * I := by
  rw [mpVerticalGrid_def]; simp

/-- Strict positivity and lower bound `16 (1 + γMax + τ⁻¹) ≤ mpTopIm γMax τ`. -/
theorem mpTopIm_pos {γMax τ : ℝ} (hγMax : 0 < γMax) (hτ : 0 < τ) : 0 < mpTopIm γMax τ := by
  rw [mpTopIm_def]
  have : 0 < τ⁻¹ := inv_pos.mpr hτ
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- `1 ≤ mpMaxNorm γMax τ` whenever `0 < γMax` and `0 < τ`. -/
theorem one_le_mpMaxNorm {γMax τ : ℝ} (hγMax : 0 < γMax) (hτ : 0 < τ) :
    1 ≤ mpMaxNorm γMax τ := by
  rw [mpMaxNorm_def, mpTopIm_def]
  have h1 : 16 * (1 + γMax + τ⁻¹) ≤ max τ⁻¹ (16 * (1 + γMax + τ⁻¹)) := le_max_right _ _
  have : 0 < τ⁻¹ := inv_pos.mpr hτ
  linarith

/-- Strict positivity of `mpMaxNorm γMax τ`. -/
theorem mpMaxNorm_pos {γMax τ : ℝ} (hγMax : 0 < γMax) (hτ : 0 < τ) : 0 < mpMaxNorm γMax τ :=
  lt_of_lt_of_le one_pos (one_le_mpMaxNorm hγMax hτ)

/-- Strict positivity of `mpMaxStieltjes γMin τ`. -/
theorem mpMaxStieltjes_pos {γMin τ : ℝ} (hγMin : 0 < γMin) (hτ : 0 < τ) :
    0 < mpMaxStieltjes γMin τ := by
  rw [mpMaxStieltjes_def]; positivity

/-- Strict positivity of `mpMinStieltjes γMax τ`. -/
theorem mpMinStieltjes_pos {γMax τ : ℝ} (hγMax : 0 < γMax) (hτ : 0 < τ) :
    0 < mpMinStieltjes γMax τ := by
  rw [mpMinStieltjes_def]
  exact inv_pos.mpr (by linarith [mpMaxNorm_pos hγMax hτ, Real.sqrt_nonneg γMax])

/-- Strict positivity of `mpCoarseThresh γMin γMax τ`. -/
theorem mpCoarseThresh_pos {γMin γMax τ : ℝ} (hγMin : 0 < γMin) (hγMax : 0 < γMax) (hτ : 0 < τ) :
    0 < mpCoarseThresh γMin γMax τ := by
  rw [mpCoarseThresh_def]
  have h1 := mpMinStieltjes_pos hγMax hτ
  have h2 := mpMaxStieltjes_pos hγMin hτ
  have h3 := mpMaxNorm_pos hγMax hτ
  positivity

/-- Trivial upper bound `‖mpStieltjesScaled 1 γ w‖ ≤ w.im⁻¹` on `ℂ₊`. -/
theorem norm_mpStieltjesScaled_le_inv_im {γ : ℝ} {w : ℂ} (hw : 0 < w.im) :
    ‖mpStieltjesScaled 1 γ w‖ ≤ w.im⁻¹ := by
  rw [mpStieltjesScaled_one, mpStieltjes_def]
  have h := MeasureTheory.norm_resolventTransform_le
    (μ := TauCeti.Probability.marchenkoPastur γ.toNNReal) hw.ne'
  rw [abs_of_pos hw, probReal_univ, mul_one] at h
  exact h

/-- `mpControl 1 γ n (E + i η)` is antitone in `η > 0`. -/
theorem mpControl_antitone_im {γ : ℝ} (n : ℕ) (E : ℝ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁)
    (hle : η₁ ≤ η₂) :
    mpControl 1 γ n ((E : ℂ) + (η₂ : ℂ) * I) ≤ mpControl 1 γ n ((E : ℂ) + (η₁ : ℂ) * I) := by
  rw [mpControl_def, mpControl_def]
  have him1 : ((E : ℂ) + (η₁ : ℂ) * I).im = η₁ := by simp
  have him2 : ((E : ℂ) + (η₂ : ℂ) * I).im = η₂ := by simp
  rw [him1, him2]
  have hdiv := im_mpStieltjesScaled_div_im_antitone (σ := 1) (γ := γ) one_pos E hη₁ hle
  have hsqrt : Real.sqrt ((mpStieltjesScaled 1 γ ((E : ℂ) + (η₂ : ℂ) * I)).im / ((n : ℝ) * η₂)) ≤
      Real.sqrt ((mpStieltjesScaled 1 γ ((E : ℂ) + (η₁ : ℂ) * I)).im / ((n : ℝ) * η₁)) := by
    refine Real.sqrt_le_sqrt ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right hdiv hn_pos.le
  have hinv : ((n : ℝ) * η₂)⁻¹ ≤ ((n : ℝ) * η₁)⁻¹ := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      exact inv_anti₀ (mul_pos hn_pos hη₁) (mul_le_mul_of_nonneg_left hle hn_pos.le)
  exact add_le_add hsqrt hinv

/-- Multiplicative step bound for `‖mpStabilityDenom 1 γ (E + i η)‖`: moving up from `η₂` to
`η₁ ≥ η₂` increases `‖Δ‖` by at most `1 + (η₁ - η₂) / η₂`. -/
theorem norm_mpStabilityDenom_step_le {γ : ℝ} (hγ : 0 ≤ γ) (E : ℝ) {η₁ η₂ : ℝ}
    (hη₂ : 0 < η₂) (hle : η₂ ≤ η₁) :
    ‖mpStabilityDenom 1 γ ((E : ℂ) + (η₁ : ℂ) * I)‖ ≤
      (1 + (η₁ - η₂) / η₂) * ‖mpStabilityDenom 1 γ ((E : ℂ) + (η₂ : ℂ) * I)‖ := by
  have hη₁ : 0 < η₁ := hη₂.trans_le hle
  have him1 : 0 < ((E : ℂ) + (η₁ : ℂ) * I).im := by simpa using hη₁
  have him2 : 0 < ((E : ℂ) + (η₂ : ℂ) * I).im := by simpa using hη₂
  rw [norm_mpStabilityDenom one_pos hγ him1, norm_mpStabilityDenom one_pos hγ him2]
  have hfac (a : ℝ) : ‖((E : ℂ) + (η₁ : ℂ) * I) - (a : ℂ)‖ ≤
      (1 + (η₁ - η₂) / η₂) * ‖((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ)‖ := by
    have hdiff : ((E : ℂ) + (η₁ : ℂ) * I) - (a : ℂ) =
        (((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ)) + (((η₁ - η₂ : ℝ) : ℂ) * I) := by
      push_cast; ring
    have htri := norm_add_le (((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ)) (((η₁ - η₂ : ℝ) : ℂ) * I)
    rw [← hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hle)] at htri
    have hge : η₂ ≤ ‖((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ)‖ := by
      have h := Complex.im_le_norm (((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ))
      simpa using h
    have hstep : η₁ - η₂ ≤ ((η₁ - η₂) / η₂) * ‖((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ)‖ := by
      calc η₁ - η₂ = ((η₁ - η₂) / η₂) * η₂ := by field_simp [hη₂.ne']
        _ ≤ ((η₁ - η₂) / η₂) * ‖((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hge (div_nonneg (sub_nonneg.mpr hle) hη₂.le)
    linarith
  set a₁ := 1 ^ 2 * marchenkoPasturLowerEdge γ
  set a₂ := 1 ^ 2 * marchenkoPasturUpperEdge γ
  have hprod := mul_le_mul (hfac a₁) (hfac a₂) (norm_nonneg _) (by positivity)
  calc Real.sqrt (‖((E : ℂ) + (η₁ : ℂ) * I) - (a₁ : ℂ)‖ *
          ‖((E : ℂ) + (η₁ : ℂ) * I) - (a₂ : ℂ)‖)
      ≤ Real.sqrt (((1 + (η₁ - η₂) / η₂) ^ 2) *
          (‖((E : ℂ) + (η₂ : ℂ) * I) - (a₁ : ℂ)‖ *
          ‖((E : ℂ) + (η₂ : ℂ) * I) - (a₂ : ℂ)‖)) := by
        refine Real.sqrt_le_sqrt ?_; linarith
    _ = (1 + (η₁ - η₂) / η₂) *
          Real.sqrt (‖((E : ℂ) + (η₂ : ℂ) * I) - (a₁ : ℂ)‖ *
          ‖((E : ℂ) + (η₂ : ℂ) * I) - (a₂ : ℂ)‖) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Bundled uniform bounds on `mpStieltjesScaled 1 γ w`, `mpControl 1 γ n w`, and
`mpStabilityDenom 1 γ w` for `γ ∈ [γMin, γMax]` and `τ ≤ ‖w‖ ≤ mpMaxNorm γMax τ`. -/
theorem mpDomainBounds {γMin γMax τ γ : ℝ} {n : ℕ} {w : ℂ}
    (hγMin : 0 < γMin) (hγ_lo : γMin ≤ γ) (hγ_hi : γ ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hw_im : 0 < w.im)
    (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ) :
    let m := mpStieltjesScaled 1 γ w
    let d := ‖mpStabilityDenom 1 γ w‖
    let Ψ := mpControl 1 γ n w
    let C_m := mpMaxStieltjes γMin τ
    let c_m := mpMinStieltjes γMax τ
    ‖m‖ ≤ C_m ∧
    c_m ≤ ‖m‖ ∧
    c_m ^ 2 * w.im ≤ m.im ∧
    m.im ≤ C_m ^ 2 * d ∧
    (w * m).im ≤ (c_m⁻¹ ^ 2 / γMin) * m.im ∧
    c_m / Real.sqrt n ≤ Ψ ∧
    ((n : ℝ) * w.im)⁻¹ ≤ Ψ ∧
    Ψ ^ 2 ≤ (2 * C_m ^ 2 + 2) * (d / ((n : ℝ) * w.im) + ((n : ℝ) * w.im)⁻¹ ^ 2) := by
  intro m d Ψ C_m c_m
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hγMax : 0 < γMax := hγ.trans_le hγ_hi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hm_le : ‖m‖ ≤ C_m := by
    have h1 := norm_mpStieltjesScaled_le one_pos hγ hw_im
    refine h1.trans ?_
    dsimp only [C_m]; rw [mpMaxStieltjes_def]
    have hnum : 1 + (Real.sqrt γ)⁻¹ ≤ 1 + (Real.sqrt γMin)⁻¹ := by
      linarith [inv_anti₀ (Real.sqrt_pos.mpr hγMin) (Real.sqrt_le_sqrt hγ_lo)]
    exact div_le_div₀ (by positivity) hnum hτ.1 hw_lo
  have hm_inv_le : ‖m⁻¹‖ ≤ c_m⁻¹ := by
    have h1 := norm_inv_mpStieltjesScaled_le one_pos hγ hw_im
    rw [one_pow, one_mul] at h1
    refine h1.trans ?_
    dsimp only [c_m]; rw [mpMinStieltjes_def, inv_inv]
    linarith [Real.sqrt_le_sqrt hγ_hi]
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := im_mpStieltjesScaled_pos (σ := 1) (γ := γ) one_pos hw_im; simp [m, h0] at this
  have hm_ge : c_m ≤ ‖m‖ := by
    rw [norm_inv] at hm_inv_le
    exact (inv_le_inv₀ hm_pos hcm_pos).mp hm_inv_le
  have him_ge : c_m ^ 2 * w.im ≤ m.im := by
    have h1 := im_mpStieltjesScaled_ge one_pos hγ hw_im
    rw [one_pow, one_mul] at h1
    have hden_le : ‖w‖ + (1 + Real.sqrt γ) ≤ c_m⁻¹ := by
      dsimp only [c_m]; rw [mpMinStieltjes_def, inv_inv]; linarith [Real.sqrt_le_sqrt hγ_hi]
    have hden_pos : 0 < ‖w‖ + (1 + Real.sqrt γ) := by positivity
    calc c_m ^ 2 * w.im = w.im / (c_m⁻¹) ^ 2 := by rw [inv_pow, div_inv_eq_mul, mul_comm]
      _ ≤ w.im / (‖w‖ + (1 + Real.sqrt γ)) ^ 2 :=
          div_le_div_of_nonneg_left hw_im.le (sq_pos_of_pos hden_pos)
            (pow_le_pow_left₀ hden_pos.le hden_le 2)
      _ ≤ m.im := h1
  have him_le : m.im ≤ C_m ^ 2 * d := by
    have h1 := im_mpStieltjesScaled_le_mul_norm_denom one_pos hγ.le hw_im
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm_le 2)
      (norm_nonneg _))
  have hwm_im : (w * m).im ≤ (c_m⁻¹ ^ 2 / γMin) * m.im := by
    have h1 := im_one_add_mul_mpStieltjesScaled_le one_pos hγ.le hw_im
    rw [one_pow, one_mul, Complex.add_im, Complex.one_im, zero_add] at h1
    have hm_im_nn : 0 ≤ m.im := (im_mpStieltjesScaled_pos one_pos hw_im).le
    have h2 : γMin * (w * m).im ≤ c_m⁻¹ ^ 2 * m.im := by
      have hwm_nn : 0 ≤ (w * m).im := by
        have hpos := im_one_add_mul_mpStieltjesScaled_pos one_pos hγ.le hw_im
        rw [Complex.add_im, Complex.one_im, zero_add] at hpos
        exact hpos.le
      calc γMin * (w * m).im ≤ γ * (w * m).im := mul_le_mul_of_nonneg_right hγ_lo hwm_nn
        _ ≤ ‖m⁻¹‖ ^ 2 * m.im := h1
        _ ≤ c_m⁻¹ ^ 2 * m.im :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm_inv_le 2) hm_im_nn
    rw [div_mul_eq_mul_div, le_div_iff₀ hγMin]; linarith
  have hΨ_ge1 : c_m / Real.sqrt n ≤ Ψ := by
    dsimp only [Ψ]; rw [mpControl_def]
    have h1 : c_m / Real.sqrt n ≤ Real.sqrt (m.im / ((n : ℝ) * w.im)) := by
      have hsq : (c_m / Real.sqrt n) ^ 2 ≤ m.im / ((n : ℝ) * w.im) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le, div_le_div_iff₀ hn_pos (mul_pos hn_pos hw_im)]
        nlinarith [him_ge]
      exact (Real.le_sqrt (by positivity) (div_nonneg (im_mpStieltjesScaled_pos one_pos hw_im).le
        (mul_pos hn_pos hw_im).le)).mpr hsq
    linarith [inv_nonneg.mpr (mul_pos hn_pos hw_im).le]
  have hΨ_ge2 : ((n : ℝ) * w.im)⁻¹ ≤ Ψ := by
    dsimp only [Ψ]; rw [mpControl_def]; linarith [Real.sqrt_nonneg (m.im / ((n : ℝ) * w.im))]
  have hΨ_sq : Ψ ^ 2 ≤ (2 * C_m ^ 2 + 2) * (d / ((n : ℝ) * w.im) + ((n : ℝ) * w.im)⁻¹ ^ 2) := by
    dsimp only [Ψ]; rw [mpControl_def]
    have hsq2 : (Real.sqrt (m.im / ((n : ℝ) * w.im)) + ((n : ℝ) * w.im)⁻¹) ^ 2 ≤
        2 * (m.im / ((n : ℝ) * w.im)) + 2 * ((n : ℝ) * w.im)⁻¹ ^ 2 := by
      have hnn : 0 ≤ m.im / ((n : ℝ) * w.im) :=
        div_nonneg (im_mpStieltjesScaled_pos one_pos hw_im).le (mul_pos hn_pos hw_im).le
      nlinarith [sq_nonneg (Real.sqrt (m.im / ((n : ℝ) * w.im)) - ((n : ℝ) * w.im)⁻¹),
        Real.sq_sqrt hnn]
    have hterm1 : m.im / ((n : ℝ) * w.im) ≤ C_m ^ 2 * (d / ((n : ℝ) * w.im)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right him_le (mul_pos hn_pos hw_im).le
    nlinarith [div_nonneg (norm_nonneg (mpStabilityDenom 1 γ w)) (mul_pos hn_pos hw_im).le,
      sq_nonneg ((n : ℝ) * w.im)⁻¹]
  exact ⟨hm_le, hm_ge, him_ge, him_le, hwm_im, hΨ_ge1, hΨ_ge2, hΨ_sq⟩

/-- Upper bound `mpControl 1 γ n w ≤ (√C_m + 1) * n ^ (-τ / 2)` on the spectral domain
`n ^ (-1 + τ) ≤ w.im`. -/
theorem mpControl_le_rpow {γMin γMax τ γ : ℝ} {n : ℕ} {w : ℂ}
    (hγMin : 0 < γMin) (hγ_lo : γMin ≤ γ) (hγ_hi : γ ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hw_im : 0 < w.im)
    (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ)
    (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im) :
    mpControl 1 γ n w ≤ (Real.sqrt (mpMaxStieltjes γMin τ) + 1) * (n : ℝ) ^ (-τ / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbd := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn hw_im hw_lo hw_hi
  have hm_im_le : (mpStieltjesScaled 1 γ w).im ≤ mpMaxStieltjes γMin τ :=
    (Complex.im_le_norm _).trans hbd.1
  have hnη_ge : (n : ℝ) ^ τ ≤ (n : ℝ) * w.im := by
    calc (n : ℝ) ^ τ = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) + τ)) := by congr 1; ring
      _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + τ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
      _ ≤ (n : ℝ) * w.im := mul_le_mul_of_nonneg_left hη_lo hn_pos.le
  have hinv_le : ((n : ℝ) * w.im)⁻¹ ≤ (n : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos τ) hnη_ge
  have hpow_le : (n : ℝ) ^ (-τ) ≤ (n : ℝ) ^ (-τ / 2) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hτ.1])
  have hsqrt_le : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) ≤
      Real.sqrt (mpMaxStieltjes γMin τ) * (n : ℝ) ^ (-τ / 2) := by
    have hCm_nn : 0 ≤ mpMaxStieltjes γMin τ := (mpMaxStieltjes_pos hγMin hτ.1).le
    have hdiv : (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) ≤
        mpMaxStieltjes γMin τ * (n : ℝ) ^ (-τ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hm_im_le hinv_le (inv_nonneg.mpr (mul_pos hn_pos hw_im).le) hCm_nn
    calc Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im))
        ≤ Real.sqrt (mpMaxStieltjes γMin τ * (n : ℝ) ^ (-τ)) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (mpMaxStieltjes γMin τ) * Real.sqrt ((n : ℝ) ^ (-τ)) :=
          Real.sqrt_mul hCm_nn _
      _ = Real.sqrt (mpMaxStieltjes γMin τ) * (n : ℝ) ^ (-τ / 2) := by
          congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  rw [mpControl_def]
  linarith [hsqrt_le, hinv_le.trans hpow_le]

/-- Basic properties of the vertical lattice `mpVerticalGrid E η_end γMax τ n`:
endpoint values, step size `≤ n⁻⁴`, and uniform spectral-domain membership along the segment. -/
theorem mpVerticalGrid_props {E η_end γMax τ : ℝ} {n : ℕ}
    (hγMax : 0 < γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    (hE : |E| ≤ τ⁻¹) (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ η_end) (hη_hi : η_end ≤ τ⁻¹)
    (hnorm_lo : τ ≤ ‖(E : ℂ) + (η_end : ℂ) * I‖) :
    let K := mpVerticalSteps γMax τ n
    let w_g := mpVerticalGrid E η_end γMax τ n
    w_g 0 = (E : ℂ) + (mpTopIm γMax τ : ℂ) * I ∧
    w_g K = (E : ℂ) + (η_end : ℂ) * I ∧
    (∀ k ≤ K, η_end ≤ (w_g k).im ∧ (w_g k).im ≤ mpTopIm γMax τ ∧
      τ ≤ ‖w_g k‖ ∧ ‖w_g k‖ ≤ mpMaxNorm γMax τ) ∧
    (∀ k < K, 0 ≤ (w_g k).im - (w_g (k + 1)).im ∧
      (w_g k).im - (w_g (k + 1)).im ≤ ((n : ℝ) ^ 4)⁻¹) := by
  intro K w_g
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hη_pos : 0 < η_end := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hη_lo
  have htop_ge : τ⁻¹ ≤ mpTopIm γMax τ := le_max_left _ _
  have htop_pos : 0 < mpTopIm γMax τ := mpTopIm_pos hγMax hτ.1
  have hK_pos : (0 : ℝ) < K := by dsimp only [K]; rw [mpVerticalSteps_def]; positivity
  have h0 : w_g 0 = (E : ℂ) + (mpTopIm γMax τ : ℂ) * I := by
    dsimp only [w_g]; rw [mpVerticalGrid_def]; simp
  have hK : w_g K = (E : ℂ) + (η_end : ℂ) * I := by
    dsimp only [w_g]; rw [mpVerticalGrid_def, div_self hK_pos.ne', one_mul, sub_sub_cancel]
  have him_eq (k : ℕ) : (w_g k).im =
      mpTopIm γMax τ - ((k : ℝ) / (K : ℝ)) * (mpTopIm γMax τ - η_end) := by
    dsimp only [w_g, K]; rw [mpVerticalGrid_def]; simp
  have hre_eq (k : ℕ) : (w_g k).re = E := by
    dsimp only [w_g]; rw [mpVerticalGrid_def]; simp
  refine ⟨h0, hK, fun k hk ↦ ?_, fun k _ ↦ ?_⟩
  · have hfrac_nn : 0 ≤ (k : ℝ) / (K : ℝ) := by positivity
    have hfrac_le : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hk)
    have hdiff_nn : 0 ≤ mpTopIm γMax τ - η_end := by linarith
    have him_lo : η_end ≤ (w_g k).im := by rw [him_eq]; nlinarith
    have him_hi : (w_g k).im ≤ mpTopIm γMax τ := by rw [him_eq]; nlinarith
    have hnorm_ge : τ ≤ ‖w_g k‖ := by
      refine hnorm_lo.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, hre_eq k]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      nlinarith
    have hnorm_hi : ‖w_g k‖ ≤ mpMaxNorm γMax τ := by
      rw [mpMaxNorm_def]
      have htri : ‖w_g k‖ ≤ |E| + (w_g k).im := by
        have h1 : w_g k = (E : ℂ) + ((w_g k).im : ℂ) * I := by
          apply Complex.ext <;> simp [hre_eq k]
        conv_lhs => rw [h1]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hη_pos.trans_le him_lo)]
      linarith
    exact ⟨him_lo, him_hi, hnorm_ge, hnorm_hi⟩
  · have hstep : (w_g k).im - (w_g (k + 1)).im = (mpTopIm γMax τ - η_end) / (K : ℝ) := by
      rw [him_eq k, him_eq (k + 1)]; push_cast; ring
    rw [hstep]
    refine ⟨div_nonneg (by linarith) hK_pos.le, ?_⟩
    have hK_ge : mpTopIm γMax τ * (n : ℝ) ^ 4 ≤ (K : ℝ) := by
      dsimp only [K]; rw [mpVerticalSteps_def]; push_cast
      linarith [Nat.le_ceil (mpTopIm γMax τ * (n : ℝ) ^ 4)]
    have hnum_le : mpTopIm γMax τ - η_end ≤ mpTopIm γMax τ := by linarith
    rw [div_le_iff₀ hK_pos]
    calc mpTopIm γMax τ - η_end ≤ mpTopIm γMax τ := hnum_le
      _ = ((n : ℝ) ^ 4)⁻¹ * (mpTopIm γMax τ * (n : ℝ) ^ 4) := by field_simp [hn_pos.ne']
      _ ≤ ((n : ℝ) ^ 4)⁻¹ * (K : ℝ) := mul_le_mul_of_nonneg_left hK_ge (by positivity)

end SpectralDomainConstants

/-! ### Deterministic self-consistent closure and step perturbation helpers -/

section DeterministicClosure

private lemma inv_diag_eq_A0_add_upsilon {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {w : ℂ} (hw : w.im ≠ 0) (X : Fin p → Fin n → ℂ) (i : Fin p) :
    let m₁ : ℂ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace
    let A₀ : ℂ := -(w + ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n - 1) +
      ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n) * w * m₁)
    let T_diff : ℂ := ((n : ℂ)⁻¹) * ∑ μ : Fin n,
      (linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inr μ))
    (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i))⁻¹ =
      A₀ + (T_diff - centeredRowQuadForm ∅ w i X) := by
  intro m₁ A₀ T_diff
  have htr22 : ((n : ℂ)⁻¹) * ∑ μ : Fin n,
      linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) =
      ((p : ℂ) / n - 1) + ((p : ℂ) / n) * w * m₁ := by
    have htr := mul_sub_trace_sampleCovResolvent_companionResolvent (Matrix.of X) hw
    have hsum : ∑ μ : Fin n, linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) =
        w * (companionResolvent (Matrix.of X) w).trace := by
      simp_rw [linearizedResolvent_inr_inr (Matrix.of X) hw, ← Finset.mul_sum]; rfl
    have hm1_tr : (sampleCovResolvent (Matrix.of X) w).trace = (p : ℂ) * m₁ := by
      dsimp only [m₁]; field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
    rw [hsum]
    have h2 : w * (companionResolvent (Matrix.of X) w).trace =
        w * (p : ℂ) * m₁ + ((p : ℂ) - n) := by rw [hm1_tr] at htr; linear_combination -htr
    rw [h2]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring
  have hinv := inv_linearizedResolvent_inl_self (Matrix.of X) hw i
  dsimp only [A₀, T_diff]
  rw [centeredRowQuadForm_def, show insert i (∅ : Finset (Fin p)) = {i} from rfl]
  simp only [one_pow, Complex.ofReal_one, one_mul, Matrix.of_apply] at hinv ⊢
  rw [Finset.sum_sub_distrib, mul_sub]
  linear_combination hinv - htr22

private lemma selfConsistent_residual_eq_upsilon {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {w : ℂ} (hw : w.im ≠ 0) (X : Fin p → Fin n → ℂ)
    (hA0 : -(w + ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n - 1) +
      ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n) * w *
        (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace)) ≠ 0) :
    let γ : ℝ := (p : ℝ) / n
    let m₁ : ℂ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace
    let A₀ : ℂ := -(w + ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n - 1) +
      ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n) * w * m₁)
    let ϒ : Fin p → ℂ := fun i ↦ (((n : ℂ)⁻¹) * ∑ μ : Fin n,
      (linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inr μ))) -
      centeredRowQuadForm ∅ w i X
    ((1 ^ 2 * γ : ℝ) : ℂ) * w * m₁ ^ 2 + (w + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1 =
      A₀⁻¹ * (((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i) -
        ((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i ^ 2 / (A₀ * (A₀ + ϒ i)) := by
  intro γ m₁ A₀ ϒ
  have hres := mp_selfConsistent_residual_eq (X := Matrix.of X) (w := w) hp hn 1 hw hA0
  have hϒeq (i : Fin p) : ϒ i = (((1 ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n,
      (linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inr μ)) -
      ((∑ μ : Fin n, ∑ ν : Fin n,
        Matrix.of X i μ * linearizedResolvent (zeroRows (Matrix.of X) {i}) w
          (Sum.inr μ) (Sum.inr ν) * star (Matrix.of X i ν)) -
      (((1 ^ 2 : ℝ) : ℂ) / n) * ∑ μ : Fin n,
        linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inr μ)) := by
    dsimp only [ϒ]; rw [centeredRowQuadForm_def, show insert i (∅ : Finset (Fin p)) = {i} from rfl]
    simp [div_eq_mul_inv]
  convert hres using 1
  · dsimp only [γ, m₁]; push_cast; ring
  · congr 1
    · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hϒeq i
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hϒeq i]

private lemma large_im_residual_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {γMin γMax τ : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {w₀ : ℂ} (hw₀_im : w₀.im = mpTopIm γMax τ) (hw₀_hi : ‖w₀‖ ≤ mpMaxNorm γMax τ)
    (X : Fin p → Fin n → ℂ) {Φ_d : ℝ} (hΦ_nn : 0 ≤ Φ_d) (hΦ_le1 : Φ_d ≤ 1)
    (hZ : ∀ i : Fin p, ‖centeredRowQuadForm ∅ w₀ i X‖ ≤ Φ_d) :
    let γ : ℝ := (p : ℝ) / n
    let m₁ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₀).trace
    let η_top := mpTopIm γMax τ
    let e₀ := Φ_d + mpMaxNorm γMax τ / ((n : ℝ) * η_top)
    let A₀ := -(w₀ + ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n - 1) +
      ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n) * w₀ * m₁)
    let ϒ : Fin p → ℂ := fun i ↦ (((n : ℂ)⁻¹) * ∑ μ : Fin n,
      (linearizedResolvent (Matrix.of X) w₀ (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows (Matrix.of X) {i}) w₀ (Sum.inr μ) (Sum.inr μ))) -
      centeredRowQuadForm ∅ w₀ i X
    (∀ i : Fin p, ‖ϒ i‖ ≤ e₀) ∧
    (∀ i : Fin p, (linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i))⁻¹ = A₀ + ϒ i) ∧
    ‖((1 ^ 2 * γ : ℝ) : ℂ) * w₀ * m₁ ^ 2 +
      (w₀ + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1‖ ≤ 2 * e₀ / η_top := by
  intro γ m₁ η_top e₀ A₀ ϒ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hγMax : 0 < γMax := hγ.trans_le hγ_hi
  have htop_ge : 16 * (1 + γMax + τ⁻¹) ≤ η_top := le_max_right _ _
  have htop_pos : 0 < η_top := mpTopIm_pos hγMax hτ.1
  have hw₀_pos : 0 < w₀.im := hw₀_im.symm ▸ htop_pos
  have hW_eq : mpMaxNorm γMax τ = 2 * η_top := mpMaxNorm_def γMax τ
  have hW_pos : 0 < mpMaxNorm γMax τ := mpMaxNorm_pos hγMax hτ.1
  have he₀_le : e₀ ≤ 3 := by
    dsimp only [e₀]
    have h1 : mpMaxNorm γMax τ / ((n : ℝ) * η_top) ≤ 2 := by
      rw [hW_eq, show 2 * η_top / ((n : ℝ) * η_top) = 2 / (n : ℝ) by field_simp [htop_pos.ne']]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  have he₀_nn : 0 ≤ e₀ := add_nonneg hΦ_nn (div_nonneg hW_pos.le (mul_nonneg hn_pos.le htop_pos.le))
  have hA₀_ge : η_top ≤ ‖A₀‖ := by
    have him_m1 : 0 ≤ (w₀ * m₁).im := by
      have hrew : w₀ * m₁ = ((p : ℂ)⁻¹) * ∑ i : Fin p,
          w₀ * sampleCovResolvent (Matrix.of X) w₀ i i := by
        dsimp only [m₁, Matrix.trace]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply]; ring
      rw [hrew, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
        Complex.im_sum]
      exact mul_nonneg (inv_nonneg.mpr hp_pos.le)
        (Finset.sum_nonneg fun i _ ↦ im_mul_sampleCovResolvent_self_nonneg (Matrix.of X) hw₀_pos i)
    have hneg_im : η_top ≤ (-A₀).im := by
      have hγC : ((p : ℂ) / n) = ((γ : ℝ) : ℂ) := by dsimp only [γ]; push_cast; rfl
      have h1C : ((1 ^ 2 : ℝ) : ℂ) = 1 := by norm_num
      have hnegA : -A₀ = w₀ + (((γ : ℝ) : ℂ) - 1) + ((γ : ℝ) : ℂ) * (w₀ * m₁) := by
        dsimp only [A₀]; rw [neg_neg, h1C, one_mul, one_mul, hγC, mul_assoc]
      rw [hnegA, Complex.add_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im,
        sub_zero, add_zero, Complex.im_ofReal_mul, hw₀_im]
      nlinarith
    rw [← norm_neg]; exact hneg_im.trans (Complex.im_le_norm _)
  have hA₀_ne : A₀ ≠ 0 := norm_pos_iff.mp (htop_pos.trans_le hA₀_ge)
  have hϒ_le (i : Fin p) : ‖ϒ i‖ ≤ e₀ := by
    refine (norm_sub_le _ _).trans ?_
    have h1 := (norm_avg_trace_inr_sub_zeroRows_le hn (Matrix.of X) hw₀_pos i).trans
      (div_le_div_of_nonneg_right hw₀_hi (by rw [hw₀_im]; positivity))
    rw [hw₀_im] at h1
    dsimp only [e₀]; linarith [hZ i]
  have hGinv (i : Fin p) :
      (linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i))⁻¹ = A₀ + ϒ i :=
    inv_diag_eq_A0_add_upsilon hp hn hw₀_pos.ne' X i
  have hA₀ϒ_ge (i : Fin p) : η_top ≤ ‖A₀ + ϒ i‖ := by
    rw [← hGinv i, norm_inv, linearizedResolvent_inl_inl (Matrix.of X) hw₀_pos.ne']
    have hGne : sampleCovResolvent (Matrix.of X) w₀ i i ≠ 0 := by
      rw [← linearizedResolvent_inl_inl (Matrix.of X) hw₀_pos.ne']
      exact linearizedResolvent_inl_ne_zero (Matrix.of X) hw₀_pos.ne' i
    have hGle : ‖sampleCovResolvent (Matrix.of X) w₀ i i‖ ≤ η_top⁻¹ := by
      simpa [hw₀_im] using norm_sampleCovResolvent_apply_le (Matrix.of X) hw₀_pos i i
    exact (le_inv_comm₀ htop_pos (norm_pos_iff.mpr hGne)).mpr hGle
  refine ⟨hϒ_le, hGinv, ?_⟩
  have hres_eq := selfConsistent_residual_eq_upsilon hp hn hw₀_pos.ne' X hA₀_ne
  rw [hres_eq]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖A₀⁻¹ * (((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i)‖ ≤ e₀ / η_top := by
    rw [norm_mul, norm_inv, norm_mul, norm_inv, Complex.norm_natCast]
    have hs : (p : ℝ)⁻¹ * ‖∑ i : Fin p, ϒ i‖ ≤ e₀ := by
      calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, ϒ i‖
          ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖ϒ i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, e₀ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hϒ_le i) (by positivity)
        _ = e₀ := by simp [hp_pos.ne']
    calc ‖A₀‖⁻¹ * ((p : ℝ)⁻¹ * ‖∑ i : Fin p, ϒ i‖)
        ≤ η_top⁻¹ * e₀ :=
          mul_le_mul (inv_anti₀ htop_pos hA₀_ge) hs (by positivity) (by positivity)
      _ = e₀ / η_top := by ring
  have h2 : ‖((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i ^ 2 / (A₀ * (A₀ + ϒ i))‖ ≤ e₀ ^ 2 / η_top ^ 2 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, ϒ i ^ 2 / (A₀ * (A₀ + ϒ i))‖
        ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖ϒ i ^ 2 / (A₀ * (A₀ + ϒ i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, (e₀ ^ 2 / η_top ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [norm_div, norm_pow, norm_mul]
          have hden : η_top ^ 2 ≤ ‖A₀‖ * ‖A₀ + ϒ i‖ := by
            rw [sq]; exact mul_le_mul hA₀_ge (hA₀ϒ_ge i) htop_pos.le (htop_pos.le.trans hA₀_ge)
          exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hϒ_le i) 2)
            (sq_pos_of_pos htop_pos) hden
      _ = e₀ ^ 2 / η_top ^ 2 := by simp [hp_pos.ne']
  have h2' : e₀ ^ 2 / η_top ^ 2 ≤ e₀ / η_top := by
    rw [div_le_div_iff₀ (sq_pos_of_pos htop_pos) htop_pos, sq, sq]
    have hle_top : e₀ ≤ η_top := by have : 0 < τ⁻¹ := inv_pos.mpr hτ.1; linarith
    nlinarith [mul_nonneg he₀_nn htop_pos.le]
  exact (add_le_add h1 (h2.trans h2')).trans_eq (by ring)

/-- Large-`η` deterministic closure at `w₀` with `w₀.im = mpTopIm γMax τ` and
`‖w₀‖ ≤ mpMaxNorm γMax τ`: requires NO a priori bound on `G_{ii} - m`. -/
theorem mp_selfConsistent_closure_large_im {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {γMin γMax τ : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {w₀ : ℂ} (hw₀_im : w₀.im = mpTopIm γMax τ) (hw₀_hi : ‖w₀‖ ≤ mpMaxNorm γMax τ)
    (X : Fin p → Fin n → ℂ) {Φ_d : ℝ} (hΦ_nn : 0 ≤ Φ_d) (hΦ_le1 : Φ_d ≤ 1)
    (hZ : ∀ i : Fin p, ‖centeredRowQuadForm ∅ w₀ i X‖ ≤ Φ_d) :
    let γ : ℝ := (p : ℝ) / n
    let m := mpStieltjesScaled 1 γ w₀
    let m₁ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w₀).trace
    let η_top := mpTopIm γMax τ
    let e₀ := Φ_d + mpMaxNorm γMax τ / ((n : ℝ) * η_top)
    ‖w₀ * (m₁ - m)‖ ≤ 4 * e₀ ∧
    γ * ‖w₀ * (m₁ - m)‖ ≤ (2 / 25) * ‖mpStabilityDenom 1 γ w₀‖ ∧
    (∀ i : Fin p, ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i) - m‖ ≤
      (4 * γMax + 1) * e₀ / η_top) := by
  intro γ m m₁ η_top e₀
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hγMax : 0 < γMax := hγ.trans_le hγ_hi
  have htop_ge : 16 * (1 + γMax + τ⁻¹) ≤ η_top := le_max_right _ _
  have htop_pos : 0 < η_top := mpTopIm_pos hγMax hτ.1
  have htop_ge16 : 16 * (1 + γMax) ≤ η_top := by
    have : 0 < τ⁻¹ := inv_pos.mpr hτ.1; linarith
  have hw₀_pos : 0 < w₀.im := hw₀_im.symm ▸ htop_pos
  have hW_eq : mpMaxNorm γMax τ = 2 * η_top := mpMaxNorm_def γMax τ
  have hW_pos : 0 < mpMaxNorm γMax τ := mpMaxNorm_pos hγMax hτ.1
  have he₀_le : e₀ ≤ 3 := by
    dsimp only [e₀]
    have h1 : mpMaxNorm γMax τ / ((n : ℝ) * η_top) ≤ 2 := by
      rw [hW_eq, show 2 * η_top / ((n : ℝ) * η_top) = 2 / (n : ℝ) by field_simp [htop_pos.ne']]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  have he₀_nn : 0 ≤ e₀ := add_nonneg hΦ_nn (div_nonneg hW_pos.le (mul_nonneg hn_pos.le htop_pos.le))
  have hm₁_le : ‖m₁‖ ≤ η_top⁻¹ := by
    dsimp only [m₁]
    rw [norm_mul, norm_inv, Complex.norm_natCast, Matrix.trace]
    have hsum : ‖∑ i : Fin p, sampleCovResolvent (Matrix.of X) w₀ i i‖ ≤ (p : ℝ) * η_top⁻¹ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin p, ‖sampleCovResolvent (Matrix.of X) w₀ i i‖
          ≤ ∑ _i : Fin p, η_top⁻¹ := Finset.sum_le_sum fun i _ ↦ by
            simpa [hw₀_im] using norm_sampleCovResolvent_apply_le (Matrix.of X) hw₀_pos i i
        _ = (p : ℝ) * η_top⁻¹ := by simp
    calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, sampleCovResolvent (Matrix.of X) w₀ i i‖
        ≤ (p : ℝ)⁻¹ * ((p : ℝ) * η_top⁻¹) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = η_top⁻¹ := by field_simp [hp_pos.ne']
  have hm_le : ‖m‖ ≤ η_top⁻¹ := by
    have h := norm_mpStieltjesScaled_le_inv_im (γ := γ) hw₀_pos
    rw [hw₀_im] at h; exact h
  set A₀ := -(w₀ + ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n - 1) +
    ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n) * w₀ * m₁)
  set ϒ : Fin p → ℂ := fun i ↦ (((n : ℂ)⁻¹) * ∑ μ : Fin n,
    (linearizedResolvent (Matrix.of X) w₀ (Sum.inr μ) (Sum.inr μ) -
      linearizedResolvent (zeroRows (Matrix.of X) {i}) w₀ (Sum.inr μ) (Sum.inr μ))) -
    centeredRowQuadForm ∅ w₀ i X
  obtain ⟨hϒ_le, hGinv, hres_norm⟩ :=
    large_im_residual_bound hp hn hγMin hγ_lo hγ_hi hτ hw₀_im hw₀_hi X hΦ_nn hΦ_le1 hZ
  have hd_ge : η_top ≤ ‖mpStabilityDenom 1 γ w₀‖ := by
    rw [norm_mpStabilityDenom one_pos hγ.le hw₀_pos]
    have h1 (a : ℝ) : η_top ≤ ‖w₀ - (a : ℂ)‖ := by
      have h := Complex.im_le_norm (w₀ - (a : ℂ)); simpa [hw₀_im] using h
    have hsq := mul_le_mul (h1 (1 ^ 2 * marchenkoPasturLowerEdge γ))
      (h1 (1 ^ 2 * marchenkoPasturUpperEdge γ)) htop_pos.le (htop_pos.le.trans (h1 _))
    exact (Real.sqrt_sq htop_pos.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
  have hx_le4 : ‖w₀ * (m₁ - m)‖ ≤ 4 := by
    rw [norm_mul]
    have hdiff : ‖m₁ - m‖ ≤ 2 * η_top⁻¹ := by linarith [norm_sub_le m₁ m, hm₁_le, hm_le]
    calc ‖w₀‖ * ‖m₁ - m‖ ≤ (2 * η_top) * (2 * η_top⁻¹) :=
          mul_le_mul (hw₀_hi.trans_eq hW_eq) hdiff (norm_nonneg _) (by positivity)
      _ = 4 := by field_simp [htop_pos.ne']; ring
  have hsmall : γ * ‖w₀ * (m₁ - m)‖ ≤ ‖mpStabilityDenom 1 γ w₀‖ / 2 := by
    have : 4 * γ ≤ η_top / 2 := by linarith
    nlinarith [hγ.le]
  have hquad : ‖w₀ * (m₁ - m)‖ * (‖mpStabilityDenom 1 γ w₀‖ - γ * ‖w₀ * (m₁ - m)‖) ≤ 4 * e₀ := by
    have hfac := mp_scaled_residual_factor one_pos hγ.le hw₀_pos m₁
    have hnorm_fac : ‖w₀ * (((1 ^ 2 * γ : ℝ) : ℂ) * w₀ * m₁ ^ 2 +
        (w₀ + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1)‖ =
        ‖w₀ * (m₁ - m)‖ * ‖mpStabilityDenom 1 γ w₀ + ((1 ^ 2 * γ : ℝ) : ℂ) * (w₀ * (m₁ - m))‖ := by
      rw [hfac, norm_mul]
    have hrev : ‖mpStabilityDenom 1 γ w₀‖ - γ * ‖w₀ * (m₁ - m)‖ ≤
        ‖mpStabilityDenom 1 γ w₀ + ((1 ^ 2 * γ : ℝ) : ℂ) * (w₀ * (m₁ - m))‖ := by
      have h1 := norm_sub_norm_le (mpStabilityDenom 1 γ w₀)
        (-(((1 ^ 2 * γ : ℝ) : ℂ) * (w₀ * (m₁ - m))))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 ^ 2 * γ)] at h1
      simpa only [one_pow, one_mul] using h1
    calc ‖w₀ * (m₁ - m)‖ * (‖mpStabilityDenom 1 γ w₀‖ - γ * ‖w₀ * (m₁ - m)‖)
        ≤ ‖w₀ * (m₁ - m)‖ * ‖mpStabilityDenom 1 γ w₀ + ((1 ^ 2 * γ : ℝ) : ℂ) * (w₀ * (m₁ - m))‖ :=
          mul_le_mul_of_nonneg_left hrev (norm_nonneg _)
      _ = ‖w₀‖ * ‖((1 ^ 2 * γ : ℝ) : ℂ) * w₀ * m₁ ^ 2 +
            (w₀ + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1‖ := by rw [← hnorm_fac, norm_mul]
      _ ≤ (2 * η_top) * (2 * e₀ / η_top) :=
          mul_le_mul (hw₀_hi.trans_eq hW_eq) hres_norm (norm_nonneg _) (by positivity)
      _ = 4 * e₀ := by field_simp [htop_pos.ne']; ring
  have hx_bd : ‖w₀ * (m₁ - m)‖ ≤ 8 * e₀ / ‖mpStabilityDenom 1 γ w₀‖ := by
    have h := quadratic_stability_small_branch (lt_of_lt_of_le htop_pos hd_ge) (norm_nonneg _)
      hquad hsmall
    exact h.trans_eq (by ring)
  have hx_le_4e : ‖w₀ * (m₁ - m)‖ ≤ 4 * e₀ := by
    calc ‖w₀ * (m₁ - m)‖ ≤ 8 * e₀ / ‖mpStabilityDenom 1 γ w₀‖ := hx_bd
      _ ≤ 8 * e₀ / η_top := div_le_div_of_nonneg_left (by positivity) htop_pos hd_ge
      _ ≤ 4 * e₀ := by rw [div_le_iff₀ htop_pos]; nlinarith
  have hbranch : γ * ‖w₀ * (m₁ - m)‖ ≤ (2 / 25) * ‖mpStabilityDenom 1 γ w₀‖ := by
    have h1 : γ * (8 * e₀) ≤ (2 / 25) * η_top ^ 2 := by
      have hτinv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ.1).mpr hτ.2.le
      have : γ ≤ η_top / 16 := by linarith
      have : 24 ≤ (2 / 25) * 16 * η_top := by linarith
      nlinarith
    have hd_pos : 0 < ‖mpStabilityDenom 1 γ w₀‖ := htop_pos.trans_le hd_ge
    calc γ * ‖w₀ * (m₁ - m)‖ ≤ γ * (8 * e₀ / ‖mpStabilityDenom 1 γ w₀‖) :=
          mul_le_mul_of_nonneg_left hx_bd hγ.le
      _ = γ * (8 * e₀) / ‖mpStabilityDenom 1 γ w₀‖ := by ring
      _ ≤ ((2 / 25) * ‖mpStabilityDenom 1 γ w₀‖ ^ 2) / ‖mpStabilityDenom 1 γ w₀‖ := by
          refine div_le_div_of_nonneg_right ?_ hd_pos.le
          have : η_top ^ 2 ≤ ‖mpStabilityDenom 1 γ w₀‖ ^ 2 :=
            pow_le_pow_left₀ htop_pos.le hd_ge 2
          linarith
      _ = (2 / 25) * ‖mpStabilityDenom 1 γ w₀‖ := by field_simp [hd_pos.ne']
  refine ⟨hx_le_4e, hbranch, fun i ↦ ?_⟩
  have hGne : linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i) ≠ 0 :=
    linearizedResolvent_inl_ne_zero (Matrix.of X) hw₀_pos.ne' i
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    have := im_mpStieltjesScaled_pos (σ := 1) (γ := γ) one_pos hw₀_pos; simp [m, h0] at this
  have hminv : m⁻¹ = -(w₀ + ((γ : ℝ) : ℂ) - 1 + ((γ : ℝ) : ℂ) * w₀ * m) := by
    have h := neg_inv_mpStieltjesScaled_eq one_pos hγ.le hw₀_pos
    rw [one_pow, one_mul, Complex.ofReal_one] at h; linear_combination -h
  have hdiff_id : linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i) - m =
      linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i) * m *
        (((γ : ℝ) : ℂ) * (w₀ * (m₁ - m)) - ϒ i) := by
    have hsub_inv : m⁻¹ - (linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i))⁻¹ =
        ((γ : ℝ) : ℂ) * (w₀ * (m₁ - m)) - ϒ i := by
      rw [hminv, hGinv i]; dsimp only [A₀, γ]; push_cast; ring
    rw [← hsub_inv]; field_simp [hGne, hm_ne]
  have hGle : ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i)‖ ≤ η_top⁻¹ := by
    rw [linearizedResolvent_inl_inl (Matrix.of X) hw₀_pos.ne']
    simpa [hw₀_im] using norm_sampleCovResolvent_apply_le (Matrix.of X) hw₀_pos i i
  rw [hdiff_id, norm_mul, norm_mul]
  have h3 : ‖((γ : ℝ) : ℂ) * (w₀ * (m₁ - m)) - ϒ i‖ ≤ (4 * γMax + 1) * e₀ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
    nlinarith [hx_le_4e, hϒ_le i, hγ_hi]
  calc ‖linearizedResolvent (Matrix.of X) w₀ (Sum.inl i) (Sum.inl i)‖ * ‖m‖ *
          ‖((γ : ℝ) : ℂ) * (w₀ * (m₁ - m)) - ϒ i‖
      ≤ η_top⁻¹ * η_top⁻¹ * ((4 * γMax + 1) * e₀) :=
        mul_le_mul (mul_le_mul hGle hm_le (norm_nonneg _) (by positivity)) h3
          (norm_nonneg _) (by positivity)
    _ ≤ 1 * η_top⁻¹ * ((4 * γMax + 1) * e₀) := by
        have h1 : η_top⁻¹ ≤ 1 := (inv_le_one₀ htop_pos).mpr (by linarith)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr htop_pos.le))
          (mul_nonneg (by positivity) he₀_nn)
    _ = (4 * γMax + 1) * e₀ / η_top := by ring

/-- Coarse-region deterministic self-consistent closure at any `w` with `τ ≤ ‖w‖ ≤ mpMaxNorm γMax τ`
and `0 < w.im`: given `∀ i, ‖G_{ii} - m‖ ≤ mpCoarseThresh γMin γMax τ` and error bounds
`e_avg`, `Φ_d`, `e_tr`, deduces both two-sided quadratic stability inequalities for
`x = ‖w (m₁ - m)‖` and the diagonal entry bound `‖G_{ii} - m‖`. -/
theorem mp_selfConsistent_closure_coarse {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {γMin γMax τ : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {w : ℂ} (hw_im : 0 < w.im) (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ)
    (X : Fin p → Fin n → ℂ)
    (hcoarse : ∀ i : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) -
        mpStieltjesScaled 1 ((p : ℝ) / n) w‖ ≤ mpCoarseThresh γMin γMax τ)
    {e_avg Φ_d e_tr : ℝ}
    (hZ_avg : ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ≤ e_avg)
    (hZ_max : ∀ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖ ≤ Φ_d)
    (hT_max : ∀ i : Fin p, ‖((n : ℂ)⁻¹) * ∑ μ : Fin n,
      (linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inr μ))‖ ≤ e_tr) :
    let γ : ℝ := (p : ℝ) / n
    let m := mpStieltjesScaled 1 γ w
    let m₁ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace
    let d := ‖mpStabilityDenom 1 γ w‖
    let x := ‖w * (m₁ - m)‖
    let C_m := mpMaxStieltjes γMin τ
    let W := mpMaxNorm γMax τ
    let res := W * (2 * C_m * (e_tr + e_avg) + 4 * C_m ^ 2 * (e_tr + Φ_d) ^ 2)
    x * (d - γ * x) ≤ res ∧
    x * (γ * x - d) ≤ res ∧
    (∀ i : Fin p, ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m‖ ≤
      2 * C_m ^ 2 * (γMax * x + e_tr + Φ_d)) := by
  intro γ m m₁ d x C_m W res
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hγMax : 0 < γMax := hγ.trans_le hγ_hi
  have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn hw_im hw_lo hw_hi
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hcm_pos : 0 < mpMinStieltjes γMax τ := mpMinStieltjes_pos hγMax hτ.1
  have hcoarse_le1 : mpCoarseThresh γMin γMax τ ≤ mpMinStieltjes γMax τ / 2 := by
    rw [mpCoarseThresh_def]; linarith [min_le_left (mpMinStieltjes γMax τ / 2)
      ((2 * mpMaxStieltjes γMin τ * γMax * mpMaxNorm γMax τ)⁻¹), hcm_pos]
  have hcoarse_le2 : mpCoarseThresh γMin γMax τ ≤ (2 * C_m * γMax * W)⁻¹ := by
    rw [mpCoarseThresh_def]
    have h2 : 0 < (2 * C_m * γMax * W)⁻¹ := by positivity
    linarith [min_le_right (mpMinStieltjes γMax τ / 2)
      ((2 * mpMaxStieltjes γMin τ * γMax * mpMaxNorm γMax τ)⁻¹)]
  have hG_le (i : Fin p) :
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ ≤ 2 * C_m := by
    have htri := norm_add_le
      (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m) m
    rw [sub_add_cancel] at htri
    have hcm_le_Cm : mpMinStieltjes γMax τ ≤ C_m := hdom.2.1.trans hdom.1
    linarith [hcoarse i, hcoarse_le1, hdom.1]
  have hm₁_diff : ‖m₁ - m‖ ≤ mpCoarseThresh γMin γMax τ := by
    have heq : m₁ - m = ((p : ℂ)⁻¹) * ∑ i : Fin p,
        (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m) := by
      dsimp only [m₁, Matrix.trace]
      simp_rw [Matrix.diag_apply, ← linearizedResolvent_inl_inl (Matrix.of X) hw_im.ne',
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ i : Fin p,
            (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m)‖
        ≤ (p : ℝ)⁻¹ * ∑ i : Fin p,
            ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, mpCoarseThresh γMin γMax τ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoarse i) (by positivity)
      _ = mpCoarseThresh γMin γMax τ := by simp [hp_pos.ne']
  set A₀ := -(w + ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n - 1) +
    ((1 ^ 2 : ℝ) : ℂ) * ((p : ℂ) / n) * w * m₁)
  set T_diff : Fin p → ℂ := fun i ↦ ((n : ℂ)⁻¹) * ∑ μ : Fin n,
    (linearizedResolvent (Matrix.of X) w (Sum.inr μ) (Sum.inr μ) -
      linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inr μ) (Sum.inr μ))
  set ϒ : Fin p → ℂ := fun i ↦ T_diff i - centeredRowQuadForm ∅ w i X
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    have := im_mpStieltjesScaled_pos (σ := 1) (γ := γ) one_pos hw_im; simp [m, h0] at this
  have hminv : m⁻¹ = -(w + ((γ : ℝ) : ℂ) - 1 + ((γ : ℝ) : ℂ) * w * m) := by
    have h := neg_inv_mpStieltjesScaled_eq one_pos hγ.le hw_im
    rw [one_pow, one_mul, Complex.ofReal_one] at h; linear_combination -h
  have hA₀_ge : (2 * C_m)⁻¹ ≤ ‖A₀‖ := by
    have hdiff : m⁻¹ - A₀ = ((γ : ℝ) : ℂ) * w * (m₁ - m) := by
      rw [hminv]; dsimp only [A₀, γ]; push_cast; ring
    have htri := norm_sub_norm_le m⁻¹ (m⁻¹ - A₀)
    rw [sub_sub_cancel, hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le,
      norm_inv] at htri
    have hminv_ge : C_m⁻¹ ≤ ‖m‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr hm_ne) hdom.1
    have hterm_le : γ * ‖w‖ * ‖m₁ - m‖ ≤ (2 * C_m)⁻¹ := by
      calc γ * ‖w‖ * ‖m₁ - m‖ ≤ γMax * W * (2 * C_m * γMax * W)⁻¹ :=
            mul_le_mul (mul_le_mul hγ_hi hw_hi (norm_nonneg _) hγMax.le)
              (hm₁_diff.trans hcoarse_le2) (norm_nonneg _) (by positivity)
        _ = (2 * C_m)⁻¹ := by field_simp [hCm_pos.ne', hγMax.ne', hW_pos.ne']
    have hhalf : C_m⁻¹ - (2 * C_m)⁻¹ = (2 * C_m)⁻¹ := by field_simp [hCm_pos.ne']; ring
    linarith
  have hA₀_ne : A₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hA₀_ge)
  have hGinv (i : Fin p) :
      (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i))⁻¹ = A₀ + ϒ i :=
    inv_diag_eq_A0_add_upsilon hp hn hw_im.ne' X i
  have hA₀ϒ_ge (i : Fin p) : (2 * C_m)⁻¹ ≤ ‖A₀ + ϒ i‖ := by
    rw [← hGinv i, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (linearizedResolvent_inl_ne_zero (Matrix.of X) hw_im.ne' i))
      (hG_le i)
  have hϒ_le (i : Fin p) : ‖ϒ i‖ ≤ e_tr + Φ_d :=
    (norm_sub_le _ _).trans (add_le_add (hT_max i) (hZ_max i))
  have hϒ_avg : ‖((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i‖ ≤ e_tr + e_avg := by
    have hrew : ((p : ℂ)⁻¹) * ∑ i : Fin p, ϒ i =
        ((p : ℂ)⁻¹) * ∑ i : Fin p, T_diff i -
          ((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X := by
      dsimp only [ϒ]; rw [Finset.sum_sub_distrib, mul_sub]
    rw [hrew]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hZ_avg)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, T_diff i‖
        ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖T_diff i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, e_tr :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hT_max i) (by positivity)
      _ = e_tr := by simp [hp_pos.ne']
  have hres_eq := selfConsistent_residual_eq_upsilon hp hn hw_im.ne' X hA₀_ne
  have hres_norm : ‖w * (((1 ^ 2 * γ : ℝ) : ℂ) * w * m₁ ^ 2 +
      (w + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1)‖ ≤ res := by
    rw [norm_mul, hres_eq]
    refine mul_le_mul hw_hi ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hW_pos.le
    · rw [norm_mul, norm_inv]
      have hA_inv : ‖A₀‖⁻¹ ≤ 2 * C_m :=
        (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr hA₀_ne)).mp hA₀_ge
      exact mul_le_mul hA_inv hϒ_avg (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, ϒ i ^ 2 / (A₀ * (A₀ + ϒ i))‖
          ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖ϒ i ^ 2 / (A₀ * (A₀ + ϒ i))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, (4 * C_m ^ 2 * (e_tr + Φ_d) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            rw [norm_div, norm_pow, norm_mul]
            have hden : (2 * C_m)⁻¹ * (2 * C_m)⁻¹ ≤ ‖A₀‖ * ‖A₀ + ϒ i‖ :=
              mul_le_mul hA₀_ge (hA₀ϒ_ge i) (by positivity)
                ((by positivity : 0 ≤ (2 * C_m)⁻¹).trans hA₀_ge)
            calc ‖ϒ i‖ ^ 2 / (‖A₀‖ * ‖A₀ + ϒ i‖)
                ≤ (e_tr + Φ_d) ^ 2 / ((2 * C_m)⁻¹ * (2 * C_m)⁻¹) :=
                  div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hϒ_le i) 2)
                    (by positivity) hden
              _ = 4 * C_m ^ 2 * (e_tr + Φ_d) ^ 2 := by field_simp [hCm_pos.ne']; ring
        _ = 4 * C_m ^ 2 * (e_tr + Φ_d) ^ 2 := by simp [hp_pos.ne']
  have hfac := mp_scaled_residual_factor one_pos hγ.le hw_im m₁
  have hnorm_fac : ‖w * (((1 ^ 2 * γ : ℝ) : ℂ) * w * m₁ ^ 2 +
      (w + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1)‖ =
      x * ‖mpStabilityDenom 1 γ w + ((1 ^ 2 * γ : ℝ) : ℂ) * (w * (m₁ - m))‖ := by
    rw [hfac, norm_mul]
  have hq1 : x * (d - γ * x) ≤ res := by
    have hrev : d - γ * x ≤
        ‖mpStabilityDenom 1 γ w + ((1 ^ 2 * γ : ℝ) : ℂ) * (w * (m₁ - m))‖ := by
      have h1 := norm_sub_norm_le (mpStabilityDenom 1 γ w)
        (-(((1 ^ 2 * γ : ℝ) : ℂ) * (w * (m₁ - m))))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 ^ 2 * γ)] at h1
      simpa only [one_pow, one_mul] using h1
    calc x * (d - γ * x)
        ≤ x * ‖mpStabilityDenom 1 γ w + ((1 ^ 2 * γ : ℝ) : ℂ) * (w * (m₁ - m))‖ :=
          mul_le_mul_of_nonneg_left hrev (norm_nonneg _)
      _ = ‖w * (((1 ^ 2 * γ : ℝ) : ℂ) * w * m₁ ^ 2 +
            (w + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1)‖ := hnorm_fac.symm
      _ ≤ res := hres_norm
  have hq2 : x * (γ * x - d) ≤ res := by
    have hrev : γ * x - d ≤
        ‖mpStabilityDenom 1 γ w + ((1 ^ 2 * γ : ℝ) : ℂ) * (w * (m₁ - m))‖ := by
      have h1 := norm_sub_norm_le (((1 ^ 2 * γ : ℝ) : ℂ) * (w * (m₁ - m)))
        (-(mpStabilityDenom 1 γ w))
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 ^ 2 * γ)] at h1
      simpa only [one_pow, one_mul] using h1
    calc x * (γ * x - d)
        ≤ x * ‖mpStabilityDenom 1 γ w + ((1 ^ 2 * γ : ℝ) : ℂ) * (w * (m₁ - m))‖ :=
          mul_le_mul_of_nonneg_left hrev (norm_nonneg _)
      _ = ‖w * (((1 ^ 2 * γ : ℝ) : ℂ) * w * m₁ ^ 2 +
            (w + ((1 ^ 2 * (γ - 1) : ℝ) : ℂ)) * m₁ + 1)‖ := hnorm_fac.symm
      _ ≤ res := hres_norm
  refine ⟨hq1, hq2, fun i ↦ ?_⟩
  have hGne : linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) ≠ 0 :=
    linearizedResolvent_inl_ne_zero (Matrix.of X) hw_im.ne' i
  have hdiff_id : linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m =
      linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) * m *
        (((γ : ℝ) : ℂ) * (w * (m₁ - m)) - ϒ i) := by
    have hsub_inv : m⁻¹ - (linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i))⁻¹ =
        ((γ : ℝ) : ℂ) * (w * (m₁ - m)) - ϒ i := by
      rw [hminv, hGinv i]; dsimp only [A₀, γ]; push_cast; ring
    rw [← hsub_inv]; field_simp [hGne, hm_ne]
  rw [hdiff_id, norm_mul, norm_mul]
  have h3 : ‖((γ : ℝ) : ℂ) * (w * (m₁ - m)) - ϒ i‖ ≤ γMax * x + e_tr + Φ_d := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
    nlinarith [hϒ_le i, hγ_hi, norm_nonneg (w * (m₁ - m))]
  calc ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ * ‖m‖ *
          ‖((γ : ℝ) : ℂ) * (w * (m₁ - m)) - ϒ i‖
      ≤ (2 * C_m) * C_m * (γMax * x + e_tr + Φ_d) :=
        mul_le_mul (mul_le_mul (hG_le i) hdom.1 (norm_nonneg _) (by positivity)) h3
          (norm_nonneg _) (by positivity)
    _ = 2 * C_m ^ 2 * (γMax * x + e_tr + Φ_d) := by ring

/-- Elementary asymptotic absorption helper: for `C : ℝ` and `α > 0`, `C * n ^ (-α) ≤ 1` for all
sufficiently large `n`. -/
theorem exists_nat_const_mul_rpow_neg_le_one {C α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → C * (n : ℝ) ^ (-α) ≤ 1 := by
  refine ⟨max 1 (Nat.ceil ((max C 1) ^ α⁻¹) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hle_n : (max C 1) ^ α⁻¹ ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((max C 1) ^ α⁻¹) ≤ n := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hC_le : C ≤ (n : ℝ) ^ α := by
    calc C ≤ max C 1 := le_max_left C 1
      _ = ((max C 1) ^ α⁻¹) ^ α := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hle_n hα.le
  rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn_pos α)]
  exact hC_le

/-- Finite union bound for `P.real`: if `E ⊆ ⋃ a ∈ s, F a` then
`P.real E ≤ ∑ a ∈ s, P.real (F a)`. -/
theorem measureReal_le_sum_of_subset_biUnion {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} {s : Finset ι} {F : ι → Set Ω}
    (hsub : E ⊆ ⋃ a ∈ s, F a) :
    P.real E ≤ ∑ a ∈ s, P.real (F a) := by
  classical
  have hbi : P.real (⋃ a ∈ s, F a) ≤ ∑ a ∈ s, P.real (F a) := by
    clear hsub
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      have hunion : (⋃ b ∈ insert a s, F b) = F a ∪ ⋃ b ∈ s, F b := by ext x; simp
      rw [hunion]
      exact (measureReal_union_le (F a) _).trans (add_le_add le_rfl ih)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hbi

/-- Vertical-step Lipschitz transfer helper for `G_{ij} - δ_{ij} m` across a vertical step of
height `≤ n⁻⁴` at `Im w ≥ n⁻¹`. -/
theorem vertical_step_entry_diff_le {p n : ℕ} (hn : 1 ≤ n) {γ W : ℝ} (hW : 1 ≤ W)
    {w₁ w₂ : ℂ} (hw₁_im : (n : ℝ)⁻¹ ≤ w₁.im) (hw₂_im : (n : ℝ)⁻¹ ≤ w₂.im)
    (hw₁_hi : ‖w₁‖ ≤ W) (hw₂_hi : ‖w₂‖ ≤ W) (hdw : ‖w₁ - w₂‖ ≤ ((n : ℝ) ^ 4)⁻¹)
    (X : Fin p → Fin n → ℂ) (i j : Fin p) :
    ‖(linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl j) -
        (if i = j then mpStieltjesScaled 1 γ w₂ else 0)) -
      (linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl j) -
        (if i = j then mpStieltjesScaled 1 γ w₁ else 0))‖ ≤
      (W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_pos : 0 < w₁.im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hw₁_im
  have h2_pos : 0 < w₂.im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hw₂_im
  have hdw' : ‖w₂ - w₁‖ ≤ ((n : ℝ) ^ 4)⁻¹ := by rwa [norm_sub_rev]
  have hG_lip : ‖linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl j) -
      linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl j)‖ ≤
      W ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
    have h1 := norm_linearizedResolvent_sub_param_le (Matrix.of X) h2_pos h1_pos
      (Sum.inl i) (Sum.inl j)
    have hmaxW : max 1 W = W := max_eq_right hW
    have hW_nn : 0 ≤ W := by linarith
    have hf2 : max 1 ‖w₂‖ / w₂.im ≤ W / (n : ℝ)⁻¹ :=
      div_le_div₀ hW_nn ((max_le_max_left 1 hw₂_hi).trans_eq hmaxW) (inv_pos.mpr hn_pos) hw₂_im
    have hf1 : max 1 ‖w₁‖ / w₁.im ≤ W / (n : ℝ)⁻¹ :=
      div_le_div₀ hW_nn ((max_le_max_left 1 hw₁_hi).trans_eq hmaxW) (inv_pos.mpr hn_pos) hw₁_im
    calc _ ≤ ((n : ℝ) ^ 4)⁻¹ * (W / (n : ℝ)⁻¹) * (W / (n : ℝ)⁻¹) :=
          h1.trans (mul_le_mul (mul_le_mul hdw' hf2 (by positivity) (by positivity))
            hf1 (by positivity) (by positivity))
      _ = W ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by field_simp [hn_pos.ne']
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hrew : (linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl i) -
        mpStieltjesScaled 1 γ w₂) -
       (linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i) -
        mpStieltjesScaled 1 γ w₁) =
      (linearizedResolvent (Matrix.of X) w₂ (Sum.inl i) (Sum.inl i) -
        linearizedResolvent (Matrix.of X) w₁ (Sum.inl i) (Sum.inl i)) -
      (mpStieltjesScaled 1 γ w₂ - mpStieltjesScaled 1 γ w₁) := by ring
    rw [hrew]
    have hm_lip : ‖mpStieltjesScaled 1 γ w₂ - mpStieltjesScaled 1 γ w₁‖ ≤ ((n : ℝ) ^ 2)⁻¹ := by
      have h1 := norm_mpStieltjesScaled_sub_le (σ := 1) (γ := γ) one_pos h2_pos h1_pos
      have hden : ((n : ℝ)⁻¹) * ((n : ℝ)⁻¹) ≤ w₂.im * w₁.im :=
        mul_le_mul hw₂_im hw₁_im (by positivity) h2_pos.le
      calc _ ≤ ((n : ℝ) ^ 4)⁻¹ / (((n : ℝ)⁻¹) * ((n : ℝ)⁻¹)) :=
            h1.trans (div_le_div₀ (by positivity) hdw' (by positivity) hden)
        _ = ((n : ℝ) ^ 2)⁻¹ := by field_simp [hn_pos.ne']
    refine (norm_sub_le _ _).trans ?_; linarith
  · simp only [hij, ↓reduceIte, sub_zero]
    exact hG_lip.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Coarse one-row removal diagonal bound: if `‖G_{ab} - δ_{ab} m‖ ≤ c_m / 2` for all `a, b`,
then `‖G_{aa}‖ ≤ 2 C_m` and `‖G^{[i]}_{aa}‖ ≤ 2 C_m` for all `a ≠ i`. -/
theorem one_row_removed_diag_le_of_coarse {p n : ℕ}
    {γMin γMax τ : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    {w : ℂ} (hw_im : 0 < w.im) (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ)
    (X : Fin p → Fin n → ℂ)
    (hc : ∀ a b : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 ((p : ℝ) / n) w else 0)‖ ≤
        mpMinStieltjes γMax τ / 2)
    (i : Fin p) :
    (∀ a : Fin p, ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ ≤
      2 * mpMaxStieltjes γMin τ) ∧
    (∀ a : Fin p, a ≠ i →
      ‖linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inl a) (Sum.inl a)‖ ≤
        2 * mpMaxStieltjes γMin τ) := by
  have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn hw_im hw_lo hw_hi
  set C_m := mpMaxStieltjes γMin τ
  set c_m := mpMinStieltjes γMax τ
  have hγMax : 0 < γMax := (hγMin.trans_le hγ_lo).trans_le hγ_hi
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hcm_le_Cm : c_m ≤ C_m := hdom.2.1.trans hdom.1
  have hG_ge (a : Fin p) :
      c_m / 2 ≤ ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ := by
    have htri := norm_sub_norm_le (mpStieltjesScaled 1 ((p : ℝ) / n) w)
      (mpStieltjesScaled 1 ((p : ℝ) / n) w -
        linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a))
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hca := hc a a; simp only [↓reduceIte] at hca
    linarith [hdom.2.1]
  have hG_le (a : Fin p) :
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ ≤ C_m + c_m / 2 := by
    have htri := norm_add_le
      (linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a) -
        mpStieltjesScaled 1 ((p : ℝ) / n) w) (mpStieltjesScaled 1 ((p : ℝ) / n) w)
    rw [sub_add_cancel] at htri
    have hca := hc a a; simp only [↓reduceIte] at hca
    linarith [hdom.1]
  refine ⟨fun a ↦ by linarith [hG_le a], fun a hai ↦ ?_⟩
  have hsub1 := linearizedResolvent_sub_zeroRows_single (Matrix.of X) hw_im.ne' i
    (a := Sum.inl a) (b := Sum.inl a) (fun h ↦ hai (Sum.inl.inj h))
  have hrew : linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inl a) (Sum.inl a) =
      linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a) -
        linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl i) *
          linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl a) /
          linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) := by
    linear_combination -hsub1
  have htri : ‖linearizedResolvent (zeroRows (Matrix.of X) {i}) w (Sum.inl a) (Sum.inl a)‖ ≤
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl a)‖ +
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl i)‖ *
          ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl a)‖ /
          ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ := by
    rw [hrew]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_mul]
  have hai_bd := hc a i; simp only [hai, ↓reduceIte, sub_zero] at hai_bd
  have hia_bd := hc i a; simp only [hai.symm, ↓reduceIte, sub_zero] at hia_bd
  have hdiv_le : ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl i)‖ *
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl a)‖ /
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i)‖ ≤ c_m / 2 := by
    have hnum : ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl i)‖ *
        ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl a)‖ ≤ (c_m / 2) ^ 2 := by
      rw [sq]; exact mul_le_mul hai_bd hia_bd (norm_nonneg _) (by positivity)
    calc _ ≤ (c_m / 2) ^ 2 / (c_m / 2) :=
          div_le_div₀ (sq_nonneg _) hnum (by positivity) (hG_ge i)
      _ = c_m / 2 := by field_simp [hcm_pos.ne']
  linarith [hG_le a]

/-- Sharp Ward-identity trace-difference bound:
`‖n⁻¹ ∑ μ, (G (inr μ) (inr μ) - G^{[i]} (inr μ) (inr μ))‖ ≤ Im(w · G_{ii}) / (n · Im w · ‖G_{ii}‖)`.
Unlike the coarse `‖w‖ / (n Im w)` bound, this stays `O(Ψ²)` near the spectral edges. -/
theorem norm_avg_trace_inr_sub_zeroRows_le_im_div_norm {p n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ} (hw : 0 < w.im) (i : Fin p) :
    ‖((n : ℂ)⁻¹) * ∑ μ : Fin n,
      (linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr μ))‖ ≤
      (w * linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im /
        ((n : ℝ) * w.im * ‖linearizedResolvent X w (Sum.inl i) (Sum.inl i)‖) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGne : linearizedResolvent X w (Sum.inl i) (Sum.inl i) ≠ 0 :=
    linearizedResolvent_inl_ne_zero X hw.ne' i
  have hG_pos : 0 < ‖linearizedResolvent X w (Sum.inl i) (Sum.inl i)‖ :=
    norm_pos_iff.mpr hGne
  have hterm (μ : Fin n) :
      linearizedResolvent X w (Sum.inr μ) (Sum.inr μ) -
        linearizedResolvent (zeroRows X {i}) w (Sum.inr μ) (Sum.inr μ) =
      linearizedResolvent X w (Sum.inr μ) (Sum.inl i) *
        linearizedResolvent X w (Sum.inl i) (Sum.inr μ) /
        linearizedResolvent X w (Sum.inl i) (Sum.inl i) :=
    linearizedResolvent_sub_zeroRows_single X hw.ne' i (by simp)
  simp_rw [hterm, ← Finset.sum_div, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
  have hsum : ‖∑ μ : Fin n, linearizedResolvent X w (Sum.inr μ) (Sum.inl i) *
      linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ≤
      (w * linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im := by
    refine (norm_sum_le _ _).trans ?_
    have hpt (μ : Fin n) :
        ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i) *
          linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ≤
        (‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i)‖ ^ 2 +
          ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ^ 2) / 2 := by
      rw [norm_mul]
      nlinarith [sq_nonneg (‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i)‖ -
        ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖)]
    calc ∑ μ : Fin n, ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i) *
            linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖
        ≤ ∑ μ : Fin n, (‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i)‖ ^ 2 +
            ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun μ _ ↦ hpt μ
      _ = (∑ μ : Fin n, ‖linearizedResolvent X w (Sum.inr μ) (Sum.inl i)‖ ^ 2 +
            ∑ μ : Fin n, ‖linearizedResolvent X w (Sum.inl i) (Sum.inr μ)‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (w * linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im := by
          rw [sum_norm_linearizedResolvent_inr_inl_col_sq X hw.ne' i,
            sum_norm_linearizedResolvent_inl_inr_sq X hw.ne' i]; ring
  calc (n : ℝ)⁻¹ * (‖∑ μ : Fin n, _‖ / ‖linearizedResolvent X w (Sum.inl i) (Sum.inl i)‖)
      ≤ (n : ℝ)⁻¹ * (((w * linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im / w.im) /
          ‖linearizedResolvent X w (Sum.inl i) (Sum.inl i)‖) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hG_pos.le) (by positivity)
    _ = (w * linearizedResolvent X w (Sum.inl i) (Sum.inl i)).im /
          ((n : ℝ) * w.im * ‖linearizedResolvent X w (Sum.inl i) (Sum.inl i)‖) := by
        field_simp [hn_pos.ne', hw.ne', hG_pos.ne']

end DeterministicClosure

end ProbabilityTheory
