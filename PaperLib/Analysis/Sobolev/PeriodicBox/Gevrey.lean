module

public import PaperLib.Analysis.Sobolev.PeriodicBox.SpectralCut

import Mathlib.Analysis.PSeries

/-!
# Parametric Gevrey Classes, Subadditivity, Banach Algebra, and Witnesses

This module builds on `PeriodicBox.SpectralCut` to provide:

1. **Parametric Gevrey weights, norms, and damping**: `gevreyWeight L s σ θ k`, `MemGevrey`,
   `gevreyNormSq`, `gevreyNorm`, `gevreyDamp`, and the isometric parameterization
   `exists_gevreyDamp_eq_of_memGevrey`.
2. **Spectral tail estimate, subadditivity, and Gevrey Banach algebra**: the spectral tail
   bound `(C₁)` (`norm_sub_spectralCutProj_le_of_memGevrey`), subadditivity
   `one_add_freqSq_rpow_add_le` for `0 ≤ θ ≤ 1 / 2`, Gevrey Banach algebra closure
   `memGevrey_mul` and `gevreyNorm_mul_le` for `s > d / 2`, and Gevrey analyticity under
   `heatSemigroup` and `heatSmooth`.
3. **Concrete non-vacuity and sharpness witnesses**: real single-mode cosine witness
   `realCosineMode` with exact Gevrey norm, and algebraically decaying `algebraicDecayWitness`
   in `PeriodicBoxSobolev L s` outside every positive Gevrey class `MemGevrey L s σ θ`
   (`σ > 0`, `θ > 0`).

## Main declarations

* `PeriodicBox.gevreyWeight`, `PeriodicBox.gevreyWeight_le_of_le`, `PeriodicBox.MemGevrey`,
  `PeriodicBox.memGevrey_of_nonpos`, `PeriodicBox.memGevrey_of_le`, `PeriodicBox.gevreyNormSq`,
  `PeriodicBox.gevreyNorm`, `PeriodicBox.hasSum_gevreyNormSq`, `PeriodicBox.gevreyNorm_le_of_le`,
  `PeriodicBox.memGevrey_zero`, `PeriodicBox.gevreyNorm_zero`, `PeriodicBox.memGevrey_neg`,
  `PeriodicBox.gevreyNorm_neg`, `PeriodicBox.memGevrey_smul`, `PeriodicBox.gevreyNorm_smul`,
  `PeriodicBox.memGevrey_add`, `PeriodicBox.gevreyNorm_add_le`, `PeriodicBox.memGevrey_sub`,
  `PeriodicBox.gevreyNorm_sub_le`, `PeriodicBox.norm_le_gevreyNorm`,
  `PeriodicBox.memGevrey_spectralCutProj`, `PeriodicBox.gevreyNorm_spectralCutProj_le`,
  `PeriodicBox.gevreyDamp`, `PeriodicBox.norm_gevreyDamp_le`, `PeriodicBox.memGevrey_gevreyDamp`,
  `PeriodicBox.gevreyNorm_gevreyDamp`, `PeriodicBox.exists_gevreyDamp_eq_of_memGevrey`.
* `PeriodicBox.norm_sub_spectralCutProj_le_of_memGevrey`,
  `PeriodicBox.one_add_freqSq_rpow_add_le`, `PeriodicBox.memGevrey_mul`,
  `PeriodicBox.gevreyNorm_mul_le`, `PeriodicBox.gevreyNorm_heatSemigroup`,
  `PeriodicBox.memGevrey_heatSemigroup`, `PeriodicBox.memGevrey_heatSmooth`,
  `PeriodicBox.gevreyNorm_heatSmooth_le`.
* `PeriodicBox.realCosineMode`, `PeriodicBox.realCosineMode_ne_zero`,
  `PeriodicBox.realCosineMode_mem_realSubmodule`, `PeriodicBox.memGevrey_realCosineMode`,
  `PeriodicBox.gevreyNorm_realCosineMode`, `PeriodicBox.algebraicDecayWitness`,
  `PeriodicBox.not_memGevrey_algebraicDecayWitness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

section GevreyClasses

variable {d : ℕ} {L : Fin d → ℝ} {r s σ θ : ℝ}

private lemma one_le_one_add_freqSq' (L : Fin d → ℝ) (k : Fin d → ℤ) : 1 ≤ 1 + freqSq L k :=
  le_add_of_nonneg_right (freqSq_nonneg L k)

private lemma one_add_freqSq_pos' (L : Fin d → ℝ) (k : Fin d → ℤ) : 0 < 1 + freqSq L k :=
  zero_lt_one.trans_le (one_le_one_add_freqSq' L k)

private lemma hasSum_sq_normWeight_mul_norm_coeff' {s : ℝ} (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k
  rw [mul_pow, normWeight_sq]

private lemma norm_le_of_forall_le' {r s C : ℝ} {u : PeriodicBoxSobolev L r}
    {v : PeriodicBoxSobolev L s} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L s k * ‖v.coeff k‖ ≤ C * (normWeight L r k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_mul_norm_coeff' v)
      ((hasSum_sq_normWeight_mul_norm_coeff' u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

/-- The parametric Gevrey weight `(1 + freqSq L k) ^ (s / 2) * exp(σ * (1 + freqSq L k) ^ θ)`. -/
def gevreyWeight (L : Fin d → ℝ) (s σ θ : ℝ) (k : Fin d → ℤ) : ℝ :=
  sobolevWeight L s k * Real.exp (σ * (1 + freqSq L k) ^ θ)

theorem gevreyWeight_def (L : Fin d → ℝ) (s σ θ : ℝ) (k : Fin d → ℤ) :
    gevreyWeight L s σ θ k = sobolevWeight L s k * Real.exp (σ * (1 + freqSq L k) ^ θ) := by rfl

theorem gevreyWeight_pos (L : Fin d → ℝ) (s σ θ : ℝ) (k : Fin d → ℤ) :
    0 < gevreyWeight L s σ θ k :=
  mul_pos (sobolevWeight_pos L s k) (Real.exp_pos _)

theorem gevreyWeight_nonneg (L : Fin d → ℝ) (s σ θ : ℝ) (k : Fin d → ℤ) :
    0 ≤ gevreyWeight L s σ θ k :=
  (gevreyWeight_pos L s σ θ k).le

@[simp] theorem gevreyWeight_neg_right (L : Fin d → ℝ) (s σ θ : ℝ) (k : Fin d → ℤ) :
    gevreyWeight L s σ θ (-k) = gevreyWeight L s σ θ k := by
  simp [gevreyWeight_def]

@[simp] theorem gevreyWeight_zero_sigma (L : Fin d → ℝ) (s θ : ℝ) (k : Fin d → ℤ) :
    gevreyWeight L s 0 θ k = sobolevWeight L s k := by
  simp [gevreyWeight_def]

/-- Monotonicity of `gevreyWeight` in `(s, σ, θ)` for `s₁ ≤ s₂`, `0 ≤ σ₁ ≤ σ₂`, `θ₁ ≤ θ₂`. -/
theorem gevreyWeight_le_of_le (L : Fin d → ℝ) {s₁ s₂ σ₁ σ₂ θ₁ θ₂ : ℝ} (hs : s₁ ≤ s₂)
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hθ : θ₁ ≤ θ₂) (k : Fin d → ℤ) :
    gevreyWeight L s₁ σ₁ θ₁ k ≤ gevreyWeight L s₂ σ₂ θ₂ k := by
  rw [gevreyWeight_def, gevreyWeight_def]
  refine mul_le_mul (sobolevWeight_le_of_le L hs k) (Real.exp_le_exp.2 ?_)
    (Real.exp_nonneg _) (sobolevWeight_nonneg L s₂ k)
  have hk1 : 1 ≤ 1 + freqSq L k := one_le_one_add_freqSq' L k
  calc
    σ₁ * (1 + freqSq L k) ^ θ₁ ≤ σ₂ * (1 + freqSq L k) ^ θ₁ :=
      mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg (zero_le_one.trans hk1) θ₁)
    _ ≤ σ₂ * (1 + freqSq L k) ^ θ₂ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk1 hθ) (hσ₁.trans hσ)

/-- Gevrey regularity predicate: `u ∈ PeriodicBoxSobolev L s` has finite `Gevrey(s, σ, θ)` norm. -/
def MemGevrey (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) : Prop :=
  Summable fun k ↦ boxVol L * gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2

theorem memGevrey_def (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    MemGevrey L s σ θ u ↔
      Summable fun k ↦ boxVol L * gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2 := by rfl

theorem memGevrey_iff_summable (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    MemGevrey L s σ θ u ↔
      Summable fun k ↦ boxVol L * gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2 := Iff.rfl

/-- Every element of `PeriodicBoxSobolev L s` satisfies `MemGevrey` whenever `σ ≤ 0`. -/
theorem memGevrey_of_nonpos (hσ : σ ≤ 0) (u : PeriodicBoxSobolev L s) :
    MemGevrey L s σ θ u := by
  rw [memGevrey_def]
  refine (hasSum_norm_sq u).summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)) fun k ↦ ?_
  have hexp : Real.exp (σ * (1 + freqSq L k) ^ θ) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hσ
      (Real.rpow_nonneg (one_add_freqSq_pos' L k).le θ))
  have hw : gevreyWeight L s σ θ k ^ 2 ≤ (1 + freqSq L k) ^ s := by
    rw [gevreyWeight_def, mul_pow, ← sobolevWeight_sq L s k]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_nonneg _) hexp)
  have hV := (boxVol_pos L).le
  gcongr

@[simp] theorem memGevrey_zero_sigma (L : Fin d → ℝ) (s θ : ℝ) (u : PeriodicBoxSobolev L s) :
    MemGevrey L s 0 θ u :=
  memGevrey_of_nonpos le_rfl u

/-- Monotonicity of `MemGevrey` under `s₁ ≤ s₂`, `0 ≤ σ₁ ≤ σ₂`, `θ₁ ≤ θ₂`. -/
theorem memGevrey_of_le {s₁ s₂ σ₁ σ₂ θ₁ θ₂ : ℝ} (hs : s₁ ≤ s₂) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂)
    (hθ : θ₁ ≤ θ₂) {u : PeriodicBoxSobolev L s₂} (hu : MemGevrey L s₂ σ₂ θ₂ u) :
    MemGevrey L s₁ σ₁ θ₁ (inclusion hs u) := by
  rw [memGevrey_def] at hu ⊢
  refine hu.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)) fun k ↦ ?_
  rw [inclusion_coeff]
  have hw := gevreyWeight_le_of_le L hs hσ₁ hσ hθ k
  have hV := (boxVol_pos L).le
  have hwnn := gevreyWeight_nonneg L s₁ σ₁ θ₁ k
  gcongr

/-- Squared Gevrey norm `boxVol L * ∑' k, gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2`. -/
def gevreyNormSq (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) : ℝ :=
  boxVol L * ∑' k, gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2

theorem gevreyNormSq_def (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    gevreyNormSq L s σ θ u = boxVol L * ∑' k, gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2 := by
  rfl

/-- The Gevrey norm `√(gevreyNormSq L s σ θ u)`. -/
def gevreyNorm (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) : ℝ :=
  Real.sqrt (gevreyNormSq L s σ θ u)

theorem gevreyNorm_def (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    gevreyNorm L s σ θ u = Real.sqrt (gevreyNormSq L s σ θ u) := by rfl

theorem gevreyNorm_nonneg (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    0 ≤ gevreyNorm L s σ θ u :=
  Real.sqrt_nonneg _

theorem gevreyNorm_sq_eq (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    gevreyNorm L s σ θ u ^ 2 = boxVol L * ∑' k, gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2 := by
  rw [gevreyNorm_def, gevreyNormSq_def, Real.sq_sqrt]
  exact mul_nonneg (boxVol_pos L).le (tsum_nonneg fun _ ↦ by positivity)

/-- `HasSum` identity for `gevreyNorm L s σ θ u ^ 2` when `MemGevrey L s σ θ u`. -/
theorem hasSum_gevreyNormSq {u : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u) :
    HasSum (fun k ↦ boxVol L * gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2)
      (gevreyNorm L s σ θ u ^ 2) := by
  have hsum : (∑' k, boxVol L * gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2) =
      gevreyNorm L s σ θ u ^ 2 := by
    rw [gevreyNorm_sq_eq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  exact hsum ▸ hu.hasSum

@[simp] theorem gevreyNorm_zero_sigma (L : Fin d → ℝ) (s θ : ℝ) (u : PeriodicBoxSobolev L s) :
    gevreyNorm L s 0 θ u = ‖u‖ := by
  refine (pow_left_inj₀ (gevreyNorm_nonneg _ _ _ _ _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [gevreyNorm_sq_eq, norm_sq_eq_tsum]
  congr 1; refine tsum_congr fun k ↦ ?_; rw [gevreyWeight_zero_sigma, sobolevWeight_sq]

/-- Conjugation preserves `MemGevrey`. -/
theorem memGevrey_conj_iff (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    MemGevrey L s σ θ (conj u) ↔ MemGevrey L s σ θ u := by
  rw [memGevrey_def, memGevrey_def, ← (Equiv.neg (Fin d → ℤ)).summable_iff]
  simp only [Function.comp_def, Equiv.neg_apply, conj_coeff, Complex.norm_conj,
    gevreyWeight_neg_right, neg_neg]

/-- Conjugation preserves `gevreyNorm`. -/
@[simp] theorem gevreyNorm_conj (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    gevreyNorm L s σ θ (conj u) = gevreyNorm L s σ θ u := by
  refine (pow_left_inj₀ (gevreyNorm_nonneg _ _ _ _ _) (gevreyNorm_nonneg _ _ _ _ _)
    two_ne_zero).1 ?_
  rw [gevreyNorm_sq_eq, gevreyNorm_sq_eq, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  congr 1; exact tsum_congr fun k ↦ by simp

/-- Monotonicity of `gevreyNorm` for `s₁ ≤ s₂`, `0 ≤ σ₁ ≤ σ₂`, `θ₁ ≤ θ₂` when `MemGevrey`. -/
theorem gevreyNorm_le_of_le {s₁ s₂ σ₁ σ₂ θ₁ θ₂ : ℝ} (hs : s₁ ≤ s₂) (hσ₁ : 0 ≤ σ₁)
    (hσ : σ₁ ≤ σ₂) (hθ : θ₁ ≤ θ₂) {u : PeriodicBoxSobolev L s₂}
    (hu : MemGevrey L s₂ σ₂ θ₂ u) :
    gevreyNorm L s₁ σ₁ θ₁ (inclusion hs u) ≤ gevreyNorm L s₂ σ₂ θ₂ u := by
  have hu1 := memGevrey_of_le hs hσ₁ hσ hθ hu
  have hsq : gevreyNorm L s₁ σ₁ θ₁ (inclusion hs u) ^ 2 ≤ gevreyNorm L s₂ σ₂ θ₂ u ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_gevreyNormSq hu1) (hasSum_gevreyNormSq hu)
    rw [inclusion_coeff]
    have hw := gevreyWeight_le_of_le L hs hσ₁ hσ hθ k
    have hV := (boxVol_pos L).le
    have hwnn := gevreyWeight_nonneg L s₁ σ₁ θ₁ k
    gcongr
  exact (pow_le_pow_iff_left₀ (gevreyNorm_nonneg _ _ _ _ _) (gevreyNorm_nonneg _ _ _ _ _)
    two_ne_zero).1 hsq

/-- Zero belongs to every Gevrey class. -/
@[simp] theorem memGevrey_zero (L : Fin d → ℝ) (s σ θ : ℝ) :
    MemGevrey L s σ θ (0 : PeriodicBoxSobolev L s) := by
  simp [memGevrey_def, summable_zero]

/-- The Gevrey norm of zero vanishes. -/
@[simp] theorem gevreyNorm_zero (L : Fin d → ℝ) (s σ θ : ℝ) :
    gevreyNorm L s σ θ (0 : PeriodicBoxSobolev L s) = 0 := by
  simp [gevreyNorm_def, gevreyNormSq_def]

/-- Negation preserves `MemGevrey`. -/
@[simp] theorem memGevrey_neg_iff (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    MemGevrey L s σ θ (-u) ↔ MemGevrey L s σ θ u := by
  simp [memGevrey_def]

theorem memGevrey_neg {u : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u) :
    MemGevrey L s σ θ (-u) :=
  (memGevrey_neg_iff L s σ θ u).2 hu

/-- Negation preserves `gevreyNorm`. -/
@[simp] theorem gevreyNorm_neg (L : Fin d → ℝ) (s σ θ : ℝ) (u : PeriodicBoxSobolev L s) :
    gevreyNorm L s σ θ (-u) = gevreyNorm L s σ θ u := by
  simp [gevreyNorm_def, gevreyNormSq_def]

/-- Complex scalar multiplication preserves `MemGevrey`. -/
theorem memGevrey_smul (c : ℂ) {u : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u) :
    MemGevrey L s σ θ (c • u) := by
  rw [memGevrey_def] at hu ⊢
  refine (hu.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_
  rw [smul_coeff, norm_mul, mul_pow]
  ring

/-- Homogeneity of `gevreyNorm` under complex scalar multiplication. -/
theorem gevreyNorm_smul (L : Fin d → ℝ) (s σ θ : ℝ) (c : ℂ) (u : PeriodicBoxSobolev L s) :
    gevreyNorm L s σ θ (c • u) = ‖c‖ * gevreyNorm L s σ θ u := by
  rw [gevreyNorm_def, gevreyNormSq_def, gevreyNorm_def, gevreyNormSq_def]
  have hts : (∑' k, gevreyWeight L s σ θ k ^ 2 * ‖(c • u).coeff k‖ ^ 2) =
      ‖c‖ ^ 2 * ∑' k, gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [smul_coeff, norm_mul, mul_pow]; ring
  rw [hts, show boxVol L * (‖c‖ ^ 2 * ∑' k, gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2) =
    ‖c‖ ^ 2 * (boxVol L * ∑' k, gevreyWeight L s σ θ k ^ 2 * ‖u.coeff k‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

private lemma memℓp_gevreyEmbed {u : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u) :
    Memℓp (fun k ↦ normWeight L 0 k • ((gevreyWeight L s σ θ k : ℂ) * u.coeff k)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine hu.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (normWeight_nonneg L 0 k),
    Real.norm_of_nonneg (gevreyWeight_nonneg L s σ θ k), mul_pow, mul_pow, normWeight_sq,
    Real.rpow_zero, mul_one]
  ring

private def gevreyEmbed {u : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u) :
    PeriodicBoxSobolev L 0 :=
  ⟨fun k ↦ (gevreyWeight L s σ θ k : ℂ) * u.coeff k, memℓp_gevreyEmbed hu⟩

private lemma norm_gevreyEmbed {u : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u) :
    ‖gevreyEmbed hu‖ = gevreyNorm L s σ θ u := by
  refine (pow_left_inj₀ (norm_nonneg _) (gevreyNorm_nonneg _ _ _ _ _) two_ne_zero).1 ?_
  refine (hasSum_norm_sq (gevreyEmbed hu)).unique ?_
  convert hasSum_gevreyNormSq hu using 2 with k
  simp only [gevreyEmbed, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (gevreyWeight_nonneg L s σ θ k), mul_pow, Real.rpow_zero, mul_one]
  ring

/-- Addition preserves `MemGevrey`. -/
theorem memGevrey_add {u v : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u)
    (hv : MemGevrey L s σ θ v) :
    MemGevrey L s σ θ (u + v) := by
  have hm := (gevreyEmbed hu + gevreyEmbed hv).memℓp
  rw [memℓp_gen_iff (by norm_num)] at hm
  refine hm.congr fun k ↦ ?_
  have hcoeff : (gevreyEmbed hu + gevreyEmbed hv).coeff k =
      (gevreyWeight L s σ θ k : ℂ) * (u + v).coeff k := by
    simp only [add_coeff, gevreyEmbed]; ring
  rw [hcoeff, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (normWeight_nonneg L 0 k),
    Real.norm_of_nonneg (gevreyWeight_nonneg L s σ θ k), mul_pow, mul_pow, normWeight_sq,
    Real.rpow_zero, mul_one]
  ring

/-- Triangle inequality for `gevreyNorm` on `MemGevrey L s σ θ`. -/
theorem gevreyNorm_add_le {u v : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u)
    (hv : MemGevrey L s σ θ v) :
    gevreyNorm L s σ θ (u + v) ≤ gevreyNorm L s σ θ u + gevreyNorm L s σ θ v := by
  have heq : gevreyEmbed (memGevrey_add hu hv) = gevreyEmbed hu + gevreyEmbed hv := by
    ext k; simp only [gevreyEmbed, add_coeff]; ring
  rw [← norm_gevreyEmbed (memGevrey_add hu hv), ← norm_gevreyEmbed hu, ← norm_gevreyEmbed hv, heq]
  exact norm_add_le (gevreyEmbed hu) (gevreyEmbed hv)

/-- Subtraction preserves `MemGevrey`. -/
theorem memGevrey_sub {u v : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u)
    (hv : MemGevrey L s σ θ v) :
    MemGevrey L s σ θ (u - v) := by
  simpa only [sub_eq_add_neg] using memGevrey_add hu (memGevrey_neg hv)

/-- Triangle inequality for `gevreyNorm` of a difference on `MemGevrey L s σ θ`. -/
theorem gevreyNorm_sub_le {u v : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u)
    (hv : MemGevrey L s σ θ v) :
    gevreyNorm L s σ θ (u - v) ≤ gevreyNorm L s σ θ u + gevreyNorm L s σ θ v := by
  simpa only [sub_eq_add_neg, gevreyNorm_neg] using gevreyNorm_add_le hu (memGevrey_neg hv)

/-- Sobolev norm dominance `‖u‖ ≤ gevreyNorm L s σ θ u` for `σ ≥ 0` and `MemGevrey`. -/
theorem norm_le_gevreyNorm (hσ : 0 ≤ σ) {u : PeriodicBoxSobolev L s}
    (hu : MemGevrey L s σ θ u) :
    ‖u‖ ≤ gevreyNorm L s σ θ u := by
  have h := gevreyNorm_le_of_le (le_rfl : s ≤ s) (le_rfl : (0 : ℝ) ≤ 0) hσ
    (le_rfl : θ ≤ θ) hu
  have hinc : inclusion (le_rfl : s ≤ s) u = u := by ext k; simp
  rwa [hinc, gevreyNorm_zero_sigma] at h

/-- `spectralCutProj` preserves `MemGevrey`. -/
theorem memGevrey_spectralCutProj (C : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : MemGevrey L s σ θ u) :
    MemGevrey L s σ θ (spectralCutProj L s C u) := by
  rw [memGevrey_def] at hu ⊢
  refine hu.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)) fun k ↦ ?_
  rw [spectralCutProj_coeff]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0), MulZeroClass.mul_zero]
    exact mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)

/-- `spectralCutProj` is non-expansive in `gevreyNorm`. -/
theorem gevreyNorm_spectralCutProj_le (C : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : MemGevrey L s σ θ u) :
    gevreyNorm L s σ θ (spectralCutProj L s C u) ≤ gevreyNorm L s σ θ u := by
  have hsq : gevreyNorm L s σ θ (spectralCutProj L s C u) ^ 2 ≤ gevreyNorm L s σ θ u ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_gevreyNormSq (memGevrey_spectralCutProj C hu))
      (hasSum_gevreyNormSq hu)
    rw [spectralCutProj_coeff]
    split_ifs
    · exact le_rfl
    · simp [mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)]
  exact (pow_le_pow_iff_left₀ (gevreyNorm_nonneg _ _ _ _ _) (gevreyNorm_nonneg _ _ _ _ _)
    two_ne_zero).1 hsq

private lemma gevreyDamp_term_le (L : Fin d → ℝ) (s σ θ : ℝ) (w : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    normWeight L s k * ‖(Real.exp (-max σ 0 * (1 + freqSq L k) ^ θ) : ℂ) * w.coeff k‖ ≤
      normWeight L s k * ‖w.coeff k‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← _root_.mul_assoc, _root_.mul_comm (normWeight L s k), _root_.mul_assoc]
  have hexp : Real.exp (-max σ 0 * (1 + freqSq L k) ^ θ) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_right _ _))
      (Real.rpow_nonneg (one_add_freqSq_pos' L k).le θ))
  exact mul_le_of_le_one_left (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) hexp

/-- Exponential Gevrey damping operator `w ↦ (exp(-max σ 0 * (1 + freqSq L k)^θ) * w.coeff k)`. -/
def gevreyDamp (L : Fin d → ℝ) (s σ θ : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨fun k ↦ (Real.exp (-max σ 0 * (1 + freqSq L k) ^ θ) : ℂ) * w.coeff k,
        w.memℓp.mono' fun k ↦ by
          simpa only [norm_smul, Real.norm_of_nonneg (normWeight_nonneg L s k)] using
            gevreyDamp_term_le L s σ θ w k⟩
      map_add' := fun u v ↦ by ext k; simp only [add_coeff]; ring
      map_smul' := fun c u ↦ by ext k; simp only [smul_coeff, RingHom.id_apply]; ring }
    1 fun w ↦ norm_le_of_forall_le' zero_le_one fun k ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact gevreyDamp_term_le L s σ θ w k

theorem gevreyDamp_def (L : Fin d → ℝ) (s σ θ : ℝ) (w : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (gevreyDamp L s σ θ w).coeff k =
      (Real.exp (-max σ 0 * (1 + freqSq L k) ^ θ) : ℂ) * w.coeff k := by
  rw [gevreyDamp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

@[simp] theorem gevreyDamp_coeff (hσ : 0 ≤ σ) (w : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (gevreyDamp L s σ θ w).coeff k = (Real.exp (-σ * (1 + freqSq L k) ^ θ) : ℂ) * w.coeff k := by
  rw [gevreyDamp_def, max_eq_left hσ]

/-- `gevreyDamp` is a contraction on `PeriodicBoxSobolev L s` for `σ ≥ 0`. -/
theorem norm_gevreyDamp_le (hσ : 0 ≤ σ) (w : PeriodicBoxSobolev L s) :
    ‖gevreyDamp L s σ θ w‖ ≤ ‖w‖ :=
  norm_le_of_forall_le' zero_le_one (fun k ↦ by
    simpa only [gevreyDamp_coeff hσ, one_mul, max_eq_left hσ] using
      gevreyDamp_term_le L s σ θ w k) |>.trans_eq (one_mul _)

private lemma gevreyDamp_term_eq (hσ : 0 ≤ σ) (w : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    boxVol L * gevreyWeight L s σ θ k ^ 2 * ‖(gevreyDamp L s σ θ w).coeff k‖ ^ 2 =
      boxVol L * (1 + freqSq L k) ^ s * ‖w.coeff k‖ ^ 2 := by
  rw [gevreyDamp_coeff hσ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, gevreyWeight_def, mul_pow, mul_pow, sobolevWeight_sq]
  have hexp : Real.exp (σ * (1 + freqSq L k) ^ θ) ^ 2 *
      Real.exp (-σ * (1 + freqSq L k) ^ θ) ^ 2 = 1 := by
    rw [← mul_pow, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_pow]
  calc
    boxVol L * ((1 + freqSq L k) ^ s * Real.exp (σ * (1 + freqSq L k) ^ θ) ^ 2) *
        (Real.exp (-σ * (1 + freqSq L k) ^ θ) ^ 2 * ‖w.coeff k‖ ^ 2) =
        boxVol L * (1 + freqSq L k) ^ s *
          (Real.exp (σ * (1 + freqSq L k) ^ θ) ^ 2 *
            Real.exp (-σ * (1 + freqSq L k) ^ θ) ^ 2) * ‖w.coeff k‖ ^ 2 := by ring
    _ = boxVol L * (1 + freqSq L k) ^ s * ‖w.coeff k‖ ^ 2 := by rw [hexp, mul_one]

/-- Every element in the image of `gevreyDamp L s σ θ` (`σ ≥ 0`) belongs to `MemGevrey`. -/
theorem memGevrey_gevreyDamp (hσ : 0 ≤ σ) (w : PeriodicBoxSobolev L s) :
    MemGevrey L s σ θ (gevreyDamp L s σ θ w) :=
  (hasSum_norm_sq w).summable.congr fun k ↦ (gevreyDamp_term_eq hσ w k).symm

/-- `gevreyDamp L s σ θ` is an isometry from `PeriodicBoxSobolev L s` onto `MemGevrey L s σ θ`. -/
theorem gevreyNorm_gevreyDamp (hσ : 0 ≤ σ) (w : PeriodicBoxSobolev L s) :
    gevreyNorm L s σ θ (gevreyDamp L s σ θ w) = ‖w‖ := by
  refine (pow_left_inj₀ (gevreyNorm_nonneg _ _ _ _ _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (hasSum_gevreyNormSq (memGevrey_gevreyDamp hσ w)).unique ?_
  convert hasSum_norm_sq w using 2 with k
  exact gevreyDamp_term_eq hσ w k

/-- Every `u` satisfying `MemGevrey L s σ θ u` (`σ ≥ 0`) arises as `gevreyDamp L s σ θ w` with
`‖w‖ = gevreyNorm L s σ θ u`. -/
theorem exists_gevreyDamp_eq_of_memGevrey (hσ : 0 ≤ σ) {u : PeriodicBoxSobolev L s}
    (hu : MemGevrey L s σ θ u) :
    ∃ w : PeriodicBoxSobolev L s, gevreyDamp L s σ θ w = u ∧ ‖w‖ = gevreyNorm L s σ θ u := by
  have hmem : Memℓp (fun k ↦ normWeight L s k •
      ((Real.exp (σ * (1 + freqSq L k) ^ θ) : ℂ) * u.coeff k)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine hu.congr fun k ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (normWeight_nonneg L s k), Real.norm_of_nonneg (Real.exp_pos _).le,
      normWeight_def, gevreyWeight_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (boxVol_pos L).le,
      sobolevWeight_sq]
    ring
  let w : PeriodicBoxSobolev L s :=
    ⟨fun k ↦ (Real.exp (σ * (1 + freqSq L k) ^ θ) : ℂ) * u.coeff k, hmem⟩
  have hdw : gevreyDamp L s σ θ w = u := by
    ext k
    rw [gevreyDamp_coeff hσ]
    change (Real.exp (-σ * (1 + freqSq L k) ^ θ) : ℂ) *
        ((Real.exp (σ * (1 + freqSq L k) ^ θ) : ℂ) * u.coeff k) = u.coeff k
    rw [← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  exact ⟨w, hdw, by rw [← gevreyNorm_gevreyDamp hσ w, hdw]⟩

/-- **Spectral tail estimate `(C₁)`**: for `MemGevrey L s σ θ u` with `σ ≥ 0`, `θ > 0`, and
`C ≥ 1`, `‖u - spectralCutProj L s C u‖ ≤ exp(-σ * C ^ θ) * gevreyNorm L s σ θ u`. -/
theorem norm_sub_spectralCutProj_le_of_memGevrey {C : ℝ} {u : PeriodicBoxSobolev L s}
    (hu : MemGevrey L s σ θ u) (hσ : 0 ≤ σ) (hθ : 0 < θ) (hC : 1 ≤ C) :
    ‖u - spectralCutProj L s C u‖ ≤ Real.exp (-σ * C ^ θ) * gevreyNorm L s σ θ u := by
  obtain ⟨w, rfl, hw⟩ := exists_gevreyDamp_eq_of_memGevrey hσ hu
  rw [← hw]
  refine norm_le_of_forall_le' (Real.exp_pos _).le fun k ↦ ?_
  rw [sub_coeff, spectralCutProj_coeff]
  split_ifs with hk
  · simp [mul_nonneg (Real.exp_pos _).le (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))]
  · rw [sub_zero, gevreyDamp_coeff hσ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← _root_.mul_assoc,
      _root_.mul_comm (normWeight L s k), _root_.mul_assoc]
    have hrpow : C ^ θ ≤ (1 + freqSq L k) ^ θ :=
      Real.rpow_le_rpow (by linarith) (lt_of_not_ge hk).le hθ.le
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith))
      (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))

private lemma rpow_add_le_add_rpow {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (u + v) ^ p ≤ u ^ p + v ^ p := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · simp [Real.zero_rpow hp_pos.ne']
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · simp [Real.zero_rpow hp_pos.ne']
  have huv : 0 < u + v := add_pos hu_pos hv_pos
  have h1 : u / (u + v) ≤ (u / (u + v)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hu_pos huv)
      ((div_le_one huv).2 (le_add_of_nonneg_right hv)) hp1
  have h2 : v / (u + v) ≤ (v / (u + v)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hv_pos huv)
      ((div_le_one huv).2 (le_add_of_nonneg_left hu)) hp1
  rw [Real.div_rpow hu huv.le] at h1
  rw [Real.div_rpow hv huv.le] at h2
  have hsum : 1 ≤ (u ^ p + v ^ p) / (u + v) ^ p := by
    rw [add_div]
    have : 1 = u / (u + v) + v / (u + v) := by field_simp [huv.ne']
    linarith
  simpa using (le_div_iff₀ (Real.rpow_pos_of_pos huv p)).1 hsum

/-- Subadditivity of Gevrey frequency exponent `(1 + freqSq L (k + m)) ^ θ ≤
(1 + freqSq L k) ^ θ + (1 + freqSq L m) ^ θ` for `0 ≤ θ ≤ 1 / 2`. -/
theorem one_add_freqSq_rpow_add_le (L : Fin d → ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (k m : Fin d → ℤ) :
    (1 + freqSq L (k + m)) ^ θ ≤ (1 + freqSq L k) ^ θ + (1 + freqSq L m) ^ θ := by
  have hcs : ∑ j : Fin d, freq L k j * freq L m j ≤
      Real.sqrt (freqSq L k) * Real.sqrt (freqSq L m) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun j ↦ freq L k j) (fun j ↦ freq L m j)
    rw [← freqSq_def, ← freqSq_def] at hsq
    calc
      ∑ j : Fin d, freq L k j * freq L m j ≤ |∑ j : Fin d, freq L k j * freq L m j| :=
        le_abs_self _
      _ = Real.sqrt ((∑ j : Fin d, freq L k j * freq L m j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (freqSq L k * freqSq L m) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (freqSq L k) * Real.sqrt (freqSq L m) := Real.sqrt_mul (freqSq_nonneg L k) _
  have hfreq_tri : freqSq L (k + m) ≤
      (Real.sqrt (freqSq L k) + Real.sqrt (freqSq L m)) ^ 2 := by
    rw [freqSq_def]
    calc
      ∑ j : Fin d, freq L (k + m) j ^ 2 =
          freqSq L k + freqSq L m + 2 * ∑ j : Fin d, freq L k j * freq L m j := by
        simp_rw [freq_add, add_sq, Finset.sum_add_distrib, ← freqSq_def, _root_.mul_assoc,
          ← Finset.mul_sum]
        ring
      _ ≤ freqSq L k + freqSq L m + 2 * (Real.sqrt (freqSq L k) * Real.sqrt (freqSq L m)) := by
        gcongr
      _ = (Real.sqrt (freqSq L k) + Real.sqrt (freqSq L m)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (freqSq_nonneg L k), Real.sq_sqrt (freqSq_nonneg L m)]; ring
  have hsqrt : Real.sqrt (1 + freqSq L (k + m)) ≤
      Real.sqrt (1 + freqSq L k) + Real.sqrt (1 + freqSq L m) := by
    have hprod : Real.sqrt (freqSq L k) * Real.sqrt (freqSq L m) ≤
        Real.sqrt (1 + freqSq L k) * Real.sqrt (1 + freqSq L m) :=
      mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : 1 + freqSq L (k + m) ≤
        (Real.sqrt (1 + freqSq L k) + Real.sqrt (1 + freqSq L m)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (one_add_freqSq_pos' L k).le,
        Real.sq_sqrt (one_add_freqSq_pos' L m).le]
      have h2 := hfreq_tri
      rw [add_sq, Real.sq_sqrt (freqSq_nonneg L k), Real.sq_sqrt (freqSq_nonneg L m)] at h2
      linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hpow : Real.sqrt (1 + freqSq L (k + m)) ^ (2 * θ) ≤
      (Real.sqrt (1 + freqSq L k) + Real.sqrt (1 + freqSq L m)) ^ (2 * θ) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt (by linarith)
  have hsub := rpow_add_le_add_rpow (Real.sqrt_nonneg (1 + freqSq L k))
    (Real.sqrt_nonneg (1 + freqSq L m)) (by linarith : 0 ≤ 2 * θ) (by linarith : 2 * θ ≤ 1)
  have hsimp (z : Fin d → ℤ) : Real.sqrt (1 + freqSq L z) ^ (2 * θ) = (1 + freqSq L z) ^ θ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (one_add_freqSq_pos' L z).le]
    congr 1; ring
  have hres := hpow.trans hsub
  simpa only [hsimp] using hres

private lemma gevrey_mul_aux {L : Fin d → ℝ} {s σ θ : ℝ} (hs : (d : ℝ) / 2 < s)
    (hσ : 0 ≤ σ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) {u v : PeriodicBoxSobolev L s}
    (hu : MemGevrey L s σ θ u) (hv : MemGevrey L s σ θ v) :
    MemGevrey L s σ θ (mul hs u v) ∧
      gevreyNorm L s σ θ (mul hs u v) ≤
        algConst L s * gevreyNorm L s σ θ u * gevreyNorm L s σ θ v := by
  obtain ⟨w₁, hu_eq, hw₁⟩ := exists_gevreyDamp_eq_of_memGevrey hσ hu
  obtain ⟨w₂, hv_eq, hw₂⟩ := exists_gevreyDamp_eq_of_memGevrey hσ hv
  let abs1 : PeriodicBoxSobolev L s :=
    ⟨fun k ↦ (‖w₁.coeff k‖ : ℂ), w₁.memℓp.mono' fun k ↦ by simp [Complex.norm_real]⟩
  let abs2 : PeriodicBoxSobolev L s :=
    ⟨fun k ↦ (‖w₂.coeff k‖ : ℂ), w₂.memℓp.mono' fun k ↦ by simp [Complex.norm_real]⟩
  have hnorm_abs (w a : PeriodicBoxSobolev L s) (ha : ∀ k, a.coeff k = (‖w.coeff k‖ : ℂ)) :
      ‖a‖ = ‖w‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    refine (hasSum_norm_sq a).unique ?_
    convert hasSum_norm_sq w using 2 with k
    rw [ha, Complex.norm_real, norm_norm]
  have hn1 := hnorm_abs w₁ abs1 fun _ ↦ rfl
  have hn2 := hnorm_abs w₂ abs2 fun _ ↦ rfl
  have hsumm_prod (a b : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
      Summable fun m ↦ ‖a.coeff m‖ * ‖b.coeff (k - m)‖ := by
    have hbd (m : Fin d → ℤ) : ‖b.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖b‖ := by
      rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
      refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (norm_coeff_le b (k - m))
      rw [normWeight_def]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (one_le_sobolevWeight L (nonneg_of_div_two_lt hs) _)
    exact ((summable_norm_coeff hs a).mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖b‖)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ mul_le_mul_of_nonneg_left (hbd m) (norm_nonneg _)
  have hpt_le (k : Fin d → ℤ) :
      boxVol L * gevreyWeight L s σ θ k ^ 2 * ‖(mul hs u v).coeff k‖ ^ 2 ≤
        boxVol L * (1 + freqSq L k) ^ s * ‖(mul hs abs1 abs2).coeff k‖ ^ 2 := by
    have h1 : ‖(mul hs u v).coeff k‖ ≤ ∑' m, ‖u.coeff m‖ * ‖v.coeff (k - m)‖ := by
      rw [mul_coeff]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun m ↦ norm_mul _ _)
      simpa only [norm_mul] using hsumm_prod u v k
    have h2 : Real.exp (σ * (1 + freqSq L k) ^ θ) * ∑' m, ‖u.coeff m‖ * ‖v.coeff (k - m)‖ ≤
        ∑' m, ‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖ := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun m ↦ ?_) ((hsumm_prod u v k).mul_left _)
        (hsumm_prod w₁ w₂ k)
      rw [← hu_eq, ← hv_eq, gevreyDamp_coeff hσ, gevreyDamp_coeff hσ, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hsub := one_add_freqSq_rpow_add_le L hθ0 hθ1 m (k - m)
      rw [add_sub_cancel] at hsub
      have hexp : Real.exp (σ * (1 + freqSq L k) ^ θ) *
          (Real.exp (-σ * (1 + freqSq L m) ^ θ) * Real.exp (-σ * (1 + freqSq L (k - m)) ^ θ)) ≤
          1 := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]; nlinarith
      calc
        Real.exp (σ * (1 + freqSq L k) ^ θ) *
            (Real.exp (-σ * (1 + freqSq L m) ^ θ) * ‖w₁.coeff m‖ *
              (Real.exp (-σ * (1 + freqSq L (k - m)) ^ θ) * ‖w₂.coeff (k - m)‖)) =
            (Real.exp (σ * (1 + freqSq L k) ^ θ) * (Real.exp (-σ * (1 + freqSq L m) ^ θ) *
              Real.exp (-σ * (1 + freqSq L (k - m)) ^ θ))) *
              (‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖) := by
          ring
        _ ≤ 1 * (‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = ‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖ := one_mul _
    have h3 : ‖(mul hs abs1 abs2).coeff k‖ = ∑' m, ‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖ := by
      have hhas : HasSum (fun m ↦ ((‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖ : ℝ) : ℂ))
          ((∑' m, ‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖ : ℝ) : ℂ) :=
        (hsumm_prod w₁ w₂ k).hasSum.mapL Complex.ofRealCLM
      have heq : (mul hs abs1 abs2).coeff k =
          ((∑' m, ‖w₁.coeff m‖ * ‖w₂.coeff (k - m)‖ : ℝ) : ℂ) := by
        rw [mul_coeff]
        refine (tsum_congr fun m ↦ ?_).trans hhas.tsum_eq
        change (‖w₁.coeff m‖ : ℂ) * (‖w₂.coeff (k - m)‖ : ℂ) = _
        push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
    have hsq_le : (Real.exp (σ * (1 + freqSq L k) ^ θ) * ‖(mul hs u v).coeff k‖) ^ 2 ≤
        ‖(mul hs abs1 abs2).coeff k‖ ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [h3]; exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans h2
    have hV_pos : 0 ≤ boxVol L * (1 + freqSq L k) ^ s :=
      mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (one_add_freqSq_pos' L k).le s)
    rw [gevreyWeight_def, mul_pow, sobolevWeight_sq]
    calc
      boxVol L * ((1 + freqSq L k) ^ s * Real.exp (σ * (1 + freqSq L k) ^ θ) ^ 2) *
          ‖(mul hs u v).coeff k‖ ^ 2 =
          boxVol L * (1 + freqSq L k) ^ s *
            (Real.exp (σ * (1 + freqSq L k) ^ θ) * ‖(mul hs u v).coeff k‖) ^ 2 := by ring
      _ ≤ boxVol L * (1 + freqSq L k) ^ s * ‖(mul hs abs1 abs2).coeff k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hV_pos
  have hmem : MemGevrey L s σ θ (mul hs u v) :=
    (hasSum_norm_sq (mul hs abs1 abs2)).summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (boxVol_pos L).le (sq_nonneg _)) (sq_nonneg _)) hpt_le
  refine ⟨hmem, ?_⟩
  have hnorm_sq : gevreyNorm L s σ θ (mul hs u v) ^ 2 ≤ ‖mul hs abs1 abs2‖ ^ 2 :=
    hasSum_le hpt_le (hasSum_gevreyNormSq hmem) (hasSum_norm_sq (mul hs abs1 abs2))
  exact ((pow_le_pow_iff_left₀ (gevreyNorm_nonneg _ _ _ _ _) (norm_nonneg _) two_ne_zero).1
    hnorm_sq).trans ((norm_mul_le hs abs1 abs2).trans_eq (by rw [hn1, hn2, hw₁, hw₂]))

/-- **Gevrey Banach algebra closure**: for `s > d / 2`, `σ ≥ 0`, and `0 ≤ θ ≤ 1 / 2`,
`mul hs u v` preserves `MemGevrey L s σ θ`. -/
theorem memGevrey_mul {s σ θ : ℝ} (hs : (d : ℝ) / 2 < s) (hσ : 0 ≤ σ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) {u v : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u)
    (hv : MemGevrey L s σ θ v) :
    MemGevrey L s σ θ (mul hs u v) :=
  (gevrey_mul_aux hs hσ hθ0 hθ1 hu hv).1

/-- **Gevrey Banach algebra norm bound**: for `s > d / 2`, `σ ≥ 0`, and `0 ≤ θ ≤ 1 / 2`,
`gevreyNorm L s σ θ (mul hs u v) ≤ algConst L s * gevreyNorm L s σ θ u * gevreyNorm L s σ θ v`. -/
theorem gevreyNorm_mul_le {s σ θ : ℝ} (hs : (d : ℝ) / 2 < s) (hσ : 0 ≤ σ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) {u v : PeriodicBoxSobolev L s} (hu : MemGevrey L s σ θ u)
    (hv : MemGevrey L s σ θ v) :
    gevreyNorm L s σ θ (mul hs u v) ≤
      algConst L s * gevreyNorm L s σ θ u * gevreyNorm L s σ θ v :=
  (gevrey_mul_aux hs hσ hθ0 hθ1 hu hv).2

/-- The heat flow `heatSemigroup L s t u` (`t ≥ 0`) maps `Hˢ` isometrically into Gevrey class
`θ = 1`, `σ = t`. -/
theorem gevreyNorm_heatSemigroup {t : ℝ} (ht : 0 ≤ t) (u : PeriodicBoxSobolev L s) :
    gevreyNorm L s t 1 (heatSemigroup L s t u) = ‖u‖ := by
  have heq : heatSemigroup L s t u = gevreyDamp L s t 1 u := by
    ext k; rw [heatSemigroup_coeff ht, gevreyDamp_coeff ht, Real.rpow_one]
  rw [heq, gevreyNorm_gevreyDamp ht u]

/-- For `0 ≤ σ ≤ t`, `heatSemigroup L s t u` belongs to `MemGevrey L s σ 1`. -/
theorem memGevrey_heatSemigroup {t : ℝ} (hσ : 0 ≤ σ) (hσt : σ ≤ t)
    (u : PeriodicBoxSobolev L s) :
    MemGevrey L s σ 1 (heatSemigroup L s t u) := by
  have ht : 0 ≤ t := hσ.trans hσt
  have h := memGevrey_of_le (le_rfl : s ≤ s) hσ hσt (le_rfl : (1 : ℝ) ≤ 1)
    (memGevrey_gevreyDamp (θ := 1) ht u)
  have heq : inclusion (le_rfl : s ≤ s) (gevreyDamp L s t 1 u) = heatSemigroup L s t u := by
    ext k; rw [inclusion_coeff, gevreyDamp_coeff ht, heatSemigroup_coeff ht, Real.rpow_one]
  rwa [heq] at h

private lemma heatSmooth_gevrey_term {t : ℝ} (ht : 0 < t) (hrs : r ≤ s) (hσt : σ < t)
    (u : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    boxVol L * gevreyWeight L s σ 1 k ^ 2 * ‖(heatSmooth L r s t ht hrs u).coeff k‖ ^ 2 =
      boxVol L * (1 + freqSq L k) ^ s *
        ‖(heatSmooth L r s (t - σ) (sub_pos.2 hσt) hrs u).coeff k‖ ^ 2 := by
  rw [heatSmooth_coeff, heatSmooth_coeff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    gevreyWeight_def, Real.rpow_one, mul_pow, mul_pow, mul_pow, sobolevWeight_sq]
  have hexp : Real.exp (σ * (1 + freqSq L k)) ^ 2 * Real.exp (-t * (1 + freqSq L k)) ^ 2 =
      Real.exp (-(t - σ) * (1 + freqSq L k)) ^ 2 := by
    rw [← mul_pow, ← Real.exp_add]; congr 2; ring
  calc
    boxVol L * ((1 + freqSq L k) ^ s * Real.exp (σ * (1 + freqSq L k)) ^ 2) *
        (Real.exp (-t * (1 + freqSq L k)) ^ 2 * ‖u.coeff k‖ ^ 2) =
        boxVol L * (1 + freqSq L k) ^ s *
          ((Real.exp (σ * (1 + freqSq L k)) ^ 2 * Real.exp (-t * (1 + freqSq L k)) ^ 2) *
            ‖u.coeff k‖ ^ 2) := by ring
    _ = boxVol L * (1 + freqSq L k) ^ s *
          (Real.exp (-(t - σ) * (1 + freqSq L k)) ^ 2 * ‖u.coeff k‖ ^ 2) := by rw [hexp]

/-- For `σ < t` and `r ≤ s`, `heatSmooth L r s t ht hrs u` belongs to `MemGevrey L s σ 1`. -/
theorem memGevrey_heatSmooth {t : ℝ} (ht : 0 < t) (hrs : r ≤ s) (hσt : σ < t)
    (u : PeriodicBoxSobolev L r) :
    MemGevrey L s σ 1 (heatSmooth L r s t ht hrs u) :=
  (hasSum_norm_sq (heatSmooth L r s (t - σ) (sub_pos.2 hσt) hrs u)).summable.congr fun k ↦
    (heatSmooth_gevrey_term ht hrs hσt u k).symm

/-- Quantitative Gevrey smoothing bound for `heatSmooth` when `σ < t`. -/
theorem gevreyNorm_heatSmooth_le {t : ℝ} (ht : 0 < t) (hrs : r ≤ s) (hσt : σ < t)
    (u : PeriodicBoxSobolev L r) :
    gevreyNorm L s σ 1 (heatSmooth L r s t ht hrs u) ≤
      ((s - r) / (2 * Real.exp 1 * (t - σ))) ^ ((s - r) / 2) * ‖u‖ := by
  have heq : gevreyNorm L s σ 1 (heatSmooth L r s t ht hrs u) =
      ‖heatSmooth L r s (t - σ) (sub_pos.2 hσt) hrs u‖ := by
    refine (pow_left_inj₀ (gevreyNorm_nonneg _ _ _ _ _) (norm_nonneg _) two_ne_zero).1 ?_
    refine (hasSum_gevreyNormSq (memGevrey_heatSmooth ht hrs hσt u)).unique ?_
    convert hasSum_norm_sq (heatSmooth L r s (t - σ) (sub_pos.2 hσt) hrs u) using 2 with k
    exact heatSmooth_gevrey_term ht hrs hσt u k
  exact heq.trans_le (norm_heatSmooth_le (sub_pos.2 hσt) hrs u)

end GevreyClasses

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete real single-mode cosine witness `e₁ + e_{-1}` in `PeriodicBoxSobolev ![2π] s`. -/
def realCosineMode (s : ℝ) : PeriodicBoxSobolev ![2 * Real.pi] s :=
  single ![2 * Real.pi] s (fun _ ↦ 1) 1 + single ![2 * Real.pi] s (fun _ ↦ -1) 1

theorem realCosineMode_def (s : ℝ) :
    realCosineMode s =
      single ![2 * Real.pi] s (fun _ ↦ 1) 1 + single ![2 * Real.pi] s (fun _ ↦ -1) 1 := by rfl

/-- `realCosineMode s` is nonzero for every `s : ℝ`. -/
theorem realCosineMode_ne_zero (s : ℝ) : realCosineMode s ≠ 0 := by
  intro h
  have hc := congrArg (fun u : PeriodicBoxSobolev ![2 * Real.pi] s ↦ u.coeff (fun _ ↦ 1)) h
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ : Fin 1 ↦ (-1 : ℤ)) := by
    intro heq; have := congrFun heq 0; norm_num at this
  simp [realCosineMode_def, hne] at hc

/-- `realCosineMode s` lies in the real-valued subspace `realSubmodule ![2π] s`. -/
theorem realCosineMode_mem_realSubmodule (s : ℝ) :
    realCosineMode s ∈ realSubmodule ![2 * Real.pi] s := by
  rw [mem_realSubmodule, realCosineMode_def]
  ext k
  simp only [conj_coeff, add_coeff, single_coeff]
  have h1 : (-k = fun _ : Fin 1 ↦ (1 : ℤ)) ↔ k = fun _ : Fin 1 ↦ (-1 : ℤ) := by
    rw [neg_eq_iff_eq_neg, show -(fun _ : Fin 1 ↦ (1 : ℤ)) = fun _ ↦ -1 by ext; simp]
  have h2 : (-k = fun _ : Fin 1 ↦ (-1 : ℤ)) ↔ k = fun _ : Fin 1 ↦ (1 : ℤ) := by
    rw [neg_eq_iff_eq_neg, show -(fun _ : Fin 1 ↦ (-1 : ℤ)) = fun _ ↦ 1 by ext; simp]
  simp only [h1, h2]
  split_ifs <;> simp

private lemma boxVol_two_pi : boxVol (![2 * Real.pi] : Fin 1 → ℝ) = 2 * Real.pi := by
  rw [boxVol_def, Fin.prod_univ_one, Matrix.cons_val_zero, safeLen_of_pos (by positivity)]

private lemma freqSq_two_pi (k : Fin 1 → ℤ) :
    freqSq (![2 * Real.pi] : Fin 1 → ℝ) k = (k 0 : ℝ) ^ 2 := by
  rw [freqSq_def, Fin.sum_univ_one, freq_of_pos (mul_pos two_pos Real.pi_pos)]
  simp only [Matrix.cons_val_zero]
  have hpi : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  rw [mul_div_cancel_left₀ _ hpi]

/-- `realCosineMode s` belongs to every Gevrey class `MemGevrey ![2π] s σ 1`. -/
theorem memGevrey_realCosineMode (s σ : ℝ) :
    MemGevrey ![2 * Real.pi] s σ 1 (realCosineMode s) := by
  rw [memGevrey_def]
  refine summable_of_ne_finset_zero (s := {fun _ ↦ 1, fun _ ↦ -1}) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [realCosineMode_def, hk.1, hk.2]

/-- Exact Gevrey norm formula for `realCosineMode s`. -/
theorem gevreyNorm_realCosineMode (s σ : ℝ) :
    gevreyNorm ![2 * Real.pi] s σ 1 (realCosineMode s) =
      2 * Real.sqrt Real.pi * (2 : ℝ) ^ (s / 2) * Real.exp (2 * σ) := by
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ : Fin 1 ↦ (-1 : ℤ)) := by
    intro h; have := congrFun h 0; norm_num at this
  have hsum : ∑' k, gevreyWeight ![2 * Real.pi] s σ 1 k ^ 2 * ‖(realCosineMode s).coeff k‖ ^ 2 =
      gevreyWeight ![2 * Real.pi] s σ 1 (fun _ ↦ 1) ^ 2 * 1 +
        gevreyWeight ![2 * Real.pi] s σ 1 (fun _ ↦ -1) ^ 2 * 1 := by
    rw [tsum_eq_sum (s := {fun _ ↦ 1, fun _ ↦ -1}) fun k hk ↦ ?_]
    · rw [Finset.sum_pair hne]; simp [realCosineMode_def, hne, hne.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [realCosineMode_def, hk.1, hk.2]
  have hw (a : ℤ) (ha : (a : ℝ) ^ 2 = 1) :
      gevreyWeight ![2 * Real.pi] s σ 1 (fun _ ↦ a) = (2 : ℝ) ^ (s / 2) * Real.exp (2 * σ) := by
    rw [gevreyWeight_def, sobolevWeight_def, freqSq_two_pi, ha, Real.rpow_one,
      one_add_one_eq_two, _root_.mul_comm σ 2]
  rw [gevreyNorm_def, gevreyNormSq_def, hsum, hw 1 (by norm_num), hw (-1) (by norm_num),
    boxVol_two_pi]
  have hrad : 2 * Real.pi * (((2 : ℝ) ^ (s / 2) * Real.exp (2 * σ)) ^ 2 * 1 +
      ((2 : ℝ) ^ (s / 2) * Real.exp (2 * σ)) ^ 2 * 1) =
      (2 * Real.sqrt Real.pi * (2 : ℝ) ^ (s / 2) * Real.exp (2 * σ)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  rw [hrad, Real.sqrt_sq (by positivity)]

private lemma summable_algebraicDecay_lp :
    Summable fun k : Fin 1 → ℤ ↦ ‖(((1 + (k 0 : ℝ) ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)‖ ^ (2 : ℕ) := by
  have h1 : Summable fun n : ℤ ↦ ((1 + (n : ℝ) ^ 2) ^ (-2 : ℝ)) ^ 2 := by
    have hbd : Summable fun n : ℤ ↦ |(n : ℝ)| ^ (-8 : ℝ) :=
      Real.summable_abs_int_rpow (by norm_num)
    refine Summable.of_norm_bounded_eventually hbd ?_
    filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
    have hn_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity)]
    refine (Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by norm_num)).trans_eq ?_
    rw [← sq_abs (n : ℝ), ← Real.rpow_natCast |(n : ℝ)| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; norm_num
  have h2 : Summable fun k : Fin 1 → ℤ ↦ ((1 + (k 0 : ℝ) ^ 2) ^ (-2 : ℝ)) ^ 2 :=
    h1.comp_injective fun a b h ↦ funext fun j ↦ by fin_cases j; exact h
  refine h2.congr fun k ↦ ?_
  rw [Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + (k 0 : ℝ) ^ 2) _)]

/-- Concrete `1D` Sobolev element with algebraic decay `(1 + k^2)^{-2}` constructed via `ofℓ2`. -/
def algebraicDecayWitness (L : Fin 1 → ℝ) (s : ℝ) : PeriodicBoxSobolev L s :=
  ofℓ2 ⟨fun k ↦ (((1 + (k 0 : ℝ) ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_algebraicDecay_lp⟩

theorem algebraicDecayWitness_def (L : Fin 1 → ℝ) (s : ℝ) (k : Fin 1 → ℤ) :
    (algebraicDecayWitness L s).coeff k =
      (((normWeight L s k)⁻¹ : ℝ) : ℂ) * (((1 + (k 0 : ℝ) ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) := by
  simp [algebraicDecayWitness, Complex.ofReal_inv]

/-- **Sharpness witness**: `algebraicDecayWitness L s` belongs to `PeriodicBoxSobolev L s`, yet
fails `MemGevrey L s σ θ` for every `σ > 0` and `θ > 0`. -/
theorem not_memGevrey_algebraicDecayWitness (L : Fin 1 → ℝ) (s : ℝ) {σ θ : ℝ}
    (hσ : 0 < σ) (hθ : 0 < θ) :
    ¬ MemGevrey L s σ θ (algebraicDecayWitness L s) := by
  intro hmem
  rw [memGevrey_def] at hmem
  let seq : ℕ → ℝ := fun n ↦
    boxVol L * gevreyWeight L s σ θ (fun _ ↦ (n : ℤ)) ^ 2 *
      ‖(algebraicDecayWitness L s).coeff (fun _ ↦ (n : ℤ))‖ ^ 2
  have hinj : Function.Injective (fun n : ℕ ↦ (fun _ : Fin 1 ↦ (n : ℤ))) := fun a b h ↦
    Int.ofNat.inj (congrFun h 0)
  have hlim : Tendsto seq atTop (𝓝 0) := (hmem.comp_injective hinj).tendsto_atTop_zero
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / θ)
  have hm_ge : 8 ≤ 2 * θ * (m : ℝ) := by have := (div_lt_iff₀' hθ).1 hm; linarith
  let c : ℝ := (2 * Real.pi / safeLen (L 0)) ^ 2
  have hc : 0 < c := by have := safeLen_pos (L 0); positivity
  let κ : ℝ := (2 * σ * c ^ θ) ^ m / (16 * (Nat.factorial m : ℝ))
  have hκ : 0 < κ := by positivity
  have hlb : ∀ n ≥ 1, κ ≤ seq n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoeff : seq n = (1 + (n : ℝ) ^ 2) ^ (-4 : ℝ) *
        Real.exp (2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ) := by
      dsimp only [seq]
      rw [algebraicDecayWitness_def, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (normWeight_nonneg L s _)),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, inv_pow,
        gevreyWeight_def, mul_pow, sobolevWeight_sq, normWeight_sq]
      simp only [Int.cast_natCast]
      rw [← Real.rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (-2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
        ← Real.exp_nat_mul]
      have hV : boxVol L ≠ 0 := (boxVol_pos L).ne'
      have hS : (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ s ≠ 0 :=
        (Real.rpow_pos_of_pos (one_add_freqSq_pos' L _) s).ne'
      rw [show (-2 : ℝ) * ((2 : ℕ) : ℝ) = (-4 : ℝ) by norm_num,
        show ((2 : ℕ) : ℝ) * (σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ) =
          2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ by norm_num; ring]
      calc
        boxVol L * ((1 + freqSq L (fun _ ↦ (n : ℤ))) ^ s *
              Real.exp (2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ)) *
            ((boxVol L * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ s)⁻¹ * (1 + (n : ℝ) ^ 2) ^ (-4 : ℝ)) =
            (boxVol L * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ s *
              (boxVol L * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ s)⁻¹) *
              ((1 + (n : ℝ) ^ 2) ^ (-4 : ℝ) *
                Real.exp (2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ)) := by ring
        _ = (1 + (n : ℝ) ^ 2) ^ (-4 : ℝ) *
              Real.exp (2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ) := by
          rw [mul_inv_cancel₀ (mul_ne_zero hV hS), one_mul]
    have hfreq : c * (n : ℝ) ^ 2 ≤ 1 + freqSq L (fun _ ↦ (n : ℤ)) := by
      rw [freqSq_def, Fin.sum_univ_one, freq_def]
      simp only [Int.cast_natCast]
      have hceq : (2 * Real.pi * (n : ℝ) / safeLen (L 0)) ^ 2 = c * (n : ℝ) ^ 2 := by
        dsimp only [c]; ring
      linarith
    have hpow_alg : (16 : ℝ)⁻¹ * (n : ℝ) ^ (-8 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ (-4 : ℝ) := by
      have h2n : 1 + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2n (by norm_num)).trans_eq' ?_
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul hn_pos.le]
      norm_num
    have hexp_ge : ((2 * σ * c ^ θ) ^ m / (Nat.factorial m : ℝ)) * (n : ℝ) ^ (8 : ℝ) ≤
        Real.exp (2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ) := by
      have hr1 : c ^ θ * (n : ℝ) ^ (2 * θ) ≤ (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ := by
        have h1 := Real.rpow_le_rpow (by positivity) hfreq hθ.le
        rw [Real.mul_rpow hc.le (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_mul hn_pos.le] at h1
        exact h1
      have harg : 2 * σ * c ^ θ * (n : ℝ) ^ (2 * θ) ≤
          2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ := by nlinarith
      have hpow_n : (n : ℝ) ^ (8 : ℝ) ≤ ((n : ℝ) ^ (2 * θ)) ^ m := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (2 * θ)) m, ← Real.rpow_mul hn_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hn1 hm_ge
      calc
        ((2 * σ * c ^ θ) ^ m / (Nat.factorial m : ℝ)) * (n : ℝ) ^ (8 : ℝ) ≤
            ((2 * σ * c ^ θ) ^ m / (Nat.factorial m : ℝ)) * ((n : ℝ) ^ (2 * θ)) ^ m := by
          gcongr
        _ = (2 * σ * c ^ θ * (n : ℝ) ^ (2 * θ)) ^ m / (Nat.factorial m : ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_pow]
        _ ≤ Real.exp (2 * σ * c ^ θ * (n : ℝ) ^ (2 * θ)) :=
          Real.pow_div_factorial_le_exp _ (by positivity) m
        _ ≤ Real.exp (2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ) := Real.exp_le_exp.2 harg
    have hmul := mul_le_mul hpow_alg hexp_ge (by positivity) (by positivity)
    have hn_pow : (n : ℝ) ^ (-8 : ℝ) * (n : ℝ) ^ (8 : ℝ) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hcoeff]
    calc
      κ = ((16 : ℝ)⁻¹ * ((2 * σ * c ^ θ) ^ m / (Nat.factorial m : ℝ))) *
          ((n : ℝ) ^ (-8 : ℝ) * (n : ℝ) ^ (8 : ℝ)) := by dsimp only [κ]; rw [hn_pow]; ring
      _ = ((16 : ℝ)⁻¹ * (n : ℝ) ^ (-8 : ℝ)) *
          (((2 * σ * c ^ θ) ^ m / (Nat.factorial m : ℝ)) * (n : ℝ) ^ (8 : ℝ)) := by ring
      _ ≤ (1 + (n : ℝ) ^ 2) ^ (-4 : ℝ) *
          Real.exp (2 * σ * (1 + freqSq L (fun _ ↦ (n : ℤ))) ^ θ) := hmul
  have hlim_ge : κ ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hlb⟩)
  linarith

end Witnesses

end PeriodicBox
