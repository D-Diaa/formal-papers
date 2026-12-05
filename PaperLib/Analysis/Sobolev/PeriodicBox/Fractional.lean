module

public import PaperLib.Analysis.Sobolev.PeriodicBox.PeriodicCalculus
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fractional Periodic Laplacians, Spectral Projectors, and 2D Fourier `ℓ¹` Bounds

This module extends `PeriodicBox.Basic`, `PeriodicBox.Embedding`, and `PeriodicCalculus` with four
analytical tools on periodic box Sobolev spaces `PeriodicBoxSobolev L s`:

1. **Zero-mean extensions, real-valued subspaces, and the real Hilbert inner product**: extra
   `IsZeroMean` compatibility lemmas (`real_smul`, `conj_iff`, `inclusion_iff`, `negLaplacian`,
   `single_of_ne_zero`), `IsReal` extensions (`conj_iff`, `conj`, `inclusion_iff`, `negLaplacian`),
   reality of `⟪u, v⟫_ℂ` on real-valued fields, and `realInner u v = (⟪u, v⟫_ℂ).re` with
   symmetry, Cauchy–Schwarz, linearity, Parseval identity, and `L²(Ω)` compatibility.
2. **Minimum positive frequency and periodic fractional Laplacian**:
   `minFreq L = 2 * π / maxLen L`,
   `fracLaplacianWeight`, bounded operators `fracLaplacian L s σ : Hˢ →L[ℂ] Hˢ⁻σ` and
   `fracLaplacianL2 L σ hσ : Hˢ →L[ℂ] H⁰` (`σ ≤ s`), compatibility with `conj`, `inclusion`,
   and `negLaplacian`, `H⁰` symmetry, and the fractional Poincaré inequality.
3. **Sharp spectral frequency projectors**: radial cutoffs `spectralProj L s κ` (`P_κ`),
   complements `spectralProjCompl L s κ` (`Q_κ = I - P_κ`), and bands `spectralBand L s κ₁ κ₂`,
   commuting with `conj`, `inclusion`, and fractional Laplacians, plus sharp spectral Bernstein
   and Poincaré inequalities.
4. **2D Fourier `ℓ¹(ℤ²)` bounds**: finite-mode `ℓ¹` estimates for `spectralProj L s κ u` and
   the scale-invariant 2D Agmon Fourier `ℓ¹` inequality for zero-mean `H²` fields.

## Main declarations

* Zero-mean extensions, reality, and real inner product: `PeriodicBox.IsReal.negLaplacian`,
  `PeriodicBox.im_inner_eq_zero_of_isReal`, `PeriodicBox.realInner`,
  `PeriodicBox.hasSum_realInner`, `PeriodicBox.realInner_toL2`.
* Minimum frequency and fractional Laplacian: `PeriodicBox.minFreq`,
  `PeriodicBox.minFreq_sq_le_freqSq`, `PeriodicBox.fracLaplacianWeight`,
  `PeriodicBox.fracLaplacianConst`, `PeriodicBox.fracLaplacian`, `PeriodicBox.fracLaplacianL2`,
  `PeriodicBox.inner_fracLaplacianL2_eq`, `PeriodicBox.mul_norm_fracLaplacianL2_le`.
* Sharp spectral projectors: `PeriodicBox.spectralProj`, `PeriodicBox.spectralProjCompl`,
  `PeriodicBox.spectralBand`, `PeriodicBox.norm_fracLaplacianL2_spectralProj_le_of_le`,
  `PeriodicBox.mul_norm_fracLaplacianL2_spectralProjCompl_le`.
* 2D Fourier `ℓ¹` and Agmon bounds: `PeriodicBox.summable_norm_coeff_of_spectralProj`,
  `PeriodicBox.tsum_norm_coeff_spectralProj_le`, `PeriodicBox.summable_norm_coeff_of_rpow_two`,
  `PeriodicBox.tsum_norm_coeff_le_of_isZeroMean`, `PeriodicBox.tsum_norm_coeff_le_of_const_box`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PaperLib.PeriodicBox
open scoped ENNReal InnerProductSpace

namespace PeriodicBox

/-! ### Private Helpers -/

private theorem norm_normWeight_local {d : ℕ} (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    ‖normWeight L s k‖ = normWeight L s k :=
  Real.norm_of_nonneg (normWeight_nonneg L s k)

private theorem hasSum_sq_normWeight_coeff {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]

private theorem memℓp_of_forall_coeff_le {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {c : (Fin d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖c k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ normWeight L t k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_normWeight_local,
    norm_normWeight_local, Real.norm_of_nonneg hC]
  exact h k

private theorem norm_le_of_forall_coeff_le {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {v : PeriodicBoxSobolev L t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖v.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_coeff v)
      ((hasSum_sq_normWeight_coeff u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

private theorem mul_norm_le_of_forall_coeff_le {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {v : PeriodicBoxSobolev L t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, C * (normWeight L s k * ‖u.coeff k‖) ≤ normWeight L t k * ‖v.coeff k‖) :
    C * ‖u‖ ≤ ‖v‖ := by
  have hnn : 0 ≤ C * ‖u‖ := mul_nonneg hC (norm_nonneg _)
  have hle : (C * ‖u‖) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) ((hasSum_sq_normWeight_coeff u).mul_left (C ^ 2))
      (hasSum_sq_normWeight_coeff v)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hC (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)))
      (h k) 2
  exact (pow_le_pow_iff_left₀ hnn (norm_nonneg _) two_ne_zero).1 hle

/-! ### 1. Zero-Mean, Real-Valued Fields, and Real Inner Product -/

section ZeroMeanAndRealInner

variable {d : ℕ} {L : Fin d → ℝ} {s t : ℝ}

theorem IsZeroMean.real_smul (r : ℝ) {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    IsZeroMean (r • u) := by
  simp only [isZeroMean_iff, real_smul_coeff] at hu ⊢; rw [hu, MulZeroClass.mul_zero]

theorem isZeroMean_conj_iff (u : PeriodicBoxSobolev L s) :
    IsZeroMean (conj u) ↔ IsZeroMean u := by
  simp only [isZeroMean_iff, conj_coeff, neg_zero, map_eq_zero]

theorem isZeroMean_inclusion_iff (h : t ≤ s) (u : PeriodicBoxSobolev L s) :
    IsZeroMean (inclusion h u) ↔ IsZeroMean u := by simp only [isZeroMean_iff, inclusion_coeff]

theorem isZeroMean_negLaplacian (u : PeriodicBoxSobolev L (s + 2)) :
    IsZeroMean (negLaplacian L s u) := by simp [isZeroMean_iff]

theorem isZeroMean_single_of_ne_zero {k : Fin d → ℤ} (hk : k ≠ 0) (c : ℂ) :
    IsZeroMean (single L s k c) := by simp [isZeroMean_iff, hk.symm]

theorem isReal_conj_iff (u : PeriodicBoxSobolev L s) :
    IsReal (conj u) ↔ IsReal u := by
  simp only [isReal_def, conj_conj]; exact eq_comm

theorem IsReal.conj {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (conj u) := (isReal_conj_iff u).2 hu

theorem isReal_inclusion_iff (h : t ≤ s) (u : PeriodicBoxSobolev L s) :
    IsReal (inclusion h u) ↔ IsReal u := by
  simp only [isReal_iff_coeff, inclusion_coeff]

theorem IsReal.negLaplacian {u : PeriodicBoxSobolev L (s + 2)} (hu : IsReal u) :
    IsReal (negLaplacian L s u) := by
  rw [isReal_iff_coeff] at hu ⊢
  intro k; simp only [negLaplacian_coeff, freqSq_neg, map_mul, Complex.conj_ofReal, hu k]

/-- Conjugation flips the complex Sobolev inner product to its complex conjugate. -/
theorem inner_conj_eq_conj (u v : PeriodicBoxSobolev L s) :
    ⟪conj u, conj v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := by
  rw [← (hasSum_inner (conj u) (conj v)).tsum_eq, ← Complex.conjCLE_apply,
    ← (hasSum_inner u v).tsum_eq, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp_rw [Equiv.neg_apply, Complex.conjCLE_apply, conj_coeff, neg_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_conj, freqSq_neg]

/-- The complex inner product of two real-valued periodic Sobolev fields has zero imaginary
part. -/
theorem im_inner_eq_zero_of_isReal {u v : PeriodicBoxSobolev L s}
    (hu : IsReal u) (hv : IsReal v) : (⟪u, v⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.1 <| by rw [← inner_conj_eq_conj u v, hu, hv]

/-- The complex inner product of two real-valued fields equals its real part coerced to `ℂ`. -/
theorem inner_eq_re_of_isReal {u v : PeriodicBoxSobolev L s}
    (hu : IsReal u) (hv : IsReal v) : ⟪u, v⟫_ℂ = ((⟪u, v⟫_ℂ).re : ℂ) :=
  Complex.ext rfl (im_inner_eq_zero_of_isReal hu hv)

/-- The real Hilbert inner product `(⟪u, v⟫_ℂ).re` on `PeriodicBoxSobolev L s`. -/
def realInner (u v : PeriodicBoxSobolev L s) : ℝ := (⟪u, v⟫_ℂ).re

theorem realInner_def (u v : PeriodicBoxSobolev L s) : realInner u v = (⟪u, v⟫_ℂ).re := by rfl

/-- Symmetry of `realInner` for arbitrary fields `u, v : PeriodicBoxSobolev L s`. -/
theorem realInner_symm (u v : PeriodicBoxSobolev L s) : realInner u v = realInner v u := by
  rw [realInner_def, realInner_def, ← inner_conj_symm v u, Complex.conj_re]

theorem realInner_self_eq_norm_sq (u : PeriodicBoxSobolev L s) : realInner u u = ‖u‖ ^ 2 := by
  rw [realInner_def, inner_self_eq_norm_sq_to_K]; norm_cast

theorem realInner_self_nonneg (u : PeriodicBoxSobolev L s) : 0 ≤ realInner u u := by
  rw [realInner_self_eq_norm_sq]; exact sq_nonneg _

/-- Cauchy–Schwarz inequality for `realInner`. -/
theorem abs_realInner_le_norm_mul_norm (u v : PeriodicBoxSobolev L s) :
    |realInner u v| ≤ ‖u‖ * ‖v‖ := by
  rw [realInner_def]; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm u v)

@[simp] theorem realInner_zero_left (v : PeriodicBoxSobolev L s) : realInner 0 v = 0 := by
  simp [realInner_def]

@[simp] theorem realInner_zero_right (u : PeriodicBoxSobolev L s) : realInner u 0 = 0 := by
  simp [realInner_def]

theorem realInner_add_left (u₁ u₂ v : PeriodicBoxSobolev L s) :
    realInner (u₁ + u₂) v = realInner u₁ v + realInner u₂ v := by
  simp [realInner_def, inner_add_left]

theorem realInner_add_right (u v₁ v₂ : PeriodicBoxSobolev L s) :
    realInner u (v₁ + v₂) = realInner u v₁ + realInner u v₂ := by
  simp [realInner_def, inner_add_right]

theorem realInner_sub_left (u₁ u₂ v : PeriodicBoxSobolev L s) :
    realInner (u₁ - u₂) v = realInner u₁ v - realInner u₂ v := by
  simp [realInner_def, inner_sub_left]

theorem realInner_sub_right (u v₁ v₂ : PeriodicBoxSobolev L s) :
    realInner u (v₁ - v₂) = realInner u v₁ - realInner u v₂ := by
  simp [realInner_def, inner_sub_right]

@[simp] theorem realInner_neg_left (u v : PeriodicBoxSobolev L s) :
    realInner (-u) v = -realInner u v := by simp [realInner_def]

@[simp] theorem realInner_neg_right (u v : PeriodicBoxSobolev L s) :
    realInner u (-v) = -realInner u v := by simp [realInner_def]

theorem realInner_real_smul_left (r : ℝ) (u v : PeriodicBoxSobolev L s) :
    realInner (r • u) v = r * realInner u v := by
  rw [realInner_def, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, realInner_def]

theorem realInner_real_smul_right (r : ℝ) (u v : PeriodicBoxSobolev L s) :
    realInner u (r • v) = r * realInner u v := by
  rw [realInner_def, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul, realInner_def]

theorem inner_eq_realInner_of_isReal {u v : PeriodicBoxSobolev L s}
    (hu : IsReal u) (hv : IsReal v) : ⟪u, v⟫_ℂ = (realInner u v : ℂ) :=
  inner_eq_re_of_isReal hu hv

/-- Parseval series identity for `realInner` in `PeriodicBoxSobolev L s`. -/
theorem hasSum_realInner (u v : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ boxVol L * (1 + freqSq L k) ^ s *
      (starRingEnd ℂ (u.coeff k) * v.coeff k).re) (realInner u v) := by
  refine (Complex.reCLM.hasSum (hasSum_inner u v)).congr_fun fun k ↦ ?_
  simp only [Complex.reCLM_apply, _root_.mul_assoc, Complex.re_ofReal_mul]

/-- Compatibility of `realInner` with the `L²(Ω)` inner product via `toL2`. -/
theorem realInner_toL2 (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0) :
    (⟪toL2 a b hab u, toL2 a b hab v⟫_ℂ).re = realInner u v := by rw [inner_toL2, realInner_def]

end ZeroMeanAndRealInner

/-! ### 2. Minimum Positive Frequency and Periodic Fractional Laplacian -/

section FractionalLaplacian

variable {d : ℕ}

/-- Fundamental nonzero angular frequency `2 * π / maxLen L` on a box with side lengths `L`. -/
def minFreq (L : Fin d → ℝ) : ℝ := 2 * Real.pi / maxLen L

theorem minFreq_def (L : Fin d → ℝ) : minFreq L = 2 * Real.pi / maxLen L := by rfl

theorem minFreq_nonneg (L : Fin d → ℝ) : 0 ≤ minFreq L :=
  div_nonneg (by positivity) (maxLen_nonneg L)

theorem minFreq_pos (L : Fin d → ℝ) (hd : 0 < d) : 0 < minFreq L :=
  div_pos (by positivity) (maxLen_pos L hd)

/-- Every nonzero Fourier mode `k ≠ 0` has squared frequency at least `minFreq L ^ 2`. -/
theorem minFreq_sq_le_freqSq {L : Fin d → ℝ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    minFreq L ^ 2 ≤ freqSq L k := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have hkj : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast (Int.one_le_abs hj : (1 : ℤ) ≤ |k j|)
  have hj_pos : 0 < safeLen (L j) := safeLen_pos (L j)
  have hle : minFreq L ≤ |freq L k j| := by
    rw [minFreq_def, freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos Real.pi_pos, abs_of_pos hj_pos]
    calc
      2 * Real.pi / maxLen L = 2 * Real.pi * 1 / maxLen L := by ring
      _ ≤ 2 * Real.pi * |(k j : ℝ)| / maxLen L := by
        gcongr; exact (hj_pos.trans_le (le_maxLen L j)).le
      _ ≤ 2 * Real.pi * |(k j : ℝ)| / safeLen (L j) :=
        div_le_div_of_nonneg_left (by positivity) hj_pos (le_maxLen L j)
  have hsq : minFreq L ^ 2 ≤ freq L k j ^ 2 := by
    rw [← sq_abs (freq L k j)]; exact pow_le_pow_left₀ (minFreq_nonneg L) hle 2
  exact hsq.trans <| by
    rw [freqSq_def]; exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

theorem minFreq_le_sqrt_freqSq {L : Fin d → ℝ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    minFreq L ≤ Real.sqrt (freqSq L k) := by
  rw [← Real.sqrt_sq (minFreq_nonneg L)]; exact Real.sqrt_le_sqrt (minFreq_sq_le_freqSq hk)

theorem minFreq_eq_of_const {L₀ : ℝ} (hL₀ : 0 < L₀) (hd : 0 < d) :
    minFreq (fun _ : Fin d ↦ L₀) = 2 * Real.pi / L₀ := by
  rw [minFreq_def, maxLen_def, dite_eq_left hd]
  rw [show (fun _ : Fin d ↦ safeLen L₀) = fun _ ↦ L₀ from funext fun _ ↦ safeLen_of_pos hL₀,
    Finset.sup'_const]

/-- Fourier multiplier `(freqSq L k) ^ (σ / 2)` for `(-Δ)^{σ/2}` (and `0` at `k = 0`). -/
def fracLaplacianWeight (L : Fin d → ℝ) (σ : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 0 else (freqSq L k) ^ (σ / 2)

theorem fracLaplacianWeight_def (L : Fin d → ℝ) (σ : ℝ) (k : Fin d → ℤ) :
    fracLaplacianWeight L σ k = if k = 0 then 0 else (freqSq L k) ^ (σ / 2) := by rfl

@[simp] theorem fracLaplacianWeight_zero (L : Fin d → ℝ) (σ : ℝ) :
    fracLaplacianWeight L σ 0 = 0 := by simp [fracLaplacianWeight_def]

theorem fracLaplacianWeight_of_ne_zero (L : Fin d → ℝ) (σ : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    fracLaplacianWeight L σ k = (freqSq L k) ^ (σ / 2) := by simp [fracLaplacianWeight_def, hk]

@[simp] theorem fracLaplacianWeight_neg_right (L : Fin d → ℝ) (σ : ℝ) (k : Fin d → ℤ) :
    fracLaplacianWeight L σ (-k) = fracLaplacianWeight L σ k := by simp [fracLaplacianWeight_def]

theorem fracLaplacianWeight_nonneg (L : Fin d → ℝ) (σ : ℝ) (k : Fin d → ℤ) :
    0 ≤ fracLaplacianWeight L σ k := by
  rw [fracLaplacianWeight_def]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (freqSq_nonneg L k) _

theorem fracLaplacianWeight_pos_of_ne_zero (L : Fin d → ℝ) (σ : ℝ) {k : Fin d → ℤ}
    (hk : k ≠ 0) : 0 < fracLaplacianWeight L σ k := by
  rw [fracLaplacianWeight_of_ne_zero L σ hk]
  exact Real.rpow_pos_of_pos (freqSq_pos_of_ne_zero L hk) _

theorem fracLaplacianWeight_add (L : Fin d → ℝ) (σ₁ σ₂ : ℝ) (k : Fin d → ℤ) :
    fracLaplacianWeight L (σ₁ + σ₂) k =
      fracLaplacianWeight L σ₁ k * fracLaplacianWeight L σ₂ k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [fracLaplacianWeight_of_ne_zero L _ hk, fracLaplacianWeight_of_ne_zero L _ hk,
      fracLaplacianWeight_of_ne_zero L _ hk, add_div, Real.rpow_add (freqSq_pos_of_ne_zero L hk)]

theorem fracLaplacianWeight_two (L : Fin d → ℝ) (k : Fin d → ℤ) :
    fracLaplacianWeight L 2 k = freqSq L k := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [fracLaplacianWeight_of_ne_zero L 2 hk, div_self two_ne_zero, Real.rpow_one]

theorem fracLaplacianWeight_zero_left_of_ne_zero (L : Fin d → ℝ) {k : Fin d → ℤ}
    (hk : k ≠ 0) : fracLaplacianWeight L 0 k = 1 := by
  simp [fracLaplacianWeight_of_ne_zero L 0 hk]

/-- Operator-norm bound constant for `fracLaplacian L s σ : Hˢ → Hˢ⁻σ`. -/
def fracLaplacianConst (L : Fin d → ℝ) (σ : ℝ) : ℝ :=
  if 0 ≤ σ then 1 else (1 + (minFreq L ^ 2)⁻¹) ^ ((-σ) / 2)

theorem fracLaplacianConst_def (L : Fin d → ℝ) (σ : ℝ) :
    fracLaplacianConst L σ =
      if 0 ≤ σ then 1 else (1 + (minFreq L ^ 2)⁻¹) ^ ((-σ) / 2) := by rfl

theorem fracLaplacianConst_pos (L : Fin d → ℝ) (σ : ℝ) : 0 < fracLaplacianConst L σ := by
  rw [fracLaplacianConst_def]; split_ifs <;> positivity

theorem fracLaplacianConst_nonneg (L : Fin d → ℝ) (σ : ℝ) : 0 ≤ fracLaplacianConst L σ :=
  (fracLaplacianConst_pos L σ).le

theorem fracLaplacianConst_of_nonneg (L : Fin d → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    fracLaplacianConst L σ = 1 := by simp [fracLaplacianConst_def, hσ]

/-- Pointwise weight estimate underlying continuity of `fracLaplacian` and `fracLaplacianL2`
for all `d`, `L`, `s`, `σ`, and `k`. -/
theorem normWeight_mul_abs_fracLaplacianWeight_le (L : Fin d → ℝ) (s σ : ℝ) (k : Fin d → ℤ) :
    normWeight L (s - σ) k * |fracLaplacianWeight L σ k| ≤
      fracLaplacianConst L σ * normWeight L s k := by
  by_cases hk : k = 0
  · subst hk; simp only [fracLaplacianWeight_zero, abs_zero, MulZeroClass.mul_zero]
    exact mul_nonneg (fracLaplacianConst_nonneg L σ) (normWeight_nonneg L s 0)
  · have hfk : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
    have h1fk_pos : 0 < 1 + freqSq L k := by linarith
    rw [abs_of_nonneg (fracLaplacianWeight_nonneg L σ k), fracLaplacianWeight_of_ne_zero L σ hk,
      normWeight_def, normWeight_def, show s - σ = s + (-σ) by ring, sobolevWeight_add]
    have hkey : sobolevWeight L (-σ) k * (freqSq L k) ^ (σ / 2) ≤ fracLaplacianConst L σ := by
      rw [sobolevWeight_def, fracLaplacianConst_def]
      split_ifs with hσ
      · rw [neg_div, Real.rpow_neg h1fk_pos.le]
        calc
          ((1 + freqSq L k) ^ (σ / 2))⁻¹ * (freqSq L k) ^ (σ / 2)
              ≤ ((1 + freqSq L k) ^ (σ / 2))⁻¹ * (1 + freqSq L k) ^ (σ / 2) := by
            gcongr; linarith
          _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos h1fk_pos _).ne'
      · have hσ_neg : σ < 0 := lt_of_not_ge hσ
        obtain ⟨j, _⟩ := Function.ne_iff.1 hk
        have hinv : (freqSq L k)⁻¹ ≤ (minFreq L ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos (minFreq_pos L (Fin.pos j)) 2) (minFreq_sq_le_freqSq hk)
        rw [show σ / 2 = -((-σ) / 2) by ring, Real.rpow_neg hfk.le, ← Real.inv_rpow hfk.le,
          ← Real.mul_rpow h1fk_pos.le (inv_nonneg.2 hfk.le)]
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        rw [_root_.add_mul, mul_inv_cancel₀ hfk.ne', one_mul, add_comm]; linarith
    have hnn := mul_nonneg (Real.sqrt_nonneg (boxVol L)) (sobolevWeight_nonneg L s k)
    calc
      Real.sqrt (boxVol L) * (sobolevWeight L s k * sobolevWeight L (-σ) k) *
          (freqSq L k) ^ (σ / 2)
          = (Real.sqrt (boxVol L) * sobolevWeight L s k) *
              (sobolevWeight L (-σ) k * (freqSq L k) ^ (σ / 2)) := by ring
      _ ≤ (Real.sqrt (boxVol L) * sobolevWeight L s k) * fracLaplacianConst L σ :=
        mul_le_mul_of_nonneg_left hkey hnn
      _ = fracLaplacianConst L σ * (Real.sqrt (boxVol L) * sobolevWeight L s k) := by ring

private theorem fracLaplacian_coeff_bound (L : Fin d → ℝ) (s σ : ℝ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L (s - σ) k * ‖(fracLaplacianWeight L σ k : ℂ) * u.coeff k‖ ≤
      fracLaplacianConst L σ * (normWeight L s k * ‖u.coeff k‖) := by
  rw [norm_mul, Complex.norm_real, ← _root_.mul_assoc]
  exact (mul_le_mul_of_nonneg_right (normWeight_mul_abs_fracLaplacianWeight_le L s σ k)
    (norm_nonneg _)).trans_eq (by ring)

/-- The periodic fractional Laplacian `(-Δ)^{σ/2} : Hˢ →L[ℂ] Hˢ⁻σ` multiplying the `k`-th
Fourier coefficient by `fracLaplacianWeight L σ k`. -/
def fracLaplacian (L : Fin d → ℝ) (s σ : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L (s - σ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ (fracLaplacianWeight L σ k : ℂ) * u.coeff k,
        memℓp_of_forall_coeff_le (fracLaplacianConst_nonneg L σ)
          (fracLaplacian_coeff_bound L s σ u)⟩
      map_add' := fun u v ↦ by ext k; simp [_root_.mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    (fracLaplacianConst L σ)
    fun u ↦ norm_le_of_forall_coeff_le (fracLaplacianConst_nonneg L σ)
      (fracLaplacian_coeff_bound L s σ u)

theorem fracLaplacian_def (L : Fin d → ℝ) (s σ : ℝ) (u : PeriodicBoxSobolev L s) :
    (fracLaplacian L s σ u).coeff =
      fun k ↦ (fracLaplacianWeight L σ k : ℂ) * u.coeff k := by rfl

@[simp] theorem fracLaplacian_coeff (L : Fin d → ℝ) (s σ : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (fracLaplacian L s σ u).coeff k = (fracLaplacianWeight L σ k : ℂ) * u.coeff k := by rfl

theorem norm_fracLaplacian_le (L : Fin d → ℝ) (s σ : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacian L s σ u‖ ≤ fracLaplacianConst L σ * ‖u‖ :=
  norm_le_of_forall_coeff_le (fracLaplacianConst_nonneg L σ) (fracLaplacian_coeff_bound L s σ u)

theorem norm_fracLaplacian_le_of_nonneg (L : Fin d → ℝ) (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : PeriodicBoxSobolev L s) : ‖fracLaplacian L s σ u‖ ≤ ‖u‖ := by
  simpa only [fracLaplacianConst_of_nonneg L hσ, one_mul] using norm_fracLaplacian_le L s σ u

theorem fracLaplacian_conj (L : Fin d → ℝ) (s σ : ℝ) (u : PeriodicBoxSobolev L s) :
    fracLaplacian L s σ (conj u) = conj (fracLaplacian L s σ u) := by ext k; simp

theorem isZeroMean_fracLaplacian (L : Fin d → ℝ) (s σ : ℝ)
    (u : PeriodicBoxSobolev L s) : IsZeroMean (fracLaplacian L s σ u) := by simp [isZeroMean_iff]

theorem IsReal.fracLaplacian (L : Fin d → ℝ) (s σ : ℝ)
    {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (fracLaplacian L s σ u) := by
  rw [isReal_def, ← fracLaplacian_conj, hu]

theorem fracLaplacian_comm_inclusion (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (σ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    inclusion (sub_le_sub_right h σ) (fracLaplacian L s σ u) =
      fracLaplacian L t σ (inclusion h u) := by ext k; simp

theorem fracLaplacian_comp (L : Fin d → ℝ) (s σ₁ σ₂ : ℝ) (u : PeriodicBoxSobolev L s) :
    inclusion (by linarith : s - (σ₁ + σ₂) ≤ s - σ₁ - σ₂)
        (fracLaplacian L (s - σ₁) σ₂ (fracLaplacian L s σ₁ u)) =
      fracLaplacian L s (σ₁ + σ₂) u := by
  ext k; simp only [inclusion_coeff, fracLaplacian_coeff, fracLaplacianWeight_add,
    Complex.ofReal_mul]; ring

theorem fracLaplacian_zero_of_isZeroMean (L : Fin d → ℝ) (s : ℝ)
    {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    inclusion (by linarith : s ≤ s - 0) (fracLaplacian L s 0 u) = u := by
  ext k; by_cases hk : k = 0
  · subst hk; simp [(isZeroMean_iff u).1 hu]
  · simp [fracLaplacianWeight_zero_left_of_ne_zero L hk]

private theorem fracLaplacianL2_coeff_bound (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L 0 k * ‖(fracLaplacianWeight L σ k : ℂ) * u.coeff k‖ ≤
      fracLaplacianConst L σ * (normWeight L s k * ‖u.coeff k‖) :=
  (mul_le_mul_of_nonneg_right (normWeight_le_of_le L (sub_nonneg.2 hσ) k) (norm_nonneg _)).trans
    (fracLaplacian_coeff_bound L s σ u k)

/-- The `H⁰`-valued fractional Laplacian `(-Δ)^{σ/2} : Hˢ →L[ℂ] H⁰` for `σ ≤ s`,
defined directly without regularity casts. -/
def fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L 0 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ (fracLaplacianWeight L σ k : ℂ) * u.coeff k,
        memℓp_of_forall_coeff_le (fracLaplacianConst_nonneg L σ)
          (fracLaplacianL2_coeff_bound L σ hσ u)⟩
      map_add' := fun u v ↦ by ext k; simp [_root_.mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    (fracLaplacianConst L σ)
    fun u ↦ norm_le_of_forall_coeff_le (fracLaplacianConst_nonneg L σ)
      (fracLaplacianL2_coeff_bound L σ hσ u)

theorem fracLaplacianL2_def (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) :
    (fracLaplacianL2 L σ hσ u).coeff =
      fun k ↦ (fracLaplacianWeight L σ k : ℂ) * u.coeff k := by rfl

@[simp] theorem fracLaplacianL2_coeff (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (fracLaplacianL2 L σ hσ u).coeff k = (fracLaplacianWeight L σ k : ℂ) * u.coeff k := by rfl

theorem norm_fracLaplacianL2_le (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ u‖ ≤ fracLaplacianConst L σ * ‖u‖ :=
  norm_le_of_forall_coeff_le (fracLaplacianConst_nonneg L σ)
    (fracLaplacianL2_coeff_bound L σ hσ u)

theorem norm_fracLaplacianL2_le_of_nonneg (L : Fin d → ℝ) {s σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) : ‖fracLaplacianL2 L σ hσ u‖ ≤ ‖u‖ := by
  simpa only [fracLaplacianConst_of_nonneg L h0, one_mul] using norm_fracLaplacianL2_le L σ hσ u

theorem inclusion_fracLaplacian (L : Fin d → ℝ) {s σ : ℝ} (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) :
    inclusion (sub_nonneg.2 hσ) (fracLaplacian L s σ u) = fracLaplacianL2 L σ hσ u := by
  ext k; simp

theorem fracLaplacianL2_conj (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ hσ (conj u) = conj (fracLaplacianL2 L σ hσ u) := by ext k; simp

theorem isZeroMean_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (u : PeriodicBoxSobolev L s) : IsZeroMean (fracLaplacianL2 L σ hσ u) := by
  simp [isZeroMean_iff]

theorem IsReal.fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    {u : PeriodicBoxSobolev L s} (hu : IsReal u) :
    IsReal (fracLaplacianL2 L σ hσ u) := by
  rw [isReal_def, ← fracLaplacianL2_conj, hu]

theorem fracLaplacianL2_zero_of_isZeroMean (L : Fin d → ℝ) {s : ℝ} (h0 : 0 ≤ s)
    {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    fracLaplacianL2 L 0 h0 u = inclusion h0 u := by
  ext k; by_cases hk : k = 0
  · subst hk; simp [(isZeroMean_iff u).1 hu]
  · simp [fracLaplacianWeight_zero_left_of_ne_zero L hk]

theorem fracLaplacianL2_two_eq_inclusion_negLaplacian (L : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (u : PeriodicBoxSobolev L (s + 2)) :
    fracLaplacianL2 L 2 (by linarith) u = inclusion hs (negLaplacian L s u) := by
  ext k; simp [fracLaplacianWeight_two]

theorem fracLaplacianL2_two_eq_negLaplacian (L : Fin d → ℝ) (u : PeriodicBoxSobolev L (0 + 2)) :
    fracLaplacianL2 L 2 (by norm_num) u = negLaplacian L 0 u := by
  ext k; simp [fracLaplacianWeight_two]

theorem fracLaplacianL2_two_eq_negLaplacian_inclusion (L : Fin d → ℝ)
    (u : PeriodicBoxSobolev L 2) :
    fracLaplacianL2 L 2 le_rfl u = negLaplacian L 0 (inclusion (by norm_num) u) := by
  ext k; simp [fracLaplacianWeight_two]

theorem fracLaplacianL2_comp_inclusion (L : Fin d → ℝ) {r s σ : ℝ} (h : r ≤ s) (hσ : σ ≤ r)
    (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ hσ (inclusion h u) = fracLaplacianL2 L σ (hσ.trans h) u := by ext k; simp

theorem fracLaplacianL2_comp_fracLaplacian (L : Fin d → ℝ) {s σ₁ σ₂ : ℝ}
    (h₂ : σ₂ ≤ s - σ₁) (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ₂ h₂ (fracLaplacian L s σ₁ u) =
      fracLaplacianL2 L (σ₁ + σ₂) (by linarith) u := by
  ext k; simp only [fracLaplacianL2_coeff, fracLaplacian_coeff, fracLaplacianWeight_add,
    Complex.ofReal_mul]; ring

/-- `H⁰` symmetry / integration-by-parts identity for fractional Laplacians:
if `σ₁ + σ₂ = τ₁ + τ₂`, then
`⟪(-Δ)^{σ₁/2} u, (-Δ)^{σ₂/2} v⟫₀ = ⟪(-Δ)^{τ₁/2} u, (-Δ)^{τ₂/2} v⟫₀`. -/
theorem inner_fracLaplacianL2_eq (L : Fin d → ℝ) {s t σ₁ σ₂ τ₁ τ₂ : ℝ}
    (hσ₁ : σ₁ ≤ s) (hσ₂ : σ₂ ≤ t) (hτ₁ : τ₁ ≤ s) (hτ₂ : τ₂ ≤ t)
    (heq : σ₁ + σ₂ = τ₁ + τ₂) (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) :
    ⟪fracLaplacianL2 L σ₁ hσ₁ u, fracLaplacianL2 L σ₂ hσ₂ v⟫_ℂ =
      ⟪fracLaplacianL2 L τ₁ hτ₁ u, fracLaplacianL2 L τ₂ hτ₂ v⟫_ℂ := by
  refine (hasSum_inner (fracLaplacianL2 L σ₁ hσ₁ u) (fracLaplacianL2 L σ₂ hσ₂ v)).unique ?_
  convert hasSum_inner (fracLaplacianL2 L τ₁ hτ₁ u) (fracLaplacianL2 L τ₂ hτ₂ v) using 1
  ext k
  have hw : (fracLaplacianWeight L σ₁ k : ℂ) * (fracLaplacianWeight L σ₂ k : ℂ) =
      (fracLaplacianWeight L τ₁ k : ℂ) * (fracLaplacianWeight L τ₂ k : ℂ) := by
    exact_mod_cast (by rw [← fracLaplacianWeight_add, heq, fracLaplacianWeight_add] :
      fracLaplacianWeight L σ₁ k * fracLaplacianWeight L σ₂ k =
        fracLaplacianWeight L τ₁ k * fracLaplacianWeight L τ₂ k)
  simp only [fracLaplacianL2_coeff, map_mul, Complex.conj_ofReal]
  calc
    ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
        ((fracLaplacianWeight L σ₁ k : ℂ) * starRingEnd ℂ (u.coeff k)) *
        ((fracLaplacianWeight L σ₂ k : ℂ) * v.coeff k)
        = ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
            ((fracLaplacianWeight L σ₁ k : ℂ) * (fracLaplacianWeight L σ₂ k : ℂ)) *
            starRingEnd ℂ (u.coeff k) * v.coeff k := by ring
    _ = ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
          ((fracLaplacianWeight L τ₁ k : ℂ) * (fracLaplacianWeight L τ₂ k : ℂ)) *
          starRingEnd ℂ (u.coeff k) * v.coeff k := by rw [hw]
    _ = ((boxVol L * (1 + freqSq L k) ^ (0 : ℝ) : ℝ) : ℂ) *
          ((fracLaplacianWeight L τ₁ k : ℂ) * starRingEnd ℂ (u.coeff k)) *
          ((fracLaplacianWeight L τ₂ k : ℂ) * v.coeff k) := by ring

theorem realInner_fracLaplacianL2_eq (L : Fin d → ℝ) {s t σ₁ σ₂ τ₁ τ₂ : ℝ}
    (hσ₁ : σ₁ ≤ s) (hσ₂ : σ₂ ≤ t) (hτ₁ : τ₁ ≤ s) (hτ₂ : τ₂ ≤ t)
    (heq : σ₁ + σ₂ = τ₁ + τ₂) (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) :
    realInner (fracLaplacianL2 L σ₁ hσ₁ u) (fracLaplacianL2 L σ₂ hσ₂ v) =
      realInner (fracLaplacianL2 L τ₁ hτ₁ u) (fracLaplacianL2 L τ₂ hτ₂ v) := by
  simp only [realInner_def, inner_fracLaplacianL2_eq L hσ₁ hσ₂ hτ₁ hτ₂ heq u v]

theorem inner_fracLaplacianL2_eq_inner_inclusion_right (L : Fin d → ℝ) {s t σ₁ σ₂ τ : ℝ}
    (hσ₁ : σ₁ ≤ s) (hσ₂ : σ₂ ≤ t) (hτ : τ ≤ s) (h0 : 0 ≤ t) (heq : σ₁ + σ₂ = τ)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) :
    ⟪fracLaplacianL2 L σ₁ hσ₁ u, fracLaplacianL2 L σ₂ hσ₂ v⟫_ℂ =
      ⟪fracLaplacianL2 L τ hτ u, inclusion h0 v⟫_ℂ := by
  rw [inner_fracLaplacianL2_eq L hσ₁ hσ₂ hτ h0 (by linarith) u v]
  refine (hasSum_inner (fracLaplacianL2 L τ hτ u) (fracLaplacianL2 L 0 h0 v)).unique ?_
  convert hasSum_inner (fracLaplacianL2 L τ hτ u) (inclusion h0 v) using 2 with k
  by_cases hk : k = 0
  · subst hk; simp
  · simp [fracLaplacianWeight_zero_left_of_ne_zero L hk]

theorem inner_fracLaplacianL2_eq_inner_inclusion_left (L : Fin d → ℝ) {s t σ₁ σ₂ τ : ℝ}
    (hσ₁ : σ₁ ≤ s) (hσ₂ : σ₂ ≤ t) (h0 : 0 ≤ s) (hτ : τ ≤ t) (heq : σ₁ + σ₂ = τ)
    (u : PeriodicBoxSobolev L s) (v : PeriodicBoxSobolev L t) :
    ⟪fracLaplacianL2 L σ₁ hσ₁ u, fracLaplacianL2 L σ₂ hσ₂ v⟫_ℂ =
      ⟪inclusion h0 u, fracLaplacianL2 L τ hτ v⟫_ℂ := by
  rw [← inner_conj_symm (inclusion h0 u) (fracLaplacianL2 L τ hτ v),
    ← inner_fracLaplacianL2_eq_inner_inclusion_right L hσ₂ hσ₁ hτ h0 (by linarith) v u,
    inner_conj_symm]

theorem inner_fracLaplacianL2_eq_inner_inclusion_of_isZeroMean (L : Fin d → ℝ) {s t σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ ≤ s) (hσ₂ : σ₂ ≤ t) (hs : 0 ≤ s) (ht : 0 ≤ t) (heq : σ₁ + σ₂ = 0)
    {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) (v : PeriodicBoxSobolev L t) :
    ⟪fracLaplacianL2 L σ₁ hσ₁ u, fracLaplacianL2 L σ₂ hσ₂ v⟫_ℂ =
      ⟪inclusion hs u, inclusion ht v⟫_ℂ := by
  rw [inner_fracLaplacianL2_eq_inner_inclusion_right L hσ₁ hσ₂ hs ht heq u v,
    fracLaplacianL2_zero_of_isZeroMean L hs hu]

theorem realInner_fracLaplacianL2_eq_realInner_inclusion_of_isZeroMean (L : Fin d → ℝ)
    {s t σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≤ s) (hσ₂ : σ₂ ≤ t) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (heq : σ₁ + σ₂ = 0) {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u)
    (v : PeriodicBoxSobolev L t) :
    realInner (fracLaplacianL2 L σ₁ hσ₁ u) (fracLaplacianL2 L σ₂ hσ₂ v) =
      realInner (inclusion hs u) (inclusion ht v) := by
  simp only [realInner_def,
    inner_fracLaplacianL2_eq_inner_inclusion_of_isZeroMean L hσ₁ hσ₂ hs ht heq hu v]

private theorem rpow_sq_half_eq {c : ℝ} (hc : 0 ≤ c) (r : ℝ) : (c ^ 2) ^ (r / 2) = c ^ r := by
  rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc]; congr 1; push_cast; ring

private theorem mul_normWeight_fracLaplacianWeight_le {L : Fin d → ℝ} {k : Fin d → ℤ}
    (hk : k ≠ 0) {c τ σ : ℝ} (hc : 0 ≤ c) (hτσ : τ ≤ σ) (hle : c ^ 2 ≤ freqSq L k) (z : ℂ) :
    c ^ (σ - τ) * (normWeight L 0 k * ‖(fracLaplacianWeight L τ k : ℂ) * z‖) ≤
      normWeight L 0 k * ‖(fracLaplacianWeight L σ k : ℂ) * z‖ := by
  have hfk : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
  have hpow : c ^ (σ - τ) ≤ (freqSq L k) ^ ((σ - τ) / 2) := by
    rw [← rpow_sq_half_eq hc]; exact Real.rpow_le_rpow (sq_nonneg _) hle (by linarith)
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hfk.le _), fracLaplacianWeight_of_ne_zero L _ hk]
  rw [show (freqSq L k) ^ (σ / 2) = (freqSq L k) ^ ((σ - τ) / 2) * (freqSq L k) ^ (τ / 2) by
    rw [← Real.rpow_add hfk]; congr 1; ring]
  have hnn := normWeight_nonneg L 0 k
  calc
    c ^ (σ - τ) * (normWeight L 0 k * ((freqSq L k) ^ (τ / 2) * ‖z‖))
        = normWeight L 0 k * (c ^ (σ - τ) * (freqSq L k) ^ (τ / 2) * ‖z‖) := by ring
    _ ≤ normWeight L 0 k *
          ((freqSq L k) ^ ((σ - τ) / 2) * (freqSq L k) ^ (τ / 2) * ‖z‖) := by gcongr

/-- **Fractional Poincaré inequality**: for every zero-mean field `u ∈ Hˢ` and `τ ≤ σ ≤ s`,
`minFreq L ^ (σ - τ) * ‖fracLaplacianL2 L τ hτ u‖ ≤ ‖fracLaplacianL2 L σ hσ u‖`. -/
theorem mul_norm_fracLaplacianL2_le {L : Fin d → ℝ} {s τ σ : ℝ} (hτσ : τ ≤ σ)
    (hτ : τ ≤ s) (hσ : σ ≤ s) {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    minFreq L ^ (σ - τ) * ‖fracLaplacianL2 L τ hτ u‖ ≤ ‖fracLaplacianL2 L σ hσ u‖ := by
  refine mul_norm_le_of_forall_coeff_le (Real.rpow_nonneg (minFreq_nonneg L) _) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp [(isZeroMean_iff u).1 hu]
  · simpa only [fracLaplacianL2_coeff] using mul_normWeight_fracLaplacianWeight_le hk
      (minFreq_nonneg L) hτσ (minFreq_sq_le_freqSq hk) (u.coeff k)

/-- Zero-order specialization of the fractional Poincaré inequality (`τ = 0`, `0 ≤ σ`). -/
theorem mul_norm_inclusion_le_norm_fracLaplacianL2 {L : Fin d → ℝ} {s σ : ℝ} (h0σ : 0 ≤ σ)
    (h0 : 0 ≤ s) (hσ : σ ≤ s) {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    minFreq L ^ σ * ‖inclusion h0 u‖ ≤ ‖fracLaplacianL2 L σ hσ u‖ := by
  simpa only [sub_zero, fracLaplacianL2_zero_of_isZeroMean L h0 hu] using
    mul_norm_fracLaplacianL2_le h0σ h0 hσ hu

/-- Poincaré inequality for `negLaplacian` at arbitrary regularity `s : ℝ`. -/
theorem mul_norm_inclusion_le_norm_negLaplacian {L : Fin d → ℝ} {s : ℝ}
    {u : PeriodicBoxSobolev L (s + 2)} (hu : IsZeroMean u) :
    minFreq L ^ 2 * ‖inclusion (by linarith : s ≤ s + 2) u‖ ≤ ‖negLaplacian L s u‖ := by
  refine mul_norm_le_of_forall_coeff_le (sq_nonneg (minFreq L)) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp [(isZeroMean_iff u).1 hu]
  · simp only [inclusion_coeff, negLaplacian_coeff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (freqSq_nonneg L k)]
    have h1 := mul_le_mul_of_nonneg_right
      (minFreq_sq_le_freqSq (L := L) hk) (norm_nonneg (u.coeff k))
    have h2 := mul_le_mul_of_nonneg_left h1 (normWeight_nonneg L s k)
    linarith

end FractionalLaplacian

/-! ### 3. Sharp Spectral Frequency Projectors -/

section SpectralProjectors

variable {d : ℕ}

private theorem spectralProj_coeff_bound (L : Fin d → ℝ) (s κ : ℝ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L s k * ‖if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then u.coeff k else 0‖ ≤
      1 * (normWeight L s k * ‖u.coeff k‖) := by
  rw [one_mul]; split_ifs
  · exact le_rfl
  · simp only [norm_zero, MulZeroClass.mul_zero]
    exact mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)

/-- Sharp spectral frequency projector `P_κ : Hˢ →L[ℂ] Hˢ` retaining modes with
`0 ≤ κ` and `freqSq L k ≤ κ ^ 2`. -/
def spectralProj (L : Fin d → ℝ) (s κ : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then u.coeff k else 0,
        memℓp_of_forall_coeff_le zero_le_one (spectralProj_coeff_bound L s κ u)⟩
      map_add' := fun u v ↦ by
        ext k
        change (if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then u.coeff k + v.coeff k else 0) =
          (if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then u.coeff k else 0) +
            (if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then v.coeff k else 0)
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k
        change (if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then c * u.coeff k else 0) =
          c * (if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then u.coeff k else 0)
        split_ifs <;> simp }
    1 fun u ↦ norm_le_of_forall_coeff_le zero_le_one (spectralProj_coeff_bound L s κ u)

theorem spectralProj_def (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s) :
    (spectralProj L s κ u).coeff =
      fun k ↦ if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then u.coeff k else 0 := by rfl

@[simp] theorem spectralProj_coeff (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (spectralProj L s κ u).coeff k =
      if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then u.coeff k else 0 := by rfl

/-- Complementary high-frequency spectral projector `Q_κ = I - P_κ` on `Hˢ`. -/
def spectralProjCompl (L : Fin d → ℝ) (s κ : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  ContinuousLinearMap.id ℂ (PeriodicBoxSobolev L s) - spectralProj L s κ

theorem spectralProjCompl_def (L : Fin d → ℝ) (s κ : ℝ) :
    spectralProjCompl L s κ =
      ContinuousLinearMap.id ℂ (PeriodicBoxSobolev L s) - spectralProj L s κ := by rfl

@[simp] theorem spectralProjCompl_coeff (L : Fin d → ℝ) (s κ : ℝ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (spectralProjCompl L s κ u).coeff k =
      if 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2 then 0 else u.coeff k := by
  change u.coeff k - (spectralProj L s κ u).coeff k = _
  rw [spectralProj_coeff]; split_ifs <;> simp

/-- Spectral band projector `P_{κ₂} - P_{κ₁}` on `Hˢ`. -/
def spectralBand (L : Fin d → ℝ) (s κ₁ κ₂ : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  spectralProj L s κ₂ - spectralProj L s κ₁

theorem spectralBand_def (L : Fin d → ℝ) (s κ₁ κ₂ : ℝ) :
    spectralBand L s κ₁ κ₂ = spectralProj L s κ₂ - spectralProj L s κ₁ := by rfl

@[simp] theorem spectralBand_coeff (L : Fin d → ℝ) (s κ₁ κ₂ : ℝ)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (spectralBand L s κ₁ κ₂ u).coeff k =
      (if 0 ≤ κ₂ ∧ freqSq L k ≤ κ₂ ^ 2 then u.coeff k else 0) -
        (if 0 ≤ κ₁ ∧ freqSq L k ≤ κ₁ ^ 2 then u.coeff k else 0) := by
  change (spectralProj L s κ₂ u).coeff k - (spectralProj L s κ₁ u).coeff k = _
  simp only [spectralProj_coeff]

theorem spectralBand_coeff_of_le (L : Fin d → ℝ) (s : ℝ) {κ₁ κ₂ : ℝ} (h1 : 0 ≤ κ₁)
    (h12 : κ₁ ≤ κ₂) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (spectralBand L s κ₁ κ₂ u).coeff k =
      if κ₁ ^ 2 < freqSq L k ∧ freqSq L k ≤ κ₂ ^ 2 then u.coeff k else 0 := by
  have h2 : 0 ≤ κ₂ := h1.trans h12
  have hsq : κ₁ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ h1 h12 2
  rw [spectralBand_coeff]
  by_cases hk2 : freqSq L k ≤ κ₂ ^ 2 <;> by_cases hk1 : freqSq L k ≤ κ₁ ^ 2
  · simp [h1, h2, hk1, hk2, not_lt_of_ge hk1]
  · simp [h1, h2, hk1, hk2, lt_of_not_ge hk1]
  · exact absurd (hk1.trans hsq) hk2
  · simp [h1, h2, hk1, hk2]

@[simp] theorem spectralProj_idem (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ (spectralProj L s κ u) = spectralProj L s κ u := by
  ext k; simp only [spectralProj_coeff]; split_ifs <;> rfl

@[simp] theorem spectralProjCompl_idem (L : Fin d → ℝ) (s κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    spectralProjCompl L s κ (spectralProjCompl L s κ u) = spectralProjCompl L s κ u := by
  ext k; simp only [spectralProjCompl_coeff]; split_ifs <;> rfl

theorem spectralProj_of_neg (L : Fin d → ℝ) (s : ℝ) {κ : ℝ} (hκ : κ < 0)
    (u : PeriodicBoxSobolev L s) : spectralProj L s κ u = 0 := by ext k; simp [not_le.2 hκ]

theorem spectralProj_comp_of_le (L : Fin d → ℝ) (s : ℝ) {κ₁ κ₂ : ℝ} (h : κ₁ ≤ κ₂)
    (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ₁ (spectralProj L s κ₂ u) = spectralProj L s κ₁ u := by
  ext k; simp only [spectralProj_coeff]
  by_cases h1 : 0 ≤ κ₁ ∧ freqSq L k ≤ κ₁ ^ 2
  · have h2 : 0 ≤ κ₂ ∧ freqSq L k ≤ κ₂ ^ 2 :=
      ⟨h1.1.trans h, h1.2.trans (pow_le_pow_left₀ h1.1 h 2)⟩
    simp [h1, h2]
  · simp [h1]

theorem spectralProj_comp_of_ge (L : Fin d → ℝ) (s : ℝ) {κ₁ κ₂ : ℝ} (h : κ₁ ≤ κ₂)
    (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ₂ (spectralProj L s κ₁ u) = spectralProj L s κ₁ u := by
  ext k; simp only [spectralProj_coeff]
  by_cases h1 : 0 ≤ κ₁ ∧ freqSq L k ≤ κ₁ ^ 2
  · have h2 : 0 ≤ κ₂ ∧ freqSq L k ≤ κ₂ ^ 2 :=
      ⟨h1.1.trans h, h1.2.trans (pow_le_pow_left₀ h1.1 h 2)⟩
    simp [h1, h2]
  · simp [h1]

theorem spectralBand_idem (L : Fin d → ℝ) (s : ℝ) {κ₁ κ₂ : ℝ} (h : κ₁ ≤ κ₂)
    (u : PeriodicBoxSobolev L s) :
    spectralBand L s κ₁ κ₂ (spectralBand L s κ₁ κ₂ u) = spectralBand L s κ₁ κ₂ u := by
  simp only [spectralBand_def, FunLike.coe_sub, Pi.sub_apply, map_sub,
    spectralProj_idem, spectralProj_comp_of_le L s h, spectralProj_comp_of_ge L s h]
  abel

theorem spectralProj_add_compl (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ u + spectralProjCompl L s κ u = u := by
  ext k; simp only [add_coeff, spectralProj_coeff, spectralProjCompl_coeff]; split_ifs <;> simp

@[simp] theorem spectralProj_comp_compl (L : Fin d → ℝ) (s κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ (spectralProjCompl L s κ u) = 0 := by
  ext k; simp only [spectralProj_coeff, spectralProjCompl_coeff, zero_coeff]; split_ifs <;> rfl

@[simp] theorem spectralProjCompl_comp_proj (L : Fin d → ℝ) (s κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    spectralProjCompl L s κ (spectralProj L s κ u) = 0 := by
  ext k; simp only [spectralProjCompl_coeff, spectralProj_coeff, zero_coeff]; split_ifs <;> rfl

theorem isZeroMean_spectralProjCompl (L : Fin d → ℝ) (s : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (u : PeriodicBoxSobolev L s) : IsZeroMean (spectralProjCompl L s κ u) := by
  simp [isZeroMean_iff, hκ, sq_nonneg κ]

theorem isZeroMean_spectralBand (L : Fin d → ℝ) (s : ℝ) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (u : PeriodicBoxSobolev L s) : IsZeroMean (spectralBand L s κ₁ κ₂ u) := by
  simp [isZeroMean_iff, hκ₁, hκ₂, sq_nonneg κ₁, sq_nonneg κ₂]

theorem IsZeroMean.spectralProj (L : Fin d → ℝ) (s κ : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsZeroMean u) : IsZeroMean (spectralProj L s κ u) := by
  simp [isZeroMean_iff, (isZeroMean_iff u).1 hu]

theorem IsZeroMean.spectralProjCompl (L : Fin d → ℝ) (s κ : ℝ)
    {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    IsZeroMean (spectralProjCompl L s κ u) := by simp [isZeroMean_iff, (isZeroMean_iff u).1 hu]

theorem IsZeroMean.spectralBand (L : Fin d → ℝ) (s κ₁ κ₂ : ℝ)
    {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    IsZeroMean (spectralBand L s κ₁ κ₂ u) := by simp [isZeroMean_iff, (isZeroMean_iff u).1 hu]

theorem inner_spectralProj_left (L : Fin d → ℝ) (s κ : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪spectralProj L s κ u, v⟫_ℂ = ⟪u, spectralProj L s κ v⟫_ℂ := by
  refine (hasSum_inner (spectralProj L s κ u) v).unique ?_
  convert hasSum_inner u (spectralProj L s κ v) using 2 with k
  simp only [spectralProj_coeff]; split_ifs <;> simp

theorem inner_spectralProjCompl_left (L : Fin d → ℝ) (s κ : ℝ)
    (u v : PeriodicBoxSobolev L s) :
    ⟪spectralProjCompl L s κ u, v⟫_ℂ = ⟪u, spectralProjCompl L s κ v⟫_ℂ := by
  simp only [spectralProjCompl_def, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.coe_id', id_eq, inner_sub_left, inner_sub_right, inner_spectralProj_left]

theorem inner_spectralProj_spectralProjCompl (L : Fin d → ℝ) (s κ : ℝ)
    (u v : PeriodicBoxSobolev L s) :
    ⟪spectralProj L s κ u, spectralProjCompl L s κ v⟫_ℂ = 0 := by
  rw [inner_spectralProj_left, spectralProj_comp_compl, inner_zero_right]

theorem realInner_spectralProj_spectralProjCompl (L : Fin d → ℝ) (s κ : ℝ)
    (u v : PeriodicBoxSobolev L s) :
    realInner (spectralProj L s κ u) (spectralProjCompl L s κ v) = 0 := by
  rw [realInner_def, inner_spectralProj_spectralProjCompl, Complex.zero_re]

theorem norm_sq_eq_norm_spectralProj_sq_add (L : Fin d → ℝ) (s κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    ‖u‖ ^ 2 = ‖spectralProj L s κ u‖ ^ 2 + ‖spectralProjCompl L s κ u‖ ^ 2 := by
  conv_lhs => rw [← spectralProj_add_compl L s κ u]
  rw [@norm_add_sq ℂ, inner_spectralProj_spectralProjCompl, map_zero, MulZeroClass.mul_zero,
    add_zero]

theorem norm_spectralProj_le (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖spectralProj L s κ u‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_norm_spectralProj_sq_add L s κ u]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_spectralProjCompl_le (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖spectralProjCompl L s κ u‖ ≤ ‖u‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [norm_sq_eq_norm_spectralProj_sq_add L s κ u]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem spectralProj_conj (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ (conj u) = conj (spectralProj L s κ u) := by
  ext k; simp only [spectralProj_coeff, conj_coeff, freqSq_neg]; split_ifs <;> simp

theorem spectralProjCompl_conj (L : Fin d → ℝ) (s κ : ℝ) (u : PeriodicBoxSobolev L s) :
    spectralProjCompl L s κ (conj u) = conj (spectralProjCompl L s κ u) := by
  ext k; simp only [spectralProjCompl_coeff, conj_coeff, freqSq_neg]; split_ifs <;> simp

theorem spectralBand_conj (L : Fin d → ℝ) (s κ₁ κ₂ : ℝ) (u : PeriodicBoxSobolev L s) :
    spectralBand L s κ₁ κ₂ (conj u) = conj (spectralBand L s κ₁ κ₂ u) := by
  ext k; simp only [spectralBand_coeff, conj_coeff, freqSq_neg]; split_ifs <;> simp

theorem IsReal.spectralProj (L : Fin d → ℝ) (s κ : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsReal u) : IsReal (spectralProj L s κ u) := by
  rw [isReal_def, ← spectralProj_conj, hu]

theorem IsReal.spectralProjCompl (L : Fin d → ℝ) (s κ : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsReal u) : IsReal (spectralProjCompl L s κ u) := by
  rw [isReal_def, ← spectralProjCompl_conj, hu]

theorem IsReal.spectralBand (L : Fin d → ℝ) (s κ₁ κ₂ : ℝ) {u : PeriodicBoxSobolev L s}
    (hu : IsReal u) : IsReal (spectralBand L s κ₁ κ₂ u) := by
  rw [isReal_def, ← spectralBand_conj, hu]

theorem spectralProj_comm_inclusion (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (spectralProj L s κ u) = spectralProj L t κ (inclusion h u) := by ext k; simp

theorem spectralProjCompl_comm_inclusion (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (spectralProjCompl L s κ u) = spectralProjCompl L t κ (inclusion h u) := by
  ext k; simp

theorem spectralBand_comm_inclusion (L : Fin d → ℝ) {t s : ℝ} (h : t ≤ s) (κ₁ κ₂ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    inclusion h (spectralBand L s κ₁ κ₂ u) = spectralBand L t κ₁ κ₂ (inclusion h u) := by
  ext k; simp

theorem spectralProj_comm_fracLaplacian (L : Fin d → ℝ) (s σ κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    fracLaplacian L s σ (spectralProj L s κ u) =
      spectralProj L (s - σ) κ (fracLaplacian L s σ u) := by
  ext k; simp only [fracLaplacian_coeff, spectralProj_coeff]; split_ifs <;> simp

theorem spectralProjCompl_comm_fracLaplacian (L : Fin d → ℝ) (s σ κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    fracLaplacian L s σ (spectralProjCompl L s κ u) =
      spectralProjCompl L (s - σ) κ (fracLaplacian L s σ u) := by
  ext k; simp only [fracLaplacian_coeff, spectralProjCompl_coeff]; split_ifs <;> simp

theorem spectralBand_comm_fracLaplacian (L : Fin d → ℝ) (s σ κ₁ κ₂ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    fracLaplacian L s σ (spectralBand L s κ₁ κ₂ u) =
      spectralBand L (s - σ) κ₁ κ₂ (fracLaplacian L s σ u) := by
  ext k; simp only [fracLaplacian_coeff, spectralBand_coeff]; split_ifs <;> simp

theorem spectralProj_comm_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (κ : ℝ) (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ hσ (spectralProj L s κ u) =
      spectralProj L 0 κ (fracLaplacianL2 L σ hσ u) := by
  ext k; simp only [fracLaplacianL2_coeff, spectralProj_coeff]; split_ifs <;> simp

theorem spectralProjCompl_comm_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (κ : ℝ) (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ hσ (spectralProjCompl L s κ u) =
      spectralProjCompl L 0 κ (fracLaplacianL2 L σ hσ u) := by
  ext k; simp only [fracLaplacianL2_coeff, spectralProjCompl_coeff]; split_ifs <;> simp

theorem spectralBand_comm_fracLaplacianL2 (L : Fin d → ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (κ₁ κ₂ : ℝ) (u : PeriodicBoxSobolev L s) :
    fracLaplacianL2 L σ hσ (spectralBand L s κ₁ κ₂ u) =
      spectralBand L 0 κ₁ κ₂ (fracLaplacianL2 L σ hσ u) := by
  ext k; simp only [fracLaplacianL2_coeff, spectralBand_coeff]; split_ifs <;> simp

theorem spectralProj_eq_self_of_coeff_eq_zero (L : Fin d → ℝ) (s κ : ℝ)
    {u : PeriodicBoxSobolev L s} (hu : ∀ k, ¬(0 ≤ κ ∧ freqSq L k ≤ κ ^ 2) → u.coeff k = 0) :
    spectralProj L s κ u = u := by
  ext k; rw [spectralProj_coeff]; split_ifs with h
  · rfl
  · exact (hu k h).symm

theorem spectralProj_eq_zero_of_coeff_eq_zero (L : Fin d → ℝ) (s κ : ℝ)
    {u : PeriodicBoxSobolev L s} (hu : ∀ k, 0 ≤ κ → freqSq L k ≤ κ ^ 2 → u.coeff k = 0) :
    spectralProj L s κ u = 0 := by
  ext k; rw [spectralProj_coeff, zero_coeff]; split_ifs with h
  · exact hu k h.1 h.2
  · rfl

theorem spectralProj_spectralBand_eq_zero (L : Fin d → ℝ) (s : ℝ) {κ κ₁ κ₂ : ℝ}
    (h1 : κ ≤ κ₁) (h2 : κ ≤ κ₂) (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ (spectralBand L s κ₁ κ₂ u) = 0 := by
  simp only [spectralBand_def, FunLike.coe_sub, Pi.sub_apply, map_sub,
    spectralProj_comp_of_le L s h2, spectralProj_comp_of_le L s h1, sub_self]

theorem spectralProj_spectralBand_eq_self (L : Fin d → ℝ) (s : ℝ) {κ₁ κ₂ : ℝ}
    (h12 : κ₁ ≤ κ₂) (u : PeriodicBoxSobolev L s) :
    spectralProj L s κ₂ (spectralBand L s κ₁ κ₂ u) = spectralBand L s κ₁ κ₂ u := by
  simp only [spectralBand_def, FunLike.coe_sub, Pi.sub_apply, map_sub,
    spectralProj_idem, spectralProj_comp_of_ge L s h12]

theorem spectralProjCompl_spectralBand_eq_self (L : Fin d → ℝ) (s : ℝ) {κ₁ κ₂ : ℝ}
    (h12 : κ₁ ≤ κ₂) (u : PeriodicBoxSobolev L s) :
    spectralProjCompl L s κ₁ (spectralBand L s κ₁ κ₂ u) = spectralBand L s κ₁ κ₂ u := by
  simp only [spectralProjCompl_def, spectralBand_def, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.coe_id', id_eq, map_sub, spectralProj_comp_of_le L s h12,
    spectralProj_idem]
  abel

/-- **Sharp spectral Bernstein inequality**: for `τ ≤ σ ≤ s` and `0 ≤ κ`,
`‖(-Δ)^{σ/2} (P_κ u)‖₀ ≤ κ ^ (σ - τ) * ‖(-Δ)^{τ/2} (P_κ u)‖₀`. -/
theorem norm_fracLaplacianL2_spectralProj_le_of_le {L : Fin d → ℝ} {s τ σ κ : ℝ}
    (hτσ : τ ≤ σ) (hτ : τ ≤ s) (hσ : σ ≤ s) (hκ : 0 ≤ κ) (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ (spectralProj L s κ u)‖ ≤
      κ ^ (σ - τ) * ‖fracLaplacianL2 L τ hτ (spectralProj L s κ u)‖ := by
  refine norm_le_of_forall_coeff_le (Real.rpow_nonneg hκ _) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hfreq : 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2
    · have hfk : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
      have hpow : (freqSq L k) ^ ((σ - τ) / 2) ≤ κ ^ (σ - τ) := by
        rw [← rpow_sq_half_eq hκ]; exact Real.rpow_le_rpow hfk.le hfreq.2 (by linarith)
      have hcoeff : (spectralProj L s κ u).coeff k = u.coeff k := by simp [hfreq]
      simp only [fracLaplacianL2_coeff, hcoeff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hfk.le _), fracLaplacianWeight_of_ne_zero L _ hk]
      rw [show (freqSq L k) ^ (σ / 2) =
        (freqSq L k) ^ ((σ - τ) / 2) * (freqSq L k) ^ (τ / 2) by
          rw [← Real.rpow_add hfk]; congr 1; ring]
      have hnn := normWeight_nonneg L 0 k
      calc
        normWeight L 0 k * ((freqSq L k) ^ ((σ - τ) / 2) * (freqSq L k) ^ (τ / 2) * ‖u.coeff k‖)
            ≤ normWeight L 0 k * (κ ^ (σ - τ) * (freqSq L k) ^ (τ / 2) * ‖u.coeff k‖) := by gcongr
        _ = κ ^ (σ - τ) * (normWeight L 0 k * ((freqSq L k) ^ (τ / 2) * ‖u.coeff k‖)) := by ring
    · simp [hfreq]

/-- Zero-order specialization of the sharp spectral Bernstein inequality (`τ = 0`). -/
theorem norm_fracLaplacianL2_spectralProj_le {L : Fin d → ℝ} {s σ κ : ℝ} (h0σ : 0 ≤ σ)
    (h0 : 0 ≤ s) (hσ : σ ≤ s) (hκ : 0 ≤ κ) (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacianL2 L σ hσ (spectralProj L s κ u)‖ ≤
      κ ^ σ * ‖inclusion h0 (spectralProj L s κ u)‖ := by
  have h1 := norm_fracLaplacianL2_spectralProj_le_of_le h0σ h0 hσ hκ u
  rw [sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left
    ((norm_le_of_forall_coeff_le zero_le_one fun k ↦ ?_).trans_eq (one_mul _))
    (Real.rpow_nonneg hκ σ))
  rw [one_mul]
  by_cases hk : k = 0
  · subst hk; simp only [fracLaplacianL2_coeff, fracLaplacianWeight_zero, Complex.ofReal_zero,
      MulZeroClass.zero_mul, norm_zero, MulZeroClass.mul_zero]
    exact mul_nonneg (normWeight_nonneg L 0 0) (norm_nonneg _)
  · simp [fracLaplacianWeight_zero_left_of_ne_zero L hk]

/-- Sharp spectral Bernstein inequality for `fracLaplacian : Hˢ → Hˢ⁻σ` (`0 ≤ σ`, `0 ≤ κ`). -/
theorem norm_fracLaplacian_spectralProj_le {L : Fin d → ℝ} {s σ κ : ℝ} (h0σ : 0 ≤ σ)
    (hκ : 0 ≤ κ) (u : PeriodicBoxSobolev L s) :
    ‖fracLaplacian L s σ (spectralProj L s κ u)‖ ≤ κ ^ σ * ‖spectralProj L s κ u‖ := by
  refine norm_le_of_forall_coeff_le (Real.rpow_nonneg hκ σ) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp only [fracLaplacian_coeff, fracLaplacianWeight_zero, Complex.ofReal_zero,
      MulZeroClass.zero_mul, norm_zero, MulZeroClass.mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hκ σ)
      (mul_nonneg (normWeight_nonneg L s 0) (norm_nonneg _))
  · by_cases hfreq : 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2
    · have hfk : 0 < freqSq L k := freqSq_pos_of_ne_zero L hk
      have hpow : (freqSq L k) ^ (σ / 2) ≤ κ ^ σ := by
        rw [← rpow_sq_half_eq hκ]; exact Real.rpow_le_rpow hfk.le hfreq.2 (by linarith)
      have hn : normWeight L (s - σ) k ≤ normWeight L s k :=
        normWeight_le_of_le L (by linarith) k
      have hcoeff : (spectralProj L s κ u).coeff k = u.coeff k := by simp [hfreq]
      simp only [fracLaplacian_coeff, hcoeff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hfk.le _), fracLaplacianWeight_of_ne_zero L σ hk]
      have hnn := normWeight_nonneg L s k
      calc
        normWeight L (s - σ) k * ((freqSq L k) ^ (σ / 2) * ‖u.coeff k‖)
            ≤ normWeight L s k * (κ ^ σ * ‖u.coeff k‖) := by gcongr
        _ = κ ^ σ * (normWeight L s k * ‖u.coeff k‖) := by ring
    · simp [hfreq]

/-- **Sharp spectral Poincaré inequality**: for `τ ≤ σ ≤ s` and `0 ≤ κ`,
`κ ^ (σ - τ) * ‖(-Δ)^{τ/2} (Q_κ u)‖₀ ≤ ‖(-Δ)^{σ/2} (Q_κ u)‖₀`. -/
theorem mul_norm_fracLaplacianL2_spectralProjCompl_le {L : Fin d → ℝ} {s τ σ κ : ℝ}
    (hτσ : τ ≤ σ) (hτ : τ ≤ s) (hσ : σ ≤ s) (hκ : 0 ≤ κ) (u : PeriodicBoxSobolev L s) :
    κ ^ (σ - τ) * ‖fracLaplacianL2 L τ hτ (spectralProjCompl L s κ u)‖ ≤
      ‖fracLaplacianL2 L σ hσ (spectralProjCompl L s κ u)‖ := by
  refine mul_norm_le_of_forall_coeff_le (Real.rpow_nonneg hκ _) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hfreq : 0 ≤ κ ∧ freqSq L k ≤ κ ^ 2
    · simp [hfreq]
    · have hcoeff : (spectralProjCompl L s κ u).coeff k = u.coeff k := by simp [hfreq]
      simpa only [fracLaplacianL2_coeff, hcoeff] using mul_normWeight_fracLaplacianWeight_le hk
        hκ hτσ (lt_of_not_ge fun hle ↦ hfreq ⟨hκ, hle⟩).le (u.coeff k)

/-- Zero-order specialization of the sharp spectral Poincaré inequality (`τ = 0`). -/
theorem mul_norm_inclusion_spectralProjCompl_le {L : Fin d → ℝ} {s σ κ : ℝ} (h0σ : 0 ≤ σ)
    (h0 : 0 ≤ s) (hσ : σ ≤ s) (hκ : 0 ≤ κ) (u : PeriodicBoxSobolev L s) :
    κ ^ σ * ‖inclusion h0 (spectralProjCompl L s κ u)‖ ≤
      ‖fracLaplacianL2 L σ hσ (spectralProjCompl L s κ u)‖ := by
  have h := mul_norm_fracLaplacianL2_spectralProjCompl_le h0σ h0 hσ hκ u
  rwa [sub_zero, fracLaplacianL2_zero_of_isZeroMean L h0
    (isZeroMean_spectralProjCompl L s hκ u)] at h

end SpectralProjectors

/-! ### 4. 2D Fourier `ℓ¹(ℤ²)` Bounds and Scale-Invariant Agmon Inequality -/

section TwoDimL1AndAgmon

private theorem mem_modeBox_of_freqSq_le {d : ℕ} (L : Fin d → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {k : Fin d → ℤ} (hk : freqSq L k ≤ κ ^ 2) :
    k ∈ modeBox d (2 * Nat.floor (κ * maxLen L / (2 * Real.pi))) := by
  rw [mem_modeBox]; intro j
  have hj_pos : 0 < safeLen (L j) := safeLen_pos (L j)
  have hfreq_sq : freq L k j ^ 2 ≤ κ ^ 2 := by
    refine le_trans ?_ hk
    rw [freqSq_def]; exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have habs : |freq L k j| ≤ κ := by
    rw [← Real.sqrt_sq hκ, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt hfreq_sq
  rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by positivity),
    abs_of_pos Real.pi_pos, abs_of_pos hj_pos] at habs
  have hkj : |(k j : ℝ)| ≤ κ * maxLen L / (2 * Real.pi) :=
    (le_div_iff₀' (by positivity)).2 <|
      ((div_le_iff₀ hj_pos).1 habs).trans (mul_le_mul_of_nonneg_left (le_maxLen L j) hκ)
  have hnat : (k j).natAbs ≤ Nat.floor (κ * maxLen L / (2 * Real.pi)) := by
    refine Nat.le_floor ?_
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    exact hkj
  rw [Nat.mul_div_cancel_left _ Nat.zero_lt_two, ← Int.natCast_natAbs]; exact_mod_cast hnat

/-- Finite-mode spectral projections `spectralProj L s κ u` have `ℓ¹`-summable Fourier
coefficients in any dimension `d` (and in particular on `ℤ²`). -/
theorem summable_norm_coeff_of_spectralProj {d : ℕ} (L : Fin d → ℝ) (s κ : ℝ)
    (u : PeriodicBoxSobolev L s) :
    Summable fun k : Fin d → ℤ ↦ ‖(spectralProj L s κ u).coeff k‖ := by
  refine summable_of_ne_finset_zero
    (s := modeBox d (2 * Nat.floor (max κ 0 * maxLen L / (2 * Real.pi)))) fun k hk ↦ ?_
  rw [spectralProj_coeff]; split_ifs with h
  · exact absurd (by simpa [max_eq_left h.1] using mem_modeBox_of_freqSq_le L h.1 h.2) hk
  · exact norm_zero

/-- Quantitative 2D `ℓ¹` bound for band-limited fields `spectralProj L s κ u` via finite-box
Cauchy–Schwarz. -/
theorem tsum_norm_coeff_spectralProj_le {L : Fin 2 → ℝ} {s : ℝ} (h0 : 0 ≤ s) {κ : ℝ}
    (hκ : 0 ≤ κ) (u : PeriodicBoxSobolev L s) :
    ∑' k : Fin 2 → ℤ, ‖(spectralProj L s κ u).coeff k‖ ≤
      (2 * (κ / minFreq L) + 1) * (boxVol L) ^ (-(1 / 2 : ℝ)) *
        ‖inclusion h0 (spectralProj L s κ u)‖ := by
  let M : ℕ := Nat.floor (κ * maxLen L / (2 * Real.pi))
  let S : Finset (Fin 2 → ℤ) := modeBox 2 (2 * M)
  have hsupp : ∀ k ∉ S, ‖(spectralProj L s κ u).coeff k‖ = 0 := by
    intro k hk; rw [spectralProj_coeff]; split_ifs with h
    · exact absurd (mem_modeBox_of_freqSq_le L h.1 h.2) hk
    · exact norm_zero
  rw [tsum_eq_sum hsupp]
  have hcs : ∑ k ∈ S, ‖(spectralProj L s κ u).coeff k‖ ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt (∑ k ∈ S, ‖(spectralProj L s κ u).coeff k‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
      (fun k ↦ ‖(spectralProj L s κ u).coeff k‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; exact Real.le_sqrt_of_sq_le hsq
  have hcard : Real.sqrt (S.card : ℝ) ≤ 2 * (κ / minFreq L) + 1 := by
    have hS : (S.card : ℝ) = ((2 * M + 1 : ℕ) : ℝ) ^ 2 := by
      simp only [S, card_modeBox, Nat.mul_div_cancel_left _ two_pos]; push_cast; ring
    have hM : (M : ℝ) ≤ κ / minFreq L :=
      (Nat.floor_le (div_nonneg (mul_nonneg hκ (maxLen_nonneg L)) (by positivity))).trans_eq
        (by rw [minFreq_def, div_div_eq_mul_div])
    rw [hS, Real.sqrt_sq (Nat.cast_nonneg _)]; push_cast; linarith
  have hl2 : Real.sqrt (∑ k ∈ S, ‖(spectralProj L s κ u).coeff k‖ ^ 2) ≤
      (boxVol L) ^ (-(1 / 2 : ℝ)) * ‖inclusion h0 (spectralProj L s κ u)‖ := by
    have hsum := hasSum_norm_sq (inclusion h0 (spectralProj L s κ u))
    simp only [Real.rpow_zero, mul_one, inclusion_coeff] at hsum
    have hsum_div : HasSum (fun k ↦ ‖(spectralProj L s κ u).coeff k‖ ^ 2)
        ((boxVol L)⁻¹ * ‖inclusion h0 (spectralProj L s κ u)‖ ^ 2) := by
      convert hsum.mul_left (boxVol L)⁻¹ using 1
      ext k; rw [← _root_.mul_assoc, inv_mul_cancel₀ (boxVol_pos L).ne', one_mul]
    have hle_tsum : ∑ k ∈ S, ‖(spectralProj L s κ u).coeff k‖ ^ 2 ≤
        (boxVol L)⁻¹ * ‖inclusion h0 (spectralProj L s κ u)‖ ^ 2 := by
      rw [← hsum_div.tsum_eq]; exact hsum_div.summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
    calc
      Real.sqrt (∑ k ∈ S, ‖(spectralProj L s κ u).coeff k‖ ^ 2)
          ≤ Real.sqrt ((boxVol L)⁻¹ * ‖inclusion h0 (spectralProj L s κ u)‖ ^ 2) :=
        Real.sqrt_le_sqrt hle_tsum
      _ = (boxVol L) ^ (-(1 / 2 : ℝ)) * ‖inclusion h0 (spectralProj L s κ u)‖ := by
        rw [Real.sqrt_mul (inv_nonneg.2 (boxVol_pos L).le), Real.sqrt_inv, Real.sqrt_eq_rpow,
          ← Real.rpow_neg (boxVol_pos L).le, Real.sqrt_sq (norm_nonneg _)]
  have hnonneg : 0 ≤ 2 * (κ / minFreq L) + 1 :=
    add_nonneg (mul_nonneg zero_le_two (div_nonneg hκ (minFreq_nonneg L))) zero_le_one
  exact (hcs.trans (mul_le_mul hcard hl2 (Real.sqrt_nonneg _) hnonneg)).trans_eq (by ring)

/-- Every `u : PeriodicBoxSobolev L 2` on a 2D periodic box has `ℓ¹`-summable Fourier
coefficients. -/
theorem summable_norm_coeff_of_rpow_two {L : Fin 2 → ℝ} (u : PeriodicBoxSobolev L 2) :
    Summable fun k : Fin 2 → ℤ ↦ ‖u.coeff k‖ :=
  summable_norm_coeff (by norm_num : ((2 : ℕ) : ℝ) / 2 < (2 : ℝ)) u

private theorem summable_inv_one_add_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ ↦ (1 + a * (n : ℝ) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (b := 2) (by norm_num)).mul_left a⁻¹) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have hpos : 0 < a * (n : ℝ) ^ 2 := mul_pos ha (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn))
  rw [Real.norm_of_nonneg (by positivity)]
  refine (inv_anti₀ hpos (le_add_of_nonneg_left zero_le_one)).trans_eq ?_
  rw [mul_inv, ← sq_abs (n : ℝ), ← Real.rpow_natCast |(n : ℝ)| 2, ← Real.rpow_neg (abs_nonneg _)]
  push_cast; rfl

private theorem tsum_inv_one_add_mul_sq_le {a : ℝ} (ha : 0 < a) :
    ∑' n : ℤ, (1 + a * (n : ℝ) ^ 2)⁻¹ ≤ 1 + 6 / Real.sqrt a := by
  let f : ℤ → ℝ := fun n ↦ (1 + a * (n : ℝ) ^ 2)⁻¹
  have hf : Summable f := summable_inv_one_add_mul_sq ha
  let g : ℕ → ℝ := fun m ↦ f (m + 1)
  have hg : Summable g := hf.comp_injective fun _ _ h ↦ by omega
  have hneg : Summable fun m : ℕ ↦ f (-(m + 1 : ℤ)) := hf.comp_injective fun _ _ h ↦ by omega
  have hsplit : ∑' n : ℤ, f n = 1 + 2 * ∑' m : ℕ, g m := by
    rw [tsum_of_add_one_of_neg_add_one hg hneg]
    have hfn : (∑' m : ℕ, f (-(m + 1 : ℤ))) = ∑' m : ℕ, g m :=
      tsum_congr fun m ↦ by simp only [f, g]; congr 2; push_cast; ring
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, hfn]; ring
  let N : ℕ := Nat.floor (1 / Real.sqrt a)
  have hhead : ∑ m ∈ Finset.range N, g m ≤ 1 / Real.sqrt a := by
    calc
      ∑ m ∈ Finset.range N, g m ≤ ∑ _m ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
      _ = (N : ℝ) := by simp
      _ ≤ 1 / Real.sqrt a := Nat.floor_le (by positivity)
  have htele : HasSum (fun m : ℕ ↦
      (((m + N + 1 : ℕ) : ℝ)⁻¹ - ((m + N + 2 : ℕ) : ℝ)⁻¹)) ((N + 1 : ℝ)⁻¹) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart (M : ℕ) : ∑ m ∈ Finset.range M,
          (((m + N + 1 : ℕ) : ℝ)⁻¹ - ((m + N + 2 : ℕ) : ℝ)⁻¹) =
          (N + 1 : ℝ)⁻¹ - ((M + N + 1 : ℕ) : ℝ)⁻¹ := by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have hlim : Tendsto (fun M : ℕ ↦ (N + 1 : ℝ)⁻¹ - ((M + N + 1 : ℕ) : ℝ)⁻¹)
          atTop (𝓝 ((N + 1 : ℝ)⁻¹ - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1))))
      simpa only [sub_zero] using hlim
    · intro m; rw [sub_nonneg]
      exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + N + 1 ≤ m + N + 2))
  have htail : ∑' m : ℕ, g (m + N) ≤ 2 / (a * ((N : ℝ) + 1)) := by
    have hbound (m : ℕ) : g (m + N) ≤
        (2 / a) * (((m + N + 1 : ℕ) : ℝ)⁻¹ - ((m + N + 2 : ℕ) : ℝ)⁻¹) := by
      let k : ℕ := m + N + 1
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hden : a * (k : ℝ) * ((k : ℝ) + 1) / 2 ≤ 1 + a * (k : ℝ) ^ 2 := by
        have : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
        nlinarith [ha.le]
      have hcast : ((m + N + 2 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp only [k]; push_cast; ring
      have hsimp : (2 / a) * (((m + N + 1 : ℕ) : ℝ)⁻¹ - ((m + N + 2 : ℕ) : ℝ)⁻¹) =
          (a * (k : ℝ) * ((k : ℝ) + 1) / 2)⁻¹ := by
        rw [show ((m + N + 1 : ℕ) : ℝ) = (k : ℝ) from rfl, hcast]
        field_simp [ha.ne', show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) + 1 ≠ 0 by linarith]; ring
      rw [hsimp, show g (m + N) = (1 + a * (k : ℝ) ^ 2)⁻¹ by
        simp only [g, f, k]; push_cast; ring_nf]
      exact inv_anti₀ (by positivity) hden
    have hs1 : Summable fun m : ℕ ↦ g (m + N) := (summable_nat_add_iff N).2 hg
    refine (hs1.tsum_le_tsum hbound (htele.summable.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, htele.tsum_eq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have htail_le : 2 / (a * ((N : ℝ) + 1)) ≤ 2 / Real.sqrt a := by
    have h1 := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (1 / Real.sqrt a)) ha
    have hsq : a * (1 / Real.sqrt a) = Real.sqrt a := by
      rw [mul_one_div, div_eq_iff (Real.sqrt_pos.2 ha).ne', Real.mul_self_sqrt ha.le]
    rw [hsq] at h1
    exact div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.2 ha) h1.le
  calc
    ∑' n : ℤ, f n = 1 + 2 * (∑ m ∈ Finset.range N, g m + ∑' m : ℕ, g (m + N)) := by
      rw [hsplit, hg.sum_add_tsum_nat_add N]
    _ ≤ 1 + 2 * (1 / Real.sqrt a + 2 / Real.sqrt a) := by
      have ht := htail.trans htail_le; gcongr
    _ = 1 + 6 / Real.sqrt a := by ring

private def finTwoEquiv : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun k := (k 0, k 1)
  invFun p := ![p.1, p.2]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private theorem tsum_finTwo_inv_sq_le {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Fin 2 → ℤ ↦ ((1 + a * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹) ^ 2) ∧
    ∑' k : Fin 2 → ℤ, ((1 + a * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹) ^ 2 ≤
      (1 + 6 / Real.sqrt a) ^ 2 := by
  let h : ℤ → ℝ := fun n ↦ (1 + a * (n : ℝ) ^ 2)⁻¹
  have hh : Summable h := summable_inv_one_add_mul_sq ha
  have hprod : Summable (fun p : ℤ × ℤ ↦ h p.1 * h p.2) :=
    hh.mul_of_nonneg hh (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hprod_fin : Summable fun k : Fin 2 → ℤ ↦ h (k 0) * h (k 1) :=
    (finTwoEquiv.summable_iff (f := fun p : ℤ × ℤ ↦ h p.1 * h p.2)).2 hprod
  have hle (k : Fin 2 → ℤ) :
      ((1 + a * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹) ^ 2 ≤ h (k 0) * h (k 1) := by
    simp only [h, ← mul_inv, inv_pow]; refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg (a * (k 0 : ℝ) ^ 2), mul_nonneg ha.le (sq_nonneg (k 0 : ℝ)),
      mul_nonneg ha.le (sq_nonneg (k 1 : ℝ))]
  have hs : Summable fun k : Fin 2 → ℤ ↦
      ((1 + a * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hprod_fin
  refine ⟨hs, (hs.tsum_le_tsum hle hprod_fin).trans ?_⟩
  have heq : ∑' k : Fin 2 → ℤ, h (k 0) * h (k 1) = (∑' n : ℤ, h n) ^ 2 :=
    calc
      ∑' k : Fin 2 → ℤ, h (k 0) * h (k 1) = ∑' p : ℤ × ℤ, h p.1 * h p.2 :=
        finTwoEquiv.tsum_eq (fun p : ℤ × ℤ ↦ h p.1 * h p.2)
      _ = (∑' n : ℤ, h n) ^ 2 := by rw [← hh.tsum_mul_tsum hh hprod, sq]
  rw [heq]
  exact pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity) (tsum_inv_one_add_mul_sq_le ha) 2

/-- **Scale-invariant 2D Agmon Fourier `ℓ¹` inequality**: for every zero-mean
`u : PeriodicBoxSobolev L s` (`2 ≤ s`) on a 2D periodic box,
`∑' k, ‖u.coeff k‖ ≤ (7 * maxLen L / (π * √(boxVol L))) * √(‖u‖₀ * ‖(-Δ) u‖₀)`. -/
theorem tsum_norm_coeff_le_of_isZeroMean {L : Fin 2 → ℝ} {s : ℝ} (h0 : 0 ≤ s) (h2 : 2 ≤ s)
    {u : PeriodicBoxSobolev L s} (hu : IsZeroMean u) :
    ∑' k : Fin 2 → ℤ, ‖u.coeff k‖ ≤
      (7 * maxLen L / (Real.pi * Real.sqrt (boxVol L))) *
        Real.sqrt (‖inclusion h0 u‖ * ‖fracLaplacianL2 L 2 h2 u‖) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hV : 0 < boxVol L := boxVol_pos L
  have hM : 0 < maxLen L := maxLen_pos L (by norm_num)
  have hmin_pos : 0 < minFreq L := minFreq_pos L (by norm_num)
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_coeff, norm_zero, tsum_zero, map_zero]; positivity
  have huL2_pos : 0 < ‖inclusion h0 u‖ :=
    norm_pos_iff.2 fun hz ↦ hu0 ((inclusion_injective h0) (hz.trans (map_zero _).symm))
  have hpoinc : minFreq L ^ 2 * ‖inclusion h0 u‖ ≤ ‖fracLaplacianL2 L 2 h2 u‖ := by
    simpa only [Real.rpow_two] using
      mul_norm_inclusion_le_norm_fracLaplacianL2 (by norm_num) h0 h2 hu
  have hLap_pos : 0 < ‖fracLaplacianL2 L 2 h2 u‖ :=
    (mul_pos (pow_pos hmin_pos 2) huL2_pos).trans_le hpoinc
  let t : ℝ := ‖inclusion h0 u‖ / ‖fracLaplacianL2 L 2 h2 u‖
  have ht_pos : 0 < t := div_pos huL2_pos hLap_pos
  let a : ℝ := t * minFreq L ^ 2
  have ha_pos : 0 < a := mul_pos ht_pos (pow_pos hmin_pos 2)
  have ha_le_one : a ≤ 1 := by
    simp only [a, t, div_mul_eq_mul_div, div_le_one hLap_pos]; linarith
  have h1_le_inv_sqrt_a : 1 ≤ 1 / Real.sqrt a := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 ha_pos), one_mul, Real.sqrt_le_one]; exact ha_le_one
  obtain ⟨h2d_sum, h2d_le⟩ := tsum_finTwo_inv_sq_le ha_pos
  have h7_bound : (1 + 6 / Real.sqrt a) ^ 2 ≤ (7 / Real.sqrt a) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith [show (6 : ℝ) / Real.sqrt a + 1 / Real.sqrt a = 7 / Real.sqrt a by ring]
  have hfreq_lower (k : Fin 2 → ℤ) :
      minFreq L ^ 2 * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) ≤ freqSq L k := by
    have hj (j : Fin 2) : minFreq L ^ 2 * (k j : ℝ) ^ 2 ≤ freq L k j ^ 2 := by
      have h1 : minFreq L * |(k j : ℝ)| ≤ |freq L k j| := by
        rw [minFreq_def, freq_def, abs_div, abs_mul, abs_mul,
          abs_of_pos (show (0 : ℝ) < 2 by positivity), abs_of_pos hpi,
          abs_of_pos (safeLen_pos (L j))]
        have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * |(k j : ℝ)|)
          (safeLen_pos (L j)) (le_maxLen L j)
        linarith [show 2 * Real.pi / maxLen L * |(k j : ℝ)| =
          2 * Real.pi * |(k j : ℝ)| / maxLen L by ring]
      calc
        minFreq L ^ 2 * (k j : ℝ) ^ 2 = (minFreq L * |(k j : ℝ)|) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ |freq L k j| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = freq L k j ^ 2 := sq_abs _
    rw [freqSq_def, Fin.sum_univ_two, _root_.mul_add]; exact add_le_add (hj 0) (hj 1)
  have hden_pos (k : Fin 2 → ℤ) : 0 < 1 + t * freqSq L k :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht_pos.le (freqSq_nonneg L k))
  have hinv_le (k : Fin 2 → ℤ) :
      ((1 + t * freqSq L k)⁻¹) ^ 2 ≤ ((1 + a * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))⁻¹) ^ 2 := by
    have hden : 1 + a * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) ≤ 1 + t * freqSq L k := by
      have h1 := mul_le_mul_of_nonneg_left (hfreq_lower k) ht_pos.le
      linarith [show t * (minFreq L ^ 2 * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) =
        a * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) by simp only [a]; ring]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hden_pos k).le) (inv_anti₀ (by positivity) hden) 2
  have hinv_sum : Summable fun k : Fin 2 → ℤ ↦ ((1 + t * freqSq L k)⁻¹) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hinv_le h2d_sum
  have hinv_tsum : ∑' k : Fin 2 → ℤ, ((1 + t * freqSq L k)⁻¹) ^ 2 ≤ 49 / a :=
    (hinv_sum.tsum_le_tsum hinv_le h2d_sum).trans
      (h2d_le.trans (h7_bound.trans_eq (by rw [div_pow, Real.sq_sqrt ha_pos.le]; norm_num)))
  have hL2_sum : HasSum (fun k : Fin 2 → ℤ ↦ ‖u.coeff k‖ ^ 2)
      ((boxVol L)⁻¹ * ‖inclusion h0 u‖ ^ 2) := by
    have hs := hasSum_norm_sq (inclusion h0 u)
    simp only [Real.rpow_zero, mul_one, inclusion_coeff] at hs
    convert hs.mul_left (boxVol L)⁻¹ using 1
    ext k; rw [← _root_.mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  have hLap_sum : HasSum (fun k : Fin 2 → ℤ ↦ (freqSq L k) ^ 2 * ‖u.coeff k‖ ^ 2)
      ((boxVol L)⁻¹ * ‖fracLaplacianL2 L 2 h2 u‖ ^ 2) := by
    have hs := hasSum_norm_sq (fracLaplacianL2 L 2 h2 u)
    simp only [Real.rpow_zero, mul_one, fracLaplacianL2_coeff, fracLaplacianWeight_two,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (freqSq_nonneg L _), mul_pow] at hs
    convert hs.mul_left (boxVol L)⁻¹ using 1
    ext k; rw [← _root_.mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  have hwt_bound (k : Fin 2 → ℤ) :
      ((1 + t * freqSq L k) * ‖u.coeff k‖) ^ 2 ≤
        2 * ‖u.coeff k‖ ^ 2 + 2 * t ^ 2 * ((freqSq L k) ^ 2 * ‖u.coeff k‖ ^ 2) := by
    nlinarith [sq_nonneg (1 - t * freqSq L k), sq_nonneg ‖u.coeff k‖]
  have hwt_rhs_sum : HasSum
      (fun k : Fin 2 → ℤ ↦ 2 * ‖u.coeff k‖ ^ 2 + 2 * t ^ 2 * ((freqSq L k) ^ 2 * ‖u.coeff k‖ ^ 2))
      (4 * (boxVol L)⁻¹ * ‖inclusion h0 u‖ ^ 2) := by
    convert (hL2_sum.mul_left 2).add (hLap_sum.mul_left (2 * t ^ 2)) using 1
    simp only [t, div_pow]; field_simp [hLap_pos.ne']; ring
  have hwt_sum : Summable fun k : Fin 2 → ℤ ↦ ((1 + t * freqSq L k) * ‖u.coeff k‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hwt_bound hwt_rhs_sum.summable
  have hwt_tsum : ∑' k : Fin 2 → ℤ, ((1 + t * freqSq L k) * ‖u.coeff k‖) ^ 2 ≤
      4 * (boxVol L)⁻¹ * ‖inclusion h0 u‖ ^ 2 :=
    (hwt_sum.tsum_le_tsum hwt_bound hwt_rhs_sum.summable).trans_eq hwt_rhs_sum.tsum_eq
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun k ↦ inv_nonneg.2 (hden_pos k).le)
    (fun k ↦ mul_nonneg (hden_pos k).le (norm_nonneg _))
    (by simpa only [Real.rpow_two] using hinv_sum)
    (by simpa only [Real.rpow_two] using hwt_sum)
  have hkey (k : Fin 2 → ℤ) :
      (1 + t * freqSq L k)⁻¹ * ((1 + t * freqSq L k) * ‖u.coeff k‖) = ‖u.coeff k‖ := by
    rw [← _root_.mul_assoc, inv_mul_cancel₀ (hden_pos k).ne', one_mul]
  simp only [hkey, Real.rpow_two] at hcs
  simp_rw [← Real.sqrt_eq_rpow] at hcs
  refine hcs.trans ?_
  have hsqrt_le :
      Real.sqrt (∑' k : Fin 2 → ℤ, ((1 + t * freqSq L k)⁻¹) ^ 2) *
          Real.sqrt (∑' k : Fin 2 → ℤ, ((1 + t * freqSq L k) * ‖u.coeff k‖) ^ 2) ≤
        Real.sqrt (49 / a) * Real.sqrt (4 * (boxVol L)⁻¹ * ‖inclusion h0 u‖ ^ 2) :=
    mul_le_mul (Real.sqrt_le_sqrt hinv_tsum) (Real.sqrt_le_sqrt hwt_tsum)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine hsqrt_le.trans_eq ?_
  rw [show (49 : ℝ) / a = (7 : ℝ) ^ 2 * a⁻¹ by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by norm_num), show (4 : ℝ) * (boxVol L)⁻¹ * ‖inclusion h0 u‖ ^ 2 =
      (2 * ‖inclusion h0 u‖) ^ 2 * (boxVol L)⁻¹ by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_inv, Real.sqrt_inv]
  have ha_sqrt : Real.sqrt a =
      Real.sqrt (‖inclusion h0 u‖ / ‖fracLaplacianL2 L 2 h2 u‖) * (2 * Real.pi / maxLen L) := by
    rw [show a = (‖inclusion h0 u‖ / ‖fracLaplacianL2 L 2 h2 u‖) * minFreq L ^ 2 by rfl,
      Real.sqrt_mul (div_nonneg (norm_nonneg _) hLap_pos.le), Real.sqrt_sq hmin_pos.le,
      minFreq_def]
  have hsqrt_prod : ‖inclusion h0 u‖ / Real.sqrt (‖inclusion h0 u‖ / ‖fracLaplacianL2 L 2 h2 u‖) =
      Real.sqrt (‖inclusion h0 u‖ * ‖fracLaplacianL2 L 2 h2 u‖) := by
    rw [div_eq_iff (Real.sqrt_pos.2 (div_pos huL2_pos hLap_pos)).ne',
      ← Real.sqrt_mul (by positivity)]
    have hid : ‖inclusion h0 u‖ * ‖fracLaplacianL2 L 2 h2 u‖ *
        (‖inclusion h0 u‖ / ‖fracLaplacianL2 L 2 h2 u‖) = ‖inclusion h0 u‖ ^ 2 := by
      field_simp [hLap_pos.ne']
    rw [hid, Real.sqrt_sq huL2_pos.le]
  rw [ha_sqrt]
  calc
    7 * (Real.sqrt (‖inclusion h0 u‖ / ‖fracLaplacianL2 L 2 h2 u‖) *
        (2 * Real.pi / maxLen L))⁻¹ * (2 * ‖inclusion h0 u‖ * (Real.sqrt (boxVol L))⁻¹)
        = (7 * maxLen L / (Real.pi * Real.sqrt (boxVol L))) *
            (‖inclusion h0 u‖ / Real.sqrt (‖inclusion h0 u‖ / ‖fracLaplacianL2 L 2 h2 u‖)) := by
      field_simp [hpi.ne', (Real.sqrt_pos.2 hV).ne', hM.ne',
        (Real.sqrt_pos.2 (div_pos huL2_pos hLap_pos)).ne']
    _ = (7 * maxLen L / (Real.pi * Real.sqrt (boxVol L))) *
          Real.sqrt (‖inclusion h0 u‖ * ‖fracLaplacianL2 L 2 h2 u‖) := by rw [hsqrt_prod]

/-- `negLaplacian L 0` specialization of the scale-invariant 2D Agmon Fourier `ℓ¹` bound. -/
theorem tsum_norm_coeff_le_of_isZeroMean_negLaplacian {L : Fin 2 → ℝ}
    {u : PeriodicBoxSobolev L (0 + 2)} (hu : IsZeroMean u) :
    ∑' k : Fin 2 → ℤ, ‖u.coeff k‖ ≤
      (7 * maxLen L / (Real.pi * Real.sqrt (boxVol L))) *
        Real.sqrt (‖inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2) u‖ * ‖negLaplacian L 0 u‖) := by
  simpa only [fracLaplacianL2_two_eq_negLaplacian L u] using
    tsum_norm_coeff_le_of_isZeroMean (by norm_num : (0 : ℝ) ≤ 0 + 2)
      (by norm_num : (2 : ℝ) ≤ 0 + 2) hu

/-- Isotropic square-box specialization (`L = (L₀, L₀)`) of the 2D Agmon Fourier `ℓ¹` bound. -/
theorem tsum_norm_coeff_le_of_const_box {L₀ : ℝ} (hL₀ : 0 < L₀) {s : ℝ} (h0 : 0 ≤ s)
    (h2 : 2 ≤ s) {u : PeriodicBoxSobolev (fun _ : Fin 2 ↦ L₀) s} (hu : IsZeroMean u) :
    ∑' k : Fin 2 → ℤ, ‖u.coeff k‖ ≤
      (7 / Real.pi) *
        Real.sqrt (‖inclusion h0 u‖ * ‖fracLaplacianL2 (fun _ : Fin 2 ↦ L₀) 2 h2 u‖) := by
  have hmax : maxLen (fun _ : Fin 2 ↦ L₀) = L₀ := by
    have hmin := minFreq_eq_of_const (d := 2) hL₀ (by norm_num)
    rw [minFreq_def] at hmin
    have hpos : 0 < maxLen (fun _ : Fin 2 ↦ L₀) := maxLen_pos _ (by norm_num)
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpos.ne', hL₀.ne', h2pi] at hmin
    exact hmin.symm
  have hvol : boxVol (fun _ : Fin 2 ↦ L₀) = L₀ ^ 2 := by
    rw [boxVol_eq_prod (fun _ ↦ hL₀), Fin.prod_univ_two, sq]
  refine (tsum_norm_coeff_le_of_isZeroMean h0 h2 hu).trans_eq ?_
  rw [hmax, hvol, Real.sqrt_sq hL₀.le]
  field_simp [Real.pi_pos.ne', hL₀.ne']

/-- Isotropic square-box `negLaplacian L 0` specialization of the 2D Agmon Fourier `ℓ¹`
bound. -/
theorem tsum_norm_coeff_le_of_const_box_negLaplacian {L₀ : ℝ} (hL₀ : 0 < L₀)
    {u : PeriodicBoxSobolev (fun _ : Fin 2 ↦ L₀) (0 + 2)} (hu : IsZeroMean u) :
    ∑' k : Fin 2 → ℤ, ‖u.coeff k‖ ≤
      (7 / Real.pi) *
        Real.sqrt (‖inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2) u‖ *
          ‖negLaplacian (fun _ : Fin 2 ↦ L₀) 0 u‖) := by
  simpa only [fracLaplacianL2_two_eq_negLaplacian _ u] using
    tsum_norm_coeff_le_of_const_box hL₀ (by norm_num : (0 : ℝ) ≤ 0 + 2)
      (by norm_num : (2 : ℝ) ≤ 0 + 2) hu

end TwoDimL1AndAgmon

end PeriodicBox
