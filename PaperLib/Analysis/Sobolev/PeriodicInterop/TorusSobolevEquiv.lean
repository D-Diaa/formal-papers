module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.TorusSobolev.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic and Torus Sobolev Spaces: Cross-Stack Equivalences

This module establishes the interoperability bridge between the real-valued periodic Sobolev
Hilbert space `UnitAddTorus.PeriodicSobolev d L m` ($H^m(\mathbb{T}_L^d; \mathbb{R})$) and the
complex-valued torus Sobolev Hilbert space `UnitAddTorus.TorusSobolev d L m`
($H^m(\mathbb{T}_L^d; \mathbb{C})$), together with sharp real-order Japanese-bracket weight
comparisons, weighted $\ell^2(\mathbb{Z}^d)$ Fourier-series isometries, and compatibility of
monotone Sobolev scale inclusions.

## Main declarations

* `UnitAddTorus.PeriodicInterop.euclidFreqSq`,
  `UnitAddTorus.PeriodicInterop.japaneseBracketRatioLo`,
  `UnitAddTorus.PeriodicInterop.japaneseBracketRatioHi`,
  `UnitAddTorus.PeriodicInterop.norm_comparison_japaneseWeight`,
  `UnitAddTorus.PeriodicInterop.norm_comparison_japaneseWeight_unit`,
  `UnitAddTorus.PeriodicInterop.periodicFreqSq_rescaling_comparison`:
  explicit two-sided Japanese-bracket weight comparisons between `(1 + |k|^2)^s` and
  `(1 + |2π k / L|^2)^s` (including `(1 + 4π^2 |k|^2)^s` at `L = 1`) for all real orders `s`.
* `UnitAddTorus.PeriodicInterop.ofRealPeriodicL2`,
  `UnitAddTorus.PeriodicInterop.rePeriodicL2`,
  `UnitAddTorus.PeriodicInterop.imPeriodicL2`,
  `UnitAddTorus.PeriodicInterop.memPeriodicSobolev_iff_memTorusSobolev`,
  `UnitAddTorus.PeriodicInterop.memTorusSobolev_iff_memPeriodicSobolev_re_im`:
  real/complex $L^2$ decomposition and exact membership equivalences between
  `UnitAddTorus.MemPeriodicSobolev` and `UnitAddTorus.MemTorusSobolev`.
* `UnitAddTorus.PeriodicInterop.periodicSobolevToTorus`,
  `UnitAddTorus.PeriodicInterop.realTorusSobolevSubspace`,
  `UnitAddTorus.PeriodicInterop.periodicSobolevEquivRealTorusSubspace`,
  `UnitAddTorus.PeriodicInterop.periodicSobolevProdIsometryEquivTorus`,
  `UnitAddTorus.PeriodicInterop.periodicSobolevContinuousLinearEquivTorus`:
  real-subspace embedding and isometric/continuous `ℝ`-linear complexification equivalence
  `WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m) ≃L[ℝ] TorusSobolev d L m`.
* `UnitAddTorus.PeriodicInterop.torusSobolevToWeightedL2`,
  `UnitAddTorus.PeriodicInterop.fourierCoeff_weightedL2_isometry`,
  `UnitAddTorus.PeriodicInterop.periodicSobolevToWeightedL2`:
  weighted $\ell^2(\mathbb{Z}^d)$ Fourier-series isometric representations.
* `UnitAddTorus.PeriodicInterop.sobolevInclusion_continuous_bridge`,
  `UnitAddTorus.PeriodicInterop.exists_nontrivial_torusSobolevEquiv_witness`:
  compatibility of monotone Sobolev inclusions across the bridge and a non-degenerate witness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus.PeriodicInterop

/-! ### 1. Real-Order Japanese-Bracket Weight Comparisons -/

section JapaneseWeights

/-- Squared Euclidean wavevector norm `∑ i, (k i : ℝ) ^ 2` on `Fin d → ℤ`. -/
def euclidFreqSq {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (k i : ℝ) ^ 2

/-- Definitional unfolding of `euclidFreqSq`. -/
theorem euclidFreqSq_def {d : ℕ} (k : Fin d → ℤ) :
    euclidFreqSq k = ∑ i : Fin d, (k i : ℝ) ^ 2 := by rfl

/-- `euclidFreqSq k` is nonnegative. -/
theorem euclidFreqSq_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ euclidFreqSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `euclidFreqSq 0 = 0`. -/
@[simp]
theorem euclidFreqSq_zero {d : ℕ} : euclidFreqSq (0 : Fin d → ℤ) = 0 := by
  simp [euclidFreqSq_def]

/-- `euclidFreqSq` is even in the wavevector. -/
@[simp]
theorem euclidFreqSq_neg {d : ℕ} (k : Fin d → ℤ) : euclidFreqSq (-k) = euclidFreqSq k := by
  simp [euclidFreqSq_def]

/-- `1 ≤ 1 + euclidFreqSq k`. -/
theorem one_le_one_add_euclidFreqSq {d : ℕ} (k : Fin d → ℤ) : 1 ≤ 1 + euclidFreqSq k :=
  le_add_of_nonneg_right (euclidFreqSq_nonneg k)

/-- `0 < 1 + euclidFreqSq k`. -/
theorem one_add_euclidFreqSq_pos {d : ℕ} (k : Fin d → ℤ) : 0 < 1 + euclidFreqSq k :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_euclidFreqSq k)

/-- Exact scaling relation between `periodicFreqSq L k` and `euclidFreqSq k`. -/
theorem periodicFreqSq_eq_mul_euclidFreqSq {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    periodicFreqSq L k = (2 * Real.pi / L) ^ 2 * euclidFreqSq k := by
  rw [periodicFreqSq_def, euclidFreqSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Lower comparison constant `min ((min 1 c) ^ s) ((max 1 c) ^ s)` for rescaled Japanese
brackets `(1 + c x)^s` versus `(1 + x)^s` across all real exponents `s`. -/
def japaneseBracketRatioLo (c s : ℝ) : ℝ :=
  min ((min 1 c) ^ s) ((max 1 c) ^ s)

/-- Upper comparison constant `max ((min 1 c) ^ s) ((max 1 c) ^ s)` for rescaled Japanese
brackets `(1 + c x)^s` versus `(1 + x)^s` across all real exponents `s`. -/
def japaneseBracketRatioHi (c s : ℝ) : ℝ :=
  max ((min 1 c) ^ s) ((max 1 c) ^ s)

/-- Definitional unfolding of `japaneseBracketRatioLo`. -/
theorem japaneseBracketRatioLo_def (c s : ℝ) :
    japaneseBracketRatioLo c s = min ((min 1 c) ^ s) ((max 1 c) ^ s) := by rfl

/-- Definitional unfolding of `japaneseBracketRatioHi`. -/
theorem japaneseBracketRatioHi_def (c s : ℝ) :
    japaneseBracketRatioHi c s = max ((min 1 c) ^ s) ((max 1 c) ^ s) := by rfl

/-- `japaneseBracketRatioLo c s` is strictly positive whenever `0 < c`. -/
theorem japaneseBracketRatioLo_pos {c : ℝ} (hc : 0 < c) (s : ℝ) :
    0 < japaneseBracketRatioLo c s := by
  rw [japaneseBracketRatioLo_def]
  exact lt_min (Real.rpow_pos_of_pos (lt_min zero_lt_one hc) s)
    (Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) s)

/-- `japaneseBracketRatioHi c s` is strictly positive whenever `0 < c`. -/
theorem japaneseBracketRatioHi_pos {c : ℝ} (hc : 0 < c) (s : ℝ) :
    0 < japaneseBracketRatioHi c s := by
  rw [japaneseBracketRatioHi_def]
  exact lt_max_of_lt_left (Real.rpow_pos_of_pos (lt_min zero_lt_one hc) s)

/-- `japaneseBracketRatioLo c s ≤ japaneseBracketRatioHi c s`. -/
theorem japaneseBracketRatioLo_le_hi (c s : ℝ) :
    japaneseBracketRatioLo c s ≤ japaneseBracketRatioHi c s :=
  le_trans (min_le_left _ _) (le_max_left _ _)

/-- For `0 < c` and `0 ≤ x`, `(1 + c x)^s` is bounded on both sides by `(1 + x)^s` with explicit
constants `japaneseBracketRatioLo c s` and `japaneseBracketRatioHi c s`. -/
theorem rpow_one_add_mul_bounds {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (s : ℝ) :
    japaneseBracketRatioLo c s * (1 + x) ^ s ≤ (1 + c * x) ^ s ∧
      (1 + c * x) ^ s ≤ japaneseBracketRatioHi c s * (1 + x) ^ s := by
  have h1x : 0 < 1 + x := by linarith
  have h1cx : 0 < 1 + c * x := by positivity
  have hmin_pos : 0 < min 1 c := lt_min zero_lt_one hc
  have hmax_pos : 0 < max 1 c := lt_max_of_lt_left zero_lt_one
  have hlo_lin : min 1 c * (1 + x) ≤ 1 + c * x := by
    nlinarith [min_le_left (1 : ℝ) c, min_le_right (1 : ℝ) c]
  have hhi_lin : 1 + c * x ≤ max 1 c * (1 + x) := by
    nlinarith [le_max_left (1 : ℝ) c, le_max_right (1 : ℝ) c]
  rcases le_total 0 s with hs | hs
  · have hlo : (min 1 c) ^ s * (1 + x) ^ s ≤ (1 + c * x) ^ s := by
      rw [← Real.mul_rpow hmin_pos.le h1x.le]
      exact Real.rpow_le_rpow (mul_nonneg hmin_pos.le h1x.le) hlo_lin hs
    have hhi : (1 + c * x) ^ s ≤ (max 1 c) ^ s * (1 + x) ^ s := by
      rw [← Real.mul_rpow hmax_pos.le h1x.le]
      exact Real.rpow_le_rpow h1cx.le hhi_lin hs
    refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg h1x.le s)) hlo,
      le_trans hhi (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg h1x.le s))⟩
  · have hlo : (max 1 c) ^ s * (1 + x) ^ s ≤ (1 + c * x) ^ s := by
      rw [← Real.mul_rpow hmax_pos.le h1x.le]
      exact Real.rpow_le_rpow_of_nonpos h1cx hhi_lin hs
    have hhi : (1 + c * x) ^ s ≤ (min 1 c) ^ s * (1 + x) ^ s := by
      rw [← Real.mul_rpow hmin_pos.le h1x.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hmin_pos h1x) hlo_lin hs
    refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg h1x.le s)) hlo,
      le_trans hhi (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg h1x.le s))⟩

/-- **Japanese-bracket weight comparison** for all dimensions `d`, periods `L > 0`, and real
orders `s : ℝ`: compares `(1 + |2π k / L|^2)^s` against `(1 + |k|^2)^s` with explicit two-sided
constants `japaneseBracketRatioLo ((2π/L)^2) s` and `japaneseBracketRatioHi ((2π/L)^2) s`. -/
theorem norm_comparison_japaneseWeight {d : ℕ} {L s : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s * (1 + euclidFreqSq k) ^ s ≤
      (1 + periodicFreqSq L k) ^ s ∧
    (1 + periodicFreqSq L k) ^ s ≤
      japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s * (1 + euclidFreqSq k) ^ s := by
  have hc : 0 < (2 * Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)
  rw [periodicFreqSq_eq_mul_euclidFreqSq L k]
  exact rpow_one_add_mul_bounds hc (euclidFreqSq_nonneg k) s

/-- Specialized unit-torus (`L = 1`) Japanese-bracket comparison between `(1 + |k|^2)^s` and
`(1 + 4π^2 |k|^2)^s` for every real order `s : ℝ`. -/
theorem norm_comparison_japaneseWeight_unit {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    japaneseBracketRatioLo (4 * Real.pi ^ 2) s * (1 + euclidFreqSq k) ^ s ≤
      (1 + periodicFreqSq 1 k) ^ s ∧
    (1 + periodicFreqSq 1 k) ^ s ≤
      japaneseBracketRatioHi (4 * Real.pi ^ 2) s * (1 + euclidFreqSq k) ^ s := by
  have h4 : (2 * Real.pi / (1 : ℝ)) ^ 2 = 4 * Real.pi ^ 2 := by ring
  simpa only [h4] using norm_comparison_japaneseWeight (d := d) (L := 1) (s := s) zero_lt_one k

/-- Two-sided weight comparison under period rescaling between `L₁ > 0` and `L₂ > 0` for every real
order `s : ℝ`. -/
theorem periodicFreqSq_rescaling_comparison {d : ℕ} {L₁ L₂ s : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k : Fin d → ℤ) :
    japaneseBracketRatioLo ((L₁ / L₂) ^ 2) s * (1 + periodicFreqSq L₁ k) ^ s ≤
      (1 + periodicFreqSq L₂ k) ^ s ∧
    (1 + periodicFreqSq L₂ k) ^ s ≤
      japaneseBracketRatioHi ((L₁ / L₂) ^ 2) s * (1 + periodicFreqSq L₁ k) ^ s := by
  have hc : 0 < (L₁ / L₂) ^ 2 := sq_pos_of_pos (div_pos hL₁ hL₂)
  have hfreq : periodicFreqSq L₂ k = (L₁ / L₂) ^ 2 * periodicFreqSq L₁ k := by
    rw [periodicFreqSq_eq_mul_euclidFreqSq L₂ k, periodicFreqSq_eq_mul_euclidFreqSq L₁ k]
    field_simp [hL₁.ne', hL₂.ne']
  rw [hfreq]
  exact rpow_one_add_mul_bounds hc (periodicFreqSq_nonneg L₁ k) s

/-- Equivalence of weighted summability for `(1 + |2π k / L|^2)^s` versus `(1 + |k|^2)^s` on any
nonnegative sequence. -/
theorem summable_periodicFreqSq_rpow_iff_euclidFreqSq_rpow {d : ℕ} {L s : ℝ} (hL : 0 < L)
    {a : (Fin d → ℤ) → ℝ} (ha : ∀ k, 0 ≤ a k) :
    Summable (fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ s * a k) ↔
      Summable (fun k : Fin d → ℤ ↦ (1 + euclidFreqSq k) ^ s * a k) := by
  have hc : 0 < (2 * Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hL)
  have hlo_pos : 0 < japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s :=
    japaneseBracketRatioLo_pos hc s
  constructor
  · intro hsum
    have hmul : Summable fun k ↦
        (japaneseBracketRatioLo ((2 * Real.pi / L) ^ 2) s)⁻¹ *
          ((1 + periodicFreqSq L k) ^ s * a k) :=
      hsum.mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg
      (one_add_euclidFreqSq_pos k).le s) (ha k)) (fun k ↦ ?_) hmul
    have hle := (norm_comparison_japaneseWeight (s := s) hL k).1
    have hstep := mul_le_mul_of_nonneg_right hle (ha k)
    have hstep' := mul_le_mul_of_nonneg_left hstep (inv_pos.2 hlo_pos).le
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hlo_pos.ne', one_mul] at hstep'
    simpa only [mul_assoc] using hstep'
  · intro hsum
    have hmul : Summable fun k ↦
        japaneseBracketRatioHi ((2 * Real.pi / L) ^ 2) s *
          ((1 + euclidFreqSq k) ^ s * a k) :=
      hsum.mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg
      (by linarith [periodicFreqSq_nonneg L k]) s) (ha k)) (fun k ↦ ?_) hmul
    have hle := (norm_comparison_japaneseWeight (s := s) hL k).2
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle (ha k)

end JapaneseWeights

/-! ### 2. Real/Complex $L^2$ Decomposition and Exact Membership Equivalence -/

section RealComplexDecomposition

/-- Canonical real-to-complex embedding on `L²(periodicBoxMeasure d L)`. -/
def ofRealPeriodicL2 (d : ℕ) (L : ℝ) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] Lp ℂ 2 (periodicBoxMeasure d L) :=
  Complex.ofRealCLM.compLpL 2 (periodicBoxMeasure d L)

/-- Real-part projection on `L²(periodicBoxMeasure d L)`. -/
def rePeriodicL2 (d : ℕ) (L : ℝ) :
    Lp ℂ 2 (periodicBoxMeasure d L) →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  Complex.reCLM.compLpL 2 (periodicBoxMeasure d L)

/-- Imaginary-part projection on `L²(periodicBoxMeasure d L)`. -/
def imPeriodicL2 (d : ℕ) (L : ℝ) :
    Lp ℂ 2 (periodicBoxMeasure d L) →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  Complex.imCLM.compLpL 2 (periodicBoxMeasure d L)

/-- Definitional unfolding of `ofRealPeriodicL2`. -/
theorem ofRealPeriodicL2_def (d : ℕ) (L : ℝ) :
    ofRealPeriodicL2 d L = Complex.ofRealCLM.compLpL 2 (periodicBoxMeasure d L) := by rfl

/-- Definitional unfolding of `rePeriodicL2`. -/
theorem rePeriodicL2_def (d : ℕ) (L : ℝ) :
    rePeriodicL2 d L = Complex.reCLM.compLpL 2 (periodicBoxMeasure d L) := by rfl

/-- Definitional unfolding of `imPeriodicL2`. -/
theorem imPeriodicL2_def (d : ℕ) (L : ℝ) :
    imPeriodicL2 d L = Complex.imCLM.compLpL 2 (periodicBoxMeasure d L) := by rfl

/-- Pointwise a.e. action of `ofRealPeriodicL2`. -/
theorem coeFn_ofRealPeriodicL2 {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    (ofRealPeriodicL2 d L u : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

/-- Pointwise a.e. action of `rePeriodicL2`. -/
theorem coeFn_rePeriodicL2 {d : ℕ} {L : ℝ} (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    (rePeriodicL2 d L u : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ (u x).re :=
  Complex.reCLM.coeFn_compLpL u

/-- Pointwise a.e. action of `imPeriodicL2`. -/
theorem coeFn_imPeriodicL2 {d : ℕ} {L : ℝ} (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    (imPeriodicL2 d L u : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ (u x).im :=
  Complex.imCLM.coeFn_compLpL u

/-- Left inverse identity `rePeriodicL2 (ofRealPeriodicL2 u) = u`. -/
@[simp]
theorem rePeriodicL2_ofRealPeriodicL2 {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    rePeriodicL2 d L (ofRealPeriodicL2 d L u) = u := by
  ext1
  filter_upwards [coeFn_rePeriodicL2 (ofRealPeriodicL2 d L u), coeFn_ofRealPeriodicL2 u]
    with x hx1 hx2
  rw [hx1, hx2, Complex.ofReal_re]

/-- Imaginary part of a real-embedded function vanishes. -/
@[simp]
theorem imPeriodicL2_ofRealPeriodicL2 {d : ℕ} {L : ℝ} (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    imPeriodicL2 d L (ofRealPeriodicL2 d L u) = 0 := by
  ext1
  filter_upwards [coeFn_imPeriodicL2 (ofRealPeriodicL2 d L u), coeFn_ofRealPeriodicL2 u,
    Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with x hx1 hx2 hx0
  rw [hx1, hx2, hx0, Complex.ofReal_im, Pi.zero_apply]

/-- Real part of `I • ofRealPeriodicL2 u` vanishes. -/
@[simp]
theorem rePeriodicL2_I_smul_ofRealPeriodicL2 {d : ℕ} {L : ℝ}
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    rePeriodicL2 d L (Complex.I • ofRealPeriodicL2 d L u) = 0 := by
  ext1
  filter_upwards [coeFn_rePeriodicL2 (Complex.I • ofRealPeriodicL2 d L u),
    Lp.coeFn_smul Complex.I (ofRealPeriodicL2 d L u), coeFn_ofRealPeriodicL2 u,
    Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with x hx1 hx2 hx3 hx0
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx0, Pi.zero_apply]
  simp

/-- Imaginary part of `I • ofRealPeriodicL2 u` recovers `u`. -/
@[simp]
theorem imPeriodicL2_I_smul_ofRealPeriodicL2 {d : ℕ} {L : ℝ}
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    imPeriodicL2 d L (Complex.I • ofRealPeriodicL2 d L u) = u := by
  ext1
  filter_upwards [coeFn_imPeriodicL2 (Complex.I • ofRealPeriodicL2 d L u),
    Lp.coeFn_smul Complex.I (ofRealPeriodicL2 d L u), coeFn_ofRealPeriodicL2 u] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
  simp

/-- Complex $L^2$ Cartesian decomposition `u = ofReal (re u) + I • ofReal (im u)`. -/
theorem ofRealPeriodicL2_re_add_I_im {d : ℕ} {L : ℝ} (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    ofRealPeriodicL2 d L (rePeriodicL2 d L u) +
      Complex.I • ofRealPeriodicL2 d L (imPeriodicL2 d L u) = u := by
  ext1
  filter_upwards [Lp.coeFn_add (ofRealPeriodicL2 d L (rePeriodicL2 d L u))
      (Complex.I • ofRealPeriodicL2 d L (imPeriodicL2 d L u)),
    coeFn_ofRealPeriodicL2 (rePeriodicL2 d L u),
    Lp.coeFn_smul Complex.I (ofRealPeriodicL2 d L (imPeriodicL2 d L u)),
    coeFn_ofRealPeriodicL2 (imPeriodicL2 d L u),
    coeFn_rePeriodicL2 u, coeFn_imPeriodicL2 u] with x hadd hre1 hsmul him1 hre2 him2
  rw [hadd, Pi.add_apply, hre1, hsmul, Pi.smul_apply, smul_eq_mul, him1, hre2, him2]
  simpa [mul_comm] using Complex.re_add_im (u x)

private theorem integrable_mFourier_mul_ofReal {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x * (u x : ℂ)) := by
  have hu2 : MemLp (u : UnitAddTorus (Fin d) → ℝ) 2 volume := by
    have h := Lp.memLp (periodicL2ToVolCLE d hL u)
    exact h.ae_eq (coeFn_periodicL2ToVolCLE hL u)
  have hu1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ (u x : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp (hu2.integrable one_le_two))
  have hcont : Continuous (fun x : UnitAddTorus (Fin d) ↦ mFourier (-k) x) :=
    (mFourier (-k)).continuous
  refine hu1.bdd_mul (c := 1) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦
      (ContinuousMap.norm_coe_le_norm (mFourier (-k)) x).trans_eq mFourier_norm)

/-- Exact complex Fourier coefficient of a real-embedded $L^2$ function: its real and imaginary
parts are `torusCosCoeff` and `torusSinCoeff`. -/
theorem mFourierCoeff_ofRealPeriodicL2 {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (ofRealPeriodicL2 d L u : UnitAddTorus (Fin d) → ℂ) k =
      ⟨torusCosCoeff u k, torusSinCoeff u k⟩ := by
  have hae : (ofRealPeriodicL2 d L u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (u x : ℂ) :=
    (ae_periodicBoxMeasure_iff hL).1 (coeFn_ofRealPeriodicL2 u)
  rw [mFourierCoeff_congr_ae hae k, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint := integrable_mFourier_mul_ofReal hL u k
  apply Complex.ext
  · change (∫ x : UnitAddTorus (Fin d), mFourier (-k) x * (u x : ℂ)).re = torusCosCoeff u k
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    rw [torusCosCoeff_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.mul_re, smul_eq_mul]
  · change (∫ x : UnitAddTorus (Fin d), mFourier (-k) x * (u x : ℂ)).im = torusSinCoeff u k
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    rw [torusSinCoeff_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.mul_im, smul_eq_mul]

/-- Squared modulus of the complex Fourier coefficient of a real-embedded $L^2$ function equals
`torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2`. -/
theorem norm_sq_mFourierCoeff_ofRealPeriodicL2 {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    ‖mFourierCoeff (ofRealPeriodicL2 d L u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 =
      torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2 := by
  rw [mFourierCoeff_ofRealPeriodicL2 hL u k, Complex.sq_norm, Complex.normSq_mk]
  ring

/-- Hermitian symmetry of the complex Fourier coefficients of a real-embedded $L^2$ function. -/
theorem mFourierCoeff_ofRealPeriodicL2_neg {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (ofRealPeriodicL2 d L u : UnitAddTorus (Fin d) → ℂ) (-k) =
      star (mFourierCoeff (ofRealPeriodicL2 d L u : UnitAddTorus (Fin d) → ℂ) k) := by
  rw [mFourierCoeff_ofRealPeriodicL2 hL u (-k), mFourierCoeff_ofRealPeriodicL2 hL u k,
    torusCosCoeff_neg, torusSinCoeff_neg]
  apply Complex.ext <;> simp

/-- Real/imaginary splitting of complex Fourier coefficients of `u : Lp ℂ 2`. -/
theorem mFourierCoeff_eq_re_add_I_im {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k =
      ⟨torusCosCoeff (rePeriodicL2 d L u) k, torusSinCoeff (rePeriodicL2 d L u) k⟩ +
        Complex.I * ⟨torusCosCoeff (imPeriodicL2 d L u) k,
          torusSinCoeff (imPeriodicL2 d L u) k⟩ := by
  have hsplit : u = ofRealPeriodicL2 d L (rePeriodicL2 d L u) +
      Complex.I • ofRealPeriodicL2 d L (imPeriodicL2 d L u) :=
    (ofRealPeriodicL2_re_add_I_im u).symm
  conv_lhs => rw [hsplit]
  have h1 := mFourierCoeff_add_periodic hL (ofRealPeriodicL2 d L (rePeriodicL2 d L u))
    (Complex.I • ofRealPeriodicL2 d L (imPeriodicL2 d L u)) k
  have h2 := mFourierCoeff_smul_periodic hL Complex.I
    (ofRealPeriodicL2 d L (imPeriodicL2 d L u)) k
  rw [h1, h2, mFourierCoeff_ofRealPeriodicL2 hL (rePeriodicL2 d L u) k,
    mFourierCoeff_ofRealPeriodicL2 hL (imPeriodicL2 d L u) k]

/-- Symmetrized parallelogram identity pairing `k` and `-k` for complex Fourier coefficients:
the cross term between real and imaginary parts is odd in `k` and cancels upon symmetrization. -/
theorem norm_sq_mFourierCoeff_add_neg {d : ℕ} {L : ℝ} (hL : 0 < L)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 +
      ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) (-k)‖ ^ 2 =
      2 * ((torusCosCoeff (rePeriodicL2 d L u) k ^ 2 +
            torusSinCoeff (rePeriodicL2 d L u) k ^ 2) +
           (torusCosCoeff (imPeriodicL2 d L u) k ^ 2 +
            torusSinCoeff (imPeriodicL2 d L u) k ^ 2)) := by
  rw [mFourierCoeff_eq_re_add_I_im hL u k, mFourierCoeff_eq_re_add_I_im hL u (-k),
    torusCosCoeff_neg, torusSinCoeff_neg, torusCosCoeff_neg, torusSinCoeff_neg,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im]
  ring

/-- **Exact membership equivalence** between `UnitAddTorus.MemPeriodicSobolev` and
`UnitAddTorus.MemTorusSobolev` on real-valued functions embedded into `Lp ℂ 2`. -/
theorem memPeriodicSobolev_iff_memTorusSobolev {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ)
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemPeriodicSobolev L m u ↔ MemTorusSobolev L m (ofRealPeriodicL2 d L u) := by
  rw [memPeriodicSobolev_iff, memTorusSobolev_iff]
  refine summable_congr fun k ↦ ?_
  rw [norm_sq_mFourierCoeff_ofRealPeriodicL2 hL u k]

/-- A complex-valued `u : Lp ℂ 2 (periodicBoxMeasure d L)` belongs to `MemTorusSobolev L m` if
and only if both its real and imaginary parts belong to `MemPeriodicSobolev L m`. -/
theorem memTorusSobolev_iff_memPeriodicSobolev_re_im {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ)
    (u : Lp ℂ 2 (periodicBoxMeasure d L)) :
    MemTorusSobolev L m u ↔
      MemPeriodicSobolev L m (rePeriodicL2 d L u) ∧
      MemPeriodicSobolev L m (imPeriodicL2 d L u) := by
  rw [memTorusSobolev_iff, memPeriodicSobolev_iff, memPeriodicSobolev_iff]
  set f : (Fin d → ℤ) → ℝ :=
    fun k ↦ (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2
  set g : (Fin d → ℤ) → ℝ :=
    fun k ↦ (1 + periodicFreqSq L k) ^ m *
      (torusCosCoeff (rePeriodicL2 d L u) k ^ 2 + torusSinCoeff (rePeriodicL2 d L u) k ^ 2)
  set h : (Fin d → ℤ) → ℝ :=
    fun k ↦ (1 + periodicFreqSq L k) ^ m *
      (torusCosCoeff (imPeriodicL2 d L u) k ^ 2 + torusSinCoeff (imPeriodicL2 d L u) k ^ 2)
  have hsymm : ∀ k, f k + f (-k) = 2 * (g k + h k) := fun k ↦ by
    simp only [f, g, h, periodicFreqSq_neg]
    rw [← mul_add, norm_sq_mFourierCoeff_add_neg hL u k]
    ring
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦
    mul_nonneg (pow_nonneg (by linarith [periodicFreqSq_nonneg L k]) m) (sq_nonneg _)
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦
    mul_nonneg (pow_nonneg (by linarith [periodicFreqSq_nonneg L k]) m) (by positivity)
  have hh_nonneg : ∀ k, 0 ≤ h k := fun k ↦
    mul_nonneg (pow_nonneg (by linarith [periodicFreqSq_nonneg L k]) m) (by positivity)
  constructor
  · intro hf
    have hf_neg : Summable (fun k ↦ f (-k)) :=
      hf.comp_injective neg_injective
    have h2 : Summable (fun k ↦ 2 * (g k + h k)) :=
      (hf.add hf_neg).congr fun k ↦ hsymm k
    have hgh : Summable (fun k ↦ g k + h k) := by
      simpa using h2.mul_left (2⁻¹ : ℝ)
    exact ⟨Summable.of_nonneg_of_le hg_nonneg (fun k ↦ le_add_of_nonneg_right (hh_nonneg k)) hgh,
      Summable.of_nonneg_of_le hh_nonneg (fun k ↦ le_add_of_nonneg_left (hg_nonneg k)) hgh⟩
  · rintro ⟨hg, hh⟩
    have h2 : Summable (fun k ↦ 2 * (g k + h k)) := (hg.add hh).mul_left 2
    have hsum_symm : Summable (fun k ↦ f k + f (-k)) := h2.congr fun k ↦ (hsymm k).symm
    exact Summable.of_nonneg_of_le hf_nonneg (fun k ↦ le_add_of_nonneg_right (hf_nonneg (-k)))
      hsum_symm

/-- Exact Pythagorean Sobolev energy identity relating `f` and its real and imaginary parts. -/
theorem tsum_torusSobolev_eq_re_add_im {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ)
    {u : Lp ℂ 2 (periodicBoxMeasure d L)} (hu : MemTorusSobolev L m u) :
    ∑' k : Fin d → ℤ,
        (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 =
      (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff (rePeriodicL2 d L u) k ^ 2 + torusSinCoeff (rePeriodicL2 d L u) k ^ 2)) +
      (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff (imPeriodicL2 d L u) k ^ 2 + torusSinCoeff (imPeriodicL2 d L u) k ^ 2)) := by
  have hre_im := (memTorusSobolev_iff_memPeriodicSobolev_re_im hL m u).1 hu
  have hf : Summable (fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) :=
    (memTorusSobolev_iff L m u).1 hu
  have hg : Summable (fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff (rePeriodicL2 d L u) k ^ 2 + torusSinCoeff (rePeriodicL2 d L u) k ^ 2)) :=
    (memPeriodicSobolev_iff L m _).1 hre_im.1
  have hh : Summable (fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff (imPeriodicL2 d L u) k ^ 2 + torusSinCoeff (imPeriodicL2 d L u) k ^ 2)) :=
    (memPeriodicSobolev_iff L m _).1 hre_im.2
  have hf_neg : Summable (fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L (-k)) ^ m *
        ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) (-k)‖ ^ 2) :=
    hf.comp_injective neg_injective
  have htsum_neg :
      (∑' k : Fin d → ℤ, (1 + periodicFreqSq L (-k)) ^ m *
        ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) (-k)‖ ^ 2) =
      ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
        ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 :=
    Equiv.tsum_eq (Equiv.neg (Fin d → ℤ))
      (fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m *
        ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2)
  have hsum2 :
      (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
        ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) +
      (∑' k : Fin d → ℤ, (1 + periodicFreqSq L (-k)) ^ m *
        ‖mFourierCoeff (u : UnitAddTorus (Fin d) → ℂ) (-k)‖ ^ 2) =
      2 * ((∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff (rePeriodicL2 d L u) k ^ 2 + torusSinCoeff (rePeriodicL2 d L u) k ^ 2)) +
        (∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff (imPeriodicL2 d L u) k ^ 2 +
            torusSinCoeff (imPeriodicL2 d L u) k ^ 2))) := by
    rw [← hf.tsum_add hf_neg, ← hg.tsum_add hh, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [periodicFreqSq_neg, ← mul_add, norm_sq_mFourierCoeff_add_neg hL u k]
    ring
  linarith

end RealComplexDecomposition

/-! ### 3. Isometric and Continuous Linear Equivalences (`PeriodicSobolev` ↔ `TorusSobolev`) -/

section IsometricEquivs

/-- Isometric `ℝ`-linear embedding of the real periodic Sobolev space `PeriodicSobolev d L m`
into the complex torus Sobolev space `TorusSobolev d L m`. -/
def periodicSobolevToTorus (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    PeriodicSobolev d L m →ₗᵢ[ℝ] TorusSobolev d L m where
  toFun u := ⟨ofRealPeriodicL2 d L u.val,
    (memPeriodicSobolev_iff_memTorusSobolev hL.out m u.val).1 u.mem⟩
  map_add' u v := by
    ext1
    change ofRealPeriodicL2 d L (u.val + v.val) =
      ofRealPeriodicL2 d L u.val + ofRealPeriodicL2 d L v.val
    exact map_add (ofRealPeriodicL2 d L) u.val v.val
  map_smul' c u := by
    ext1
    change ofRealPeriodicL2 d L (c • u.val) =
      ((c : ℂ) • ofRealPeriodicL2 d L u.val)
    rw [map_smul, Complex.coe_smul]
    rfl
  norm_map' u := by
    change ‖(⟨ofRealPeriodicL2 d L u.val,
      (memPeriodicSobolev_iff_memTorusSobolev hL.out m u.val).1 u.mem⟩ :
      TorusSobolev d L m)‖ = ‖u‖
    have hsq : ‖(⟨ofRealPeriodicL2 d L u.val,
        (memPeriodicSobolev_iff_memTorusSobolev hL.out m u.val).1 u.mem⟩ :
        TorusSobolev d L m)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [TorusSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum]
      congr 1
      refine tsum_congr fun k ↦ ?_
      rw [norm_sq_mFourierCoeff_ofRealPeriodicL2 hL.out u.val k]
    nlinarith [norm_nonneg (⟨ofRealPeriodicL2 d L u.val,
        (memPeriodicSobolev_iff_memTorusSobolev hL.out m u.val).1 u.mem⟩ :
        TorusSobolev d L m), norm_nonneg u]

/-- Underlying $L^2$ function of `periodicSobolevToTorus`. -/
@[simp]
theorem val_periodicSobolevToTorus {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    (periodicSobolevToTorus d L m u).val = ofRealPeriodicL2 d L u.val := by rfl

/-- Complex Fourier coefficients of `periodicSobolevToTorus u`. -/
theorem mFourierCoeff_periodicSobolevToTorus {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    mFourierCoeff (periodicSobolevToTorus d L m u).val k =
      ⟨torusCosCoeff u.val k, torusSinCoeff u.val k⟩ :=
  mFourierCoeff_ofRealPeriodicL2 hL.out u.val k

/-- Real-part continuous `ℝ`-linear projection `TorusSobolev d L m →L[ℝ] PeriodicSobolev d L m`. -/
def torusSobolevRe (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    TorusSobolev d L m →L[ℝ] PeriodicSobolev d L m :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨rePeriodicL2 d L u.val,
        ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).1⟩
      map_add' := fun u v ↦ by
        ext1
        exact map_add (rePeriodicL2 d L) u.val v.val
      map_smul' := fun c u ↦ by
        ext1
        change rePeriodicL2 d L ((c : ℂ) • u.val) = c • rePeriodicL2 d L u.val
        rw [Complex.coe_smul, map_smul] }
    1 (fun u ↦ by
      change ‖(⟨rePeriodicL2 d L u.val,
        ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).1⟩ :
        PeriodicSobolev d L m)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖(⟨rePeriodicL2 d L u.val,
          ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).1⟩ :
          PeriodicSobolev d L m)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum, TorusSobolev.norm_sq_eq_tsum,
          tsum_torusSobolev_eq_re_add_im hL.out m u.mem]
        have him_nonneg : 0 ≤ ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff (imPeriodicL2 d L u.val) k ^ 2 +
              torusSinCoeff (imPeriodicL2 d L u.val) k ^ 2) :=
          tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (by linarith [periodicFreqSq_nonneg L k]) m)
            (by positivity)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right him_nonneg)
          (pow_nonneg hL.out.le d)
      nlinarith [norm_nonneg (⟨rePeriodicL2 d L u.val,
          ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).1⟩ :
          PeriodicSobolev d L m), norm_nonneg u])

/-- Imaginary-part continuous `ℝ`-linear projection
`TorusSobolev d L m →L[ℝ] PeriodicSobolev d L m`. -/
def torusSobolevIm (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    TorusSobolev d L m →L[ℝ] PeriodicSobolev d L m :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨imPeriodicL2 d L u.val,
        ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).2⟩
      map_add' := fun u v ↦ by
        ext1
        exact map_add (imPeriodicL2 d L) u.val v.val
      map_smul' := fun c u ↦ by
        ext1
        change imPeriodicL2 d L ((c : ℂ) • u.val) = c • imPeriodicL2 d L u.val
        rw [Complex.coe_smul, map_smul] }
    1 (fun u ↦ by
      change ‖(⟨imPeriodicL2 d L u.val,
        ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).2⟩ :
        PeriodicSobolev d L m)‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖(⟨imPeriodicL2 d L u.val,
          ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).2⟩ :
          PeriodicSobolev d L m)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum, TorusSobolev.norm_sq_eq_tsum,
          tsum_torusSobolev_eq_re_add_im hL.out m u.mem]
        have hre_nonneg : 0 ≤ ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff (rePeriodicL2 d L u.val) k ^ 2 +
              torusSinCoeff (rePeriodicL2 d L u.val) k ^ 2) :=
          tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (by linarith [periodicFreqSq_nonneg L k]) m)
            (by positivity)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hre_nonneg)
          (pow_nonneg hL.out.le d)
      nlinarith [norm_nonneg (⟨imPeriodicL2 d L u.val,
          ((memTorusSobolev_iff_memPeriodicSobolev_re_im hL.out m u.val).1 u.mem).2⟩ :
          PeriodicSobolev d L m), norm_nonneg u])

/-- Underlying $L^2$ function of `torusSobolevRe u`. -/
@[simp]
theorem val_torusSobolevRe {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : TorusSobolev d L m) :
    (torusSobolevRe d L m u).val = rePeriodicL2 d L u.val := by rfl

/-- Underlying $L^2$ function of `torusSobolevIm u`. -/
@[simp]
theorem val_torusSobolevIm {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (u : TorusSobolev d L m) :
    (torusSobolevIm d L m u).val = imPeriodicL2 d L u.val := by rfl

/-- Pythagorean squared norm identity `‖u‖² = ‖Re u‖² + ‖Im u‖²` on `TorusSobolev d L m`. -/
theorem norm_sq_torusSobolev_eq_re_add_im {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m) :
    ‖u‖ ^ 2 = ‖torusSobolevRe d L m u‖ ^ 2 + ‖torusSobolevIm d L m u‖ ^ 2 := by
  rw [TorusSobolev.norm_sq_eq_tsum, PeriodicSobolev.norm_sq_eq_tsum,
    PeriodicSobolev.norm_sq_eq_tsum, val_torusSobolevRe, val_torusSobolevIm,
    tsum_torusSobolev_eq_re_add_im hL.out m u.mem, mul_add]

/-- The real-valued `ℝ`-subspace of `TorusSobolev d L m` consisting of functions with vanishing
imaginary part. -/
def realTorusSobolevSubspace (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    Submodule ℝ (TorusSobolev d L m) :=
  LinearMap.ker (torusSobolevIm d L m).toLinearMap

/-- Membership characterization of `realTorusSobolevSubspace` via `imPeriodicL2`. -/
theorem mem_realTorusSobolevSubspace_iff {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m) :
    u ∈ realTorusSobolevSubspace d L m ↔ imPeriodicL2 d L u.val = 0 := by
  simp [realTorusSobolevSubspace, PeriodicSobolev.ext_iff]

/-- Fourier characterization of `realTorusSobolevSubspace`: a complex torus Sobolev function is
real-valued iff its Fourier coefficients are Hermitian-symmetric (`c(-k) = conj (c k)`). -/
theorem mem_realTorusSobolevSubspace_iff_hermitian {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m) :
    u ∈ realTorusSobolevSubspace d L m ↔
      ∀ k : Fin d → ℤ, mFourierCoeff u.val (-k) = star (mFourierCoeff u.val k) := by
  rw [mem_realTorusSobolevSubspace_iff]
  constructor
  · intro him k
    have hu : u.val = ofRealPeriodicL2 d L (rePeriodicL2 d L u.val) := by
      have h := ofRealPeriodicL2_re_add_I_im u.val
      rw [him, map_zero, smul_zero, add_zero] at h
      exact h.symm
    rw [hu]
    exact mFourierCoeff_ofRealPeriodicL2_neg hL.out (rePeriodicL2 d L u.val) k
  · intro hherm
    apply eq_of_torusCoeff_eq_periodic hL.out
    · intro k
      have hk := hherm k
      rw [mFourierCoeff_eq_re_add_I_im hL.out u.val (-k),
        mFourierCoeff_eq_re_add_I_im hL.out u.val k,
        torusCosCoeff_neg, torusSinCoeff_neg, torusCosCoeff_neg, torusSinCoeff_neg] at hk
      have him_eq := congr_arg Complex.im hk
      simp only [Complex.add_im, Complex.I_mul_im, Complex.star_def, Complex.conj_im] at him_eq
      rw [torusCosCoeff_zero_periodic hL.out k]
      linarith
    · intro k
      have hk := hherm k
      rw [mFourierCoeff_eq_re_add_I_im hL.out u.val (-k),
        mFourierCoeff_eq_re_add_I_im hL.out u.val k,
        torusCosCoeff_neg, torusSinCoeff_neg, torusCosCoeff_neg, torusSinCoeff_neg] at hk
      have hre_eq := congr_arg Complex.re hk
      simp only [Complex.add_re, Complex.I_mul_re, Complex.star_def, Complex.conj_re] at hre_eq
      rw [torusSinCoeff_zero_periodic hL.out k]
      linarith

/-- Isometric `ℝ`-linear equivalence between `PeriodicSobolev d L m` and the real-valued subspace
`realTorusSobolevSubspace d L m` of `TorusSobolev d L m`. -/
def periodicSobolevEquivRealTorusSubspace (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicSobolev d L m ≃ₗᵢ[ℝ] realTorusSobolevSubspace d L m where
  toFun u := ⟨periodicSobolevToTorus d L m u, by
    rw [mem_realTorusSobolevSubspace_iff, val_periodicSobolevToTorus]
    exact imPeriodicL2_ofRealPeriodicL2 u.val⟩
  invFun u := torusSobolevRe d L m u.1
  left_inv u := by
    ext1
    exact rePeriodicL2_ofRealPeriodicL2 u.val
  right_inv u := by
    ext1
    ext1
    have him : imPeriodicL2 d L u.1.val = 0 := (mem_realTorusSobolevSubspace_iff u.1).1 u.2
    have h := ofRealPeriodicL2_re_add_I_im u.1.val
    rw [him, map_zero, smul_zero, add_zero] at h
    exact h
  map_add' u v := Subtype.ext (map_add (periodicSobolevToTorus d L m) u v)
  map_smul' c u := Subtype.ext (map_smul (periodicSobolevToTorus d L m) c u)
  norm_map' u := (periodicSobolevToTorus d L m).norm_map u

/-- Isometric `ℝ`-linear complexification equivalence between
`WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m)` and `TorusSobolev d L m`,
mapping `(u, v) ↦ u + i v`. -/
def periodicSobolevProdIsometryEquivTorus (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m) ≃ₗᵢ[ℝ] TorusSobolev d L m where
  toFun p :=
    periodicSobolevToTorus d L m (WithLp.ofLp p).1 +
      Complex.I • periodicSobolevToTorus d L m (WithLp.ofLp p).2
  invFun w := WithLp.toLp 2 (torusSobolevRe d L m w, torusSobolevIm d L m w)
  left_inv p := by
    rcases p with ⟨u, v⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · ext1
      change rePeriodicL2 d L
        (ofRealPeriodicL2 d L u.val + Complex.I • ofRealPeriodicL2 d L v.val) = u.val
      rw [map_add, rePeriodicL2_ofRealPeriodicL2, rePeriodicL2_I_smul_ofRealPeriodicL2, add_zero]
    · ext1
      change imPeriodicL2 d L
        (ofRealPeriodicL2 d L u.val + Complex.I • ofRealPeriodicL2 d L v.val) = v.val
      rw [map_add, imPeriodicL2_ofRealPeriodicL2, imPeriodicL2_I_smul_ofRealPeriodicL2, zero_add]
  right_inv w := by
    ext1
    exact ofRealPeriodicL2_re_add_I_im w.val
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add, smul_add]
    abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
    congr 1
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
  norm_map' p := by
    set w : TorusSobolev d L m :=
      periodicSobolevToTorus d L m (WithLp.ofLp p).1 +
        Complex.I • periodicSobolevToTorus d L m (WithLp.ofLp p).2
    change ‖w‖ = ‖p‖
    have hre : torusSobolevRe d L m w = (WithLp.ofLp p).1 := by
      ext1
      change rePeriodicL2 d L
        (ofRealPeriodicL2 d L (WithLp.ofLp p).1.val +
          Complex.I • ofRealPeriodicL2 d L (WithLp.ofLp p).2.val) = (WithLp.ofLp p).1.val
      rw [map_add, rePeriodicL2_ofRealPeriodicL2, rePeriodicL2_I_smul_ofRealPeriodicL2, add_zero]
    have him : torusSobolevIm d L m w = (WithLp.ofLp p).2 := by
      ext1
      change imPeriodicL2 d L
        (ofRealPeriodicL2 d L (WithLp.ofLp p).1.val +
          Complex.I • ofRealPeriodicL2 d L (WithLp.ofLp p).2.val) = (WithLp.ofLp p).2.val
      rw [map_add, imPeriodicL2_ofRealPeriodicL2, imPeriodicL2_I_smul_ofRealPeriodicL2, zero_add]
    have hsq : ‖w‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_torusSobolev_eq_re_add_im w, hre, him, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    nlinarith [norm_nonneg w, norm_nonneg p]

/-- **Continuous `ℝ`-linear equivalence** between the complexified real periodic Sobolev space
`WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m)` and the complex torus Sobolev space
`TorusSobolev d L m`. -/
def periodicSobolevContinuousLinearEquivTorus (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m) ≃L[ℝ] TorusSobolev d L m :=
  (periodicSobolevProdIsometryEquivTorus d L m).toContinuousLinearEquiv

/-- Explicit formula for `periodicSobolevContinuousLinearEquivTorus`. -/
theorem periodicSobolevContinuousLinearEquivTorus_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (p : WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m)) :
    periodicSobolevContinuousLinearEquivTorus d L m p =
      periodicSobolevToTorus d L m (WithLp.ofLp p).1 +
        Complex.I • periodicSobolevToTorus d L m (WithLp.ofLp p).2 := by rfl

/-- Explicit inverse formula for `periodicSobolevContinuousLinearEquivTorus`. -/
@[simp]
theorem periodicSobolevContinuousLinearEquivTorus_symm_apply {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {m : ℕ} (w : TorusSobolev d L m) :
    (periodicSobolevContinuousLinearEquivTorus d L m).symm w =
      WithLp.toLp 2 (torusSobolevRe d L m w, torusSobolevIm d L m w) := by rfl

/-- Exact norm preservation of `periodicSobolevContinuousLinearEquivTorus`. -/
@[simp]
theorem norm_periodicSobolevContinuousLinearEquivTorus {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (p : WithLp 2 (PeriodicSobolev d L m × PeriodicSobolev d L m)) :
    ‖periodicSobolevContinuousLinearEquivTorus d L m p‖ = ‖p‖ :=
  (periodicSobolevProdIsometryEquivTorus d L m).norm_map p

/-- Exact squared-norm identity `‖u + i v‖² = ‖u‖² + ‖v‖²` across the bridge. -/
theorem norm_sq_periodicSobolevContinuousLinearEquivTorus {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u v : PeriodicSobolev d L m) :
    ‖periodicSobolevContinuousLinearEquivTorus d L m (WithLp.toLp 2 (u, v))‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_periodicSobolevContinuousLinearEquivTorus, WithLp.prod_norm_sq_eq_of_L2]
  rfl

end IsometricEquivs

/-! ### 4. Weighted $\ell^2(\mathbb{Z}^d)$ Fourier-Series Isometric Representations -/

section WeightedL2Isometry

private theorem summable_inv_modeScale_mul_lp {d : ℕ} {L : ℝ} (hL : 0 < L) (m : ℕ)
    (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m * ‖((PeriodicSobolev.modeScale d L m k)⁻¹ : ℂ) * a k‖ ^ 2 := by
  have ha : Summable fun k : Fin d → ℤ ↦ ‖a k‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  refine (ha.mul_left (L ^ d)⁻¹).congr fun k ↦ ?_
  have hms_pos : 0 < PeriodicSobolev.modeScale d L m k := PeriodicSobolev.modeScale_pos hL m k
  have hms_sq : PeriodicSobolev.modeScale d L m k ^ 2 = L ^ d * (1 + periodicFreqSq L k) ^ m :=
    PeriodicSobolev.modeScale_sq hL.le m k
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hms_pos.le, mul_pow,
    inv_pow, hms_sq]
  have h1 : (1 + periodicFreqSq L k) ^ m ≠ 0 := (one_add_periodicFreqSq_pow_pos L m k).ne'
  field_simp [hLd_pos.ne', h1]

/-- Full `ℂ`-linear isometric equivalence between `TorusSobolev d L m` and the unweighted
sequence space `lp (fun _ : Fin d → ℤ ↦ ℂ) 2`, sending `u` to the weighted Fourier sequence
`k ↦ modeScale d L m k * mFourierCoeff u.val k`. -/
def torusSobolevToWeightedL2 (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    TorusSobolev d L m ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toLinearEquiv :=
    { toFun := TorusSobolev.toSeq
      invFun := fun a ↦ TorusSobolev.ofFourierCoeffs
        (fun k ↦ ((PeriodicSobolev.modeScale d L m k)⁻¹ : ℂ) * a k)
        (summable_inv_modeScale_mul_lp hL.out m a)
      map_add' := map_add TorusSobolev.toSeq
      map_smul' := map_smul TorusSobolev.toSeq
      left_inv := fun u ↦ by
        apply TorusSobolev.toSeq_injective
        ext k
        rw [TorusSobolev.toSeq_apply, TorusSobolev.mFourierCoeff_ofFourierCoeffs,
          TorusSobolev.toSeq_apply]
        have hms_ne : (PeriodicSobolev.modeScale d L m k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (PeriodicSobolev.modeScale_pos hL.out m k).ne'
        field_simp [hms_ne]
      right_inv := fun a ↦ by
        ext k
        rw [TorusSobolev.toSeq_apply, TorusSobolev.mFourierCoeff_ofFourierCoeffs]
        have hms_ne : (PeriodicSobolev.modeScale d L m k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (PeriodicSobolev.modeScale_pos hL.out m k).ne'
        field_simp [hms_ne] }
  norm_map' u := by
    change ‖TorusSobolev.toSeq u‖ = ‖u‖
    have hsq : ‖TorusSobolev.toSeq u‖ ^ 2 = ‖u‖ ^ 2 := by
      have hhas := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (TorusSobolev.toSeq u)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hhas
      have hhas' : HasSum (fun k : Fin d → ℤ ↦
          L ^ d * (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff u.val k‖ ^ 2)
          (‖TorusSobolev.toSeq u‖ ^ 2) := by
        refine hhas.congr_fun fun k ↦ ?_
        rw [TorusSobolev.toSeq_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (PeriodicSobolev.modeScale_nonneg d L m k), mul_pow,
          PeriodicSobolev.modeScale_sq hL.out.le m k]
      exact hhas'.unique (TorusSobolev.hasSum_norm_sq u)
    nlinarith [norm_nonneg (TorusSobolev.toSeq u), norm_nonneg u]

/-- Pointwise evaluation of `torusSobolevToWeightedL2`. -/
@[simp]
theorem torusSobolevToWeightedL2_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m) (k : Fin d → ℤ) :
    torusSobolevToWeightedL2 d L m u k =
      (PeriodicSobolev.modeScale d L m k : ℂ) * mFourierCoeff u.val k :=
  TorusSobolev.toSeq_apply u k

/-- Inverse Fourier coefficients of `torusSobolevToWeightedL2`. -/
@[simp]
theorem mFourierCoeff_torusSobolevToWeightedL2_symm {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (k : Fin d → ℤ) :
    mFourierCoeff ((torusSobolevToWeightedL2 d L m).symm a).val k =
      ((PeriodicSobolev.modeScale d L m k)⁻¹ : ℂ) * a k :=
  TorusSobolev.mFourierCoeff_ofFourierCoeffs _ _ k

/-- **Weighted `ℓ²(ℤ^d)` Fourier-series isometry** for `TorusSobolev d L m`. -/
theorem fourierCoeff_weightedL2_isometry {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : TorusSobolev d L m) :
    ‖torusSobolevToWeightedL2 d L m u‖ = ‖u‖ :=
  (torusSobolevToWeightedL2 d L m).norm_map u

private theorem memℓp_realWeightedCoeffs {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) :
    Memℓp (fun k : Fin d → ℤ ↦
      WithLp.toLp 2 (PeriodicSobolev.modeScale d L m k * torusCosCoeff u.val k,
        PeriodicSobolev.modeScale d L m k * torusSinCoeff u.val k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum := (PeriodicSobolev.hasSum_norm_sq u).summable
  refine hsum.congr fun k ↦ ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
    PeriodicSobolev.modeScale_sq hL.out.le m k]
  ring

/-- Isometric `ℝ`-linear embedding of `PeriodicSobolev d L m` into weighted `ℓ²(ℤ^d; ℝ²)`. -/
def periodicSobolevToWeightedL2 (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    PeriodicSobolev d L m →ₗᵢ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      (PeriodicSobolev.modeScale d L m k * torusCosCoeff u.val k,
        PeriodicSobolev.modeScale d L m k * torusSinCoeff u.val k),
    memℓp_realWeightedCoeffs u⟩
  map_add' u v := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change PeriodicSobolev.modeScale d L m k * torusCosCoeff (u + v).val k =
        PeriodicSobolev.modeScale d L m k * torusCosCoeff u.val k +
          PeriodicSobolev.modeScale d L m k * torusCosCoeff v.val k
      rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out, mul_add]
    · change PeriodicSobolev.modeScale d L m k * torusSinCoeff (u + v).val k =
        PeriodicSobolev.modeScale d L m k * torusSinCoeff u.val k +
          PeriodicSobolev.modeScale d L m k * torusSinCoeff v.val k
      rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out, mul_add]
  map_smul' c u := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change PeriodicSobolev.modeScale d L m k * torusCosCoeff (c • u).val k =
        c * (PeriodicSobolev.modeScale d L m k * torusCosCoeff u.val k)
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out]
      ring
    · change PeriodicSobolev.modeScale d L m k * torusSinCoeff (c • u).val k =
        c * (PeriodicSobolev.modeScale d L m k * torusSinCoeff u.val k)
      rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out]
      ring
  norm_map' u := by
    let seq : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (ℝ × ℝ)) 2 :=
      ⟨fun k ↦ WithLp.toLp 2
          (PeriodicSobolev.modeScale d L m k * torusCosCoeff u.val k,
            PeriodicSobolev.modeScale d L m k * torusSinCoeff u.val k),
        memℓp_realWeightedCoeffs u⟩
    change ‖seq‖ = ‖u‖
    have hsq : ‖seq‖ ^ 2 = ‖u‖ ^ 2 := by
      have hhas := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) seq
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hhas
      have hhas' : HasSum (fun k : Fin d → ℤ ↦
          L ^ d * (1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) (‖seq‖ ^ 2) := by
        refine hhas.congr_fun fun k ↦ ?_
        symm
        change ‖WithLp.toLp 2
            (PeriodicSobolev.modeScale d L m k * torusCosCoeff u.val k,
              PeriodicSobolev.modeScale d L m k * torusSinCoeff u.val k)‖ ^ 2 = _
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
          PeriodicSobolev.modeScale_sq hL.out.le m k]
        ring
      exact hhas'.unique (PeriodicSobolev.hasSum_norm_sq u)
    nlinarith [norm_nonneg seq, norm_nonneg u]

/-- Pointwise evaluation of `periodicSobolevToWeightedL2`. -/
@[simp]
theorem periodicSobolevToWeightedL2_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ}
    (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    periodicSobolevToWeightedL2 d L m u k =
      WithLp.toLp 2 (PeriodicSobolev.modeScale d L m k * torusCosCoeff u.val k,
        PeriodicSobolev.modeScale d L m k * torusSinCoeff u.val k) := by rfl

end WeightedL2Isometry

/-! ### 5. Monotone Scale Inclusions and Non-Vacuity Witness -/

section InclusionsAndWitness

/-- **Compatibility of monotone Sobolev scale inclusions** (`H^{m₂} ↪ H^{m₁}` for `m₁ ≤ m₂`) with
the complexification equivalence `periodicSobolevContinuousLinearEquivTorus`. -/
theorem sobolevInclusion_continuous_bridge {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (p : WithLp 2 (PeriodicSobolev d L m₂ × PeriodicSobolev d L m₂)) :
    TorusSobolev.toLower h (periodicSobolevContinuousLinearEquivTorus d L m₂ p) =
      periodicSobolevContinuousLinearEquivTorus d L m₁
        (WithLp.toLp 2 (PeriodicSobolev.toLower h (WithLp.ofLp p).1,
          PeriodicSobolev.toLower h (WithLp.ofLp p).2)) := by
  ext1
  simp [TorusSobolev.val_toLower, PeriodicSobolev.val_toLower,
    periodicSobolevContinuousLinearEquivTorus_apply]

/-- Compatibility of `periodicSobolevToTorus` with monotone scale inclusions. -/
theorem periodicSobolevToTorus_toLower {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (u : PeriodicSobolev d L m₂) :
    TorusSobolev.toLower h (periodicSobolevToTorus d L m₂ u) =
      periodicSobolevToTorus d L m₁ (PeriodicSobolev.toLower h u) := by
  ext1
  simp [TorusSobolev.val_toLower, PeriodicSobolev.val_toLower]

/-- Norm contraction for `TorusSobolev.toLower` transferred to the complexified product norm. -/
theorem norm_sobolevInclusion_bridge_le {d : ℕ} {L : ℝ} [Fact (0 < L)] {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (p : WithLp 2 (PeriodicSobolev d L m₂ × PeriodicSobolev d L m₂)) :
    ‖periodicSobolevContinuousLinearEquivTorus d L m₁
        (WithLp.toLp 2 (PeriodicSobolev.toLower h (WithLp.ofLp p).1,
          PeriodicSobolev.toLower h (WithLp.ofLp p).2))‖ ≤ ‖p‖ := by
  rw [← sobolevInclusion_continuous_bridge h p]
  exact (TorusSobolev.norm_toLower_le h _).trans
    (le_of_eq (norm_periodicSobolevContinuousLinearEquivTorus p))

/-- Non-degenerate witness on the 1D torus of period `L = 2` at regularity `m = 1`: the fundamental
Fourier mode `k = 1` has strictly positive norm, is mapped isometrically to weighted `ℓ²`, and
splits into nonzero real and imaginary Sobolev components with exact Pythagorean norm identity. -/
theorem exists_nontrivial_torusSobolevEquiv_witness :
    let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    ∃ u : TorusSobolev 1 2 1,
      u ≠ 0 ∧
      0 < ‖u‖ ∧
      ‖torusSobolevToWeightedL2 1 2 1 u‖ = ‖u‖ ∧
      ‖u‖ ^ 2 = ‖torusSobolevRe 1 2 1 u‖ ^ 2 + ‖torusSobolevIm 1 2 1 u‖ ^ 2 ∧
      ‖u‖ ^ 2 = 2 * (1 + Real.pi ^ 2) := by
  let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  refine ⟨TorusSobolev.monomial 1 2 1 (fun _ ↦ 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congr_arg (fun w : TorusSobolev 1 2 1 ↦ mFourierCoeff w.val (fun _ ↦ 1)) h0
    simp only [TorusSobolev.mFourierCoeff_monomial, Pi.single_eq_same, TorusSobolev.val_zero,
      mFourierCoeff_zero_periodic (by norm_num : (0 : ℝ) < 2)] at h1
    exact one_ne_zero h1
  · have hsq := TorusSobolev.norm_sq_monomial 1 2 1 (fun _ ↦ 1)
    have hpos : 0 < ‖TorusSobolev.monomial 1 2 1 (fun _ ↦ 1)‖ ^ 2 := by
      rw [hsq]
      exact mul_pos (pow_pos (by norm_num) 1) (one_add_periodicFreqSq_pow_pos 2 1 _)
    nlinarith [norm_nonneg (TorusSobolev.monomial 1 2 1 (fun _ ↦ 1))]
  · exact fourierCoeff_weightedL2_isometry _
  · exact norm_sq_torusSobolev_eq_re_add_im _
  · rw [TorusSobolev.norm_sq_monomial, periodicFreqSq_def]
    simp only [Fin.sum_univ_one, Int.cast_one, mul_one, pow_one]
    ring

end InclusionsAndWitness

end UnitAddTorus.PeriodicInterop
