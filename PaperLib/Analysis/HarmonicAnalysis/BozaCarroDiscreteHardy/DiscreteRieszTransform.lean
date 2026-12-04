/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteRieszKernel
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Riesz Transforms, Partial-Sum Bounds, and `ℓ²(ℤ^n)` Multipliers

Uniform trigonometric partial-sum bounds for the discrete Riesz kernel `K_l` on `𝕋^n` via Abel
summation, pointwise convergence of the discrete Riesz multiplier symbol, and the bounded discrete
Riesz transform operator on `ℓ²(ℤ^n)`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteRieszTruncSymbol`: truncated trigonometric Fourier
  multiplier
  symbol `S_N` on `𝕋^n`.
* `PaperLib.BozaCarroDiscreteHardy.discreteRieszSymbol`: pointwise limit discrete Riesz multiplier
  symbol
  `m_l` on `𝕋^n`.
* `PaperLib.BozaCarroDiscreteHardy.discreteRieszTransform`: bounded discrete Riesz transform `R_l^d`
  on
  `ℓ²(ℤ^n)`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.continuous_discreteRieszTruncSymbol`,
  `PaperLib.BozaCarroDiscreteHardy.mFourierCoeff_discreteRieszTruncSymbol`,
  `PaperLib.BozaCarroDiscreteHardy.exists_norm_discreteRieszTruncSymbol_le`,
  `PaperLib.BozaCarroDiscreteHardy.cauchySeq_discreteRieszTruncSymbol`: continuity, Fourier
  coefficients, uniform `L^∞` bound, and pointwise Cauchy convergence of `S_N`.
* `PaperLib.BozaCarroDiscreteHardy.tendsto_discreteRieszTruncSymbol`,
  `PaperLib.BozaCarroDiscreteHardy.exists_norm_discreteRieszSymbol_le`,
  `PaperLib.BozaCarroDiscreteHardy.measurable_discreteRieszSymbol`,
  `PaperLib.BozaCarroDiscreteHardy.mFourierCoeff_discreteRieszSymbol`: pointwise limit, uniform
  bound,
  measurability, and Fourier coefficients of `m_l`.
* `PaperLib.BozaCarroDiscreteHardy.discreteRieszTransform_single`,
  `PaperLib.BozaCarroDiscreteHardy.hasSum_discreteRieszTransform_coord`,
  `PaperLib.BozaCarroDiscreteHardy.discreteRieszTransform_apply_coord`,
  `PaperLib.BozaCarroDiscreteHardy.not_summable_discreteRieszTransform_single_zero`: point-mass
  formula, unconditional convolution series, and non-`ℓ¹` kernel behavior.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Uniform Trigonometric Partial-Sum Bound and `ℓ²(ℤ^n)` Operator -/
section RieszSymbolAndOperator

/-- Truncated trigonometric Fourier multiplier symbol of the discrete Riesz transform:
`S_N(x) = ∑_{0 < |m|_∞ ≤ N} K_l(m) mFourier m x`. -/
@[expose] noncomputable def discreteRieszTruncSymbol (n : ℕ) (l : Fin n) (N : ℕ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑ m ∈ (MeasureTheory.discreteSymmCube 0 N).filter (· ≠ 0),
    discreteRieszKernel n l m * UnitAddTorus.mFourier m x

/-- Definitional unfolding of `discreteRieszTruncSymbol`. -/
theorem discreteRieszTruncSymbol_def (n : ℕ) (l : Fin n) (N : ℕ) (x : UnitAddTorus (Fin n)) :
    discreteRieszTruncSymbol n l N x =
      ∑ m ∈ (MeasureTheory.discreteSymmCube 0 N).filter (· ≠ 0),
        discreteRieszKernel n l m * UnitAddTorus.mFourier m x := rfl

private lemma discreteRieszTruncSymbol_eq_sum_cube (n : ℕ) (l : Fin n) (N : ℕ)
    (x : UnitAddTorus (Fin n)) : discreteRieszTruncSymbol n l N x =
      ∑ m ∈ MeasureTheory.discreteSymmCube 0 N,
        discreteRieszKernel n l m * UnitAddTorus.mFourier m x := by
  rw [discreteRieszTruncSymbol_def, ← Finset.sum_filter_add_sum_filter_not
    (MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) N) (· ≠ 0)]
  have h0 : ∑ m ∈ (MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) N).filter (fun m ↦ ¬m ≠ 0),
      discreteRieszKernel n l m * UnitAddTorus.mFourier m x = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have hm0 : m = 0 := by simpa using (Finset.mem_filter.mp hm).2
    subst hm0; simp
  rw [h0, add_zero]

/-- The truncated discrete Riesz symbol vanishes at `0 : UnitAddTorus (Fin n)`. -/
@[simp] theorem discreteRieszTruncSymbol_zero (n : ℕ) (l : Fin n) (N : ℕ) :
    discreteRieszTruncSymbol n l N 0 = 0 := by
  let C := MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) N
  have hC : ∀ m ∈ C, -m ∈ C := fun m hm ↦ by
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hm ⊢; intro i; simpa using hm i
  have hsum_neg : ∑ m ∈ C, discreteRieszKernel n l m = ∑ m ∈ C, -discreteRieszKernel n l m :=
    Finset.sum_bij (fun m _ ↦ -m) hC (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun m hm ↦ ⟨-m, hC m hm, neg_neg m⟩) fun m _ ↦ by rw [discreteRieszKernel_neg, neg_neg]
  rw [Finset.sum_neg_distrib] at hsum_neg
  have h0 : ∑ m ∈ C, discreteRieszKernel n l m = 0 :=
    (mul_eq_zero.mp (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hsum_neg)).resolve_left
      (by norm_num)
  simpa [discreteRieszTruncSymbol_eq_sum_cube, C, UnitAddTorus.mFourier] using h0

/-- Continuity of the truncated discrete Riesz symbol `S_N` on `𝕋^n`. -/
theorem continuous_discreteRieszTruncSymbol (n : ℕ) (l : Fin n) (N : ℕ) :
    Continuous (discreteRieszTruncSymbol n l N) := by
  classical
  have h : ∀ s : Finset (Fin n → ℤ), Continuous fun x : UnitAddTorus (Fin n) ↦
      ∑ m ∈ s, discreteRieszKernel n l m * UnitAddTorus.mFourier m x := fun s ↦
    Finset.induction_on s (by simpa using continuous_const) fun m s hms ih ↦ by
      simp only [Finset.sum_insert hms]
      exact Continuous.add (continuous_const.mul (UnitAddTorus.mFourier m).continuous) ih
  exact h _

private noncomputable abbrev torusMeasure (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle

private lemma mFourierCoeff_mFourier {n : ℕ} (q p : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier q) p = if q = p then 1 else 0 := by
  rw [← UnitAddTorus.mFourierCoeff_toLp (UnitAddTorus.mFourier q) p]
  change UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp 2 q) p = _
  rw [← UnitAddTorus.coe_mFourierBasis, ← UnitAddTorus.mFourierBasis_repr,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  simp only [eq_comm]

/-- Multivariate Fourier coefficients of `discreteRieszTruncSymbol n l N`. -/
theorem mFourierCoeff_discreteRieszTruncSymbol (n : ℕ) (l : Fin n) (N : ℕ) (p : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (discreteRieszTruncSymbol n l N) p =
      if p ∈ MeasureTheory.discreteSymmCube 0 N then discreteRieszKernel n l p else 0 := by
  let C := MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) N
  have hint : ∀ m ∈ C, Integrable (fun x : UnitAddTorus (Fin n) ↦
      UnitAddTorus.mFourier (-p) x * (discreteRieszKernel n l m * UnitAddTorus.mFourier m x))
      (torusMeasure n) := fun m _ ↦ ((UnitAddTorus.mFourier (-p)).continuous.mul
        (continuous_const.mul (UnitAddTorus.mFourier m).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hcoef : UnitAddTorus.mFourierCoeff (discreteRieszTruncSymbol n l N) p =
      ∑ m ∈ C, discreteRieszKernel n l m * UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) p :=
    by
    change ∫ x, UnitAddTorus.mFourier (-p) x * discreteRieszTruncSymbol n l N x ∂torusMeasure n = _
    simp_rw [discreteRieszTruncSymbol_eq_sum_cube, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum C hint]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (fun x : UnitAddTorus (Fin n) ↦
        UnitAddTorus.mFourier (-p) x * (discreteRieszKernel n l m * UnitAddTorus.mFourier m x)) =
        fun x ↦ discreteRieszKernel n l m *
          (UnitAddTorus.mFourier (-p) x * UnitAddTorus.mFourier m x) by ext x; ring,
      integral_const_mul]; rfl
  rw [hcoef]; dsimp only [C]
  simp_rw [mFourierCoeff_mFourier, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

private def linfShell (n j : ℕ) : Finset (Fin n → ℤ) :=
  MeasureTheory.discreteSymmCube 0 j \ MeasureTheory.discreteSymmCube 0 (j - 1)

private lemma pow_sub_pow_le_real :
    ∀ (n : ℕ) {a b : ℝ}, 0 ≤ b → b ≤ a → a ^ n - b ^ n ≤ (a - b) * (n : ℝ) * a ^ (n - 1)
  | 0, _, _, _, _ | 1, _, _, _, _ => by simp
  | n + 2, a, b, hb, hba => by
    have hrec := pow_sub_pow_le_real (n + 1) hb hba
    calc a ^ (n + 2) - b ^ (n + 2)
        = a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
      _ ≤ a * ((a - b) * ((n + 1 : ℕ) : ℝ) * a ^ n) + (a - b) * a ^ (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (by simpa using hrec) (hb.trans hba))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) (sub_nonneg.mpr hba))
      _ = (a - b) * ((n + 2 : ℕ) : ℝ) * a ^ (n + 1) := by push_cast; rw [pow_succ]; ring

private lemma card_linfShell_le {n j : ℕ} (hj : 1 ≤ j) :
    ((linfShell n j).card : ℝ) ≤ 2 * (n : ℝ) * 3 ^ (n - 1) * (j : ℝ) ^ (n - 1) := by
  rw [linfShell,
    Finset.card_sdiff_of_subset (MeasureTheory.discreteSymmCube_mono 0 (Nat.sub_le j 1)),
    MeasureTheory.card_discreteSymmCube, MeasureTheory.card_discreteSymmCube,
    Nat.cast_sub (Nat.pow_le_pow_left (by omega) n)]; push_cast
  have hb_eq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hdiff := pow_sub_pow_le_real n (by linarith : 0 ≤ 2 * (j : ℝ) - 1)
    (by linarith : 2 * (j : ℝ) - 1 ≤ 2 * (j : ℝ) + 1)
  have h3j : (2 * (j : ℝ) + 1) ^ (n - 1) ≤ (3 * (j : ℝ)) ^ (n - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (n - 1)
  rw [show (2 * (j : ℝ) + 1) ^ n - (2 * ((j - 1 : ℕ) : ℝ) + 1) ^ n =
      (2 * (j : ℝ) + 1) ^ n - (2 * (j : ℝ) - 1) ^ n by rw [hb_eq]; ring]
  refine hdiff.trans ?_; rw [show (2 * (j : ℝ) + 1) - (2 * (j : ℝ) - 1) = 2 by ring]
  exact (by gcongr : 2 * (n : ℝ) * (2 * (j : ℝ) + 1) ^ (n - 1) ≤
    2 * (n : ℝ) * (3 * (j : ℝ)) ^ (n - 1)).trans_eq (by rw [mul_pow]; ring)

private lemma mem_linfShell_props {n j : ℕ} (hj : 1 ≤ j) {m : Fin n → ℤ} (hm : m ∈ linfShell n j) :
    (j : ℝ) ≤ discreteLatticeNorm m ∧ m ≠ 0 ∧ ∀ i, |(m i : ℝ)| ≤ (j : ℝ) := by
  rw [linfShell, Finset.mem_sdiff, MeasureTheory.mem_discreteSymmCube_iff_abs,
    MeasureTheory.mem_discreteSymmCube_iff_abs] at hm
  rcases hm with ⟨hle, hnot⟩; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
  simp only [Pi.zero_apply, sub_zero] at hle hi₀
  exact ⟨(by exact_mod_cast (by omega : (j : ℤ) ≤ |m i₀|) : (j : ℝ) ≤ |(m i₀ : ℝ)|).trans
    (abs_coord_le_discreteLatticeNorm m i₀), fun h0 ↦ by subst h0; simp at hi₀; omega,
    fun i ↦ by exact_mod_cast hle i⟩

private lemma mem_linfShell_sup {n : ℕ} {m : Fin n → ℤ} (hm : m ≠ 0) :
    let j := Finset.univ.sup fun i ↦ (m i).natAbs
    1 ≤ j ∧ (∀ K : ℕ, m ∈ MeasureTheory.discreteSymmCube 0 K → j ≤ K) ∧
      (∀ A : ℕ, m ∉ MeasureTheory.discreteSymmCube 0 A → A < j) ∧ m ∈ linfShell n j := by
  let j := Finset.univ.sup fun i ↦ (m i).natAbs
  have hle_j : ∀ i : Fin n, (m i).natAbs ≤ j :=
    fun i ↦ Finset.le_sup (f := fun i ↦ (m i).natAbs) (Finset.mem_univ i)
  have hj_pos : 1 ≤ j := by
    by_contra hj0; apply hm; ext i; have := hle_j i; simp only [Pi.zero_apply]; omega
  have hle : ∀ K : ℕ, m ∈ MeasureTheory.discreteSymmCube 0 K → j ≤ K := fun K hK ↦
    Finset.sup_le fun i _ ↦ by
      have hi : |m i| ≤ (K : ℤ) := by
        simpa only [Pi.zero_apply, sub_zero] using
          (MeasureTheory.mem_discreteSymmCube_iff_abs.mp hK) i
      rcases abs_le.mp hi with ⟨_, _⟩; omega
  have hlt : ∀ A : ℕ, m ∉ MeasureTheory.discreteSymmCube 0 A → A < j := fun A hA ↦ by
    by_contra hleA; apply hA; rw [MeasureTheory.mem_discreteSymmCube_iff_abs]
    intro i; simp only [Pi.zero_apply, sub_zero]
    have := (hle_j i).trans (Nat.not_lt.mp hleA); apply abs_le.mpr; omega
  have hmem : m ∈ linfShell n j := by
    rw [linfShell, Finset.mem_sdiff, MeasureTheory.mem_discreteSymmCube_iff_abs,
      MeasureTheory.mem_discreteSymmCube_iff_abs]
    refine ⟨fun i ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Pi.zero_apply, sub_zero]; have := hle_j i; apply abs_le.mpr; omega
    · have := hle (j - 1) (MeasureTheory.mem_discreteSymmCube_iff_abs.mpr hsub); omega
  exact ⟨hj_pos, hle, hlt, hmem⟩

private lemma pairwiseDisjoint_linfShell (n : ℕ) (s : Set ℕ) : s.PairwiseDisjoint (linfShell n)
    := by
  intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    subst h0; rw [linfShell, Finset.mem_sdiff] at hp₁
    exact hp₁.2 (MeasureTheory.self_mem_discreteSymmCube 0 _)
  obtain ⟨_, hle, hlt, _⟩ := mem_linfShell_sup hp_ne; rw [linfShell, Finset.mem_sdiff] at hp₁ hp₂
  have := hle _ hp₁.1; have := hlt _ hp₁.2; have := hle _ hp₂.1; have := hlt _ hp₂.2; omega

private lemma norm_fourier_one_sub_one_ge {y : ℝ} (hy : y ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    4 * |y| ≤ ‖fourier 1 (y : UnitAddCircle) - 1‖ := by
  have hy_abs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hsin := Real.mul_abs_le_abs_sin (show |Real.pi * y| ≤ Real.pi / 2 by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  have hsin2 : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    have : 2 / Real.pi * |Real.pi * y| = 2 * |y| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; field_simp [Real.pi_pos.ne']
    linarith
  let θ : ℝ := Real.pi * y
  have hexp_eq : fourier (T := (1 : ℝ)) 1 (y : UnitAddCircle) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * (2 * Real.sin θ * Complex.I) := by
    rw [fourier_coe_apply, show (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑y / ↑(1 : ℝ) : ℂ) =
        (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by dsimp [θ]; push_cast; ring, Complex.exp_add]
    have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        2 * Real.sin θ * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_sin]; ring
    have h0 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero]
    rw [← hdiff, mul_sub, h0]
  rw [hexp_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; linarith

private lemma sum_by_parts_Icc (a b : ℤ) (hab : a ≤ b) (g : ℤ → ℂ) (z : UnitAddCircle) :
    ‖fourier 1 z - 1‖ * ‖∑ k ∈ Finset.Icc a b, g k * fourier k z‖ ≤
      ‖g b‖ + ‖g a‖ + ∑ k ∈ Finset.Icc (a + 1) b, ‖g k - g (k - 1)‖ := by
  let φ : ℤ → ℂ := fun k ↦ fourier k z
  have hφ_norm : ∀ k : ℤ, ‖φ k‖ = 1 := fun k ↦ by simp [φ, fourier_apply]
  have hmul_sum : (fourier 1 z - 1) * ∑ k ∈ Finset.Icc a b, g k * φ k =
      (∑ k ∈ Finset.Icc a b, g k * φ (k + 1)) - ∑ k ∈ Finset.Icc a b, g k * φ k := by
    rw [sub_mul, one_mul, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, show fourier 1 z * φ k = φ (k + 1) by
      dsimp only [φ]; rw [add_comm k 1, fourier_add]]
  have hshift : ∑ k ∈ Finset.Icc a b, g k * φ (k + 1) =
      ∑ k ∈ Finset.Icc (a + 1) (b + 1), g (k - 1) * φ k :=
    Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_Icc] at hk ⊢; omega,
        by omega⟩) (fun _ _ ↦ by simp)
  have htop : ∑ k ∈ Finset.Icc (a + 1) (b + 1), g (k - 1) * φ k =
      g b * φ (b + 1) + ∑ k ∈ Finset.Icc (a + 1) b, g (k - 1) * φ k := by
    rw [show Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]; simp
  have hbot : ∑ k ∈ Finset.Icc a b, g k * φ k =
      g a * φ a + ∑ k ∈ Finset.Icc (a + 1) b, g k * φ k := by
    rw [show Finset.Icc a b = insert a (Finset.Icc (a + 1) b) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have hid : (fourier 1 z - 1) * ∑ k ∈ Finset.Icc a b, g k * φ k =
      (g b * φ (b + 1) - g a * φ a) + ∑ k ∈ Finset.Icc (a + 1) b, (g (k - 1) - g k) * φ k := by
    rw [hmul_sum, hshift, htop, hbot,
      show g b * φ (b + 1) + ∑ k ∈ Finset.Icc (a + 1) b, g (k - 1) * φ k -
          (g a * φ a + ∑ k ∈ Finset.Icc (a + 1) b, g k * φ k) = (g b * φ (b + 1) - g a * φ a) +
          ((∑ k ∈ Finset.Icc (a + 1) b, g (k - 1) * φ k) -
            ∑ k ∈ Finset.Icc (a + 1) b, g k * φ k) by ring, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
  rw [← norm_mul, hid]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sum_le _ _)).trans_eq ?_)
  simp only [norm_mul, hφ_norm, mul_one, norm_sub_rev]

private noncomputable def rieszOuterConst (n : ℕ) (C₁ : ℝ) : ℝ :=
  (4 : ℝ)⁻¹ * (6 * 3 ^ (n - 1) + 6 * (n : ℝ) * 3 ^ (n - 1) * C₁)

private def rieszSlice (n : ℕ) (r : Fin n) (K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i : Fin n ↦ if i = r then {0} else MeasureTheory.discreteSymmInterval 0 K

private lemma card_rieszSlice {n : ℕ} (r : Fin n) (K : ℕ) :
    (rieszSlice n r K).card = (2 * K + 1) ^ (n - 1) := by
  rw [rieszSlice, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  simp only [↓reduceIte, Finset.card_singleton, one_mul]
  have hprod : ∏ i ∈ Finset.univ.erase r,
      (if i = r then ({0} : Finset ℤ) else MeasureTheory.discreteSymmInterval 0 K).card =
      ∏ _i ∈ Finset.univ.erase r, (2 * K + 1) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]

private lemma mem_rieszSlice {n : ℕ} {r : Fin n} {K : ℕ} {m' : Fin n → ℤ}
    (hm' : m' ∈ rieszSlice n r K) : m' r = 0 ∧ ∀ i : Fin n, i ≠ r → |m' i| ≤ (K : ℤ) := by
  rw [rieszSlice, Fintype.mem_piFinset] at hm'
  refine ⟨by simpa using hm' r, fun i hi ↦ ?_⟩
  have h := hm' i
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), MeasureTheory.mem_discreteSymmInterval_iff_abs,
    sub_zero] at h; exact h

private lemma sum_cube_eq_sum_rieszSlice {n : ℕ} (r : Fin n) (K : ℕ) (F : (Fin n → ℤ) → ℂ) :
    ∑ m ∈ MeasureTheory.discreteSymmCube 0 K, F m =
      ∑ m' ∈ rieszSlice n r K, ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), F (m' + Pi.single r k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun m _ ↦ ⟨Function.update m r 0, m r⟩) ?_ ?_ ?_ ?_
  · intro m hm; have hm_abs := MeasureTheory.mem_discreteSymmCube_iff_abs.mp hm
    rw [Finset.mem_sigma, rieszSlice, Fintype.mem_piFinset, Finset.mem_Icc]; dsimp only
    refine ⟨fun i ↦ ?_, abs_le.mp (by simpa using hm_abs r)⟩
    rcases eq_or_ne i r with rfl | hir
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hir), Function.update_of_ne hir,
        MeasureTheory.mem_discreteSymmInterval_iff_abs]; simpa using hm_abs i
  · intro m₁ _ m₂ _ h
    have hm' := congrArg Sigma.fst h; have hk : m₁ r = m₂ r := by simpa using congrArg Sigma.snd h
    dsimp only at hm'; ext i; rcases eq_or_ne i r with rfl | hir
    · exact hk
    · simpa [hir] using congrFun hm' i
  · rintro ⟨m', k⟩ hmk; rw [Finset.mem_sigma, Finset.mem_Icc] at hmk; dsimp only at hmk
    obtain ⟨hr0, hm'K⟩ := mem_rieszSlice hmk.1
    refine ⟨m' + Pi.single r k, MeasureTheory.mem_discreteSymmCube_iff_abs.mpr fun i ↦ ?_, ?_⟩
    · rcases eq_or_ne i r with rfl | hir
      · simp only [Pi.zero_apply, sub_zero, Pi.add_apply, hr0, zero_add, Pi.single_eq_same]
        exact abs_le.mpr hmk.2
      · rw [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.single_eq_of_ne hir, add_zero]
        exact hm'K i hir
    · refine Sigma.ext (funext fun i ↦ ?_) (heq_of_eq (by simp [hr0]))
      dsimp only; rcases eq_or_ne i r with rfl | hir <;> simp [*]
  · intro m _; dsimp only
    rw [show Function.update m r 0 + Pi.single r (m r) = m by
      ext i; rcases eq_or_ne i r with rfl | hir <;> simp [*]]

private lemma sum_sdiff_cube_fiber {n : ℕ} (r : Fin n) {A B : ℕ} (hAB : A ≤ B)
    (F : (Fin n → ℤ) → ℂ) :
    ∑ m ∈ MeasureTheory.discreteSymmCube 0 B \ MeasureTheory.discreteSymmCube 0 A, F m =
      (∑ m' ∈ (rieszSlice n r B).filter fun m' ↦ ∃ i : Fin n, (A : ℤ) < |m' i|,
        ∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), F (m' + Pi.single r k)) +
      (∑ m' ∈ rieszSlice n r A,
        ∑ k ∈ Finset.Icc (-(B : ℤ)) (-((A + 1 : ℕ) : ℤ)), F (m' + Pi.single r k)) +
      (∑ m' ∈ rieszSlice n r A,
        ∑ k ∈ Finset.Icc ((A + 1 : ℕ) : ℤ) (B : ℤ), F (m' + Pi.single r k)) := by
  have hSA_eq : (rieszSlice n r B).filter (fun m' ↦ ¬ ∃ i : Fin n, (A : ℤ) < |m' i|) =
      rieszSlice n r A := by
    ext m'; rw [Finset.mem_filter, not_exists]
    refine ⟨fun ⟨hm'B, hm'A⟩ ↦ ?_, fun hm'A ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · rw [rieszSlice, Fintype.mem_piFinset]; intro i; rcases eq_or_ne i r with rfl | hir
      · simp [(mem_rieszSlice hm'B).1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hir),
          MeasureTheory.mem_discreteSymmInterval_iff_abs, sub_zero]; exact not_lt.mp (hm'A i)
    · rw [rieszSlice, Fintype.mem_piFinset]; intro i; rcases eq_or_ne i r with rfl | hir
      · simp [(mem_rieszSlice hm'A).1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hir),
          MeasureTheory.mem_discreteSymmInterval_iff_abs, sub_zero]
        exact ((mem_rieszSlice hm'A).2 i hir).trans (by exact_mod_cast hAB)
    · rcases eq_or_ne i r with rfl | hir
      · simp [(mem_rieszSlice hm'A).1]
      · exact not_lt.mpr ((mem_rieszSlice hm'A).2 i hir)
  have hsdiff := Finset.sum_sdiff_eq_sub (MeasureTheory.discreteSymmCube_mono (0 : Fin n → ℤ) hAB)
    (f := F)
  rw [hsdiff, sum_cube_eq_sum_rieszSlice r B, sum_cube_eq_sum_rieszSlice r A,
    ← Finset.sum_filter_add_sum_filter_not (rieszSlice n r B) fun m' ↦ ∃ i : Fin n,
      (A : ℤ) < |m' i|, hSA_eq]
  have hsplit_B : ∀ m' : Fin n → ℤ,
      (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), F (m' + Pi.single r k)) -
        (∑ k ∈ Finset.Icc (-(A : ℤ)) (A : ℤ), F (m' + Pi.single r k)) =
      (∑ k ∈ Finset.Icc (-(B : ℤ)) (-((A + 1 : ℕ) : ℤ)), F (m' + Pi.single r k)) +
        (∑ k ∈ Finset.Icc ((A + 1 : ℕ) : ℤ) (B : ℤ), F (m' + Pi.single r k)) := fun m' ↦ by
    rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc (by omega) (by omega)),
      show Finset.Icc (-(B : ℤ)) (B : ℤ) \ Finset.Icc (-(A : ℤ)) (A : ℤ) =
        Finset.Icc (-(B : ℤ)) (-((A + 1 : ℕ) : ℤ)) ∪ Finset.Icc ((A + 1 : ℕ) : ℤ) (B : ℤ) by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_Icc] at hk1 hk2; omega)]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]; simp_rw [hsplit_B, Finset.sum_add_distrib]; ring

private lemma sum_product_rieszSlice_le {n : ℕ} (r : Fin n) {U : Finset (Fin n → ℤ)}
    (hU0 : ∀ m' ∈ U, m' r = 0) {a b : ℤ} {S : Finset (Fin n → ℤ)}
    (hUS : ∀ m' ∈ U, ∀ k ∈ Finset.Icc (a + 1) b, m' + Pi.single r (k - 1) ∈ S)
    (Φ : (Fin n → ℤ) → ℝ) (hΦ : ∀ q, 0 ≤ Φ q) :
    ∑ m' ∈ U, ∑ k ∈ Finset.Icc (a + 1) b, Φ (m' + Pi.single r (k - 1)) ≤ ∑ q ∈ S, Φ q := by
  classical
  let T : (Fin n → ℤ) → Finset (Fin n → ℤ) :=
    fun m' ↦ (Finset.Icc (a + 1) b).image fun k ↦ m' + Pi.single r (k - 1)
  have heq : ∀ m' ∈ U, ∑ k ∈ Finset.Icc (a + 1) b, Φ (m' + Pi.single r (k - 1)) =
      ∑ q ∈ T m', Φ q := fun m' hm' ↦ (Finset.sum_image (f := Φ) fun k₁ _ k₂ _ h ↦ by
    have := congrArg (fun g ↦ g r) h
    simp only [Pi.add_apply, hU0 m' hm', zero_add, Pi.single_eq_same] at this; omega).symm
  rw [Finset.sum_congr rfl heq, ← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun m' hm' ↦
      Finset.image_subset_iff.mpr fun k hk ↦ hUS m' hm' k hk) fun _ _ _ ↦ hΦ _
  · intro m₁ hm₁ m₂ hm₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q hq1 hq2; apply hne
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hq1; obtain ⟨k₂, _, hk⟩ := Finset.mem_image.mp hq2
    ext i; rcases eq_or_ne i r with rfl | hir
    · exact (hU0 m₁ hm₁).trans (hU0 m₂ hm₂).symm
    · have := congrFun hk i; simp only [Pi.add_apply, Pi.single_eq_of_ne hir, add_zero] at this
      exact this.symm

private lemma sum_rieszKernel_step_sdiff_le {n : ℕ} (hn : 1 ≤ n) (l r : Fin n)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hstep : ∀ (r : Fin n) (m : Fin n → ℤ),
      ‖discreteRieszKernel n l (m + Pi.single r 1) - discreteRieszKernel n l m‖ ≤
        C₁ * (1 + discreteLatticeNorm m) ^ (-(n : ℝ) - 1)) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ MeasureTheory.discreteSymmCube 0 B \ MeasureTheory.discreteSymmCube 0 A,
        ‖discreteRieszKernel n l (p + Pi.single r 1) - discreteRieszKernel n l p‖ ≤
      (2 * (n : ℝ) * 3 ^ (n - 1) * C₁) * (A : ℝ)⁻¹ := by
  have hS_sub : MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) B \
      MeasureTheory.discreteSymmCube 0 A ⊆ (Finset.Ioc A B).biUnion (linfShell n) := fun p hp ↦ by
    rw [Finset.mem_sdiff] at hp
    obtain ⟨_, hle, hlt, hmem⟩ := mem_linfShell_sup (m := p) fun h0 ↦ hp.2 (by subst h0; simp)
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Ioc.mpr ⟨hlt A hp.2, hle B hp.1⟩, hmem⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ norm_nonneg _).trans ?_
  rw [Finset.sum_biUnion (pairwiseDisjoint_linfShell n _)]
  have hshell : ∀ j ∈ Finset.Ioc A B, ∑ p ∈ linfShell n j, ‖discreteRieszKernel n l
      (p + Pi.single r 1) - discreteRieszKernel n l p‖ ≤ (2 * (n : ℝ) * 3 ^ (n - 1) * C₁) *
      ((j : ℝ) ^ 2)⁻¹ := fun j hj ↦ by
    have hj_pos : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
    have hj_real : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
    have h1 : ∑ p ∈ linfShell n j,
          ‖discreteRieszKernel n l (p + Pi.single r 1) - discreteRieszKernel n l p‖ ≤
        ((linfShell n j).card : ℝ) * (C₁ * (j : ℝ) ^ (-(n : ℝ) - 1)) :=
      (Finset.sum_le_sum fun p hp ↦ (hstep r p).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hj_real (by linarith [(mem_linfShell_props hj_pos hp).1])
          (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)) hC₁.le).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    refine h1.trans ((mul_le_mul_of_nonneg_right (card_linfShell_le hj_pos)
      (by positivity)).trans_eq ?_)
    rw [mul_comm C₁, mul_assoc (2 * (n : ℝ) * 3 ^ (n - 1)), ← mul_assoc ((j : ℝ) ^ (n - 1)),
      ← Real.rpow_natCast (j : ℝ) (n - 1), ← Real.rpow_add hj_real, Nat.cast_sub hn, Nat.cast_one,
      show ((n : ℝ) - 1) + (-(n : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num; ring,
      Real.rpow_neg hj_real.le, Real.rpow_natCast]; ring
  refine (Finset.sum_le_sum hshell).trans ?_; rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsq := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : A ≠ 0) hAB
  linarith [inv_nonneg.mpr (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

private lemma norm_sum_riesz_slice_le {n : ℕ} (hn : 1 ≤ n) (l : Fin n)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hstep : ∀ (r : Fin n) (m : Fin n → ℤ),
      ‖discreteRieszKernel n l (m + Pi.single r 1) - discreteRieszKernel n l m‖ ≤
        C₁ * (1 + discreteLatticeNorm m) ^ (-(n : ℝ) - 1))
    (x : UnitAddTorus (Fin n)) (r : Fin n) {M_y : ℝ} (hMy_pos : 0 < M_y)
    (hfr : 4 * M_y ≤ ‖fourier 1 (x r) - 1‖) {A B K : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hAK : A ≤ K)
    (U : Finset (Fin n → ℤ)) (hU : U ⊆ rieszSlice n r K) {a b : ℤ} (hab : a ≤ b)
    (haK : (K : ℤ) ≤ |a|) (hbK : (K : ℤ) ≤ |b|)
    (hUS : ∀ m' ∈ U, ∀ k ∈ Finset.Icc (a + 1) b, m' + Pi.single r (k - 1) ∈
      MeasureTheory.discreteSymmCube 0 B \ MeasureTheory.discreteSymmCube 0 A) :
    ‖∑ m' ∈ U, ∑ k ∈ Finset.Icc a b, discreteRieszKernel n l (m' + Pi.single r k) *
        UnitAddTorus.mFourier (m' + Pi.single r k) x‖ ≤ (4 * M_y)⁻¹ *
      (2 * 3 ^ (n - 1) * (A : ℝ)⁻¹ + (2 * (n : ℝ) * 3 ^ (n - 1) * C₁) * (A : ℝ)⁻¹) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hA.trans hAK
  have hbd_at : ∀ (m' : Fin n → ℤ) {k : ℤ}, m' r = 0 → (K : ℤ) ≤ |k| →
      ‖discreteRieszKernel n l (m' + Pi.single r k)‖ ≤ (K : ℝ) ^ (-(n : ℝ)) := fun m' k hr0 hk ↦ by
    have hne : m' + Pi.single r k ≠ 0 := fun h0 ↦ by
      have hk0 : k = 0 := by simpa [hr0] using congrFun h0 r
      subst hk0; simp at hk; omega
    have hkr : (K : ℝ) ≤ |((m' + Pi.single r k : Fin n → ℤ) r : ℝ)| := by
      simpa [hr0] using (by exact_mod_cast hk : (K : ℝ) ≤ (|k| : ℝ))
    exact (norm_discreteRieszKernel_le l hne).trans (Real.rpow_le_rpow_of_nonpos hK_pos
      (hkr.trans (abs_coord_le_discreteLatticeNorm _ r))
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hfiber : ∀ m' : Fin n → ℤ,
      ‖∑ k ∈ Finset.Icc a b, discreteRieszKernel n l (m' + Pi.single r k) *
          UnitAddTorus.mFourier (m' + Pi.single r k) x‖ ≤
        (4 * M_y)⁻¹ * (‖discreteRieszKernel n l (m' + Pi.single r b)‖ +
          ‖discreteRieszKernel n l (m' + Pi.single r a)‖ +
          ∑ k ∈ Finset.Icc (a + 1) b, ‖discreteRieszKernel n l (m' + Pi.single r k) -
            discreteRieszKernel n l (m' + Pi.single r (k - 1))‖) := fun m' ↦ by
    have hfac : ∀ k : ℤ, discreteRieszKernel n l (m' + Pi.single r k) *
        UnitAddTorus.mFourier (m' + Pi.single r k) x = UnitAddTorus.mFourier m' x *
        (discreteRieszKernel n l (m' + Pi.single r k) * fourier k (x r)) := fun k ↦ by
      have hm_eq : UnitAddTorus.mFourier (m' + Pi.single r k) x =
          UnitAddTorus.mFourier m' x * fourier k (x r) := by
        rw [UnitAddTorus.mFourier_add]; congr 1
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
        rw [Finset.prod_eq_single r] <;> simp +contextual
      rw [hm_eq]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    rw [norm_mul, show ‖UnitAddTorus.mFourier m' x‖ = 1 by
        simp [UnitAddTorus.mFourier, norm_prod, fourier_apply], one_mul]
    have h1 := (le_inv_mul_iff₀ (by linarith : 0 < ‖fourier 1 (x r) - 1‖)).mpr
      (sum_by_parts_Icc a b hab (fun k ↦ discreteRieszKernel n l (m' + Pi.single r k)) (x r))
    exact h1.trans (by gcongr)
  have hb_bd : ∑ m' ∈ U, (‖discreteRieszKernel n l (m' + Pi.single r b)‖ +
      ‖discreteRieszKernel n l (m' + Pi.single r a)‖) ≤ 2 * 3 ^ (n - 1) * (A : ℝ)⁻¹ := by
    have hcard_inv : ((rieszSlice n r K).card : ℝ) * (K : ℝ) ^ (-(n : ℝ)) ≤
        3 ^ (n - 1) * (K : ℝ)⁻¹ := by
      rw [card_rieszSlice r K]; push_cast
      refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast (hA.trans hAK)] :
          2 * (K : ℝ) + 1 ≤ 3 * (K : ℝ)) (n - 1)) (by positivity)) :
        (2 * (K : ℝ) + 1) ^ (n - 1) * (K : ℝ) ^ (-(n : ℝ)) ≤
          (3 * (K : ℝ)) ^ (n - 1) * (K : ℝ) ^ (-(n : ℝ))).trans_eq ?_
      rw [mul_pow, mul_assoc, ← Real.rpow_natCast (K : ℝ) (n - 1), ← Real.rpow_add hK_pos,
        Nat.cast_sub hn, Nat.cast_one, show ((n : ℝ) - 1) + -(n : ℝ) = -1 by ring,
        Real.rpow_neg_one]
    have hinv_KA : (K : ℝ)⁻¹ ≤ (A : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hA) (by exact_mod_cast hAK)
    have hU_sum : ∑ m' ∈ U, (‖discreteRieszKernel n l (m' + Pi.single r b)‖ +
          ‖discreteRieszKernel n l (m' + Pi.single r a)‖) ≤
        ∑ _m' ∈ U, (2 * (K : ℝ) ^ (-(n : ℝ))) := Finset.sum_le_sum fun m' hm' ↦ by
      have hr0 := (mem_rieszSlice (hU hm')).1; linarith [hbd_at m' hr0 hbK, hbd_at m' hr0 haK]
    have hU_le : ∑ m' ∈ U, (‖discreteRieszKernel n l (m' + Pi.single r b)‖ +
          ‖discreteRieszKernel n l (m' + Pi.single r a)‖) ≤
        ((rieszSlice n r K).card : ℝ) * (2 * (K : ℝ) ^ (-(n : ℝ))) := by
      refine hU_sum.trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hU)) (by positivity)
    refine hU_le.trans ?_; rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hcard_inv (by norm_num)).trans (by rw [← mul_assoc]; gcongr)
  have hd_bd : ∑ m' ∈ U, ∑ k ∈ Finset.Icc (a + 1) b,
      ‖discreteRieszKernel n l (m' + Pi.single r k) -
        discreteRieszKernel n l (m' + Pi.single r (k - 1))‖ ≤
      (2 * (n : ℝ) * 3 ^ (n - 1) * C₁) * (A : ℝ)⁻¹ := by
    let Φ : (Fin n → ℤ) → ℝ :=
      fun q ↦ ‖discreteRieszKernel n l (q + Pi.single r 1) - discreteRieszKernel n l q‖
    have hcongr : ∑ m' ∈ U, ∑ k ∈ Finset.Icc (a + 1) b,
          ‖discreteRieszKernel n l (m' + Pi.single r k) -
            discreteRieszKernel n l (m' + Pi.single r (k - 1))‖ =
        ∑ m' ∈ U, ∑ k ∈ Finset.Icc (a + 1) b, Φ (m' + Pi.single r (k - 1)) :=
      Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [Φ]; rw [show m' + Pi.single r k = (m' + Pi.single r (k - 1)) + Pi.single r 1 by
          ext i; by_cases hir : i = r <;> simp [hir]; omega]
    rw [hcongr]
    exact (sum_product_rieszSlice_le r (fun m' hm' ↦ (mem_rieszSlice (hU hm')).1) hUS Φ
      fun _ ↦ norm_nonneg _).trans (sum_rieszKernel_step_sdiff_le hn l r hC₁ hstep hA hAB)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m' _ ↦ hfiber m').trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add hb_bd hd_bd) (by positivity)

private lemma norm_sum_riesz_outer_le {n : ℕ} (hn : 1 ≤ n) (l : Fin n)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hstep : ∀ (r : Fin n) (m : Fin n → ℤ),
      ‖discreteRieszKernel n l (m + Pi.single r 1) - discreteRieszKernel n l m‖ ≤
        C₁ * (1 + discreteLatticeNorm m) ^ (-(n : ℝ) - 1))
    (x : UnitAddTorus (Fin n)) (r : Fin n) {M_y : ℝ} (hMy_pos : 0 < M_y)
    (hfr : 4 * M_y ≤ ‖fourier 1 (x r) - 1‖) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ‖∑ m ∈ MeasureTheory.discreteSymmCube 0 B \ MeasureTheory.discreteSymmCube 0 A,
        discreteRieszKernel n l m * UnitAddTorus.mFourier m x‖ ≤
      rieszOuterConst n C₁ * (M_y⁻¹ * (A : ℝ)⁻¹) := by
  have hC_pos : 0 ≤ rieszOuterConst n C₁ := by unfold rieszOuterConst; positivity
  rcases eq_or_lt_of_le hAB with rfl | _
  · rw [Finset.sdiff_self, Finset.sum_empty, norm_zero]; positivity
  let S := MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) B \ MeasureTheory.discreteSymmCube 0 A
  let sliceA := (rieszSlice n r B).filter fun m' ↦ ∃ i : Fin n, (A : ℤ) < |m' i|
  let sliceB := rieszSlice n r A
  have hmem_S : ∀ m' ∈ sliceB, ∀ {k : ℤ}, (A : ℤ) < |k - 1| → |k - 1| ≤ (B : ℤ) →
      m' + Pi.single r (k - 1) ∈ S := fun m' hm' k hkA hkB ↦ by
    have hm'A := mem_rieszSlice hm'
    rw [Finset.mem_sdiff, MeasureTheory.mem_discreteSymmCube_iff_abs,
      MeasureTheory.mem_discreteSymmCube_iff_abs]
    refine ⟨fun i ↦ ?_, fun hA_all ↦ ?_⟩
    · rcases eq_or_ne i r with rfl | hir
      · rw [Pi.zero_apply, sub_zero, Pi.add_apply, hm'A.1, zero_add, Pi.single_eq_same]; exact hkB
      · rw [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.single_eq_of_ne hir, add_zero]
        exact (hm'A.2 i hir).trans (by exact_mod_cast hAB)
    · have := hA_all r
      rw [Pi.zero_apply, sub_zero, Pi.add_apply, hm'A.1, zero_add, Pi.single_eq_same] at this; omega
  have hp1 := norm_sum_riesz_slice_le hn l hC₁ hstep x r hMy_pos hfr hA hAB hAB sliceA
    (Finset.filter_subset _ _) (by omega : -(B : ℤ) ≤ B)
    (by rw [abs_neg, abs_of_nonneg (by positivity)]) (by rw [abs_of_nonneg (by positivity)])
    fun m' hm' k hk ↦ by
      rw [Finset.mem_filter] at hm'; rw [Finset.mem_Icc] at hk
      obtain ⟨i₀, hi₀⟩ := hm'.2; have hm'B := mem_rieszSlice hm'.1
      rw [Finset.mem_sdiff, MeasureTheory.mem_discreteSymmCube_iff_abs,
        MeasureTheory.mem_discreteSymmCube_iff_abs]
      refine ⟨fun i ↦ ?_, fun hA_all ↦ ?_⟩
      · rcases eq_or_ne i r with rfl | hir
        · rw [Pi.zero_apply, sub_zero, Pi.add_apply, hm'B.1, zero_add, Pi.single_eq_same, abs_le]
          omega
        · rw [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.single_eq_of_ne hir, add_zero]
          exact hm'B.2 i hir
      · have hi₀_ne : i₀ ≠ r := fun h ↦ by subst h; simp [hm'B.1] at hi₀; omega
        have := hA_all i₀
        rw [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.single_eq_of_ne hi₀_ne, add_zero] at this
        omega
  have hp2 := norm_sum_riesz_slice_le hn l hC₁ hstep x r hMy_pos hfr hA hAB le_rfl sliceB
    Finset.Subset.rfl (by omega : -(B : ℤ) ≤ -((A + 1 : ℕ) : ℤ))
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hAB)
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega) fun m' hm' k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact hmem_S m' hm' (by rw [abs_of_neg (by omega)]; omega)
        (by rw [abs_of_neg (by omega)]; omega)
  have hp3 := norm_sum_riesz_slice_le hn l hC₁ hstep x r hMy_pos hfr hA hAB le_rfl sliceB
    Finset.Subset.rfl (by omega : ((A + 1 : ℕ) : ℤ) ≤ B)
    (by rw [abs_of_nonneg (by positivity)]; omega)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hAB) fun m' hm' k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact hmem_S m' hm' (by rw [abs_of_pos (by omega)]; omega)
        (by rw [abs_of_pos (by omega)]; omega)
  have h3 : 3 * ((4 * M_y)⁻¹ * (2 * 3 ^ (n - 1) * (A : ℝ)⁻¹ +
      (2 * (n : ℝ) * 3 ^ (n - 1) * C₁) * (A : ℝ)⁻¹)) =
      rieszOuterConst n C₁ * (M_y⁻¹ * (A : ℝ)⁻¹) := by unfold rieszOuterConst; ring
  rw [sum_sdiff_cube_fiber r hAB, ← h3]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith [hp1, hp2, hp3])

private lemma norm_sum_riesz_inner_le {n : ℕ} (hn : 1 ≤ n) (l : Fin n) {K : ℕ}
    (y : Fin n → ℝ) {M_y : ℝ} (hMy_nn : 0 ≤ M_y) (hy : ∀ i, |y i| ≤ M_y)
    (hMK : M_y * (K : ℝ) ≤ 1 / 2) :
    ‖∑ m ∈ MeasureTheory.discreteSymmCube 0 K,
        discreteRieszKernel n l m * UnitAddTorus.mFourier m (fun i ↦ (y i : UnitAddCircle))‖ ≤
      2 * Real.pi * (n : ℝ) ^ 2 * 3 ^ (n - 1) := by
  let x : UnitAddTorus (Fin n) := fun i ↦ (y i : UnitAddCircle)
  let C := MeasureTheory.discreteSymmCube (0 : Fin n → ℤ) K
  have hC_neg : ∀ m ∈ C, -m ∈ C := fun m hm ↦ by
    rw [MeasureTheory.mem_discreteSymmCube_iff_abs] at hm ⊢; intro i; simpa using hm i
  have hsum_neg : ∑ m ∈ C, discreteRieszKernel n l m * UnitAddTorus.mFourier m x =
      ∑ m ∈ C, -discreteRieszKernel n l m * UnitAddTorus.mFourier (-m) x :=
    Finset.sum_bij (fun m _ ↦ -m) hC_neg (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun m hm ↦ ⟨-m, hC_neg m hm, neg_neg m⟩) fun m _ ↦ by
        rw [discreteRieszKernel_neg, neg_neg, neg_neg]
  have htwice : (2 : ℂ) * ∑ m ∈ C, discreteRieszKernel n l m * UnitAddTorus.mFourier m x =
      ∑ m ∈ C, discreteRieszKernel n l m * (UnitAddTorus.mFourier m x -
        UnitAddTorus.mFourier (-m) x) := by
    rw [two_mul]; conv_lhs => rhs; rw [hsum_neg]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hm_exp : ∀ q : Fin n → ℤ, UnitAddTorus.mFourier q x =
      Complex.exp (Complex.I * (2 * Real.pi * ∑ i, (q i : ℝ) * y i : ℝ)) := fun q ↦ by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, x, fourier_coe_apply, ← Complex.exp_sum]
    congr 1; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_bd : ∀ m : Fin n → ℤ, ‖UnitAddTorus.mFourier m x - UnitAddTorus.mFourier (-m) x‖ ≤
      4 * Real.pi * M_y * ∑ i : Fin n, |(m i : ℝ)| := fun m ↦ by
    let θ : ℝ := 2 * Real.pi * ∑ i, (m i : ℝ) * y i
    have hθ_neg : 2 * Real.pi * ∑ i, ((-m) i : ℝ) * y i = -θ := by
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, θ]
    rw [hm_exp m, hm_exp (-m), hθ_neg]
    have h1 := norm_sub_le (Complex.exp (Complex.I * (θ : ℂ)) - 1)
      (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) - 1)
    simp only [sub_sub_sub_cancel_right] at h1
    have ha := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -θ)
    simp only [Real.norm_eq_abs, abs_neg] at ha hb
    have hsum_y : |∑ i, (m i : ℝ) * y i| ≤ (∑ i, |(m i : ℝ)|) * M_y :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm)
    have h3 : |θ| ≤ 2 * Real.pi * M_y * ∑ i : Fin n, |(m i : ℝ)| := by
      dsimp only [θ]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (mul_le_mul_of_nonneg_left hsum_y (by positivity)).trans_eq (by ring)
    linarith [h1]
  have hC_sub : C ⊆ insert (0 : Fin n → ℤ) ((Finset.Icc 1 K).biUnion (linfShell n)) := fun m hm ↦ by
    by_cases hm0 : m = 0; · simp [hm0]
    obtain ⟨hj1, hjK, _, hmem⟩ := mem_linfShell_sup hm0
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨hj1, hjK K hm⟩,
      hmem⟩)
  have hsum_bd : ∑ m ∈ C, ‖discreteRieszKernel n l m‖ * ∑ i : Fin n, |(m i : ℝ)| ≤
      2 * (n : ℝ) ^ 2 * 3 ^ (n - 1) * (K : ℝ) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hC_sub
      (f := fun m ↦ ‖discreteRieszKernel n l m‖ * ∑ i : Fin n, |(m i : ℝ)|) fun _ _ _ ↦ by
      positivity
    have h0_rm : ∑ m ∈ insert (0 : Fin n → ℤ) ((Finset.Icc 1 K).biUnion (linfShell n)),
          ‖discreteRieszKernel n l m‖ * ∑ i : Fin n, |(m i : ℝ)| ≤
        ∑ j ∈ Finset.Icc 1 K, ∑ m ∈ linfShell n j,
          ‖discreteRieszKernel n l m‖ * ∑ i : Fin n, |(m i : ℝ)| := by
      rw [← Finset.sum_biUnion (pairwiseDisjoint_linfShell n _)]
      by_cases h0 : (0 : Fin n → ℤ) ∈ (Finset.Icc 1 K).biUnion (linfShell n)
      · rw [Finset.insert_eq_of_mem h0]
      · rw [Finset.sum_insert h0]; simp
    refine hsub.trans (h0_rm.trans ?_)
    have hj_bd : ∀ j ∈ Finset.Icc 1 K,
        ∑ m ∈ linfShell n j, ‖discreteRieszKernel n l m‖ * ∑ i : Fin n, |(m i : ℝ)| ≤
        2 * (n : ℝ) ^ 2 * 3 ^ (n - 1) := fun j hj ↦ by
      have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_real : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
      have hterm : ∀ m ∈ linfShell n j, ‖discreteRieszKernel n l m‖ * ∑ i : Fin n, |(m i : ℝ)| ≤
          (n : ℝ) * (j : ℝ) * (j : ℝ) ^ (-(n : ℝ)) := fun m hm ↦ by
        obtain ⟨hnorm, hne, hcoord⟩ := mem_linfShell_props hj_pos hm
        rw [mul_comm ((n : ℝ) * (j : ℝ))]
        exact mul_le_mul ((norm_discreteRieszKernel_le l hne).trans
          (Real.rpow_le_rpow_of_nonpos hj_real hnorm (by simp)))
          ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])) (by positivity) (by positivity)
      have hm_le : ∑ m ∈ linfShell n j, ‖discreteRieszKernel n l m‖ * ∑ i : Fin n, |(m i : ℝ)| ≤
          ((linfShell n j).card : ℝ) * ((n : ℝ) * (j : ℝ) * (j : ℝ) ^ (-(n : ℝ))) :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      refine hm_le.trans ((mul_le_mul_of_nonneg_right (card_linfShell_le hj_pos)
        (by positivity)).trans_eq ?_)
      have hpow : (j : ℝ) ^ (n - 1) * (j : ℝ) * (j : ℝ) ^ (-(n : ℝ)) = 1 := by
        rw [← Real.rpow_natCast (j : ℝ) (n - 1)]
        conv_lhs => lhs; rhs; rw [← Real.rpow_one (j : ℝ)]
        rw [← Real.rpow_add hj_real, ← Real.rpow_add hj_real, Nat.cast_sub hn, Nat.cast_one,
          show ((n : ℝ) - 1) + 1 + -(n : ℝ) = 0 by ring, Real.rpow_zero]
      calc (2 * (n : ℝ) * 3 ^ (n - 1) * (j : ℝ) ^ (n - 1)) *
            ((n : ℝ) * (j : ℝ) * (j : ℝ) ^ (-(n : ℝ)))
          = 2 * (n : ℝ) ^ 2 * 3 ^ (n - 1) *
              ((j : ℝ) ^ (n - 1) * (j : ℝ) * (j : ℝ) ^ (-(n : ℝ))) := by ring
        _ = 2 * (n : ℝ) ^ 2 * 3 ^ (n - 1) := by rw [hpow, mul_one]
    exact (Finset.sum_le_sum hj_bd).trans_eq (by simp [Finset.sum_const, Nat.card_Icc, mul_comm])
  have hsum1 : ∑ m ∈ C, ‖discreteRieszKernel n l m *
      (UnitAddTorus.mFourier m x - UnitAddTorus.mFourier (-m) x)‖ ≤
      4 * Real.pi * M_y * ∑ m ∈ C, ‖discreteRieszKernel n l m‖ * ∑ i, |(m i : ℝ)| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hdiff_bd m) (norm_nonneg _)).trans_eq (by ring)
  have hnorm_twice : 2 * ‖∑ m ∈ C, discreteRieszKernel n l m * UnitAddTorus.mFourier m x‖ ≤
      4 * Real.pi * M_y * (2 * (n : ℝ) ^ 2 * 3 ^ (n - 1) * (K : ℝ)) := by
    conv_lhs => rw [← Complex.norm_ofNat]
    rw [← norm_mul, htwice]
    exact (norm_sum_le _ _).trans (hsum1.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity)))
  have hhalf : 2 * Real.pi * (M_y * (K : ℝ)) * (2 * (n : ℝ) ^ 2 * 3 ^ (n - 1)) ≤
      2 * Real.pi * (1 / 2) * (2 * (n : ℝ) ^ 2 * 3 ^ (n - 1)) := by gcongr
  linarith

private lemma torus_lift_coord {n : ℕ} (hn : 1 ≤ n) {x : UnitAddTorus (Fin n)} (hx : x ≠ 0) :
    ∃ (y : Fin n → ℝ) (r : Fin n),
      (∀ i, y i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) ∧ (fun i ↦ (y i : UnitAddCircle)) = x ∧
      0 < |y r| ∧ (∀ i, |y i| ≤ |y r|) ∧ 4 * |y r| ≤ ‖fourier 1 (x r) - 1‖ := by
  let b : Fin n → ℝ := fun _ ↦ -1 / 2
  let y0 := UnitAddTorus.measurableEquivPiIoc b x; let y : Fin n → ℝ := y0.1
  have hy_mem : ∀ i, y i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := fun i ↦ by
    have hi := y0.2 i; dsimp only [b] at hi; exact ⟨hi.1, by linarith [hi.2]⟩
  have hy_coe : (fun i ↦ (y i : UnitAddCircle)) = x :=
    (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply b y0).symm.trans
      ((UnitAddTorus.measurableEquivPiIoc b).symm_apply_apply x)
  obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |y i|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hyr_pos : 0 < |y r| := by
    by_contra h0; have h0' : |y r| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    apply hx; rw [← hy_coe]; ext i
    simp [abs_eq_zero.mp (le_antisymm ((hr_max i (Finset.mem_univ i)).trans h0'.le) (abs_nonneg _))]
  exact ⟨y, r, hy_mem, hy_coe, hyr_pos, fun i ↦ hr_max i (Finset.mem_univ i), by
    rw [show x r = (y r : UnitAddCircle) from (congrFun hy_coe r).symm]
    exact norm_fourier_one_sub_one_ge (hy_mem r)⟩

private lemma discreteRieszTruncSymbol_sub {n : ℕ} (l : Fin n) {A B : ℕ} (hAB : A ≤ B)
    (x : UnitAddTorus (Fin n)) : discreteRieszTruncSymbol n l B x -
      discreteRieszTruncSymbol n l A x =
      ∑ m ∈ MeasureTheory.discreteSymmCube 0 B \ MeasureTheory.discreteSymmCube 0 A,
        discreteRieszKernel n l m * UnitAddTorus.mFourier m x := by
  rw [discreteRieszTruncSymbol_eq_sum_cube, discreteRieszTruncSymbol_eq_sum_cube]
  exact (Finset.sum_sdiff_eq_sub (MeasureTheory.discreteSymmCube_mono (0 : Fin n → ℤ) hAB)).symm

/-- Uniform `L^∞` bound on the truncated discrete Riesz symbols `S_N` across `N` and `𝕋^n`. -/
theorem exists_norm_discreteRieszTruncSymbol_le (n : ℕ) (hn : 1 ≤ n) (l : Fin n) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (x : UnitAddTorus (Fin n)), ‖discreteRieszTruncSymbol n l N x‖ ≤
      C := by
  obtain ⟨C₁, hC₁, hstep⟩ := exists_norm_discreteRieszKernel_step_le n hn l
  let C : ℝ := 2 * Real.pi * (n : ℝ) ^ 2 * 3 ^ (n - 1) + 4 * rieszOuterConst n C₁
  have hC_outer : 0 ≤ rieszOuterConst n C₁ := by unfold rieszOuterConst; positivity
  have h_pos1 : 0 < 2 * Real.pi * (n : ℝ) ^ 2 * 3 ^ (n - 1) := by positivity
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, fun N x ↦ ?_⟩
  by_cases hx : x = 0; · subst hx; simp [hC_pos.le]
  obtain ⟨y, r, hy_mem, hy_coe, hyr_pos, hy_max, hfr⟩ := torus_lift_coord hn hx
  let M_y : ℝ := |y r|; have hMy_pos : 0 < M_y := hyr_pos
  have hMy_le : M_y ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hy_mem r).1], (hy_mem r).2⟩
  let R₁ : ℕ := Nat.floor (1 / (2 * M_y))
  have hR₁_ge1 : 1 ≤ R₁ := (Nat.le_floor_iff (by positivity)).mpr
    (by push_cast; exact (one_le_div (by positivity)).mpr (by linarith))
  have hMR_le : M_y * (R₁ : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hMy_pos.le).trans_eq
      (by field_simp [hMy_pos.ne'])
  have hMR_inv : M_y⁻¹ * (R₁ : ℝ)⁻¹ ≤ 4 := by
    have hlt := Nat.lt_floor_add_one (1 / (2 * M_y))
    have h2R : 1 / (2 * M_y) < 2 * (R₁ : ℝ) := by
      have : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁_ge1
      dsimp only [R₁] at *; linarith
    have := mul_lt_mul_of_pos_left h2R hMy_pos
    have hdiv : M_y * (1 / (2 * M_y)) = 1 / 2 := by field_simp [hMy_pos.ne']
    rw [← mul_inv, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  let K := min N R₁
  have hinner : ‖discreteRieszTruncSymbol n l K x‖ ≤ 2 * Real.pi * (n : ℝ) ^ 2 * 3 ^ (n - 1) := by
    rw [discreteRieszTruncSymbol_eq_sum_cube, ← hy_coe]
    exact norm_sum_riesz_inner_le hn l y hMy_pos.le hy_max
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right N R₁) hMy_pos.le).trans hMR_le)
  have houter : ‖discreteRieszTruncSymbol n l N x - discreteRieszTruncSymbol n l K x‖ ≤
      4 * rieszOuterConst n C₁ := by
    rw [discreteRieszTruncSymbol_sub l (min_le_left N R₁)]
    by_cases hNR : N ≤ R₁
    · rw [min_eq_left hNR, Finset.sdiff_self, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) hC_outer
    · push Not at hNR; rw [min_eq_right hNR.le]
      exact (norm_sum_riesz_outer_le hn l hC₁ hstep x r hMy_pos hfr hR₁_ge1 hNR.le).trans
        (by nlinarith)
  rw [show discreteRieszTruncSymbol n l N x = discreteRieszTruncSymbol n l K x +
    (discreteRieszTruncSymbol n l N x - discreteRieszTruncSymbol n l K x) by ring]
  exact (norm_add_le _ _).trans (add_le_add hinner houter)

/-- Pointwise Cauchy convergence of `N ↦ discreteRieszTruncSymbol n l N x` on `𝕋^n`. -/
theorem cauchySeq_discreteRieszTruncSymbol (n : ℕ) (hn : 1 ≤ n) (l : Fin n)
    (x : UnitAddTorus (Fin n)) : CauchySeq (fun N ↦ discreteRieszTruncSymbol n l N x) := by
  by_cases hx : x = 0; · subst hx; simp_rw [discreteRieszTruncSymbol_zero]; exact cauchySeq_const 0
  obtain ⟨C₁, hC₁, hstep⟩ := exists_norm_discreteRieszKernel_step_le n hn l
  obtain ⟨y, r, _, _, hyr_pos, _, hfr⟩ := torus_lift_coord hn hx
  let M_y : ℝ := |y r|; have hMy_pos : 0 < M_y := hyr_pos
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (rieszOuterConst n C₁ * M_y⁻¹ / ε)
  refine ⟨max N₀ 1, fun N₂ hN₂ N₁ hN₁ ↦ ?_⟩
  have hpair : ∀ {A B : ℕ}, max N₀ 1 ≤ A → A ≤ B →
      dist (discreteRieszTruncSymbol n l B x) (discreteRieszTruncSymbol n l A x) < ε := by
    intro A B hA_ge hAB; have hA1 : 1 ≤ A := (le_max_right N₀ 1).trans hA_ge
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    rw [dist_eq_norm, discreteRieszTruncSymbol_sub l hAB]
    have hdiv : rieszOuterConst n C₁ * M_y⁻¹ < ε * (A : ℝ) := by
      have := (div_lt_iff₀ hε).mp (hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hA_ge)))
      linarith [mul_comm (A : ℝ) ε]
    have hlt_eps : rieszOuterConst n C₁ * (M_y⁻¹ * (A : ℝ)⁻¹) < ε := by
      rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right hdiv (inv_pos.mpr hA_pos)).trans_eq
        (by field_simp [hA_pos.ne'])
    exact (norm_sum_riesz_outer_le hn l hC₁ hstep x r hMy_pos hfr hA1 hAB).trans_lt hlt_eps
  rcases le_total N₁ N₂ with h12 | h21
  · exact hpair hN₁ h12
  · rw [dist_comm]; exact hpair hN₂ h21

/-- Pointwise limit Fourier multiplier symbol of the discrete Riesz transform on `𝕋^n`. -/
@[expose] noncomputable def discreteRieszSymbol (n : ℕ) (l : Fin n)
    (x : UnitAddTorus (Fin n)) : ℂ := limUnder atTop (fun N ↦ discreteRieszTruncSymbol n l N x)

/-- Definitional unfolding of `discreteRieszSymbol`. -/
theorem discreteRieszSymbol_def (n : ℕ) (l : Fin n) (x : UnitAddTorus (Fin n)) :
    discreteRieszSymbol n l x = limUnder atTop (fun N ↦ discreteRieszTruncSymbol n l N x) := rfl

/-- Pointwise convergence of `discreteRieszTruncSymbol n l N x` to `discreteRieszSymbol n l x`. -/
theorem tendsto_discreteRieszTruncSymbol {n : ℕ} (hn : 1 ≤ n) (l : Fin n)
    (x : UnitAddTorus (Fin n)) :
    Tendsto (fun N ↦ discreteRieszTruncSymbol n l N x) atTop (𝓝 (discreteRieszSymbol n l x)) :=
  (cauchySeq_discreteRieszTruncSymbol n hn l x).tendsto_limUnder

/-- The limit discrete Riesz symbol vanishes at `0 : UnitAddTorus (Fin n)`. -/
@[simp] theorem discreteRieszSymbol_zero {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    discreteRieszSymbol n l 0 = 0 := by
  have ht := tendsto_discreteRieszTruncSymbol hn l 0
  simp only [discreteRieszTruncSymbol_zero] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Uniform bound `‖discreteRieszSymbol n l x‖ ≤ C` on `𝕋^n`. -/
theorem exists_norm_discreteRieszSymbol_le (n : ℕ) (hn : 1 ≤ n) (l : Fin n) :
    ∃ C > (0 : ℝ), ∀ x : UnitAddTorus (Fin n), ‖discreteRieszSymbol n l x‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_discreteRieszTruncSymbol_le n hn l
  exact ⟨C, hC, fun x ↦ le_of_tendsto (tendsto_discreteRieszTruncSymbol hn l x).norm
    (Eventually.of_forall fun N ↦ hbd N x)⟩

/-- Measurability of `discreteRieszSymbol n l` on `𝕋^n`. -/
theorem measurable_discreteRieszSymbol {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    Measurable (discreteRieszSymbol n l) :=
  measurable_of_tendsto_metrizable' atTop
    (fun N ↦ (continuous_discreteRieszTruncSymbol n l N).measurable)
    (tendsto_pi_nhds.mpr (tendsto_discreteRieszTruncSymbol hn l))

/-- Multivariate Fourier coefficients of `discreteRieszSymbol n l` equal `discreteRieszKernel`. -/
theorem mFourierCoeff_discreteRieszSymbol {n : ℕ} (hn : 1 ≤ n) (l : Fin n) (p : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (discreteRieszSymbol n l) p = discreteRieszKernel n l p := by
  obtain ⟨C, _, hbd⟩ := exists_norm_discreteRieszTruncSymbol_le n hn l
  have ht_int : Tendsto (fun N ↦ UnitAddTorus.mFourierCoeff (discreteRieszTruncSymbol n l N) p)
      atTop (𝓝 (UnitAddTorus.mFourierCoeff (discreteRieszSymbol n l) p)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (μ := torusMeasure n)
      (fun _ ↦ C) (fun N ↦ ((UnitAddTorus.mFourier (-p)).continuous.mul
        (continuous_discreteRieszTruncSymbol n l N)).aestronglyMeasurable) (integrable_const C)
      (fun N ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦
        tendsto_const_nhds.mul (tendsto_discreteRieszTruncSymbol hn l x))
    have hm : ‖UnitAddTorus.mFourier (-p) x‖ = 1 := by
      simp [UnitAddTorus.mFourier, norm_prod, fourier_apply]
    simpa [smul_eq_mul, norm_mul, hm] using hbd N x
  let N₀ := Finset.univ.sup fun i ↦ (p i).natAbs
  have hev : ∀ᶠ N in atTop,
      UnitAddTorus.mFourierCoeff (discreteRieszTruncSymbol n l N) p = discreteRieszKernel n l p :=
    eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      rw [mFourierCoeff_discreteRieszTruncSymbol, ite_eq_left_iff.mpr]
      intro hnot; exfalso; apply hnot; rw [MeasureTheory.mem_discreteSymmCube_iff_abs]
      intro i; simp only [Pi.zero_apply, sub_zero]
      have hi := (Finset.le_sup (f := fun i ↦ (p i).natAbs) (Finset.mem_univ i)).trans hN
      apply abs_le.mpr; omega⟩
  exact tendsto_nhds_unique ht_int ((tendsto_const_nhds (x := discreteRieszKernel n l p)).congr'
    (hev.mono fun _ h ↦ h.symm))

private lemma rieszMul_memLp_and_eLpNorm {n : ℕ} (hn : 1 ≤ n) (l : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x, ‖discreteRieszSymbol n l x‖ ≤ C) (f : Lp ℂ 2 (torusMeasure n)) :
    MemLp (fun x ↦ discreteRieszSymbol n l x * f x) 2 (torusMeasure n) ∧
      eLpNorm (fun x ↦ discreteRieszSymbol n l x * f x) 2 (torusMeasure n) ≤
        ENNReal.ofReal C * eLpNorm f 2 (torusMeasure n) := by
  have hm : AEStronglyMeasurable (fun x ↦ discreteRieszSymbol n l x * f x) (torusMeasure n) :=
    (measurable_discreteRieszSymbol hn l).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hpt : ∀ᵐ x ∂torusMeasure n,
      ‖discreteRieszSymbol n l x * f x‖ ≤ ‖(C • (f : UnitAddTorus (Fin n) → ℂ)) x‖ :=
    Eventually.of_forall fun x ↦ by
      rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
  exact ⟨((Lp.memLp f).const_smul C).mono hm hpt,
    (eLpNorm_mono_ae hm hpt).trans_eq (by rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hC])⟩

private noncomputable def rieszMulCLM {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    Lp ℂ 2 (torusMeasure n) →L[ℂ] Lp ℂ 2 (torusMeasure n) :=
  let C := Classical.choose (exists_norm_discreteRieszSymbol_le n hn l)
  let hC := Classical.choose_spec (exists_norm_discreteRieszSymbol_le n hn l)
  let mem := fun f ↦ (rieszMul_memLp_and_eLpNorm hn l hC.1.le hC.2 f).1
  LinearMap.mkContinuous
    { toFun := fun f ↦ (mem f).toLp (fun x ↦ discreteRieszSymbol n l x * f x)
      map_add' := fun f₁ f₂ ↦ Lp.ext (by
        filter_upwards [(mem (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add ((mem f₁).toLp _)
          ((mem f₂).toLp _), (mem f₁).coeFn_toLp, (mem f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂] with
          x hx1 hx2 h1 h2 hadd
        simp only [Pi.add_apply] at hx2 hadd; rw [hx1, hx2, h1, h2, hadd]; ring)
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(mem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((mem f).toLp _),
          (mem f).coeFn_toLp, Lp.coeFn_smul c f] with x hx1 hx2 hf1 hsm
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hx2 hsm ⊢
        rw [hx1, hx2, hf1, hsm]; ring) }
    C fun f ↦ by
      change ‖(mem f).toLp (fun x ↦ discreteRieszSymbol n l x * f x)‖ ≤ C * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have heLp : eLpNorm ((mem f).toLp (fun x ↦ discreteRieszSymbol n l x * f x)) 2
          (torusMeasure n) ≤ ENNReal.ofReal C * eLpNorm f 2 (torusMeasure n) := by
        rw [eLpNorm_congr_ae (mem f).coeFn_toLp]
        exact (rieszMul_memLp_and_eLpNorm hn l hC.1.le hC.2 f).2
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.memLp f).eLpNorm_lt_top.ne) heLp).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.1.le]

/-- Bounded discrete Riesz transform `R_l^d : ℓ²(ℤ^n) →L[ℂ] ℓ²(ℤ^n)` for `1 ≤ n`, defined via
multiplication by `discreteRieszSymbol n l` on `L²(𝕋^n)` conjugated by `mFourierBasis`. -/
noncomputable def discreteRieszTransform {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  (UnitAddTorus.mFourierBasis (d := Fin n)).repr.toLinearIsometry.toContinuousLinearMap.comp
    ((rieszMulCLM hn l).comp
      (UnitAddTorus.mFourierBasis (d := Fin n)).repr.symm.toLinearIsometry.toContinuousLinearMap)

/-- Fourier-coefficient representation of `discreteRieszTransform hn l a j`. -/
theorem discreteRieszTransform_def {n : ℕ} (hn : 1 ≤ n) (l : Fin n)
    (a : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (j : Fin n → ℤ) :
    discreteRieszTransform hn l a j = UnitAddTorus.mFourierCoeff (fun x ↦
      discreteRieszSymbol n l x *
        (UnitAddTorus.mFourierBasis.repr.symm a : UnitAddTorus (Fin n) → ℂ) x) j := by
  let hC := Classical.choose_spec (exists_norm_discreteRieszSymbol_le n hn l)
  change UnitAddTorus.mFourierBasis.repr
      (rieszMulCLM hn l (UnitAddTorus.mFourierBasis.repr.symm a)) j = _
  rw [UnitAddTorus.mFourierBasis_repr]
  exact integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl
    (rieszMul_memLp_and_eLpNorm hn l hC.1.le hC.2 _).1.coeFn_toLp)

/-- Action of `discreteRieszTransform` on a point mass `lp.single 2 k c`. -/
theorem discreteRieszTransform_single {n : ℕ} (hn : 1 ≤ n) (l : Fin n) (k : Fin n → ℤ) (c : ℂ)
    (j : Fin n → ℤ) :
    discreteRieszTransform hn l (lp.single 2 k c) j = c * discreteRieszKernel n l (j - k) := by
  have hsing : lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 k c =
      c • lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 k (1 : ℂ) := by
    ext i; simp [lp.single_apply, Pi.single_apply]
  rw [hsing, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, discreteRieszTransform_def,
    HilbertBasis.repr_symm_single, UnitAddTorus.coe_mFourierBasis]
  have hae : (fun x : UnitAddTorus (Fin n) ↦ UnitAddTorus.mFourier (-j) x •
      (discreteRieszSymbol n l x * (UnitAddTorus.mFourierLp 2 k : UnitAddTorus (Fin n) → ℂ) x))
      =ᵐ[torusMeasure n] fun x ↦ UnitAddTorus.mFourier (-(j -
        k)) x • discreteRieszSymbol n l x := by
    filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin n) 2 k] with x hx
    rw [smul_eq_mul, smul_eq_mul, hx, mul_left_comm (UnitAddTorus.mFourier (-j) x),
      ← UnitAddTorus.mFourier_add, show -j + k = -(j - k) by ext i; simp [sub_eq_add_neg, add_comm],
      mul_comm (discreteRieszSymbol n l x)]
  rw [show UnitAddTorus.mFourierCoeff (fun x ↦ discreteRieszSymbol n l x *
      (UnitAddTorus.mFourierLp 2 k : UnitAddTorus (Fin n) → ℂ) x) j =
      UnitAddTorus.mFourierCoeff (discreteRieszSymbol n l) (j - k) from integral_congr_ae hae,
    mFourierCoeff_discreteRieszSymbol hn l (j - k)]

/-- Unconditional summability of the discrete Riesz convolution series at coordinate `j`. -/
theorem hasSum_discreteRieszTransform_coord {n : ℕ} (hn : 1 ≤ n) (l : Fin n)
    (a : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (j : Fin n → ℤ) :
    HasSum (fun k ↦ discreteRieszKernel n l (j - k) * a k) (discreteRieszTransform hn l a j) := by
  let eval_j : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun b ↦ b j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun b ↦ by change ‖b j‖ ≤ 1 * ‖b‖; rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) b j
  let L : Lp ℂ 2 (torusMeasure n) →L[ℂ] ℂ := eval_j.comp
    ((UnitAddTorus.mFourierBasis (d := Fin n)).repr.toLinearIsometry.toContinuousLinearMap.comp
      (rieszMulCLM hn l))
  have hs := L.hasSum (UnitAddTorus.mFourierBasis.hasSum_repr_symm a)
  have heval_k : ∀ k : Fin n → ℤ,
      L (a k • UnitAddTorus.mFourierBasis k) = discreteRieszKernel n l (j - k) * a k := fun k ↦ by
    have h1 : L (UnitAddTorus.mFourierBasis k) =
        discreteRieszTransform hn l (lp.single 2 k 1) j := by
      change (UnitAddTorus.mFourierBasis.repr (rieszMulCLM hn l (UnitAddTorus.mFourierBasis k))) j =
        (UnitAddTorus.mFourierBasis.repr
          (rieszMulCLM hn l (UnitAddTorus.mFourierBasis.repr.symm (lp.single 2 k 1)))) j
      rw [HilbertBasis.repr_symm_single]
    rw [map_smul, h1, discreteRieszTransform_single hn l k 1 j, one_mul, smul_eq_mul, mul_comm]
  exact hs.congr_fun fun k ↦ (heval_k k).symm

/-- Convolution series formula `R_l^d a j = ∑' k, K_l (j - k) * a k` on `ℓ²(ℤ^n)`. -/
theorem discreteRieszTransform_apply_coord {n : ℕ} (hn : 1 ≤ n) (l : Fin n)
    (a : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (j : Fin n → ℤ) :
    discreteRieszTransform hn l a j = ∑' k, discreteRieszKernel n l (j - k) * a k :=
  (hasSum_discreteRieszTransform_coord hn l a j).tsum_eq.symm

/-- The discrete Riesz kernel `R_l^d δ_0` fails to lie in `ℓ¹(ℤ^n)`. -/
theorem not_summable_discreteRieszTransform_single_zero {n : ℕ} (hn : 1 ≤ n) (l : Fin n) :
    ¬ Summable fun j : Fin n → ℤ ↦ ‖discreteRieszTransform hn l (lp.single 2 0 (1 : ℂ)) j‖ := by
  rw [show (fun j : Fin n → ℤ ↦ ‖discreteRieszTransform hn l (lp.single 2 0 (1 : ℂ)) j‖) =
      fun j ↦ ‖discreteRieszKernel n l j‖ by
      ext j; rw [discreteRieszTransform_single hn l 0 1 j, one_mul, sub_zero]]
  intro hsum
  let S : ℕ → Finset (Fin n → ℤ) := fun r ↦ if r = 0 then ∅ else
    Fintype.piFinset fun i : Fin n ↦ if i = l then {(r : ℤ)} else Finset.Ico (0 : ℤ) (r : ℤ)
  have hS_disj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂) := fun r₁ r₂ hne ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro j hj₁ hj₂
    by_cases hr1 : r₁ = 0; · simp [S, hr1] at hj₁
    by_cases hr2 : r₂ = 0; · simp [S, hr2] at hj₂
    simp only [S, hr1, hr2, ↓reduceIte, Fintype.mem_piFinset] at hj₁ hj₂
    have h1 : j l = (r₁ : ℤ) := by simpa using hj₁ l
    have h2 : j l = (r₂ : ℤ) := by simpa using hj₂ l
    exact hne (by omega)
  have hS_card : ∀ r : ℕ, 1 ≤ r → (S r).card = r ^ (n - 1) := fun r hr ↦ by
    have hr0 : r ≠ 0 := by omega
    simp only [S, hr0, ↓reduceIte, Fintype.card_piFinset,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Finset.card_singleton, one_mul]
    have hprod : ∏ i ∈ Finset.univ.erase l,
        (if i = l then ({(r : ℤ)} : Finset ℤ) else Finset.Ico (0 : ℤ) (r : ℤ)).card =
        ∏ _i ∈ Finset.univ.erase l, r :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi, Int.card_Ico]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin]
  let c : ℝ := (√(n : ℝ) ^ (n + 1))⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hc_pos : 0 < c := by positivity
  have hg_ge : ∀ r : ℕ, c * (r : ℝ)⁻¹ ≤ ∑ j ∈ S r, ‖discreteRieszKernel n l j‖ := fun r ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr; · simp [S]
    have hr0 : r ≠ 0 := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hterm : ∀ j ∈ S r, c / (r : ℝ) ^ n ≤ ‖discreteRieszKernel n l j‖ := fun j hj ↦ by
      simp only [S, hr0, ↓reduceIte, Fintype.mem_piFinset] at hj
      have hjl : j l = (r : ℤ) := by simpa using hj l
      have hne : j ≠ 0 := fun h0 ↦ by subst h0; simp at hjl; omega
      have hnorm_le : discreteLatticeNorm j ≤ √(n : ℝ) * (r : ℝ) :=
        discreteLatticeNorm_le_sqrt_mul_of_forall_abs_le (by positivity) fun i ↦ by
          rcases eq_or_ne i l with rfl | hil; · simp [hjl]
          · have hi := hj i; simp only [hil, ↓reduceIte, Finset.mem_Ico] at hi
            rw [abs_of_nonneg (by exact_mod_cast hi.1)]; exact_mod_cast hi.2.le
      have hnorm_pos := discreteLatticeNorm_pos_iff.mpr hne
      have hpow_le : discreteLatticeNorm j ^ (n + 1) ≤ (√(n : ℝ) ^ (n + 1)) * (r : ℝ) ^ (n + 1) :=
        (pow_le_pow_left₀ hnorm_pos.le hnorm_le (n + 1)).trans_eq (mul_pow _ _ _)
      simp only [discreteRieszKernel_def, hne, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_pow, abs_of_pos hnorm_pos, hjl, Int.cast_natCast, abs_of_pos hr_pos]
      rw [show c / (r : ℝ) ^ n = (r : ℝ) / (√(n : ℝ) ^ (n + 1) * (r : ℝ) ^ (n + 1)) by
        dsimp only [c]; rw [pow_succ' (r : ℝ) n]; field_simp [hr_pos.ne']]; gcongr
    have h1 : c * (r : ℝ)⁻¹ = ∑ _j ∈ S r, (c / (r : ℝ) ^ n) := by
      rw [Finset.sum_const, nsmul_eq_mul, hS_card r hr]; push_cast
      rw [← Real.rpow_natCast (r : ℝ) (n - 1), div_eq_mul_inv, ← Real.rpow_natCast (r : ℝ) n,
        ← Real.rpow_neg hr_pos.le, ← mul_assoc, mul_comm ((r : ℝ) ^ ((n - 1 : ℕ) : ℝ)) c,
        mul_assoc, ← Real.rpow_add hr_pos, Nat.cast_sub hn, Nat.cast_one,
        show ((n : ℝ) - 1) + -(n : ℝ) = -1 by ring, Real.rpow_neg_one]
    exact h1 ▸ Finset.sum_le_sum hterm
  have hg_sum : Summable fun r ↦ ∑ j ∈ S r, ‖discreteRieszKernel n l j‖ :=
    summable_of_sum_le (fun r ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun u ↦ by
      rw [← Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ hS_disj hne]
      exact hsum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  exact Real.not_summable_natCast_inv (by
    simpa [hc_pos.ne'] using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hg_ge
      hg_sum).mul_left c⁻¹)

end RieszSymbolAndOperator

end PaperLib.BozaCarroDiscreteHardy
