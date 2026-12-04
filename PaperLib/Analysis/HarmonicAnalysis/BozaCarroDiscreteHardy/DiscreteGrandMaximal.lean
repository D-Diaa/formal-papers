/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomicHardy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.MeanInequalities

/-!
# Discrete Grand Maximal Function and Atomic Equivalence on `ℤ^n`

Grand maximal characterization of the discrete Hardy spaces `H^p(ℤ^n)` (`n ≥ 1`, `0 < p ≤ 1`,
`s ≥ ⌊n (p⁻¹ - 1)⌋`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Normalized smooth test kernels and discrete grand maximal function**:
   `PaperLib.BozaCarroDiscreteHardy.IsDiscreteSmoothTest`, bump kernel constructions
   (`PaperLib.BozaCarroDiscreteHardy.exists_pos_zero_isDiscreteSmoothTest`,
   `PaperLib.BozaCarroDiscreteHardy.exists_shifted_narrow_isDiscreteSmoothTest`), multiscale
   convolution
   `PaperLib.BozaCarroDiscreteHardy.discreteScaleConv`,
   `PaperLib.BozaCarroDiscreteHardy.discreteGrandMaximalENorm`,
   `PaperLib.BozaCarroDiscreteHardy.MemDiscreteGrandMaximal`, and pointwise/boundary-point `ℓ^∞`
   estimates.
2. **Forward embedding `H^{p, ∞, s}_{at}(ℤ^n) ↪ H^p_{max, s}(ℤ^n)`**:
   1D Lagrange Taylor remainder (`taylor_mean_remainder_lagrange`) along segments combined with
   atom moment annihilation and dyadic annulus summation.
3. **Non-degenerate and negative witnesses**:
   `PaperLib.BozaCarroDiscreteHardy.exists_nonzero_memDiscreteGrandMaximal` and
   `PaperLib.BozaCarroDiscreteHardy.not_memDiscreteGrandMaximal_single`.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.IsDiscreteSmoothTest`,
  `PaperLib.BozaCarroDiscreteHardy.discreteScaleConv`,
  `PaperLib.BozaCarroDiscreteHardy.discreteGrandMaximalENorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteGrandMaximal`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.exists_pos_zero_isDiscreteSmoothTest`,
  `PaperLib.BozaCarroDiscreteHardy.exists_shifted_narrow_isDiscreteSmoothTest`,
  `PaperLib.BozaCarroDiscreteHardy.norm_apply_le_mul_discreteGrandMaximal`,
  `PaperLib.BozaCarroDiscreteHardy.norm_apply_le_mul_discreteGrandMaximal_of_dist`,
  `PaperLib.BozaCarroDiscreteHardy.tsum_discreteGrandMaximalENorm_rpow_le_of_atom`,
  `PaperLib.BozaCarroDiscreteHardy.tsum_discreteGrandMaximalENorm_rpow_le_discreteAtomicHardyEPow`,
  `PaperLib.BozaCarroDiscreteHardy.eLpNorm_discreteGrandMaximal_le_mul_discreteAtomicHardyENorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteAtomicHardy.memDiscreteGrandMaximal`,
  `PaperLib.BozaCarroDiscreteHardy.exists_nonzero_memDiscreteGrandMaximal`,
  `PaperLib.BozaCarroDiscreteHardy.not_memDiscreteGrandMaximal_single`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal ContDiff Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Normalized Smooth Test Kernels and Discrete Grand Maximal Function -/

section GrandMaximal

/-- Normalized `C^{s+1}` smooth test kernel supported in `[-1, 1]^n` with all derivatives of
order `k ≤ s + 1` bounded in operator norm by `1`. -/
structure IsDiscreteSmoothTest (n s : ℕ) (φ : (Fin n → ℝ) → ℂ) : Prop where
  /-- Smoothness of order `s + 1` on `ℝ^n`. -/
  contDiff : ContDiff ℝ (s + 1 : ℕ) φ
  /-- Vanishing outside the open unit cube `(-1, 1)^n`. -/
  eq_zero_of_abs_ge_one : ∀ x : Fin n → ℝ, (∃ l : Fin n, 1 ≤ |x l|) → φ x = 0
  /-- Uniform operator-norm bound `‖D^k φ(x)‖ ≤ 1` for all `0 ≤ k ≤ s + 1`. -/
  norm_iteratedFDeriv_le : ∀ k : ℕ, k ≤ s + 1 → ∀ x : Fin n → ℝ, ‖iteratedFDeriv ℝ k φ x‖ ≤ 1

/-- Equivalence unfolding the defining conditions of `IsDiscreteSmoothTest`. -/
theorem isDiscreteSmoothTest_def {n s : ℕ} {φ : (Fin n → ℝ) → ℂ} :
    IsDiscreteSmoothTest n s φ ↔
      ContDiff ℝ (s + 1 : ℕ) φ ∧
      (∀ x : Fin n → ℝ, (∃ l : Fin n, 1 ≤ |x l|) → φ x = 0) ∧
      (∀ k : ℕ, k ≤ s + 1 → ∀ x : Fin n → ℝ, ‖iteratedFDeriv ℝ k φ x‖ ≤ 1) :=
  ⟨fun h ↦ ⟨h.contDiff, h.eq_zero_of_abs_ge_one, h.norm_iteratedFDeriv_le⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The identically zero function is a normalized smooth test kernel. -/
theorem isDiscreteSmoothTest_zero (n s : ℕ) :
    IsDiscreteSmoothTest n s (0 : (Fin n → ℝ) → ℂ) where
  contDiff := contDiff_zero_fun
  eq_zero_of_abs_ge_one _ _ := rfl
  norm_iteratedFDeriv_le k _ x := by
    change ‖iteratedFDeriv ℝ k (fun _ : Fin n → ℝ ↦ (0 : ℂ)) x‖ ≤ 1; simp

/-- Every normalized smooth test kernel is continuous. -/
theorem IsDiscreteSmoothTest.continuous {n s : ℕ} {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) : Continuous φ := hφ.contDiff.continuous

/-- Pointwise norm bound `‖φ x‖ ≤ 1` for any normalized smooth test kernel. -/
theorem IsDiscreteSmoothTest.norm_apply_le_one {n s : ℕ} {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) (x : Fin n → ℝ) : ‖φ x‖ ≤ 1 := by
  simpa [norm_iteratedFDeriv_zero] using hφ.norm_iteratedFDeriv_le 0 (Nat.zero_le _) x

/-- Scaling a normalized smooth test kernel by `c` with `‖c‖ ≤ 1` preserves `IsDiscreteSmoothTest`.
-/
theorem IsDiscreteSmoothTest.smul_of_norm_le_one {n s : ℕ} {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsDiscreteSmoothTest n s (c • φ) where
  contDiff := hφ.contDiff.const_smul c
  eq_zero_of_abs_ge_one x hx := by simp [hφ.eq_zero_of_abs_ge_one x hx]
  norm_iteratedFDeriv_le k hk x := by
    rw [iteratedFDeriv_const_smul_apply (hφ.contDiff.contDiffAt.of_le (by exact_mod_cast hk)),
      norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hφ.norm_iteratedFDeriv_le k hk x)

/-- Existence of a normalized smooth test kernel supported in `[-1, 1]^n` taking a strictly
positive real value at the origin, constructed from a product of 1D `ContDiffBump` functions. -/
theorem exists_pos_zero_isDiscreteSmoothTest (n s : ℕ) :
    ∃ φ : (Fin n → ℝ) → ℂ, IsDiscreteSmoothTest n s φ ∧ 0 < (φ 0).re ∧ (φ 0).im = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : (Fin n → ℝ) → ℂ := fun x ↦ ((∏ l : Fin n, b (x l) : ℝ) : ℂ)
  have hf_prod_cd : ContDiff ℝ (s + 1 : ℕ) (fun x : Fin n → ℝ ↦ ∏ l : Fin n, b (x l)) :=
    contDiff_prod (t := Finset.univ) fun l _ ↦
      ((b.contDiff (n := (s + 1 : ℕ))).of_le (by exact_mod_cast le_rfl)).comp
        (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l)
  have hf_cd : ContDiff ℝ (s + 1 : ℕ) f := Complex.ofRealCLM.contDiff.comp hf_prod_cd
  have hf_supp : ∀ x : Fin n → ℝ, (∃ l : Fin n, 1 ≤ |x l|) → f x = 0 := by
    rintro x ⟨l, hl⟩
    dsimp only [f]
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (b.zero_of_le_dist (by simpa [Real.dist_eq])),
      Complex.ofReal_zero]
  have hf_hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → ℝ) 1)
      fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l ↦ by
          by_contra hgt; push Not at hgt; exact hx (hf_supp x ⟨l, hgt.le⟩)
  obtain ⟨M₀, hM₀_nonneg, hM₀_le⟩ := hf_hcs.exists_bound_iteratedFDeriv_of_contDiff hf_cd
  let M : ℝ := max 1 M₀
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_left 1 M₀)
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hf0 : f 0 = 1 := by simp [f, hb0]
  refine ⟨(M⁻¹ : ℂ) • f, ?_, by simp [hf0, hMpos], by simp [hf0]⟩
  exact
    { contDiff := hf_cd.const_smul (M⁻¹ : ℂ)
      eq_zero_of_abs_ge_one := fun x hx ↦ by simp [hf_supp x hx]
      norm_iteratedFDeriv_le := fun k hk x ↦ by
        rw [iteratedFDeriv_const_smul_apply (hf_cd.contDiffAt.of_le (by exact_mod_cast hk)),
          norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
        exact (mul_le_mul_of_nonneg_left ((hM₀_le k hk x).trans (le_max_right 1 M₀))
          (inv_nonneg.mpr hMpos.le)).trans_eq (inv_mul_cancel₀ hMpos.ne') }

/-- Existence of a shifted narrow smooth test kernel supported inside the `ℓ^∞`-box
`{x | ∀ l, |x l - z₀ l| < r₀} ⊂ [-1, 1]^n`, with uniform quantitative value at `z₀`. -/
theorem exists_shifted_narrow_isDiscreteSmoothTest (n s : ℕ) :
    ∃ c > (0 : ℝ), ∀ (z₀ : Fin n → ℝ) (r₀ : ℝ),
      0 < r₀ → (∀ l : Fin n, |z₀ l| + r₀ ≤ 1) →
      ∃ φ : (Fin n → ℝ) → ℂ, IsDiscreteSmoothTest n s φ ∧
        c * (min 1 r₀) ^ (s + 1) ≤ (φ z₀).re ∧ (φ z₀).im = 0 ∧
        ∀ x : Fin n → ℝ, (∃ l : Fin n, r₀ ≤ |x l - z₀ l|) → φ x = 0 := by
  obtain ⟨ψ, hψ, hψ_re, hψ_im⟩ := exists_pos_zero_isDiscreteSmoothTest n s
  refine ⟨(ψ 0).re, hψ_re, fun z₀ r₀ hr₀ hz₀ ↦ ?_⟩
  let R : ℝ := max 1 r₀⁻¹
  have hR1 : 1 ≤ R := le_max_left 1 r₀⁻¹
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hRinv : R⁻¹ = min 1 r₀ := by
    rw [← inv_inv (min 1 r₀)]; congr 1; dsimp only [R]
    rcases le_total 1 r₀ with h | h
    · rw [min_eq_left h, inv_one, max_eq_left (inv_le_one_of_one_le₀ h)]
    · rw [min_eq_right h, max_eq_right ((one_le_inv₀ hr₀).mpr h)]
  let scale : ℝ := (R ^ (s + 1))⁻¹
  have hscale_pos : 0 < scale := by positivity
  let φ : (Fin n → ℝ) → ℂ := fun x ↦ (scale : ℂ) • ψ (R • (x - z₀))
  have hinner_cd : ContDiff ℝ (s + 1 : ℕ) (fun x : Fin n → ℝ ↦ ψ (R • (x - z₀))) :=
    hψ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul R)
  have hsupp_narrow : ∀ x : Fin n → ℝ, (∃ l : Fin n, r₀ ≤ |x l - z₀ l|) → φ x = 0 := by
    rintro x ⟨l, hl⟩
    have hge1 : 1 ≤ |(R • (x - z₀)) l| := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos hRpos]
      calc 1 = r₀⁻¹ * r₀ := (inv_mul_cancel₀ hr₀.ne').symm
        _ ≤ R * |x l - z₀ l| := mul_le_mul (le_max_right 1 r₀⁻¹) hl hr₀.le hRpos.le
    simp [φ, hψ.eq_zero_of_abs_ge_one _ ⟨l, hge1⟩]
  refine ⟨φ, ?_, ?_, ?_, hsupp_narrow⟩
  · refine
      { contDiff := hinner_cd.const_smul (scale : ℂ)
        eq_zero_of_abs_ge_one := fun x ⟨l, hl⟩ ↦ hsupp_narrow x ⟨l, by
          have := hz₀ l
          have htri : |x l| ≤ |x l - z₀ l| + |z₀ l| := by
            simpa [sub_add_cancel] using abs_add_le (x l - z₀ l) (z₀ l)
          linarith⟩
        norm_iteratedFDeriv_le := fun k hk x ↦ by
          let ψR : (Fin n → ℝ) → ℂ := fun u ↦ ψ (R • u)
          have hcomp : iteratedFDeriv ℝ k (fun z : Fin n → ℝ ↦ ψR (z - z₀)) x =
              R ^ k • iteratedFDeriv ℝ k ψ (R • (x - z₀)) := by
            rw [iteratedFDeriv_comp_sub]
            simp only [ψR,
              iteratedFDeriv_comp_const_smul R (hψ.contDiff.of_le (by exact_mod_cast hk))]
          change ‖iteratedFDeriv ℝ k (fun x : Fin n → ℝ ↦ (scale : ℂ) • ψR (x - z₀)) x‖ ≤ 1
          rw [iteratedFDeriv_const_smul_apply' (hinner_cd.contDiffAt.of_le (by exact_mod_cast hk)),
            hcomp, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos,
            Real.norm_eq_abs, abs_pow, abs_of_pos hRpos, ← mul_assoc]
          have hprod : scale * R ^ k ≤ 1 := (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hR1 hk) (inv_nonneg.mpr (pow_nonneg hRpos.le _))).trans_eq
              (inv_mul_cancel₀ (pow_ne_zero _ hRpos.ne'))
          exact (mul_le_mul hprod (hψ.norm_iteratedFDeriv_le k hk _) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul 1) }
  · have hsc : scale = (min 1 r₀) ^ (s + 1) := by dsimp only [scale]; rw [← inv_pow, hRinv]
    have hval : (φ z₀).re = (ψ 0).re * (min 1 r₀) ^ (s + 1) := by
      dsimp only [φ]
      rw [sub_self, smul_zero, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hsc, mul_comm]
    exact hval.ge
  · simp [φ, hψ_im]

/-- Multiscale discrete convolution `R^{-n} ∑_k φ((j - k)/R) b(k)`. -/
@[expose] noncomputable def discreteScaleConv {n : ℕ} (R : ℝ) (φ : (Fin n → ℝ) → ℂ)
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) : ℂ :=
  ((R ^ (-(n : ℝ)) : ℝ) : ℂ) * ∑' k : Fin n → ℤ, φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) * b k

/-- Definitional equation for `discreteScaleConv`. -/
theorem discreteScaleConv_def {n : ℕ} (R : ℝ) (φ : (Fin n → ℝ) → ℂ)
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteScaleConv R φ b j =
      ((R ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ∑' k : Fin n → ℤ, φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) * b k := rfl

private lemma discreteScaleConv_term_zero_of_notMem {n s : ℕ} {R : ℝ} (hR : 0 < R)
    {φ : (Fin n → ℝ) → ℂ} (hφ : IsDiscreteSmoothTest n s φ) (b : (Fin n → ℤ) → ℂ)
    {j k : Fin n → ℤ} (hk : k ∉ MeasureTheory.discreteSymmCube j (Nat.floor R)) :
    φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) * b k = 0 := by
  rw [MeasureTheory.mem_discreteSymmCube_iff_abs, not_forall] at hk
  obtain ⟨l, hl⟩ := hk; push Not at hl
  have habs : R ≤ |((j l - k l : ℤ) : ℝ)| := by
    have hc : ((Nat.floor R + 1 : ℤ) : ℝ) ≤ (|k l - j l| : ℝ) := by
      exact_mod_cast (by omega : (Nat.floor R : ℤ) + 1 ≤ |k l - j l|)
    exact (Nat.lt_floor_add_one R).le.trans (by simpa [abs_sub_comm] using hc)
  have hzero : φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) = 0 :=
    hφ.eq_zero_of_abs_ge_one _ ⟨l, by
      rw [abs_div, abs_of_pos hR]
      exact (one_le_div hR).mpr habs⟩
  rw [hzero, zero_mul]

/-- The series defining `discreteScaleConv R φ b j` is finitely supported, hence summable. -/
lemma discreteScaleConv_summable {n s : ℕ} {R : ℝ} (hR : 0 < R) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    Summable fun k : Fin n → ℤ ↦ φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) * b k :=
  summable_of_ne_finset_zero fun _ hk ↦ discreteScaleConv_term_zero_of_notMem hR hφ b hk

/-- Finite-sum formula for `discreteScaleConv` over the symmetric cube of radius `⌊R⌋`. -/
theorem discreteScaleConv_eq_sum {n s : ℕ} {R : ℝ} (hR : 0 < R) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteScaleConv R φ b j =
      ((R ^ (-(n : ℝ)) : ℝ) : ℂ) * ∑ k ∈ MeasureTheory.discreteSymmCube j (Nat.floor R),
        φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) * b k := by
  rw [discreteScaleConv_def]; congr 1
  exact tsum_eq_sum fun _ hk ↦ discreteScaleConv_term_zero_of_notMem hR hφ b hk

@[simp] theorem discreteScaleConv_zero {n : ℕ} (R : ℝ) (φ : (Fin n → ℝ) → ℂ) (j : Fin n → ℤ) :
    discreteScaleConv R φ 0 j = 0 := by simp [discreteScaleConv_def]

/-- Scalar homogeneity of `discreteScaleConv` in the sequence argument. -/
theorem discreteScaleConv_smul {n s : ℕ} {R : ℝ} (hR : 0 < R) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) (c : ℂ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteScaleConv R φ (c • b) j = c * discreteScaleConv R φ b j := by
  simp only [discreteScaleConv_eq_sum hR hφ, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum]

/-- Additivity of `discreteScaleConv` in the sequence argument. -/
theorem discreteScaleConv_add {n s : ℕ} {R : ℝ} (hR : 0 < R) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) (b₁ b₂ : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteScaleConv R φ (b₁ + b₂) j =
      discreteScaleConv R φ b₁ j + discreteScaleConv R φ b₂ j := by
  simp only [discreteScaleConv_eq_sum hR hφ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Negation invariance of `discreteScaleConv` in the sequence argument. -/
theorem discreteScaleConv_neg {n s : ℕ} {R : ℝ} (hR : 0 < R) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteScaleConv R φ (-b) j = -discreteScaleConv R φ b j := by
  rw [← neg_one_smul ℂ b, discreteScaleConv_smul hR hφ]; ring

/-- Extended discrete grand maximal function of order `s` on `ℤ^n`:
`M_s^* b(j) = sup_{φ ∈ IsDiscreteSmoothTest n s, R ≥ 1} ‖discreteScaleConv R φ b j‖ₑ`. -/
@[expose] noncomputable def discreteGrandMaximalENorm (n s : ℕ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ≥0∞ :=
  ⨆ (φ : (Fin n → ℝ) → ℂ) (_ : IsDiscreteSmoothTest n s φ) (R : {R : ℝ // 1 ≤ R}),
    ‖discreteScaleConv R.1 φ b j‖ₑ

/-- Definitional equation for `discreteGrandMaximalENorm`. -/
theorem discreteGrandMaximalENorm_def (n s : ℕ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteGrandMaximalENorm n s b j =
      ⨆ (φ : (Fin n → ℝ) → ℂ) (_ : IsDiscreteSmoothTest n s φ) (R : {R : ℝ // 1 ≤ R}),
        ‖discreteScaleConv R.1 φ b j‖ₑ := rfl

/-- Membership predicate for the discrete grand maximal Hardy space `H^p_{max, s}(ℤ^n)`. -/
@[expose] def MemDiscreteGrandMaximal (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) : Prop :=
  0 < p ∧ eLpNorm (discreteGrandMaximalENorm n s b) (ENNReal.ofReal p) Measure.count < ⊤

/-- Definitional equivalence unfolding `MemDiscreteGrandMaximal`. -/
theorem memDiscreteGrandMaximal_def (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    MemDiscreteGrandMaximal n p s b ↔
      0 < p ∧ eLpNorm (discreteGrandMaximalENorm n s b) (ENNReal.ofReal p) Measure.count < ⊤ :=
  Iff.rfl

/-- Explicit `ℓ^p` series formula for the `eLpNorm` of `discreteGrandMaximalENorm n s b`. -/
theorem eLpNorm_discreteGrandMaximalENorm_eq {n s : ℕ} {p : ℝ} (hp₀ : 0 < p)
    (b : (Fin n → ℤ) → ℂ) :
    eLpNorm (discreteGrandMaximalENorm n s b) (ENNReal.ofReal p) Measure.count =
      (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne'
    ENNReal.ofReal_ne_top (measurable_of_countable _).aestronglyMeasurable,
    lintegral_count, ENNReal.toReal_ofReal hp₀.le]
  rfl

/-- Series characterization of membership in `H^p_{max, s}(ℤ^n)`. -/
theorem memDiscreteGrandMaximal_iff {n s : ℕ} {p : ℝ} (b : (Fin n → ℤ) → ℂ) :
    MemDiscreteGrandMaximal n p s b ↔
      0 < p ∧ ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤ := by
  constructor
  · rintro ⟨hp₀, hlt⟩; refine ⟨hp₀, ?_⟩
    rw [eLpNorm_discreteGrandMaximalENorm_eq hp₀] at hlt
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp₀.le hlt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h1
  · rintro ⟨hp₀, hlt⟩; refine ⟨hp₀, ?_⟩
    rw [eLpNorm_discreteGrandMaximalENorm_eq hp₀]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hlt.ne

@[simp] theorem discreteGrandMaximalENorm_zero (n s : ℕ) (j : Fin n → ℤ) :
    discreteGrandMaximalENorm n s 0 j = 0 := by simp [discreteGrandMaximalENorm_def]

/-- The zero sequence belongs to `H^p_{max, s}(ℤ^n)` for every `p > 0`. -/
theorem memDiscreteGrandMaximal_zero (n s : ℕ) {p : ℝ} (hp₀ : 0 < p) :
    MemDiscreteGrandMaximal n p s 0 := by
  rw [memDiscreteGrandMaximal_iff]; refine ⟨hp₀, ?_⟩; simp [ENNReal.zero_rpow_of_pos hp₀]

/-- Positive homogeneity of `discreteGrandMaximalENorm` under scalar multiplication. -/
theorem discreteGrandMaximalENorm_smul (n s : ℕ) (c : ℂ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteGrandMaximalENorm n s (c • b) j = ‖c‖ₑ * discreteGrandMaximalENorm n s b j := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [discreteGrandMaximalENorm_def, discreteGrandMaximalENorm_def, ENNReal.mul_iSup]
    refine iSup_congr fun φ ↦ ?_
    by_cases hφ : IsDiscreteSmoothTest n s φ
    · rw [iSup_pos hφ, iSup_pos hφ, ENNReal.mul_iSup]
      exact iSup_congr fun R ↦ by
        rw [discreteScaleConv_smul (zero_lt_one.trans_le R.2) hφ, eNorm_mul]
    · simp [hφ]

/-- Negation invariance of `discreteGrandMaximalENorm`. -/
theorem discreteGrandMaximalENorm_neg (n s : ℕ) (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteGrandMaximalENorm n s (-b) j = discreteGrandMaximalENorm n s b j := by
  rw [← neg_one_smul ℂ b, discreteGrandMaximalENorm_smul]; simp

/-- Subadditivity of `discreteGrandMaximalENorm`. -/
theorem discreteGrandMaximalENorm_add_le (n s : ℕ) (b₁ b₂ : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteGrandMaximalENorm n s (b₁ + b₂) j ≤
      discreteGrandMaximalENorm n s b₁ j + discreteGrandMaximalENorm n s b₂ j := by
  rw [discreteGrandMaximalENorm_def]
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun R ↦ ?_
  rw [discreteScaleConv_add (zero_lt_one.trans_le R.2) hφ]
  exact (eNorm_add_le _ _).trans (add_le_add
    (le_iSup₂_of_le φ hφ (le_iSup (fun R' : {R : ℝ // 1 ≤ R} ↦ ‖discreteScaleConv R'.1 φ b₁ j‖ₑ) R))
    (le_iSup₂_of_le φ hφ (le_iSup (fun R' : {R : ℝ // 1 ≤
      R} ↦ ‖discreteScaleConv R'.1 φ b₂ j‖ₑ) R)))

/-- Closure of `H^p_{max, s}(ℤ^n)` under complex scalar multiplication. -/
theorem MemDiscreteGrandMaximal.smul {n s : ℕ} {p : ℝ} (c : ℂ) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteGrandMaximal n p s b) : MemDiscreteGrandMaximal n p s (c • b) := by
  rw [memDiscreteGrandMaximal_iff] at hb ⊢; refine ⟨hb.1, ?_⟩
  have heq : (fun j : Fin n → ℤ ↦ discreteGrandMaximalENorm n s (c • b) j ^ p) =
      fun j ↦ ‖c‖ₑ ^ p * discreteGrandMaximalENorm n s b j ^ p := funext fun j ↦ by
    rw [discreteGrandMaximalENorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hb.1.le]
  rw [heq, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hb.1.le eNorm_ne_top) hb.2

/-- Closure of `H^p_{max, s}(ℤ^n)` under pointwise addition when `p ≤ 1`. -/
theorem MemDiscreteGrandMaximal.add {n s : ℕ} {p : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (hb₁ : MemDiscreteGrandMaximal n p s b₁) (hb₂ : MemDiscreteGrandMaximal n p s b₂)
    (hp₁ : p ≤ 1) : MemDiscreteGrandMaximal n p s (b₁ + b₂) := by
  rw [memDiscreteGrandMaximal_iff] at hb₁ hb₂ ⊢
  refine ⟨hb₁.1, (tsum_le_tsum fun j ↦
    (ENNReal.rpow_le_rpow (discreteGrandMaximalENorm_add_le n s b₁ b₂ j) hb₁.1.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hb₁.1.le hp₁)).trans_lt ?_⟩
  rw [tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hb₁.2, hb₂.2⟩

/-- Closure of `H^p_{max, s}(ℤ^n)` under pointwise negation. -/
theorem MemDiscreteGrandMaximal.neg {n s : ℕ} {p : ℝ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteGrandMaximal n p s b) : MemDiscreteGrandMaximal n p s (-b) := by
  rw [memDiscreteGrandMaximal_def] at hb ⊢
  rwa [show discreteGrandMaximalENorm n s (-b) = discreteGrandMaximalENorm n s b from
    funext fun j ↦ discreteGrandMaximalENorm_neg n s b j]

/-- Closure of `H^p_{max, s}(ℤ^n)` under pointwise subtraction when `p ≤ 1`. -/
theorem MemDiscreteGrandMaximal.sub {n s : ℕ} {p : ℝ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (hb₁ : MemDiscreteGrandMaximal n p s b₁) (hb₂ : MemDiscreteGrandMaximal n p s b₂)
    (hp₁ : p ≤ 1) : MemDiscreteGrandMaximal n p s (b₁ - b₂) := by
  rw [sub_eq_add_neg]; exact hb₁.add hb₂.neg hp₁

private lemma norm_apply_le_mul_discreteGrandMaximal_within (n s : ℕ) (B : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ 0 < C ∧ ∀ (b : (Fin n → ℤ) → ℂ) (j y : Fin n → ℤ),
      (∀ l : Fin n, |(j l - y l : ℝ)| ≤ B) →
      ‖b j‖ₑ ≤ C * discreteGrandMaximalENorm n s b y := by
  obtain ⟨c, hc_pos, hnarrow⟩ := exists_shifted_narrow_isDiscreteSmoothTest n s
  let R : ℝ := 2 * max 1 B
  have hR1 : 1 ≤ R := by have := le_max_left 1 B; linarith
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  let r₀ : ℝ := R⁻¹
  have hr₀ : 0 < r₀ := inv_pos.mpr hRpos
  have hr₀1 : min 1 r₀ = r₀ := min_eq_right (inv_le_one_of_one_le₀ hR1)
  have hc_min : 0 < c * r₀ ^ (s + 1) := mul_pos hc_pos (pow_pos hr₀ _)
  let C_real : ℝ := R ^ (n : ℝ) / (c * r₀ ^ (s + 1))
  have hC_pos : 0 < C_real := div_pos (Real.rpow_pos_of_pos hRpos n) hc_min
  refine ⟨ENNReal.ofReal C_real, ENNReal.ofReal_ne_top, ENNReal.ofReal_pos.mpr hC_pos,
    fun b j y hdist ↦ ?_⟩
  let z₀ : Fin n → ℝ := fun l ↦ ((y l - j l : ℤ) : ℝ) / R
  have hz₀ : ∀ l : Fin n, |z₀ l| + r₀ ≤ 1 := fun l ↦ by
    have hdl : |((y l - j l : ℤ) : ℝ)| ≤ max 1 B := by
      rw [show ((y l - j l : ℤ) : ℝ) = -(j l - y l : ℝ) by push_cast; ring, abs_neg]
      exact (hdist l).trans (le_max_right 1 B)
    have h1 : |z₀ l| ≤ 1 / 2 := by
      dsimp only [z₀]; rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
      exact hdl.trans_eq (by dsimp only [R]; ring)
    have h2 : r₀ ≤ 1 / 2 := by
      dsimp only [r₀]; rw [inv_le_iff_one_le_mul₀ hRpos]; linarith [le_max_left 1 B]
    linarith
  obtain ⟨φ, hφ, hφ_re, _, hφ_narrow⟩ := hnarrow z₀ r₀ hr₀ hz₀
  rw [hr₀1] at hφ_re
  have hconv : discreteScaleConv R φ b y = ((R ^ (-(n : ℝ)) : ℝ) : ℂ) * (φ z₀ * b j) := by
    rw [discreteScaleConv_eq_sum hRpos hφ]; congr 1
    refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj_not ↦ ?_)
    · obtain ⟨l, hl⟩ : ∃ l : Fin n, j l ≠ k l := by
        by_contra hall; push Not at hall; exact hkj (funext hall).symm
      have hge_r₀ : r₀ ≤ |((y l - k l : ℤ) : ℝ) / R - z₀ l| := by
        rw [show ((y l - k l : ℤ) : ℝ) / R - z₀ l = ((j l - k l : ℤ) : ℝ) / R by
            dsimp only [z₀]; push_cast; ring, abs_div, abs_of_pos hRpos]
        have h1_le : (1 : ℝ) ≤ |((j l - k l : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hl)
        dsimp only [r₀]; rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right h1_le hRpos.le
      rw [hφ_narrow _ ⟨l, hge_r₀⟩, zero_mul]
    · exfalso; apply hj_not; rw [MeasureTheory.mem_discreteSymmCube_iff_abs]; intro l
      have h1 : |((j l - y l : ℤ) : ℝ)| ≤ max 1 B := by
        push_cast; exact (hdist l).trans (le_max_right 1 B)
      have h3 : (|j l - y l| : ℝ) < R := by
        have hlt : |((j l - y l : ℤ) : ℝ)| < R :=
          h1.trans_lt (by dsimp only [R]; linarith [le_max_left 1 B])
        exact_mod_cast hlt
      by_contra hgt; push Not at hgt
      have h5 : ((Nat.floor R : ℝ) + 1) ≤ (|j l - y l| : ℝ) := by
        exact_mod_cast (by omega : (Nat.floor R : ℤ) + 1 ≤ |j l - y l|)
      linarith [Nat.lt_floor_add_one R]
  have hgm : ‖discreteScaleConv R φ b y‖ₑ ≤ discreteGrandMaximalENorm n s b y :=
    le_iSup₂_of_le φ hφ
      (le_iSup (fun R' : {R : ℝ // 1 ≤ R} ↦ ‖discreteScaleConv R'.1 φ b y‖ₑ) ⟨R, hR1⟩)
  have hreal_bound : ‖b j‖ ≤ C_real * ‖discreteScaleConv R φ b y‖ := by
    rw [hconv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hRpos _), Real.rpow_neg hRpos.le n]
    have h1 : c * r₀ ^ (s + 1) * ‖b j‖ ≤ ‖φ z₀‖ * ‖b j‖ :=
      mul_le_mul_of_nonneg_right (hφ_re.trans (Complex.re_le_norm _)) (norm_nonneg _)
    calc ‖b j‖ = R ^ (n : ℝ) * (c * r₀ ^ (s + 1))⁻¹ *
            ((R ^ (n : ℝ))⁻¹ * (c * r₀ ^ (s + 1) * ‖b j‖)) := by
          field_simp [hc_min.ne', (Real.rpow_pos_of_pos hRpos n).ne']
      _ ≤ C_real * ((R ^ (n : ℝ))⁻¹ * (‖φ z₀‖ * ‖b j‖)) := by
          dsimp only [C_real]; rw [div_eq_mul_inv]; gcongr
  calc ‖b j‖ₑ = ENNReal.ofReal ‖b j‖ := (ofReal_norm (b j)).symm
    _ ≤ ENNReal.ofReal (C_real * ‖discreteScaleConv R φ b y‖) :=
        ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal C_real * ‖discreteScaleConv R φ b y‖ₑ := by
        rw [ENNReal.ofReal_mul hC_pos.le, ofReal_norm]
    _ ≤ ENNReal.ofReal C_real * discreteGrandMaximalENorm n s b y :=
        mul_le_mul_of_nonneg_left hgm bot_le

/-- Pointwise dominance `‖b j‖ₑ ≤ C(n, s) * M_s^* b(j)`. -/
theorem norm_apply_le_mul_discreteGrandMaximal (n s : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ 0 < C ∧ ∀ (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ),
      ‖b j‖ₑ ≤ C * discreteGrandMaximalENorm n s b j := by
  obtain ⟨C, hCtop, hCpos, hC⟩ := norm_apply_le_mul_discreteGrandMaximal_within n s 0
  exact ⟨C, hCtop, hCpos, fun b j ↦ hC b j j fun l ↦ by simp⟩

/-- Boundary-point bound: if `j, y : Fin n → ℤ` satisfy `dist_∞(j, y) ≤ B`, then
`‖b j‖ₑ ≤ C(n, s, B) * M_s^* b(y)`. -/
theorem norm_apply_le_mul_discreteGrandMaximal_of_dist (n s : ℕ) (B : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ 0 < C ∧ ∀ (b : (Fin n → ℤ) → ℂ) (j y : Fin n → ℤ),
      (∀ l : Fin n, |(j l - y l : ℝ)| ≤ B) →
      ‖b j‖ₑ ≤ C * discreteGrandMaximalENorm n s b y := by
  obtain ⟨C, hCtop, hCpos, hC⟩ := norm_apply_le_mul_discreteGrandMaximal_within n s B
  exact ⟨C, hCtop, hCpos, fun b j y hdist ↦ hC b j y hdist⟩

end GrandMaximal

/-! ### 2. Forward Embedding `H^{p, ∞, s}_{at}(ℤ^n) ↪ H^p_{max, s}(ℤ^n)` -/

section ForwardEmbedding

private lemma iteratedDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E} {N : ℕ}
    (hg : ContDiff ℝ N g) {m : ℕ} (hm : m ≤ N) (t : ℝ) :
    iteratedDeriv m (fun τ ↦ L (g τ)) t = L (iteratedDeriv m g t) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv m (fun τ ↦ L (g τ)) = fun τ ↦ L (iteratedDeriv m g τ) from
        funext fun τ ↦ ih (Nat.le_of_succ_le hm) τ]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      ((hg.differentiable_iteratedDeriv m
        (by exact_mod_cast (by omega : m < N))) t).hasDerivAt).deriv

private lemma iteratedDeriv_comp_affine {n s : ℕ} {φ : (Fin n → ℝ) → ℂ}
    (hφ : ContDiff ℝ (s + 1 : ℕ) φ) (x₀ v : Fin n → ℝ) {m : ℕ} (hm : m ≤ s + 1) (t : ℝ) :
    iteratedDeriv m (fun τ : ℝ ↦ φ (x₀ + τ • v)) t =
      iteratedFDeriv ℝ m φ (x₀ + t • v) (fun _ ↦ v) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun τ : ℝ ↦ φ (x₀ + τ • v)) =
        fun τ ↦ iteratedFDeriv ℝ m φ (x₀ + τ • v) (fun _ ↦ v) from
        funext fun τ ↦ ih (Nat.le_of_succ_le hm) τ]
    let evalV : ((Fin n → ℝ) [×m]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Fin n → ℝ) ℂ (fun _ ↦ v)
    have hφ_at : DifferentiableAt ℝ (iteratedFDeriv ℝ m φ) (x₀ + t • v) :=
      hφ.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : m < s + 1)) (x₀ + t • v)
    have hseg : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    have hf : deriv (fun τ ↦ iteratedFDeriv ℝ m φ (x₀ + τ • v) (fun _ ↦ v)) t =
        (fderiv ℝ (iteratedFDeriv ℝ m φ) (x₀ + t • v) v) (fun _ ↦ v) :=
      (evalV.hasFDerivAt.comp_hasDerivAt t (hφ_at.hasFDerivAt.comp_hasDerivAt t hseg)).deriv
    rw [hf, iteratedFDeriv_succ_apply_left (fun _ : Fin (m + 1) ↦ v)]
    rfl

private lemma segment_taylor_approx {n s : ℕ} {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsDiscreteSmoothTest n s φ) (x₀ v : Fin n → ℝ) {M : ℝ} (hv : ‖v‖ ≤ M) :
    ‖φ (x₀ + v) - ∑ m ∈ Finset.range (s + 1),
        (((Nat.factorial m : ℝ))⁻¹ • iteratedFDeriv ℝ m φ x₀ (fun _ ↦ v))‖ ≤
      2 * M ^ (s + 1) / (Nat.factorial (s + 1) : ℝ) := by
  let g : ℝ → ℂ := fun t ↦ φ (x₀ + t • v)
  have hg_cd : ContDiff ℝ (s + 1 : ℕ) g :=
    hφ.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  let P : ℂ := ∑ m ∈ Finset.range (s + 1),
    ((Nat.factorial m : ℝ)⁻¹ • iteratedFDeriv ℝ m φ x₀ (fun _ ↦ v))
  have htay : ∀ (L : ℂ →L[ℝ] ℝ),
      taylorWithinEval (fun t ↦ L (g t)) s (uIcc (0 : ℝ) 1) 0 1 = L P := fun L ↦ by
    have hL_cd : ContDiff ℝ (s + 1 : ℕ) (fun t ↦ L (g t)) := L.contDiff.comp hg_cd
    rw [taylor_within_apply]; simp only [sub_zero, one_pow, mul_one, P, map_sum, map_smul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcd_m : ContDiffAt ℝ m (fun t ↦ L (g t)) 0 :=
      (hL_cd.of_le (by exact_mod_cast (hm_le.trans (Nat.le_succ s)))).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one) hcd_m left_mem_uIcc,
      iteratedDeriv_comp_clm L hg_cd (hm_le.trans (Nat.le_succ s)) 0,
      iteratedDeriv_comp_affine hφ.contDiff x₀ v (hm_le.trans (Nat.le_succ s)) 0, smul_eq_mul]
    congr 1; simp
  have hlag : ∀ (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 →
      |L (φ (x₀ + v) - P)| ≤ M ^ (s + 1) / (Nat.factorial (s + 1) : ℝ) := fun L hL ↦ by
    have hL_cd : ContDiff ℝ (s + 1 : ℕ) (fun t ↦ L (g t)) := L.contDiff.comp hg_cd
    obtain ⟨t₀, ht₀, hrem⟩ := taylor_mean_remainder_lagrange zero_ne_one
      (hL_cd.contDiffOn.of_le (by exact_mod_cast Nat.le_succ s))
      ((hL_cd.contDiffOn.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self s)
        (uniqueDiffOn_uIcc zero_ne_one)).mono Ioo_subset_Icc_self)
    rw [map_sub, show L (φ (x₀ + v)) = L (g 1) by simp [g], ← htay L, hrem, sub_zero, one_pow,
      mul_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (s + 1) : ℝ))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
        hL_cd.contDiffAt (Ioo_subset_Icc_self ht₀),
      iteratedDeriv_comp_clm L hg_cd le_rfl t₀,
      iteratedDeriv_comp_affine hφ.contDiff x₀ v le_rfl t₀]
    have h1 := L.le_opNorm (iteratedFDeriv ℝ (s + 1) φ (x₀ + t₀ • v) (fun _ ↦ v))
    have h2 := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ (s + 1) φ (x₀ + t₀ • v)) (fun _ ↦ v)
    have h4 : ∏ _i : Fin (s + 1), ‖v‖ ≤ M ^ (s + 1) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hv _
    exact h1.trans ((mul_le_mul hL (h2.trans (mul_le_mul (hφ.norm_iteratedFDeriv_le (s + 1)
      le_rfl _) h4 (by positivity) zero_le_one)) (norm_nonneg _) zero_le_one).trans_eq (by ring))
  calc ‖φ (x₀ + v) - P‖ ≤ |(φ (x₀ + v) - P).re| + |(φ (x₀ + v) - P).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ M ^ (s + 1) / (Nat.factorial (s + 1) : ℝ) + M ^ (s + 1) / (Nat.factorial (s + 1) : ℝ) :=
        add_le_add (hlag Complex.reCLM Complex.reCLM_norm.le)
          (hlag Complex.imCLM Complex.imCLM_norm.le)
    _ = 2 * M ^ (s + 1) / (Nat.factorial (s + 1) : ℝ) := by ring

private lemma segment_taylor_mem_polySubmodule {n s : ℕ} (φ : (Fin n → ℝ) → ℂ)
    (x₀ c₀ : Fin n → ℝ) (R : ℝ) :
    (fun k : Fin n → ℤ ↦ ∑ m ∈ Finset.range (s + 1), ((Nat.factorial m : ℝ)⁻¹ •
      iteratedFDeriv ℝ m φ x₀ (fun _ ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R))) ∈ polySubmodule n s := by
  classical
  have hfun_sum :
      (fun k : Fin n → ℤ ↦ ∑ m ∈ Finset.range (s + 1), ((Nat.factorial m : ℝ)⁻¹ •
        iteratedFDeriv ℝ m φ x₀ (fun _ ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R))) =
      ∑ m ∈ Finset.range (s + 1), fun k : Fin n → ℤ ↦ ((Nat.factorial m : ℝ)⁻¹ •
        iteratedFDeriv ℝ m φ x₀ (fun _ ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R)) := by
    ext k; simp [Finset.sum_apply]
  rw [hfun_sum]
  refine Submodule.sum_mem (polySubmodule n s) fun m hm ↦ ?_
  have hm_le : m ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show (fun k : Fin n → ℤ ↦ (Nat.factorial m : ℝ)⁻¹ • iteratedFDeriv ℝ m φ x₀
      (fun _ ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R)) = ((Nat.factorial m : ℝ)⁻¹ : ℂ) •
      fun k : Fin n → ℤ ↦ iteratedFDeriv ℝ m φ x₀ (fun _ ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R) from
      funext fun k ↦ by simp [Complex.real_smul]]
  refine Submodule.smul_mem _ _ ?_
  let M : (Fin n → ℝ) [×m]→L[ℝ] ℂ := iteratedFDeriv ℝ m φ x₀
  have hv_exp : ∀ k : Fin n → ℤ, (fun l : Fin n ↦ (c₀ l - (k l : ℝ)) / R) =
      ∑ l : Fin n, ((c₀ l - (k l : ℝ)) / R) • Pi.single (M := fun _ : Fin n ↦ ℝ) l 1 :=
    fun k ↦ funext fun l ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single l (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ l)))]; simp
  have heq : (fun k : Fin n → ℤ ↦ M (fun _ ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R)) =
      ∑ σ : Fin m → Fin n, (M (fun i ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) (σ i) 1)) •
        fun k : Fin n → ℤ ↦ ∏ i : Fin m, (((c₀ (σ i) - (k (σ i) : ℝ)) / R : ℝ) : ℂ) := by
    ext k; rw [Finset.sum_apply]
    conv_lhs => rw [show (fun _ : Fin m ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R) =
      fun _ ↦ ∑ l : Fin n, ((c₀ l - (k l : ℝ)) / R) •
        Pi.single (M := fun _ : Fin n ↦ ℝ) l 1 from funext fun _ ↦ hv_exp k, M.map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [M.map_smul_univ]; simp [Complex.real_smul, mul_comm]
  rw [heq]
  refine Submodule.sum_mem (polySubmodule n s) fun σ _ ↦ Submodule.smul_mem _ _ ?_
  have hprod_mem : ∀ (t : Finset (Fin m)),
      (fun k : Fin n → ℤ ↦ ∏ i ∈ t, (((c₀ (σ i) - (k (σ i) : ℝ)) / R : ℝ) : ℂ)) ∈
        polySubmodule n t.card := by
    intro t; induction t using Finset.induction_on with
    | empty => simpa using const_mem_polySubmodule (n := n) (d := 0) 1
    | @insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi]
      have hfac : (fun k : Fin n → ℤ ↦ (((c₀ (σ i) - (k (σ i) : ℝ)) / R : ℝ) : ℂ)) ∈
          polySubmodule n 1 := by
        rw [show (fun k : Fin n → ℤ ↦ (((c₀ (σ i) - (k (σ i) : ℝ)) / R : ℝ) : ℂ)) =
            ((c₀ (σ i) / R : ℝ) : ℂ) • (fun _ ↦ (1 : ℂ)) +
              (-(R⁻¹ : ℝ) : ℂ) • (fun k ↦ (k (σ i) : ℂ)) by ext k; simp; ring]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (const_mem_polySubmodule 1))
          (Submodule.smul_mem _ _ (coord_mem_polySubmodule (σ i) le_rfl))
      rw [show (fun k : Fin n → ℤ ↦ ∏ j ∈ insert i t,
            (((c₀ (σ j) - (k (σ j) : ℝ)) / R : ℝ) : ℂ)) =
          (fun k ↦ (((c₀ (σ i) - (k (σ i) : ℝ)) / R : ℝ) : ℂ)) *
            (fun k ↦ ∏ j ∈ t, (((c₀ (σ j) - (k (σ j) : ℝ)) / R : ℝ) : ℂ)) from
          funext fun k ↦ Finset.prod_insert hi]
      exact mul_mem_polySubmodule (by omega) hfac ih
  exact polySubmodule_mono (by simpa using hm_le) (hprod_mem Finset.univ)

private lemma atom_discreteScaleConv_norm_le {n s : ℕ} {p : ℝ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a)
    {φ : (Fin n → ℝ) → ℂ} (hφ : IsDiscreteSmoothTest n s φ) {R : ℝ} (hR1 : 1 ≤ R)
    (j : Fin n → ℤ) :
    ‖discreteScaleConv R φ a j‖ ≤ (3 : ℝ) ^ n * (Q.card : ℝ) ^ (-p⁻¹) := by
  have hR : 0 < R := zero_lt_one.trans_le hR1
  rw [discreteScaleConv_eq_sum hR hφ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hR _)]
  have hsum : ‖∑ k ∈ MeasureTheory.discreteSymmCube j (Nat.floor R),
        φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) * a k‖ ≤
      ((2 * Nat.floor R + 1 : ℕ) : ℝ) ^ n * (Q.card : ℝ) ^ (-p⁻¹) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le.trans
      (mul_le_mul (hφ.norm_apply_le_one _) (ha.norm_le_card_top k)
        (norm_nonneg _) zero_le_one)).trans_eq
      ?_ )
    simp [MeasureTheory.card_discreteSymmCube]
  have hcard : ((2 * Nat.floor R + 1 : ℕ) : ℝ) ^ n ≤ (3 * R) ^ n :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith [Nat.floor_le hR.le]) n
  have hfac : R ^ (-(n : ℝ)) * (3 * R) ^ n = (3 : ℝ) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast R n, mul_left_comm, ← Real.rpow_add hR, neg_add_cancel,
      Real.rpow_zero, mul_one]
  exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
    (Real.rpow_nonneg hR.le _)).trans_eq (by rw [← mul_assoc, hfac])

/-- Single `(p, ∞, s)`-atom grand maximal `ℓ^p` bound: for `n ≥ 1`, `0 < p ≤ 1`, and
`s ≥ discreteHardyOrder n p`, `∑' j, (M_s^* a j)^p ≤ C(n, p, s)` uniformly across all atoms `a`. -/
theorem tsum_discreteGrandMaximalENorm_rpow_le_of_atom {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ),
      IsDiscretePQAtom p ∞ s Q a →
      ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s a j ^ p ≤ ENNReal.ofReal C := by
  let α : ℝ := p * ((n : ℝ) + (s : ℝ) + 1) - (n : ℝ)
  have hα_pos : 0 < α := by
    have hns : (n : ℝ) * (p⁻¹ - 1) < (s : ℝ) + 1 :=
      (lt_discreteHardyOrder_add_one n p).trans_le (by gcongr)
    have hmul := mul_lt_mul_of_pos_left hns hp₀
    rw [show p * ((n : ℝ) * (p⁻¹ - 1)) = (n : ℝ) - p * (n : ℝ) by field_simp [hp₀.ne']] at hmul
    dsimp only [α]; linarith
  let C_near : ℝ := (9 : ℝ) ^ n
  let C_tay : ℝ := 2 / ((Nat.factorial (s + 1) : ℝ) * (2 : ℝ) ^ (s + 1)) * (3 / 2 : ℝ) ^ (n + s + 1)
  have hCtay_pos : 0 < C_tay := by positivity
  let C_far_shell : ℝ := C_tay ^ p * (12 : ℝ) ^ n
  let C_far : ℝ := C_far_shell / (1 - (2 : ℝ) ^ (-α))
  have h2α_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos)
  refine ⟨C_near + C_far, by positivity, fun Q a ha ↦ ?_⟩
  obtain ⟨aQ, L, hL, rfl⟩ := ha.isDiscreteCube
  let Qstar : Finset (Fin n → ℤ) := discreteCube (fun l ↦ aQ l - L) (3 * L)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hQ_pos : (0 : ℝ) < ((discreteCube aQ L).card : ℝ) := by
    exact_mod_cast ha.isDiscreteCube.card_pos
  have hnear_sum : ∑ j ∈ Qstar, discreteGrandMaximalENorm n s a j ^ p ≤ ENNReal.ofReal C_near := by
    have hterm : ∀ j ∈ Qstar, discreteGrandMaximalENorm n s a j ^ p ≤
        ENNReal.ofReal ((3 : ℝ) ^ (n * p) * ((discreteCube aQ L).card : ℝ)⁻¹) := fun j _ ↦ by
      have hgm : discreteGrandMaximalENorm n s a j ≤
          ENNReal.ofReal ((3 : ℝ) ^ n * ((discreteCube aQ L).card : ℝ) ^ (-p⁻¹)) :=
        iSup₂_le fun φ hφ ↦ iSup_le fun R ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (atom_discreteScaleConv_norm_le ha hφ R.2 j)
      have h1 := ENNReal.rpow_le_rpow hgm hp₀.le
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le] at h1
      refine h1.trans_eq ?_; congr 1
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ_pos.le _),
        ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul hQ_pos.le, neg_mul, inv_mul_cancel₀ hp₀.ne', Real.rpow_neg_one]
    calc ∑ j ∈ Qstar, discreteGrandMaximalENorm n s a j ^ p
        ≤ ENNReal.ofReal ((Qstar.card : ℝ) *
            ((3 : ℝ) ^ (n * p) * ((discreteCube aQ L).card : ℝ)⁻¹)) := by
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal C_near := ENNReal.ofReal_le_ofReal (by
          have hcard : (Qstar.card : ℝ) = (3 : ℝ) ^ n * ((discreteCube aQ L).card : ℝ) := by
            simp only [Qstar, card_discreteCube, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
              mul_pow]
          rw [hcard, mul_assoc, mul_left_comm ((discreteCube aQ L).card : ℝ),
            mul_inv_cancel₀ hQ_pos.ne', mul_one]
          have h3 : (3 : ℝ) ^ (n * p) ≤ (3 : ℝ) ^ (n : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
            (by dsimp only [C_near]; rw [Real.rpow_natCast, ← mul_pow]; norm_num))
  let c₀ : Fin n → ℝ := fun l ↦ (aQ l : ℝ) + ((L : ℝ) - 1) / 2
  let dj : (Fin n → ℤ) → ℝ := fun j ↦ ‖(fun l : Fin n ↦ (j l : ℝ)) - c₀‖
  have hdj_far : ∀ {j : Fin n → ℤ}, j ∉ Qstar → (3 / 2 : ℝ) * (L : ℝ) < dj j := by
    intro j hj; rw [mem_discreteCube, not_forall] at hj; obtain ⟨l₀, hl₀⟩ := hj
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm ((fun l ↦ (j l : ℝ)) - c₀) l₀)
    dsimp only [c₀]
    rcases lt_or_ge (j l₀) (aQ l₀ - (L : ℤ)) with hlt | hge
    · have h1 : (j l₀ : ℝ) ≤ (aQ l₀ : ℝ) - (L : ℝ) - 1 := by
        exact_mod_cast (by omega : j l₀ ≤ aQ l₀ - L - 1)
      exact (by linarith : (3 / 2 : ℝ) * (L : ℝ) < -((j l₀ : ℝ) - ((aQ l₀ : ℝ) +
        ((L : ℝ) - 1) / 2))).trans_le (neg_le_abs _)
    · have h1 : (aQ l₀ : ℝ) + 2 * (L : ℝ) ≤ (j l₀ : ℝ) := by
        have : ¬ j l₀ < aQ l₀ - L + ↑(3 * L) := fun h ↦ hl₀ ⟨hge, h⟩
        exact_mod_cast (by omega : aQ l₀ + 2 * (L : ℤ) ≤ j l₀)
      exact (by linarith : (3 / 2 : ℝ) * (L : ℝ) < (j l₀ : ℝ) - ((aQ l₀ : ℝ) +
        ((L : ℝ) - 1) / 2)).trans_le (le_abs_self _)
  have hkc₀ : ∀ k ∈ discreteCube aQ L, ‖(fun l : Fin n ↦ (k l : ℝ)) - c₀‖ ≤ (L : ℝ) / 2 :=
    fun k hk ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ by
      have hl := (mem_discreteCube.mp hk) l
      have ha_le : (aQ l : ℝ) ≤ (k l : ℝ) := by exact_mod_cast hl.1
      have hk_le : (k l : ℝ) ≤ (aQ l : ℝ) + (L : ℝ) - 1 := by
        exact_mod_cast (by omega : k l ≤ aQ l + (L : ℤ) - 1)
      dsimp only [c₀]; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hfar_pt : ∀ {j : Fin n → ℤ}, j ∉ Qstar →
      discreteGrandMaximalENorm n s a j ^ p ≤
        ENNReal.ofReal (C_tay ^ p * (L : ℝ) ^ α * dj j ^ (-p * ((n : ℝ) + (s : ℝ) + 1))) := by
    intro j hj
    have hd_pos : (3 / 2 : ℝ) * (L : ℝ) < dj j := hdj_far hj
    have hd_gt0 : 0 < dj j := (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * (L : ℝ)).trans hd_pos
    have hnorm_bnd : ∀ (φ : (Fin n → ℝ) → ℂ) (_ : IsDiscreteSmoothTest n s φ)
        (R : {R : ℝ // 1 ≤ R}), ‖discreteScaleConv R.1 φ a j‖ ≤
          C_tay * (L : ℝ) ^ ((n : ℝ) + (s : ℝ) + 1 - (n : ℝ) / p) *
            dj j ^ (-((n : ℝ) + (s : ℝ) + 1)) := by
      intro φ hφ R; have hRpos : 0 < R.1 := zero_lt_one.trans_le R.2
      by_cases hconv0 : discreteScaleConv R.1 φ a j = 0
      · rw [hconv0, norm_zero]; positivity
      · have hR_gt : (2 / 3 : ℝ) * dj j < R.1 := by
          obtain ⟨k, hkQ, hk_ne⟩ : ∃ k ∈ discreteCube aQ L,
              φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R.1) ≠ 0 := by
            by_contra hall; push Not at hall; apply hconv0
            rw [discreteScaleConv_def, tsum_eq_sum fun k hk ↦ by rw [ha.eq_zero_of_notMem k hk,
              mul_zero]]
            exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk ↦ by rw [hall k hk, zero_mul])
          have hn0 : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          obtain ⟨l₁, _, hl₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun l : Fin n ↦ |(j l : ℝ) - c₀ l|)
          have hdj_eq : dj j = |(j l₁ : ℝ) - c₀ l₁| := le_antisymm
            ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun l ↦ by
              rw [Pi.sub_apply, Real.norm_eq_abs, ← hl₁]
              exact Finset.le_sup' (fun i : Fin n ↦ |(j i : ℝ) - c₀ i|) (Finset.mem_univ l))
            (by simpa [dj, Real.norm_eq_abs] using norm_le_pi_norm ((fun l ↦ (j l : ℝ)) - c₀) l₁)
          have hk_l1 : |(k l₁ : ℝ) - c₀ l₁| ≤ (L : ℝ) / 2 := by
            simpa [Real.norm_eq_abs] using (hkc₀ k hkQ).trans' (norm_le_pi_norm _ l₁)
          have htri : |(j l₁ : ℝ) - c₀ l₁| ≤ |((j l₁ - k l₁ : ℤ) : ℝ)| + |(k l₁ : ℝ) - c₀ l₁| := by
            rw [show (j l₁ : ℝ) - c₀ l₁ = ((j l₁ - k l₁ : ℤ) : ℝ) + ((k l₁ : ℝ) - c₀ l₁) by
              push_cast; ring]
            exact abs_add_le _ _
          have hlt_R : |((j l₁ - k l₁ : ℤ) : ℝ)| < R.1 := by
            by_contra hge; push Not at hge
            exact hk_ne (hφ.eq_zero_of_abs_ge_one _ ⟨l₁, by
              rw [abs_div, abs_of_pos hRpos]; exact (one_le_div hRpos).mpr hge⟩)
          linarith [hdj_eq]
        let x₀ : Fin n → ℝ := fun l ↦ ((j l : ℝ) - c₀ l) / R.1
        let P : (Fin n → ℤ) → ℂ := fun k ↦ ∑ m ∈ Finset.range (s + 1),
          ((Nat.factorial m : ℝ)⁻¹ • iteratedFDeriv ℝ m φ x₀
            (fun _ ↦ fun l ↦ (c₀ l - (k l : ℝ)) / R.1))
        have hP_mom := ha.sum_of_isPolyOfDeg_eq_zero le_rfl
          (segment_taylor_mem_polySubmodule φ x₀ c₀ R.1)
        have hconv_sub : discreteScaleConv R.1 φ a j = ((R.1 ^ (-(n : ℝ)) : ℝ) : ℂ) *
            ∑ k ∈ discreteCube aQ L, (φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R.1) - P k) * a k := by
          rw [discreteScaleConv_def, tsum_eq_sum fun k hk ↦ by rw [ha.eq_zero_of_notMem k hk,
            mul_zero]]
          congr 1; rw [← sub_zero (∑ k ∈ discreteCube aQ L, _), ← hP_mom, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hrem_le : ∀ k ∈ discreteCube aQ L,
            ‖φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R.1) - P k‖ ≤
              2 * ((L : ℝ) / (2 * R.1)) ^ (s + 1) / (Nat.factorial (s + 1) : ℝ) := fun k hk ↦ by
          let v : Fin n → ℝ := fun l ↦ (c₀ l - (k l : ℝ)) / R.1
          have hv : ‖v‖ ≤ (L : ℝ) / (2 * R.1) :=
            (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ by
            have hkl : |(k l : ℝ) - c₀ l| ≤ (L : ℝ) / 2 := by
              simpa [Real.norm_eq_abs] using (hkc₀ k hk).trans' (norm_le_pi_norm _ l)
            dsimp only [v]; rw [Real.norm_eq_abs, abs_div, abs_of_pos hRpos, abs_sub_comm]
            exact (div_le_div_of_nonneg_right hkl hRpos.le).trans_eq (by ring)
          rw [show (fun l ↦ ((j l - k l : ℤ) : ℝ) / R.1) = x₀ + v from funext fun l ↦ by
            dsimp only [x₀, v, Pi.add_apply]; push_cast; ring]
          exact segment_taylor_approx hφ x₀ v hv
        rw [hconv_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hRpos _)]
        have hsum_rem : ‖∑ k ∈ discreteCube aQ L,
              (φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R.1) - P k) * a k‖ ≤
            ((discreteCube aQ L).card : ℝ) *
              (2 * ((L : ℝ) / (2 * R.1)) ^ (s + 1) / (Nat.factorial (s + 1) : ℝ)) *
              ((discreteCube aQ L).card : ℝ) ^ (-p⁻¹) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ (norm_mul _ _).le.trans
            (mul_le_mul (hrem_le k hk) (ha.norm_le_card_top k) (norm_nonneg _)
              (by positivity))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
        have hpow_alg : R.1 ^ (-(n : ℝ)) * (((discreteCube aQ L).card : ℝ) *
              (2 * ((L : ℝ) / (2 * R.1)) ^ (s + 1) / (Nat.factorial (s + 1) : ℝ)) *
              ((discreteCube aQ L).card : ℝ) ^ (-p⁻¹)) =
            (2 / ((Nat.factorial (s + 1) : ℝ) * (2 : ℝ) ^ (s + 1))) *
              (L : ℝ) ^ ((n : ℝ) + (s : ℝ) + 1 - (n : ℝ) / p) *
              R.1 ^ (-((n : ℝ) + (s : ℝ) + 1)) := by
          rw [card_discreteCube, Nat.cast_pow, ← Real.rpow_natCast (L : ℝ) n,
            ← Real.rpow_mul hL_pos.le, div_pow, mul_pow, ← Real.rpow_natCast (L : ℝ) (s + 1),
            ← Real.rpow_natCast R.1 (s + 1), Nat.cast_add, Nat.cast_one]
          have hL_c : (L : ℝ) ^ (n : ℝ) * (L : ℝ) ^ ((s : ℝ) + 1) * (L : ℝ) ^ ((n : ℝ) * -p⁻¹) =
              (L : ℝ) ^ ((n : ℝ) + (s : ℝ) + 1 - (n : ℝ) / p) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
          have hR_c : R.1 ^ (-(n : ℝ)) * (R.1 ^ ((s : ℝ) + 1))⁻¹ =
            R.1 ^ (-((n : ℝ) + (s : ℝ) + 1)) := by
            rw [← Real.rpow_neg hRpos.le, ← Real.rpow_add hRpos]; congr 1; ring
          calc _ = (2 / ((Nat.factorial (s + 1) : ℝ) * (2 : ℝ) ^ (s + 1))) *
                  ((L : ℝ) ^ (n : ℝ) * (L : ℝ) ^ ((s : ℝ) + 1) * (L : ℝ) ^ ((n : ℝ) * -p⁻¹)) *
                  (R.1 ^ (-(n : ℝ)) * (R.1 ^ ((s : ℝ) + 1))⁻¹) := by ring
            _ = _ := by rw [hL_c, hR_c]
        have hR_pow : R.1 ^ (-((n : ℝ) + (s : ℝ) + 1)) ≤
            ((2 / 3 : ℝ) * dj j) ^ (-((n : ℝ) + (s : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hR_gt.le (by linarith)
        have hd_split : ((2 / 3 : ℝ) * dj j) ^ (-((n : ℝ) + (s : ℝ) + 1)) =
            (3 / 2 : ℝ) ^ (n + s + 1) * dj j ^ (-((n : ℝ) + (s : ℝ) + 1)) := by
          rw [Real.mul_rpow (by positivity) hd_gt0.le, Real.rpow_neg (by norm_num),
            ← Real.inv_rpow (by norm_num), inv_div, ← Real.rpow_natCast (3 / 2 : ℝ) (n + s + 1)]
          push_cast; ring_nf
        refine (mul_le_mul_of_nonneg_left hsum_rem (Real.rpow_nonneg hRpos.le _)).trans
          (hpow_alg.le.trans ?_)
        exact (mul_le_mul_of_nonneg_left hR_pow (by positivity)).trans_eq
          (by rw [hd_split]; dsimp only [C_tay]; ring)
    have hgm_le : discreteGrandMaximalENorm n s a j ≤
        ENNReal.ofReal (C_tay * (L : ℝ) ^ ((n : ℝ) + (s : ℝ) + 1 - (n : ℝ) / p) *
          dj j ^ (-((n : ℝ) + (s : ℝ) + 1))) :=
      iSup₂_le fun φ hφ ↦ iSup_le fun R ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm_bnd φ hφ R)
    have hrpow := ENNReal.rpow_le_rpow hgm_le hp₀.le
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le] at hrpow
    refine hrpow.trans_eq ?_; congr 1
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd_gt0.le _),
      Real.mul_rpow hCtay_pos.le (Real.rpow_nonneg hL_pos.le _),
      ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hd_gt0.le,
      show ((n : ℝ) + (s : ℝ) + 1 - (n : ℝ) / p) * p = α by dsimp only [α]; field_simp [hp₀.ne'],
      show -((n : ℝ) + (s : ℝ) + 1) * p = -p * ((n : ℝ) + (s : ℝ) + 1) by ring]
  have hfar_tsum :
      ∑' j : Fin n → ℤ, (if j ∉ Qstar then discreteGrandMaximalENorm n s a j ^ p else 0) ≤
        ENNReal.ofReal C_far := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
    let F_far := F.filter (fun j ↦ j ∉ Qstar)
    rw [← Finset.sum_filter]
    change ∑ j ∈ F_far, discreteGrandMaximalENorm n s a j ^ p ≤ ENNReal.ofReal C_far
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ j ∈ F_far, dj j < (2 : ℝ) ^ M * ((3 / 2 : ℝ) * (L : ℝ)) := by
      by_cases hne : F_far.Nonempty
      · obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
          ((F_far.sup' hne dj) / ((3 / 2 : ℝ) * (L : ℝ))) one_lt_two
        exact ⟨M, fun j hj ↦ (Finset.le_sup' dj hj).trans_lt
          ((div_lt_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * (L : ℝ))).mp hM)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun j hj ↦ by simp [hne] at hj⟩
    let S : ℕ → Finset (Fin n → ℤ) := fun r ↦
      (discreteCube (fun l ↦ aQ l - (4 * 2 ^ r * L : ℕ)) (9 * 2 ^ r * L)).filter
        fun j ↦ j ∉ Qstar ∧ (2 : ℝ) ^ r * ((3 / 2 : ℝ) * (L : ℝ)) ≤ dj j ∧
          dj j < (2 : ℝ) ^ (r + 1) * ((3 / 2 : ℝ) * (L : ℝ))
    have hF_sub : F_far ⊆ (Finset.range M).biUnion S := fun j hj ↦ by
      have hj_not : j ∉ Qstar := (Finset.mem_filter.mp hj).2
      have hex_r : ∃ r : ℕ, dj j < (2 : ℝ) ^ (r + 1) * ((3 / 2 : ℝ) * (L : ℝ)) :=
        ⟨M, (hM j hj).trans_le (by
          have : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (M + 1) := by
            rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
          gcongr)⟩
      let r₀ : ℕ := Nat.find hex_r
      have hr₀_hi := Nat.find_spec hex_r
      have hr₀_lo : (2 : ℝ) ^ r₀ * ((3 / 2 : ℝ) * (L : ℝ)) ≤ dj j := by
        rcases Nat.eq_zero_or_pos r₀ with h0 | hpos
        · rw [h0, pow_zero, one_mul]; exact (hdj_far hj_not).le
        · have hsub : Nat.find hex_r - 1 + 1 = Nat.find hex_r := Nat.sub_add_cancel hpos
          exact not_lt.mp fun h ↦ Nat.find_min hex_r (Nat.sub_lt hpos zero_lt_one)
            (by rwa [hsub])
      have hr₀_lt : r₀ < M := by
        by_contra hge; push Not at hge
        have : (2 : ℝ) ^ M * ((3 / 2 : ℝ) * (L : ℝ)) ≤ (2 : ℝ) ^ r₀ * ((3 / 2 : ℝ) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hge) (by positivity)
        linarith [hM j hj]
      refine Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_range.mpr hr₀_lt, Finset.mem_filter.mpr
        ⟨mem_discreteCube.mpr fun l ↦ ?_, hj_not, hr₀_lo, hr₀_hi⟩⟩
      have habs : |(j l : ℝ) - c₀ l| < 3 * (2 : ℝ) ^ r₀ * (L : ℝ) := by
        have h1 := (norm_le_pi_norm ((fun l ↦ (j l : ℝ)) - c₀) l).trans_lt hr₀_hi
        rwa [show (2 : ℝ) ^ (r₀ + 1) * ((3 / 2 : ℝ) * (L : ℝ)) = 3 * (2 : ℝ) ^ r₀ * (L : ℝ) by
          rw [pow_succ']; ring] at h1
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r₀ := one_le_pow₀ one_le_two
      have h1 := (abs_lt.mp habs).1; have h2 := (abs_lt.mp habs).2; dsimp only [c₀] at h1 h2
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hL_2rL : (L : ℝ) ≤ (2 : ℝ) ^ r₀ * (L : ℝ) := by nlinarith
      refine ⟨?_, ?_⟩
      · exact_mod_cast (by push_cast; linarith :
          ((aQ l - (4 * 2 ^ r₀ * L : ℕ) : ℤ) : ℝ) ≤ (j l : ℝ))
      · exact_mod_cast (by push_cast; linarith :
          (j l : ℝ) < ((aQ l - (4 * 2 ^ r₀ * L : ℕ) + (9 * 2 ^ r₀ * L : ℕ) : ℤ) : ℝ))
    have hS_bound : ∀ r : ℕ, ∑ j ∈ S r, discreteGrandMaximalENorm n s a j ^ p ≤
        ENNReal.ofReal (C_far_shell * ((2 : ℝ) ^ (-α)) ^ r) := fun r ↦ by
      have hexp : -p * ((n : ℝ) + (s : ℝ) + 1) ≤ 0 := by
        have : 0 ≤ (n : ℝ) + (s : ℝ) + 1 := by positivity
        nlinarith
      have hterm : ∀ j ∈ S r, discreteGrandMaximalENorm n s a j ^ p ≤
          ENNReal.ofReal (C_tay ^ p * (L : ℝ) ^ α *
            ((2 : ℝ) ^ r * ((3 / 2 : ℝ) * (L : ℝ))) ^ (-p * ((n : ℝ) + (s : ℝ) + 1))) := fun j hj ↦
        (hfar_pt (Finset.mem_filter.mp hj).2.1).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (Finset.mem_filter.mp hj).2.2.1 hexp)
            (by positivity)))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hScard : ((S r).card : ℝ) ≤ (9 * (2 : ℝ) ^ r * (L : ℝ)) ^ n := by
        exact_mod_cast
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_discreteCube _ _)
      have h32_le : ((2 : ℝ) ^ r * ((3 / 2 : ℝ) * (L : ℝ))) ^ (-p * ((n : ℝ) + (s : ℝ) + 1)) ≤
          ((2 : ℝ) ^ r * (L : ℝ)) ^ (-p * ((n : ℝ) + (s : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hexp
      have hL_c : (L : ℝ) ^ (n : ℝ) * (L : ℝ) ^ α * (L : ℝ) ^ (-p * ((n : ℝ) + (s : ℝ) + 1)) =
        1 := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos,
          show (n : ℝ) + α + (-p * ((n : ℝ) + (s : ℝ) + 1)) =
            0 by dsimp only [α]; ring, Real.rpow_zero]
      have h2_c : ((2 : ℝ) ^ r) ^ (n : ℝ) * ((2 : ℝ) ^ r) ^ (-p * ((n : ℝ) + (s : ℝ) + 1)) =
          ((2 : ℝ) ^ (-α)) ^ r := by
        rw [← Real.rpow_add (by positivity),
          show (n : ℝ) + -p * ((n : ℝ) + (s : ℝ) + 1) = -α by dsimp only [α]; ring,
          ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) r, ← Real.rpow_mul (by norm_num),
            mul_comm (r : ℝ) (-α)]
      have h912 : (9 : ℝ) ^ n ≤ (12 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      calc ((S r).card : ℝ) * (C_tay ^ p * (L : ℝ) ^ α *
              ((2 : ℝ) ^ r * ((3 / 2 : ℝ) * (L : ℝ))) ^ (-p * ((n : ℝ) + (s : ℝ) + 1)))
          ≤ (9 * (2 : ℝ) ^ r * (L : ℝ)) ^ n * (C_tay ^ p * (L : ℝ) ^ α *
              ((2 : ℝ) ^ r * (L : ℝ)) ^ (-p * ((n : ℝ) + (s : ℝ) + 1))) :=
            mul_le_mul hScard (mul_le_mul_of_nonneg_left h32_le (by positivity)) (by positivity)
              (by positivity)
        _ = C_tay ^ p * (9 : ℝ) ^ n * (((2 : ℝ) ^ r) ^ (n : ℝ) *
              ((2 : ℝ) ^ r) ^ (-p * ((n : ℝ) + (s : ℝ) + 1))) *
            ((L : ℝ) ^ (n : ℝ) * (L : ℝ) ^ α * (L : ℝ) ^ (-p * ((n : ℝ) + (s : ℝ) + 1))) := by
            rw [mul_pow, mul_pow, Real.rpow_natCast, Real.rpow_natCast,
              Real.mul_rpow (by positivity) hL_pos.le]; ring
        _ = C_tay ^ p * (9 : ℝ) ^ n * ((2 : ℝ) ^ (-α)) ^ r := by rw [h2_c, hL_c, mul_one]
        _ ≤ C_far_shell * ((2 : ℝ) ^ (-α)) ^ r := by dsimp only [C_far_shell]; gcongr
    have hbiU : ∑ j ∈ (Finset.range M).biUnion S, discreteGrandMaximalENorm n s a j ^ p ≤
        ∑ r ∈ Finset.range M, ∑ j ∈ S r, discreteGrandMaximalENorm n s a j ^ p := by
      have huni : ∀ A B : Finset (Fin n → ℤ),
          ∑ j ∈ A ∪ B, discreteGrandMaximalENorm n s a j ^ p ≤
            (∑ j ∈ A, discreteGrandMaximalENorm n s a j ^ p) +
              ∑ j ∈ B, discreteGrandMaximalENorm n s a j ^ p := fun A B ↦ by
        rw [← Finset.sum_union_inter (f := fun j ↦ discreteGrandMaximalENorm n s a j ^ p)]
        exact le_self_add
      induction Finset.range M using Finset.induction_on with
      | empty => simp
      | @insert r U hr ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hr]
        exact (huni (S r) (U.biUnion S)).trans (add_le_add le_rfl ih)
    calc ∑ j ∈ F_far, discreteGrandMaximalENorm n s a j ^ p
        ≤ ∑ r ∈ Finset.range M, ∑ j ∈ S r, discreteGrandMaximalENorm n s a j ^ p :=
          (Finset.sum_le_sum_of_subset hF_sub).trans hbiU
      _ ≤ ENNReal.ofReal (∑ r ∈ Finset.range M, C_far_shell * ((2 : ℝ) ^ (-α)) ^ r) :=
          (Finset.sum_le_sum fun r _ ↦ hS_bound r).trans_eq
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal C_far := ENNReal.ofReal_le_ofReal (by
          dsimp only [C_far]; rw [← Finset.mul_sum, div_eq_mul_inv]
          have hgeom := (summable_geometric_of_lt_one (by positivity) h2α_lt).sum_le_tsum
            (Finset.range M) (fun _ _ ↦ by positivity) |>.trans_eq
              (tsum_geometric_of_lt_one (by positivity) h2α_lt)
          exact mul_le_mul_of_nonneg_left hgeom (by positivity))
  have hsplit_all : (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s a j ^ p) =
      (∑ j ∈ Qstar, discreteGrandMaximalENorm n s a j ^ p) +
        ∑' j : Fin n → ℤ, (if j ∉ Qstar then discreteGrandMaximalENorm n s a j ^ p else 0) := by
    have hsplit : (fun j : Fin n → ℤ ↦ discreteGrandMaximalENorm n s a j ^ p) = fun j ↦
        (if j ∈ Qstar then discreteGrandMaximalENorm n s a j ^ p else 0) +
        (if j ∉ Qstar then discreteGrandMaximalENorm n s a j ^ p else 0) :=
      funext fun j ↦ by by_cases hj : j ∈ Qstar <;> simp [hj]
    rw [hsplit, tsum_add]; congr 1
    rw [tsum_eq_sum (s := Qstar) fun j hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  rw [hsplit_all]
  exact (add_le_add hnear_sum hfar_tsum).trans_eq
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Global `p`-energy bound `∑' j, (M_s^* b j)^p ≤ C ‖b‖_{H^{p, ∞, s}_{at}(ℤ^n)}^p` for
`n ≥ 1`, `0 < p ≤ 1`, and `s ≥ discreteHardyOrder n p`. -/
theorem tsum_discreteGrandMaximalENorm_rpow_le_discreteAtomicHardyEPow {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : (Fin n → ℤ) → ℂ,
      ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p ∞ s b := by
  obtain ⟨C, hC_pos, hC⟩ := tsum_discreteGrandMaximalENorm_rpow_le_of_atom hn hp₀ hp₁ hs
  refine ⟨C, hC_pos, fun b ↦ ?_⟩
  have hinv_le : (ENNReal.ofReal C)⁻¹ * ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p ≤
      discreteAtomicHardyEPow n p ∞ s b := by
    refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    have hpt : ∀ j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ≤
        ∑' m : ℕ, ‖lam m‖ₑ * discreteGrandMaximalENorm n s (a m) j := fun j ↦ by
      rw [discreteGrandMaximalENorm_def]; refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun R ↦ ?_
      have hR : 0 < R.1 := zero_lt_one.trans_le R.2
      let S := MeasureTheory.discreteSymmCube j (Nat.floor R.1)
      have hconv_hasSum : HasSum (fun m : ℕ ↦ lam m * discreteScaleConv R.1 φ (a m) j)
          (discreteScaleConv R.1 φ b j) := by
        have hsum_s := hasSum_sum (s := S) fun k _ ↦ by
          have hs := (hdec.hasSum k).mul_left
            (((R.1 ^ (-(n : ℝ)) : ℝ) : ℂ) * φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R.1))
          convert hs using 1
        convert hsum_s using 1
        · ext m; rw [discreteScaleConv_eq_sum hR hφ, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        · rw [discreteScaleConv_eq_sum hR hφ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hs_norm : Summable fun m : ℕ ↦ ‖lam m * discreteScaleConv R.1 φ (a m) j‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          ((hdec.summable_lam hp₀ hp₁).mul_left ((3 : ℝ) ^ n))
        have h1 : (1 : ℝ) ≤ ((Q m).card : ℝ) := by
          exact_mod_cast (hdec.atom m).isDiscreteCube.card_pos
        have hsc := (atom_discreteScaleConv_norm_le (hdec.atom m) hφ R.2 j).trans
          (mul_le_of_le_one_right (by positivity)
            (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [inv_pos.mpr hp₀])))
        rw [norm_mul, mul_comm ((3 : ℝ) ^ n)]; exact mul_le_mul_of_nonneg_left hsc (norm_nonneg _)
      have henorm_tsum : ‖discreteScaleConv R.1 φ b j‖ₑ ≤
          ∑' m : ℕ, ‖lam m * discreteScaleConv R.1 φ (a m) j‖ₑ := by
        rw [← ofReal_norm, show (∑' m : ℕ, ‖lam m * discreteScaleConv R.1 φ (a m) j‖ₑ) =
            ENNReal.ofReal (∑' m : ℕ, ‖lam m * discreteScaleConv R.1 φ (a m) j‖) by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs_norm]
            exact tsum_congr fun m ↦ (ofReal_norm _).symm]
        exact ENNReal.ofReal_le_ofReal (hconv_hasSum.tsum_eq ▸ norm_tsum_le_tsum_norm hs_norm)
      refine henorm_tsum.trans (tsum_le_tsum fun m ↦ ?_); rw [eNorm_mul]
      exact mul_le_mul_of_nonneg_left (le_iSup₂_of_le φ hφ
        (le_iSup (fun R' : {R : ℝ // 1 ≤ R} ↦ ‖discreteScaleConv R'.1 φ (a m) j‖ₑ) R)) bot_le
    have hpt_rpow : ∀ j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p ≤
        ∑' m : ℕ, ‖lam m‖ₑ ^ p * discreteGrandMaximalENorm n s (a m) j ^ p := fun j ↦ by
      have hlq := ENNReal.Lq_le_Lp_tsum (fun m ↦ ‖lam m‖ₑ * discreteGrandMaximalENorm n s (a m) j)
        hp₀ hp₁
      simp only [ENNReal.rpow_one, one_div_one] at hlq
      have h2 := ENNReal.rpow_le_rpow hlq hp₀.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h2
      refine (ENNReal.rpow_le_rpow (hpt j) hp₀.le).trans (h2.trans_eq (tsum_congr fun m ↦ ?_))
      exact ENNReal.mul_rpow_of_nonneg _ _ hp₀.le
    have hsum_bd : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p ≤
        ENNReal.ofReal C * ∑' m : ℕ, ‖lam m‖ₑ ^ p := by
      calc (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p)
          ≤ ∑' j : Fin n → ℤ, ∑' m : ℕ, ‖lam m‖ₑ ^ p * discreteGrandMaximalENorm n s (a m) j ^ p :=
            tsum_le_tsum hpt_rpow
        _ = ∑' m : ℕ, ‖lam m‖ₑ ^ p * ∑' j : Fin n → ℤ,
              discreteGrandMaximalENorm n s (a m) j ^ p := by
            rw [tsum_comm]; exact tsum_congr fun m ↦ ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal C * ∑' m : ℕ, ‖lam m‖ₑ ^ p := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_le_tsum fun m ↦ (mul_le_mul_of_nonneg_left (hC (Q m) (a m) (hdec.atom m))
              bot_le).trans_eq (mul_comm _ _)
    calc (ENNReal.ofReal C)⁻¹ * ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p
        ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * ∑' m : ℕ, ‖lam m‖ₑ ^ p) :=
          mul_le_mul_of_nonneg_left hsum_bd bot_le
      _ = ∑' m : ℕ, ‖lam m‖ₑ ^ p := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne'
            ENNReal.ofReal_ne_top, one_mul]
  calc ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p
      = ENNReal.ofReal C * ((ENNReal.ofReal C)⁻¹ *
          ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal C * discreteAtomicHardyEPow n p ∞ s b :=
        mul_le_mul_of_nonneg_left hinv_le bot_le

/-- Quasinorm embedding `‖M_s^* b‖_{ℓ^p(ℤ^n)} ≤ C ‖b‖_{H^{p, ∞, s}_{at}(ℤ^n)}` for `n ≥ 1`,
`0 < p ≤ 1`, and `s ≥ discreteHardyOrder n p`. -/
theorem eLpNorm_discreteGrandMaximal_le_mul_discreteAtomicHardyENorm {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (discreteGrandMaximalENorm n s b) (ENNReal.ofReal p) Measure.count ≤
        ENNReal.ofReal C * discreteAtomicHardyENorm n p ∞ s b := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    tsum_discreteGrandMaximalENorm_rpow_le_discreteAtomicHardyEPow hn hp₀ hp₁ hs
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, fun b ↦ ?_⟩
  rw [eLpNorm_discreteGrandMaximalENorm_eq hp₀, discreteAtomicHardyENorm_def,
    ← ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le (one_div_nonneg.mpr hp₀.le),
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le)]
  exact ENNReal.rpow_le_rpow (hC₀ b) (one_div_nonneg.mpr hp₀.le)

/-- Set-level embedding `H^{p, ∞, s}_{at}(ℤ^n) ⊆ H^p_{max, s}(ℤ^n)` for `n ≥ 1`, `0 < p ≤ 1`,
and `s ≥ discreteHardyOrder n p`. -/
theorem MemDiscreteAtomicHardy.memDiscreteGrandMaximal {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteAtomicHardy n p ∞ s b) :
    MemDiscreteGrandMaximal n p s b := by
  obtain ⟨C, _, hC⟩ := eLpNorm_discreteGrandMaximal_le_mul_discreteAtomicHardyENorm hn hp₀ hp₁ hs
  exact ⟨hp₀, (hC b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hb.ne))⟩

end ForwardEmbedding

/-! ### 3. Non-Degenerate and Negative Witnesses -/

section Witnesses

/-- Non-degenerate witness (`n ≥ 1`): for any `0 < p ≤ 1` and `s ≥ discreteHardyOrder n p`,
there exists a nonzero element of `H^p_{max, s}(ℤ^n)`. -/
theorem exists_nonzero_memDiscreteGrandMaximal {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ b : (Fin n → ℤ) → ℂ, b ≠ 0 ∧ MemDiscreteGrandMaximal n p s b := by
  obtain ⟨b, hb_ne, hb_at⟩ :=
    exists_nonzero_memDiscreteAtomicHardy hn hp₀ hp₁ (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) s
  exact ⟨b, hb_ne, hb_at.memDiscreteGrandMaximal hn hp₀ hp₁ hs⟩

/-- Negative witness (`n ≥ 1`): for any `0 < p ≤ 1` and `s : ℕ`, the point mass `δ₀` does not
belong to `H^p_{max, s}(ℤ^n)` because `M_s^* δ₀(j) ≳ |j|_∞^{-n}` has divergent `p`-th power sum
over dyadic blocks. -/
theorem not_memDiscreteGrandMaximal_single {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) (s : ℕ) :
    ¬ MemDiscreteGrandMaximal n p s (Pi.single (M := fun _ : Fin n → ℤ ↦ ℂ) 0 1) := by
  intro hmem
  let d₀ : (Fin n → ℤ) → ℂ := Pi.single (M := fun _ : Fin n → ℤ ↦ ℂ) 0 1
  change MemDiscreteGrandMaximal n p s d₀ at hmem
  rw [memDiscreteGrandMaximal_iff] at hmem
  obtain ⟨φ, hφ, hφ_re, _⟩ := exists_pos_zero_isDiscreteSmoothTest n s
  have hφ0_pos : 0 < ‖φ 0‖ := hφ_re.trans_le (Complex.re_le_norm _)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hφ.continuous.continuousAt
    (‖φ 0‖ / 2) (half_pos hφ0_pos)
  let C₀ : ℝ := max 1 (2 / δ)
  have hC₀_1 : 1 ≤ C₀ := le_max_left 1 (2 / δ)
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_1
  let c₁ : ℝ := (2 * C₀) ^ (-(n : ℝ)) * (‖φ 0‖ / 2)
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := c₁ ^ p
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos hc₁_pos p
  let Q : ℕ → Finset (Fin n → ℤ) := fun r ↦ discreteCube (fun _ ↦ (2 ^ r : ℤ)) (2 ^ r)
  have hQ_disj : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → Disjoint (Q r₁) (Q r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have hi₁ := (mem_discreteCube.mp hj₁) ⟨0, hn⟩
    have hi₂ := (mem_discreteCube.mp hj₂) ⟨0, hn⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (2 ^ (r₁ + 1) : ℤ) ≤ (2 ^ r₂ : ℤ) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hlt
      have : (2 ^ r₁ : ℤ) + ((2 ^ r₁ : ℕ) : ℤ) = (2 ^ (r₁ + 1) : ℤ) := by
        push_cast [pow_succ]; ring
      omega
    · have hpow : (2 ^ (r₂ + 1) : ℤ) ≤ (2 ^ r₁ : ℤ) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hlt
      have : (2 ^ r₂ : ℤ) + ((2 ^ r₂ : ℕ) : ℤ) = (2 ^ (r₂ + 1) : ℤ) := by
        push_cast [pow_succ]; ring
      omega
  have hQ_sum : ∀ r : ℕ,
      ENNReal.ofReal c₂ ≤ ∑ j ∈ Q r, discreteGrandMaximalENorm n s d₀ j ^ p := by
    intro r
    let R : ℝ := C₀ * (2 : ℝ) ^ (r + 1)
    have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC₀_1 (one_le_pow₀ one_le_two)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hterm : ∀ j ∈ Q r,
        ENNReal.ofReal ((c₁ * ((2 : ℝ) ^ r) ^ (-(n : ℝ))) ^ p) ≤
          discreteGrandMaximalENorm n s d₀ j ^ p := by
      intro j hj
      let x : Fin n → ℝ := fun l ↦ (j l : ℝ) / R
      have hx_dist : dist x 0 < δ := by
        rw [dist_zero_right]
        have hx_le_half : ‖x‖ ≤ δ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ by
          have hjl := (mem_discreteCube.mp hj) l
          have hj_nonneg : (0 : ℝ) ≤ (j l : ℝ) := by
            exact_mod_cast le_trans (by positivity : (0 : ℤ) ≤ (2 ^ r : ℤ)) hjl.1
          have hj_lt : (j l : ℝ) < (2 : ℝ) ^ (r + 1) := by
            have : j l < (2 ^ (r + 1) : ℤ) := by
              have hcast : (2 ^ r : ℤ) + ((2 ^ r : ℕ) : ℤ) = (2 ^ (r + 1) : ℤ) := by
                push_cast [pow_succ]; ring
              omega
            exact_mod_cast this
          have hx_lt : ‖x l‖ < C₀⁻¹ := by
            rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hj_nonneg, abs_of_pos hR_pos]
            calc (j l : ℝ) / R < (2 : ℝ) ^ (r + 1) / (C₀ * (2 : ℝ) ^ (r + 1)) :=
                  div_lt_div_of_pos_right hj_lt hR_pos
              _ = C₀⁻¹ := by
                  rw [div_mul_eq_div_div, div_right_comm, div_self (by positivity), one_div]
          have hC₀_inv : C₀⁻¹ ≤ δ / 2 := by
            rw [inv_le_iff_one_le_mul₀ hC₀_pos]
            have h2δ : 2 / δ ≤ C₀ := le_max_right 1 (2 / δ)
            calc (1 : ℝ) = (δ / 2) * (2 / δ) := by field_simp [hδ_pos.ne']
              _ ≤ (δ / 2) * C₀ := mul_le_mul_of_nonneg_left h2δ (by positivity)
          exact hx_lt.le.trans hC₀_inv
        exact hx_le_half.trans_lt (half_lt_self hδ_pos)
      have hφx_ge : ‖φ 0‖ / 2 ≤ ‖φ x‖ := by
        have hdist : dist (φ x) (φ 0) < ‖φ 0‖ / 2 := hδ_ball hx_dist
        rw [dist_eq_norm, norm_sub_rev] at hdist
        linarith [norm_sub_norm_le (φ 0) (φ x)]
      have hconv : discreteScaleConv R φ d₀ j = ((R ^ (-(n : ℝ)) : ℝ) : ℂ) * φ x := by
        rw [discreteScaleConv_def]
        congr 1
        have hsupp : ∀ k : Fin n → ℤ, k ≠ 0 →
            φ (fun l ↦ ((j l - k l : ℤ) : ℝ) / R) * d₀ k = 0 := fun k hk ↦ by
          simp [d₀, Pi.single_eq_of_ne hk]
        rw [tsum_eq_single (0 : Fin n → ℤ) hsupp]
        simp [d₀, x]
      have hnorm_conv : c₁ * ((2 : ℝ) ^ r) ^ (-(n : ℝ)) ≤ ‖discreteScaleConv R φ d₀ j‖ := by
        rw [hconv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hR_pos _)]
        have hR_split : R ^ (-(n : ℝ)) = (2 * C₀) ^ (-(n : ℝ)) * ((2 : ℝ) ^ r) ^ (-(n : ℝ)) := by
          rw [show R = (2 * C₀) * (2 : ℝ) ^ r by dsimp only [R]; rw [pow_succ']; ring,
            Real.mul_rpow (by positivity) (by positivity)]
        dsimp only [c₁]
        rw [hR_split, mul_assoc ((2 * C₀) ^ (-(n : ℝ))),
          mul_comm (‖φ 0‖ / 2) (((2 : ℝ) ^ r) ^ (-(n : ℝ))), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hφx_ge (by positivity)
      have hgm : ENNReal.ofReal (c₁ * ((2 : ℝ) ^ r) ^ (-(n : ℝ))) ≤
          discreteGrandMaximalENorm n s d₀ j := by
        refine (ENNReal.ofReal_le_ofReal hnorm_conv).trans ?_
        rw [ofReal_norm]
        exact le_iSup₂_of_le φ hφ
          (le_iSup (fun R' : {R' : ℝ // 1 ≤ R'} ↦ ‖discreteScaleConv R'.1 φ d₀ j‖ₑ) ⟨R, hR1⟩)
      have hrpow := ENNReal.rpow_le_rpow hgm hp₀.le
      rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le] at hrpow
    have hcard : ((Q r).card : ℝ) = ((2 : ℝ) ^ r) ^ (n : ℝ) := by
      simp [Q, Real.rpow_natCast]
    have hexp_ge : 1 ≤ ((2 : ℝ) ^ r) ^ ((n : ℝ) * (1 - p)) :=
      Real.one_le_rpow (one_le_pow₀ one_le_two)
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp₁))
    have hconst : c₂ ≤ ((Q r).card : ℝ) * (c₁ * ((2 : ℝ) ^ r) ^ (-(n : ℝ))) ^ p := by
      rw [hcard, Real.mul_rpow hc₁_pos.le (by positivity),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)]
      calc c₂ = c₁ ^ p * 1 := by simp [c₂]
        _ ≤ c₁ ^ p * ((2 : ℝ) ^ r) ^ ((n : ℝ) * (1 - p)) :=
            mul_le_mul_of_nonneg_left hexp_ge hc₂_pos.le
        _ = ((2 : ℝ) ^ r) ^ (n : ℝ) * (c₁ ^ p * ((2 : ℝ) ^ r) ^ (-(n : ℝ) * p)) := by
            rw [mul_left_comm (((2 : ℝ) ^ r) ^ (n : ℝ)), ← Real.rpow_add (by positivity)]
            congr 2; ring
    refine (ENNReal.ofReal_le_ofReal hconst).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum hterm
  have hlt_top := hmem.2
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s d₀ j ^ p).toReal / c₂)
  have hN_gt : (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s d₀ j ^ p).toReal < (N : ℝ) * c₂ :=
    (div_lt_iff₀ hc₂_pos).mp hN
  have hsum_ge : ENNReal.ofReal ((N : ℝ) * c₂) ≤
      ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s d₀ j ^ p := by
    have hdisj_set : PairwiseDisjoint (Finset.range N : Set ℕ) Q :=
      fun r₁ _ r₂ _ hne ↦ hQ_disj r₁ r₂ hne
    calc ENNReal.ofReal ((N : ℝ) * c₂)
        = ∑ _r ∈ Finset.range N, ENNReal.ofReal c₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ∑ r ∈ Finset.range N, ∑ j ∈ Q r, discreteGrandMaximalENorm n s d₀ j ^ p :=
          Finset.sum_le_sum fun r _ ↦ hQ_sum r
      _ = ∑ j ∈ (Finset.range N).biUnion Q, discreteGrandMaximalENorm n s d₀ j ^ p :=
          (Finset.sum_biUnion hdisj_set).symm
      _ ≤ ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s d₀ j ^ p :=
          (CompleteLattice.summable).sum_le_tsum _ (fun _ _ ↦ bot_le)
  have hreal_ge := ENNReal.toReal_mono hlt_top.ne hsum_ge
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hc₂_pos.le)] at hreal_ge
  linarith

end Witnesses

end PaperLib.BozaCarroDiscreteHardy
