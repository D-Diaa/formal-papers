/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WeightedWienerAlgebra
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Analytic.InfiniteSum

/-!
# Spatial Duchon–Robert Wiener–Gevrey Spaces on Scaled Tori

This module develops the spatial Duchon–Robert Banach spaces and algebras $B_\rho^m(\mathbb{T}^d)$
of periodic Fourier series on $\mathbb{R}^d / (L_1 \mathbb{Z} \times \cdots \times L_d \mathbb{Z})$
with exponential-polynomial weight $\omega_{\rho, m}(k) = e^{\rho |k|_1} (1 + |k|_1)^m$ on
`Fin d → ℤ`, built directly on `DiscreteConvolution.WeightedAddLpOneAlgebra`.

For $\rho \ge 0$, $\omega_{\rho, m}$ is submultiplicative, endowing
`PaperLib.DuchonRobert.DuchonRobertSpace d ρ m` with a unital commutative complex Banach algebra
structure under discrete convolution. We construct contractive parameter inclusions, idempotent
spectral mode projections, scaled periodic Fourier synthesis and its product-torus lift with Haar
Fourier coefficient inversion, bounded spatial partial derivatives $B_\rho^{m+1} \to B_\rho^m$
satisfying the Leibniz rule and termwise differentiation, the first-order weighted $\ell^1$
characterization of $B_\rho^1$, and real-analyticity on open balls via
`TauCeti.hasFPowerSeriesOnBall_tsum`.

## Main declarations

* `PaperLib.DuchonRobert.duchonRobertL1Norm`, `PaperLib.DuchonRobert.duchonRobertWeight`,
  `PaperLib.DuchonRobert.isSubmultiplicativeWeight_duchonRobertWeight`,
  `PaperLib.DuchonRobert.instIsSubmultiplicativeWeightDuchonRobert`:
  lattice $\ell^1$ norm, exponential-polynomial weight, and submultiplicativity for `0 ≤ ρ`.
* `PaperLib.DuchonRobert.not_isSubmultiplicativeWeight_duchonRobertWeight_zero_of_neg`:
  sharpness for `ρ < 0` (plus an unnamed strict submultiplicativity example in 2D).
* `PaperLib.DuchonRobert.DuchonRobertSpace`, `PaperLib.DuchonRobert.duchonRobertInclusion`,
  `PaperLib.DuchonRobert.duchonRobertModeProj`:
  spatial Duchon–Robert space $B_\rho^m$, contractive inclusions, and spectral mode projections.
* `PaperLib.DuchonRobert.duchonRobertEval`, `PaperLib.DuchonRobert.duchonRobertTorusMap`,
  `PaperLib.DuchonRobert.integral_duchonRobertTorusMap_mul_fourier_eq_coeff`,
  `PaperLib.DuchonRobert.duchonRobertEval_injective`:
  scaled periodic Fourier synthesis, torus lift, Haar inversion, and injectivity.
* `PaperLib.DuchonRobert.duchonRobertPartial`,
  `PaperLib.DuchonRobert.hasDerivAt_duchonRobertEval_update`,
  `PaperLib.DuchonRobert.summable_duchonRobertWeight_one_iff`:
  spatial partial derivatives $B_\rho^{m+1} \to B_\rho^m$, Leibniz rule, termwise derivative, and
  first-order characterization of $B_\rho^1$.
* `PaperLib.DuchonRobert.exists_hasFPowerSeriesOnBall_duchonRobertEval`,
  `PaperLib.DuchonRobert.exists_hasFPowerSeriesOnBall_duchonRobertEval_rho`,
  `PaperLib.DuchonRobert.analyticOnNhd_duchonRobertEval`,
  `PaperLib.DuchonRobert.analyticOnNhd_re_duchonRobertEval`:
  convergent formal multilinear power series on open balls and real-analyticity on `Fin d → ℝ`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open DiscreteConvolution

namespace PaperLib.DuchonRobert

/-! ### Lattice $\ell^1$ norm and Duchon–Robert exponential-polynomial weight -/

section LatticeWeight

/-- The lattice $\ell^1$ norm $|k|_1 = \sum_{i : \mathrm{Fin}\, d} |k_i|$ on `Fin d → ℤ`. -/
@[expose] def duchonRobertL1Norm {d : ℕ} (k : Fin d → ℤ) : ℕ := ∑ i : Fin d, (k i).natAbs

theorem duchonRobertL1Norm_def {d : ℕ} (k : Fin d → ℤ) :
    duchonRobertL1Norm k = ∑ i : Fin d, (k i).natAbs := rfl

@[simp, grind =] theorem duchonRobertL1Norm_zero {d : ℕ} :
    duchonRobertL1Norm (0 : Fin d → ℤ) = 0 := by simp [duchonRobertL1Norm_def]

@[simp] theorem duchonRobertL1Norm_neg {d : ℕ} (k : Fin d → ℤ) :
    duchonRobertL1Norm (-k) = duchonRobertL1Norm k := by simp [duchonRobertL1Norm_def]

/-- Triangle inequality for `duchonRobertL1Norm` under addition. -/
theorem duchonRobertL1Norm_add_le {d : ℕ} (k l : Fin d → ℤ) :
    duchonRobertL1Norm (k + l) ≤ duchonRobertL1Norm k + duchonRobertL1Norm l := by
  rw [duchonRobertL1Norm_def, duchonRobertL1Norm_def, duchonRobertL1Norm_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (k i) (l i)

/-- Triangle inequality for `duchonRobertL1Norm` under subtraction. -/
theorem duchonRobertL1Norm_sub_le {d : ℕ} (k l : Fin d → ℤ) :
    duchonRobertL1Norm (k - l) ≤ duchonRobertL1Norm k + duchonRobertL1Norm l := by
  simpa only [sub_eq_add_neg, duchonRobertL1Norm_neg] using duchonRobertL1Norm_add_le k (-l)

@[simp] theorem duchonRobertL1Norm_single {d : ℕ} (i : Fin d) (n : ℤ) :
    duchonRobertL1Norm (Pi.single i n) = n.natAbs := by
  rw [duchonRobertL1Norm_def, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

private lemma natAbs_le_duchonRobertL1Norm {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    (k i).natAbs ≤ duchonRobertL1Norm k :=
  Finset.single_le_sum (f := fun j : Fin d ↦ (k j).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

/-- The Duchon–Robert weight $\omega_{\rho, m}(k) = \exp(\rho |k|_1) (1 + |k|_1)^m$. -/
@[expose] noncomputable def duchonRobertWeight (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) : ℝ :=
  Real.exp (ρ * (duchonRobertL1Norm k : ℝ)) * (1 + (duchonRobertL1Norm k : ℝ)) ^ m

theorem duchonRobertWeight_def (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    duchonRobertWeight d ρ m k =
      Real.exp (ρ * (duchonRobertL1Norm k : ℝ)) * (1 + (duchonRobertL1Norm k : ℝ)) ^ m := rfl

@[simp, grind =] theorem duchonRobertWeight_zero (d : ℕ) (ρ : ℝ) (m : ℕ) :
    duchonRobertWeight d ρ m 0 = 1 := by simp [duchonRobertWeight_def]

/-- Every value of `duchonRobertWeight` is strictly positive. -/
theorem duchonRobertWeight_pos (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    0 < duchonRobertWeight d ρ m k := by rw [duchonRobertWeight_def]; positivity

/-- Every value of `duchonRobertWeight` is nonnegative. -/
theorem duchonRobertWeight_nonneg (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    0 ≤ duchonRobertWeight d ρ m k := (duchonRobertWeight_pos d ρ m k).le

/-- Every value of `duchonRobertWeight` is nonzero. -/
theorem duchonRobertWeight_ne_zero (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    duchonRobertWeight d ρ m k ≠ 0 := (duchonRobertWeight_pos d ρ m k).ne'

@[simp] theorem duchonRobertWeight_neg (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    duchonRobertWeight d ρ m (-k) = duchonRobertWeight d ρ m k := by simp [duchonRobertWeight_def]

/-- Whenever `0 ≤ ρ`, `1 ≤ duchonRobertWeight d ρ m k`. -/
theorem one_le_duchonRobertWeight {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (k : Fin d → ℤ) :
    1 ≤ duchonRobertWeight d ρ m k :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg _)))
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (duchonRobertL1Norm k)]))

/-- Monotonicity of `duchonRobertWeight` in both `ρ` and `m`. -/
theorem duchonRobertWeight_mono {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂)
    (k : Fin d → ℤ) : duchonRobertWeight d ρ₁ m₁ k ≤ duchonRobertWeight d ρ₂ m₂ k :=
  mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)))
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (duchonRobertL1Norm k)]) hm)
    (by positivity) (by positivity)

/-- Stepping `m` by `1` multiplies `duchonRobertWeight` by `1 + (duchonRobertL1Norm k : ℝ)`. -/
theorem duchonRobertWeight_succ (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    duchonRobertWeight d ρ (m + 1) k =
      (1 + (duchonRobertL1Norm k : ℝ)) * duchonRobertWeight d ρ m k := by
  rw [duchonRobertWeight_def, duchonRobertWeight_def, pow_succ]; ring

/-- For `0 ≤ ρ`, `duchonRobertWeight d ρ m` is a positive submultiplicative weight. -/
theorem isSubmultiplicativeWeight_duchonRobertWeight {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) :
    IsSubmultiplicativeWeight (duchonRobertWeight d ρ m) where
  pos := duchonRobertWeight_pos d ρ m
  map_zero := duchonRobertWeight_zero d ρ m
  submul k l := by
    rw [duchonRobertWeight_def, duchonRobertWeight_def, duchonRobertWeight_def]
    have htri : (duchonRobertL1Norm (k + l) : ℝ) ≤
        (duchonRobertL1Norm k : ℝ) + (duchonRobertL1Norm l : ℝ) := by
      exact_mod_cast duchonRobertL1Norm_add_le k l
    have hexp : Real.exp (ρ * (duchonRobertL1Norm (k + l) : ℝ)) ≤
        Real.exp (ρ * (duchonRobertL1Norm k : ℝ)) * Real.exp (ρ * (duchonRobertL1Norm l : ℝ)) := by
      rw [← Real.exp_add, ← mul_add]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htri hρ)
    have hbase : 1 + (duchonRobertL1Norm (k + l) : ℝ) ≤
        (1 + (duchonRobertL1Norm k : ℝ)) * (1 + (duchonRobertL1Norm l : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (duchonRobertL1Norm k),
        Nat.cast_nonneg (α := ℝ) (duchonRobertL1Norm l)]
    have hpoly : (1 + (duchonRobertL1Norm (k + l) : ℝ)) ^ m ≤
        (1 + (duchonRobertL1Norm k : ℝ)) ^ m * (1 + (duchonRobertL1Norm l : ℝ)) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase m
    exact (mul_le_mul hexp hpoly (by positivity) (by positivity)).trans_eq (by ring)

/-- Instance registering `IsSubmultiplicativeWeight (duchonRobertWeight d ρ m)` under
`[Fact (0 ≤ ρ)]`. -/
instance instIsSubmultiplicativeWeightDuchonRobert (d : ℕ) (ρ : ℝ) (m : ℕ) [Fact (0 ≤ ρ)] :
    IsSubmultiplicativeWeight (duchonRobertWeight d ρ m) :=
  isSubmultiplicativeWeight_duchonRobertWeight Fact.out m

/-- Sharpness of `0 ≤ ρ`: in dimension `0 < d`, `duchonRobertWeight d ρ 0` is not submultiplicative
when `ρ < 0`. -/
theorem not_isSubmultiplicativeWeight_duchonRobertWeight_zero_of_neg {d : ℕ} {ρ : ℝ} (hd : 0 < d)
    (hρ : ρ < 0) : ¬ IsSubmultiplicativeWeight (duchonRobertWeight d ρ 0) := by
  intro h; let e : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have hsub := h.submul e (-e)
  have he : duchonRobertWeight d ρ 0 e = Real.exp ρ := by simp [e, duchonRobertWeight_def]
  rw [add_neg_cancel, duchonRobertWeight_zero, duchonRobertWeight_neg, he, ← Real.exp_add,
    Real.one_le_exp_iff] at hsub; linarith

/-- Concrete 2D witness on `Fin 2 → ℤ` (`ρ = 1, m = 1`) of strict submultiplicativity (`1 < 9e^4`).
-/
example :
    let e : Fin 2 → ℤ := ![1, 1]
    duchonRobertWeight 2 1 1 (e + -e) = 1 ∧
      duchonRobertWeight 2 1 1 e * duchonRobertWeight 2 1 1 (-e) = 9 * Real.exp 4 ∧
      duchonRobertWeight 2 1 1 (e + -e) <
        duchonRobertWeight 2 1 1 e * duchonRobertWeight 2 1 1 (-e) := by
  intro e
  have hw : duchonRobertWeight 2 1 1 e = 3 * Real.exp 2 := by
    have he_norm : duchonRobertL1Norm e = 2 := by simp [e, duchonRobertL1Norm_def, Fin.sum_univ_two]
    rw [duchonRobertWeight_def, he_norm]; norm_num; ring
  have hprod : duchonRobertWeight 2 1 1 e * duchonRobertWeight 2 1 1 (-e) = 9 * Real.exp 4 := by
    rw [duchonRobertWeight_neg, hw, show 3 * Real.exp 2 * (3 * Real.exp 2) =
      9 * (Real.exp 2 * Real.exp 2) by ring, ← Real.exp_add]; norm_num
  have hexp : 1 < Real.exp 4 := Real.one_lt_exp_iff.2 (by norm_num)
  exact ⟨by rw [add_neg_cancel, duchonRobertWeight_zero], hprod,
    by rw [add_neg_cancel, duchonRobertWeight_zero]; linarith⟩

end LatticeWeight

/-! ### Spatial Duchon–Robert space $B_\rho^m(\mathbb{T}^d)$, inclusions, and mode projections -/

noncomputable section SpaceAndProjections

/-- The spatial Duchon–Robert Wiener–Gevrey space $B_\rho^m(\mathbb{T}^d)$, defined as the weighted
discrete $\ell^1$ algebra on `Fin d → ℤ` with weight `duchonRobertWeight d ρ m`. -/
abbrev DuchonRobertSpace (d : ℕ) (ρ : ℝ) (m : ℕ) :=
  WeightedAddLpOneAlgebra (Fin d → ℤ) (duchonRobertWeight d ρ m)

private lemma complex_duchonRobertWeight_ne_zero (d : ℕ) (ρ : ℝ) (m : ℕ) (k : Fin d → ℤ) :
    (duchonRobertWeight d ρ m k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (duchonRobertWeight_ne_zero d ρ m k)

private lemma coeff_single_self_any {d : ℕ} {ρ : ℝ} {m : ℕ} (k : Fin d → ℤ) (c : ℂ) :
    (WeightedAddLpOneAlgebra.single k c : DuchonRobertSpace d ρ m).coeff k = c := by
  rw [WeightedAddLpOneAlgebra.coeff_def, WeightedAddLpOneAlgebra.ofWeightedConv_single_self,
    mul_div_cancel_right₀ _ (complex_duchonRobertWeight_ne_zero d ρ m k)]

private lemma memℓp_cross_mul {G : Type*} {ω₂ : G → ℝ} (s : G → ℂ) (M : ℝ) (hs : ∀ g, ‖s g‖ ≤ M)
    (a : WeightedAddLpOneAlgebra G ω₂) : Memℓp (fun g : G ↦ s g * a.ofWeightedConv g) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun g ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hs g) (norm_nonneg _))
    (a.summable_norm_ofWeightedConv.mul_left M)

private lemma norm_toWeightedConv_cross_mul_le {G : Type*} {ω₁ ω₂ : G → ℝ} (s : G → ℂ) (M : ℝ)
    (hs : ∀ g, ‖s g‖ ≤ M) (a : WeightedAddLpOneAlgebra G ω₂) :
    ‖(WeightedAddLpOneAlgebra.toWeightedConv ⟨fun g : G ↦ s g * a.ofWeightedConv g,
      memℓp_cross_mul s M hs a⟩ : WeightedAddLpOneAlgebra G ω₁)‖ ≤ M * ‖a‖ :=
  hasSum_le (fun g ↦ by
      change ‖s g * a.ofWeightedConv g‖ ≤ M * ‖a.ofWeightedConv g‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hs g) (norm_nonneg _))
    (WeightedAddLpOneAlgebra.hasSum_norm_ofWeightedConv _)
    ((WeightedAddLpOneAlgebra.hasSum_norm_ofWeightedConv a).mul_left M)

private lemma continuous_toWeightedConv_cross_mul {G : Type*} {ω₁ ω₂ : G → ℝ} (s : G → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hs : ∀ g, ‖s g‖ ≤ M) :
    Continuous (fun a : WeightedAddLpOneAlgebra G ω₂ ↦
      (WeightedAddLpOneAlgebra.toWeightedConv ⟨fun g : G ↦ s g * a.ofWeightedConv g,
        memℓp_cross_mul s M hs a⟩ : WeightedAddLpOneAlgebra G ω₁)) := by
  refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk M hM) fun a b ↦ ?_).continuous
  rw [NNReal.coe_mk, dist_eq_norm, dist_eq_norm, show
    (WeightedAddLpOneAlgebra.toWeightedConv ⟨fun g ↦ s g * a.ofWeightedConv g,
        memℓp_cross_mul s M hs a⟩ : WeightedAddLpOneAlgebra G ω₁) -
      WeightedAddLpOneAlgebra.toWeightedConv ⟨fun g ↦ s g * b.ofWeightedConv g,
        memℓp_cross_mul s M hs b⟩ =
      WeightedAddLpOneAlgebra.toWeightedConv ⟨fun g ↦ s g * (a - b).ofWeightedConv g,
        memℓp_cross_mul s M hs (a - b)⟩ by ext g; simp [mul_sub]]
  exact norm_toWeightedConv_cross_mul_le s M hs (a - b)

private lemma toWeightedConv_cross_mul_single {G : Type*} {ω₁ ω₂ : G → ℝ} (s : G → ℂ) (M : ℝ)
    (hs : ∀ g, ‖s g‖ ≤ M) (g₀ : G) (c c' : ℂ)
    (hc : s g₀ * (c * (ω₂ g₀ : ℂ)) = c' * (ω₁ g₀ : ℂ)) :
    (WeightedAddLpOneAlgebra.toWeightedConv
      ⟨fun g : G ↦ s g * (WeightedAddLpOneAlgebra.single (ω := ω₂) g₀ c).ofWeightedConv g,
        memℓp_cross_mul s M hs _⟩ : WeightedAddLpOneAlgebra G ω₁) =
      WeightedAddLpOneAlgebra.single g₀ c' := by
  apply WeightedAddLpOneAlgebra.ext; ext l
  change s l * (WeightedAddLpOneAlgebra.single (ω := ω₂) g₀ c).ofWeightedConv l =
    (WeightedAddLpOneAlgebra.single (ω := ω₁) g₀ c').ofWeightedConv l
  by_cases hlg : l = g₀
  · subst hlg; simpa [WeightedAddLpOneAlgebra.ofWeightedConv_single_self] using hc
  · rw [WeightedAddLpOneAlgebra.ofWeightedConv_single_of_ne _ hlg,
      WeightedAddLpOneAlgebra.ofWeightedConv_single_of_ne _ hlg, mul_zero]

private lemma norm_weightRatio_le_one {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂)
    (hm : m₁ ≤ m₂) (k : Fin d → ℤ) :
    ‖((duchonRobertWeight d ρ₁ m₁ k / duchonRobertWeight d ρ₂ m₂ k : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (duchonRobertWeight_nonneg d ρ₁ m₁ k)
    (duchonRobertWeight_nonneg d ρ₂ m₂ k))]
  exact div_le_one_of_le₀ (duchonRobertWeight_mono hρ hm k) (duchonRobertWeight_nonneg d ρ₂ m₂ k)

/-- Contractive inclusion `DuchonRobertSpace d ρ₂ m₂ →L[ℂ] DuchonRobertSpace d ρ₁ m₁` for
`ρ₁ ≤ ρ₂` and `m₁ ≤ m₂`, preserving all Fourier coefficients. -/
def duchonRobertInclusion {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) :
    DuchonRobertSpace d ρ₂ m₂ →L[ℂ] DuchonRobertSpace d ρ₁ m₁ where
  toFun f := WeightedAddLpOneAlgebra.toWeightedConv
    ⟨fun k ↦ ((duchonRobertWeight d ρ₁ m₁ k / duchonRobertWeight d ρ₂ m₂ k : ℝ) : ℂ) *
      f.ofWeightedConv k, by exact memℓp_cross_mul _ 1 (norm_weightRatio_le_one hρ hm) f⟩
  map_add' f g := by ext k; simp [mul_add]
  map_smul' c f := by ext k; simp [mul_left_comm]
  cont := by
    exact continuous_toWeightedConv_cross_mul _ 1 zero_le_one (norm_weightRatio_le_one hρ hm)

@[simp, grind =] theorem coeff_duchonRobertInclusion {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ}
    (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) (f : DuchonRobertSpace d ρ₂ m₂) (k : Fin d → ℤ) :
    (duchonRobertInclusion hρ hm f).coeff k = f.coeff k := by
  change (((duchonRobertWeight d ρ₁ m₁ k / duchonRobertWeight d ρ₂ m₂ k : ℝ) : ℂ) *
    f.ofWeightedConv k) / (duchonRobertWeight d ρ₁ m₁ k : ℂ) = f.coeff k
  have h1 := complex_duchonRobertWeight_ne_zero d ρ₁ m₁ k
  rw [Complex.ofReal_div, WeightedAddLpOneAlgebra.coeff_def]; field_simp [h1]

/-- `duchonRobertInclusion` is norm-contractive: `‖duchonRobertInclusion hρ hm f‖ ≤ ‖f‖`. -/
theorem norm_duchonRobertInclusion_le {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂)
    (hm : m₁ ≤ m₂) (f : DuchonRobertSpace d ρ₂ m₂) : ‖duchonRobertInclusion hρ hm f‖ ≤ ‖f‖ :=
  (norm_toWeightedConv_cross_mul_le (ω₁ := duchonRobertWeight d ρ₁ m₁) _ 1
    (norm_weightRatio_le_one hρ hm) f).trans_eq (one_mul ‖f‖)

/-- Operator norm bound `‖duchonRobertInclusion hρ hm‖ ≤ 1`. -/
theorem opNorm_duchonRobertInclusion_le {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂)
    (hm : m₁ ≤ m₂) : ‖duchonRobertInclusion (d := d) hρ hm‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_duchonRobertInclusion_le hρ hm f

@[simp] theorem duchonRobertInclusion_single {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} (hρ : ρ₁ ≤ ρ₂)
    (hm : m₁ ≤ m₂) (k : Fin d → ℤ) (c : ℂ) :
    duchonRobertInclusion hρ hm (WeightedAddLpOneAlgebra.single k c) =
      WeightedAddLpOneAlgebra.single k c := by
  refine toWeightedConv_cross_mul_single _ 1 (norm_weightRatio_le_one hρ hm) k c c ?_
  have h2 := complex_duchonRobertWeight_ne_zero d ρ₂ m₂ k
  rw [Complex.ofReal_div]; field_simp [h2]

/-- When `0 ≤ ρ₁` and `0 ≤ ρ₂`, `duchonRobertInclusion` preserves convolution products. -/
theorem duchonRobertInclusion_mul {d : ℕ} {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ} [Fact (0 ≤ ρ₁)] [Fact (0 ≤ ρ₂)]
    (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) (f g : DuchonRobertSpace d ρ₂ m₂) :
    duchonRobertInclusion hρ hm (f * g) =
      duchonRobertInclusion hρ hm f * duchonRobertInclusion hρ hm g := by
  apply WeightedAddLpOneAlgebra.ext_coeff; intro k; simp

/-- Spectral mode projection onto `S : Set (Fin d → ℤ)` on `DuchonRobertSpace d ρ m`. -/
@[expose] def duchonRobertModeProj {d : ℕ} {ρ : ℝ} {m : ℕ} (S : Set (Fin d → ℤ)) :
    DuchonRobertSpace d ρ m →L[ℂ] DuchonRobertSpace d ρ m :=
  WeightedAddLpOneAlgebra.weightedMultiplier (S.indicator fun _ ↦ (1 : ℂ)) 1 zero_le_one fun k ↦ by
    by_cases hk : k ∈ S <;> simp [hk]

theorem duchonRobertModeProj_def {d : ℕ} {ρ : ℝ} {m : ℕ} (S : Set (Fin d → ℤ)) :
    duchonRobertModeProj (ρ := ρ) (m := m) S =
      WeightedAddLpOneAlgebra.weightedMultiplier (S.indicator fun _ ↦ (1 : ℂ)) 1 zero_le_one
        (fun k ↦ by by_cases hk : k ∈ S <;> simp [hk]) := rfl

@[simp, grind =] theorem coeff_duchonRobertModeProj {d : ℕ} {ρ : ℝ} {m : ℕ} (S : Set (Fin d → ℤ))
    (f : DuchonRobertSpace d ρ m) (k : Fin d → ℤ) :
    (duchonRobertModeProj S f).coeff k = S.indicator f.coeff k := by
  rw [duchonRobertModeProj_def, WeightedAddLpOneAlgebra.coeff_weightedMultiplier_apply]
  by_cases hk : k ∈ S <;> simp [hk]

/-- `duchonRobertModeProj S` is norm-contractive: `‖duchonRobertModeProj S f‖ ≤ ‖f‖`. -/
theorem norm_duchonRobertModeProj_le {d : ℕ} {ρ : ℝ} {m : ℕ} (S : Set (Fin d → ℤ))
    (f : DuchonRobertSpace d ρ m) : ‖duchonRobertModeProj S f‖ ≤ ‖f‖ := by
  rw [duchonRobertModeProj_def]
  simpa only [one_mul] using WeightedAddLpOneAlgebra.norm_weightedMultiplier_le _ 1 zero_le_one _ f

/-- Operator norm bound `‖duchonRobertModeProj S‖ ≤ 1`. -/
theorem opNorm_duchonRobertModeProj_le {d : ℕ} {ρ : ℝ} {m : ℕ} (S : Set (Fin d → ℤ)) :
    ‖duchonRobertModeProj (d := d) (ρ := ρ) (m := m) S‖ ≤ 1 :=
  WeightedAddLpOneAlgebra.opNorm_weightedMultiplier_le _ 1 zero_le_one _

/-- Idempotence of `duchonRobertModeProj S` on `DuchonRobertSpace d ρ m`. -/
@[simp] theorem duchonRobertModeProj_idem {d : ℕ} {ρ : ℝ} {m : ℕ} (S : Set (Fin d → ℤ))
    (f : DuchonRobertSpace d ρ m) :
    duchonRobertModeProj S (duchonRobertModeProj S f) = duchonRobertModeProj S f := by
  ext k; simp only [duchonRobertModeProj_def,
    WeightedAddLpOneAlgebra.ofWeightedConv_weightedMultiplier_apply]
  by_cases hk : k ∈ S <;> simp [hk]

/-- `duchonRobertModeProj S` fixes `single k c` when `k ∈ S`. -/
theorem duchonRobertModeProj_single_of_mem {d : ℕ} {ρ : ℝ} {m : ℕ} {S : Set (Fin d → ℤ)}
    {k : Fin d → ℤ} (hk : k ∈ S) (c : ℂ) :
    duchonRobertModeProj (ρ := ρ) (m := m) S (WeightedAddLpOneAlgebra.single k c) =
      WeightedAddLpOneAlgebra.single k c := by
  rw [duchonRobertModeProj_def, WeightedAddLpOneAlgebra.weightedMultiplier_single,
    Set.indicator_of_mem hk, one_mul]

/-- `duchonRobertModeProj S` annihilates `single k c` when `k ∉ S`. -/
theorem duchonRobertModeProj_single_of_notMem {d : ℕ} {ρ : ℝ} {m : ℕ} {S : Set (Fin d → ℤ)}
    {k : Fin d → ℤ} (hk : k ∉ S) (c : ℂ) :
    duchonRobertModeProj (ρ := ρ) (m := m) S (WeightedAddLpOneAlgebra.single k c) = 0 := by
  rw [duchonRobertModeProj_def, WeightedAddLpOneAlgebra.weightedMultiplier_single,
    Set.indicator_of_notMem hk, zero_mul, WeightedAddLpOneAlgebra.single_zero]

end SpaceAndProjections

/-! ### Scaled periodic Fourier synthesis, torus lift, Haar inversion, and partial derivatives -/

noncomputable section SynthesisAndCalculus

/-- Scaled periodic Fourier synthesis of `f : DuchonRobertSpace d ρ m` at `x : Fin d → ℝ`. -/
@[expose] def duchonRobertEval {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (f : DuchonRobertSpace d ρ m)
    (x : Fin d → ℝ) : ℂ :=
  ∑' k : Fin d → ℤ, f.coeff k *
    Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) / (L i : ℂ))

theorem duchonRobertEval_def {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (f : DuchonRobertSpace d ρ m)
    (x : Fin d → ℝ) : duchonRobertEval L f x = ∑' k : Fin d → ℤ, f.coeff k *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) / (L i : ℂ)) := rfl

private def expMode {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) / (L i : ℂ))

private lemma duchonRobertEval_eq_tsum_expMode {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ}
    (f : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) :
    duchonRobertEval L f x = ∑' k : Fin d → ℤ, f.coeff k * expMode L k x := rfl

private lemma expMode_zero {d : ℕ} (L : Fin d → ℝ) (x : Fin d → ℝ) : expMode L 0 x = 1 := by
  simp [expMode]

private lemma continuous_expMode {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) :
    Continuous (expMode L k) := by unfold expMode; fun_prop

private lemma abs_real_int_eq_natAbs (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma norm_expMode {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖expMode L k x‖ = 1 := by
  rw [expMode, show 2 * Real.pi * Complex.I * (∑ i : Fin d, (k i : ℂ) * (x i : ℂ) / (L i : ℂ)) =
    (((2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i / L i : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma expMode_add {d : ℕ} (L : Fin d → ℝ) (k l : Fin d → ℤ) (x : Fin d → ℝ) :
    expMode L (k + l) x = expMode L k x * expMode L l x := by
  rw [expMode, expMode, expMode, ← Complex.exp_add]; congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add]

private lemma norm_two_pi_I_mul_int_div (n : ℤ) (T : ℝ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (T : ℂ)‖ = 2 * Real.pi * (n.natAbs : ℝ) / |T| := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
    abs_real_int_eq_natAbs, Complex.norm_real, Real.norm_eq_abs]

private lemma summable_norm_coeff_of_nonneg {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ}
    (f : DuchonRobertSpace d ρ m) : Summable fun k : Fin d → ℤ ↦ ‖f.coeff k‖ := by
  let hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) hρ m
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ le_mul_of_one_le_right (norm_nonneg _) (one_le_duchonRobertWeight hρ m k))
    (WeightedAddLpOneAlgebra.summable_norm_mul_weight f)

/-- When `0 ≤ ρ`, the Fourier series terms in `duchonRobertEval L f x` are summable. -/
theorem summable_duchonRobertEval_term {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (hρ : 0 ≤ ρ)
    (f : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) : Summable fun k : Fin d → ℤ ↦ f.coeff k *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) / (L i : ℂ)) := by
  change Summable fun k : Fin d → ℤ ↦ f.coeff k * expMode L k x
  exact Summable.of_norm (by
    simpa only [norm_mul, norm_expMode, mul_one] using summable_norm_coeff_of_nonneg hρ f)

/-- Pointwise $L^\infty$ bound: when `0 ≤ ρ`, `‖duchonRobertEval L f x‖ ≤ ‖f‖`. -/
theorem norm_duchonRobertEval_le {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (hρ : 0 ≤ ρ)
    (f : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) : ‖duchonRobertEval L f x‖ ≤ ‖f‖ := by
  let hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) hρ m
  rw [duchonRobertEval_eq_tsum_expMode, ← WeightedAddLpOneAlgebra.tsum_norm_mul_weight f]
  have hnorm_sum : Summable fun k : Fin d → ℤ ↦ ‖f.coeff k * expMode L k x‖ := by
    simpa only [norm_mul, norm_expMode, mul_one] using summable_norm_coeff_of_nonneg hρ f
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum (fun k ↦ ?_) (WeightedAddLpOneAlgebra.summable_norm_mul_weight f))
  rw [norm_mul, norm_expMode, mul_one]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_duchonRobertWeight hρ m k)

/-- When `0 ≤ ρ`, `duchonRobertEval L f` is continuous on `Fin d → ℝ`. -/
theorem continuous_duchonRobertEval {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (hρ : 0 ≤ ρ)
    (f : DuchonRobertSpace d ρ m) : Continuous (duchonRobertEval L f) :=
  continuous_tsum (fun k ↦ continuous_const.mul (continuous_expMode L k))
    (summable_norm_coeff_of_nonneg hρ f) fun k x ↦ by
      change ‖f.coeff k * expMode L k x‖ ≤ ‖f.coeff k‖; rw [norm_mul, norm_expMode, mul_one]

/-- Periodicity of `duchonRobertEval L f` in coordinate `i` when `L i ≠ 0`. -/
theorem duchonRobertEval_periodic {d : ℕ} {L : Fin d → ℝ} {i : Fin d} (hL : L i ≠ 0) {ρ : ℝ}
    {m : ℕ} (f : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) :
    duchonRobertEval L f (Function.update x i (x i + L i)) = duchonRobertEval L f x := by
  rw [duchonRobertEval_eq_tsum_expMode, duchonRobertEval_eq_tsum_expMode]
  refine tsum_congr fun k ↦ congrArg (f.coeff k * ·) ?_
  have hLC : (L i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL
  have hsum : (∑ j : Fin d, (k j : ℂ) * (Function.update x i (x i + L i) j : ℂ) / (L j : ℂ)) =
      (∑ j : Fin d, (k j : ℂ) * (x j : ℂ) / (L j : ℂ)) + (k i : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      Function.update_self, Complex.ofReal_add, mul_add, add_div, mul_div_cancel_right₀ _ hLC]; ring
  have hper : Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ)) = 1 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (k i)
  rw [expMode, expMode, hsum, mul_add, Complex.exp_add, hper, mul_one]

@[simp] theorem duchonRobertEval_zero {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (x : Fin d → ℝ) :
    duchonRobertEval L (0 : DuchonRobertSpace d ρ m) x = 0 := by simp [duchonRobertEval_def]

/-- When `0 ≤ ρ`, `duchonRobertEval` is additive in `f`. -/
theorem duchonRobertEval_add {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (hρ : 0 ≤ ρ)
    (f g : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) :
    duchonRobertEval L (f + g) x = duchonRobertEval L f x + duchonRobertEval L g x := by
  simp only [duchonRobertEval_def, WeightedAddLpOneAlgebra.coeff_add, add_mul]
  exact (summable_duchonRobertEval_term L hρ f x).tsum_add (summable_duchonRobertEval_term L hρ g x)

/-- When `0 ≤ ρ`, `duchonRobertEval` preserves subtraction in `f`. -/
theorem duchonRobertEval_sub {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (hρ : 0 ≤ ρ)
    (f g : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) :
    duchonRobertEval L (f - g) x = duchonRobertEval L f x - duchonRobertEval L g x := by
  simp only [duchonRobertEval_def, WeightedAddLpOneAlgebra.coeff_sub, sub_mul]
  exact (summable_duchonRobertEval_term L hρ f x).tsum_sub (summable_duchonRobertEval_term L hρ g x)

/-- `duchonRobertEval` commutes with complex scalar multiplication. -/
theorem duchonRobertEval_smul {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (c : ℂ)
    (f : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) :
    duchonRobertEval L (c • f) x = c * duchonRobertEval L f x := by
  simp only [duchonRobertEval_def, WeightedAddLpOneAlgebra.coeff_smul, mul_assoc]
  exact tsum_mul_left

@[simp] theorem duchonRobertEval_single {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (k : Fin d → ℤ)
    (c : ℂ) (x : Fin d → ℝ) :
    duchonRobertEval L (WeightedAddLpOneAlgebra.single k c : DuchonRobertSpace d ρ m) x =
      c * Complex.exp
        (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) / (L i : ℂ)) := by
  rw [duchonRobertEval_def, tsum_eq_single k (fun l hl ↦ by
    rw [WeightedAddLpOneAlgebra.coeff_single_of_ne c hl, zero_mul]), coeff_single_self_any]

/-- When `0 ≤ ρ`, `duchonRobertEval` maps the convolution unit `1` to `1`. -/
theorem duchonRobertEval_one {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (hρ : 0 ≤ ρ)
    (x : Fin d → ℝ) : duchonRobertEval L (1 : DuchonRobertSpace d ρ m) x = 1 := by
  let hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) hρ m
  rw [duchonRobertEval_eq_tsum_expMode, tsum_eq_single 0 (fun k hk ↦ by
    rw [WeightedAddLpOneAlgebra.coeff_one_of_ne hk, zero_mul]),
    @WeightedAddLpOneAlgebra.coeff_one_zero _ _ _ hω, expMode_zero, mul_one]

/-- Convolution-to-pointwise-product homomorphism property under `[Fact (0 ≤ ρ)]`. -/
theorem duchonRobertEval_mul {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} [Fact (0 ≤ ρ)] {m : ℕ}
    (f g : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) :
    duchonRobertEval L (f * g) x = duchonRobertEval L f x * duchonRobertEval L g x := by
  have hρ : 0 ≤ ρ := Fact.out
  rw [duchonRobertEval_eq_tsum_expMode, duchonRobertEval_eq_tsum_expMode,
    duchonRobertEval_eq_tsum_expMode]
  have hf_norm : Summable fun h : Fin d → ℤ ↦ ‖f.coeff h * expMode L h x‖ := by
    simpa only [norm_mul, norm_expMode, mul_one] using summable_norm_coeff_of_nonneg hρ f
  have hg_norm : Summable fun l : Fin d → ℤ ↦ ‖g.coeff l * expMode L l x‖ := by
    simpa only [norm_mul, norm_expMode, mul_one] using summable_norm_coeff_of_nonneg hρ g
  rw [tsum_mul_tsum_of_summable_norm hf_norm hg_norm]
  let σ : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    ⟨fun p ↦ (p.2, p.1 - p.2), fun q ↦ (q.1 + q.2, q.1), fun p ↦ by simp, fun q ↦ by simp⟩
  have hprod_norm : Summable fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖(f.coeff q.1 * expMode L q.1 x) * (g.coeff q.2 * expMode L q.2 x)‖ := by
    simpa only [norm_mul] using
      hf_norm.mul_of_nonneg hg_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hσ_sum : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (f.coeff (σ p).1 * expMode L (σ p).1 x) * (g.coeff (σ p).2 * expMode L (σ p).2 x) :=
    σ.summable_iff.2 hprod_norm.of_norm
  rw [← σ.tsum_eq, hσ_sum.tsum_prod]
  refine tsum_congr fun k ↦ ?_
  rw [WeightedAddLpOneAlgebra.coeff_mul_apply,
    ← (WeightedAddLpOneAlgebra.summable_coeff_mul_sub f g k).tsum_mul_right (expMode L k x)]
  exact tsum_congr fun h ↦ by
    rw [show expMode L k x = expMode L h x * expMode L (k - h) x by
      rw [← expMode_add, add_sub_cancel]]; simp only [σ, Equiv.coe_fn_mk]; ring

@[simp] theorem duchonRobertEval_inclusion {d : ℕ} (L : Fin d → ℝ) {ρ₁ ρ₂ : ℝ} {m₁ m₂ : ℕ}
    (hρ : ρ₁ ≤ ρ₂) (hm : m₁ ≤ m₂) (f : DuchonRobertSpace d ρ₂ m₂) (x : Fin d → ℝ) :
    duchonRobertEval L (duchonRobertInclusion hρ hm f) x = duchonRobertEval L f x := by
  simp only [duchonRobertEval_def, coeff_duchonRobertInclusion]

/-- Continuous lift of `f : DuchonRobertSpace d ρ m` (for `0 ≤ ρ`) to the product torus
`∀ i : Fin d, AddCircle (L i)`, defined by `z ↦ ∑' k, f.coeff k * ∏ i, fourier (k i) (z i)`. -/
@[expose] def duchonRobertTorusMap {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ}
    (f : DuchonRobertSpace d ρ m) : C(∀ i : Fin d, AddCircle (L i), ℂ) where
  toFun z := ∑' k : Fin d → ℤ, f.coeff k * ∏ i : Fin d, fourier (k i) (z i)
  continuous_toFun := by
    refine continuous_tsum (fun k ↦ by fun_prop) (summable_norm_coeff_of_nonneg hρ f) fun k z ↦ ?_
    rw [norm_mul, norm_prod, Finset.prod_eq_one fun i _ ↦ by rw [fourier_apply, Circle.norm_coe],
      mul_one]

@[simp, grind =] theorem duchonRobertTorusMap_apply {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {m : ℕ} (f : DuchonRobertSpace d ρ m) (z : ∀ i : Fin d, AddCircle (L i)) :
    duchonRobertTorusMap L hρ f z =
      ∑' k : Fin d → ℤ, f.coeff k * ∏ i : Fin d, fourier (k i) (z i) := rfl

/-- Evaluating `duchonRobertTorusMap L hρ f` on `(fun i ↦ (x i : AddCircle (L i)))` recovers
`duchonRobertEval L f x`. -/
theorem duchonRobertTorusMap_coe {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ}
    (f : DuchonRobertSpace d ρ m) (x : Fin d → ℝ) :
    duchonRobertTorusMap L hρ f (fun i ↦ (x i : AddCircle (L i))) = duchonRobertEval L f x := by
  rw [duchonRobertTorusMap_apply, duchonRobertEval_def]
  refine tsum_congr fun k ↦ congrArg (f.coeff k * ·) ?_
  have hprod : (∏ i : Fin d, fourier (k i) (x i : AddCircle (L i))) =
      ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I * ((k i : ℂ) * (x i : ℂ) / (L i : ℂ))) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [fourier_coe_apply]; congr 1; ring
  rw [hprod, ← Complex.exp_sum, Finset.mul_sum]

private lemma integral_addCircle_fourier {T : ℝ} [hT : Fact (0 < T)] (n : ℤ) :
    (∫ t : AddCircle T, fourier n t ∂AddCircle.haarAddCircle) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hn hT.out)

/-- Haar Fourier coefficient inversion on `∀ i : Fin d, AddCircle (L i)`: integrating
`duchonRobertTorusMap L hρ f` against `∏ i, fourier (-k i)` recovers `f.coeff k`. -/
theorem integral_duchonRobertTorusMap_mul_fourier_eq_coeff {d : ℕ} (L : Fin d → ℝ)
    [∀ i, Fact (0 < L i)] {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ} (f : DuchonRobertSpace d ρ m)
    (k : Fin d → ℤ) : (∫ z : (∀ i : Fin d, AddCircle (L i)),
      duchonRobertTorusMap L hρ f z * ∏ i : Fin d, fourier (-k i) (z i)
        ∂(MeasureTheory.Measure.pi fun _ ↦ AddCircle.haarAddCircle)) = f.coeff k := by
  let μ : Measure (∀ i : Fin d, AddCircle (L i)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let F : (Fin d → ℤ) → (∀ i : Fin d, AddCircle (L i)) → ℂ := fun l z ↦
    (f.coeff l * ∏ i : Fin d, fourier (l i) (z i)) * ∏ i : Fin d, fourier (-k i) (z i)
  simp_rw [duchonRobertTorusMap_apply, ← tsum_mul_right]
  have hmeas (l : Fin d → ℤ) : AEStronglyMeasurable (F l) μ :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hnorm_F (l : Fin d → ℤ) (z : ∀ i : Fin d, AddCircle (L i)) : ‖F l z‖ = ‖f.coeff l‖ := by
    simp only [F, norm_mul, norm_prod]
    rw [Finset.prod_eq_one fun i _ ↦ by rw [fourier_apply, Circle.norm_coe],
      Finset.prod_eq_one fun i _ ↦ by rw [fourier_apply, Circle.norm_coe], mul_one, mul_one]
  have hlint : (∑' l : Fin d → ℤ, ∫⁻ z, ‖F l z‖ₑ ∂μ) ≠ ∞ := by
    have hterm (l : Fin d → ℤ) : (∫⁻ z, ‖F l z‖ₑ ∂μ) = ENNReal.ofReal ‖f.coeff l‖ := by
      simp_rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm_F]
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [hterm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_coeff_of_nonneg hρ f)]
    exact ENNReal.ofReal_ne_top
  rw [show (∫ z, (∑' l, (f.coeff l * ∏ i, fourier (l i) (z i)) * ∏ i, fourier (-k i) (z i)) ∂μ) =
    ∫ z, (∑' l, F l z) ∂μ from rfl, integral_tsum hmeas hlint, tsum_eq_single k]
  · simp_rw [show ∀ z, F k z = f.coeff k from fun z ↦ by
      simp only [F, mul_assoc, ← Finset.prod_mul_distrib, ← fourier_add, add_neg_cancel,
        fourier_zero, Finset.prod_const_one, mul_one]]
    rw [integral_const, probReal_univ, one_smul]
  · intro l hl
    simp_rw [show ∀ z, F l z = f.coeff l * ∏ i : Fin d, fourier (l i - k i) (z i) from fun z ↦ by
      simp only [F, mul_assoc, ← Finset.prod_mul_distrib, ← fourier_add, sub_eq_add_neg]]
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hl
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀), mul_zero]
    rw [integral_addCircle_fourier]; simp [sub_ne_zero.2 hi₀]

/-- Injectivity of `duchonRobertEval L` when `∀ i, 0 < L i` and `0 ≤ ρ`. -/
theorem duchonRobertEval_injective {d : ℕ} {L : Fin d → ℝ} {ρ : ℝ} {m : ℕ} (hL : ∀ i, 0 < L i)
    (hρ : 0 ≤ ρ) : Function.Injective (duchonRobertEval L (ρ := ρ) (m := m)) := by
  let hLFact : ∀ i : Fin d, Fact (0 < L i) := fun i ↦ ⟨hL i⟩
  let hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) hρ m
  intro f g hfg
  have htorus : duchonRobertTorusMap L hρ f = duchonRobertTorusMap L hρ g := by
    ext z; rw [← show (fun i ↦ ((Quotient.out (z i) : ℝ) : AddCircle (L i))) = z from
      funext fun i ↦ Quotient.out_eq (z i), duchonRobertTorusMap_coe, duchonRobertTorusMap_coe,
      congrFun hfg _]
  apply WeightedAddLpOneAlgebra.ext_coeff; intro k
  rw [← integral_duchonRobertTorusMap_mul_fourier_eq_coeff L hρ f k,
    ← integral_duchonRobertTorusMap_mul_fourier_eq_coeff L hρ g k, htorus]

private lemma norm_partialSymbol_le {d : ℕ} (L : Fin d → ℝ) (i : Fin d) (k : Fin d → ℤ) :
    ‖((2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) / (1 + (duchonRobertL1Norm k : ℂ)))‖ ≤
      2 * Real.pi / |L i| := by
  have h1pos : 0 < 1 + (duchonRobertL1Norm k : ℝ) := by positivity
  have h1C : ‖(1 + (duchonRobertL1Norm k : ℂ))‖ = 1 + (duchonRobertL1Norm k : ℝ) := by
    rw [show (1 + (duchonRobertL1Norm k : ℂ)) = ((1 + (duchonRobertL1Norm k : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg h1pos.le]
  have hk_le : ((k i).natAbs : ℝ) ≤ 1 + (duchonRobertL1Norm k : ℝ) := by
    have hle : ((k i).natAbs : ℝ) ≤ (duchonRobertL1Norm k : ℝ) := by
      exact_mod_cast natAbs_le_duchonRobertL1Norm k i
    linarith
  rw [norm_div, norm_two_pi_I_mul_int_div, h1C]
  calc (2 * Real.pi * ((k i).natAbs : ℝ) / |L i|) / (1 + (duchonRobertL1Norm k : ℝ))
      = (2 * Real.pi / |L i|) * (((k i).natAbs : ℝ) / (1 + (duchonRobertL1Norm k : ℝ))) := by ring
    _ ≤ (2 * Real.pi / |L i|) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one h1pos).2 hk_le) (by positivity)
    _ = 2 * Real.pi / |L i| := mul_one _

/-- Bounded spatial partial derivative operator $\partial_{x_i}$ from
`DuchonRobertSpace d ρ (m + 1)` into `DuchonRobertSpace d ρ m`. -/
def duchonRobertPartial {d : ℕ} (L : Fin d → ℝ) (i : Fin d) {ρ : ℝ} {m : ℕ} :
    DuchonRobertSpace d ρ (m + 1) →L[ℂ] DuchonRobertSpace d ρ m where
  toFun f := WeightedAddLpOneAlgebra.toWeightedConv
    ⟨fun k ↦ ((2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) /
      (1 + (duchonRobertL1Norm k : ℂ))) * f.ofWeightedConv k,
      by exact memℓp_cross_mul _ (2 * Real.pi / |L i|) (norm_partialSymbol_le L i) f⟩
  map_add' f g := by ext k; simp [mul_add]
  map_smul' c f := by ext k; simp [mul_left_comm]
  cont := by
    exact continuous_toWeightedConv_cross_mul _ (2 * Real.pi / |L i|) (by positivity)
      (norm_partialSymbol_le L i)

@[simp, grind =] theorem coeff_duchonRobertPartial {d : ℕ} (L : Fin d → ℝ) (i : Fin d) {ρ : ℝ}
    {m : ℕ} (f : DuchonRobertSpace d ρ (m + 1)) (k : Fin d → ℤ) :
    (duchonRobertPartial L i f).coeff k =
      (2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) * f.coeff k := by
  change (((2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) / (1 + (duchonRobertL1Norm k : ℂ))) *
    f.ofWeightedConv k) / (duchonRobertWeight d ρ m k : ℂ) =
    (2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) * f.coeff k
  have hw := complex_duchonRobertWeight_ne_zero d ρ m k
  have h1 : (1 + (duchonRobertL1Norm k : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + (duchonRobertL1Norm k : ℝ)) ≠ 0)
  rw [WeightedAddLpOneAlgebra.coeff_def, show (duchonRobertWeight d ρ (m + 1) k : ℂ) =
    (1 + (duchonRobertL1Norm k : ℂ)) * (duchonRobertWeight d ρ m k : ℂ) by
    rw [duchonRobertWeight_succ]; push_cast; rfl]; field_simp [hw, h1]

@[simp] theorem duchonRobertPartial_single {d : ℕ} (L : Fin d → ℝ) (i : Fin d) {ρ : ℝ} {m : ℕ}
    (k : Fin d → ℤ) (c : ℂ) :
    duchonRobertPartial L i (WeightedAddLpOneAlgebra.single k c : DuchonRobertSpace d ρ (m + 1)) =
      WeightedAddLpOneAlgebra.single k
        ((2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) * c) := by
  refine toWeightedConv_cross_mul_single _ (2 * Real.pi / |L i|)
    (norm_partialSymbol_le L i) k c _ ?_
  have h1 : (1 + (duchonRobertL1Norm k : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + (duchonRobertL1Norm k : ℝ)) ≠ 0)
  rw [duchonRobertWeight_succ]; push_cast; field_simp [h1]

/-- Norm bound `‖duchonRobertPartial L i f‖ ≤ (2 * Real.pi / L i) * ‖f‖` when `0 < L i`. -/
theorem norm_duchonRobertPartial_le {d : ℕ} {L : Fin d → ℝ} {i : Fin d} (hL : 0 < L i) {ρ : ℝ}
    {m : ℕ} (f : DuchonRobertSpace d ρ (m + 1)) :
    ‖duchonRobertPartial L i f‖ ≤ (2 * Real.pi / L i) * ‖f‖ := by
  rw [← abs_of_pos hL]
  exact norm_toWeightedConv_cross_mul_le (ω₁ := duchonRobertWeight d ρ m) _
    (2 * Real.pi / |L i|) (norm_partialSymbol_le L i) f

/-- When `2 * Real.pi ≤ L i`, `‖duchonRobertPartial L i f‖ ≤ ‖f‖`. -/
theorem norm_duchonRobertPartial_le_self {d : ℕ} {L : Fin d → ℝ} {i : Fin d}
    (hL : 2 * Real.pi ≤ L i) {ρ : ℝ} {m : ℕ} (f : DuchonRobertSpace d ρ (m + 1)) :
    ‖duchonRobertPartial L i f‖ ≤ ‖f‖ := by
  have hLpos : 0 < L i := lt_of_lt_of_le Real.two_pi_pos hL
  exact (norm_duchonRobertPartial_le hLpos f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hL hLpos.le))

/-- Leibniz product rule for `duchonRobertPartial L i` under `[Fact (0 ≤ ρ)]`. -/
theorem duchonRobertPartial_mul {d : ℕ} (L : Fin d → ℝ) (i : Fin d) {ρ : ℝ} [Fact (0 ≤ ρ)]
    {m : ℕ} (f g : DuchonRobertSpace d ρ (m + 1)) :
    duchonRobertPartial L i (f * g) =
      duchonRobertPartial L i f * duchonRobertInclusion le_rfl (Nat.le_succ m) g +
        duchonRobertInclusion le_rfl (Nat.le_succ m) f * duchonRobertPartial L i g := by
  apply WeightedAddLpOneAlgebra.ext_coeff; intro k
  simp only [coeff_duchonRobertPartial, WeightedAddLpOneAlgebra.coeff_add,
    WeightedAddLpOneAlgebra.coeff_mul_apply, coeff_duchonRobertInclusion]
  have hf_sum : Summable fun h : Fin d → ℤ ↦
      ((2 * Real.pi * Complex.I * (h i : ℂ) / (L i : ℂ)) * f.coeff h) * g.coeff (k - h) := by
    simpa only [coeff_duchonRobertPartial, coeff_duchonRobertInclusion] using
      WeightedAddLpOneAlgebra.summable_coeff_mul_sub (duchonRobertPartial L i f)
        (duchonRobertInclusion le_rfl (Nat.le_succ m) g) k
  have hg_sum : Summable fun h : Fin d → ℤ ↦
      f.coeff h * ((2 * Real.pi * Complex.I * ((k - h) i : ℂ) / (L i : ℂ)) * g.coeff (k - h)) := by
    simpa only [coeff_duchonRobertPartial, coeff_duchonRobertInclusion] using
      WeightedAddLpOneAlgebra.summable_coeff_mul_sub
        (duchonRobertInclusion le_rfl (Nat.le_succ m) f) (duchonRobertPartial L i g) k
  rw [← (WeightedAddLpOneAlgebra.summable_coeff_mul_sub f g k).tsum_mul_left,
    ← hf_sum.tsum_add hg_sum]
  exact tsum_congr fun h ↦ by rw [show (k i : ℂ) = (h i : ℂ) + ((k - h) i : ℂ) by simp]; ring

/-- Termwise partial derivative of `duchonRobertEval L f` along coordinate `i` when `0 ≤ ρ` and
`0 < L i`. -/
theorem hasDerivAt_duchonRobertEval_update {d : ℕ} {L : Fin d → ℝ} {i : Fin d} {ρ : ℝ} {m : ℕ}
    (hρ : 0 ≤ ρ) (hL : 0 < L i) (f : DuchonRobertSpace d ρ (m + 1)) (x : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ duchonRobertEval L f (Function.update x i s))
      (duchonRobertEval L (duchonRobertPartial L i f) x) (x i) := by
  let hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) hρ (m + 1)
  let g : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦ f.coeff k * expMode L k (Function.update x i s)
  let g' : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦
    (duchonRobertPartial L i f).coeff k * expMode L k (Function.update x i s)
  let u : (Fin d → ℤ) → ℝ := fun k ↦
    (2 * Real.pi / L i) * (‖f.coeff k‖ * duchonRobertWeight d ρ (m + 1) k)
  have hu := (WeightedAddLpOneAlgebra.summable_norm_mul_weight f).mul_left (2 * Real.pi / L i)
  have hg (k : Fin d → ℤ) (s : ℝ) : HasDerivAt (g k) (g' k s) s := by
    let α : ℂ := 2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)
    let β : ℂ := 2 * Real.pi * Complex.I *
      ∑ j ∈ Finset.univ.erase i, (k j : ℂ) * (x j : ℂ) / (L j : ℂ)
    have hphase (t : ℝ) : 2 * Real.pi * Complex.I *
        (∑ j : Fin d, (k j : ℂ) * (Function.update x i t j : ℂ) / (L j : ℂ)) = α * (t : ℂ) + β := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      simp only [α, β]; ring
    have hlin : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ) + β) α s := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul α).add_const β
    have hexp : HasDerivAt (fun t : ℝ ↦ expMode L k (Function.update x i t))
        (expMode L k (Function.update x i s) * α) s := by
      rw [show (fun t : ℝ ↦ expMode L k (Function.update x i t)) =
        fun t : ℝ ↦ Complex.exp (α * (t : ℂ) + β) by ext t; simp [expMode, hphase t],
        expMode, hphase s]; exact hlin.cexp
    simpa only [g, g', coeff_duchonRobertPartial, α, mul_comm, mul_left_comm, mul_assoc] using
      hexp.const_mul (f.coeff k)
  have hg' (k : Fin d → ℤ) (s : ℝ) : ‖g' k s‖ ≤ u k := by
    rw [show ‖g' k s‖ = ‖(duchonRobertPartial L i f).coeff k‖ *
      ‖expMode L k (Function.update x i s)‖ from norm_mul _ _, norm_expMode, mul_one,
      coeff_duchonRobertPartial, norm_mul, norm_two_pi_I_mul_int_div, abs_of_pos hL]
    have hk_le : ((k i).natAbs : ℝ) ≤ duchonRobertWeight d ρ (m + 1) k := by
      have hle : ((k i).natAbs : ℝ) ≤ (duchonRobertL1Norm k : ℝ) := by
        exact_mod_cast natAbs_le_duchonRobertL1Norm k i
      have h1 : 1 + (duchonRobertL1Norm k : ℝ) ≤ duchonRobertWeight d ρ (m + 1) k := by
        rw [duchonRobertWeight_succ]
        exact le_mul_of_one_le_right (by positivity) (one_le_duchonRobertWeight hρ m k)
      linarith
    calc (2 * Real.pi * ((k i).natAbs : ℝ) / L i) * ‖f.coeff k‖
        = (2 * Real.pi / L i) * (‖f.coeff k‖ * ((k i).natAbs : ℝ)) := by ring
      _ ≤ u k := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk_le (norm_nonneg _)) (by positivity)
  have hg0 : Summable fun k : Fin d → ℤ ↦ g k (x i) := by
    simp only [g, Function.update_eq_self]; exact summable_duchonRobertEval_term L hρ f x
  simpa only [g, g', duchonRobertEval_eq_tsum_expMode, Function.update_eq_self] using
    hasDerivAt_tsum hu hg hg' hg0 (x i)

/-- First-order weighted $\ell^1$ characterization of `duchonRobertWeight d ρ 1` for `∀ i, 0 < L i`.
-/
theorem summable_duchonRobertWeight_one_iff {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (ρ : ℝ)
    (c : (Fin d → ℤ) → ℂ) :
    Summable (fun k : Fin d → ℤ ↦ ‖c k‖ * duchonRobertWeight d ρ 1 k) ↔
      Summable (fun k ↦ ‖c k‖ * duchonRobertWeight d ρ 0 k) ∧ ∀ i : Fin d, Summable (fun k ↦
        ‖(2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) * c k‖ *
          duchonRobertWeight d ρ 0 k) := by
  have hmult_norm (i : Fin d) (k : Fin d → ℤ) :
      ‖(2 * Real.pi * Complex.I * (k i : ℂ) / (L i : ℂ)) * c k‖ =
        (2 * Real.pi / L i) * (((k i).natAbs : ℝ) * ‖c k‖) := by
    rw [norm_mul, norm_two_pi_I_mul_int_div, abs_of_pos (hL i)]; ring
  constructor
  · intro h1; refine ⟨Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ 0 k))
      (fun k ↦ mul_le_mul_of_nonneg_left (duchonRobertWeight_mono le_rfl (Nat.zero_le 1) k)
        (norm_nonneg _)) h1, fun i ↦ ?_⟩
    have hLi : 0 < L i := hL i
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (duchonRobertWeight_nonneg d ρ 0 k))
      (fun k ↦ ?_) (h1.mul_left (2 * Real.pi / L i))
    rw [hmult_norm i k, duchonRobertWeight_succ d ρ 0 k]
    have hk_le : ((k i).natAbs : ℝ) ≤ 1 + (duchonRobertL1Norm k : ℝ) := by
      have hle : ((k i).natAbs : ℝ) ≤ (duchonRobertL1Norm k : ℝ) := by
        exact_mod_cast natAbs_le_duchonRobertL1Norm k i
      linarith
    calc (2 * Real.pi / L i) * (((k i).natAbs : ℝ) * ‖c k‖) * duchonRobertWeight d ρ 0 k
        = (2 * Real.pi / L i) * (‖c k‖ * (((k i).natAbs : ℝ) * duchonRobertWeight d ρ 0 k)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hk_le (duchonRobertWeight_nonneg d ρ 0 k))
          (norm_nonneg _)) (by positivity)
  · rintro ⟨h0, hi⟩
    have hcoord (i : Fin d) :
        Summable fun k : Fin d → ℤ ↦ ((k i).natAbs : ℝ) * (‖c k‖ * duchonRobertWeight d ρ 0 k) := by
      refine ((hi i).mul_left (L i / (2 * Real.pi))).congr fun k ↦ ?_
      have hLne : L i ≠ 0 := (hL i).ne'
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      rw [hmult_norm i k]; field_simp [hLne, h2pi]
    refine (h0.add (summable_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i)).congr fun k ↦ ?_
    rw [← Finset.sum_mul, duchonRobertWeight_succ d ρ 0 k, duchonRobertL1Norm_def, Nat.cast_sum]
    ring

end SynthesisAndCalculus

/-! ### Spatial real-analyticity on open balls via `TauCeti.hasFPowerSeriesOnBall_tsum` -/

noncomputable section RealAnalyticity

private def freqLinearForm {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) / L i) • ContinuousLinearMap.proj (R := ℝ) i

private lemma freqLinearForm_apply {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) (y : Fin d → ℝ) :
    freqLinearForm L k y = ∑ i : Fin d, (2 * Real.pi * (k i : ℝ) / L i) * y i := by
  simp [freqLinearForm, smul_eq_mul]

private lemma abs_freqLinearForm_le {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (k : Fin d → ℤ)
    (y : Fin d → ℝ) :
    |freqLinearForm L k y| ≤ (∑ i : Fin d, 2 * Real.pi * ((k i).natAbs : ℝ) / L i) * ‖y‖ := by
  rw [freqLinearForm_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hLi : 0 < L i := hL i
  rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_real_int_eq_natAbs, abs_of_pos hLi]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (by positivity)

private def modePowerSeries {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ} (f : DuchonRobertSpace d ρ m)
    (x₀ : Fin d → ℝ) (k : Fin d → ℤ) : FormalMultilinearSeries ℝ (Fin d → ℝ) ℂ :=
  fun n ↦ ((f.coeff k * expMode L k x₀) * Complex.I ^ n / (n.factorial : ℂ)) •
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℂ)).compContinuousLinearMap
      (fun _ ↦ freqLinearForm L k)

private lemma norm_modePowerSeries_le_of_bound {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ}
    (f : DuchonRobertSpace d ρ m) (x₀ : Fin d → ℝ) (k : Fin d → ℤ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hform : ∀ y : Fin d → ℝ, |freqLinearForm L k y| ≤ B * ‖y‖) :
    ‖modePowerSeries L f x₀ k n‖ ≤ (‖f.coeff k‖ / (n.factorial : ℝ)) * B ^ n := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  simp only [modePowerSeries, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]
  rw [norm_smul, norm_smul, norm_one, mul_one, Real.norm_eq_abs, Finset.abs_prod, norm_div,
    norm_mul, norm_mul, norm_expMode, mul_one, norm_pow, Complex.norm_I, one_pow, mul_one,
    Complex.norm_natCast]
  calc (‖f.coeff k‖ / (n.factorial : ℝ)) * ∏ j : Fin n, |freqLinearForm L k (v j)|
      ≤ (‖f.coeff k‖ / (n.factorial : ℝ)) * ∏ j : Fin n, (B * ‖v j‖) := by
        gcongr with j; exact hform (v j)
    _ = (‖f.coeff k‖ / (n.factorial : ℝ)) * B ^ n * ∏ j : Fin n, ‖v j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring

private lemma hasFPowerSeriesOnBall_mode {d : ℕ} (L : Fin d → ℝ) {ρ : ℝ} {m : ℕ}
    (f : DuchonRobertSpace d ρ m) (x₀ : Fin d → ℝ) (r : ℝ≥0) (hr : 0 < r) (k : Fin d → ℤ) :
    HasFPowerSeriesOnBall (fun x ↦ f.coeff k * expMode L k x)
      (modePowerSeries L f x₀ k) x₀ r := by
  have hterm (y : Fin d → ℝ) (n : ℕ) : modePowerSeries L f x₀ k n (fun _ ↦ y) =
      (f.coeff k * expMode L k x₀) *
        (((freqLinearForm L k y : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)) := by
    simp only [modePowerSeries, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
      Complex.real_smul, mul_one, mul_pow, Complex.ofReal_pow]; ring
  have hhasSum (y : Fin d → ℝ) : HasSum (fun n : ℕ ↦ modePowerSeries L f x₀ k n (fun _ ↦ y))
      (f.coeff k * expMode L k (x₀ + y)) := by
    simp_rw [hterm y]
    have hrad : ((freqLinearForm L k y : ℂ) * Complex.I) ∈
        Metric.eball (0 : ℂ) (NormedSpace.expSeries ℂ ℂ).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]; simp
    have hexp_sum : HasSum (fun n : ℕ ↦
        (((freqLinearForm L k y : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)))
        (Complex.exp ((freqLinearForm L k y : ℂ) * Complex.I)) := by
      simpa only [Complex.exp_eq_exp_ℂ, NormedSpace.expSeries_apply_eq_div] using
        NormedSpace.expSeries_hasSum_exp_of_mem_ball ((freqLinearForm L k y : ℂ) * Complex.I) hrad
    have hshift : expMode L k x₀ * Complex.exp ((freqLinearForm L k y : ℂ) * Complex.I) =
        expMode L k (x₀ + y) := by
      rw [expMode, expMode, ← Complex.exp_add, freqLinearForm_apply]; congr 1; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply, Complex.ofReal_add]; ring
    simpa only [mul_assoc, hshift] using hexp_sum.mul_left (f.coeff k * expMode L k x₀)
  refine ⟨(modePowerSeries L f x₀ k).le_radius_of_summable ?_, ENNReal.coe_pos.mpr hr,
    fun {y} _ ↦ hhasSum y⟩
  let A : ℝ := ‖freqLinearForm L k‖ * (r : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial A).mul_left ‖f.coeff k‖)
  have hbound := norm_modePowerSeries_le_of_bound L f x₀ k n (norm_nonneg _)
    (fun y ↦ ContinuousLinearMap.le_opNorm (freqLinearForm L k) y)
  calc ‖modePowerSeries L f x₀ k n‖ * (r : ℝ) ^ n
      ≤ ((‖f.coeff k‖ / (n.factorial : ℝ)) * ‖freqLinearForm L k‖ ^ n) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = ‖f.coeff k‖ * (A ^ n / (n.factorial : ℝ)) := by simp only [A, mul_pow]; ring

/-- Convergent formal multilinear power series expansion of `duchonRobertEval L f` around `x₀` on
the open sup-norm ball of radius `r > 0`, whenever `0 < ρ`, `∀ i, 0 < L i`, and
`∀ i, 2 * Real.pi * r ≤ L i * ρ`. -/
theorem exists_hasFPowerSeriesOnBall_duchonRobertEval {d : ℕ} {L : Fin d → ℝ} {ρ r : ℝ} {m : ℕ}
    (hρ : 0 < ρ) (hL : ∀ i, 0 < L i) (hr : 0 < r) (hrL : ∀ i, 2 * Real.pi * r ≤ L i * ρ)
    (f : DuchonRobertSpace d ρ m) (x₀ : Fin d → ℝ) :
    ∃ p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℂ,
      HasFPowerSeriesOnBall (duchonRobertEval L f) p x₀ (NNReal.mk r hr.le) := by
  let hω := isSubmultiplicativeWeight_duchonRobertWeight (d := d) hρ.le m
  let rNN : ℝ≥0 := NNReal.mk r hr.le
  have hrNN_pos : 0 < rNN := hr
  refine ⟨fun n ↦ ∑' k : Fin d → ℤ, modePowerSeries L f x₀ k n,
    TauCeti.hasFPowerSeriesOnBall_tsum hrNN_pos
      (fun k ↦ hasFPowerSeriesOnBall_mode L f x₀ rNN hrNN_pos k) ?_⟩
  have hop (n : ℕ) (k : Fin d → ℤ) : ‖modePowerSeries L f x₀ k n‖ * (rNN : ℝ) ^ n ≤
      ‖f.coeff k‖ * (((ρ * (duchonRobertL1Norm k : ℝ)) ^ n) / (n.factorial : ℝ)) := by
    let A : ℝ := ∑ i : Fin d, 2 * Real.pi * ((k i).natAbs : ℝ) / L i
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ ↦
      div_nonneg (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg _)) (hL i).le
    have hAr_le : A * r ≤ ρ * (duchonRobertL1Norm k : ℝ) := by
      rw [Finset.sum_mul, duchonRobertL1Norm_def, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hscale : 2 * Real.pi * r / L i ≤ ρ :=
        (div_le_iff₀ (hL i)).2 ((hrL i).trans_eq (mul_comm _ _))
      calc (2 * Real.pi * ((k i).natAbs : ℝ) / L i) * r
          = (2 * Real.pi * r / L i) * ((k i).natAbs : ℝ) := by ring
        _ ≤ ρ * ((k i).natAbs : ℝ) := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
    have hnorm_p :=
      norm_modePowerSeries_le_of_bound L f x₀ k n hA_nonneg (abs_freqLinearForm_le hL k)
    calc ‖modePowerSeries L f x₀ k n‖ * (rNN : ℝ) ^ n
        ≤ ((‖f.coeff k‖ / (n.factorial : ℝ)) * A ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right hnorm_p (by positivity)
      _ = ‖f.coeff k‖ * ((A * r) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ ‖f.coeff k‖ * (((ρ * (duchonRobertL1Norm k : ℝ)) ^ n) / (n.factorial : ℝ)) := by gcongr
  have hmaj_sum : Summable fun nk : ℕ × (Fin d → ℤ) ↦
      ‖f.coeff nk.2‖ * (((ρ * (duchonRobertL1Norm nk.2 : ℝ)) ^ nk.1) / (nk.1.factorial : ℝ)) := by
    rw [← (Equiv.prodComm (Fin d → ℤ) ℕ).summable_iff]
    refine (summable_prod_of_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg _)) _)
        (Nat.cast_nonneg _))).2 ⟨fun k ↦
      (Real.summable_pow_div_factorial (ρ * (duchonRobertL1Norm k : ℝ))).mul_left ‖f.coeff k‖, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _)
        (div_nonneg (pow_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)))
      (fun k ↦ ?_) (WeightedAddLpOneAlgebra.summable_norm_mul_weight f)
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [tsum_mul_left, show (∑' n : ℕ, (ρ * (duchonRobertL1Norm k : ℝ)) ^ n / (n.factorial : ℝ)) =
      Real.exp (ρ * (duchonRobertL1Norm k : ℝ)) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], duchonRobertWeight_def]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (duchonRobertL1Norm k)]))) (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nk ↦ hop nk.1 nk.2) hmaj_sum

/-- When `∀ i, 2 * Real.pi ≤ L i` and `0 < ρ`, `duchonRobertEval L f` admits a formal multilinear
power series converging on the open ball of radius `ρ` around every `x₀`. -/
theorem exists_hasFPowerSeriesOnBall_duchonRobertEval_rho {d : ℕ} {L : Fin d → ℝ} {ρ : ℝ} {m : ℕ}
    (hρ : 0 < ρ) (hL : ∀ i, 2 * Real.pi ≤ L i) (f : DuchonRobertSpace d ρ m) (x₀ : Fin d → ℝ) :
    ∃ p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℂ,
      HasFPowerSeriesOnBall (duchonRobertEval L f) p x₀ (NNReal.mk ρ hρ.le) :=
  exists_hasFPowerSeriesOnBall_duchonRobertEval hρ
    (fun i ↦ lt_of_lt_of_le Real.two_pi_pos (hL i)) hρ
    (fun i ↦ mul_le_mul_of_nonneg_right (hL i) hρ.le) f x₀

/-- For `0 < ρ` and `∀ i, 0 < L i`, `duchonRobertEval L f` is real-analytic everywhere on
`Fin d → ℝ`. -/
theorem analyticOnNhd_duchonRobertEval {d : ℕ} {L : Fin d → ℝ} {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hL : ∀ i, 0 < L i) (f : DuchonRobertSpace d ρ m) :
    AnalyticOnNhd ℝ (duchonRobertEval L f) Set.univ := by
  intro x₀ _
  by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
  · let Lmin : ℝ := Finset.univ.inf' hne L
    have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff hne).2 fun i _ ↦ hL i
    let r : ℝ := Lmin * ρ / (2 * Real.pi)
    have hr : 0 < r := by positivity
    have hrL (i : Fin d) : 2 * Real.pi * r ≤ L i * ρ := by
      have hle : Lmin ≤ L i := Finset.inf'_le L (Finset.mem_univ i)
      have heq : 2 * Real.pi * r = Lmin * ρ := by dsimp only [r]; field_simp [Real.two_pi_pos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right hle hρ.le
    exact (exists_hasFPowerSeriesOnBall_duchonRobertEval hρ hL hr hrL f x₀).choose_spec.analyticAt
  · exact (exists_hasFPowerSeriesOnBall_duchonRobertEval hρ hL zero_lt_one
      (fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)) f x₀).choose_spec.analyticAt

/-- For `0 < ρ` and `∀ i, 0 < L i`, the real part `x ↦ (duchonRobertEval L f x).re` is
real-analytic everywhere on `Fin d → ℝ`. -/
theorem analyticOnNhd_re_duchonRobertEval {d : ℕ} {L : Fin d → ℝ} {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hL : ∀ i, 0 < L i) (f : DuchonRobertSpace d ρ m) :
    AnalyticOnNhd ℝ (fun x ↦ (duchonRobertEval L f x).re) Set.univ :=
  fun x₀ hx₀ ↦ (Complex.reCLM.analyticAt _).comp (analyticOnNhd_duchonRobertEval hρ hL f x₀ hx₀)

end RealAnalyticity

end PaperLib.DuchonRobert
