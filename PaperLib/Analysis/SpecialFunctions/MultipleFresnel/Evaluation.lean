module

public import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.UniformLimit
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Evaluation of the Kholodenko--Silagadze Multiple Fresnel Integrals

This module completes the unconditional evaluation of the Kholodenko--Silagadze $2n$-fold
multiple Fresnel integrals
$$I_n(a, b) = \int_a^b ds_1 \int_a^{s_1} ds_2 \cdots \int_a^{s_{2n-1}} ds_{2n}\,
  \prod_{k=1}^n \cos(s_{2k-1}^2 - s_{2k}^2)$$
for every integer $n \ge 1$, proving that both the nested iterated integral and the
$2n$-dimensional box integral over $[-R, R]^{2n}$ weighted by the sinistral simplex indicator
converge as $R \to +\infty$ to $\frac{2}{n!}(\frac{\pi}{4})^n$.

The proof combines:
1. the Volterra power-series expansion $Z(\mu; a, b) = \sum_{n=0}^\infty (-\mu)^n I_n(a, b)$
   derived by iterating `Complex.cornuSphereZ_volterra_eq`;
2. Fourier coefficient extraction on the unit circle $|\mu| = 1$ applied to the uniform disk
   limit `Complex.tendstoUniformlyOn_cornuSphereZ_symm`
   ($Z(\mu; -R, R) \to 2 e^{-\pi \mu / 4} - 1$).

## Main declarations

- `Real.fresnelCoupletKernel`, `Real.multipleFresnelIntegrand`, `Real.sinistralStepWeight`:
  the couplet cosine kernel, $n$-couplet integrand, and strict sinistral simplex weight, with
  symmetry, continuity, measurability, and uniform bounds.
- `Real.nestedFresnelIntegral`, `Real.nestedFresnelIntegral_one_eq_half_sq_add_sq`,
  `Real.multipleFresnelBoxIntegral_eq_nestedFresnelIntegral`: recursive $2n$-fold nested Fresnel
  integral, explicit $n = 1$ Fresnel-square reduction, and equality with the $2n$-dimensional box
  integral on $[a, b]^{2n}$.
- `Complex.hasSum_cornuSphereZ`, `Real.hasSum_cornuSphereZ`: convergent Volterra power-series
  expansion of the Cornu--Bloch propagator for all parameters and endpoints.
- `Real.tendsto_nestedFresnelIntegral_atTop`, `Real.tendsto_boxIntegral_multipleFresnel_atTop`:
  unconditional Kholodenko--Silagadze evaluation $I_n(-R, R) \to \frac{2}{n!}(\frac{\pi}{4})^n$
  for every $n \ge 1$, with explicit $n = 1, 2, 3$ witnesses ($\frac{\pi}{2}$,
  $\frac{\pi^2}{16}$, $\frac{\pi^3}{192}$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Real

/-! ### Couplet cosine kernel, $n$-couplet integrand, and sinistral simplex weight -/

/-- Two-variable Fresnel couplet cosine kernel $\cos(s^2 - t^2)$. -/
def fresnelCoupletKernel (s t : ℝ) : ℝ :=
  Real.cos (s ^ 2 - t ^ 2)

/-- Equational unfolding of `Real.fresnelCoupletKernel`. -/
lemma fresnelCoupletKernel_def (s t : ℝ) :
    fresnelCoupletKernel s t = Real.cos (s ^ 2 - t ^ 2) := by rfl

/-- Evaluation formula for `Real.fresnelCoupletKernel`. -/
@[grind =]
theorem fresnelCoupletKernel_apply (s t : ℝ) :
    fresnelCoupletKernel s t = Real.cos (s ^ 2 - t ^ 2) := by rfl

/-- Symmetry of the Fresnel couplet kernel: $\cos(s^2 - t^2) = \cos(t^2 - s^2)$. -/
theorem fresnelCoupletKernel_comm (s t : ℝ) :
    fresnelCoupletKernel s t = fresnelCoupletKernel t s := by
  rw [fresnelCoupletKernel_def, fresnelCoupletKernel_def, ← Real.cos_neg, neg_sub]

/-- Diagonal normalization of the Fresnel couplet kernel: $\cos(s^2 - s^2) = 1$. -/
@[simp, grind =]
theorem fresnelCoupletKernel_self (s : ℝ) : fresnelCoupletKernel s s = 1 := by
  simp [fresnelCoupletKernel_def]

/-- Left sign-flip invariance of the Fresnel couplet kernel. -/
@[simp, grind =]
theorem fresnelCoupletKernel_neg_left (s t : ℝ) :
    fresnelCoupletKernel (-s) t = fresnelCoupletKernel s t := by
  simp [fresnelCoupletKernel_def]

/-- Right sign-flip invariance of the Fresnel couplet kernel. -/
@[simp, grind =]
theorem fresnelCoupletKernel_neg_right (s t : ℝ) :
    fresnelCoupletKernel s (-t) = fresnelCoupletKernel s t := by
  simp [fresnelCoupletKernel_def]

/-- Joint sign-flip invariance of the Fresnel couplet kernel. -/
theorem fresnelCoupletKernel_neg (s t : ℝ) :
    fresnelCoupletKernel (-s) (-t) = fresnelCoupletKernel s t := by
  simp

/-- Joint continuity of `Real.fresnelCoupletKernel`. -/
@[fun_prop]
theorem continuous_fresnelCoupletKernel :
    Continuous fun p : ℝ × ℝ ↦ fresnelCoupletKernel p.1 p.2 := by
  change Continuous fun p : ℝ × ℝ ↦ Real.cos (p.1 ^ 2 - p.2 ^ 2)
  fun_prop

/-- Unit absolute-value bound $|\cos(s^2 - t^2)| \le 1$. -/
theorem abs_fresnelCoupletKernel_le_one (s t : ℝ) : |fresnelCoupletKernel s t| ≤ 1 :=
  Real.abs_cos_le_one _

/-- Unit norm bound $\|\cos(s^2 - t^2)\| \le 1$. -/
theorem norm_fresnelCoupletKernel_le_one (s t : ℝ) : ‖fresnelCoupletKernel s t‖ ≤ 1 := by
  rw [Real.norm_eq_abs]; exact abs_fresnelCoupletKernel_le_one s t

/-- The $n$-couplet multiple Fresnel integrand
$\prod_{k=0}^{n-1} \cos(s_{2k}^2 - s_{2k+1}^2)$ on $\mathbb{R}^{2n}$. -/
def multipleFresnelIntegrand (n : ℕ) (s : Fin (2 * n) → ℝ) : ℝ :=
  ∏ k : Fin n, fresnelCoupletKernel (s ⟨2 * k.1, by omega⟩) (s ⟨2 * k.1 + 1, by omega⟩)

/-- Equational unfolding of `Real.multipleFresnelIntegrand`. -/
lemma multipleFresnelIntegrand_def (n : ℕ) (s : Fin (2 * n) → ℝ) :
    multipleFresnelIntegrand n s =
      ∏ k : Fin n, fresnelCoupletKernel (s ⟨2 * k.1, by omega⟩) (s ⟨2 * k.1 + 1, by omega⟩) := by
  rfl

/-- Evaluation formula for `Real.multipleFresnelIntegrand`. -/
@[grind =]
theorem multipleFresnelIntegrand_apply (n : ℕ) (s : Fin (2 * n) → ℝ) :
    multipleFresnelIntegrand n s =
      ∏ k : Fin n, fresnelCoupletKernel (s ⟨2 * k.1, by omega⟩) (s ⟨2 * k.1 + 1, by omega⟩) := by
  rfl

/-- Empty product normalization `multipleFresnelIntegrand 0 s = 1`. -/
@[simp, grind =]
theorem multipleFresnelIntegrand_zero (s : Fin (2 * 0) → ℝ) :
    multipleFresnelIntegrand 0 s = 1 := by
  simp [multipleFresnelIntegrand_def]

/-- Single-couplet evaluation of `Real.multipleFresnelIntegrand`. -/
theorem multipleFresnelIntegrand_one (s : Fin (2 * 1) → ℝ) :
    multipleFresnelIntegrand 1 s = fresnelCoupletKernel (s ⟨0, by omega⟩) (s ⟨1, by omega⟩) := by
  simp [multipleFresnelIntegrand_def]

/-- Continuity of `Real.multipleFresnelIntegrand n` on $\mathbb{R}^{2n}$. -/
@[fun_prop]
theorem continuous_multipleFresnelIntegrand (n : ℕ) :
    Continuous (multipleFresnelIntegrand n) := by
  change Continuous fun s : Fin (2 * n) → ℝ ↦
    ∏ k : Fin n, Real.cos (s ⟨2 * k.1, by omega⟩ ^ 2 - s ⟨2 * k.1 + 1, by omega⟩ ^ 2)
  fun_prop

/-- Unit absolute-value bound on `Real.multipleFresnelIntegrand`. -/
theorem abs_multipleFresnelIntegrand_le_one (n : ℕ) (s : Fin (2 * n) → ℝ) :
    |multipleFresnelIntegrand n s| ≤ 1 := by
  rw [multipleFresnelIntegrand_def, Finset.abs_prod]
  have haux : ∀ u : Finset (Fin n),
      ∏ k ∈ u, |fresnelCoupletKernel (s ⟨2 * k.1, by omega⟩) (s ⟨2 * k.1 + 1, by omega⟩)| ≤ 1 := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simp
    | cons a u ha ih =>
      rw [Finset.prod_cons]
      exact (mul_le_mul (abs_fresnelCoupletKernel_le_one _ _) ih
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact haux Finset.univ

/-- Unit norm bound on `Real.multipleFresnelIntegrand`. -/
theorem norm_multipleFresnelIntegrand_le_one (n : ℕ) (s : Fin (2 * n) → ℝ) :
    ‖multipleFresnelIntegrand n s‖ ≤ 1 := by
  rw [Real.norm_eq_abs]; exact abs_multipleFresnelIntegrand_le_one n s

/-- Invariance of `Real.multipleFresnelIntegrand` under coordinate reversal with negation
`s ↦ fun i ↦ -s i.rev`. -/
theorem multipleFresnelIntegrand_revNegTuple (n : ℕ) (s : Fin (2 * n) → ℝ) :
    multipleFresnelIntegrand n (fun i ↦ -s i.rev) = multipleFresnelIntegrand n s := by
  rw [multipleFresnelIntegrand_def, multipleFresnelIntegrand_def]
  refine Fintype.prod_equiv (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective) _ _ fun k ↦ ?_
  have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)).rev = ⟨2 * k.rev.1 + 1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)).rev = ⟨2 * k.rev.1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [h1, h2, fresnelCoupletKernel_neg, fresnelCoupletKernel_comm]; rfl

/-- Indicator weight of the strict sinistral simplex $s_0 > s_1 > \dots > s_{m-1}$ on
$\mathbb{R}^m$. -/
def sinistralStepWeight {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  if StrictAnti s then 1 else 0

/-- Equational unfolding of `Real.sinistralStepWeight`. -/
lemma sinistralStepWeight_def {m : ℕ} (s : Fin m → ℝ) :
    sinistralStepWeight s = if StrictAnti s then 1 else 0 := by rfl

/-- Evaluation formula for `Real.sinistralStepWeight`. -/
@[grind =]
theorem sinistralStepWeight_apply {m : ℕ} (s : Fin m → ℝ) :
    sinistralStepWeight s = if StrictAnti s then 1 else 0 := by rfl

/-- Indicator-function representation of `Real.sinistralStepWeight`. -/
theorem sinistralStepWeight_eq_indicator {m : ℕ} (s : Fin m → ℝ) :
    sinistralStepWeight s = Set.indicator {t : Fin m → ℝ | StrictAnti t} (fun _ ↦ (1 : ℝ)) s := by
  simp [sinistralStepWeight_def, Set.indicator]

/-- Trivial sinistral simplex weight on $\mathbb{R}^0$. -/
@[simp, grind =]
theorem sinistralStepWeight_zero (s : Fin 0 → ℝ) : sinistralStepWeight s = 1 := by
  have hs : StrictAnti s := fun i ↦ i.elim0
  simp [sinistralStepWeight_def, hs]

/-- Trivial sinistral simplex weight on $\mathbb{R}^1$. -/
@[simp, grind =]
theorem sinistralStepWeight_one (s : Fin 1 → ℝ) : sinistralStepWeight s = 1 := by
  have hs : StrictAnti s := fun i j hij ↦ absurd (Subsingleton.elim i j) (ne_of_lt hij)
  simp [sinistralStepWeight_def, hs]

/-- Evaluation of `Real.sinistralStepWeight` on a strictly decreasing tuple. -/
theorem sinistralStepWeight_of_strictAnti {m : ℕ} {s : Fin m → ℝ} (hs : StrictAnti s) :
    sinistralStepWeight s = 1 := by
  simp [sinistralStepWeight_def, hs]

/-- Evaluation of `Real.sinistralStepWeight` outside the strict sinistral simplex. -/
theorem sinistralStepWeight_of_not_strictAnti {m : ℕ} {s : Fin m → ℝ} (hs : ¬ StrictAnti s) :
    sinistralStepWeight s = 0 := by
  simp [sinistralStepWeight_def, hs]

/-- Nonnegativity of `Real.sinistralStepWeight`. -/
theorem sinistralStepWeight_nonneg {m : ℕ} (s : Fin m → ℝ) : 0 ≤ sinistralStepWeight s := by
  rw [sinistralStepWeight_def]
  split_ifs <;> norm_num

/-- Unit upper bound on `Real.sinistralStepWeight`. -/
theorem sinistralStepWeight_le_one {m : ℕ} (s : Fin m → ℝ) : sinistralStepWeight s ≤ 1 := by
  rw [sinistralStepWeight_def]
  split_ifs <;> norm_num

/-- Adjacent-step product factorization of `Real.sinistralStepWeight`:
`sinistralStepWeight s = ∏ k : Fin (m - 1), if s (k + 1) < s k then 1 else 0`. -/
theorem sinistralStepWeight_eq_prod_ite {m : ℕ} (s : Fin m → ℝ) :
    sinistralStepWeight s =
      ∏ k : Fin (m - 1), if s ⟨k.1 + 1, by omega⟩ < s ⟨k.1, by omega⟩ then (1 : ℝ) else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    have hiff : StrictAnti s ↔ ∀ k : Fin m, s ⟨k.1 + 1, by omega⟩ < s ⟨k.1, by omega⟩ := by
      constructor
      · intro hs k
        exact hs (show (⟨k.1, by omega⟩ : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩ by simp [Fin.lt_def])
      · intro hadj
        exact Fin.strictAnti_iff_succ_lt.mpr fun i ↦ hadj i
    by_cases h : StrictAnti s
    · rw [sinistralStepWeight_of_strictAnti h]
      exact (Finset.prod_eq_one fun k _ ↦ by simp [hiff.mp h k]).symm
    · rw [sinistralStepWeight_of_not_strictAnti h]
      have hnot : ¬ ∀ k : Fin m, s ⟨k.1 + 1, by omega⟩ < s ⟨k.1, by omega⟩ :=
        fun hall ↦ h (hiff.mpr hall)
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [not_lt.mpr hk])).symm

/-- Invariance of `Real.sinistralStepWeight` under coordinate reversal with negation. -/
theorem sinistralStepWeight_revNegTuple {m : ℕ} (s : Fin m → ℝ) :
    sinistralStepWeight (fun i ↦ -s i.rev) = sinistralStepWeight s := by
  have hiff : StrictAnti (fun i : Fin m ↦ -s i.rev) ↔ StrictAnti s := by
    constructor
    · intro h i j hij
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have := h hrev
      simpa using this
    · intro h i j hij
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      exact neg_lt_neg (h hrev)
  simp only [sinistralStepWeight_def, hiff]

/-- The strict sinistral simplex `{s : Fin m → ℝ | StrictAnti s}` is open, hence measurable. -/
theorem isOpen_strictAnti (m : ℕ) : IsOpen {s : Fin m → ℝ | StrictAnti s} := by
  have heq : {s : Fin m → ℝ | StrictAnti s} =
      ⋂ (p : {p : Fin m × Fin m // p.1 < p.2}), {s : Fin m → ℝ | s p.1.2 < s p.1.1} := by
    ext s; simp [StrictAnti]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1)

/-- Measurability of the strict sinistral simplex `{s : Fin m → ℝ | StrictAnti s}`. -/
theorem measurableSet_strictAnti (m : ℕ) : MeasurableSet {s : Fin m → ℝ | StrictAnti s} :=
  (isOpen_strictAnti m).measurableSet

/-- Measurability of `Real.sinistralStepWeight`. -/
@[fun_prop]
theorem measurable_sinistralStepWeight (m : ℕ) : Measurable (sinistralStepWeight (m := m)) := by
  have heq : (sinistralStepWeight (m := m)) =
      Set.indicator {t : Fin m → ℝ | StrictAnti t} (fun _ ↦ (1 : ℝ)) := by
    ext s; exact sinistralStepWeight_eq_indicator s
  rw [heq]
  exact measurable_const.indicator (measurableSet_strictAnti m)

/-- Non-vacuity positive witness: the strictly decreasing tuple `i ↦ -(i : ℝ)` has weight `1`. -/
theorem sinistralStepWeight_witness_pos (m : ℕ) :
    sinistralStepWeight (fun i : Fin m ↦ -(i.1 : ℝ)) = 1 := by
  refine sinistralStepWeight_of_strictAnti fun i j hij ↦ ?_
  exact neg_lt_neg (Nat.cast_lt.mpr hij)

/-- Non-vacuity negative witness: for `m ≥ 2`, the constant zero tuple has weight `0`. -/
theorem sinistralStepWeight_witness_neg {m : ℕ} (hm : 2 ≤ m) :
    sinistralStepWeight (fun _ : Fin m ↦ (0 : ℝ)) = 0 := by
  refine sinistralStepWeight_of_not_strictAnti fun h ↦ ?_
  have hlt := h (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by simp [Fin.lt_def])
  exact lt_irrefl (0 : ℝ) hlt

/-! ### Recursive $2n$-fold nested Fresnel integral and box-integral bridge -/

/-- Recursive $2n$-fold nested Kholodenko--Silagadze Fresnel integral
$I_n(a, b) = \int_a^b ds_1 \int_a^{s_1} ds_2 \cdots \int_a^{s_{2n-1}} ds_{2n}
\prod_{k=1}^n \cos(s_{2k-1}^2 - s_{2k}^2)$. -/
def nestedFresnelIntegral : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n + 1, a, b =>
    ∫ s₁ in a..b, ∫ s₂ in a..s₁, fresnelCoupletKernel s₁ s₂ * nestedFresnelIntegral n a s₂

/-- Base case `nestedFresnelIntegral 0 a b = 1`. -/
@[simp, grind =]
theorem nestedFresnelIntegral_zero (a b : ℝ) : nestedFresnelIntegral 0 a b = 1 := by rfl

/-- Recursive step for `Real.nestedFresnelIntegral`. -/
theorem nestedFresnelIntegral_succ (n : ℕ) (a b : ℝ) :
    nestedFresnelIntegral (n + 1) a b =
      ∫ s₁ in a..b, ∫ s₂ in a..s₁, fresnelCoupletKernel s₁ s₂ * nestedFresnelIntegral n a s₂ := by
  rfl

/-- Vanishing at coinciding endpoints for $n \ge 1$: `nestedFresnelIntegral n a a = 0`. -/
theorem nestedFresnelIntegral_self {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    nestedFresnelIntegral n a a = 0 := by
  cases n with
  | zero => omega
  | succ k => simp [nestedFresnelIntegral_succ]

/-- Explicit two-fold unfolding of `nestedFresnelIntegral 1 a b`. -/
theorem nestedFresnelIntegral_one (a b : ℝ) :
    nestedFresnelIntegral 1 a b =
      ∫ s₁ in a..b, ∫ s₂ in a..s₁, Real.cos (s₁ ^ 2 - s₂ ^ 2) := by
  simp [nestedFresnelIntegral_succ, fresnelCoupletKernel_def]

/-- Explicit four-fold unfolding of `nestedFresnelIntegral 2 a b`. -/
theorem nestedFresnelIntegral_two (a b : ℝ) :
    nestedFresnelIntegral 2 a b =
      ∫ s₁ in a..b, ∫ s₂ in a..s₁, ∫ s₃ in a..s₂, ∫ s₄ in a..s₃,
        Real.cos (s₁ ^ 2 - s₂ ^ 2) * Real.cos (s₃ ^ 2 - s₄ ^ 2) := by
  rw [nestedFresnelIntegral_succ]
  simp_rw [nestedFresnelIntegral_one]
  refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
  refine intervalIntegral.integral_congr fun s₂ _ ↦ ?_
  rw [fresnelCoupletKernel_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s₃ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]

/-- Explicit six-fold unfolding of `nestedFresnelIntegral 3 a b`. -/
theorem nestedFresnelIntegral_three (a b : ℝ) :
    nestedFresnelIntegral 3 a b =
      ∫ s₁ in a..b, ∫ s₂ in a..s₁, ∫ s₃ in a..s₂, ∫ s₄ in a..s₃,
        ∫ s₅ in a..s₄, ∫ s₆ in a..s₅,
          Real.cos (s₁ ^ 2 - s₂ ^ 2) * Real.cos (s₃ ^ 2 - s₄ ^ 2) * Real.cos (s₅ ^ 2 - s₆ ^ 2) := by
  rw [nestedFresnelIntegral_succ]
  simp_rw [nestedFresnelIntegral_two]
  refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
  refine intervalIntegral.integral_congr fun s₂ _ ↦ ?_
  rw [fresnelCoupletKernel_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s₃ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s₄ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s₅ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s₆ _ ↦ by ring

/-- Explicit $n = 1$ reduction to squares of the 1D Fresnel cosine and sine integrals:
$I_1(a, b) = \frac{1}{2}\bigl((\int_a^b \cos(s^2)\,ds)^2 + (\int_a^b \sin(s^2)\,ds)^2\bigr)$. -/
theorem nestedFresnelIntegral_one_eq_half_sq_add_sq (a b : ℝ) :
    nestedFresnelIntegral 1 a b =
      ((∫ s in a..b, Real.cos (s ^ 2)) ^ 2 + (∫ s in a..b, Real.sin (s ^ 2)) ^ 2) / 2 := by
  let C : ℝ → ℝ := fun t ↦ ∫ s in a..t, Real.cos (s ^ 2)
  let S : ℝ → ℝ := fun t ↦ ∫ s in a..t, Real.sin (s ^ 2)
  have hC : ∀ t : ℝ, HasDerivAt C (Real.cos (t ^ 2)) t := fun t ↦
    (by fun_prop : Continuous fun s : ℝ ↦ Real.cos (s ^ 2)).integral_hasStrictDerivAt a t
      |>.hasDerivAt
  have hS : ∀ t : ℝ, HasDerivAt S (Real.sin (t ^ 2)) t := fun t ↦
    (by fun_prop : Continuous fun s : ℝ ↦ Real.sin (s ^ 2)).integral_hasStrictDerivAt a t
      |>.hasDerivAt
  have hinner : ∀ s₁ : ℝ, (∫ s₂ in a..s₁, Real.cos (s₁ ^ 2 - s₂ ^ 2)) =
      Real.cos (s₁ ^ 2) * C s₁ + Real.sin (s₁ ^ 2) * S s₁ := fun s₁ ↦ by
    have hc : IntervalIntegrable (fun s₂ : ℝ ↦ Real.cos (s₁ ^ 2) * Real.cos (s₂ ^ 2))
        volume a s₁ := (by fun_prop : Continuous fun s₂ : ℝ ↦
      Real.cos (s₁ ^ 2) * Real.cos (s₂ ^ 2)).intervalIntegrable a s₁
    have hs : IntervalIntegrable (fun s₂ : ℝ ↦ Real.sin (s₁ ^ 2) * Real.sin (s₂ ^ 2))
        volume a s₁ := (by fun_prop : Continuous fun s₂ : ℝ ↦
      Real.sin (s₁ ^ 2) * Real.sin (s₂ ^ 2)).intervalIntegrable a s₁
    rw [show (∫ s₂ in a..s₁, Real.cos (s₁ ^ 2 - s₂ ^ 2)) =
        ∫ s₂ in a..s₁, (Real.cos (s₁ ^ 2) * Real.cos (s₂ ^ 2) +
          Real.sin (s₁ ^ 2) * Real.sin (s₂ ^ 2)) from
      intervalIntegral.integral_congr fun s₂ _ ↦ Real.cos_sub _ _]
    rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hderiv : ∀ s₁ ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (C t ^ 2 + S t ^ 2) / 2)
        (Real.cos (s₁ ^ 2) * C s₁ + Real.sin (s₁ ^ 2) * S s₁) s₁ := fun s₁ _ ↦ by
    have h1 := ((hC s₁).fun_pow 2).add ((hS s₁).fun_pow 2)
    refine (h1.div_const 2).congr_deriv ?_
    ring
  have hcont : Continuous fun s₁ : ℝ ↦ Real.cos (s₁ ^ 2) * C s₁ + Real.sin (s₁ ^ 2) * S s₁ := by
    have hCc : Continuous C := continuous_iff_continuousAt.mpr fun t ↦ (hC t).continuousAt
    have hSc : Continuous S := continuous_iff_continuousAt.mpr fun t ↦ (hS t).continuousAt
    fun_prop
  rw [nestedFresnelIntegral_one]
  simp_rw [hinner]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  simp [C, S]

/-- Continuity of `Real.nestedFresnelIntegral n a` in its upper endpoint `b`. -/
@[fun_prop]
theorem continuous_nestedFresnelIntegral (n : ℕ) (a : ℝ) :
    Continuous (nestedFresnelIntegral n a) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hinner : Continuous fun s₁ : ℝ ↦
        ∫ s₂ in a..s₁, fresnelCoupletKernel s₁ s₂ * nestedFresnelIntegral n a s₂ := by
      have hC : Continuous fun s₁ : ℝ ↦
          ∫ s₂ in a..s₁, Real.cos (s₂ ^ 2) * nestedFresnelIntegral n a s₂ :=
        intervalIntegral.continuous_primitive
          (fun x y ↦ (Continuous.mul (by fun_prop) ih).intervalIntegrable x y) a
      have hS : Continuous fun s₁ : ℝ ↦
          ∫ s₂ in a..s₁, Real.sin (s₂ ^ 2) * nestedFresnelIntegral n a s₂ :=
        intervalIntegral.continuous_primitive
          (fun x y ↦ (Continuous.mul (by fun_prop) ih).intervalIntegrable x y) a
      have hrew : (fun s₁ : ℝ ↦
            ∫ s₂ in a..s₁, fresnelCoupletKernel s₁ s₂ * nestedFresnelIntegral n a s₂) =
          fun s₁ : ℝ ↦ Real.cos (s₁ ^ 2) *
              (∫ s₂ in a..s₁, Real.cos (s₂ ^ 2) * nestedFresnelIntegral n a s₂) +
            Real.sin (s₁ ^ 2) *
              (∫ s₂ in a..s₁, Real.sin (s₂ ^ 2) * nestedFresnelIntegral n a s₂) := by
        ext s₁
        have hc : IntervalIntegrable
            (fun s₂ : ℝ ↦ Real.cos (s₁ ^ 2) * (Real.cos (s₂ ^ 2) * nestedFresnelIntegral n a s₂))
            volume a s₁ :=
          ((Continuous.mul (by fun_prop) ih).const_mul _).intervalIntegrable a s₁
        have hs : IntervalIntegrable
            (fun s₂ : ℝ ↦ Real.sin (s₁ ^ 2) * (Real.sin (s₂ ^ 2) * nestedFresnelIntegral n a s₂))
            volume a s₁ :=
          ((Continuous.mul (by fun_prop) ih).const_mul _).intervalIntegrable a s₁
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hc hs]
        refine intervalIntegral.integral_congr fun s₂ _ ↦ ?_
        rw [fresnelCoupletKernel_def, Real.cos_sub]; ring
      rw [hrew]
      fun_prop
    exact intervalIntegral.continuous_primitive (fun x y ↦ hinner.intervalIntegrable x y) a

private lemma norm_intervalIntegral_abs_sub_pow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {m : ℕ} {a b : ℝ} {C : ℝ}
    (hf : ∀ t ∈ uIcc a b, ‖f t‖ ≤ C * (|t - a| ^ m / (m.factorial : ℝ))) :
    ‖∫ t in a..b, f t‖ ≤ C * (|b - a| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
  have hcont : Continuous fun t : ℝ ↦ C * (|t - a| ^ m / (m.factorial : ℝ)) := by fun_prop
  rcases le_total a b with hab | hba
  · refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_
      (hcont.intervalIntegrable a b)).trans_eq ?_
    · filter_upwards with t ht
      exact hf t (uIcc_of_le hab ▸ ⟨ht.1.le, ht.2⟩)
    · have hEq : ∀ t ∈ uIcc a b, C * (|t - a| ^ m / (m.factorial : ℝ)) =
          C * ((t - a) ^ m / (m.factorial : ℝ)) := fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [intervalIntegral.integral_congr hEq, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hderiv : ∀ t ∈ uIcc a b,
          HasDerivAt (fun x : ℝ ↦ C * ((x - a) ^ (m + 1) / ((m + 1).factorial : ℝ)))
            (C * ((t - a) ^ m / (m.factorial : ℝ))) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ (m + 1)) ((m + 1 : ℝ) * (t - a) ^ m) t := by
          simpa using ((hasDerivAt_id t).sub_const a).fun_pow (m + 1)
        refine ((h1.div_const ((m + 1).factorial : ℝ)).const_mul C).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hmf]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x : ℝ ↦
          C * ((x - a) ^ m / (m.factorial : ℝ))).intervalIntegrable a b)]
      simp
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le hba ?_
      (hcont.intervalIntegrable b a)).trans_eq ?_
    · filter_upwards with t ht
      exact hf t (uIcc_of_ge hba ▸ ⟨ht.1.le, ht.2⟩)
    · have hEq : ∀ t ∈ uIcc b a, C * (|t - a| ^ m / (m.factorial : ℝ)) =
          C * ((a - t) ^ m / (m.factorial : ℝ)) := fun t ht ↦ by
        rw [uIcc_of_le hba] at ht; rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      rw [intervalIntegral.integral_congr hEq, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
      have hderiv : ∀ t ∈ uIcc b a,
          HasDerivAt (fun x : ℝ ↦ -(C * ((a - x) ^ (m + 1) / ((m + 1).factorial : ℝ))))
            (C * ((a - t) ^ m / (m.factorial : ℝ))) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (a - x) ^ (m + 1))
            (-((m + 1 : ℝ) * (a - t) ^ m)) t := by
          simpa using ((hasDerivAt_const t a).fun_sub (hasDerivAt_id t)).fun_pow (m + 1)
        refine ((h1.div_const ((m + 1).factorial : ℝ)).const_mul C).neg.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hmf]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x : ℝ ↦
          C * ((a - x) ^ m / (m.factorial : ℝ))).intervalIntegrable b a)]
      simp

/-- Factorial bound `|nestedFresnelIntegral n a b| ≤ |b - a| ^ (2 * n) / (2 * n)!`. -/
theorem abs_nestedFresnelIntegral_le (n : ℕ) (a b : ℝ) :
    |nestedFresnelIntegral n a b| ≤ |b - a| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [nestedFresnelIntegral_succ, ← Real.norm_eq_abs,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    simpa only [one_mul] using norm_intervalIntegral_abs_sub_pow_le (C := 1)
      (m := 2 * n + 1) (a := a) (b := b) fun s₁ _ ↦ by
        simpa only [one_mul] using norm_intervalIntegral_abs_sub_pow_le (C := 1)
          (m := 2 * n) (a := a) (b := s₁) fun s₂ _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, one_mul]
            exact (mul_le_mul (abs_fresnelCoupletKernel_le_one s₁ s₂) (ih s₂)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma pi_Ico_ae_eq_pi_Icc (m : ℕ) (a c : ℝ) :
    (Set.univ.pi (fun _ : Fin m ↦ Ico a c) : Set (Fin m → ℝ)) =ᵐ[volume]
      Set.univ.pi (fun _ : Fin m ↦ Icc a c) := by
  have hsub : Set.univ.pi (fun _ : Fin m ↦ Ico a c) ⊆ Set.univ.pi (fun _ : Fin m ↦ Icc a c) :=
    Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self
  have hdiff : Set.univ.pi (fun _ : Fin m ↦ Icc a c) \ Set.univ.pi (fun _ : Fin m ↦ Ico a c) ⊆
      ⋃ i : Fin m, {s : Fin m → ℝ | s i = c} := by
    intro s hs
    simp only [Set.mem_sdiff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_Ico, not_forall] at hs
    obtain ⟨hcc, i, hi⟩ := hs
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have := hcc i
    by_contra hne
    exact hi ⟨this.1, lt_of_le_of_ne this.2 hne⟩
  have hcoord : ∀ i : Fin m, volume {s : Fin m → ℝ | s i = c} = 0 := by
    intro i
    have hpre : {s : Fin m → ℝ | s i = c} =
        Set.univ.pi (Function.update (fun _ : Fin m ↦ (Set.univ : Set ℝ)) i {c}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro h j
        by_cases hj : j = i
        · subst hj; simp [h]
        · simp [Function.update_of_ne hj]
      · intro h; simpa using h i
    rw [hpre, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hzero : volume (Set.univ.pi (fun _ : Fin m ↦ Icc a c) \
      Set.univ.pi (fun _ : Fin m ↦ Ico a c)) = 0 :=
    measure_mono_null hdiff (measure_iUnion_null hcoord)
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), hzero⟩

/-- Equality of the $2n$-dimensional box integral over $[a, b]^{2n}$ weighted by
`Real.sinistralStepWeight` with the recursive nested integral `Real.nestedFresnelIntegral n a b`
for all $a \le b$. -/
theorem multipleFresnelBoxIntegral_eq_nestedFresnelIntegral (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in Set.univ.pi (fun _ : Fin (2 * n) ↦ Icc a b),
      sinistralStepWeight s * multipleFresnelIntegrand n s) =
      nestedFresnelIntegral n a b := by
  induction n generalizing b with
  | zero =>
    have hpi : Set.univ.pi (fun _ : Fin (2 * 0) ↦ Icc a b) = Set.univ := by ext s; simp
    rw [hpi, nestedFresnelIntegral_zero]
    simp only [sinistralStepWeight_zero, multipleFresnelIntegrand_zero, mul_one,
      integral_const, smul_eq_mul, mul_one]
    have hvol : (volume : Measure (Fin (2 * 0) → ℝ)) Set.univ = 1 := by
      rw [show (Set.univ : Set (Fin (2 * 0) → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by ext; simp,
        MeasureTheory.volume_pi_pi]
      simp
    simp [Measure.real_def, hvol]
  | succ n ih =>
    let F : (Fin (2 * (n + 1)) → ℝ) → ℝ :=
      (Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b)).indicator
        fun s ↦ sinistralStepWeight s * multipleFresnelIntegrand (n + 1) s
    have hbox_meas : MeasurableSet (Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [← MeasureTheory.integral_indicator hbox_meas]
    change ∫ s : Fin (2 * (n + 1)) → ℝ, F s = nestedFresnelIntegral (n + 1) a b
    let e1 : (Fin (2 * (n + 1)) → ℝ) ≃ᵐ ℝ × (Fin (2 * n + 1) → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * (n + 1)) ↦ ℝ) 0
    let e2 : (Fin (2 * n + 1) → ℝ) ≃ᵐ ℝ × (Fin (2 * n) → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * n + 1) ↦ ℝ) 0
    have hmp1 := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (2 * (n + 1)) ↦ ℝ) 0).symm
    have hmp2 := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (2 * n + 1) ↦ ℝ) 0).symm
    have hF_int : Integrable F volume := by
      refine IntegrableOn.integrable_indicator ?_ hbox_meas
      have hfin : volume (Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b)) < ⊤ := by
        rw [MeasureTheory.volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]
      have hmeas : AEStronglyMeasurable
          (fun s : Fin (2 * (n + 1)) → ℝ ↦
            sinistralStepWeight s * multipleFresnelIntegrand (n + 1) s) volume :=
        ((measurable_sinistralStepWeight _).mul
          (continuous_multipleFresnelIntegrand _).measurable).aestronglyMeasurable
      exact Measure.integrableOn_of_bounded hfin.ne hmeas (M := 1) (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sinistralStepWeight_nonneg s)]
        exact (mul_le_mul (sinistralStepWeight_le_one s)
          (abs_multipleFresnelIntegrand_le_one _ s) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1))
    have hrew1 : (∫ s : Fin (2 * (n + 1)) → ℝ, F s) =
        ∫ p : ℝ × (Fin (2 * n + 1) → ℝ), F (e1.symm p) := (hmp1.integral_comp' F).symm
    rw [hrew1]
    have hF1_int : Integrable (fun p : ℝ × (Fin (2 * n + 1) → ℝ) ↦ F (e1.symm p))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hmp1.integrable_comp_of_integrable hF_int
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hF1_int]
    have hinner1 : ∀ s₁ : ℝ,
        (∫ r : Fin (2 * n + 1) → ℝ, F (e1.symm (s₁, r))) =
          (Icc a b).indicator
            (fun x ↦ ∫ s₂ in a..x, fresnelCoupletKernel x s₂ * nestedFresnelIntegral n a s₂)
            s₁ := by
      intro s₁
      by_cases hs₁ : s₁ ∈ Icc a b
      · rw [Set.indicator_of_mem hs₁]
        have hF2_int : Integrable (fun q : ℝ × (Fin (2 * n) → ℝ) ↦ F (e1.symm (s₁, e2.symm q)))
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          have hslice : Integrable (fun r : Fin (2 * n + 1) → ℝ ↦ F (e1.symm (s₁, r))) volume := by
            have hbox_r : MeasurableSet (Set.univ.pi (fun _ : Fin (2 * n + 1) ↦ Icc a b)) :=
              MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
            have hfin : volume (Set.univ.pi (fun _ : Fin (2 * n + 1) ↦ Icc a b)) < ⊤ := by
              rw [MeasureTheory.volume_pi_pi]
              exact ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]
            have hmeas_r : AEStronglyMeasurable
                (fun r : Fin (2 * n + 1) → ℝ ↦ F (e1.symm (s₁, r))) volume := by
              have hF_m : Measurable F :=
                ((measurable_sinistralStepWeight _).mul
                  (continuous_multipleFresnelIntegrand _).measurable).indicator hbox_meas
              exact (hF_m.comp (e1.symm.measurable.comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            refine (integrableOn_const hfin.ne (C := (1 : ℝ))).integrable_indicator hbox_r
              |>.mono' hmeas_r (Eventually.of_forall fun r ↦ ?_)
            by_cases hr : r ∈ Set.univ.pi (fun _ : Fin (2 * n + 1) ↦ Icc a b)
            · rw [Set.indicator_of_mem hr]
              dsimp only [F]
              by_cases hmem : e1.symm (s₁, r) ∈ Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b)
              · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (sinistralStepWeight_nonneg _)]
                exact (mul_le_mul (sinistralStepWeight_le_one _)
                  (abs_multipleFresnelIntegrand_le_one _ _) (abs_nonneg _) zero_le_one).trans_eq
                    (one_mul 1)
              · rw [Set.indicator_of_notMem hmem, norm_zero]; exact zero_le_one
            · rw [Set.indicator_of_notMem hr]
              have hnot : e1.symm (s₁, r) ∉ Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b) := by
                intro hmem; apply hr; intro j _
                have := hmem j.succ (Set.mem_univ _)
                simpa [e1, MeasurableEquiv.piFinSuccAbove_symm_apply] using this
              dsimp only [F]; rw [Set.indicator_of_notMem hnot, norm_zero]
          exact hmp2.integrable_comp_of_integrable hslice
        have hrew2 : (∫ r : Fin (2 * n + 1) → ℝ, F (e1.symm (s₁, r))) =
            ∫ q : ℝ × (Fin (2 * n) → ℝ), F (e1.symm (s₁, e2.symm q)) :=
          (hmp2.integral_comp' (fun r ↦ F (e1.symm (s₁, r)))).symm
        rw [hrew2, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hF2_int]
        have hstep_s₂ : ∀ s₂ : ℝ,
            (∫ t : Fin (2 * n) → ℝ, F (e1.symm (s₁, e2.symm (s₂, t)))) =
              (Ico a s₁).indicator
                (fun x ↦ fresnelCoupletKernel s₁ x * nestedFresnelIntegral n a x) s₂ := by
          intro s₂
          have hcons_eq : ∀ t : Fin (2 * n) → ℝ,
              e1.symm (s₁, e2.symm (s₂, t)) = Fin.cons s₁ (Fin.cons s₂ t) := fun t ↦ by
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [e1]
            · refine Fin.cases ?_ (fun k ↦ ?_) j
              · simp [e1, e2]
              · simp [e1, e2]
          by_cases hs₂ : s₂ ∈ Ico a s₁
          · rw [Set.indicator_of_mem hs₂]
            have hs₂_box : s₂ ∈ Icc a b := ⟨hs₂.1, le_trans hs₂.2.le hs₁.2⟩
            have hpt : ∀ t : Fin (2 * n) → ℝ,
                F (e1.symm (s₁, e2.symm (s₂, t))) =
                  (Set.univ.pi (fun _ : Fin (2 * n) ↦ Ico a s₂)).indicator
                    (fun u ↦ fresnelCoupletKernel s₁ s₂ *
                      (sinistralStepWeight u * multipleFresnelIntegrand n u)) t := by
              intro t
              rw [hcons_eq t]
              set s : Fin (2 * (n + 1)) → ℝ := Fin.cons s₁ (Fin.cons s₂ t)
              have hbox_iff : s ∈ Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b) ↔
                  t ∈ Set.univ.pi (fun _ : Fin (2 * n) ↦ Icc a b) := by
                simp only [Set.mem_univ_pi]
                constructor
                · intro h k; simpa [s] using h k.succ.succ
                · intro h i
                  refine Fin.cases hs₁ (fun j ↦ Fin.cases hs₂_box (fun k ↦ h k) j) i
              have hsa_iff : StrictAnti s ↔ (∀ k : Fin (2 * n), t k < s₂) ∧ StrictAnti t := by
                constructor
                · intro h
                  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
                  · have hlt : (⟨1, by omega⟩ : Fin (2 * (n + 1))) < k.succ.succ := by
                      change (1 : ℕ) < k.1 + 2; omega
                    simpa [s] using h hlt
                  · exact by
                      simpa [s] using h (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
                · rintro ⟨htlt, hst⟩ i j hij
                  refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i hij
                  · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j' _ ↦ ?_) j hij
                    refine Fin.cases ?_ (fun k ↦ ?_) j'
                    · simpa [s] using hs₂.2
                    · simpa [s] using (htlt k).trans hs₂.2
                  · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
                      (fun j' h' ↦ ?_) j hij
                    have hij' : i' < j' := Fin.succ_lt_succ_iff.mp h'
                    refine Fin.cases (fun h'' ↦ ?_) (fun i'' h'' ↦ ?_) i' hij'
                    · refine Fin.cases (fun h0 ↦ absurd h0 (lt_irrefl _)) (fun k _ ↦ ?_) j' h''
                      simpa [s] using htlt k
                    · refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero _))
                        (fun k hk ↦ ?_) j' h''
                      simpa [s] using hst (Fin.succ_lt_succ_iff.mp hk)
              have hint_split : multipleFresnelIntegrand (n + 1) s =
                  fresnelCoupletKernel s₁ s₂ * multipleFresnelIntegrand n t := by
                rw [multipleFresnelIntegrand_def, multipleFresnelIntegrand_def,
                  Fin.prod_univ_succ]
                rfl
              by_cases ht : t ∈ Set.univ.pi (fun _ : Fin (2 * n) ↦ Ico a s₂)
              · rw [Set.indicator_of_mem ht]
                have ht_cc : t ∈ Set.univ.pi (fun _ : Fin (2 * n) ↦ Icc a b) := fun k _ ↦
                  ⟨(ht k (Set.mem_univ _)).1, le_trans (ht k (Set.mem_univ _)).2.le hs₂_box.2⟩
                have ht_lt : ∀ k : Fin (2 * n), t k < s₂ := fun k ↦ (ht k (Set.mem_univ _)).2
                dsimp only [F]
                rw [Set.indicator_of_mem (hbox_iff.mpr ht_cc), hint_split]
                simp only [sinistralStepWeight_def, hsa_iff, ht_lt, implies_true, true_and]
                ring
              · rw [Set.indicator_of_notMem ht]
                dsimp only [F]
                by_cases hs_mem : s ∈ Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b)
                · rw [Set.indicator_of_mem hs_mem]
                  have hnot : ¬ ∀ k : Fin (2 * n), t k < s₂ := by
                    intro hall; apply ht; intro k _
                    exact ⟨(hbox_iff.mp hs_mem k (Set.mem_univ _)).1, hall k⟩
                  simp only [sinistralStepWeight_def, hsa_iff, hnot, false_and, ↓reduceIte,
                    zero_mul]
                · rw [Set.indicator_of_notMem hs_mem]
            simp_rw [hpt]
            rw [MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
              MeasureTheory.integral_const_mul,
              MeasureTheory.setIntegral_congr_set (pi_Ico_ae_eq_pi_Icc (2 * n) a s₂),
              ih hs₂.1]
          · rw [Set.indicator_of_notMem hs₂]
            have hzero : ∀ t : Fin (2 * n) → ℝ, F (e1.symm (s₁, e2.symm (s₂, t))) = 0 := by
              intro t
              rw [hcons_eq t]
              dsimp only [F]
              by_cases hmem : Fin.cons s₁ (Fin.cons s₂ t) ∈
                  Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b)
              · rw [Set.indicator_of_mem hmem, sinistralStepWeight_def]
                have ha_le : a ≤ s₂ := by simpa using (hmem ⟨1, by omega⟩ (Set.mem_univ _)).1
                have hs₂_ge : s₁ ≤ s₂ := by
                  by_contra hlt; exact hs₂ ⟨ha_le, not_le.mp hlt⟩
                have hnot : ¬ StrictAnti (Fin.cons s₁ (Fin.cons s₂ t)) := by
                  intro h
                  have := h (show (⟨0, by omega⟩ : Fin (2 * (n + 1))) < ⟨1, by omega⟩ by simp)
                  simp at this; linarith
                simp [hnot]
              · rw [Set.indicator_of_notMem hmem]
            simp [hzero]
        simp_rw [hstep_s₂]
        rw [MeasureTheory.integral_indicator measurableSet_Ico,
          MeasureTheory.setIntegral_congr_set (MeasureTheory.Ico_ae_eq_Ioc),
          ← intervalIntegral.integral_of_le hs₁.1]
      · rw [Set.indicator_of_notMem hs₁]
        have hzero : ∀ r : Fin (2 * n + 1) → ℝ, F (e1.symm (s₁, r)) = 0 := by
          intro r
          have hnot : e1.symm (s₁, r) ∉ Set.univ.pi (fun _ : Fin (2 * (n + 1)) ↦ Icc a b) := by
            intro hmem; apply hs₁
            have := hmem 0 (Set.mem_univ _)
            simpa [e1] using this
          dsimp only [F]; rw [Set.indicator_of_notMem hnot]
        simp [hzero]
    simp_rw [hinner1]
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hab, nestedFresnelIntegral_succ]

end Real

/-! ### Volterra power-series expansion of `cornuSphereZ` -/

namespace Complex

private lemma continuous_cos_sub_sq_integral {f : ℝ → ℂ} (hf : Continuous f) (a : ℝ) :
    Continuous fun s₁ : ℝ ↦ ∫ s₂ in a..s₁, (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) * f s₂ := by
  have hC : Continuous fun s₁ : ℝ ↦ ∫ s₂ in a..s₁, (Real.cos (s₂ ^ 2) : ℂ) * f s₂ :=
    intervalIntegral.continuous_primitive
      (fun x y ↦ (Continuous.mul (by fun_prop) hf).intervalIntegrable x y) a
  have hS : Continuous fun s₁ : ℝ ↦ ∫ s₂ in a..s₁, (Real.sin (s₂ ^ 2) : ℂ) * f s₂ :=
    intervalIntegral.continuous_primitive
      (fun x y ↦ (Continuous.mul (by fun_prop) hf).intervalIntegrable x y) a
  have hrew : (fun s₁ : ℝ ↦ ∫ s₂ in a..s₁, (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) * f s₂) =
      fun s₁ : ℝ ↦ (Real.cos (s₁ ^ 2) : ℂ) *
          (∫ s₂ in a..s₁, (Real.cos (s₂ ^ 2) : ℂ) * f s₂) +
        (Real.sin (s₁ ^ 2) : ℂ) *
          (∫ s₂ in a..s₁, (Real.sin (s₂ ^ 2) : ℂ) * f s₂) := by
    ext s₁
    have hc : IntervalIntegrable
        (fun s₂ : ℝ ↦ (Real.cos (s₁ ^ 2) : ℂ) * ((Real.cos (s₂ ^ 2) : ℂ) * f s₂)) volume a s₁ :=
      ((Continuous.mul (by fun_prop) hf).const_mul _).intervalIntegrable a s₁
    have hs : IntervalIntegrable
        (fun s₂ : ℝ ↦ (Real.sin (s₁ ^ 2) : ℂ) * ((Real.sin (s₂ ^ 2) : ℂ) * f s₂)) volume a s₁ :=
      ((Continuous.mul (by fun_prop) hf).const_mul _).intervalIntegrable a s₁
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hc hs]
    refine intervalIntegral.integral_congr fun s₂ _ ↦ ?_
    rw [Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [hrew]; fun_prop

private lemma norm_cornuSphereZ_sub_partialSum_le (μ : ℂ) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, ∀ s ∈ uIcc a b,
      ‖cornuSphereZ μ a s -
          ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s : ℂ)‖ ≤
        M * ‖μ‖ ^ N * (|s - a| ^ (2 * N) / ((2 * N).factorial : ℝ)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ ‖cornuSphereZ μ a s‖) (uIcc a b) :=
    (continuous_cornuSphereZ μ a).norm.continuousOn
  obtain ⟨s₀, _, hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨a, Set.left_mem_uIcc⟩ hcont
  refine ⟨‖cornuSphereZ μ a s₀‖, norm_nonneg _, fun N ↦ ?_⟩
  induction N with
  | zero =>
    intro s hs
    simpa using hmax hs
  | succ N ih =>
    intro s hs
    have hsub_eq : cornuSphereZ μ a s -
          ∑ k ∈ Finset.range (N + 1), (-μ) ^ k * (Real.nestedFresnelIntegral k a s : ℂ) =
        (-μ) * ∫ s₁ in a..s, ∫ s₂ in a..s₁,
          (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
            (cornuSphereZ μ a s₂ -
              ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ)) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, Real.nestedFresnelIntegral_zero,
        Complex.ofReal_one, cornuSphereZ_volterra_eq μ a s]
      have hsum_int : ∑ k ∈ Finset.range N,
            (-μ) ^ (k + 1) * (Real.nestedFresnelIntegral (k + 1) a s : ℂ) =
          (-μ) * ∫ s₁ in a..s, ∫ s₂ in a..s₁,
            (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
              ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ) := by
        have hterm : ∀ k : ℕ,
            (-μ) ^ (k + 1) * (Real.nestedFresnelIntegral (k + 1) a s : ℂ) =
              (-μ) * ∫ s₁ in a..s, ∫ s₂ in a..s₁,
                (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
                  ((-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ)) := fun k ↦ by
          rw [Real.nestedFresnelIntegral_succ, ← intervalIntegral.integral_ofReal]
          have h1 : ∀ s₁ : ℝ,
              ((∫ s₂ in a..s₁, Real.fresnelCoupletKernel s₁ s₂ *
                  Real.nestedFresnelIntegral k a s₂ : ℝ) : ℂ) =
                ∫ s₂ in a..s₁, (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
                  (Real.nestedFresnelIntegral k a s₂ : ℂ) := fun s₁ ↦ by
            rw [← intervalIntegral.integral_ofReal]
            refine intervalIntegral.integral_congr fun s₂ _ ↦ ?_
            rw [Real.fresnelCoupletKernel_def, Complex.ofReal_mul]
          simp_rw [h1]
          rw [pow_succ', mul_assoc, ← intervalIntegral.integral_const_mul]
          congr 1
          refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s₂ _ ↦ by ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        have hcont_k : ∀ k : ℕ, Continuous fun s₁ : ℝ ↦
            ∫ s₂ in a..s₁, (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
              ((-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ)) := fun k ↦
          continuous_cos_sub_sq_integral
            ((Complex.continuous_ofReal.comp (Real.continuous_nestedFresnelIntegral k a)).const_mul
              _) a
        rw [← intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_k k).intervalIntegrable a s]
        refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
        have hi_k : ∀ k ∈ Finset.range N, IntervalIntegrable
            (fun s₂ : ℝ ↦ (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
              ((-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ))) volume a s₁ := fun k _ ↦
          (Continuous.mul (by fun_prop) (Continuous.const_mul
            (Complex.continuous_ofReal.comp (Real.continuous_nestedFresnelIntegral k a))
              _)).intervalIntegrable a s₁
        rw [← intervalIntegral.integral_finsetSum hi_k]
        refine intervalIntegral.integral_congr fun s₂ _ ↦ ?_
        rw [Finset.mul_sum]
      have hsub_int : (∫ s₁ in a..s, ∫ s₂ in a..s₁,
            (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) * cornuSphereZ μ a s₂) -
          (∫ s₁ in a..s, ∫ s₂ in a..s₁,
            (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
              ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ)) =
          ∫ s₁ in a..s, ∫ s₂ in a..s₁,
            (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
              (cornuSphereZ μ a s₂ -
                ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ)) := by
        have hf_cont : Continuous fun s₂ : ℝ ↦
            ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ) := by
          have hk : ∀ k ∈ Finset.range N,
              Continuous fun s₂ : ℝ ↦ (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ) :=
            fun k _ ↦ (Complex.continuous_ofReal.comp
              (Real.continuous_nestedFresnelIntegral k a)).const_mul _
          fun_prop
        have hcont_Z := continuous_cos_sub_sq_integral (continuous_cornuSphereZ μ a) a
        have hcont_S := continuous_cos_sub_sq_integral hf_cont a
        rw [← intervalIntegral.integral_sub (hcont_Z.intervalIntegrable a s)
          (hcont_S.intervalIntegrable a s)]
        refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
        have hi1 : IntervalIntegrable
            (fun s₂ : ℝ ↦ (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) * cornuSphereZ μ a s₂) volume a s₁ :=
          (Continuous.mul (by fun_prop) (continuous_cornuSphereZ μ a)).intervalIntegrable a s₁
        have hi2 : IntervalIntegrable (fun s₂ : ℝ ↦ (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
            ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ))
            volume a s₁ :=
          (Continuous.mul (by fun_prop) hf_cont).intervalIntegrable a s₁
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun s₂ _ ↦ by ring
      rw [hsum_int]
      linear_combination (-μ) * hsub_int
    rw [hsub_eq, norm_mul, norm_neg, show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
    have hstep := Real.norm_intervalIntegral_abs_sub_pow_le
      (C := ‖cornuSphereZ μ a s₀‖ * ‖μ‖ ^ N) (m := 2 * N + 1) (a := a) (b := s)
      (f := fun s₁ ↦ ∫ s₂ in a..s₁, (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
        (cornuSphereZ μ a s₂ -
          ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ)))
      fun s₁ hs₁ ↦ by
        have hs₁_ab : s₁ ∈ uIcc a b := Set.uIcc_subset_uIcc Set.left_mem_uIcc hs hs₁
        exact Real.norm_intervalIntegral_abs_sub_pow_le
          (C := ‖cornuSphereZ μ a s₀‖ * ‖μ‖ ^ N) (m := 2 * N) (a := a) (b := s₁)
          (f := fun s₂ ↦ (Real.cos (s₁ ^ 2 - s₂ ^ 2) : ℂ) *
            (cornuSphereZ μ a s₂ -
              ∑ k ∈ Finset.range N, (-μ) ^ k * (Real.nestedFresnelIntegral k a s₂ : ℂ)))
          fun s₂ hs₂ ↦ by
            have hs₂_ab : s₂ ∈ uIcc a b := Set.uIcc_subset_uIcc Set.left_mem_uIcc hs₁_ab hs₂
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul (Real.abs_cos_le_one _) (ih s₂ hs₂_ab) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul _)
    refine (mul_le_mul_of_nonneg_left hstep (norm_nonneg μ)).trans_eq ?_
    rw [pow_succ]; ring

/-- **Volterra power-series expansion of `Complex.cornuSphereZ`**: for every $\mu \in \mathbb{C}$
and all endpoints $a, b \in \mathbb{R}$,
$Z(\mu; a, b) = \sum_{n=0}^\infty (-\mu)^n I_n(a, b)$. -/
theorem hasSum_cornuSphereZ (μ : ℂ) (a b : ℝ) :
    HasSum (fun n : ℕ ↦ (-μ) ^ n * (Real.nestedFresnelIntegral n a b : ℂ))
      (cornuSphereZ μ a b) := by
  have hsum : Summable fun n : ℕ ↦ (-μ) ^ n * (Real.nestedFresnelIntegral n a b : ℂ) := by
    refine Summable.of_norm_bounded
        (g := fun n : ℕ ↦ (‖μ‖ * |b - a| ^ 2) ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun n ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (Real.abs_nestedFresnelIntegral_le n a b)
      (by positivity)).trans ?_
    have hfac : (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    rw [mul_pow, ← pow_mul, mul_div_assoc, show 2 * n = n * 2 by omega] at *
    gcongr
  obtain ⟨M, hM, hrem⟩ := norm_cornuSphereZ_sub_partialSum_le μ a b
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-μ) ^ k * (Real.nestedFresnelIntegral k a b : ℂ)) atTop (𝓝 (cornuSphereZ μ a b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun N : ℕ ↦ M * ‖μ‖ ^ N * (|b - a| ^ (2 * N) / ((2 * N).factorial : ℝ)))
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact hrem N b Set.right_mem_uIcc
    · have h0 : Tendsto (fun N : ℕ ↦ M * ((‖μ‖ * |b - a| ^ 2) ^ N / (N.factorial : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (Real.summable_pow_div_factorial (‖μ‖ * |b - a| ^ 2)).tendsto_atTop_zero.const_mul M
      refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) h0
      have hfac : (N.factorial : ℝ) ≤ ((2 * N).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      rw [mul_assoc, mul_pow, ← pow_mul, mul_div_assoc, show 2 * N = N * 2 by omega] at *
      gcongr
  have htsum : ∑' n : ℕ, (-μ) ^ n * (Real.nestedFresnelIntegral n a b : ℂ) =
      cornuSphereZ μ a b :=
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend
  rw [← htsum]
  exact hsum.hasSum

end Complex

namespace Real

/-- **Volterra power-series expansion of `Real.cornuSphereZ`**: for every $\lambda, a, b \in
\mathbb{R}$, $Z_\lambda(a, b) = \sum_{n=0}^\infty (-\lambda^2)^n I_n(a, b)$. -/
theorem hasSum_cornuSphereZ (lam a b : ℝ) :
    HasSum (fun n : ℕ ↦ (-(lam ^ 2)) ^ n * nestedFresnelIntegral n a b)
      (cornuSphereZ lam a b) := by
  have hC := Complex.hasSum_cornuSphereZ ((lam ^ 2 : ℝ) : ℂ) a b
  rw [← ofReal_cornuSphereZ] at hC
  have hre := (Complex.reCLM.hasSum hC)
  refine hre.congr_fun fun n ↦ ?_
  symm
  change (((-((lam ^ 2 : ℝ) : ℂ)) ^ n * (nestedFresnelIntegral n a b : ℂ)).re) = _
  rw [show (-((lam ^ 2 : ℝ) : ℂ)) ^ n * (nestedFresnelIntegral n a b : ℂ) =
      (((-(lam ^ 2)) ^ n * nestedFresnelIntegral n a b : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-! ### Fourier coefficient extraction and Kholodenko--Silagadze evaluation -/

private lemma integral_exp_int_mul_I_circle (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    have hm_ne : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * Complex.I * (t : ℂ)) / ((m : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * Complex.I * (t : ℂ))
          ((m : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * Complex.I)
      refine (((Complex.hasDerivAt_exp _).comp θ hlin).div_const _).congr_deriv ?_
      field_simp [hm_ne]
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp ((m : ℂ) * Complex.I * (x : ℂ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((m : ℂ) * Complex.I * (x : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_fourier_coeff_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : Summable fun k : ℕ ↦ ‖a k‖)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℕ ↦ a k * z ^ k) (f z)) (n : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) * f (Complex.exp (Complex.I * (θ : ℂ)))) =
      a n := by
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hterm : HasSum
      (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a k * Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) * f (Complex.exp (Complex.I * (θ : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ ‖a k‖)
      (fun k ↦ (by fun_prop : Continuous fun θ : ℝ ↦
        a k * Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * Complex.I * (θ : ℂ))).aestronglyMeasurable)
      (fun k ↦ Eventually.of_forall fun θ _ ↦ by
        rw [norm_mul, show ((k : ℤ) - (n : ℤ) : ℂ) * Complex.I * (θ : ℂ) =
          ((((k : ℤ) - (n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
      (Eventually.of_forall fun _ _ ↦ hsum)
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦ ?_)
    have hz1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hmul := (hf (Complex.exp (Complex.I * (θ : ℂ))) hz1).mul_left
      (Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)))
    refine hmul.congr_fun fun k ↦ ?_
    symm
    rw [← Complex.exp_nat_mul]
    calc
      Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) * (a k * Complex.exp (k * (Complex.I * (θ : ℂ))))
          = a k * (Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
              Complex.exp (k * (Complex.I * (θ : ℂ)))) := by ring
      _ = a k * Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  have heval : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        a k * Complex.exp (((k : ℤ) - (n : ℤ) : ℂ) * Complex.I * (θ : ℂ))) =
        if k = n then (2 * (Real.pi : ℂ)) * a n else 0 := fun k ↦ by
    rw [intervalIntegral.integral_const_mul]
    have hcast : (((k : ℤ) - (n : ℤ) : ℂ)) = (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) := by push_cast; rfl
    rw [hcast, integral_exp_int_mul_I_circle]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hkn, hne]
  have hsingle : HasSum (fun k : ℕ ↦ if k = n then (2 * (Real.pi : ℂ)) * a n else 0)
      ((2 * (Real.pi : ℂ)) * a n) := hasSum_ite_eq n _
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) * f (Complex.exp (Complex.I * (θ : ℂ)))) =
      (2 * (Real.pi : ℂ)) * a n := by
    have hterm' : HasSum (fun k : ℕ ↦ if k = n then (2 * (Real.pi : ℂ)) * a n else 0)
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) * f (Complex.exp (Complex.I * (θ : ℂ)))) :=
      hterm.congr_fun fun k ↦ (heval k).symm
    exact hterm'.unique hsingle
  rw [hint_eq, one_div, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]

private lemma fourier_coeff_cornuSphereZ (R : ℝ) (n : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
          Complex.cornuSphereZ (Complex.exp (Complex.I * (θ : ℂ))) (-R) R) =
      (-1 : ℂ) ^ n * (nestedFresnelIntegral n (-R) R : ℂ) := by
  refine integral_fourier_coeff_of_hasSum
    (f := fun z ↦ Complex.cornuSphereZ z (-R) R)
    (a := fun k : ℕ ↦ (-1 : ℂ) ^ k * (nestedFresnelIntegral k (-R) R : ℂ)) ?_ ?_ n
  · refine Summable.of_norm_bounded
        (g := fun k : ℕ ↦ ((|R - (-R)| ^ 2) ^ k) / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun k ↦ ?_
    rw [norm_norm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    refine (abs_nestedFresnelIntegral_le k (-R) R).trans ?_
    have hfac : (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    rw [← pow_mul, show 2 * k = k * 2 by omega] at *
    gcongr
  · intro z _
    refine (Complex.hasSum_cornuSphereZ z (-R) R).congr_fun fun k ↦ ?_
    rw [show -z = (-1 : ℂ) * z by ring, mul_pow]; ring

private lemma fourier_coeff_limit {n : ℕ} (hn : 1 ≤ n) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
          (2 * Complex.exp (-((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / 4)) - 1)) =
      (-1 : ℂ) ^ n * ((2 * (Real.pi / 4) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
  let c : ℕ → ℂ := fun k ↦
    if k = 0 then 1 else (-1 : ℂ) ^ k * ((2 * (Real.pi / 4) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
  have hcn : c n = (-1 : ℂ) ^ n * ((2 * (Real.pi / 4) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    dsimp only [c]; simp [show n ≠ 0 by omega]
  rw [← hcn]
  refine integral_fourier_coeff_of_hasSum
    (f := fun z ↦ 2 * Complex.exp (-((Real.pi : ℂ) * z / 4)) - 1) (a := c) ?_ ?_ n
  · have hdom : Summable fun k : ℕ ↦ 2 * ((Real.pi / 4) ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (Real.pi / 4)).mul_left 2
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦
        if k = 0 then 1 else 2 * ((Real.pi / 4) ^ k / (k.factorial : ℝ))) ?_ fun k ↦ ?_
    · refine ((hasSum_ite_eq 0 (1 : ℝ)).summable.add hdom).of_nonneg_of_le
        (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
      split_ifs <;> linarith [show 0 ≤ 2 * ((Real.pi / 4) ^ k / (k.factorial : ℝ)) by positivity]
    · dsimp only [c]
      rw [norm_norm]
      split_ifs
      · simp
      · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_div_assoc]
  · intro z _
    have hexp : HasSum (fun k : ℕ ↦ (-((Real.pi : ℂ) * z / 4)) ^ k / (k.factorial : ℂ))
        (Complex.exp (-((Real.pi : ℂ) * z / 4))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-((Real.pi : ℂ) * z / 4))
    have htwo : HasSum (fun k : ℕ ↦
        (-1 : ℂ) ^ k * ((2 * (Real.pi / 4) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
        (2 * Complex.exp (-((Real.pi : ℂ) * z / 4))) := by
      refine (hexp.mul_left 2).congr_fun fun k ↦ ?_
      have harg : -((Real.pi : ℂ) * z / 4) = (-1 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) * z := by
        push_cast; ring
      rw [harg, mul_pow, mul_pow]
      push_cast; ring
    have hcorr : HasSum (fun k : ℕ ↦ if k = 0 then (-1 : ℂ) else 0) (-1) := hasSum_ite_eq 0 (-1 : ℂ)
    have hsub := htwo.add hcorr
    rw [← sub_eq_add_neg] at hsub
    refine hsub.congr_fun fun k ↦ ?_
    dsimp only [c]
    by_cases hk : k = 0
    · subst hk; simp; ring
    · simp [hk]

/-- **Kholodenko--Silagadze multiple Fresnel integral evaluation (nested form)**: for every
integer $n \ge 1$,
$\lim_{R \to \infty} I_n(-R, R) = \frac{2}{n!}\left(\frac{\pi}{4}\right)^n$. -/
theorem tendsto_nestedFresnelIntegral_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun R : ℝ ↦ nestedFresnelIntegral n (-R) R) atTop
      (𝓝 (2 * (Real.pi / 4) ^ n / (n.factorial : ℝ))) := by
  have hunif := Complex.tendstoUniformlyOn_cornuSphereZ_symm
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hunif ε hε)
  refine ⟨R₀, fun R hR ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff_C : ‖(-1 : ℂ) ^ n * (nestedFresnelIntegral n (-R) R : ℂ) -
        (-1 : ℂ) ^ n * ((2 * (Real.pi / 4) ^ n / (n.factorial : ℝ) : ℝ) : ℂ)‖ =
      |nestedFresnelIntegral n (-R) R - 2 * (Real.pi / 4) ^ n / (n.factorial : ℝ)| := by
    rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← hdiff_C, ← fourier_coeff_cornuSphereZ R n, ← fourier_coeff_limit hn]
  have hcont_Z : Continuous fun θ : ℝ ↦
      Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
        Complex.cornuSphereZ (Complex.exp (Complex.I * (θ : ℂ))) (-R) R := by
    have hZ_cont : Continuous fun θ : ℝ ↦
        Complex.cornuSphereZ (Complex.exp (Complex.I * (θ : ℂ))) (-R) R := by
      have htsum : (fun θ : ℝ ↦ Complex.cornuSphereZ (Complex.exp (Complex.I * (θ : ℂ))) (-R) R) =
          fun θ : ℝ ↦ ∑' k : ℕ, (-Complex.exp (Complex.I * (θ : ℂ))) ^ k *
            (nestedFresnelIntegral k (-R) R : ℂ) := by
        ext θ; exact (Complex.hasSum_cornuSphereZ _ (-R) R).tsum_eq.symm
      rw [htsum]
      refine continuous_tsum (fun k ↦ by fun_prop)
        (u := fun k : ℕ ↦ (|R - (-R)| ^ 2) ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun k θ ↦ ?_
      rw [norm_mul, norm_pow, norm_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_nestedFresnelIntegral_le k (-R) R).trans ?_
      have hfac : (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      rw [← pow_mul, show 2 * k = k * 2 by omega] at *
      gcongr
    exact Continuous.mul (by fun_prop) hZ_cont
  have hcont_L : Continuous fun θ : ℝ ↦
      Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
        (2 * Complex.exp (-((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / 4)) - 1) := by
    fun_prop
  rw [← mul_sub, ← intervalIntegral.integral_sub (hcont_Z.intervalIntegrable _ _)
    (hcont_L.intervalIntegrable _ _), norm_mul, norm_div, norm_one, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hstrict : ∃ δ : ℝ, δ < ε ∧ ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ‖Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
          Complex.cornuSphereZ (Complex.exp (Complex.I * (θ : ℂ))) (-R) R -
        Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
          (2 * Complex.exp (-((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / 4)) - 1)‖ ≤
        δ := by
    have hcont_d : Continuous fun θ : ℝ ↦
        ‖Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
            Complex.cornuSphereZ (Complex.exp (Complex.I * (θ : ℂ))) (-R) R -
          Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
            (2 * Complex.exp (-((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / 4)) - 1)‖ :=
      (hcont_Z.sub hcont_L).norm
    obtain ⟨θ₀, _, hmax⟩ :=
      isCompact_uIcc.exists_isMaxOn ⟨0, Set.left_mem_uIcc⟩ hcont_d.continuousOn
    refine ⟨_, ?_, fun θ hθ ↦ hmax hθ⟩
    dsimp only
    rw [← mul_sub, norm_mul, show -(n : ℂ) * Complex.I * (θ₀ : ℂ) =
      ((-(n : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm, dist_comm]
    have hmem : Complex.exp (Complex.I * (θ₀ : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    exact hR₀ R hR _ hmem
  obtain ⟨δ, hδ_lt, hδ_le⟩ := hstrict
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (C := δ) fun θ hθ ↦ hδ_le θ (Set.uIoc_subset_uIcc hθ)
  rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hint_le
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc
    1 / (2 * Real.pi) *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
              Complex.cornuSphereZ (Complex.exp (Complex.I * (θ : ℂ))) (-R) R -
            Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) *
              (2 * Complex.exp (-((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / 4)) - 1))‖
        ≤ 1 / (2 * Real.pi) * (δ * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = δ := by field_simp [hpi_pos.ne']
    _ < ε := hδ_lt

/-- **Kholodenko--Silagadze multiple Fresnel integral evaluation ($2n$-dimensional box form)**:
for every integer $n \ge 1$,
$\lim_{R \to \infty} \int_{[-R, R]^{2n}} \mathbf{1}_{s_1 > \dots > s_{2n}}(s)
\prod_{k=1}^n \cos(s_{2k-1}^2 - s_{2k}^2)\,ds = \frac{2}{n!}\left(\frac{\pi}{4}\right)^n$. -/
theorem tendsto_boxIntegral_multipleFresnel_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun R : ℝ ↦
        ∫ s in Set.univ.pi (fun _ : Fin (2 * n) ↦ Icc (-R) R),
          sinistralStepWeight s * multipleFresnelIntegrand n s)
      atTop (𝓝 (2 * (Real.pi / 4) ^ n / (n.factorial : ℝ))) := by
  refine (tendsto_nestedFresnelIntegral_atTop hn).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (multipleFresnelBoxIntegral_eq_nestedFresnelIntegral n (by linarith)).symm

/-- Non-vacuity witness at $n = 1$: $\lim_{R \to \infty} I_1(-R, R) = \frac{\pi}{2}$. -/
theorem tendsto_nestedFresnelIntegral_one_atTop :
    Tendsto (fun R : ℝ ↦ nestedFresnelIntegral 1 (-R) R) atTop (𝓝 (Real.pi / 2)) := by
  have h := tendsto_nestedFresnelIntegral_atTop (n := 1) le_rfl
  rwa [show 2 * (Real.pi / 4) ^ 1 / ((1 : ℕ).factorial : ℝ) = Real.pi / 2 by
    norm_num [Nat.factorial]; ring] at h

/-- Non-vacuity witness at $n = 2$: $\lim_{R \to \infty} I_2(-R, R) = \frac{\pi^2}{16}$. -/
theorem tendsto_nestedFresnelIntegral_two_atTop :
    Tendsto (fun R : ℝ ↦ nestedFresnelIntegral 2 (-R) R) atTop (𝓝 (Real.pi ^ 2 / 16)) := by
  have h := tendsto_nestedFresnelIntegral_atTop (n := 2) (by norm_num)
  rwa [show 2 * (Real.pi / 4) ^ 2 / ((2 : ℕ).factorial : ℝ) = Real.pi ^ 2 / 16 by
    norm_num [Nat.factorial]; ring] at h

/-- Non-vacuity witness at $n = 3$: $\lim_{R \to \infty} I_3(-R, R) = \frac{\pi^3}{192}$. -/
theorem tendsto_nestedFresnelIntegral_three_atTop :
    Tendsto (fun R : ℝ ↦ nestedFresnelIntegral 3 (-R) R) atTop (𝓝 (Real.pi ^ 3 / 192)) := by
  have h := tendsto_nestedFresnelIntegral_atTop (n := 3) (by norm_num)
  rwa [show 2 * (Real.pi / 4) ^ 3 / ((3 : ℕ).factorial : ℝ) = Real.pi ^ 3 / 192 by
    norm_num [Nat.factorial]; ring] at h

end Real
