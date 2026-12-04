/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.EntireOperators.SeriesEval

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Convolution Operators on `H(ℂ)` and the Godefroy–Shapiro Characterization

This module develops Wave 3 of the theory of continuous linear operators on the Fréchet algebra
$H(\mathbb{C}) = \mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$ of
entire functions endowed with the compact-open topology:

1. **Algebraic closure of one-variable exponential-type functions**:
   `Complex.isExponentialType1_zero`, `Complex.isExponentialType1_const`,
   `Complex.isExponentialType1_add`, `Complex.isExponentialType1_neg`,
   `Complex.isExponentialType1_sub`, `Complex.isExponentialType1_smul`,
   `Complex.isExponentialType1_mul`, `Complex.isExponentialType1_comp_const_mul`,
   `Complex.isExponentialType1_ofPoly`, and `Complex.isExponentialType1_exp`.
2. **Density of the exponential span**:
   `TauCeti.HolomorphicFunctions.dense_span_expFun`, proved by approximating $z^n$ via powers of
   difference quotients $(e^{u z} - 1)/u$ and invoking polynomial density.
3. **Convolution operators `convOp` of exponential-type symbols**:
   construction of `convOp φ hφ : H(ℂ) →L[ℂ] H(ℂ)` via Cauchy sphere estimates and
   `Complex.HasFiniteDerivTypeNorm1`, series evaluation `hasSeriesOpEval_convOp`, full algebraic
   and polynomial API, `convOp_expFun`, `convOp_eq_iff`, `convOp_commutesWithTranslations`,
   `compAffineOp_comp_convOp`, and non-commutativity characterizations.
4. **Baire–Steinhaus uniform boundedness and Godefroy–Shapiro characterization**:
   `exists_closedBall_bound_of_tendsto_clm` via `baireSpace_entire` and
   `nonempty_interior_of_iUnion_of_closed`, exponential-type necessity for power-series evaluation
   at `derivOp`, the Godefroy–Shapiro theorem under standard Lean axioms, and concrete witnesses.

## Main declarations

* `Complex.isExponentialType1_zero`, `Complex.isExponentialType1_const`,
  `Complex.isExponentialType1_add`, `Complex.isExponentialType1_neg`,
  `Complex.isExponentialType1_sub`, `Complex.isExponentialType1_smul`,
  `Complex.isExponentialType1_mul`, `Complex.isExponentialType1_comp_const_mul`,
  `Complex.isExponentialType1_ofPoly`, `Complex.isExponentialType1_exp`:
  closure properties of `Complex.IsExponentialType1`.
* `TauCeti.HolomorphicFunctions.dense_span_expFun`:
  compact-open density of the linear span of `{expFun a | a : ℂ}` in $H(\mathbb{C})$.
* `TauCeti.HolomorphicFunctions.convOp`, `TauCeti.HolomorphicFunctions.hasSeriesOpEval_convOp`,
  `TauCeti.HolomorphicFunctions.convOp_mul`, `TauCeti.HolomorphicFunctions.convOp_expFun`,
  `TauCeti.HolomorphicFunctions.convOp_eq_iff`,
  `TauCeti.HolomorphicFunctions.convOp_commutesWithTranslations`,
  `TauCeti.HolomorphicFunctions.compAffineOp_comp_convOp`,
  `TauCeti.HolomorphicFunctions.commutesWithTranslations_compAffineOp_comp_convOp_iff`:
  continuous convolution operators on $H(\mathbb{C})$ and their algebraic/affine calculus.
* `TauCeti.HolomorphicFunctions.exists_closedBall_bound_of_tendsto_clm`,
  `TauCeti.HolomorphicFunctions.hasFiniteDerivTypeNorm1_of_hasSeriesOpEval_derivOp`,
  `TauCeti.HolomorphicFunctions.isExponentialType1_of_hasSeriesOpEval_derivOp`,
  `TauCeti.HolomorphicFunctions.exists_convOp_eq_of_commutesWithTranslations`,
  `TauCeti.HolomorphicFunctions.commutesWithTranslations_iff_exists_convOp`:
  Baire–Steinhaus uniform boundedness on $H(\mathbb{C})$ and the Godefroy–Shapiro characterization.
* `TauCeti.HolomorphicFunctions.exists_convOp_commutesWithTranslations_non_poly`,
  `TauCeti.HolomorphicFunctions.exists_not_commutesWithTranslations_affineConvOp`:
  concrete non-polynomial and non-translation-commuting witness theorems under standard Lean axioms.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Section 1: Closure of `Complex.IsExponentialType1` -/

section ExponentialTypeClosure

/-- The zero function has exponential type `1`. -/
theorem isExponentialType1_zero : IsExponentialType1 (0 : ℂ → ℂ) := by
  refine (isExponentialType1_def (0 : ℂ → ℂ)).mpr
    ⟨differentiable_const 0, 1, zero_lt_one, 1, zero_lt_one, fun z ↦ ?_⟩
  simp only [Pi.zero_apply, norm_zero, one_mul]
  exact (Real.exp_pos ‖z‖).le

/-- Every constant complex function has exponential type `1`. -/
theorem isExponentialType1_const (c : ℂ) : IsExponentialType1 (fun _ ↦ c) := by
  refine (isExponentialType1_def (fun _ ↦ c)).mpr
    ⟨differentiable_const c, ‖c‖ + 1, by positivity, 1, zero_lt_one, fun z ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (1 * ‖z‖) := Real.one_le_exp (by positivity)
  exact (by linarith : ‖c‖ ≤ ‖c‖ + 1).trans (le_mul_of_one_le_right (by positivity) hexp)

/-- Sums of functions of exponential type `1` have exponential type `1`. -/
theorem isExponentialType1_add {f g : ℂ → ℂ} (hf : IsExponentialType1 f)
    (hg : IsExponentialType1 g) : IsExponentialType1 (f + g) := by
  obtain ⟨hdf, C₁, hC₁, a₁, ha₁, hbf⟩ := (isExponentialType1_def f).mp hf
  obtain ⟨hdg, C₂, hC₂, a₂, ha₂, hbg⟩ := (isExponentialType1_def g).mp hg
  refine (isExponentialType1_def (f + g)).mpr
    ⟨hdf.add hdg, C₁ + C₂, add_pos hC₁ hC₂, max a₁ a₂, lt_max_of_lt_left ha₁, fun z ↦ ?_⟩
  have h1 : a₁ * ‖z‖ ≤ max a₁ a₂ * ‖z‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
  have h2 : a₂ * ‖z‖ ≤ max a₁ a₂ * ‖z‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)
  calc ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C₁ * Real.exp (a₁ * ‖z‖) + C₂ * Real.exp (a₂ * ‖z‖) := add_le_add (hbf z) (hbg z)
    _ ≤ C₁ * Real.exp (max a₁ a₂ * ‖z‖) + C₂ * Real.exp (max a₁ a₂ * ‖z‖) := by gcongr
    _ = (C₁ + C₂) * Real.exp (max a₁ a₂ * ‖z‖) := by ring

/-- Negations of functions of exponential type `1` have exponential type `1`. -/
theorem isExponentialType1_neg {f : ℂ → ℂ} (hf : IsExponentialType1 f) :
    IsExponentialType1 (-f) := by
  obtain ⟨hd, C, hC, a, ha, hb⟩ := (isExponentialType1_def f).mp hf
  refine (isExponentialType1_def (-f)).mpr ⟨hd.neg, C, hC, a, ha, fun z ↦ ?_⟩
  simpa only [Pi.neg_apply, norm_neg] using hb z

/-- Differences of functions of exponential type `1` have exponential type `1`. -/
theorem isExponentialType1_sub {f g : ℂ → ℂ} (hf : IsExponentialType1 f)
    (hg : IsExponentialType1 g) : IsExponentialType1 (f - g) := by
  rw [sub_eq_add_neg]; exact isExponentialType1_add hf (isExponentialType1_neg hg)

/-- Complex scalar multiples of functions of exponential type `1` have exponential type `1`. -/
theorem isExponentialType1_smul (c : ℂ) {f : ℂ → ℂ} (hf : IsExponentialType1 f) :
    IsExponentialType1 (c • f) := by
  obtain ⟨hd, C, hC, a, ha, hb⟩ := (isExponentialType1_def f).mp hf
  refine (isExponentialType1_def (c • f)).mpr
    ⟨hd.const_smul c, ‖c‖ * C + 1, by positivity, a, ha, fun z ↦ ?_⟩
  calc ‖(c • f) z‖ = ‖c‖ * ‖f z‖ := by simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ‖c‖ * (C * Real.exp (a * ‖z‖)) := mul_le_mul_of_nonneg_left (hb z) (norm_nonneg c)
    _ = (‖c‖ * C) * Real.exp (a * ‖z‖) := by ring
    _ ≤ (‖c‖ * C + 1) * Real.exp (a * ‖z‖) := by gcongr; linarith

/-- Products of functions of exponential type `1` have exponential type `1`. -/
theorem isExponentialType1_mul {f g : ℂ → ℂ} (hf : IsExponentialType1 f)
    (hg : IsExponentialType1 g) : IsExponentialType1 (f * g) := by
  obtain ⟨hdf, C₁, hC₁, a₁, ha₁, hbf⟩ := (isExponentialType1_def f).mp hf
  obtain ⟨hdg, C₂, hC₂, a₂, ha₂, hbg⟩ := (isExponentialType1_def g).mp hg
  refine (isExponentialType1_def (f * g)).mpr
    ⟨hdf.mul hdg, C₁ * C₂, mul_pos hC₁ hC₂, a₁ + a₂, add_pos ha₁ ha₂, fun z ↦ ?_⟩
  calc ‖(f * g) z‖ = ‖f z‖ * ‖g z‖ := norm_mul (f z) (g z)
    _ ≤ (C₁ * Real.exp (a₁ * ‖z‖)) * (C₂ * Real.exp (a₂ * ‖z‖)) :=
      mul_le_mul (hbf z) (hbg z) (norm_nonneg _) (by positivity)
    _ = (C₁ * C₂) * Real.exp ((a₁ + a₂) * ‖z‖) := by rw [add_mul, Real.exp_add]; ring

/-- Rescaling the argument of a function of exponential type `1` preserves exponential type `1`. -/
theorem isExponentialType1_comp_const_mul {f : ℂ → ℂ} (hf : IsExponentialType1 f) (c : ℂ) :
    IsExponentialType1 (fun z ↦ f (c * z)) := by
  obtain ⟨hd, C, hC, a, ha, hb⟩ := (isExponentialType1_def f).mp hf
  refine (isExponentialType1_def (fun z ↦ f (c * z))).mpr
    ⟨hd.comp ((differentiable_const c).mul differentiable_id), C, hC, a * (‖c‖ + 1),
      by positivity, fun z ↦ ?_⟩
  have hle : a * ‖c * z‖ ≤ a * (‖c‖ + 1) * ‖z‖ := by
    rw [norm_mul]
    have hmul : ‖c‖ * ‖z‖ ≤ (‖c‖ + 1) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
    exact (mul_le_mul_of_nonneg_left hmul ha.le).trans_eq (by ring)
  exact (hb (c * z)).trans (by gcongr)

private lemma isExponentialType1_id : IsExponentialType1 (fun z : ℂ ↦ z) := by
  refine (isExponentialType1_def (fun z : ℂ ↦ z)).mpr
    ⟨differentiable_id, 1, zero_lt_one, 1, zero_lt_one, fun z ↦ ?_⟩
  rw [one_mul, one_mul]; linarith [Real.add_one_le_exp ‖z‖]

private lemma isExponentialType1_pow (n : ℕ) : IsExponentialType1 (fun z : ℂ ↦ z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isExponentialType1_const 1
  | succ n ih =>
    rw [show (fun z : ℂ ↦ z ^ (n + 1)) = (fun z : ℂ ↦ z) * fun z ↦ z ^ n from
      funext fun z ↦ pow_succ' z n]
    exact isExponentialType1_mul isExponentialType1_id ih

/-- Every complex polynomial has exponential type `1`. -/
theorem isExponentialType1_ofPoly (p : Polynomial ℂ) : IsExponentialType1 (fun z ↦ p.eval z) := by
  have hsum : ∀ N : ℕ, IsExponentialType1
      (fun z : ℂ ↦ ∑ k ∈ Finset.range N, p.coeff k * z ^ k) := fun N ↦ by
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using isExponentialType1_const 0
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact isExponentialType1_add ih
        (isExponentialType1_smul (p.coeff N) (isExponentialType1_pow N))
  rw [show (fun z : ℂ ↦ p.eval z) =
    fun z : ℂ ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k from
      funext fun z ↦ p.eval_eq_sum_range z]
  exact hsum (p.natDegree + 1)

/-- Every exponential function `z ↦ Complex.exp (a * z)` has exponential type `1`. -/
theorem isExponentialType1_exp (a : ℂ) : IsExponentialType1 (fun z ↦ Complex.exp (a * z)) := by
  refine (isExponentialType1_def (fun z ↦ Complex.exp (a * z))).mpr
    ⟨((differentiable_const a).mul differentiable_id).cexp, 1, zero_lt_one, ‖a‖ + 1,
      by positivity, fun z ↦ ?_⟩
  rw [one_mul, Complex.norm_exp, Real.exp_le_exp]
  calc (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm (a * z)
    _ = ‖a‖ * ‖z‖ := norm_mul a z
    _ ≤ (‖a‖ + 1) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)

end ExponentialTypeClosure

end Complex

namespace TauCeti.HolomorphicFunctions

/-! ### Section 1: Exponential-Type Extension Lemmas and Exponential Span Density -/

section ExponentialHelpersAndDensity

/-- `extend (0 : H(ℂ))` has exponential type `1`. -/
theorem isExponentialType1_extend_zero :
    Complex.IsExponentialType1 (extend (0 : holomorphicFunctions (⊤ : Opens ℂ))) := by
  rw [show extend (0 : holomorphicFunctions (⊤ : Opens ℂ)) = (0 : ℂ → ℂ) from funext extend_zero]
  exact Complex.isExponentialType1_zero

/-- `extend (1 : H(ℂ))` has exponential type `1`. -/
theorem isExponentialType1_extend_one :
    Complex.IsExponentialType1 (extend (1 : holomorphicFunctions (⊤ : Opens ℂ))) := by
  rw [show extend (1 : holomorphicFunctions (⊤ : Opens ℂ)) = fun _ ↦ (1 : ℂ) from
    funext extend_one]
  exact Complex.isExponentialType1_const 1

/-- `extend (algebraMap ℂ H(ℂ) c)` has exponential type `1`. -/
theorem isExponentialType1_extend_algebraMap (c : ℂ) :
    Complex.IsExponentialType1
      (extend (algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c)) := by
  rw [show extend (algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c) = fun _ ↦ c from
    funext (extend_algebraMap c)]
  exact Complex.isExponentialType1_const c

/-- Exponential type `1` is preserved under addition on `H(ℂ)`. -/
theorem isExponentialType1_extend_add {φ₁ φ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : Complex.IsExponentialType1 (extend φ₁))
    (h₂ : Complex.IsExponentialType1 (extend φ₂)) :
    Complex.IsExponentialType1 (extend (φ₁ + φ₂)) := by
  rw [show extend (φ₁ + φ₂) = extend φ₁ + extend φ₂ from funext (extend_add φ₁ φ₂)]
  exact Complex.isExponentialType1_add h₁ h₂

/-- Exponential type `1` is preserved under negation on `H(ℂ)`. -/
theorem isExponentialType1_extend_neg {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : Complex.IsExponentialType1 (extend φ)) :
    Complex.IsExponentialType1 (extend (-φ)) := by
  rw [show extend (-φ) = -extend φ from funext (extend_neg φ)]
  exact Complex.isExponentialType1_neg h

/-- Exponential type `1` is preserved under subtraction on `H(ℂ)`. -/
theorem isExponentialType1_extend_sub {φ₁ φ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : Complex.IsExponentialType1 (extend φ₁))
    (h₂ : Complex.IsExponentialType1 (extend φ₂)) :
    Complex.IsExponentialType1 (extend (φ₁ - φ₂)) := by
  rw [show extend (φ₁ - φ₂) = extend φ₁ - extend φ₂ from funext (extend_sub φ₁ φ₂)]
  exact Complex.isExponentialType1_sub h₁ h₂

/-- Exponential type `1` is preserved under scalar multiplication on `H(ℂ)`. -/
theorem isExponentialType1_extend_smul (c : ℂ) {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : Complex.IsExponentialType1 (extend φ)) :
    Complex.IsExponentialType1 (extend (c • φ)) := by
  rw [show extend (c • φ) = c • extend φ from funext (extend_smul c φ)]
  exact Complex.isExponentialType1_smul c h

/-- Exponential type `1` is preserved under multiplication on `H(ℂ)`. -/
theorem isExponentialType1_extend_mul {φ₁ φ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : Complex.IsExponentialType1 (extend φ₁))
    (h₂ : Complex.IsExponentialType1 (extend φ₂)) :
    Complex.IsExponentialType1 (extend (φ₁ * φ₂)) := by
  rw [show extend (φ₁ * φ₂) = extend φ₁ * extend φ₂ from funext (extend_mul φ₁ φ₂)]
  exact Complex.isExponentialType1_mul h₁ h₂

/-- Exponential type `1` is preserved under affine composition `compAffineOp lam b` on `H(ℂ)`. -/
theorem isExponentialType1_extend_compAffineOp (lam b : ℂ)
    {φ : holomorphicFunctions (⊤ : Opens ℂ)} (hφ : Complex.IsExponentialType1 (extend φ)) :
    Complex.IsExponentialType1 (extend (compAffineOp lam b φ)) := by
  obtain ⟨_, C, hC, a, ha, hb⟩ := (Complex.isExponentialType1_def (extend φ)).mp hφ
  refine (Complex.isExponentialType1_def (extend (compAffineOp lam b φ))).mpr
    ⟨differentiable_extend _, C * Real.exp (a * ‖b‖), by positivity, a * (‖lam‖ + 1),
      by positivity, fun z ↦ ?_⟩
  rw [extend_compAffineOp]
  have hnorm : ‖lam * z + b‖ ≤ (‖lam‖ + 1) * ‖z‖ + ‖b‖ := by
    calc ‖lam * z + b‖ ≤ ‖lam * z‖ + ‖b‖ := norm_add_le _ _
      _ = ‖lam‖ * ‖z‖ + ‖b‖ := by rw [norm_mul]
      _ ≤ (‖lam‖ + 1) * ‖z‖ + ‖b‖ := by gcongr; linarith
  calc ‖extend φ (lam * z + b)‖ ≤ C * Real.exp (a * ‖lam * z + b‖) := hb (lam * z + b)
    _ ≤ C * Real.exp (a * ((‖lam‖ + 1) * ‖z‖ + ‖b‖)) := by gcongr
    _ = C * Real.exp (a * ‖b‖) * Real.exp (a * (‖lam‖ + 1) * ‖z‖) := by
      rw [show a * ((‖lam‖ + 1) * ‖z‖ + ‖b‖) = a * ‖b‖ + a * (‖lam‖ + 1) * ‖z‖ by ring,
        Real.exp_add, ← mul_assoc]

/-- Every embedded polynomial `ofPoly p` has exponential type `1`. -/
theorem isExponentialType1_extend_ofPoly (p : Polynomial ℂ) :
    Complex.IsExponentialType1 (extend (ofPoly p)) := by
  rw [show extend (ofPoly p) = fun z ↦ p.eval z from funext (extend_ofPoly p)]
  exact Complex.isExponentialType1_ofPoly p

/-- Every exponential function `expFun a` has exponential type `1`. -/
theorem isExponentialType1_extend_expFun (a : ℂ) :
    Complex.IsExponentialType1 (extend (expFun a)) := by
  rw [show extend (expFun a) = fun z ↦ Complex.exp (a * z) from funext (extend_expFun a)]
  exact Complex.isExponentialType1_exp a

/-- Product rule for exponential functions in `H(ℂ)`: `expFun a * expFun b = expFun (a + b)`. -/
theorem expFun_mul (a b : ℂ) : expFun a * expFun b = expFun (a + b) := by
  ext z; simp only [extend_mul, extend_expFun, ← Complex.exp_add]; congr 1; ring

/-- Power rule for exponential functions in `H(ℂ)`: `(expFun a) ^ n = expFun ((n : ℂ) * a)`. -/
theorem expFun_pow (a : ℂ) (n : ℕ) : (expFun a) ^ n = expFun ((n : ℂ) * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, expFun_mul]; congr 1; push_cast; ring

private lemma span_expFun_mul_mem {x y : holomorphicFunctions (⊤ : Opens ℂ)}
    (hx : x ∈ Submodule.span ℂ (Set.range expFun))
    (hy : y ∈ Submodule.span ℂ (Set.range expFun)) :
    x * y ∈ Submodule.span ℂ (Set.range expFun) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv => obtain ⟨b, rfl⟩ := hv; rw [expFun_mul]; exact Submodule.subset_span ⟨a + b, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

private lemma span_expFun_pow_mem {x : holomorphicFunctions (⊤ : Opens ℂ)}
    (hx : x ∈ Submodule.span ℂ (Set.range expFun)) (n : ℕ) :
    x ^ n ∈ Submodule.span ℂ (Set.range expFun) := by
  induction n with
  | zero => rw [pow_zero, ← expFun_zero]; exact Submodule.subset_span ⟨0, rfl⟩
  | succ n ih => rw [pow_succ]; exact span_expFun_mul_mem ih hx

private lemma tendsto_inv_smul_expFun_sub_one :
    Tendsto (fun u : ℂ ↦ u⁻¹ • (expFun u - 1)) (𝓝[≠] 0) (𝓝 (ofPoly Polynomial.X)) := by
  rw [tendsto_entire_iff_forall_closedBall]; intro R hR
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let δ : ℝ := min (1 / (R + 1)) (ε / (3 / 4 * R ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨{0}ᶜ ∩ Metric.ball (0 : ℂ) δ,
    inter_mem_nhdsWithin ({0}ᶜ) (Metric.ball_mem_nhds (0 : ℂ) hδ), fun u hu z hz ↦ ?_⟩
  have hu0 : u ≠ 0 := hu.1
  have huδ : ‖u‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hu.2
  have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have huR : ‖u‖ * R ≤ 1 := by
    have hu1 : ‖u‖ < 1 / (R + 1) := huδ.trans_le (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right hu1.le hR).trans
      (by rw [one_div_mul_eq_div]; exact (div_le_one (by linarith)).mpr (by linarith))
  have hux1 : ‖u * z‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hzR (norm_nonneg u)).trans huR
  have hbd := Complex.exp_bound hux1 (n := 2) (by decide)
  have hsum2 : ∑ m ∈ Finset.range 2, (u * z) ^ m / (m.factorial : ℂ) = 1 + u * z := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  have hcoef : (((Nat.succ 2 : ℕ) : ℝ) * (((Nat.factorial 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))⁻¹) =
      3 / 4 := by norm_num
  rw [hsum2, hcoef] at hbd
  have hext : extend (ofPoly Polynomial.X) z - extend (u⁻¹ • (expFun u - 1)) z =
      -(u⁻¹ * (Complex.exp (u * z) - (1 + u * z))) := by
    simp only [extend_ofPoly, Polynomial.eval_X, extend_smul, extend_sub, extend_expFun, extend_one]
    field_simp; ring
  rw [dist_eq_norm, hext, norm_neg, norm_mul, norm_inv]
  have hu_pos : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have hu2 : ‖u‖ < ε / (3 / 4 * R ^ 2 + 1) := huδ.trans_le (min_le_right _ _)
  calc ‖u‖⁻¹ * ‖Complex.exp (u * z) - (1 + u * z)‖
      ≤ ‖u‖⁻¹ * (‖u * z‖ ^ 2 * (3 / 4)) := by gcongr
    _ = (3 / 4 : ℝ) * ‖z‖ ^ 2 * ‖u‖ := by rw [norm_mul]; field_simp
    _ ≤ (3 / 4 : ℝ) * R ^ 2 * ‖u‖ := by gcongr
    _ ≤ (3 / 4 * R ^ 2 + 1) * ‖u‖ := by gcongr; linarith
    _ < (3 / 4 * R ^ 2 + 1) * (ε / (3 / 4 * R ^ 2 + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **Density of the exponential span in $H(\mathbb{C})$**: the complex linear span of
`{expFun a | a : ℂ}` is dense in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` with respect to the
compact-open topology. -/
theorem dense_span_expFun :
    Dense (Submodule.span ℂ (Set.range expFun) : Set (holomorphicFunctions (⊤ : Opens ℂ))) := by
  let S := Submodule.span ℂ (Set.range expFun)
  let u : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ) + 1)
  have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
    have hreal : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact hreal.congr fun n ↦ by
      simp only [u, Function.comp_def, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
        Complex.ofReal_natCast]
  let g : ℕ → holomorphicFunctions (⊤ : Opens ℂ) := fun n ↦ (u n)⁻¹ • (expFun (u n) - 1)
  have hg_mem : ∀ n : ℕ, g n ∈ S := fun n ↦
    Submodule.smul_mem S _ (Submodule.sub_mem S (Submodule.subset_span ⟨u n, rfl⟩)
      (by rw [← expFun_zero]; exact Submodule.subset_span ⟨0, rfl⟩))
  have : ContinuousAdd (holomorphicFunctions (⊤ : Opens ℂ)) :=
    (inferInstance : IsTopologicalRing
      (holomorphicFunctions (⊤ : Opens ℂ))).toIsTopologicalSemiring.toContinuousAdd
  have hpow_mem : ∀ k : ℕ, ofPoly (Polynomial.X ^ k) ∈ S.topologicalClosure := fun k ↦ by
    have : LocallyCompactSpace (⊤ : Opens ℂ) := (⊤ : Opens ℂ).isOpen.locallyCompactSpace
    have ht : Tendsto (fun n ↦ g n ^ k) atTop (𝓝 ((ofPoly Polynomial.X) ^ k)) :=
      (continuous_pow k).continuousAt.tendsto.comp (tendsto_inv_smul_expFun_sub_one.comp hu_tend)
    rw [← map_pow] at ht
    change ofPoly (Polynomial.X ^ k) ∈ (S.topologicalClosure : Set _)
    rw [S.topologicalClosure_coe]
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ span_expFun_pow_mem (hg_mem n) k)
  have hpoly_sub : (polySubalgebra : Set (holomorphicFunctions (⊤ : Opens ℂ))) ⊆
      closure (S : Set _) := by
    rintro f hf; obtain ⟨p, rfl⟩ := (mem_polySubalgebra_iff).mp hf
    rw [← S.topologicalClosure_coe]
    have hp : ofPoly p = ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k • ofPoly (Polynomial.X ^ k) := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      simp only [map_sum, map_mul, ofPoly_C, Algebra.smul_def]
    rw [hp]
    exact S.topologicalClosure.sum_mem fun k _ ↦ S.topologicalClosure.smul_mem _ (hpow_mem k)
  rw [Dense]; intro f
  have hcl := closure_minimal hpoly_sub isClosed_closure
  rw [dense_polySubalgebra.closure_eq] at hcl
  exact hcl (mem_univ f)

private lemma clm_eq_of_eqOn_expFun
    {S T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (h : ∀ a : ℂ, S (expFun a) = T (expFun a)) : S = T := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hEq : Set.EqOn S T (Submodule.span ℂ (Set.range expFun) : Set _) := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem u hu => obtain ⟨a, rfl⟩ := hu; exact h a
    | zero => simp only [map_zero]
    | add u v _ _ ih1 ih2 => simp only [map_add, ih1, ih2]
    | smul c u _ ih => simp only [map_smul, ih]
  exact congrFun (Continuous.ext_on dense_span_expFun S.continuous T.continuous hEq) f

end ExponentialHelpersAndDensity

/-! ### Section 2: Convolution Operators on `H(ℂ)` -/

section ConvolutionOperator

private lemma cauchy_convTerm_norm_le {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    {s : ℝ} (hs : 0 < s) (hfin : Complex.HasFiniteDerivTypeNorm1 s (extend φ))
    {R M : ℝ} (hR : 0 ≤ R) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (hf : ∀ w ∈ Metric.closedBall (0 : ℂ) (R + 2 * s), ‖extend f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) (k : ℕ) :
    ‖taylorCoeff φ k * iteratedDeriv k (extend f) z‖ ≤
      Complex.derivTypeNorm1 s (extend φ) * (1 / 2 : ℝ) ^ k * M := by
  have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hsph : ∀ w ∈ Metric.sphere z (2 * s), ‖extend f w‖ ≤ M := fun w hw ↦ by
    have hwz : ‖w - z‖ = 2 * s := by simpa only [Metric.mem_sphere, dist_eq_norm] using hw
    refine hf w (by rw [Metric.mem_closedBall, dist_zero_right]; calc
      ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 2 * s + R := by linarith
      _ = R + 2 * s := add_comm _ _)
  have hderiv : ‖iteratedDeriv k (extend f) z‖ ≤ (k.factorial : ℝ) * M / (2 * s) ^ k :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity)
      (differentiable_extend f).diffContOnCl hsph
  have hcoeff : ‖taylorCoeff φ k‖ ≤
      (k.factorial : ℝ)⁻¹ * (Complex.derivTypeNorm1 s (extend φ) * s ^ k) := by
    rw [taylorCoeff_def, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (Complex.norm_iteratedDeriv_zero_le hs hfin k) (by positivity)
  have hA0 : 0 ≤ Complex.derivTypeNorm1 s (extend φ) := by
    rw [Complex.derivTypeNorm1_def]
    exact Real.iSup_nonneg fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hs.le n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hf 0 (by simpa only [Metric.mem_closedBall, dist_self] using by linarith))
  have hfac0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hs0 : s ≠ 0 := hs.ne'
  rw [norm_mul]
  calc ‖taylorCoeff φ k‖ * ‖iteratedDeriv k (extend f) z‖
      ≤ ((k.factorial : ℝ)⁻¹ * (Complex.derivTypeNorm1 s (extend φ) * s ^ k)) *
          ((k.factorial : ℝ) * M / (2 * s) ^ k) :=
        mul_le_mul hcoeff hderiv (norm_nonneg _) (by positivity)
    _ = Complex.derivTypeNorm1 s (extend φ) * (1 / 2 : ℝ) ^ k * M := by
        rw [mul_pow, one_div, inv_pow]; field_simp

private lemma summable_convBound (A M : ℝ) : Summable (fun k : ℕ ↦ A * (1 / 2 : ℝ) ^ k * M) := by
  have hg : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa only [mul_assoc, mul_comm M] using (hg.mul_left (A * M)).congr fun k ↦ by ring

private lemma tsum_convBound (A M : ℝ) : ∑' k : ℕ, A * (1 / 2 : ℝ) ^ k * M = (2 * A) * M := by
  rw [show (fun k : ℕ ↦ A * (1 / 2 : ℝ) ^ k * M) = fun k : ℕ ↦ (A * M) * (1 / 2 : ℝ) ^ k from
      funext fun k ↦ by ring,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num; ring

private lemma convSeries_tendstoUniformlyOn {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hφ : Complex.IsExponentialType1 (extend φ)) (f : holomorphicFunctions (⊤ : Opens ℂ))
    {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, taylorCoeff φ k * iteratedDeriv k (extend f) z)
      (fun z ↦ ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z)
      atTop (Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨s, hs, hfin⟩ :=
    (Complex.isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 (extend φ)).mp hφ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (R + 2 * s)).exists_bound_of_continuousOn
    (differentiable_extend f).continuous.continuousOn
  exact tendstoUniformlyOn_tsum_nat (summable_convBound (Complex.derivTypeNorm1 s (extend φ)) M)
    fun k z hz ↦ cauchy_convTerm_norm_le hs hfin hR f hM hz k

private lemma convSeries_summable {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hφ : Complex.IsExponentialType1 (extend φ)) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : ℂ) :
    Summable (fun k : ℕ ↦ taylorCoeff φ k * iteratedDeriv k (extend f) z) := by
  obtain ⟨s, hs, hfin⟩ :=
    (Complex.isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 (extend φ)).mp hφ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (‖z‖ + 2 * s)).exists_bound_of_continuousOn
    (differentiable_extend f).continuous.continuousOn
  exact Summable.of_norm_bounded (summable_convBound (Complex.derivTypeNorm1 s (extend φ)) M)
    fun k ↦ cauchy_convTerm_norm_le hs hfin (norm_nonneg z) f hM
      (by simp only [Metric.mem_closedBall, dist_zero_right, le_refl]) k

/-- The convolution series `z ↦ ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z` defines
an entire function whenever `φ` has exponential type `1`. -/
theorem differentiable_convSeries (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    Differentiable ℂ (fun z ↦ ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z) := by
  have hloc : TendstoLocallyUniformly
      (fun N z ↦ ∑ k ∈ Finset.range N, taylorCoeff φ k * iteratedDeriv k (extend f) z)
      (fun z ↦ ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK; obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact (convSeries_tendstoUniformlyOn hφ f (le_max_right R 0)).mono
      (hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))
  rw [← tendstoLocallyUniformlyOn_univ] at hloc
  have hdiff : ∀ᶠ N in (atTop : Filter ℕ), DifferentiableOn ℂ
      (fun z ↦ ∑ k ∈ Finset.range N, taylorCoeff φ k * iteratedDeriv k (extend f) z) univ :=
    Eventually.of_forall fun N ↦ (Differentiable.fun_sum fun k _ ↦
      (((differentiable_extend f).contDiff (n := ⊤)).differentiable_iteratedDeriv k
        (by simp)).const_mul _).differentiableOn
  exact differentiableOn_univ.mp (hloc.differentiableOn hdiff isOpen_univ)

/-- The continuous linear convolution operator `convOp φ hφ : H(ℂ) →L[ℂ] H(ℂ)` associated to an
entire symbol `φ` of exponential type `1`, acting via
`(convOp φ hφ f)(z) = ∑' k, taylorCoeff φ k * iteratedDeriv k (extend f) z`. -/
noncomputable def convOp (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
  let L : holomorphicFunctions (⊤ : Opens ℂ) →ₗ[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
    { toFun := fun f ↦
        ofEntire (fun z ↦ ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z)
          (differentiable_convSeries φ hφ f)
      map_add' := fun f g ↦ by
        ext z; simp only [extend_ofEntire, extend_add]
        have hfg : extend (f + g) = extend f + extend g := funext (extend_add f g)
        rw [show (fun k : ℕ ↦ taylorCoeff φ k * iteratedDeriv k (extend (f + g)) z) =
            fun k : ℕ ↦ taylorCoeff φ k * iteratedDeriv k (extend f) z +
              taylorCoeff φ k * iteratedDeriv k (extend g) z from funext fun k ↦ by
          rw [hfg, iteratedDeriv_add (differentiable_extend f).contDiff.contDiffAt
            (differentiable_extend g).contDiff.contDiffAt, mul_add]]
        exact (convSeries_summable hφ f z).tsum_add (convSeries_summable hφ g z)
      map_smul' := fun c f ↦ by
        ext z; simp only [extend_ofEntire, RingHom.id_apply, extend_smul]
        have hcf : extend (c • f) = c • extend f := funext (extend_smul c f)
        rw [show (fun k : ℕ ↦ taylorCoeff φ k * iteratedDeriv k (extend (c • f)) z) =
            fun k : ℕ ↦ c * (taylorCoeff φ k * iteratedDeriv k (extend f) z) from funext fun k ↦ by
          rw [hcf, iteratedDeriv_const_smul_field, smul_eq_mul]; ring, tsum_mul_left] }
  { toLinearMap := L
    cont := by
      refine continuous_linearMap_of_closedBall_bound L fun R hR ↦ ?_
      obtain ⟨s, hs, hfin⟩ :=
        (Complex.isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 (extend φ)).mp hφ
      have hA0 : 0 ≤ Complex.derivTypeNorm1 s (extend φ) := by
        rw [Complex.derivTypeNorm1_def]
        exact Real.iSup_nonneg fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hs.le n)
      refine ⟨R + 2 * s, by linarith, 2 * Complex.derivTypeNorm1 s (extend φ),
        by positivity, fun M f hf z hz ↦ ?_⟩
      have hterm : ∀ k : ℕ, ‖taylorCoeff φ k * iteratedDeriv k (extend f) z‖ ≤
          Complex.derivTypeNorm1 s (extend φ) * (1 / 2 : ℝ) ^ k * M :=
        cauchy_convTerm_norm_le hs hfin hR f hf hz
      have hsn : Summable (fun k : ℕ ↦ ‖taylorCoeff φ k * iteratedDeriv k (extend f) z‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
          (summable_convBound (Complex.derivTypeNorm1 s (extend φ)) M)
      calc
        ‖extend (L f) z‖ = ‖∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z‖ := by
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, extend_ofEntire]
        _ ≤ ∑' k : ℕ, ‖taylorCoeff φ k * iteratedDeriv k (extend f) z‖ :=
          norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' k : ℕ, Complex.derivTypeNorm1 s (extend φ) * (1 / 2 : ℝ) ^ k * M :=
          hsn.tsum_le_tsum hterm (summable_convBound (Complex.derivTypeNorm1 s (extend φ)) M)
        _ = 2 * Complex.derivTypeNorm1 s (extend φ) * M := tsum_convBound _ M }

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.convOp`. -/
theorem convOp_def (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    convOp φ hφ f =
      ofEntire (fun z ↦ ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z)
        (differentiable_convSeries φ hφ f) := rfl

/-- Pointwise evaluation of `convOp φ hφ f` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem convOp_apply (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : (⊤ : Opens ℂ)) :
    (convOp φ hφ f).val z = ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z := by
  rw [convOp_def, ofEntire_apply]

/-- Evaluating `extend` on `convOp φ hφ f`. -/
@[simp, grind =]
theorem extend_convOp (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : ℂ) :
    extend (convOp φ hφ f) z = ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z := by
  rw [convOp_def, extend_ofEntire]

/-- Every convolution operator `convOp φ hφ` evaluates the Taylor power series of `φ` at
`derivOp` in the compact-open topology. -/
theorem hasSeriesOpEval_convOp (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) : HasSeriesOpEval φ derivOp (convOp φ hφ) := by
  rw [hasSeriesOpEval_iff]; intro f; rw [tendsto_entire_iff_forall_closedBall]; intro R hR
  rw [show (fun N z ↦ extend (∑ k ∈ Finset.range N, taylorCoeff φ k • (derivOp ^ k) f) z) =
      fun N z ↦ ∑ k ∈ Finset.range N, taylorCoeff φ k * iteratedDeriv k (extend f) z from
        funext fun N ↦ funext fun z ↦ by simp only [extend_sum, extend_smul, extend_derivOp_pow],
    show extend (convOp φ hφ f) = fun z ↦ ∑' k : ℕ, taylorCoeff φ k * iteratedDeriv k (extend f) z
      from funext (extend_convOp φ hφ f)]
  exact convSeries_tendstoUniformlyOn hφ f hR

/-- The convolution operator associated to `0` is `0`. -/
@[simp]
theorem convOp_zero
    {h : Complex.IsExponentialType1 (extend (0 : holomorphicFunctions (⊤ : Opens ℂ)))} :
    convOp 0 h = 0 :=
  (hasSeriesOpEval_convOp 0 h).unique (hasSeriesOpEval_zero derivOp)

/-- The convolution operator associated to `1` is the identity operator. -/
@[simp]
theorem convOp_one
    {h : Complex.IsExponentialType1 (extend (1 : holomorphicFunctions (⊤ : Opens ℂ)))} :
    convOp 1 h = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) :=
  (hasSeriesOpEval_convOp 1 h).unique (hasSeriesOpEval_one derivOp)

/-- The convolution operator associated to a constant `algebraMap ℂ H(ℂ) c` is scalar
multiplication by `c`. -/
@[simp]
theorem convOp_algebraMap (c : ℂ)
    {h : Complex.IsExponentialType1
      (extend (algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c))} :
    convOp (algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c) h =
      c • ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  refine (hasSeriesOpEval_convOp _ h).unique ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact hasSeriesOpEval_smul c (hasSeriesOpEval_one derivOp)

/-- The convolution operator associated to `ofPoly Polynomial.X` is `derivOp`. -/
@[simp]
theorem convOp_ofPoly_X
    {h : Complex.IsExponentialType1 (extend (ofPoly Polynomial.X))} :
    convOp (ofPoly Polynomial.X) h = derivOp :=
  (hasSeriesOpEval_convOp (ofPoly Polynomial.X) h).unique (hasSeriesOpEval_ofPoly_X derivOp)

/-- The convolution operator associated to a polynomial `ofPoly p` is the finite differential
operator `∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • derivOp ^ k`. -/
theorem convOp_ofPoly (p : Polynomial ℂ)
    {h : Complex.IsExponentialType1 (extend (ofPoly p))} :
    convOp (ofPoly p) h = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • derivOp ^ k :=
  (hasSeriesOpEval_convOp (ofPoly p) h).unique (hasSeriesOpEval_ofPoly p derivOp)

private lemma hasSeriesOpEval_ofPoly_X_pow (n : ℕ)
    (G : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    HasSeriesOpEval (ofPoly (Polynomial.X ^ n)) G (G ^ n) := fun f ↦ by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with N hN
  rw [Finset.sum_eq_single n]
  · rw [taylorCoeff_ofPoly_X_pow]; simp
  · intro k _ hk; rw [taylorCoeff_ofPoly_X_pow]; simp [hk]
  · intro hnot; exact (hnot (Finset.mem_range.mpr hN)).elim

/-- The convolution operator associated to `ofPoly (Polynomial.X ^ n)` is `derivOp ^ n`. -/
theorem convOp_ofPoly_X_pow (n : ℕ)
    {h : Complex.IsExponentialType1 (extend (ofPoly (Polynomial.X ^ n)))} :
    convOp (ofPoly (Polynomial.X ^ n)) h = derivOp ^ n :=
  (hasSeriesOpEval_convOp (ofPoly (Polynomial.X ^ n)) h).unique
    (hasSeriesOpEval_ofPoly_X_pow n derivOp)

/-- Additivity of `convOp` with respect to its symbol. -/
theorem convOp_add {φ₁ φ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : Complex.IsExponentialType1 (extend φ₁))
    (h₂ : Complex.IsExponentialType1 (extend φ₂)) :
    convOp φ₁ h₁ + convOp φ₂ h₂ =
      convOp (φ₁ + φ₂) (isExponentialType1_extend_add h₁ h₂) :=
  (hasSeriesOpEval_add (hasSeriesOpEval_convOp φ₁ h₁) (hasSeriesOpEval_convOp φ₂ h₂)).unique
    (hasSeriesOpEval_convOp (φ₁ + φ₂) (isExponentialType1_extend_add h₁ h₂))

/-- Negation compatibility of `convOp` with respect to its symbol. -/
theorem convOp_neg {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : Complex.IsExponentialType1 (extend φ)) :
    -convOp φ h = convOp (-φ) (isExponentialType1_extend_neg h) :=
  (hasSeriesOpEval_neg (hasSeriesOpEval_convOp φ h)).unique
    (hasSeriesOpEval_convOp (-φ) (isExponentialType1_extend_neg h))

/-- Subtraction compatibility of `convOp` with respect to its symbol. -/
theorem convOp_sub {φ₁ φ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : Complex.IsExponentialType1 (extend φ₁))
    (h₂ : Complex.IsExponentialType1 (extend φ₂)) :
    convOp φ₁ h₁ - convOp φ₂ h₂ =
      convOp (φ₁ - φ₂) (isExponentialType1_extend_sub h₁ h₂) :=
  (hasSeriesOpEval_sub (hasSeriesOpEval_convOp φ₁ h₁) (hasSeriesOpEval_convOp φ₂ h₂)).unique
    (hasSeriesOpEval_convOp (φ₁ - φ₂) (isExponentialType1_extend_sub h₁ h₂))

/-- Scalar homogeneity of `convOp` with respect to its symbol. -/
theorem convOp_smul (c : ℂ) {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : Complex.IsExponentialType1 (extend φ)) :
    c • convOp φ h = convOp (c • φ) (isExponentialType1_extend_smul c h) :=
  (hasSeriesOpEval_smul c (hasSeriesOpEval_convOp φ h)).unique
    (hasSeriesOpEval_convOp (c • φ) (isExponentialType1_extend_smul c h))

/-- Exponential functions `expFun a` are eigenfunctions of `convOp φ hφ` with eigenvalue
`extend φ a`. -/
@[simp]
theorem convOp_expFun (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) (a : ℂ) :
    convOp φ hφ (expFun a) = extend φ a • expFun a := by
  ext z; rw [extend_convOp, extend_smul]
  rw [show (fun k : ℕ ↦ taylorCoeff φ k * iteratedDeriv k (extend (expFun a)) z) =
      fun k : ℕ ↦ (taylorCoeff φ k * a ^ k) * extend (expFun a) z from funext fun k ↦ by
    rw [← extend_derivOp_pow, derivOp_pow_expFun, extend_smul, mul_assoc]]
  exact ((hasSum_taylorCoeff_mul_pow φ a).mul_right (extend (expFun a) z)).tsum_eq

/-- Multiplicativity of `convOp`: composition of convolution operators corresponds to symbol
multiplication. -/
theorem convOp_mul {φ₁ φ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    (h₁ : Complex.IsExponentialType1 (extend φ₁))
    (h₂ : Complex.IsExponentialType1 (extend φ₂)) :
    (convOp φ₁ h₁).comp (convOp φ₂ h₂) =
      convOp (φ₁ * φ₂) (isExponentialType1_extend_mul h₁ h₂) := by
  refine clm_eq_of_eqOn_expFun fun a ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, convOp_expFun, map_smul, smul_smul, extend_mul,
    mul_comm]

/-- Injectivity of the symbol-to-convolution-operator map `convOp`. -/
theorem convOp_eq_iff {φ₁ φ₂ : holomorphicFunctions (⊤ : Opens ℂ)}
    {h₁ : Complex.IsExponentialType1 (extend φ₁)}
    {h₂ : Complex.IsExponentialType1 (extend φ₂)} :
    convOp φ₁ h₁ = convOp φ₂ h₂ ↔ φ₁ = φ₂ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; rfl⟩
  ext a
  simpa only [convOp_expFun, extend_smul, extend_expFun, mul_zero, Complex.exp_zero, mul_one] using
    congrArg (fun T ↦ extend (T (expFun a)) 0) heq

/-- Every convolution operator `convOp φ hφ` commutes with translations. -/
theorem convOp_commutesWithTranslations (φ : holomorphicFunctions (⊤ : Opens ℂ))
    (hφ : Complex.IsExponentialType1 (extend φ)) :
    CommutesWithTranslations (convOp φ hφ) := fun a ↦ by
  refine clm_eq_of_eqOn_expFun fun b ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, translationOp_expFun, map_smul, convOp_expFun,
    smul_smul, mul_comm]

/-- Intertwining law between affine composition `compAffineOp lam b` (`lam ≠ 0`) and `convOp`:
`compAffineOp lam b ∘ convOp φ = convOp (compAffineOp lam⁻¹ 0 φ) ∘ compAffineOp lam b`. -/
theorem compAffineOp_comp_convOp {lam : ℂ} (hlam : lam ≠ 0) (b : ℂ)
    (φ : holomorphicFunctions (⊤ : Opens ℂ)) (hφ : Complex.IsExponentialType1 (extend φ)) :
    (compAffineOp lam b).comp (convOp φ hφ) =
      (convOp (compAffineOp lam⁻¹ 0 φ)
        (isExponentialType1_extend_compAffineOp lam⁻¹ 0 hφ)).comp (compAffineOp lam b) := by
  refine clm_eq_of_eqOn_expFun fun a ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, convOp_expFun, map_smul, compAffineOp_expFun,
    extend_compAffineOp, add_zero, smul_smul]
  rw [mul_left_comm lam⁻¹ a lam, inv_mul_cancel₀ hlam, mul_one, mul_comm]

private lemma exists_ne_zero_extend_ne_zero {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hφ : φ ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧ extend φ a ≠ 0 := by
  have hnz : ∃ z : ℂ, extend φ z ≠ 0 := by
    by_contra hall; push Not at hall; apply hφ; ext z; rw [hall z, extend_zero]
  obtain ⟨z, hz⟩ := hnz
  by_cases hz0 : z = 0
  · subst hz0
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (differentiable_extend φ).continuous.continuousAt ‖extend φ 0‖ (norm_pos_iff.mpr hz)
    let a : ℂ := ((δ / 2 : ℝ) : ℂ)
    refine ⟨a, by simp [a, hδ.ne'], fun h0 ↦ ?_⟩
    have hdist : dist a 0 < δ := by
      rw [dist_zero_right]
      simp only [a, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ δ / 2)]
      linarith
    have hlt := hball hdist
    rw [h0, dist_zero_left] at hlt; exact lt_irrefl _ hlt
  · exact ⟨z, hz0, hz⟩

private lemma not_commutesWithTranslations_compAffineOp_comp_convOp_of_ne_zero
    {lam : ℂ} (hlam : lam ≠ 1) (b : ℂ) {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hφ : Complex.IsExponentialType1 (extend φ)) (hφ0 : φ ≠ 0) :
    ¬ CommutesWithTranslations ((compAffineOp lam b).comp (convOp φ hφ)) := by
  intro hcomm; obtain ⟨a, ha0, hφa⟩ := exists_ne_zero_extend_ne_zero hφ0
  have hexp_eq : ∀ c : ℂ, Complex.exp (a * c) = Complex.exp (a * lam * c) := fun c ↦ by
    have hc := congrArg (fun T ↦ extend (T (expFun a)) 0) (hcomm c)
    simp only [ContinuousLinearMap.comp_apply, translationOp_expFun, map_smul, convOp_expFun,
      compAffineOp_expFun, extend_smul, extend_expFun, mul_zero, Complex.exp_zero, mul_one] at hc
    have hcancel : (extend φ a * Complex.exp (a * b)) * Complex.exp (a * c) =
        (extend φ a * Complex.exp (a * b)) * Complex.exp (a * lam * c) := by
      linear_combination hc
    exact mul_left_cancel₀ (mul_ne_zero hφa (Complex.exp_ne_zero _)) hcancel
  have hd1 : HasDerivAt (fun c : ℂ ↦ Complex.exp (a * c)) a 0 := by
    simpa only [id_eq, mul_zero, Complex.exp_zero, one_mul, mul_one] using
      ((hasDerivAt_id (0 : ℂ)).const_mul a).cexp
  have hd2 : HasDerivAt (fun c : ℂ ↦ Complex.exp (a * lam * c)) (a * lam) 0 := by
    simpa only [id_eq, mul_zero, Complex.exp_zero, one_mul, mul_one] using
      ((hasDerivAt_id (0 : ℂ)).const_mul (a * lam)).cexp
  rw [funext hexp_eq] at hd1
  exact hlam (mul_left_cancel₀ ha0 (by simpa only [mul_one] using hd2.unique hd1))

/-- Negative witness: if `lam ≠ 1` and `φ` is non-constant (`∃ z, extend φ z ≠ extend φ 0`), then
`(compAffineOp lam b).comp (convOp φ hφ)` does not commute with translations. -/
theorem not_commutesWithTranslations_compAffineOp_comp_convOp
    {lam : ℂ} (hlam : lam ≠ 1) (b : ℂ) {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hφ : Complex.IsExponentialType1 (extend φ)) (hnc : ∃ z : ℂ, extend φ z ≠ extend φ 0) :
    ¬ CommutesWithTranslations ((compAffineOp lam b).comp (convOp φ hφ)) := by
  have hφ0 : φ ≠ 0 := fun h0 ↦
    let ⟨z, hz⟩ := hnc; hz (by rw [h0, extend_zero, extend_zero])
  exact not_commutesWithTranslations_compAffineOp_comp_convOp_of_ne_zero hlam b hφ hφ0

/-- Exact characterization of translation-commutativity for `(compAffineOp lam b).comp (convOp φ
hφ)`: it commutes with translations if and only if `lam = 1 ∨ φ = 0`. -/
theorem commutesWithTranslations_compAffineOp_comp_convOp_iff
    {lam b : ℂ} {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    (hφ : Complex.IsExponentialType1 (extend φ)) :
    CommutesWithTranslations ((compAffineOp lam b).comp (convOp φ hφ)) ↔ lam = 1 ∨ φ = 0 := by
  constructor
  · intro hcomm; by_contra hnot; push Not at hnot
    exact not_commutesWithTranslations_compAffineOp_comp_convOp_of_ne_zero hnot.1 b hφ hnot.2 hcomm
  · rintro (rfl | rfl)
    · exact (translationOp_commutesWithTranslations b).comp (convOp_commutesWithTranslations φ hφ)
    · rw [convOp_zero, ContinuousLinearMap.comp_zero]
      intro a; simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

end ConvolutionOperator

/-! ### Section 3: Baire–Steinhaus Uniform Boundedness and Godefroy–Shapiro Theorem -/

section BaireAndGodefroyShapiro

private lemma baire_scale_norm_le
    {S : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    {f₀ f : holomorphicFunctions (⊤ : Opens ℂ)} {z : ℂ} {K₀ : ℕ} {t : ℝ} (ht : 0 < t)
    (h1 : ‖extend (S (f₀ + (t : ℂ) • f)) z‖ ≤ K₀) (h2 : ‖extend (S f₀) z‖ ≤ K₀) :
    t * ‖extend (S f) z‖ ≤ 2 * (K₀ : ℝ) := by
  have hsub : extend (S (f₀ + (t : ℂ) • f)) z - extend (S f₀) z = (t : ℂ) * extend (S f) z := by
    simp only [map_add, map_smul, extend_add, extend_smul, add_sub_cancel_left]
  rw [← show ‖(t : ℂ) * extend (S f) z‖ = t * ‖extend (S f) z‖ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le], ← hsub]
  calc ‖extend (S (f₀ + (t : ℂ) • f)) z - extend (S f₀) z‖
      ≤ ‖extend (S (f₀ + (t : ℂ) • f)) z‖ + ‖extend (S f₀) z‖ := norm_sub_le _ _
    _ ≤ (K₀ : ℝ) + (K₀ : ℝ) := add_le_add h1 h2
    _ = 2 * (K₀ : ℝ) := by ring

/-- **Baire–Steinhaus uniform boundedness on `H(ℂ)`** from pointwise closed-disc boundedness:
if `S : ℕ → H(ℂ) →L[ℂ] H(ℂ)` is uniformly bounded on `closedBall 0 R` at every `f ∈ H(ℂ)`, then
for every `R : ℝ` there exist `R' ≥ 0` and `C ≥ 0` giving a uniform closed-disc estimate
`‖extend (S N f) z‖ ≤ C * M` across all `N` and `f`. -/
theorem exists_closedBall_bound_of_pointwise_bound
    (S : ℕ → holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ))
    (R : ℝ)
    (hbd : ∀ f : holomorphicFunctions (⊤ : Opens ℂ), ∃ M : ℝ,
      ∀ (N : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) R → ‖extend (S N f) z‖ ≤ M) :
    ∃ R' ≥ 0, ∃ C ≥ 0,
      ∀ (N : ℕ) (M : ℝ) (f : holomorphicFunctions (⊤ : Opens ℂ)),
        (∀ w ∈ Metric.closedBall (0 : ℂ) R', ‖extend f w‖ ≤ M) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖extend (S N f) z‖ ≤ C * M := by
  classical
  have : BaireSpace (holomorphicFunctions (⊤ : Opens ℂ)) := baireSpace_entire
  let E : ℕ → Set (holomorphicFunctions (⊤ : Opens ℂ)) := fun K ↦
    {f | ∀ (N : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) R → ‖extend (S N f) z‖ ≤ (K : ℝ)}
  have hclosed : ∀ K : ℕ, IsClosed (E K) := fun K ↦ by
    rw [show E K = ⋂ (N : ℕ) (z : ℂ) (_ : z ∈ Metric.closedBall (0 : ℂ) R),
        {f : holomorphicFunctions (⊤ : Opens ℂ) | ‖extend (S N f) z‖ ≤ (K : ℝ)} from by
      ext f; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]]
    refine isClosed_iInter fun N ↦ isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ ?_
    have heval : Continuous (fun g : holomorphicFunctions (⊤ : Opens ℂ) ↦ extend g z) := by
      rw [show (fun g : holomorphicFunctions (⊤ : Opens ℂ) ↦ extend g z) =
          fun g ↦ g.val (⟨z, Opens.mem_top z⟩ : (⊤ : Opens ℂ)) from
        funext fun g ↦ extend_apply g ⟨z, Opens.mem_top z⟩]
      exact (ContinuousEvalConst.continuous_eval_const
        (⟨z, Opens.mem_top z⟩ : (⊤ : Opens ℂ))).comp continuous_subtype_val
    exact isClosed_Iic.preimage (continuous_norm.comp (heval.comp (S N).continuous))
  have hunion : ⋃ K : ℕ, E K = Set.univ := by
    ext f; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨M, hM⟩ := hbd f; obtain ⟨K, hK⟩ := exists_nat_ge M
    exact ⟨K, fun N z hz ↦ (hM N z hz).trans hK⟩
  obtain ⟨K₀, f₀, hf₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hunion
  have hf₀_mem : f₀ ∈ E K₀ := interior_subset hf₀
  have hnhds : E K₀ ∈ 𝓝 f₀ := mem_interior_iff_mem_nhds.mp hf₀
  have hbox : ∃ n₀ : ℕ, ∀ g : holomorphicFunctions (⊤ : Opens ℂ),
      (∀ w ∈ Metric.closedBall (0 : ℂ) (n₀ : ℝ), ‖extend g w‖ ≤ 1 / ((n₀ : ℝ) + 1)) →
      f₀ + g ∈ E K₀ := by
    by_contra hall; push Not at hall; choose g hg_bound hg_not using hall
    have hg0 : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_atTop_entire_iff_forall_closedBall]
      intro R₁ _ ε hε; obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max R₁ (1 / ε))
      refine ⟨N₁, fun n hn w hw ↦ ?_⟩
      have hwR₁ : ‖w‖ ≤ R₁ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
      have hwn : w ∈ Metric.closedBall (0 : ℂ) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hwR₁.trans ((le_max_left R₁ (1 / ε)).trans (hN₁.le.trans (Nat.cast_le.mpr hn)))
      have h1ε : 1 / ε < (n : ℝ) + 1 := (le_max_right R₁ (1 / ε)).trans_lt
        (hN₁.trans_le ((Nat.cast_le.mpr hn).trans (lt_add_one (n : ℝ)).le))
      rw [extend_zero, sub_zero]
      exact (hg_bound n w hwn).trans_lt ((one_div_lt (by positivity) hε).mpr h1ε)
    have : ContinuousAdd (holomorphicFunctions (⊤ : Opens ℂ)) :=
      (inferInstance : IsTopologicalRing
        (holomorphicFunctions (⊤ : Opens ℂ))).toIsTopologicalSemiring.toContinuousAdd
    obtain ⟨n, hn⟩ := ((show Tendsto (fun n ↦ f₀ + g n) atTop (𝓝 f₀) by
      simpa only [add_zero] using (tendsto_const_nhds (x := f₀)).add hg0).eventually hnhds).exists
    exact hg_not n hn
  obtain ⟨n₀, hn₀⟩ := hbox
  let δ : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨(n₀ : ℝ), Nat.cast_nonneg n₀, 2 * (K₀ : ℝ) / δ, by positivity, fun N M f hf z hz ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hf 0 (by simpa only [Metric.mem_closedBall, dist_self] using Nat.cast_nonneg n₀))
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · have hzero : ‖extend (S N f) z‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * (K₀ : ℝ) / ε)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmf : f₀ + (((m : ℝ) + 1 : ℝ) : ℂ) • f ∈ E K₀ := hn₀ _ fun w hw ↦ by
        rw [extend_smul, norm_mul, le_antisymm (hf w hw) (norm_nonneg _), mul_zero]; exact hδ.le
      have hmul := baire_scale_norm_le hm_pos (hmf N z hz) (hf₀_mem N z hz)
      have hle : ‖extend (S N f) z‖ ≤ 2 * (K₀ : ℝ) / ((m : ℝ) + 1) :=
        (le_div_iff₀ hm_pos).mpr (by linarith)
      have hlt : 2 * (K₀ : ℝ) / ((m : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ hm_pos]
        nlinarith [(div_lt_iff₀ hε).mp (hm.trans (lt_add_one (m : ℝ)))]
      linarith
    rw [hzero, mul_zero]
  · have hc_mem : f₀ + ((δ / M : ℝ) : ℂ) • f ∈ E K₀ := hn₀ _ fun w hw ↦ by
      rw [extend_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hδ hMpos).le]
      exact (mul_le_mul_of_nonneg_left (hf w hw) (div_pos hδ hMpos).le).trans_eq
        (div_mul_cancel₀ δ hMpos.ne')
    have hnorm := baire_scale_norm_le (div_pos hδ hMpos) (hc_mem N z hz) (hf₀_mem N z hz)
    calc ‖extend (S N f) z‖ = (M / δ) * ((δ / M) * ‖extend (S N f) z‖) := by field_simp
      _ ≤ (M / δ) * (2 * (K₀ : ℝ)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (2 * (K₀ : ℝ) / δ) * M := by ring

/-- **Baire–Steinhaus uniform boundedness on `H(ℂ)`** for pointwise convergent sequences of
continuous linear operators `S : ℕ → H(ℂ) →L[ℂ] H(ℂ)`. -/
theorem exists_closedBall_bound_of_tendsto_clm
    (S : ℕ → holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ))
    (hS : ∀ f : holomorphicFunctions (⊤ : Opens ℂ),
      ∃ g : holomorphicFunctions (⊤ : Opens ℂ), Tendsto (fun N ↦ S N f) atTop (𝓝 g))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ R' ≥ 0, ∃ C ≥ 0,
      ∀ (N : ℕ) (M : ℝ) (f : holomorphicFunctions (⊤ : Opens ℂ)),
        (∀ w ∈ Metric.closedBall (0 : ℂ) R', ‖extend f w‖ ≤ M) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖extend (S N f) z‖ ≤ C * M := by
  refine exists_closedBall_bound_of_pointwise_bound S R fun f ↦ ?_
  obtain ⟨g, hg⟩ := hS f
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_entire_iff_forall_closedBall.mp hg) R hR 1 zero_lt_one
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (differentiable_extend g).continuous.continuousOn
  let B : ℕ → ℝ := fun n ↦
    Classical.choose ((isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      (differentiable_extend (S n f)).continuous.continuousOn)
  have hB : ∀ n z, z ∈ Metric.closedBall (0 : ℂ) R → ‖extend (S n f) z‖ ≤ max (B n) 0 :=
    fun n z hz ↦ (Classical.choose_spec
      ((isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        (differentiable_extend (S n f)).continuous.continuousOn) z hz).trans (le_max_left _ _)
  let M_fin : ℝ := ∑ n ∈ Finset.range N₀, max (B n) 0
  refine ⟨max (Mg + 1) M_fin, fun N z hz ↦ ?_⟩
  rcases le_or_gt N₀ N with hN | hN
  · calc ‖extend (S N f) z‖ = ‖(extend (S N f) z - extend g z) + extend g z‖ := by ring_nf
      _ ≤ ‖extend (S N f) z - extend g z‖ + ‖extend g z‖ := norm_add_le _ _
      _ ≤ 1 + Mg := add_le_add (hN₀ N hN z hz).le (hMg z hz)
      _ ≤ max (Mg + 1) M_fin := by linarith [le_max_left (Mg + 1) M_fin]
  · calc ‖extend (S N f) z‖ ≤ max (B N) 0 := hB N z hz
      _ ≤ M_fin := Finset.single_le_sum (f := fun n ↦ max (B n) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr hN)
      _ ≤ max (Mg + 1) M_fin := le_max_right _ _

/-- If an operator `L` evaluates the Taylor series of `φ` at `derivOp`, then `extend φ` has finite
1D derivative-type norm `Complex.HasFiniteDerivTypeNorm1 s (extend φ)` for some `s > 0`. -/
theorem hasFiniteDerivTypeNorm1_of_hasSeriesOpEval_derivOp
    {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    {L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (hL : HasSeriesOpEval φ derivOp L) :
    ∃ s > 0, Complex.HasFiniteDerivTypeNorm1 s (extend φ) := by
  let S : ℕ → holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
    fun N ↦ ∑ k ∈ Finset.range N, taylorCoeff φ k • (derivOp ^ k)
  have hS : ∀ f : holomorphicFunctions (⊤ : Opens ℂ),
      ∃ g : holomorphicFunctions (⊤ : Opens ℂ), Tendsto (fun N ↦ S N f) atTop (𝓝 g) :=
    fun f ↦ ⟨L f, by
      simpa only [S, sum_apply, smul_apply] using (hasSeriesOpEval_iff φ derivOp L).mp hL f⟩
  obtain ⟨R', _, C, hC, hbd⟩ := exists_closedBall_bound_of_tendsto_clm S hS 0 le_rfl
  let s : ℝ := R' + 1
  have hs : 0 < s := by linarith
  refine ⟨s, hs, (Complex.hasFiniteDerivTypeNorm1_def s (extend φ)).mpr
    ⟨differentiable_extend φ, ⟨2 * C, ?_⟩⟩⟩
  rintro _ ⟨k, rfl⟩; dsimp only
  let fk : holomorphicFunctions (⊤ : Opens ℂ) := ofPoly (Polynomial.X ^ k)
  have hfk_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) R', ‖extend fk w‖ ≤ s ^ k := fun w hw ↦ by
    have hwR' : ‖w‖ ≤ R' := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    rw [extend_ofPoly, Polynomial.eval_pow, Polynomial.eval_X, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg w) (hwR'.trans (by linarith)) k
  have hz0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 0 := by
    simp only [Metric.mem_closedBall, dist_self, le_refl]
  have hSk : S (k + 1) fk - S k fk = taylorCoeff φ k • (derivOp ^ k) fk := by
    have hadd : S (k + 1) = S k + taylorCoeff φ k • (derivOp ^ k) :=
      Finset.sum_range_succ (fun j ↦ taylorCoeff φ j • (derivOp ^ j)) k
    rw [hadd, add_apply, add_sub_cancel_left, smul_apply]
  have hterm_bd : ‖extend (taylorCoeff φ k • (derivOp ^ k) fk) 0‖ ≤ (2 * C) * s ^ k := by
    rw [← hSk, extend_sub]
    calc ‖extend (S (k + 1) fk) 0 - extend (S k fk) 0‖
        ≤ ‖extend (S (k + 1) fk) 0‖ + ‖extend (S k fk) 0‖ := norm_sub_le _ _
      _ ≤ C * s ^ k + C * s ^ k :=
        add_le_add (hbd (k + 1) (s ^ k) fk hfk_bd 0 hz0) (hbd k (s ^ k) fk hfk_bd 0 hz0)
      _ = (2 * C) * s ^ k := by ring
  have hderiv_fk : iteratedDeriv k (extend fk) 0 = (k.factorial : ℂ) := by
    rw [show extend fk = fun z : ℂ ↦ z ^ k from
      funext fun z ↦ by simp only [fk, extend_ofPoly, Polynomial.eval_pow, Polynomial.eval_X]]
    simpa only [↓reduceIte] using
      (iteratedDeriv_fun_pow_zero : iteratedDeriv k (fun z : ℂ ↦ z ^ k) 0 = _)
  have heval : extend (taylorCoeff φ k • (derivOp ^ k) fk) 0 = iteratedDeriv k (extend φ) 0 := by
    rw [extend_smul, extend_derivOp_pow, hderiv_fk, taylorCoeff_def, mul_right_comm,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  rw [heval] at hterm_bd
  exact (div_le_iff₀ (pow_pos hs k)).mpr hterm_bd

/-- If an operator `L` evaluates the Taylor series of `φ` at `derivOp`, then `extend φ` has
exponential type `1`. -/
theorem isExponentialType1_of_hasSeriesOpEval_derivOp
    {φ : holomorphicFunctions (⊤ : Opens ℂ)}
    {L : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (hL : HasSeriesOpEval φ derivOp L) :
    Complex.IsExponentialType1 (extend φ) :=
  (Complex.isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 (extend φ)).mpr
    (hasFiniteDerivTypeNorm1_of_hasSeriesOpEval_derivOp hL)

private lemma hasDerivAt_expFun_eval
    (T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ))
    (a : ℂ) :
    HasDerivAt (fun z : ℂ ↦ extend (T (expFun z)) 0)
      (extend (T (ofPoly Polynomial.X * expFun a)) 0) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_entire : Tendsto (fun h : ℂ ↦ (h - a)⁻¹ • (expFun h - expFun a))
      (𝓝[≠] a) (𝓝 (ofPoly Polynomial.X * expFun a)) := by
    have : LocallyCompactSpace (⊤ : Opens ℂ) := (⊤ : Opens ℂ).isOpen.locallyCompactSpace
    have hmul_cont : Continuous (fun f : holomorphicFunctions (⊤ : Opens ℂ) ↦ f * expFun a) :=
      continuous_mul_const (expFun a)
    have hQ_tend : Tendsto (fun u : ℂ ↦ u⁻¹ • (expFun (a + u) - expFun a)) (𝓝[≠] (0 : ℂ))
        (𝓝 (ofPoly Polynomial.X * expFun a)) := by
      refine (hmul_cont.continuousAt.tendsto.comp tendsto_inv_smul_expFun_sub_one).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u _
      simp only [Function.comp_def, smul_mul_assoc, sub_mul, one_mul, expFun_mul, add_comm u a]
    have hmap : Tendsto (fun h : ℂ ↦ h - a) (𝓝[≠] a) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        have hcont : Continuous (fun h : ℂ ↦ h - a) := continuous_id.sub continuous_const
        simpa only [sub_self] using (hcont.tendsto a).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with h hh; exact sub_ne_zero.mpr hh)
    refine (hQ_tend.comp hmap).congr fun h ↦ by simp only [Function.comp_def, add_sub_cancel]
  have heval0 : Continuous (fun f : holomorphicFunctions (⊤ : Opens ℂ) ↦ extend f 0) := by
    rw [show (fun f : holomorphicFunctions (⊤ : Opens ℂ) ↦ extend f 0) =
        fun f ↦ f.val (⟨0, Opens.mem_top 0⟩ : (⊤ : Opens ℂ)) from
      funext fun f ↦ extend_apply f ⟨0, Opens.mem_top 0⟩]
    exact (ContinuousEvalConst.continuous_eval_const
      (⟨0, Opens.mem_top 0⟩ : (⊤ : Opens ℂ))).comp continuous_subtype_val
  refine ((heval0.comp T.continuous).continuousAt.tendsto.comp hslope_entire).congr fun h ↦ ?_
  simp only [Function.comp_def, slope_def_field, map_smul, map_sub, extend_smul, extend_sub,
    div_eq_inv_mul]

/-- **Godefroy–Shapiro characterization (forward direction)**: every continuous linear operator on
`H(ℂ)` commuting with all translations is a convolution operator `convOp φ hφ` for some entire
symbol `φ` of exponential type `1`. -/
theorem exists_convOp_eq_of_commutesWithTranslations
    {T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (hT : CommutesWithTranslations T) :
    ∃ (φ : holomorphicFunctions (⊤ : Opens ℂ)) (hφ : Complex.IsExponentialType1 (extend φ)),
      T = convOp φ hφ := by
  let φ₀ : ℂ → ℂ := fun a ↦ extend (T (expFun a)) 0
  have hT_exp : ∀ a : ℂ, T (expFun a) = φ₀ a • expFun a := fun a ↦ by
    ext c
    have hcomm := congrArg (fun S ↦ extend (S (expFun a)) 0) (hT c)
    simp only [ContinuousLinearMap.comp_apply, translationOp_expFun, map_smul, extend_smul,
      extend_translationOp, zero_add] at hcomm
    rw [extend_smul, extend_expFun]; exact hcomm.symm.trans (mul_comm _ _)
  have hdiff : Differentiable ℂ φ₀ := fun a ↦ (hasDerivAt_expFun_eval T a).differentiableAt
  obtain ⟨R', _, C, hC, hbd⟩ := exists_closedBall_bound_of_tendsto_clm (fun _ : ℕ ↦ T)
    (fun f ↦ ⟨T f, tendsto_const_nhds⟩) 0 le_rfl
  have hexp_type : Complex.IsExponentialType1 φ₀ := by
    refine (Complex.isExponentialType1_def φ₀).mpr
      ⟨hdiff, C + 1, by positivity, R' + 1, by positivity, fun a ↦ ?_⟩
    have hM : ∀ w ∈ Metric.closedBall (0 : ℂ) R',
        ‖extend (expFun a) w‖ ≤ Real.exp ((R' + 1) * ‖a‖) := fun w hw ↦ by
      have hwR' : ‖w‖ ≤ R' := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
      rw [extend_expFun, Complex.norm_exp, Real.exp_le_exp]
      calc (a * w).re ≤ ‖a * w‖ := Complex.re_le_norm (a * w)
        _ = ‖a‖ * ‖w‖ := norm_mul a w
        _ ≤ ‖a‖ * R' := mul_le_mul_of_nonneg_left hwR' (norm_nonneg a)
        _ ≤ (R' + 1) * ‖a‖ := by nlinarith [norm_nonneg a]
    have hz0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 0 := by
      simp only [Metric.mem_closedBall, dist_self, le_refl]
    calc ‖φ₀ a‖ = ‖extend (T (expFun a)) 0‖ := rfl
      _ ≤ C * Real.exp ((R' + 1) * ‖a‖) := hbd 0 _ (expFun a) hM 0 hz0
      _ ≤ (C + 1) * Real.exp ((R' + 1) * ‖a‖) := by gcongr; linarith
  let φ : holomorphicFunctions (⊤ : Opens ℂ) := ofEntire φ₀ hdiff
  have hφ : Complex.IsExponentialType1 (extend φ) := by
    rw [show extend φ = φ₀ from funext (extend_ofEntire φ₀ hdiff)]; exact hexp_type
  refine ⟨φ, hφ, clm_eq_of_eqOn_expFun fun a ↦ ?_⟩
  rw [hT_exp a, convOp_expFun]; simp only [φ, extend_ofEntire]

/-- **Godefroy–Shapiro characterization**: a continuous linear operator on `H(ℂ)` commutes with
all translations if and only if it is `convOp φ hφ` for some entire symbol `φ` of exponential type
`1`. -/
theorem commutesWithTranslations_iff_exists_convOp
    (T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    CommutesWithTranslations T ↔
      ∃ (φ : holomorphicFunctions (⊤ : Opens ℂ)) (hφ : Complex.IsExponentialType1 (extend φ)),
        T = convOp φ hφ :=
  ⟨exists_convOp_eq_of_commutesWithTranslations,
    fun ⟨φ, hφ, h⟩ ↦ h ▸ convOp_commutesWithTranslations φ hφ⟩

end BaireAndGodefroyShapiro

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-polynomial translation-commuting convolution operator witness under standard Lean
  axioms:
`φ = expFun 1 - 1` yields `convOp φ hφ` which commutes with translations, lies outside
`polySubalgebra`, and is distinct from every finite polynomial differential operator in
`derivOp`. -/
theorem exists_convOp_commutesWithTranslations_non_poly :
    ∃ (φ : holomorphicFunctions (⊤ : Opens ℂ)) (hφ : Complex.IsExponentialType1 (extend φ)),
      φ ∉ polySubalgebra ∧
      CommutesWithTranslations (convOp φ hφ) ∧
      ∀ p : Polynomial ℂ,
        convOp φ hφ ≠ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • derivOp ^ k := by
  let φ : holomorphicFunctions (⊤ : Opens ℂ) := expFun 1 - 1
  have hφ : Complex.IsExponentialType1 (extend φ) :=
    isExponentialType1_extend_sub (isExponentialType1_extend_expFun 1) isExponentialType1_extend_one
  have hnot_poly : φ ∉ polySubalgebra := by
    intro hmem; obtain ⟨p, hp⟩ := (mem_polySubalgebra_iff).mp hmem
    let k : ℕ := p.natDegree + 1
    have hcoeff := congrArg (fun ψ ↦ taylorCoeff ψ k) hp
    rw [taylorCoeff_ofPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree)]
      at hcoeff
    have hk0 : k ≠ 0 := Nat.succ_ne_zero p.natDegree
    have htc : taylorCoeff φ k = (k.factorial : ℂ)⁻¹ := by
      simp only [φ, taylorCoeff_sub, taylorCoeff_expFun, one_pow, one_div, taylorCoeff_one]
      rw [ite_eq_right hk0, sub_zero]
    rw [htc, eq_comm, inv_eq_zero] at hcoeff
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) hcoeff
  refine ⟨φ, hφ, hnot_poly, convOp_commutesWithTranslations φ hφ, fun p heq ↦ ?_⟩
  rw [← convOp_ofPoly p (h := isExponentialType1_extend_ofPoly p), convOp_eq_iff] at heq
  exact hnot_poly (heq ▸ ofPoly_mem_polySubalgebra p)

/-- Concrete non-translation-commuting affine-convolution operator witness under standard Lean
  axioms:
`lam = 2`, `b = 1`, `φ = expFun 1 - 1` yields a non-polynomial symbol whose affine-composed
convolution operator `(compAffineOp 2 1).comp (convOp φ hφ)` fails to commute with
translations. -/
theorem exists_not_commutesWithTranslations_affineConvOp :
    ∃ (lam b : ℂ) (φ : holomorphicFunctions (⊤ : Opens ℂ))
      (hφ : Complex.IsExponentialType1 (extend φ)),
      φ ∉ polySubalgebra ∧
      ¬ CommutesWithTranslations ((compAffineOp lam b).comp (convOp φ hφ)) := by
  obtain ⟨φ, hφ, hnot_poly, _, _⟩ := exists_convOp_commutesWithTranslations_non_poly
  have hnc : ∃ z : ℂ, extend φ z ≠ extend φ 0 := by
    by_contra hall; push Not at hall; apply hnot_poly
    refine ⟨Polynomial.C (extend φ 0), ?_⟩
    ext z
    change extend (ofPoly (Polynomial.C (extend φ 0))) z = extend φ z
    rw [extend_ofPoly, Polynomial.eval_C, hall z]
  refine ⟨2, 1, φ, hφ, hnot_poly,
    not_commutesWithTranslations_compAffineOp_comp_convOp (by norm_num) 1 hφ hnc⟩

end Witnesses

end TauCeti.HolomorphicFunctions
