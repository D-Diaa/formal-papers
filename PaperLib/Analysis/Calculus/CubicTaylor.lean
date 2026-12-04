/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.SecondOrderTaylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Pointwise

/-!
# Third-Order Fréchet Taylor Remainders, $C^k_b$ Seminorms, and $C^1_q$ Growth Bounds

Coordinate-free third-order Fréchet Taylor remainders, fourth-order integral difference formulas,
bounded-derivative $C^k_b(E; F)$ function classes/seminorms, and polynomial-growth $C^1_q(E; F)$
mean-value difference bounds on real normed vector spaces.

## Main declarations

* `ContDiff.IsContDiffBounded`, `ContDiff.IsContDiffBoundedVal`,
  `ContDiff.contDiffBoundedSeminorm`, `ContDiff.contDiffBoundedNorm`,
  `ContDiff.norm_fderiv_one_eq_norm_iteratedFDeriv`,
  `ContDiff.norm_fderiv_two_eq_norm_iteratedFDeriv`,
  `ContDiff.norm_fderiv_three_eq_norm_iteratedFDeriv`,
  `ContDiff.norm_fderiv_four_eq_norm_iteratedFDeriv`,
  `ContDiff.norm_iteratedFDeriv_le_contDiffBoundedSeminorm`,
  `ContDiff.contDiffBoundedSeminorm_add_le`, `ContDiff.contDiffBoundedSeminorm_smul`.
* `ContDiff.IsContDiffPolyGrowth`, `ContDiff.norm_sub_le_max_of_norm_fderiv_poly_growth`,
  `ContDiff.norm_sub_le_of_norm_fderiv_poly_growth`,
  `ContDiff.norm_sub_le_two_pow_of_norm_fderiv_poly_growth`,
  `ContDiff.norm_le_of_norm_fderiv_poly_growth`.
* `ContDiff.taylorRemainder3`, `ContDiff.taylorRemainder3_def`, `ContDiff.taylorRemainder3_apply`,
  `ContDiff.taylorRemainder3_zero_right`, `ContDiff.taylorRemainder3_const`,
  `ContDiff.taylorRemainder3_add`, `ContDiff.taylorRemainder3_smul`,
  `ContDiff.eq_add_fderiv_add_half_fderiv_two_add_sixth_fderiv_three_add_taylorRemainder3`,
  `ContDiff.taylorRemainder2_eq_sixth_fderiv_three_add_taylorRemainder3`,
  `ContDiff.taylorRemainder2_eq_integral_three`, `ContDiff.taylorRemainder3_eq_integral_three_sub`,
  `ContDiff.norm_taylorRemainder2_le_sixth_of_contDiffBounded`,
  `ContDiff.fderiv_three_sub_eq_integral_four`,
  `ContDiff.fderiv_three_add_smul_sub_eq_integral_four`,
  `ContDiff.norm_taylorRemainder3_le_twentyFourth_of_norm_fderiv_four_le`,
  `ContDiff.norm_taylorRemainder3_le_twentyFourth_of_contDiffBounded`.
* `ContDiff.abs_taylorRemainder3_quartic_witness`, `ContDiff.isContDiffBoundedVal_four_sin`,
  `ContDiff.isContDiffBounded_four_sin`, `ContDiff.isContDiffPolyGrowth_one_sq`,
  `ContDiff.not_isContDiffBounded_one_sq`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff NNReal Pointwise

namespace ContDiff

/-! ### 1. Bounded $C^k_b(E; F)$ function classes, seminorms, and nested `fderiv` bridges -/

section ContDiffBounded

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Class of `C^k` maps `f : E → F` whose Fréchet derivatives of orders `1 ≤ j ≤ k` are uniformly
bounded on `E`. -/
def IsContDiffBounded (k : ℕ) (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ C

theorem isContDiffBounded_def (k : ℕ) (f : E → F) :
    IsContDiffBounded k f ↔
      ContDiff ℝ k f ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  rw [IsContDiffBounded]

@[simp, grind =]
theorem isContDiffBounded_iff (k : ℕ) (f : E → F) :
    IsContDiffBounded k f ↔
      ContDiff ℝ k f ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  rw [IsContDiffBounded]

/-- Class of bounded `C^k` maps `f : E → F` whose value and Fréchet derivatives of orders
`0 ≤ j ≤ k` are uniformly bounded on `E`. -/
def IsContDiffBoundedVal (k : ℕ) (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ j : ℕ, j ≤ k → ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ C

theorem isContDiffBoundedVal_def (k : ℕ) (f : E → F) :
    IsContDiffBoundedVal k f ↔
      ContDiff ℝ k f ∧ ∀ j : ℕ, j ≤ k → ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  rw [IsContDiffBoundedVal]

@[simp, grind =]
theorem isContDiffBoundedVal_iff (k : ℕ) (f : E → F) :
    IsContDiffBoundedVal k f ↔
      ContDiff ℝ k f ∧ ∀ j : ℕ, j ≤ k → ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  rw [IsContDiffBoundedVal]

/-- Equivalence between `IsContDiffBoundedVal k f` and `IsContDiffBounded k f` plus uniform
boundedness of `f` itself. -/
theorem isContDiffBoundedVal_iff_isContDiffBounded_and_bounded (k : ℕ) (f : E → F) :
    IsContDiffBoundedVal k f ↔ IsContDiffBounded k f ∧ ∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C := by
  rw [isContDiffBoundedVal_def, isContDiffBounded_def]
  refine ⟨fun ⟨hf, hb⟩ ↦ ?_, fun ⟨⟨hf, hb⟩, ⟨C₀, hC₀⟩⟩ ↦ ⟨hf, fun j hjk ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := hb 0 (Nat.zero_le k)
    exact ⟨⟨hf, fun j _ hjk ↦ hb j hjk⟩,
      ⟨C, fun x ↦ by simpa [norm_iteratedFDeriv_zero] using hC x⟩⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact ⟨C₀, fun x ↦ by simpa [norm_iteratedFDeriv_zero] using hC₀ x⟩
    · exact hb j hjpos hjk

/-- `IsContDiffBoundedVal k f` implies `IsContDiffBounded k f`. -/
theorem IsContDiffBoundedVal.isContDiffBounded {k : ℕ} {f : E → F}
    (hf : IsContDiffBoundedVal k f) : IsContDiffBounded k f :=
  ((isContDiffBoundedVal_iff_isContDiffBounded_and_bounded k f).mp hf).1

/-- Smoothness extraction from `IsContDiffBounded k f`. -/
theorem IsContDiffBounded.contDiff {k : ℕ} {f : E → F} (hf : IsContDiffBounded k f) :
    ContDiff ℝ k f := hf.1

/-- Smoothness extraction from `IsContDiffBoundedVal k f`. -/
theorem IsContDiffBoundedVal.contDiff {k : ℕ} {f : E → F} (hf : IsContDiffBoundedVal k f) :
    ContDiff ℝ k f := hf.1

/-- Monotonicity of `IsContDiffBounded` in the differentiability order `m ≤ k`. -/
theorem IsContDiffBounded.of_le {m k : ℕ} {f : E → F} (hf : IsContDiffBounded k f) (hmk : m ≤ k) :
    IsContDiffBounded m f :=
  ⟨hf.1.of_le (by exact_mod_cast hmk), fun j hj1 hjm ↦ hf.2 j hj1 (hjm.trans hmk)⟩

/-- Monotonicity of `IsContDiffBoundedVal` in the differentiability order `m ≤ k`. -/
theorem IsContDiffBoundedVal.of_le {m k : ℕ} {f : E → F} (hf : IsContDiffBoundedVal k f)
    (hmk : m ≤ k) : IsContDiffBoundedVal m f :=
  ⟨hf.1.of_le (by exact_mod_cast hmk), fun j hjm ↦ hf.2 j (hjm.trans hmk)⟩

/-- Every constant function belongs to `IsContDiffBoundedVal k`. -/
theorem isContDiffBoundedVal_const (k : ℕ) (c : F) : IsContDiffBoundedVal k (fun _ : E ↦ c) := by
  rw [isContDiffBoundedVal_iff_isContDiffBounded_and_bounded]
  refine ⟨⟨contDiff_const, fun j hj1 _ ↦ ⟨0, fun x ↦ ?_⟩⟩, ⟨‖c‖, fun _ ↦ le_rfl⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj1)
  have hf1 : fderiv ℝ (fun _ : E ↦ c) = fun _ : E ↦ (0 : E →L[ℝ] F) := by ext z v; simp
  have h0 : iteratedFDeriv ℝ m (fun _ : E ↦ (0 : E →L[ℝ] F)) x = 0 := by simp
  rw [← norm_iteratedFDeriv_fderiv, hf1]; simp [h0]

/-- Every constant function belongs to `IsContDiffBounded k`. -/
theorem isContDiffBounded_const (k : ℕ) (c : F) : IsContDiffBounded k (fun _ : E ↦ c) :=
  (isContDiffBoundedVal_const k c).isContDiffBounded

/-- Closure of `IsContDiffBounded k` under addition. -/
theorem IsContDiffBounded.add {k : ℕ} {f g : E → F} (hf : IsContDiffBounded k f)
    (hg : IsContDiffBounded k g) : IsContDiffBounded k (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun j hj1 hjk ↦ ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 j hj1 hjk; obtain ⟨Cg, hCg⟩ := hg.2 j hj1 hjk
  refine ⟨Cf + Cg, fun x ↦ ?_⟩
  rw [show (fun x ↦ f x + g x) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hjk)).contDiffAt
      (hg.1.of_le (by exact_mod_cast hjk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf x) (hCg x))

/-- Closure of `IsContDiffBoundedVal k` under addition. -/
theorem IsContDiffBoundedVal.add {k : ℕ} {f g : E → F} (hf : IsContDiffBoundedVal k f)
    (hg : IsContDiffBoundedVal k g) : IsContDiffBoundedVal k (fun x ↦ f x + g x) := by
  rw [isContDiffBoundedVal_iff_isContDiffBounded_and_bounded] at hf hg ⊢
  obtain ⟨hf1, ⟨Cf, hCf⟩⟩ := hf; obtain ⟨hg1, ⟨Cg, hCg⟩⟩ := hg
  exact ⟨hf1.add hg1, ⟨Cf + Cg, fun x ↦ (norm_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩⟩

/-- Closure of `IsContDiffBounded k` under scalar multiplication. -/
theorem IsContDiffBounded.smul {k : ℕ} (c : ℝ) {f : E → F} (hf : IsContDiffBounded k f) :
    IsContDiffBounded k (fun x ↦ c • f x) := by
  refine ⟨hf.1.const_smul c, fun j hj1 hjk ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 j hj1 hjk; refine ⟨|c| * C, fun x ↦ ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hf.1.of_le (by exact_mod_cast hjk)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- Closure of `IsContDiffBoundedVal k` under scalar multiplication. -/
theorem IsContDiffBoundedVal.smul {k : ℕ} (c : ℝ) {f : E → F} (hf : IsContDiffBoundedVal k f) :
    IsContDiffBoundedVal k (fun x ↦ c • f x) := by
  rw [isContDiffBoundedVal_iff_isContDiffBounded_and_bounded] at hf ⊢; obtain ⟨hf1, ⟨C, hC⟩⟩ := hf
  exact ⟨hf1.smul c, ⟨|c| * C, fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩⟩

/-- Closure of `IsContDiffBounded k` under negation. -/
theorem IsContDiffBounded.neg {k : ℕ} {f : E → F} (hf : IsContDiffBounded k f) :
    IsContDiffBounded k (fun x ↦ -f x) := by simpa using hf.smul (-1 : ℝ)

/-- Closure of `IsContDiffBounded k` under subtraction. -/
theorem IsContDiffBounded.sub {k : ℕ} {f g : E → F} (hf : IsContDiffBounded k f)
    (hg : IsContDiffBounded k g) : IsContDiffBounded k (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Homogeneous $C^k_b$ derivative seminorm $\sup_{1 \le j \le k} \sup_{x \in E} \|D^j f(x)\|$. -/
def contDiffBoundedSeminorm (k : ℕ) (f : E → F) : ℝ :=
  (Finset.Icc 1 k).fold max 0 (fun j ↦ sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖))

theorem contDiffBoundedSeminorm_def (k : ℕ) (f : E → F) :
    contDiffBoundedSeminorm k f = (Finset.Icc 1 k).fold max 0
      (fun j ↦ sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖)) := by
  rw [contDiffBoundedSeminorm]

/-- Inhomogeneous $C^k_b$ norm $\sup_{0 \le j \le k} \sup_{x \in E} \|D^j f(x)\|$. -/
def contDiffBoundedNorm (k : ℕ) (f : E → F) : ℝ :=
  (Finset.Icc 0 k).fold max 0 (fun j ↦ sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖))

theorem contDiffBoundedNorm_def (k : ℕ) (f : E → F) :
    contDiffBoundedNorm k f = (Finset.Icc 0 k).fold max 0
      (fun j ↦ sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖)) := by
  rw [contDiffBoundedNorm]

@[simp]
theorem contDiffBoundedSeminorm_zero_left (f : E → F) : contDiffBoundedSeminorm 0 f = 0 := by
  simp [contDiffBoundedSeminorm_def]

/-- Nonnegativity of `contDiffBoundedSeminorm k f`. -/
theorem contDiffBoundedSeminorm_nonneg (k : ℕ) (f : E → F) : 0 ≤ contDiffBoundedSeminorm k f := by
  rw [contDiffBoundedSeminorm_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- Nonnegativity of `contDiffBoundedNorm k f`. -/
theorem contDiffBoundedNorm_nonneg (k : ℕ) (f : E → F) : 0 ≤ contDiffBoundedNorm k f := by
  rw [contDiffBoundedNorm_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- Upper bound criterion for `contDiffBoundedSeminorm k f`. -/
theorem contDiffBoundedSeminorm_le_iff {k : ℕ} {f : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hf : IsContDiffBounded k f) :
    contDiffBoundedSeminorm k f ≤ M ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
  rw [contDiffBoundedSeminorm_def, Finset.fold_max_le]
  refine ⟨fun ⟨_, h⟩ j hj1 hjk x ↦ ?_, fun h ↦ ⟨hM, fun j hj ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := hf.2 j hj1 hjk
    have hb : BddAbove (Set.range fun z : E ↦ ‖iteratedFDeriv ℝ j f z‖) :=
      ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
    exact (le_csSup hb ⟨x, rfl⟩).trans (h j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩))
  · rw [Finset.mem_Icc] at hj
    exact Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h j hj.1 hj.2 x) hM

/-- Pointwise bound `‖iteratedFDeriv ℝ j f x‖ ≤ contDiffBoundedSeminorm k f` for `1 ≤ j ≤ k`. -/
theorem norm_iteratedFDeriv_le_contDiffBoundedSeminorm {k j : ℕ} {f : E → F}
    (hf : IsContDiffBounded k f) (hj1 : 1 ≤ j) (hjk : j ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ contDiffBoundedSeminorm k f :=
  ((contDiffBoundedSeminorm_le_iff (contDiffBoundedSeminorm_nonneg k f) hf).mp le_rfl) j hj1 hjk x

/-- Pointwise bound `‖iteratedFDeriv ℝ j f x‖ ≤ contDiffBoundedNorm k f` for `j ≤ k`. -/
theorem norm_iteratedFDeriv_le_contDiffBoundedNorm {k j : ℕ} {f : E → F}
    (hf : IsContDiffBoundedVal k f) (hjk : j ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ contDiffBoundedNorm k f := by
  obtain ⟨C, hC⟩ := hf.2 j hjk
  have hb : BddAbove (Set.range fun z : E ↦ ‖iteratedFDeriv ℝ j f z‖) :=
    ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
  rw [contDiffBoundedNorm_def, Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjk⟩, le_csSup hb ⟨x, rfl⟩⟩

/-- Pointwise value bound `‖f x‖ ≤ contDiffBoundedNorm k f` under `IsContDiffBoundedVal k f`. -/
theorem norm_apply_le_contDiffBoundedNorm {k : ℕ} {f : E → F}
    (hf : IsContDiffBoundedVal k f) (x : E) : ‖f x‖ ≤ contDiffBoundedNorm k f := by
  simpa [norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_le_contDiffBoundedNorm hf (Nat.zero_le k) x

/-- Monotonicity of `contDiffBoundedSeminorm` in the order `m ≤ k`. -/
theorem contDiffBoundedSeminorm_mono {m k : ℕ} {f : E → F} (hmk : m ≤ k) :
    contDiffBoundedSeminorm m f ≤ contDiffBoundedSeminorm k f := by
  rw [contDiffBoundedSeminorm_def, Finset.fold_max_le]
  refine ⟨contDiffBoundedSeminorm_nonneg k f, fun j hj ↦ ?_⟩
  rw [Finset.mem_Icc] at hj; rw [contDiffBoundedSeminorm_def, Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans hmk⟩, le_rfl⟩

/-- `contDiffBoundedSeminorm k f ≤ contDiffBoundedNorm k f`. -/
theorem contDiffBoundedSeminorm_le_contDiffBoundedNorm (k : ℕ) (f : E → F) :
    contDiffBoundedSeminorm k f ≤ contDiffBoundedNorm k f := by
  rw [contDiffBoundedSeminorm_def, Finset.fold_max_le]
  refine ⟨contDiffBoundedNorm_nonneg k f, fun j hj ↦ ?_⟩
  rw [Finset.mem_Icc] at hj; rw [contDiffBoundedNorm_def, Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj.2⟩, le_rfl⟩

/-- Operator-norm equality between `fderiv ℝ f` and `iteratedFDeriv ℝ 1 f`. -/
theorem norm_fderiv_one_eq_norm_iteratedFDeriv (f : E → F) (x : E) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ :=
  (norm_iteratedFDeriv_one (𝕜 := ℝ) (x := x) f).symm

/-- Operator-norm equality between nested `fderiv` of order `2` and `iteratedFDeriv ℝ 2`. -/
theorem norm_fderiv_two_eq_norm_iteratedFDeriv (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f), norm_iteratedFDeriv_fderiv]

/-- Operator-norm equality between nested `fderiv` of order `3` and `iteratedFDeriv ℝ 3`. -/
theorem norm_fderiv_three_eq_norm_iteratedFDeriv (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  rw [norm_fderiv_two_eq_norm_iteratedFDeriv (fderiv ℝ f) x, norm_iteratedFDeriv_fderiv]

/-- Operator-norm equality between nested `fderiv` of order `4` and `iteratedFDeriv ℝ 4`. -/
theorem norm_fderiv_four_eq_norm_iteratedFDeriv (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x‖ = ‖iteratedFDeriv ℝ 4 f x‖ := by
  rw [norm_fderiv_three_eq_norm_iteratedFDeriv (fderiv ℝ f) x, norm_iteratedFDeriv_fderiv]

/-- Uniform bound on `‖fderiv ℝ f x‖` by `contDiffBoundedSeminorm k f` (`1 ≤ k`). -/
theorem norm_fderiv_le_contDiffBoundedSeminorm {k : ℕ} {f : E → F}
    (hf : IsContDiffBounded k f) (hk : 1 ≤ k) (x : E) :
    ‖fderiv ℝ f x‖ ≤ contDiffBoundedSeminorm k f :=
  (norm_fderiv_one_eq_norm_iteratedFDeriv f x).trans_le
    (norm_iteratedFDeriv_le_contDiffBoundedSeminorm hf le_rfl hk x)

/-- Uniform bound on `‖fderiv ℝ (fderiv ℝ f) x‖` by `contDiffBoundedSeminorm k f` (`2 ≤ k`). -/
theorem norm_fderiv_two_le_contDiffBoundedSeminorm {k : ℕ} {f : E → F}
    (hf : IsContDiffBounded k f) (hk : 2 ≤ k) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ contDiffBoundedSeminorm k f :=
  (norm_fderiv_two_eq_norm_iteratedFDeriv f x).trans_le
    (norm_iteratedFDeriv_le_contDiffBoundedSeminorm hf (by norm_num) hk x)

/-- Uniform bound on `‖D³f(x)‖` by `contDiffBoundedSeminorm k f` (`3 ≤ k`). -/
theorem norm_fderiv_three_le_contDiffBoundedSeminorm {k : ℕ} {f : E → F}
    (hf : IsContDiffBounded k f) (hk : 3 ≤ k) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ contDiffBoundedSeminorm k f :=
  (norm_fderiv_three_eq_norm_iteratedFDeriv f x).trans_le
    (norm_iteratedFDeriv_le_contDiffBoundedSeminorm hf (by norm_num) hk x)

/-- Uniform bound on `‖D⁴f(x)‖` by `contDiffBoundedSeminorm k f` (`4 ≤ k`). -/
theorem norm_fderiv_four_le_contDiffBoundedSeminorm {k : ℕ} {f : E → F}
    (hf : IsContDiffBounded k f) (hk : 4 ≤ k) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x‖ ≤ contDiffBoundedSeminorm k f :=
  (norm_fderiv_four_eq_norm_iteratedFDeriv f x).trans_le
    (norm_iteratedFDeriv_le_contDiffBoundedSeminorm hf (by norm_num) hk x)

/-- Subadditivity of `contDiffBoundedSeminorm k` on `IsContDiffBounded k`. -/
theorem contDiffBoundedSeminorm_add_le {k : ℕ} {f g : E → F}
    (hf : IsContDiffBounded k f) (hg : IsContDiffBounded k g) :
    contDiffBoundedSeminorm k (fun x ↦ f x + g x) ≤
      contDiffBoundedSeminorm k f + contDiffBoundedSeminorm k g := by
  rw [contDiffBoundedSeminorm_le_iff
    (add_nonneg (contDiffBoundedSeminorm_nonneg k f) (contDiffBoundedSeminorm_nonneg k g))
    (hf.add hg)]
  intro j hj1 hjk x
  rw [show (fun x ↦ f x + g x) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hjk)).contDiffAt
      (hg.1.of_le (by exact_mod_cast hjk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_iteratedFDeriv_le_contDiffBoundedSeminorm hf hj1 hjk x)
    (norm_iteratedFDeriv_le_contDiffBoundedSeminorm hg hj1 hjk x))

/-- Subadditivity of `contDiffBoundedNorm k` on `IsContDiffBoundedVal k`. -/
theorem contDiffBoundedNorm_add_le {k : ℕ} {f g : E → F}
    (hf : IsContDiffBoundedVal k f) (hg : IsContDiffBoundedVal k g) :
    contDiffBoundedNorm k (fun x ↦ f x + g x) ≤
      contDiffBoundedNorm k f + contDiffBoundedNorm k g := by
  have hnn : 0 ≤ contDiffBoundedNorm k f + contDiffBoundedNorm k g :=
    add_nonneg (contDiffBoundedNorm_nonneg k f) (contDiffBoundedNorm_nonneg k g)
  rw [contDiffBoundedNorm_def, Finset.fold_max_le]
  refine ⟨hnn, fun j hj ↦ Real.sSup_le ?_ hnn⟩
  rw [Finset.mem_Icc] at hj; rintro _ ⟨x, rfl⟩; dsimp only
  rw [show (fun x ↦ f x + g x) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hj.2)).contDiffAt
      (hg.1.of_le (by exact_mod_cast hj.2)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_iteratedFDeriv_le_contDiffBoundedNorm hf hj.2 x)
    (norm_iteratedFDeriv_le_contDiffBoundedNorm hg hj.2 x))

private lemma fold_max_mul_nonneg {α : Type*} (s : Finset α) {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) :
    s.fold max 0 (fun j ↦ c * g j) = c * s.fold max 0 g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, mul_max_of_nonneg _ _ hc]

private lemma iteratedFDeriv_smul_field_eq (c : ℝ) (j : ℕ) (f : E → F) (x : E) :
    iteratedFDeriv ℝ j (fun z ↦ c • f z) x = c • iteratedFDeriv ℝ j f x := by
  induction j generalizing x with
  | zero => ext m; simp
  | succ n ih =>
    ext m
    rw [iteratedFDeriv_succ_apply_left, smul_apply, iteratedFDeriv_succ_apply_left,
      show iteratedFDeriv ℝ n (fun z ↦ c • f z) = c • iteratedFDeriv ℝ n f from funext (ih ·),
      fderiv_const_smul_field (𝕜 := ℝ) (f := iteratedFDeriv ℝ n f) c]
    rfl

private lemma sSup_range_norm_iteratedFDeriv_smul (c : ℝ) (j : ℕ) (f : E → F) :
    sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ c • f z) x‖) =
      |c| * sSup (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖) := by
  have hr : (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ c • f z) x‖) =
      |c| • Set.range (fun x : E ↦ ‖iteratedFDeriv ℝ j f x‖) := by
    ext y; simp [iteratedFDeriv_smul_field_eq, norm_smul, Set.mem_smul_set]
  rw [hr, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Absolute scalar homogeneity of `contDiffBoundedSeminorm k f` (unconditional in `f`). -/
theorem contDiffBoundedSeminorm_smul (k : ℕ) (c : ℝ) (f : E → F) :
    contDiffBoundedSeminorm k (fun x ↦ c • f x) = |c| * contDiffBoundedSeminorm k f := by
  rw [contDiffBoundedSeminorm_def, contDiffBoundedSeminorm_def]
  simp_rw [sSup_range_norm_iteratedFDeriv_smul]
  exact fold_max_mul_nonneg (Finset.Icc 1 k) (abs_nonneg c) _

/-- Absolute scalar homogeneity of `contDiffBoundedNorm k f` (unconditional in `f`). -/
theorem contDiffBoundedNorm_smul (k : ℕ) (c : ℝ) (f : E → F) :
    contDiffBoundedNorm k (fun x ↦ c • f x) = |c| * contDiffBoundedNorm k f := by
  rw [contDiffBoundedNorm_def, contDiffBoundedNorm_def]
  simp_rw [sSup_range_norm_iteratedFDeriv_smul]
  exact fold_max_mul_nonneg (Finset.Icc 0 k) (abs_nonneg c) _

end ContDiffBounded

/-! ### 2. Polynomial-growth $C^1_q(E; F)$ class and segment mean-value bounds -/

section PolyGrowth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomial-growth first-derivative class $C^1_q(E; F)$: `ContDiff ℝ 1 f` together with a
uniform polynomial bound `‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ q)` on `E`. -/
def IsContDiffPolyGrowth (q : ℕ) (f : E → F) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ q)

theorem isContDiffPolyGrowth_def (q : ℕ) (f : E → F) :
    IsContDiffPolyGrowth q f ↔
      ContDiff ℝ 1 f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ q) := by
  rw [IsContDiffPolyGrowth]

@[simp, grind =]
theorem isContDiffPolyGrowth_iff (q : ℕ) (f : E → F) :
    IsContDiffPolyGrowth q f ↔
      ContDiff ℝ 1 f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖ ^ q) := by
  rw [IsContDiffPolyGrowth]

/-- Every `IsContDiffBounded k f` (`1 ≤ k`) belongs to `IsContDiffPolyGrowth q f` for every `q`. -/
theorem IsContDiffBounded.isContDiffPolyGrowth {k : ℕ} {f : E → F}
    (hf : IsContDiffBounded k f) (hk : 1 ≤ k) (q : ℕ) : IsContDiffPolyGrowth q f := by
  refine ⟨hf.1.of_le (by exact_mod_cast hk), contDiffBoundedSeminorm k f,
    contDiffBoundedSeminorm_nonneg k f, fun x ↦ ?_⟩
  exact (by simpa using norm_fderiv_le_contDiffBoundedSeminorm hf hk x :
    ‖fderiv ℝ f x‖ ≤ contDiffBoundedSeminorm k f * 1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) q))
        (contDiffBoundedSeminorm_nonneg k f))

/-- Closure of `IsContDiffPolyGrowth q` under addition. -/
theorem IsContDiffPolyGrowth.add {q : ℕ} {f g : E → F}
    (hf : IsContDiffPolyGrowth q f) (hg : IsContDiffPolyGrowth q g) :
    IsContDiffPolyGrowth q (fun x ↦ f x + g x) := by
  obtain ⟨hf1, Cf, hCf0, hCf⟩ := hf; obtain ⟨hg1, Cg, hCg0, hCg⟩ := hg
  refine ⟨hf1.add hg1, Cf + Cg, add_nonneg hCf0 hCg0, fun x ↦ ?_⟩
  rw [fderiv_fun_add (hf1.differentiable one_ne_zero x) (hg1.differentiable one_ne_zero x), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hCf x) (hCg x))

/-- Closure of `IsContDiffPolyGrowth q` under scalar multiplication. -/
theorem IsContDiffPolyGrowth.smul {q : ℕ} (c : ℝ) {f : E → F} (hf : IsContDiffPolyGrowth q f) :
    IsContDiffPolyGrowth q (fun x ↦ c • f x) := by
  obtain ⟨hf1, C, hC0, hC⟩ := hf
  refine ⟨hf1.const_smul c, |c| * C, mul_nonneg (abs_nonneg c) hC0, fun x ↦ ?_⟩
  have hfderiv : fderiv ℝ (fun z ↦ c • f z) x = c • fderiv ℝ f x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x
  rw [hfderiv, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- Closure of `IsContDiffPolyGrowth q` under negation. -/
theorem IsContDiffPolyGrowth.neg {q : ℕ} {f : E → F} (hf : IsContDiffPolyGrowth q f) :
    IsContDiffPolyGrowth q (fun x ↦ -f x) := by simpa using hf.smul (-1 : ℝ)

/-- Closure of `IsContDiffPolyGrowth q` under subtraction. -/
theorem IsContDiffPolyGrowth.sub {q : ℕ} {f g : E → F}
    (hf : IsContDiffPolyGrowth q f) (hg : IsContDiffPolyGrowth q g) :
    IsContDiffPolyGrowth q (fun x ↦ f x - g x) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- **Quantitative polynomial-growth mean-value difference bound (`max` form)**: if `f : E → F` is
Fréchet differentiable and `‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)` everywhere (`0 ≤ C`), then
`‖f x - f y‖ ≤ C * (1 + max ‖x‖ ‖y‖ ^ q) * ‖x - y‖` for all `x y : E`. -/
theorem norm_sub_le_max_of_norm_fderiv_poly_growth {f : E → F} {C : ℝ} {q : ℕ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (hbound : ∀ z : E, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)) (x y : E) :
    ‖f x - f y‖ ≤ C * (1 + max ‖x‖ ‖y‖ ^ q) * ‖x - y‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z) ?_
    (convex_segment y x) (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hnorm_z : ‖a • y + b • x‖ ≤ max ‖x‖ ‖y‖ :=
    (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hpow : ‖a • y + b • x‖ ^ q ≤ max ‖x‖ ‖y‖ ^ q := pow_le_pow_left₀ (norm_nonneg _) hnorm_z q
  exact (hbound _).trans (by gcongr)

/-- **Quantitative polynomial-growth mean-value difference bound (sum-of-norms form)**: if
`f : E → F` is Fréchet differentiable and `‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)` (`0 ≤ C`), then
`‖f x - f y‖ ≤ C * (1 + (‖x‖ + ‖y‖) ^ q) * ‖x - y‖`. -/
theorem norm_sub_le_of_norm_fderiv_poly_growth {f : E → F} {C : ℝ} {q : ℕ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (hbound : ∀ z : E, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)) (x y : E) :
    ‖f x - f y‖ ≤ C * (1 + (‖x‖ + ‖y‖) ^ q) * ‖x - y‖ := by
  have hpow : max ‖x‖ ‖y‖ ^ q ≤ (‖x‖ + ‖y‖) ^ q :=
    pow_le_pow_left₀ (le_trans (norm_nonneg x) (le_max_left _ _))
      (max_le (le_add_of_nonneg_right (norm_nonneg y)) (le_add_of_nonneg_left (norm_nonneg x))) q
  exact (norm_sub_le_max_of_norm_fderiv_poly_growth hf hC hbound x y).trans (by gcongr)

/-- **Quantitative polynomial-growth mean-value difference bound (separated-powers form)**: if
`f : E → F` is Fréchet differentiable and `‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)` (`0 ≤ C`), then
`‖f x - f y‖ ≤ C * (1 + 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q)) * ‖x - y‖`. -/
theorem norm_sub_le_two_pow_of_norm_fderiv_poly_growth {f : E → F} {C : ℝ} {q : ℕ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (hbound : ∀ z : E, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)) (x y : E) :
    ‖f x - f y‖ ≤ C * (1 + 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q)) * ‖x - y‖ := by
  have h2 : (‖x‖ + ‖y‖) ^ q ≤ 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q) :=
    (add_pow_le (norm_nonneg x) (norm_nonneg y) q).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le q 1))
        (add_nonneg (pow_nonneg (norm_nonneg x) q) (pow_nonneg (norm_nonneg y) q)))
  exact (norm_sub_le_of_norm_fderiv_poly_growth hf hC hbound x y).trans (by gcongr)

/-- **Radial polynomial growth of `‖f x‖`**: if `f : E → F` is Fréchet differentiable and
`‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)` (`0 ≤ C`), then
`‖f x‖ ≤ ‖f 0‖ + C * (1 + ‖x‖ ^ q) * ‖x‖` for all `x : E`. -/
theorem norm_le_of_norm_fderiv_poly_growth {f : E → F} {C : ℝ} {q : ℕ}
    (hf : Differentiable ℝ f) (hC : 0 ≤ C)
    (hbound : ∀ z : E, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖ ^ q)) (x : E) :
    ‖f x‖ ≤ ‖f 0‖ + C * (1 + ‖x‖ ^ q) * ‖x‖ := by
  have hsub := norm_sub_le_max_of_norm_fderiv_poly_growth hf hC hbound x 0
  rw [norm_zero, max_eq_left (norm_nonneg x), sub_zero] at hsub
  exact (by rw [add_sub_cancel] : ‖f x‖ = ‖f 0 + (f x - f 0)‖).trans_le
    ((norm_add_le _ _).trans (add_le_add_right hsub _))

/-- Existential difference bound extracted directly from `IsContDiffPolyGrowth q f`. -/
theorem IsContDiffPolyGrowth.exists_norm_sub_le {q : ℕ} {f : E → F}
    (hf : IsContDiffPolyGrowth q f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E,
      ‖f x - f y‖ ≤ C * (1 + max ‖x‖ ‖y‖ ^ q) * ‖x - y‖ ∧
        ‖f x - f y‖ ≤ C * (1 + (‖x‖ + ‖y‖) ^ q) * ‖x - y‖ := by
  obtain ⟨hf1, C, hC0, hC⟩ := hf; have hdiff := hf1.differentiable one_ne_zero
  exact ⟨C, hC0, fun x y ↦ ⟨norm_sub_le_max_of_norm_fderiv_poly_growth hdiff hC0 hC x y,
    norm_sub_le_of_norm_fderiv_poly_growth hdiff hC0 hC x y⟩⟩

/-- Existential radial growth bound extracted directly from `IsContDiffPolyGrowth q f`. -/
theorem IsContDiffPolyGrowth.exists_norm_le {q : ℕ} {f : E → F} (hf : IsContDiffPolyGrowth q f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ ‖f 0‖ + C * (1 + ‖x‖ ^ q) * ‖x‖ := by
  obtain ⟨hf1, C, hC0, hC⟩ := hf
  exact ⟨C, hC0, norm_le_of_norm_fderiv_poly_growth (hf1.differentiable one_ne_zero) hC0 hC⟩

end PolyGrowth

/-! ### 3. Third-order Fréchet Taylor remainder `taylorRemainder3` -/

section TaylorRemainder3API

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Third-order Fréchet Taylor remainder of `f : E → F` at base point `x` and increment `h`:
`f (x + h) - f x - fderiv ℝ f x h - (1 / 2) • D²f(x)(h, h) - (1 / 6) • D³f(x)(h, h, h)`. -/
def taylorRemainder3 (f : E → F) (x h : E) : F :=
  f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h -
    (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h

theorem taylorRemainder3_def (f : E → F) (x h : E) :
    taylorRemainder3 f x h =
      f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h := by rw [taylorRemainder3]

@[simp high, grind =]
theorem taylorRemainder3_zero_right (f : E → F) (x : E) : taylorRemainder3 f x 0 = 0 := by
  simp [taylorRemainder3_def]

@[simp high]
theorem taylorRemainder3_const (c : F) (x h : E) : taylorRemainder3 (fun _ : E ↦ c) x h = 0 := by
  have h1 : fderiv ℝ (fun _ : E ↦ c) = fun _ : E ↦ (0 : E →L[ℝ] F) := by ext z v; simp
  have h2 : fderiv ℝ (fderiv ℝ (fun _ : E ↦ c)) = fun _ : E ↦ (0 : E →L[ℝ] E →L[ℝ] F) := by
    rw [h1]; ext z u v; simp
  rw [taylorRemainder3_def, h2, h1]; simp

@[simp, grind =]
theorem taylorRemainder3_apply (f : E → F) (x h : E) :
    taylorRemainder3 f x h =
      f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h -
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h := by rw [taylorRemainder3]

/-- Exact third-order Fréchet Taylor expansion identity. -/
theorem eq_add_fderiv_add_half_fderiv_two_add_sixth_fderiv_three_add_taylorRemainder3
    (f : E → F) (x h : E) :
    f (x + h) =
      f x + fderiv ℝ f x h + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x h h +
        (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h +
          taylorRemainder3 f x h := by rw [taylorRemainder3_def]; abel

/-- Scalar-valued third-order Fréchet Taylor expansion identity. -/
theorem eq_add_fderiv_add_half_fderiv_two_add_sixth_fderiv_three_add_taylorRemainder3_real
    (f : E → ℝ) (x h : E) :
    f (x + h) =
      f x + fderiv ℝ f x h + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x h h +
        (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h + taylorRemainder3 f x h := by
  rw [eq_add_fderiv_add_half_fderiv_two_add_sixth_fderiv_three_add_taylorRemainder3 f x h,
    smul_eq_mul, smul_eq_mul]

/-- Exact algebraic bridge between `ContDiff.taylorRemainder2` and `ContDiff.taylorRemainder3`. -/
theorem taylorRemainder2_eq_sixth_fderiv_three_add_taylorRemainder3 (f : E → F) (x h : E) :
    taylorRemainder2 f x h =
      (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h + taylorRemainder3 f x h := by
  rw [taylorRemainder3_def, taylorRemainder2_def]; abel

/-- Equivalent subtraction form of `taylorRemainder3` in terms of `taylorRemainder2`. -/
theorem taylorRemainder3_eq_taylorRemainder2_sub (f : E → F) (x h : E) :
    taylorRemainder3 f x h =
      taylorRemainder2 f x h - (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h := by
  rw [taylorRemainder2_eq_sixth_fderiv_three_add_taylorRemainder3]; abel

/-- Additivity of `ContDiff.taylorRemainder3` for functions that are `C³` at `x`. -/
theorem taylorRemainder3_add {f g : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (hg : ContDiffAt ℝ 3 g x) (h : E) :
    taylorRemainder3 (fun z ↦ f z + g z) x h =
      taylorRemainder3 f x h + taylorRemainder3 g x h := by
  have hfg1 : fderiv ℝ (fun z ↦ f z + g z) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [(hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num),
      (hg.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)] with z hfz hgz
    exact fderiv_fun_add hfz hgz
  have hfg2 : fderiv ℝ (fderiv ℝ (fun z ↦ f z + g z)) =ᶠ[𝓝 x]
      fun z ↦ fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr hfg1,
      ((hf.fderiv_right (m := 2) (by norm_num)).eventually (by simp)).mono
        fun _ hz ↦ hz.differentiableAt (by norm_num),
      ((hg.fderiv_right (m := 2) (by norm_num)).eventually (by simp)).mono
        fun _ hz ↦ hz.differentiableAt (by norm_num)] with z heq hfz hgz
    rw [heq.fderiv_eq, fderiv_fun_add hfz hgz]
  have hf3x := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have hg3x := ((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  rw [taylorRemainder3_eq_taylorRemainder2_sub, taylorRemainder3_eq_taylorRemainder2_sub,
    taylorRemainder3_eq_taylorRemainder2_sub,
    taylorRemainder2_add (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) h,
    hfg2.fderiv_eq, fderiv_fun_add hf3x hg3x]
  simp only [add_apply, smul_add]; abel

/-- Scalar homogeneity of `ContDiff.taylorRemainder3`. -/
theorem taylorRemainder3_smul (c : ℝ) (f : E → F) (x h : E) :
    taylorRemainder3 (fun z ↦ c • f z) x h = c • taylorRemainder3 f x h := by
  have h1 : fderiv ℝ (fun z ↦ c • f z) = c • fderiv ℝ f := fderiv_const_smul_field (f := f) c
  have h2 : fderiv ℝ (fderiv ℝ (fun z ↦ c • f z)) = c • fderiv ℝ (fderiv ℝ f) := by
    rw [h1]; exact fderiv_const_smul_field (f := fderiv ℝ f) c
  have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z ↦ c • f z))) x =
      c • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x := by
    rw [h2, fderiv_const_smul_field (f := fderiv ℝ (fderiv ℝ f)) c, Pi.smul_apply]
  rw [taylorRemainder3_eq_taylorRemainder2_sub, taylorRemainder3_eq_taylorRemainder2_sub,
    taylorRemainder2_smul, h3]
  simp only [smul_apply, smul_sub, smul_comm c (1 / 6 : ℝ)]

end TaylorRemainder3API

/-! ### 4. Cubic integral remainder, fourth-order differences, and sharp $1 / 24$ bound -/

section TaylorRemainder3Bounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma iteratedFDeriv_three_apply (f : E → F) (z : E) (m : Fin 3 → E) :
    iteratedFDeriv ℝ 3 f z m =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl

private lemma integral_one_sub_sq_unit : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s - s ^ 2 + s ^ 3 / 3) ((1 - t) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    convert (h1.sub h2).add h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2).intervalIntegrable 0 1)]
  norm_num

private lemma integral_one_sub_sq_mul_id_unit :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * t = 1 / 12 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - 2 * s ^ 3 / 3 + s ^ 4 / 4)
        ((1 - t) ^ 2 * t) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3 / 3) (2 * t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).const_mul 2).div_const 3 using 1; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (t ^ 3) t := by
      convert (hasDerivAt_pow 4 t).div_const 4 using 1; ring
    convert (h2.sub h3).add h4 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2 * t).intervalIntegrable 0 1)]
  norm_num

private lemma norm_quadlin_apply_le
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) (v u₁ u₂ u₃ : E) :
    ‖D v u₁ u₂ u₃‖ ≤ ‖D‖ * ‖v‖ * ‖u₁‖ * ‖u₂‖ * ‖u₃‖ := by
  have h2 : ‖D v u₁‖ ≤ ‖D‖ * ‖v‖ * ‖u₁‖ :=
    ((D v).le_opNorm u₁).trans (mul_le_mul_of_nonneg_right (D.le_opNorm v) (norm_nonneg u₁))
  have h3 : ‖D v u₁ u₂‖ ≤ ‖D‖ * ‖v‖ * ‖u₁‖ * ‖u₂‖ :=
    ((D v u₁).le_opNorm u₂).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u₂))
  exact ((D v u₁ u₂).le_opNorm u₃).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg u₃))

private lemma continuous_fderiv_three {f : E → F} (hf : ContDiff ℝ 3 f) :
    Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) :=
  (((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous

private lemma continuous_fderiv_four {f : E → F} (hf : ContDiff ℝ 4 f) :
    Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f)))) :=
  ((((hf.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
    (by norm_num)).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
    (by norm_num)).continuous

/-- **Exact cubic integral representation of `ContDiff.taylorRemainder2`** for a `C³` map
`f : E → F` into a complete normed space `F`:
`taylorRemainder2 f x h = (1 / 2) • ∫ t in 0..1, (1 - t) ^ 2 • D³f(x + t • h)(h, h, h)`. -/
theorem taylorRemainder2_eq_integral_three [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 3 f)
    (x h : E) :
    taylorRemainder2 f x h =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + t • h) h h h := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := f) (x := x) (y := h)
    (fun t _ ↦ hf.contDiffAt)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply] at hT
  have hcongr :
      (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (x + t • h) (fun _ ↦ h)) =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + t • h) h h h :=
    intervalIntegral.integral_congr fun t _ ↦
      congrArg ((1 - t) ^ 2 • ·) (iteratedFDeriv_three_apply f (x + t • h) (fun _ ↦ h))
  rw [hcongr] at hT; rw [taylorRemainder2_def, hT, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]; abel

/-- **Exact integral representation of `ContDiff.taylorRemainder3`** via third-derivative
oscillation for a `C³` map `f : E → F` into a complete normed space `F`. -/
theorem taylorRemainder3_eq_integral_three_sub [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ 3 f) (x h : E) :
    taylorRemainder3 f x h =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 •
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + t • h) h h h -
            fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h) := by
  rw [taylorRemainder3_eq_taylorRemainder2_sub, taylorRemainder2_eq_integral_three hf x h]
  have hcont3 : Continuous (fun t : ℝ ↦
      (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + t • h) h h h) := by
    have hc := (continuous_fderiv_three hf).comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • h)
    have hev1 := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] F) h).continuous.comp hc
    have hev2 := (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) h).continuous.comp hev1
    exact (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2).smul
      ((ContinuousLinearMap.apply ℝ F h).continuous.comp hev2)
  have hconst : (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h := by
    rw [intervalIntegral.integral_smul_const, integral_one_sub_sq_unit, smul_smul]; norm_num
  rw [hconst, ← smul_sub, ← intervalIntegral.integral_sub (hcont3.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) ^ 2 • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h).intervalIntegrable 0 1)]
  exact congrArg ((1 / 2 : ℝ) • ·) (intervalIntegral.integral_congr fun t _ ↦ (smul_sub _ _ _).symm)

/-- **Cubic remainder bound in terms of `contDiffBoundedSeminorm 3 f`**: for `IsContDiffBounded 3 f`
into a complete space `F`,
`‖taylorRemainder2 f x h‖ ≤ (1 / 6) * contDiffBoundedSeminorm 3 f * ‖h‖ ^ 3`. -/
theorem norm_taylorRemainder2_le_sixth_of_contDiffBounded [CompleteSpace F] {f : E → F}
    (hf : IsContDiffBounded 3 f) (x h : E) :
    ‖taylorRemainder2 f x h‖ ≤ (1 / 6 : ℝ) * contDiffBoundedSeminorm 3 f * ‖h‖ ^ 3 :=
  norm_taylorRemainder2_le_sixth_of_norm_fderiv_three_le hf.contDiff
    (norm_fderiv_three_le_contDiffBoundedSeminorm hf le_rfl) x h

/-- **Fourth-order fundamental-theorem-of-calculus difference formula for $D^3 f$**: if `f : E → F`
is `C⁴` with complete `F`, then for all `x h u₁ u₂ u₃ : E`,
`D³f(x + h)(u₁, u₂, u₃) - D³f(x)(u₁, u₂, u₃) = ∫ r in 0..1, D⁴f(x + r • h)(h, u₁, u₂, u₃)`. -/
theorem fderiv_three_sub_eq_integral_four [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 4 f)
    (x h u₁ u₂ u₃ : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + h) u₁ u₂ u₃ -
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u₁ u₂ u₃ =
      ∫ r in (0 : ℝ)..1,
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + r • h) h u₁ u₂ u₃ := by
  let L : (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F u₃).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) u₂).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] F) u₁))
  let g : ℝ → F := fun r ↦ L (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + r • h))
  let g' : ℝ → F := fun r ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + r • h) h u₁ u₂ u₃
  have hdiff3 : Differentiable ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) :=
    (((hf.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
      (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hg : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' r) r := fun r _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h r := by
      simpa using ((hasDerivAt_id r).smul_const h).const_add x
    simpa [g, g', L, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt r
      ((hdiff3 (x + r • h)).hasFDerivAt.comp_hasDerivAt r hline)
  have hg'_cont : Continuous g' := by
    have hc := (continuous_fderiv_four hf).comp (by fun_prop : Continuous fun r : ℝ ↦ x + r • h)
    exact L.continuous.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) h).continuous.comp hc)
  simpa [g, g', L] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hg'_cont.intervalIntegrable 0 1)).symm

/-- **Scaled-increment fourth-order difference formula for $D^3 f$** at `x + t • h` relative to
`x`. -/
theorem fderiv_three_add_smul_sub_eq_integral_four [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ 4 f) (x h u₁ u₂ u₃ : E) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + t • h) u₁ u₂ u₃ -
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u₁ u₂ u₃ =
      t • ∫ r in (0 : ℝ)..1,
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + (r * t) • h) h u₁ u₂ u₃ := by
  rw [fderiv_three_sub_eq_integral_four hf x (t • h) u₁ u₂ u₃, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun r _ ↦ by
    simp only [smul_smul, ContinuousLinearMap.map_smul, smul_apply]

/-- **Sharp fourth-order Taylor remainder bound**: if `f : E → F` is `C⁴` with complete `F` and
`‖D⁴f(x + s • h)‖ ≤ M` for all `s ∈ [0, 1]`, then
`‖taylorRemainder3 f x h‖ ≤ (M / 24) * ‖h‖ ^ 4`. -/
theorem norm_taylorRemainder3_le_twentyFourth_of_norm_fderiv_four_le [CompleteSpace F] {f : E → F}
    {M : ℝ} (hf : ContDiff ℝ 4 f) {x h : E}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + s • h)‖ ≤ M) :
    ‖taylorRemainder3 f x h‖ ≤ (M / 24) * ‖h‖ ^ 4 := by
  rw [taylorRemainder3_eq_integral_three_sub (hf.of_le (by norm_num)) x h,
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hosc : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 •
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + t • h) h h h -
            fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h)‖ ≤
        (1 - t) ^ 2 * t * (M * ‖h‖ ^ 4) := fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (1 - t)),
      fderiv_three_add_smul_sub_eq_integral_four hf x h h h h t,
      norm_smul, Real.norm_of_nonneg ht.1.le]
    have hr_le : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + (r * t) • h) h h h h‖ ≤
          M * ‖h‖ ^ 4 := fun r hr ↦ by
      have hrt : r * t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hr.1.le ht.1.le, by nlinarith [hr.2, ht.1, ht.2]⟩
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + (r * t) • h) h h h h‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + (r * t) • h)‖ *
              ‖h‖ * ‖h‖ * ‖h‖ * ‖h‖ := norm_quadlin_apply_le _ h h h h
        _ ≤ M * ‖h‖ * ‖h‖ * ‖h‖ * ‖h‖ := by have hd := hM (r * t) hrt; gcongr
        _ = M * ‖h‖ ^ 4 := by ring
    have hinner :
        ‖∫ r in (0 : ℝ)..1,
            fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (x + (r * t) • h) h h h h‖ ≤
          M * ‖h‖ ^ 4 := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
        (Filter.Eventually.of_forall hr_le) (intervalIntegrable_const (c := M * ‖h‖ ^ 4))
    have ht0 : 0 ≤ t := ht.1.le
    exact (by gcongr : _ ≤ (1 - t) ^ 2 * (t * (M * ‖h‖ ^ 4))).trans_eq (by ring)
  have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + t • h) h h h -
          fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h h h)‖ ≤ (1 / 12 : ℝ) * M * ‖h‖ ^ 4 :=
    (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hosc)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2 * t * (M * ‖h‖ ^ 4)).intervalIntegrable
        0 1)).trans_eq
      (by rw [intervalIntegral.integral_mul_const, integral_one_sub_sq_mul_id_unit]; ring)
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

/-- **Fourth-order Taylor remainder bound in terms of `contDiffBoundedSeminorm 4 f`**: if
`IsContDiffBounded 4 f` with complete `F`, then
`‖taylorRemainder3 f x h‖ ≤ (contDiffBoundedSeminorm 4 f / 24) * ‖h‖ ^ 4`. -/
theorem norm_taylorRemainder3_le_twentyFourth_of_contDiffBounded [CompleteSpace F] {f : E → F}
    (hf : IsContDiffBounded 4 f) (x h : E) :
    ‖taylorRemainder3 f x h‖ ≤ (contDiffBoundedSeminorm 4 f / 24) * ‖h‖ ^ 4 :=
  norm_taylorRemainder3_le_twentyFourth_of_norm_fderiv_four_le hf.contDiff
    (fun s _ ↦ norm_fderiv_four_le_contDiffBoundedSeminorm hf le_rfl (x + s • h))

end TaylorRemainder3Bounds

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses and constant sharpness -/

section Witnesses

/-- **Sharpness witness for the `1 / 24` constant**: `t ↦ t ^ 4` on `ℝ` achieves exact equality
`|taylorRemainder3 (fun t : ℝ ↦ t ^ 4) 0 h| = h ^ 4 = (24 / 24) * |h| ^ 4` for all `h : ℝ`. -/
theorem abs_taylorRemainder3_quartic_witness (h : ℝ) :
    |taylorRemainder3 (fun t : ℝ ↦ t ^ 4) 0 h| = h ^ 4 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 4
  have hf1 : fderiv ℝ f = fun t : ℝ ↦ (4 * t ^ 3) • ContinuousLinearMap.id ℝ ℝ := by
    funext t; ext; have hd : HasDerivAt f (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    simp [hd.hasFDerivAt.fderiv, mul_comm]
  have hf2 : fderiv ℝ (fderiv ℝ f) = fun t : ℝ ↦
      (12 * t ^ 2) • (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := by
    funext t
    have hd : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul 4 using 1; ring
    have hdf : HasDerivAt (fderiv ℝ f) ((12 * t ^ 2) • ContinuousLinearMap.id ℝ ℝ) t := by
      rw [hf1]; simpa using hd.smul_const (ContinuousLinearMap.id ℝ ℝ)
    ext; simp [hdf.hasFDerivAt.fderiv, mul_comm, mul_left_comm]
  have hf3_zero : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 = 0 := by
    let B := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
    have hd : HasDerivAt (fun s : ℝ ↦ 12 * s ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul 12 using 1; norm_num
    have hdf2 : HasDerivAt (fderiv ℝ (fderiv ℝ f)) (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 0 := by
      rw [hf2]; simpa using hd.smul_const B
    rw [hdf2.hasFDerivAt.fderiv]; ext; simp
  have hrem : taylorRemainder3 f 0 h = h ^ 4 := by
    rw [taylorRemainder3_def, hf3_zero, hf2, hf1]; simp [f]
  rw [hrem, abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]

/-- Positive `[Nontrivial]` witness: `Real.sin` belongs to `IsContDiffBoundedVal k` for all `k`. -/
theorem isContDiffBoundedVal_sin (k : ℕ) : IsContDiffBoundedVal k Real.sin := by
  refine ⟨Real.contDiff_sin, fun j _ ↦ ⟨1, fun x ↦ ?_⟩⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_sin_le_one j x

/-- Positive `[Nontrivial]` witness: `Real.sin` belongs to `IsContDiffBoundedVal 4`. -/
theorem isContDiffBoundedVal_four_sin : IsContDiffBoundedVal 4 Real.sin :=
  isContDiffBoundedVal_sin 4

/-- Positive `[Nontrivial]` witness: `Real.sin` is non-constant in `IsContDiffBounded 4`. -/
theorem isContDiffBounded_four_sin :
    IsContDiffBounded 4 Real.sin ∧ Real.sin (Real.pi / 2) ≠ Real.sin 0 :=
  ⟨isContDiffBoundedVal_four_sin.isContDiffBounded, by simp⟩

/-- Positive `[Nontrivial]` witness: `t ↦ t ^ 2` belongs to `IsContDiffPolyGrowth 1`. -/
theorem isContDiffPolyGrowth_one_sq : IsContDiffPolyGrowth 1 (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨by fun_prop, 2, by positivity, fun x ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hf1 : fderiv ℝ (fun t : ℝ ↦ t ^ 2) x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [hd.hasFDerivAt.fderiv, mul_comm]
  rw [hf1, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    pow_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]; linarith [abs_nonneg x]

/-- Negative `[Nontrivial]` witness: `t ↦ t ^ 2` is not in `IsContDiffBounded 1`. -/
theorem not_isContDiffBounded_one_sq : ¬ IsContDiffBounded 1 (fun t : ℝ ↦ t ^ 2) := by
  rintro ⟨_, hb⟩; obtain ⟨C, hC⟩ := hb 1 le_rfl le_rfl
  let x : ℝ := max C 0 + 1
  have hx_pos : 0 < x := by positivity
  have hxC : C < x := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hnorm : ‖iteratedFDeriv ℝ 1 (fun t : ℝ ↦ t ^ 2) x‖ = 2 * x := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, hd.deriv, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hle := hC x; rw [hnorm] at hle; linarith

/-- Combined non-vacuity and strict separation witness on `ℝ`. -/
theorem exists_isContDiffPolyGrowth_and_not_isContDiffBounded :
    (∃ f : ℝ → ℝ, IsContDiffBounded 4 f ∧ f (Real.pi / 2) ≠ f 0) ∧
      ∃ g : ℝ → ℝ, IsContDiffPolyGrowth 1 g ∧ ¬ IsContDiffBounded 1 g :=
  ⟨⟨Real.sin, isContDiffBounded_four_sin⟩,
    ⟨fun t ↦ t ^ 2, isContDiffPolyGrowth_one_sq, not_isContDiffBounded_one_sq⟩⟩

end Witnesses

end ContDiff
