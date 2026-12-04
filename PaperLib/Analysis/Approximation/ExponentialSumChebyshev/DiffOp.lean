/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Real-Rooted Constant-Coefficient Differential Operators and Exponential Sum Spaces

This module defines real-rooted constant-coefficient linear differential operators
`applyDiffFactor α f = f' + α f` and `applyDiffPoly lam f`, the nonlinear exponential-sum family
$$V_n(\mathbb{R}) = \left\{ Y \in C^n(\mathbb{R}) :
  [(D + \lambda_1)\cdots(D + \lambda_n)] Y = 0
  \text{ for some } \lambda_1, \dots, \lambda_n \in \mathbb{R} \right\},$$
uniform approximation and equioscillation predicates on compact intervals `[a, b]`, their bridges
to `C(Set.Icc a b, ℝ)`, `NormedSpace.metricProjSet`, and `Polynomial.IsEquioscillatingOn`, the
generalized Rolle zero-counting theorem, inclusion of `k`-term exponential sums (`k ≤ n`) in
`ExponentialSumSpace n`, and sufficiency of `(n + k + 1)`-point equioscillation for unique best
uniform approximation.

## Main declarations

* `ExponentialSumApprox.applyDiffFactor`, `ExponentialSumApprox.applyDiffPoly`: first-order linear
  differential factors `(D + α) f = f' + α f` and iterated composition over a real root list.
* `ExponentialSumApprox.ExponentialSumSpace`, `ExponentialSumApprox.exponentialSumSubspaceOn`:
  the family `V_n(ℝ)` of `C^n(ℝ)` solutions of real-rooted constant-coefficient homogeneous linear
  ODEs of order `n`, and its restriction to `C(Set.Icc a b, ℝ)`.
* `ExponentialSumApprox.uniformIntervalNorm`, `ExponentialSumApprox.IsBestUniformApprox`,
  `ExponentialSumApprox.IsUniqueBestUniformApprox`, `ExponentialSumApprox.AlternatesAtLeast`:
  uniform norm on `[a, b]`, best/unique best uniform approximation, and equioscillation.
* `ExponentialSumApprox.uniformIntervalNorm_eq_norm_continuousMap`,
  `ExponentialSumApprox.uniformIntervalNorm_restrict_eq_norm`,
  `ExponentialSumApprox.isBestUniformApprox_iff_mem_metricProjSet`,
  `ExponentialSumApprox.isUniqueBestUniformApprox_iff_metricProjSet_eq_singleton`,
  `ExponentialSumApprox.alternatesAtLeast_of_polynomial_isEquioscillatingOn`: bridges to
  `C(Set.Icc a b, ℝ)`, `NormedSpace.metricProjSet`, and `Polynomial.IsEquioscillatingOn`.
* `ExponentialSumApprox.eq_zero_of_weakAlternation_realRootedODE`: generalized Rolle zero-counting
  theorem for real-rooted constant-coefficient linear ODEs.
* `ExponentialSumApprox.mem_exponentialSumSpace_of_sum_exp`: inclusion of `k`-term exponential sums
  (`k ≤ n`) in `ExponentialSumSpace n`.
* `ExponentialSumApprox.uniqueBestUniformApprox_of_alternatesAtLeast`: sufficiency direction of
  the Braess–Rice–Kammler Chebyshev alternation theorem for `ExponentialSumSpace n`.
-/

public section

open Filter Set
open scoped ContDiff Polynomial Topology

namespace ExponentialSumApprox

/-! ### Real-rooted constant-coefficient differential operators -/

/-- The first-order linear differential operator `(D + α) f = deriv f + α * f` on `ℝ → ℝ`. -/
@[expose] noncomputable def applyDiffFactor (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f t + α * f t

theorem applyDiffFactor_def (α : ℝ) (f : ℝ → ℝ) :
    applyDiffFactor α f = fun t ↦ deriv f t + α * f t := rfl

@[simp]
theorem applyDiffFactor_apply (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    applyDiffFactor α f t = deriv f t + α * f t := rfl

@[simp]
theorem applyDiffFactor_zero (α : ℝ) : applyDiffFactor α 0 = 0 := by ext t; simp

/-- Linearity of `applyDiffFactor` under addition of differentiable functions. -/
theorem applyDiffFactor_add {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (α : ℝ) : applyDiffFactor α (f + g) = applyDiffFactor α f + applyDiffFactor α g := by
  ext t; simp only [applyDiffFactor_apply, Pi.add_apply, deriv_add (hf t) (hg t)]; ring

/-- Linearity of `applyDiffFactor` under subtraction of differentiable functions. -/
theorem applyDiffFactor_sub {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (α : ℝ) : applyDiffFactor α (f - g) = applyDiffFactor α f - applyDiffFactor α g := by
  ext t; simp only [applyDiffFactor_apply, Pi.sub_apply, deriv_sub (hf t) (hg t)]; ring

/-- Linearity of `applyDiffFactor` under scalar multiplication of differentiable functions. -/
theorem applyDiffFactor_smul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c α : ℝ) :
    applyDiffFactor α (c • f) = c • applyDiffFactor α f := by
  ext t
  simp only [applyDiffFactor_apply, Pi.smul_apply, smul_eq_mul]
  rw [show deriv (c • f) t = c * deriv f t from deriv_const_mul c (hf t)]
  ring

/-- Regularity drop by one order under `applyDiffFactor`. -/
theorem applyDiffFactor_contDiff {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (α : ℝ) : ContDiff ℝ m (applyDiffFactor α f) :=
  (show ContDiff ℝ ((m : WithTop ℕ∞) + 1) f by simpa using hf).deriv'.add
    (contDiff_const.mul (hf.of_le (Nat.cast_le.mpr (Nat.le_succ m))))

/-- Smoothness preservation under `applyDiffFactor`. -/
theorem applyDiffFactor_contDiff_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (α : ℝ) :
    ContDiff ℝ ∞ (applyDiffFactor α f) :=
  (contDiff_infty_iff_deriv.mp hf).2.add (contDiff_const.mul hf)

/-- Commutativity of first-order differential factors on `C^∞` functions. -/
theorem applyDiffFactor_comm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (α β : ℝ) :
    applyDiffFactor α (applyDiffFactor β f) = applyDiffFactor β (applyDiffFactor α f) := by
  ext t
  have h1 : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp hf).1
  have h2 : Differentiable ℝ (deriv f) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1
  simp only [applyDiffFactor_apply, applyDiffFactor_def]
  rw [deriv_fun_add (h2 t) ((h1 t).const_mul β), deriv_const_mul β (h1 t),
    deriv_fun_add (h2 t) ((h1 t).const_mul α), deriv_const_mul α (h1 t)]; ring

/-- Iterated composition of real-rooted first-order differential factors `D + α` over `lam`. -/
@[expose] noncomputable def applyDiffPoly (lam : List ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  lam.foldl (fun g α ↦ applyDiffFactor α g) f

@[simp]
theorem applyDiffPoly_nil (f : ℝ → ℝ) : applyDiffPoly [] f = f := rfl

@[simp]
theorem applyDiffPoly_cons (α : ℝ) (lam : List ℝ) (f : ℝ → ℝ) :
    applyDiffPoly (α :: lam) f = applyDiffPoly lam (applyDiffFactor α f) := rfl

@[simp]
theorem applyDiffPoly_append (lam₁ lam₂ : List ℝ) (f : ℝ → ℝ) :
    applyDiffPoly (lam₁ ++ lam₂) f = applyDiffPoly lam₂ (applyDiffPoly lam₁ f) :=
  List.foldl_append

@[simp]
theorem applyDiffPoly_zero (lam : List ℝ) : applyDiffPoly lam 0 = 0 := by
  induction lam with | nil => rfl | cons α lam ih => simp [ih]

/-- Smoothness preservation under `applyDiffPoly`. -/
theorem applyDiffPoly_contDiff_infty {lam : List ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (applyDiffPoly lam f) := by
  induction lam generalizing f with | nil => exact hf | cons α lam ih =>
    exact ih (applyDiffFactor_contDiff_infty hf α)

/-- Additivity of `applyDiffPoly` on `C^∞` functions. -/
theorem applyDiffPoly_add {lam : List ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    applyDiffPoly lam (f + g) = applyDiffPoly lam f + applyDiffPoly lam g := by
  induction lam generalizing f g with | nil => rfl | cons α lam ih =>
    simp only [applyDiffPoly_cons]
    rw [applyDiffFactor_add (contDiff_infty_iff_deriv.mp hf).1 (contDiff_infty_iff_deriv.mp hg).1 α]
    exact ih (applyDiffFactor_contDiff_infty hf α) (applyDiffFactor_contDiff_infty hg α)

/-- Subtracting two `C^∞` functions commutes with `applyDiffPoly`. -/
theorem applyDiffPoly_sub {lam : List ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    applyDiffPoly lam (f - g) = applyDiffPoly lam f - applyDiffPoly lam g := by
  induction lam generalizing f g with | nil => rfl | cons α lam ih =>
    simp only [applyDiffPoly_cons]
    rw [applyDiffFactor_sub (contDiff_infty_iff_deriv.mp hf).1 (contDiff_infty_iff_deriv.mp hg).1 α]
    exact ih (applyDiffFactor_contDiff_infty hf α) (applyDiffFactor_contDiff_infty hg α)

/-- Scalar homogeneity of `applyDiffPoly` on `C^∞` functions. -/
theorem applyDiffPoly_smul {lam : List ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    applyDiffPoly lam (c • f) = c • applyDiffPoly lam f := by
  induction lam generalizing f with | nil => rfl | cons α lam ih =>
    simp only [applyDiffPoly_cons]
    rw [applyDiffFactor_smul (contDiff_infty_iff_deriv.mp hf).1 c α]
    exact ih (applyDiffFactor_contDiff_infty hf α)

/-- Permutation invariance of `applyDiffPoly` on `C^∞` functions. -/
theorem applyDiffPoly_perm {lam₁ lam₂ : List ℝ} (hp : lam₁.Perm lam₂) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : applyDiffPoly lam₁ f = applyDiffPoly lam₂ f := by
  induction hp generalizing f with
  | nil => rfl
  | cons α _ ih => exact ih (applyDiffFactor_contDiff_infty hf α)
  | swap α β _ => simp only [applyDiffPoly_cons]; rw [applyDiffFactor_comm hf β α]
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

/-- If one differential factor in `lam` annihilates a smooth function `f`, then so does `lam`. -/
theorem applyDiffPoly_eq_zero_of_mem {lam : List ℝ} {α : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hmem : α ∈ lam) (hzero : applyDiffFactor α f = 0) :
    applyDiffPoly lam f = 0 := by
  rcases List.mem_iff_append.mp hmem with ⟨l₁, l₂, rfl⟩
  rw [applyDiffPoly_perm List.perm_middle hf, applyDiffPoly_cons, hzero, applyDiffPoly_zero]

private lemma contDiff_infty_of_applyDiffFactor_eq {α : ℝ} {f g : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) (hg : ContDiff ℝ ∞ g) (heq : applyDiffFactor α f = g) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]; intro m; induction m with
  | zero => simpa using (contDiff_zero (𝕜 := ℝ)).mpr hf1.continuous
  | succ m ih =>
    have hderiv : deriv f = fun t ↦ g t - α * f t := by
      ext t; have ht := congrFun heq t; simp only [applyDiffFactor_apply] at ht; linarith
    have hsucc : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hf1, fun h ↦ by simp at h, ?_⟩
      rw [hderiv]; exact (hg.of_le (WithTop.coe_le_coe.mpr le_top)).sub (contDiff_const.mul ih)
    simpa using hsucc

/-- Any `C^n(ℝ)` solution of `applyDiffPoly lam Y = 0` (`lam.length = n`) is `C^∞(ℝ)`. -/
theorem contDiff_infty_of_applyDiffPoly_eq_zero {lam : List ℝ} {Y : ℝ → ℝ}
    (hC : ContDiff ℝ lam.length Y) (hode : applyDiffPoly lam Y = 0) : ContDiff ℝ ∞ Y := by
  induction lam generalizing Y with
  | nil => simp only [applyDiffPoly_nil] at hode; subst hode; exact contDiff_const
  | cons α lam ih =>
    simp only [List.length_cons, applyDiffPoly_cons] at hC hode
    exact contDiff_infty_of_applyDiffFactor_eq (hC.differentiable (by simp))
      (ih (applyDiffFactor_contDiff (by simpa [Nat.add_comm] using hC) α) hode) rfl

/-! ### Exponential sum spaces, uniform norm, and equioscillation -/

/-- The nonlinear family `V_n(ℝ)` of `C^n(ℝ)` functions annihilated by some real-rooted
constant-coefficient linear differential operator `(D + λ_1) ⋯ (D + λ_n)`. -/
@[expose] def ExponentialSumSpace (n : ℕ) : Set (ℝ → ℝ) :=
  {Y : ℝ → ℝ | ContDiff ℝ n Y ∧ ∃ lam : List ℝ, lam.length = n ∧ applyDiffPoly lam Y = 0}

@[simp]
theorem mem_exponentialSumSpace_iff {n : ℕ} {Y : ℝ → ℝ} :
    Y ∈ ExponentialSumSpace n ↔
      ContDiff ℝ n Y ∧ ∃ lam : List ℝ, lam.length = n ∧ applyDiffPoly lam Y = 0 := Iff.rfl

theorem zero_mem_exponentialSumSpace (n : ℕ) : (0 : ℝ → ℝ) ∈ ExponentialSumSpace n :=
  ⟨contDiff_const, List.replicate n 0, List.length_replicate, applyDiffPoly_zero _⟩

/-- The restriction of `ExponentialSumSpace n` to the Banach space `C(Set.Icc a b, ℝ)`. -/
def exponentialSumSubspaceOn (n : ℕ) (a b : ℝ) : Set C(Set.Icc a b, ℝ) :=
  {f : C(Set.Icc a b, ℝ) | ∃ Y ∈ ExponentialSumSpace n, ∀ t : Set.Icc a b, f t = Y t}

theorem exponentialSumSubspaceOn_def (n : ℕ) (a b : ℝ) :
    exponentialSumSubspaceOn n a b =
      {f : C(Set.Icc a b, ℝ) | ∃ Y ∈ ExponentialSumSpace n, ∀ t : Set.Icc a b, f t = Y t} := by
  rfl

@[simp, grind =]
theorem mem_exponentialSumSubspaceOn_iff {n : ℕ} {a b : ℝ} {f : C(Set.Icc a b, ℝ)} :
    f ∈ exponentialSumSubspaceOn n a b ↔
      ∃ Y ∈ ExponentialSumSpace n, ∀ t : Set.Icc a b, f t = Y t := by
  rfl

theorem zero_mem_exponentialSumSubspaceOn (n : ℕ) (a b : ℝ) :
    (0 : C(Set.Icc a b, ℝ)) ∈ exponentialSumSubspaceOn n a b :=
  ⟨0, zero_mem_exponentialSumSpace n, fun _ ↦ rfl⟩

theorem nonempty_exponentialSumSubspaceOn (n : ℕ) (a b : ℝ) :
    (exponentialSumSubspaceOn n a b).Nonempty :=
  ⟨0, zero_mem_exponentialSumSubspaceOn n a b⟩

/-- Uniform supremum norm `sup_{t ∈ [a, b]} |F(t)|` on `[a, b]`. -/
@[expose] noncomputable def uniformIntervalNorm (F : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ |F t|) '' Set.Icc a b)

theorem uniformIntervalNorm_def (F : ℝ → ℝ) (a b : ℝ) :
    uniformIntervalNorm F a b = sSup ((fun t ↦ |F t|) '' Set.Icc a b) := rfl

/-- Nonnegativity of `uniformIntervalNorm`. -/
theorem uniformIntervalNorm_nonneg (F : ℝ → ℝ) (a b : ℝ) : 0 ≤ uniformIntervalNorm F a b :=
  Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ abs_nonneg (F t)

/-- Pointwise bound by `uniformIntervalNorm` for functions continuous on `[a, b]`. -/
theorem abs_le_uniformIntervalNorm {F : ℝ → ℝ} {a b t : ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    |F t| ≤ uniformIntervalNorm F a b :=
  le_csSup (isCompact_Icc.image_of_continuousOn hF.abs).bddAbove ⟨t, ht, rfl⟩

/-- Upper bound criterion for `uniformIntervalNorm`. -/
theorem uniformIntervalNorm_le {F : ℝ → ℝ} {a b M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ Set.Icc a b, |F t| ≤ M) : uniformIntervalNorm F a b ≤ M :=
  Real.sSup_le (fun _ ⟨t, ht, eq⟩ ↦ eq ▸ h t ht) hM

/-- Vanishing of `uniformIntervalNorm` characterizes functions vanishing on `[a, b]`. -/
theorem uniformIntervalNorm_eq_zero_iff {F : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn F (Set.Icc a b)) :
    uniformIntervalNorm F a b = 0 ↔ ∀ t ∈ Set.Icc a b, F t = 0 := by
  refine ⟨fun h0 t ht ↦ abs_nonpos_iff.mp (h0 ▸ abs_le_uniformIntervalNorm hF ht), fun h0 ↦ ?_⟩
  exact le_antisymm (uniformIntervalNorm_le le_rfl fun t ht ↦ by simp [h0 t ht])
    (uniformIntervalNorm_nonneg F a b)

/-- Congruence of `uniformIntervalNorm` for functions agreeing on `[a, b]`. -/
theorem uniformIntervalNorm_congr {F G : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Set.Icc a b, F t = G t) :
    uniformIntervalNorm F a b = uniformIntervalNorm G a b := by
  simp only [uniformIntervalNorm_def]; congr 1; ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨t, ht, heq⟩ ↦ ⟨t, ht, h t ht ▸ heq⟩, fun ⟨t, ht, heq⟩ ↦ ⟨t, ht, (h t ht) ▸ heq⟩⟩

/-- Attainment of `uniformIntervalNorm` on a nonempty compact interval `[a, b]`. -/
theorem exists_abs_eq_uniformIntervalNorm {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) : ∃ t ∈ Set.Icc a b, |F t| = uniformIntervalNorm F a b :=
  (isCompact_Icc.image_of_continuousOn hF.abs).sSup_mem ⟨|F a|, a, left_mem_Icc.mpr hab, rfl⟩

/-- `Y` is a best uniform approximation to `F` from `S` on `[a, b]`. -/
@[expose] def IsBestUniformApprox (S : Set (ℝ → ℝ)) (F Y : ℝ → ℝ) (a b : ℝ) : Prop :=
  Y ∈ S ∧ ∀ Z ∈ S,
    uniformIntervalNorm (fun t ↦ F t - Y t) a b ≤ uniformIntervalNorm (fun t ↦ F t - Z t) a b

theorem isBestUniformApprox_def (S : Set (ℝ → ℝ)) (F Y : ℝ → ℝ) (a b : ℝ) :
    IsBestUniformApprox S F Y a b ↔ Y ∈ S ∧ ∀ Z ∈ S,
      uniformIntervalNorm (fun t ↦ F t - Y t) a b ≤ uniformIntervalNorm (fun t ↦ F t - Z t) a b :=
  Iff.rfl

@[simp]
theorem isBestUniformApprox_iff {S : Set (ℝ → ℝ)} {F Y : ℝ → ℝ} {a b : ℝ} :
    IsBestUniformApprox S F Y a b ↔ Y ∈ S ∧ ∀ Z ∈ S,
      uniformIntervalNorm (fun t ↦ F t - Y t) a b ≤ uniformIntervalNorm (fun t ↦ F t - Z t) a b :=
  Iff.rfl

/-- `Y` is the unique best uniform approximation to `F` from `S` on `[a, b]` (up to equality on
`[a, b]`). -/
@[expose] def IsUniqueBestUniformApprox (S : Set (ℝ → ℝ)) (F Y : ℝ → ℝ) (a b : ℝ) : Prop :=
  IsBestUniformApprox S F Y a b ∧ ∀ Z ∈ S,
    uniformIntervalNorm (fun t ↦ F t - Z t) a b ≤ uniformIntervalNorm (fun t ↦ F t - Y t) a b →
      ∀ t ∈ Set.Icc a b, Z t = Y t

theorem isUniqueBestUniformApprox_def (S : Set (ℝ → ℝ)) (F Y : ℝ → ℝ) (a b : ℝ) :
    IsUniqueBestUniformApprox S F Y a b ↔ IsBestUniformApprox S F Y a b ∧ ∀ Z ∈ S,
      uniformIntervalNorm (fun t ↦ F t - Z t) a b ≤ uniformIntervalNorm (fun t ↦ F t - Y t) a b →
        ∀ t ∈ Set.Icc a b, Z t = Y t := Iff.rfl

@[simp]
theorem isUniqueBestUniformApprox_iff {S : Set (ℝ → ℝ)} {F Y : ℝ → ℝ} {a b : ℝ} :
    IsUniqueBestUniformApprox S F Y a b ↔ IsBestUniformApprox S F Y a b ∧ ∀ Z ∈ S,
      uniformIntervalNorm (fun t ↦ F t - Z t) a b ≤ uniformIntervalNorm (fun t ↦ F t - Y t) a b →
        ∀ t ∈ Set.Icc a b, Z t = Y t := Iff.rfl

/-- `g` equioscillates (`AlternatesAtLeast m`) on `[a, b]` if there exist `m + 1` strictly
increasing nodes in `[a, b]` where `g` attains `± uniformIntervalNorm g a b` with alternating
signs. -/
@[expose] def AlternatesAtLeast (m : ℕ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ (t : Fin (m + 1) → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ StrictMono t ∧ (∀ j, t j ∈ Set.Icc a b) ∧
    ∀ j : Fin (m + 1), σ * ((-1 : ℝ) ^ (j : ℕ)) * g (t j) = uniformIntervalNorm g a b

theorem alternatesAtLeast_def (m : ℕ) (g : ℝ → ℝ) (a b : ℝ) :
    AlternatesAtLeast m g a b ↔ ∃ (t : Fin (m + 1) → ℝ) (σ : ℝ),
      (σ = 1 ∨ σ = -1) ∧ StrictMono t ∧ (∀ j, t j ∈ Set.Icc a b) ∧
        ∀ j : Fin (m + 1), σ * ((-1 : ℝ) ^ (j : ℕ)) * g (t j) = uniformIntervalNorm g a b :=
  Iff.rfl

@[simp]
theorem alternatesAtLeast_iff {m : ℕ} {g : ℝ → ℝ} {a b : ℝ} :
    AlternatesAtLeast m g a b ↔ ∃ (t : Fin (m + 1) → ℝ) (σ : ℝ),
      (σ = 1 ∨ σ = -1) ∧ StrictMono t ∧ (∀ j, t j ∈ Set.Icc a b) ∧
        ∀ j : Fin (m + 1), σ * ((-1 : ℝ) ^ (j : ℕ)) * g (t j) = uniformIntervalNorm g a b :=
  Iff.rfl

/-! ### Bridges to canonical `C(Set.Icc a b, ℝ)`, metric projection, and equioscillation -/

/-- For a function `F` continuous on `[a, b]` (`a ≤ b`), `uniformIntervalNorm F a b` equals the
supremum norm of its restriction in `C(Set.Icc a b, ℝ)`. -/
theorem uniformIntervalNorm_eq_norm_continuousMap {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) :
    uniformIntervalNorm F a b =
      ‖(⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩ : C(Set.Icc a b, ℝ))‖ := by
  let f : C(Set.Icc a b, ℝ) := ⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩
  refine le_antisymm ?_
    ((ContinuousMap.norm_le f (uniformIntervalNorm_nonneg F a b)).mpr fun t ↦ ?_)
  · rcases exists_abs_eq_uniformIntervalNorm hab hF with ⟨t, ht, hEq⟩
    rw [← hEq]
    have hle := ContinuousMap.norm_coe_le_norm f ⟨t, ht⟩
    simpa [f, Real.norm_eq_abs, Set.domRestrict_apply] using hle
  · have hle := abs_le_uniformIntervalNorm hF t.2
    simpa [f, Real.norm_eq_abs, Set.domRestrict_apply] using hle

/-- For any `f : C(Set.Icc a b, ℝ)` on a nonempty compact interval `[a, b]`,
`uniformIntervalNorm` of its zero-extension `Function.extend Subtype.val f 0` equals `‖f‖`. -/
theorem uniformIntervalNorm_restrict_eq_norm {a b : ℝ} (hab : a ≤ b) (f : C(Set.Icc a b, ℝ)) :
    uniformIntervalNorm (Function.extend Subtype.val f 0) a b = ‖f‖ := by
  have hrestr : (Set.Icc a b).domRestrict (Function.extend Subtype.val f 0) = f := by
    funext t; exact Subtype.val_injective.extend_apply f 0 t
  have hcont : ContinuousOn (Function.extend Subtype.val f 0) (Set.Icc a b) :=
    continuousOn_iff_continuous_domRestrict.mpr (by rw [hrestr]; exact f.continuous)
  rw [uniformIntervalNorm_eq_norm_continuousMap hab hcont]
  congr 1; exact ContinuousMap.ext fun t ↦ Subtype.val_injective.extend_apply f 0 t

/-- For `Y ∈ ExponentialSumSpace n` and `F` continuous on `[a, b]` (`a ≤ b`), `Y` is a best
uniform approximation to `F` from `ExponentialSumSpace n` if and only if its restriction belongs
to `NormedSpace.metricProjSet (exponentialSumSubspaceOn n a b)` at `F|_{[a, b]}`. -/
theorem isBestUniformApprox_iff_mem_metricProjSet {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {F Y : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) (hY : ContinuousOn Y (Set.Icc a b))
    (hY_mem : Y ∈ ExponentialSumSpace n) :
    IsBestUniformApprox (ExponentialSumSpace n) F Y a b ↔
      (⟨(Set.Icc a b).domRestrict Y, hY.domRestrict⟩ : C(Set.Icc a b, ℝ)) ∈
        NormedSpace.metricProjSet (exponentialSumSubspaceOn n a b)
          ⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩ := by
  let f : C(Set.Icc a b, ℝ) := ⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩
  let y : C(Set.Icc a b, ℝ) := ⟨(Set.Icc a b).domRestrict Y, hY.domRestrict⟩
  have hnorm_sub : ∀ {Z : ℝ → ℝ} (hZ : ContinuousOn Z (Set.Icc a b)) (z : C(Set.Icc a b, ℝ)),
      (∀ t : Set.Icc a b, z t = Z t) →
      uniformIntervalNorm (fun t ↦ F t - Z t) a b = ‖f - z‖ := fun {Z} hZ z hz ↦ by
    have hsub : ContinuousOn (fun t ↦ F t - Z t) (Set.Icc a b) := hF.sub hZ
    rw [uniformIntervalNorm_eq_norm_continuousMap hab hsub]
    congr 1; exact ContinuousMap.ext fun t ↦ by simp [f, hz t]
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le
    (nonempty_exponentialSumSubspaceOn n a b)]
  constructor
  · rintro ⟨_, hmin⟩
    refine ⟨⟨Y, hY_mem, fun _ ↦ rfl⟩, fun z hz ↦ ?_⟩
    rcases mem_exponentialSumSubspaceOn_iff.mp hz with ⟨Z, hZ_mem, hZz⟩
    rw [← hnorm_sub hY y (fun _ ↦ rfl), ← hnorm_sub hZ_mem.1.continuous.continuousOn z hZz]
    exact hmin Z hZ_mem
  · rintro ⟨_, hmin⟩
    refine ⟨hY_mem, fun Z hZ_mem ↦ ?_⟩
    have hZ_cont : ContinuousOn Z (Set.Icc a b) := hZ_mem.1.continuous.continuousOn
    let z : C(Set.Icc a b, ℝ) := ⟨(Set.Icc a b).domRestrict Z, hZ_cont.domRestrict⟩
    rw [hnorm_sub hY y (fun _ ↦ rfl), hnorm_sub hZ_cont z (fun _ ↦ rfl)]
    exact hmin z ⟨Z, hZ_mem, fun _ ↦ rfl⟩

/-- For `Y ∈ ExponentialSumSpace n` and `F` continuous on `[a, b]` (`a ≤ b`), `Y` is the unique
best uniform approximation to `F` from `ExponentialSumSpace n` if and only if
`NormedSpace.metricProjSet (exponentialSumSubspaceOn n a b)` at `F|_{[a, b]}` is the singleton
`{Y|_{[a, b]}}`. -/
theorem isUniqueBestUniformApprox_iff_metricProjSet_eq_singleton {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {F Y : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) (hY : ContinuousOn Y (Set.Icc a b))
    (hY_mem : Y ∈ ExponentialSumSpace n) :
    IsUniqueBestUniformApprox (ExponentialSumSpace n) F Y a b ↔
      NormedSpace.metricProjSet (exponentialSumSubspaceOn n a b)
          ⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩ =
        {⟨(Set.Icc a b).domRestrict Y, hY.domRestrict⟩} := by
  let f : C(Set.Icc a b, ℝ) := ⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩
  let y : C(Set.Icc a b, ℝ) := ⟨(Set.Icc a b).domRestrict Y, hY.domRestrict⟩
  have hnorm_sub : ∀ {Z : ℝ → ℝ} (hZ : ContinuousOn Z (Set.Icc a b)) (z : C(Set.Icc a b, ℝ)),
      (∀ t : Set.Icc a b, z t = Z t) →
      uniformIntervalNorm (fun t ↦ F t - Z t) a b = ‖f - z‖ := fun {Z} hZ z hz ↦ by
    have hsub : ContinuousOn (fun t ↦ F t - Z t) (Set.Icc a b) := hF.sub hZ
    rw [uniformIntervalNorm_eq_norm_continuousMap hab hsub]
    congr 1; exact ContinuousMap.ext fun t ↦ by simp [f, hz t]
  constructor
  · rintro ⟨hbest, huniq⟩
    have hy_mem : y ∈ NormedSpace.metricProjSet (exponentialSumSubspaceOn n a b) f :=
      (isBestUniformApprox_iff_mem_metricProjSet hab hF hY hY_mem).mp hbest
    ext z; simp only [Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hy_mem⟩
    have hz' := (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le
      (nonempty_exponentialSumSubspaceOn n a b)).mp hz
    rcases mem_exponentialSumSubspaceOn_iff.mp hz'.1 with ⟨Z, hZ_mem, hZz⟩
    have hle : uniformIntervalNorm (fun t ↦ F t - Z t) a b ≤
        uniformIntervalNorm (fun t ↦ F t - Y t) a b := by
      rw [hnorm_sub hZ_mem.1.continuous.continuousOn z hZz, hnorm_sub hY y (fun _ ↦ rfl)]
      exact hz'.2 y ⟨Y, hY_mem, fun _ ↦ rfl⟩
    exact ContinuousMap.ext fun t ↦ (hZz t).trans (huniq Z hZ_mem hle t.1 t.2)
  · intro hsing
    have hy_mem : y ∈ NormedSpace.metricProjSet (exponentialSumSubspaceOn n a b) f := by
      rw [hsing]; exact Set.mem_singleton y
    have hbest : IsBestUniformApprox (ExponentialSumSpace n) F Y a b :=
      (isBestUniformApprox_iff_mem_metricProjSet hab hF hY hY_mem).mpr hy_mem
    refine ⟨hbest, fun Z hZ_mem hle t ht ↦ ?_⟩
    have hZ_cont : ContinuousOn Z (Set.Icc a b) := hZ_mem.1.continuous.continuousOn
    let z : C(Set.Icc a b, ℝ) := ⟨(Set.Icc a b).domRestrict Z, hZ_cont.domRestrict⟩
    have hy_min := ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le
      (nonempty_exponentialSumSubspaceOn n a b)).mp hy_mem).2
    have hz_mem : z ∈ NormedSpace.metricProjSet (exponentialSumSubspaceOn n a b) f := by
      rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le
        (nonempty_exponentialSumSubspaceOn n a b)]
      refine ⟨⟨Z, hZ_mem, fun _ ↦ rfl⟩, fun w hw ↦ ?_⟩
      have hle' : ‖f - z‖ ≤ ‖f - y‖ := by
        rw [← hnorm_sub hZ_cont z (fun _ ↦ rfl), ← hnorm_sub hY y (fun _ ↦ rfl)]
        exact hle
      exact hle'.trans (hy_min w hw)
    rw [hsing, Set.mem_singleton_iff] at hz_mem
    exact congrArg (fun g : C(Set.Icc a b, ℝ) ↦ g ⟨t, ht⟩) hz_mem

/-- Polynomial equioscillation `Polynomial.IsEquioscillatingOn a b n f p` implies
`AlternatesAtLeast (n + 1)` for the residual `F - p` on `[a, b]`. -/
theorem alternatesAtLeast_of_polynomial_isEquioscillatingOn {a b : ℝ} (hab : a ≤ b)
    {n : ℕ} {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) {p : ℝ[X]}
    (hp : Polynomial.IsEquioscillatingOn a b n ⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩ p) :
    AlternatesAtLeast (n + 1) (fun t ↦ F t - p.eval t) a b := by
  rcases Polynomial.isEquioscillatingOn_iff.mp hp with ⟨_, x, hx, σ, hx_mono, hσ, halt⟩
  have hFp : ContinuousOn (fun t ↦ F t - p.eval t) (Set.Icc a b) :=
    hF.sub p.continuous.continuousOn
  have hnorm : ‖(⟨(Set.Icc a b).domRestrict F, hF.domRestrict⟩ : C(Set.Icc a b, ℝ)) -
      p.toContinuousMapOn (Set.Icc a b)‖ = uniformIntervalNorm (fun t ↦ F t - p.eval t) a b := by
    rw [uniformIntervalNorm_eq_norm_continuousMap hab hFp]
    congr 1
  refine ⟨x, σ, hσ, hx_mono, hx, fun k ↦ ?_⟩
  have hk : F (x k) - p.eval (x k) =
      σ * (-1 : ℝ) ^ (k : ℕ) * uniformIntervalNorm (fun t ↦ F t - p.eval t) a b := by
    simpa [hnorm] using halt k
  change σ * ((-1 : ℝ) ^ (k : ℕ)) * (F (x k) - p.eval (x k)) =
    uniformIntervalNorm (fun t ↦ F t - p.eval t) a b
  rw [hk]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpow2 : ((-1 : ℝ) ^ (k : ℕ)) * ((-1 : ℝ) ^ (k : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc σ * (-1 : ℝ) ^ (k : ℕ) *
        (σ * (-1 : ℝ) ^ (k : ℕ) * uniformIntervalNorm (fun t ↦ F t - p.eval t) a b)
      = (σ * σ) * ((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) *
        uniformIntervalNorm (fun t ↦ F t - p.eval t) a b := by ring
    _ = uniformIntervalNorm (fun t ↦ F t - p.eval t) a b := by rw [hσ2, hpow2, one_mul, one_mul]

/-! ### Generalized Rolle theorem for real-rooted constant-coefficient linear ODEs -/

/-- Any `C^n(ℝ)` solution `h` of a real-rooted constant-coefficient linear differential equation
`[(D + λ_1) ⋯ (D + λ_n)] h = 0` that alternates weakly at `n + 1` strictly increasing points
vanishes identically on `ℝ`. -/
theorem eq_zero_of_weakAlternation_realRootedODE {lam : List ℝ} {h : ℝ → ℝ}
    (hC : ContDiff ℝ lam.length h) (hode : applyDiffPoly lam h = 0)
    {t : Fin (lam.length + 1) → ℝ} (ht : StrictMono t)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ j : Fin (lam.length + 1), 0 ≤ σ * ((-1 : ℝ) ^ (j : ℕ)) * h (t j)) :
    ∀ x : ℝ, h x = 0 := by
  induction lam generalizing h σ with
  | nil => simp only [applyDiffPoly_nil] at hode; intro x; simp [hode]
  | cons α lam ih =>
    simp only [List.length_cons, applyDiffPoly_cons] at hC hode
    have hh_diff : Differentiable ℝ h := hC.differentiable (by simp)
    have hC' : ContDiff ℝ lam.length (applyDiffFactor α h) :=
      applyDiffFactor_contDiff (by simpa [Nat.add_comm] using hC) α
    let g : ℝ → ℝ := fun x ↦ Real.exp (α * x) * h x
    have hg_diff : Differentiable ℝ g := ((differentiable_id.const_mul α).exp).mul hh_diff
    have hg_deriv : ∀ x : ℝ, deriv g x = Real.exp (α * x) * applyDiffFactor α h x := fun x ↦ by
      have hexp : HasDerivAt (fun y ↦ Real.exp (α * y)) (Real.exp (α * x) * α) x := by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul α).exp
      rw [show deriv g x = Real.exp (α * x) * α * h x + Real.exp (α * x) * deriv h x from
        (hexp.fun_mul (hh_diff x).hasDerivAt).deriv]
      simp only [applyDiffFactor_apply]; ring
    have hg_alt : ∀ j : Fin (lam.length + 2), 0 ≤ σ * ((-1 : ℝ) ^ (j : ℕ)) * g (t j) := fun j ↦ by
      rw [show σ * ((-1 : ℝ) ^ (j : ℕ)) * g (t j) =
        Real.exp (α * t j) * (σ * ((-1 : ℝ) ^ (j : ℕ)) * h (t j)) from by simp only [g]; ring]
      exact mul_nonneg (Real.exp_pos _).le (halt j)
    have hstep : ∀ j : Fin (lam.length + 1), ∃ c ∈ Set.Ioo (t j.castSucc) (t j.succ),
        0 ≤ (-σ) * ((-1 : ℝ) ^ (j : ℕ)) * applyDiffFactor α h c := by
      intro j
      let φ : ℝ → ℝ := fun x ↦ σ * ((-1 : ℝ) ^ (j : ℕ)) * g x
      have hφ_diff : Differentiable ℝ φ := hg_diff.const_mul _
      have hab : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
      have hφa : 0 ≤ φ (t j.castSucc) := hg_alt j.castSucc
      have hφb : φ (t j.succ) ≤ 0 := by
        have hsucc := hg_alt j.succ; simp only [Fin.val_succ, pow_succ] at hsucc
        have hrel : φ (t j.succ) = -(σ * ((-1 : ℝ) ^ (j : ℕ) * -1) * g (t j.succ)) := by
          simp only [φ]; ring
        linarith
      rcases exists_deriv_eq_slope φ hab hφ_diff.continuous.continuousOn
        hφ_diff.differentiableOn with ⟨c, hc, hslope⟩
      refine ⟨c, hc, ?_⟩
      have hnonpos : deriv φ c ≤ 0 := hslope ▸
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hφb.trans hφa)) (sub_pos.mpr hab).le
      rw [show deriv φ c = σ * ((-1 : ℝ) ^ (j : ℕ)) * deriv g c from by
        simp only [φ, deriv_const_mul _ (hg_diff c)], hg_deriv c] at hnonpos
      have hprod : 0 ≤ Real.exp (α * c) *
          ((-σ) * ((-1 : ℝ) ^ (j : ℕ)) * applyDiffFactor α h c) := by
        linarith [show Real.exp (α * c) * ((-σ) * ((-1 : ℝ) ^ (j : ℕ)) * applyDiffFactor α h c) =
          -(σ * ((-1 : ℝ) ^ (j : ℕ)) * (Real.exp (α * c) * applyDiffFactor α h c)) by ring]
      exact nonneg_of_mul_nonneg_right hprod (Real.exp_pos _)
    choose s hs_mem hs_alt using hstep
    have hs_mono : StrictMono s := fun i j hij ↦ by
      linarith [(hs_mem i).2, ht.monotone (Fin.succ_le_castSucc_iff.mpr hij), (hs_mem j).1]
    have hfactor_zero : ∀ x : ℝ, applyDiffFactor α h x = 0 :=
      ih hC' hode hs_mono (by rcases hσ with rfl | rfl <;> simp) hs_alt
    have hg_const : ∀ x y : ℝ, g x = g y := is_const_of_deriv_eq_zero hg_diff
      fun x ↦ by rw [hg_deriv x, hfactor_zero x, mul_zero]
    have h0 := hg_alt 0; have h1 := hg_alt 1
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg] at h0 h1
    rw [hg_const (t 1) (t 0)] at h1
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hg0 : g (t 0) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hσ_ne
    intro x
    have hgx : g x = 0 := (hg_const x (t 0)).trans hg0
    simp only [g, mul_eq_zero] at hgx
    exact hgx.resolve_left (Real.exp_ne_zero _)

/-! ### Inclusion of finite exponential sums in `ExponentialSumSpace` -/

/-- Every `k`-term real exponential sum is annihilated by a length-`k` list of real-rooted
first-order differential factors. -/
theorem exists_list_applyDiffPoly_sum_exp (k : ℕ) (a lam : Fin k → ℝ) :
    ∃ μ : List ℝ, μ.length = k ∧
      applyDiffPoly μ (fun t ↦ ∑ i : Fin k, a i * Real.exp (lam i * t)) = 0 := by
  induction k with
  | zero => refine ⟨[], rfl, by ext t; simp⟩
  | succ k ih =>
    let α := lam (Fin.last k)
    let a' : Fin k → ℝ := fun i ↦ a i.castSucc * (lam i.castSucc - α)
    rcases ih a' (fun i ↦ lam i.castSucc) with ⟨μ', hlen', hode'⟩
    refine ⟨(-α) :: μ', by simp [hlen'], ?_⟩
    simp only [applyDiffPoly_cons]
    have hfactor : applyDiffFactor (-α) (fun t ↦ ∑ i : Fin (k + 1), a i * Real.exp (lam i * t)) =
        fun t ↦ ∑ i : Fin k, a' i * Real.exp (lam i.castSucc * t) := by
      ext t
      simp only [applyDiffFactor_apply, Fin.sum_univ_castSucc]
      have hd1 : DifferentiableAt ℝ
          (fun s ↦ ∑ i : Fin k, a i.castSucc * Real.exp (lam i.castSucc * s)) t :=
        DifferentiableAt.fun_sum fun i _ ↦ (((differentiableAt_id.const_mul _).exp).const_mul _)
      have hd2 : DifferentiableAt ℝ
          (fun s ↦ a (Fin.last k) * Real.exp (lam (Fin.last k) * s)) t :=
        ((differentiableAt_id.const_mul _).exp).const_mul _
      have hsum_deriv :
          deriv (fun s ↦ ∑ i : Fin k, a i.castSucc * Real.exp (lam i.castSucc * s)) t =
            ∑ i : Fin k, a i.castSucc * lam i.castSucc * Real.exp (lam i.castSucc * t) := by
        have hd := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin k) _ ↦
          (((hasDerivAt_id' t).const_mul (lam i.castSucc)).exp).const_mul (a i.castSucc)
        rw [hd.deriv]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hlast : deriv (fun s ↦ a (Fin.last k) * Real.exp (lam (Fin.last k) * s)) t =
          a (Fin.last k) * α * Real.exp (α * t) := by
        have hd := (((hasDerivAt_id' t).const_mul α).exp).const_mul (a (Fin.last k))
        rw [show α = lam (Fin.last k) from rfl] at hd ⊢; rw [hd.deriv]; ring
      rw [deriv_fun_add hd1 hd2, hsum_deriv, hlast, mul_add, Finset.mul_sum]
      simp only [a', α]
      rw [show ∀ x y z w : ℝ, (x + y) + (z + w) = (x + z) + (y + w) from fun _ _ _ _ ↦ by ring,
        ← Finset.sum_add_distrib,
        show a (Fin.last k) * lam (Fin.last k) * Real.exp (lam (Fin.last k) * t) +
          -lam (Fin.last k) * (a (Fin.last k) * Real.exp (lam (Fin.last k) * t)) = 0 by ring,
        add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor]; exact hode'

/-- Every `k`-term real exponential sum with `k ≤ n` belongs to `ExponentialSumSpace n`. -/
theorem mem_exponentialSumSpace_of_sum_exp {k n : ℕ} (hkn : k ≤ n) (a lam : Fin k → ℝ) :
    (fun t ↦ ∑ i, a i * Real.exp (lam i * t)) ∈ ExponentialSumSpace n := by
  refine ⟨ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_const.mul contDiff_id).exp), ?_⟩
  rcases exists_list_applyDiffPoly_sum_exp k a lam with ⟨μ, hlen, hode⟩
  exact ⟨μ ++ List.replicate (n - k) 0, by simp [hlen, Nat.add_sub_of_le hkn], by simp [hode]⟩

/-! ### Sufficiency of `(n + k + 1)`-point equioscillation -/

/-- Sufficiency direction of the Braess–Rice–Kammler alternation theorem: if `Y` is a `k`-term
exponential sum (`k ≤ n`) and `F - Y` equioscillates at `n + k + 1` points on `[0, b]`, then `Y`
is the unique best uniform approximation to `F` from `ExponentialSumSpace n` on `[0, b]`. -/
theorem uniqueBestUniformApprox_of_alternatesAtLeast {b : ℝ}
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 b))
    {k n : ℕ} (hkn : k ≤ n) (a lam : Fin k → ℝ)
    (halt : AlternatesAtLeast (n + k) (fun t ↦ F t - ∑ i, a i * Real.exp (lam i * t)) 0 b) :
    IsUniqueBestUniformApprox (ExponentialSumSpace n) F
      (fun t ↦ ∑ i, a i * Real.exp (lam i * t)) 0 b := by
  let Y : ℝ → ℝ := fun t ↦ ∑ i, a i * Real.exp (lam i * t)
  let E : ℝ := uniformIntervalNorm (fun t ↦ F t - Y t) 0 b
  have hY_mem : Y ∈ ExponentialSumSpace n := mem_exponentialSumSpace_of_sum_exp hkn a lam
  have hY_infty : ContDiff ℝ ∞ Y :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  rcases exists_list_applyDiffPoly_sum_exp k a lam with ⟨lamY, hlenY, hodeY⟩
  rcases halt with ⟨t, σ, hσ, ht, ht_mem, ht_eq⟩
  have huniq : ∀ Z ∈ ExponentialSumSpace n,
      uniformIntervalNorm (fun s ↦ F s - Z s) 0 b ≤ E → ∀ s ∈ Set.Icc 0 b, Z s = Y s := by
    rintro Z ⟨hCZ, lamZ, hlenZ, hodeZ⟩ hZE
    have hZ_infty : ContDiff ℝ ∞ Z :=
      contDiff_infty_of_applyDiffPoly_eq_zero (hlenZ ▸ hCZ) hodeZ
    have hYZ_ode : applyDiffPoly (lamY ++ lamZ) (Y - Z) = 0 := by
      rw [applyDiffPoly_sub hY_infty hZ_infty, applyDiffPoly_append, hodeY,
        applyDiffPoly_zero, zero_sub, applyDiffPoly_perm List.perm_append_comm hZ_infty,
        applyDiffPoly_append, hodeZ, applyDiffPoly_zero, neg_zero]
    have hYZ_len : (lamY ++ lamZ).length = n + k := by simp [hlenY, hlenZ, Nat.add_comm]
    have hFZ_cont : ContinuousOn (fun s ↦ F s - Z s) (Set.Icc 0 b) :=
      hF.sub hZ_infty.continuous.continuousOn
    have hw_alt : ∀ j : Fin ((lamY ++ lamZ).length + 1),
        0 ≤ (-σ) * ((-1 : ℝ) ^ (j : ℕ)) * (Y - Z) (t (Fin.cast (by omega) j)) := by
      intro j; let j' : Fin (n + k + 1) := Fin.cast (by omega) j
      have hsign_abs : |σ * ((-1 : ℝ) ^ (j' : ℕ))| = 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        rcases hσ with rfl | rfl <;> norm_num
      have hle1 : σ * ((-1 : ℝ) ^ (j' : ℕ)) * (F (t j') - Z (t j')) ≤ |F (t j') - Z (t j')| :=
        (le_abs_self _).trans (by rw [abs_mul, hsign_abs, one_mul])
      have hle2 : |F (t j') - Z (t j')| ≤ E :=
        (abs_le_uniformIntervalNorm hFZ_cont (ht_mem j')).trans hZE
      have hEj' := ht_eq j'; change σ * ((-1 : ℝ) ^ (j' : ℕ)) * (F (t j') - Y (t j')) = E at hEj'
      simp only [Pi.sub_apply]
      change 0 ≤ (-σ) * ((-1 : ℝ) ^ (j' : ℕ)) * (Y (t j') - Z (t j'))
      linarith [show (-σ) * ((-1 : ℝ) ^ (j' : ℕ)) * (Y (t j') - Z (t j')) =
        E - σ * ((-1 : ℝ) ^ (j' : ℕ)) * (F (t j') - Z (t j')) from by rw [← hEj']; ring]
    have hYZ_zero : ∀ x : ℝ, (Y - Z) x = 0 :=
      eq_zero_of_weakAlternation_realRootedODE
        ((hY_infty.sub hZ_infty).of_le (WithTop.coe_le_coe.mpr le_top)) hYZ_ode
        (ht.comp (Fin.cast_strictMono (by omega))) (by rcases hσ with rfl | rfl <;> simp) hw_alt
    intro s _; exact sub_eq_zero.mp (hYZ_zero s) |>.symm
  refine ⟨⟨hY_mem, fun Z hZ ↦ ?_⟩, huniq⟩
  by_contra hlt; push Not at hlt
  have hZY := huniq Z hZ hlt.le
  have hnorm_eq : uniformIntervalNorm (fun s ↦ F s - Z s) 0 b = E :=
    uniformIntervalNorm_congr fun s hs ↦ by rw [hZY s hs]
  linarith

end ExponentialSumApprox
