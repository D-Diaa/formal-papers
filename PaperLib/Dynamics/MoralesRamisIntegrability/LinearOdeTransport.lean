module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Linear Matrix ODEs and Fundamental Transport Matrices

This module develops global existence, uniqueness, and fundamental transport matrices for linear
$n \times n$ complex matrix differential equations $Y'(t) = A(t) Y(t)$ on compact intervals
$[a, b] \subset \mathbb{R}$ for arbitrary dimension $n \in \mathbb{N}$ (including $n = 0$),
completely avoiding matrix-norm typeclass diamonds in public signatures by stating all hypotheses
entrywise in $\mathbb{C}$.

## Main definitions

- `Dynamics.fundMatSol`: canonical fundamental matrix solution $t \mapsto Y(t)$ on $[a, b]$ with
  $Y(a) = I_n$ (defaulting to $1$ outside the continuity/interval domain).
- `Dynamics.fundMat`: fundamental monodromy transport matrix $Y(b)$ of $Y'(t) = A(t) Y(t)$ from
  $a$ to $b$.

## Main results

- `Dynamics.hasDerivWithinAt_matN_mul`, `Dynamics.hasDerivWithinAt_mat_mul_const`,
  `Dynamics.hasDerivWithinAt_mat_const_mul`: entrywise product rules for $n \times n$ matrix
  paths on subsets of $\mathbb{R}$, together with `Fin 2` specializations
  `Dynamics.hasDerivWithinAt_mat2_mul`, `Dynamics.hasDerivWithinAt_mat2_mul_const`, and
  `Dynamics.hasDerivWithinAt_mat2_const_mul`.
- `Dynamics.exists_linearODE_mat_Icc`, `Dynamics.linearODE_mat_unique`: global existence (via
  `TauCeti.dysonSeriesLeft`) and Grönwall uniqueness of $n \times n$ complex fundamental matrix
  solutions on any compact interval $[a, b]$, with `Fin 2` compatibility wrappers
  `Dynamics.exists_linearODE_mat2_Icc` and `Dynamics.linearODE_mat2_unique`.
- `Dynamics.fundMatSol_initial`, `Dynamics.fundMatSol_hasDerivWithinAt`,
  `Dynamics.fundMatSol_eq_of_hasDerivWithinAt`, `Dynamics.fundMat_eq_of_hasDerivWithinAt`,
  `Dynamics.fundMat_self`, `Dynamics.fundMat_congr`, `Dynamics.fundMat_cocycle`,
  `Dynamics.fundMat_reparam`, `Dynamics.fundMat_reverse_mul`, `Dynamics.fundMat_mul_reverse`,
  `Dynamics.isUnit_fundMat`, `Dynamics.fundMat_gauge`, `Dynamics.fundMat_dist_le`:
  structural transport identities, gauge transformation law, and Grönwall perturbation bound.
- `Dynamics.fundMat_const_trace_det`: exact trace and determinant of the fundamental transport
  matrix for constant-coefficient $2 \times 2$ complex linear ODEs.

## References

- P.-F. Hsieh and Y. Sibuya, *Basic Theory of Ordinary Differential Equations*, Springer, 1999,
  DOI: `10.1007/978-1-4612-1506-6`.
- J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems Approach*, Springer,
  1991, DOI: `10.1007/978-1-4612-0937-9`.
- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, AMS, 2007,
  DOI: `10.1090/gsm/086`.
- L. Perko, *Differential Equations and Dynamical Systems*, Springer, 2001,
  DOI: `10.1007/978-1-4613-0003-8`.
-/

public section

namespace Dynamics

open Set Metric Filter
open scoped Topology NNReal

section MatrixEntryCalculus

private abbrev MFun (n : ℕ) := Fin n → Fin n → ℂ

private def mMul {n : ℕ} (A B : MFun n) : MFun n :=
  fun i j ↦ ∑ k : Fin n, A i k * B k j

private def mOne (n : ℕ) : MFun n :=
  fun i j ↦ if i = j then 1 else 0

private lemma mMul_of {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    mMul (fun i j ↦ A i j) (fun i j ↦ B i j) = fun i j ↦ (A * B) i j := by
  ext i j
  simp [mMul, Matrix.mul_apply]

private lemma mOne_of (n : ℕ) :
    mOne n = fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  ext i j
  simp [mOne, Matrix.one_apply]

private lemma mFun_norm_le_iff {n : ℕ} {A : MFun n} {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i j : Fin n, ‖A i j‖ ≤ c := by
  simp only [pi_norm_le_iff_of_nonneg hc]

private lemma mFun_entry_norm_le {n : ℕ} (A : MFun n) (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

private lemma mMul_norm_le {n : ℕ} (A B : MFun n) : ‖mMul A B‖ ≤ (n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [mFun_norm_le_iff (by positivity)]
  intro i j
  calc
    ‖mMul A B i j‖ = ‖∑ k : Fin n, A i k * B k j‖ := rfl
    _ ≤ ∑ k : Fin n, ‖A i k * B k j‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, ‖A i k‖ * ‖B k j‖ := by simp
    _ ≤ ∑ _k : Fin n, ‖A‖ * ‖B‖ :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul (mFun_entry_norm_le A i k) (mFun_entry_norm_le B k j)
          (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc]

private lemma mOne_norm_le (n : ℕ) : ‖mOne n‖ ≤ 1 := by
  rw [mFun_norm_le_iff zero_le_one]
  intro i j
  by_cases h : i = j <;> simp [mOne, h]

private lemma mMul_sub_right {n : ℕ} (A B C : MFun n) :
    mMul A B - mMul A C = mMul A (B - C) := by
  ext i j
  simp [mMul, mul_sub, Finset.sum_sub_distrib]

private lemma mMul_sub_left {n : ℕ} (A B C : MFun n) :
    mMul A C - mMul B C = mMul (A - B) C := by
  ext i j
  simp [mMul, sub_mul, Finset.sum_sub_distrib]

private lemma continuousOn_mFun_iff {n : ℕ} {Af : ℝ → MFun n} {s : Set ℝ} :
    ContinuousOn Af s ↔ ∀ i j : Fin n, ContinuousOn (fun t ↦ Af t i j) s := by
  rw [continuousOn_pi]
  exact forall_congr' fun _ ↦ continuousOn_pi

private lemma hasDerivWithinAt_mFun_iff {n : ℕ} {f : ℝ → MFun n} {f' : MFun n}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔
      ∀ i j : Fin n, HasDerivWithinAt (fun u ↦ f u i j) (f' i j) s t := by
  rw [hasDerivWithinAt_pi]
  exact forall_congr' fun _ ↦ hasDerivWithinAt_pi

/-- Entrywise Leibniz product rule for two $n \times n$ complex matrix functions on a subset of
$\mathbb{R}$. -/
lemma hasDerivWithinAt_matN_mul {n : ℕ} {Y Z : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Y' Z' : Matrix (Fin n) (Fin n) ℂ} {s : Set ℝ} {t : ℝ}
    (hY : ∀ i j, HasDerivWithinAt (fun u ↦ Y u i j) (Y' i j) s t)
    (hZ : ∀ i j, HasDerivWithinAt (fun u ↦ Z u i j) (Z' i j) s t) :
    ∀ i j, HasDerivWithinAt (fun u ↦ (Y u * Z u) i j) ((Y' * Z t + Y t * Z') i j) s t := by
  intro i j
  have hsum : HasDerivWithinAt (fun u ↦ ∑ k : Fin n, Y u i k * Z u k j)
      (∑ k : Fin n, (Y' i k * Z t k j + Y t i k * Z' k j)) s t :=
    HasDerivWithinAt.fun_sum fun k _ ↦ (hY i k).mul (hZ k j)
  convert hsum using 1
  · ext u; simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Finset.sum_add_distrib]

/-- Entrywise right-multiplication rule for $n \times n$ complex matrix functions. -/
lemma hasDerivWithinAt_mat_mul_const {n : ℕ} {Y : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Y' C : Matrix (Fin n) (Fin n) ℂ} {s : Set ℝ} {t : ℝ}
    (hY : ∀ i j, HasDerivWithinAt (fun u ↦ Y u i j) (Y' i j) s t) :
    ∀ i j, HasDerivWithinAt (fun u ↦ (Y u * C) i j) ((Y' * C) i j) s t := by
  intro i j
  have h := hasDerivWithinAt_matN_mul hY (Z' := 0)
    (fun i j ↦ hasDerivWithinAt_const t s (C i j)) i j
  simpa using h

/-- Entrywise left-multiplication rule for $n \times n$ complex matrix functions. -/
lemma hasDerivWithinAt_mat_const_mul {n : ℕ} {Z : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {C Z' : Matrix (Fin n) (Fin n) ℂ} {s : Set ℝ} {t : ℝ}
    (hZ : ∀ i j, HasDerivWithinAt (fun u ↦ Z u i j) (Z' i j) s t) :
    ∀ i j, HasDerivWithinAt (fun u ↦ (C * Z u) i j) ((C * Z') i j) s t := by
  intro i j
  have h := hasDerivWithinAt_matN_mul (Y' := 0)
    (fun i j ↦ hasDerivWithinAt_const t s (C i j)) hZ i j
  simpa using h

/-- Entrywise product rule for $2 \times 2$ complex matrix functions on a subset of $\mathbb{R}$. -/
lemma hasDerivWithinAt_mat2_mul {Y Z : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y' Z' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ}
    (hY : ∀ i j, HasDerivWithinAt (fun u ↦ Y u i j) (Y' i j) s t)
    (hZ : ∀ i j, HasDerivWithinAt (fun u ↦ Z u i j) (Z' i j) s t) :
    ∀ i j, HasDerivWithinAt (fun u ↦ (Y u * Z u) i j) ((Y' * Z t + Y t * Z') i j) s t :=
  hasDerivWithinAt_matN_mul hY hZ

/-- Entrywise right-multiplication rule for $2 \times 2$ complex matrix functions. -/
lemma hasDerivWithinAt_mat2_mul_const {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y' C : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ}
    (hY : ∀ i j, HasDerivWithinAt (fun u ↦ Y u i j) (Y' i j) s t) :
    ∀ i j, HasDerivWithinAt (fun u ↦ (Y u * C) i j) ((Y' * C) i j) s t :=
  hasDerivWithinAt_mat_mul_const hY

/-- Entrywise left-multiplication rule for $2 \times 2$ complex matrix functions. -/
lemma hasDerivWithinAt_mat2_const_mul {Z : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {C Z' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ}
    (hZ : ∀ i j, HasDerivWithinAt (fun u ↦ Z u i j) (Z' i j) s t) :
    ∀ i j, HasDerivWithinAt (fun u ↦ (C * Z u) i j) ((C * Z') i j) s t :=
  hasDerivWithinAt_mat_const_mul hZ

end MatrixEntryCalculus

section GlobalExistenceUniqueness

/-- Global existence of an $n \times n$ complex fundamental matrix solution to $Y'(t) = A(t) Y(t)$
with $Y(a) = I_n$ on any compact interval $[a, b]$. -/
theorem exists_linearODE_mat_Icc {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b)) :
    ∃ Y : ℝ → Matrix (Fin n) (Fin n) ℂ, Y a = 1 ∧
      ∀ t ∈ Icc a b, ∀ i j,
        HasDerivWithinAt (fun u ↦ Y u i j) ((A t * Y t) i j) (Icc a b) t := by
  open scoped Matrix.Norms.Operator in
  let φ : ℝ → ℝ := fun t ↦ max a (min (a + t) b)
  let p : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ A (φ t)
  have hφ_cont : Continuous φ :=
    continuous_const.max ((continuous_const.add continuous_id).min continuous_const)
  have hφ_mem : ∀ t : ℝ, φ t ∈ Icc a b := fun t ↦
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hp_cont : Continuous p := by
    change @Continuous ℝ (Matrix (Fin n) (Fin n) ℂ) _ (inferInstance : TopologicalSpace _) p
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (hA i j).comp_continuous hφ_cont hφ_mem
  let Y : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ TauCeti.dysonSeriesLeft p (t - a)
  refine ⟨Y, by simp [Y], fun t ht i j ↦ ?_⟩
  have hshift : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
  have hdY := (TauCeti.hasDerivAt_dysonSeriesLeft hp_cont (t - a)).scomp t hshift
  rw [one_smul] at hdY
  have hp_eq : p (t - a) = A t := by
    have hmin : min t b = t := min_eq_left ht.2
    have hmax : max a t = t := max_eq_right ht.1
    simp [p, φ, hmin, hmax]
  rw [hp_eq] at hdY
  let e : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M i j
  exact (e.hasFDerivAt.comp_hasDerivAt t hdY).hasDerivWithinAt

/-- Uniqueness of solutions to the linear $n \times n$ complex matrix ODE $Y'(t) = A(t) Y(t)$ on
$[a, b]$ with given initial condition at $a$. -/
theorem linearODE_mat_unique {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (_hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    {Y₁ Y₂ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (h1 : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ Y₁ u i j) ((A t * Y₁ t) i j) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ Y₂ u i j) ((A t * Y₂ t) i j) (Icc a b) t)
    (heq : Y₁ a = Y₂ a) :
    EqOn Y₁ Y₂ (Icc a b) := by
  let Af : ℝ → MFun n := fun t i j ↦ A t i j
  let f₁ : ℝ → MFun n := fun t i j ↦ Y₁ t i j
  let f₂ : ℝ → MFun n := fun t i j ↦ Y₂ t i j
  have hAf : ContinuousOn Af (Icc a b) := continuousOn_mFun_iff.mpr hA
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hAf
  let M : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hM : ∀ t ∈ Icc a b, ‖Af t‖ ≤ M := fun t ht ↦ (hC t ht).trans (le_max_left C 0)
  have hf1_d : ∀ t ∈ Icc a b, HasDerivWithinAt f₁ (mMul (Af t) (f₁ t)) (Icc a b) t :=
    fun t ht ↦ hasDerivWithinAt_mFun_iff.mpr fun i j ↦ by
      simpa [Af, f₁, mMul_of] using h1 t ht i j
  have hf2_d : ∀ t ∈ Icc a b, HasDerivWithinAt f₂ (mMul (Af t) (f₂ t)) (Icc a b) t :=
    fun t ht ↦ hasDerivWithinAt_mFun_iff.mpr fun i j ↦ by
      simpa [Af, f₂, mMul_of] using h2 t ht i j
  have hnhds_Ici : ∀ t ∈ Ico a b, Icc a b ∈ 𝓝[Ici t] t := fun t ht ↦
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun _ hu ↦ ⟨ht.1.trans hu.2, hu.1.le⟩⟩
  have heq_f : EqOn f₁ f₂ (Icc a b) := by
    refine ODE_solution_unique_of_mem_Icc_right (K := n * M)
      (v := fun t Y ↦ mMul (Af t) Y) (s := fun _ ↦ univ) ?_ ?_ ?_ (fun _ _ ↦ trivial)
      ?_ ?_ (fun _ _ ↦ trivial) ?_
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun X₁ _ X₂ _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, mMul_sub_right]
      calc
        ‖mMul (Af t) (X₁ - X₂)‖ ≤ (n : ℝ) * ‖Af t‖ * ‖X₁ - X₂‖ := mMul_norm_le _ _
        _ ≤ (n : ℝ) * (M : ℝ) * ‖X₁ - X₂‖ := by gcongr; exact hM t (Ico_subset_Icc_self ht)
        _ = ((n * M : ℝ≥0) : ℝ) * ‖X₁ - X₂‖ := by push_cast; ring
    · exact fun t ht ↦ (hf1_d t ht).continuousWithinAt
    · exact fun t ht ↦ (hf1_d t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds_Ici t ht)
    · exact fun t ht ↦ (hf2_d t ht).continuousWithinAt
    · exact fun t ht ↦ (hf2_d t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds_Ici t ht)
    · ext i j; exact congrFun (congrFun heq i) j
  intro t ht
  ext i j
  exact congrFun (congrFun (heq_f ht) i) j

/-- Global existence of a $2 \times 2$ complex fundamental matrix solution to $Y'(t) = A(t) Y(t)$
with $Y(a) = I$ on any compact interval $[a, b]$. -/
theorem exists_linearODE_mat2_Icc {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b)) :
    ∃ Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ, Y a = 1 ∧
      ∀ t ∈ Icc a b, ∀ i j,
        HasDerivWithinAt (fun u ↦ Y u i j) ((A t * Y t) i j) (Icc a b) t :=
  exists_linearODE_mat_Icc hab hA

/-- Uniqueness of solutions to the linear $2 \times 2$ complex matrix ODE $Y'(t) = A(t) Y(t)$ on
$[a, b]$ with given initial condition at $a$. -/
theorem linearODE_mat2_unique {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    (_hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    {Y₁ Y₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ Y₁ u i j) ((A t * Y₁ t) i j) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ Y₂ u i j) ((A t * Y₂ t) i j) (Icc a b) t)
    (heq : Y₁ a = Y₂ a) :
    EqOn Y₁ Y₂ (Icc a b) :=
  linearODE_mat_unique _hab hA h1 h2 heq

end GlobalExistenceUniqueness

section FundamentalMatrix

/-- The canonical fundamental matrix solution $t \mapsto Y(t)$ on $[a, b]$ of the linear
$n \times n$ complex matrix ODE $Y'(t) = A(t) Y(t)$ with $Y(a) = I_n$ (defaulting to the constant
identity matrix when $a > b$ or $A$ is not entrywise continuous on $[a, b]$). -/
@[expose]
noncomputable def fundMatSol {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℂ :=
  @dite _ (a ≤ b ∧ ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_linearODE_mat_Icc h.1 h.2))
    (fun _ _ ↦ 1)

/-- The monodromy transport matrix $Y(b)$ of $Y'(t) = A(t) Y(t)$ from $a$ to $b$ with
$Y(a) = I_n$. -/
@[expose]
noncomputable def fundMat {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fundMatSol A a b b

/-- Initial value identity for `Dynamics.fundMatSol`: at $t = a$, the canonical fundamental
matrix solution equals the identity matrix $I_n$. -/
@[simp]
lemma fundMatSol_initial {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :
    fundMatSol A a b a = 1 := by
  unfold fundMatSol
  split_ifs with h
  · exact (Classical.choose_spec (exists_linearODE_mat_Icc h.1 h.2)).1
  · rfl

/-- Entrywise differentiability of `Dynamics.fundMatSol` along $[a, b]$ when $a \le b$ and $A$
is entrywise continuous on $[a, b]$. -/
lemma fundMatSol_hasDerivWithinAt {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b)) :
    ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ fundMatSol A a b u i j)
        ((A t * fundMatSol A a b t) i j) (Icc a b) t := by
  unfold fundMatSol
  split_ifs with h
  · exact (Classical.choose_spec (exists_linearODE_mat_Icc hab hA)).2
  · exact False.elim (h ⟨hab, hA⟩)

/-- Any solution $Y$ of $Y'(t) = A(t) Y(t)$ on $[a, b]$ satisfies
$Y(t) = \mathrm{fundMatSol}(A, a, b, t) \cdot Y(a)$ for all $t \in [a, b]$. -/
lemma fundMatSol_eq_of_hasDerivWithinAt {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    {Y : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hY : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ Y u i j) ((A t * Y t) i j) (Icc a b) t) :
    ∀ t ∈ Icc a b, Y t = fundMatSol A a b t * Y a := by
  have hprod_d : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ (fundMatSol A a b u * Y a) i j)
        ((A t * (fundMatSol A a b t * Y a)) i j) (Icc a b) t := by
    intro t ht i j
    rw [← Matrix.mul_assoc]
    exact hasDerivWithinAt_mat_mul_const (fundMatSol_hasDerivWithinAt hab hA t ht) i j
  exact linearODE_mat_unique hab hA hY hprod_d (by simp)

/-- Endpoint evaluation of `Dynamics.fundMatSol_eq_of_hasDerivWithinAt`: any solution $Y$ on
$[a, b]$ satisfies $Y(b) = \mathrm{fundMat}(A, a, b) \cdot Y(a)$. -/
lemma fundMat_eq_of_hasDerivWithinAt {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    {Y : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hY : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ Y u i j) ((A t * Y t) i j) (Icc a b) t) :
    Y b = fundMat A a b * Y a :=
  fundMatSol_eq_of_hasDerivWithinAt hab hA hY b (right_mem_Icc.mpr hab)

/-- The fundamental transport matrix over a degenerate interval $[a, a]$ is the identity matrix
$I_n$. -/
@[simp]
lemma fundMat_self {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (a : ℝ) :
    fundMat A a a = 1 :=
  fundMatSol_initial A a a

/-- Congruence of `Dynamics.fundMat` when two entrywise continuous matrix paths agree on
$[a, b]$. -/
lemma fundMat_congr {n : ℕ} {A₁ A₂ : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA₁ : ∀ i j, ContinuousOn (fun t ↦ A₁ t i j) (Icc a b))
    (heq : EqOn A₁ A₂ (Icc a b)) :
    fundMat A₁ a b = fundMat A₂ a b := by
  have hA₂ : ∀ i j, ContinuousOn (fun t ↦ A₂ t i j) (Icc a b) := fun i j ↦
    (hA₁ i j).congr fun t ht ↦ congrFun (congrFun (heq ht).symm i) j
  have hd : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ fundMatSol A₁ a b u i j)
        ((A₂ t * fundMatSol A₁ a b t) i j) (Icc a b) t := by
    intro t ht i j
    rw [← heq ht]
    exact fundMatSol_hasDerivWithinAt hab hA₁ t ht i j
  have h := fundMat_eq_of_hasDerivWithinAt hab hA₂ hd
  simpa [fundMat] using h

/-- Cocycle identity for fundamental matrices: splitting $[a, b]$ at $m \in [a, b]$ multiplies
the monodromy transport matrices in composition order. -/
lemma fundMat_cocycle {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b)) :
    fundMat A m b * fundMat A a m = fundMat A a b := by
  have hab : a ≤ b := ham.trans hmb
  have hA2 : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc m b) :=
    fun i j ↦ (hA i j).mono (Icc_subset_Icc_left ham)
  have hA1 : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a m) :=
    fun i j ↦ (hA i j).mono (Icc_subset_Icc_right hmb)
  have hd2 : ∀ t ∈ Icc m b, ∀ i j,
      HasDerivWithinAt (fun u ↦ fundMatSol A a b u i j)
        ((A t * fundMatSol A a b t) i j) (Icc m b) t := fun t ht i j ↦
    (fundMatSol_hasDerivWithinAt hab hA t (Icc_subset_Icc_left ham ht) i j).mono
      (Icc_subset_Icc_left ham)
  have hd1 : ∀ t ∈ Icc a m, ∀ i j,
      HasDerivWithinAt (fun u ↦ fundMatSol A a b u i j)
        ((A t * fundMatSol A a b t) i j) (Icc a m) t := fun t ht i j ↦
    (fundMatSol_hasDerivWithinAt hab hA t (Icc_subset_Icc_right hmb ht) i j).mono
      (Icc_subset_Icc_right hmb)
  have hm_eq : fundMatSol A a b m = fundMat A a m := by
    simpa using fundMat_eq_of_hasDerivWithinAt ham hA1 hd1
  have hb_eq : fundMatSol A a b b = fundMat A m b * fundMatSol A a b m :=
    fundMat_eq_of_hasDerivWithinAt hmb hA2 hd2
  rw [← hm_eq, ← hb_eq]
  rfl

/-- Reparametrization invariance of fundamental matrices under a $C^1$ map
$\varphi : [a', b'] \to [a, b]$ fixing the endpoints. -/
lemma fundMat_reparam {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {φ φ' : ℝ → ℝ}
    {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b')
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    (hmap : MapsTo φ (Icc a' b') (Icc a b))
    (hφ : ∀ s ∈ Icc a' b', HasDerivWithinAt φ (φ' s) (Icc a' b') s)
    (hφ' : ContinuousOn φ' (Icc a' b'))
    (ha' : φ a' = a) (hb' : φ b' = b) :
    fundMat (fun s ↦ (φ' s : ℂ) • A (φ s)) a' b' = fundMat A a b := by
  have hφ_cont : ContinuousOn φ (Icc a' b') := fun s hs ↦ (hφ s hs).continuousWithinAt
  have hB : ∀ i j, ContinuousOn (fun s ↦ ((φ' s : ℂ) • A (φ s)) i j) (Icc a' b') := fun i j ↦
    (Complex.continuous_ofReal.comp_continuousOn hφ').mul ((hA i j).comp hφ_cont hmap)
  have hcomp_d : ∀ s ∈ Icc a' b', ∀ i j,
      HasDerivWithinAt (fun u ↦ fundMatSol A a b (φ u) i j)
        ((((φ' s : ℂ) • A (φ s)) * fundMatSol A a b (φ s)) i j) (Icc a' b') s := by
    intro s hs i j
    have hdY := fundMatSol_hasDerivWithinAt hab hA (φ s) (hmap hs) i j
    have hcomp := hdY.scomp s (hφ s hs) hmap
    have hderiv : (((φ' s : ℂ) • A (φ s)) * fundMatSol A a b (φ s)) i j =
        φ' s • ((A (φ s) * fundMatSol A a b (φ s)) i j) := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
        Finset.mul_sum, mul_assoc]
    rw [hderiv]
    exact hcomp
  have h := fundMat_eq_of_hasDerivWithinAt hab' hB hcomp_d
  simpa [ha', hb', fundMat] using h.symm

/-- Time-reversal identity: reversing $A(t)$ to $-A(a + b - t)$ produces the left inverse of
`fundMat A a b`. -/
lemma fundMat_reverse_mul {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b)) :
    fundMat (fun t ↦ -A (a + b - t)) a b * fundMat A a b = 1 := by
  have hmap : MapsTo (fun t ↦ a + b - t) (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hcont_rev : ContinuousOn (fun t ↦ a + b - t) (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn
  have hArev : ∀ i j, ContinuousOn (fun t ↦ (-A (a + b - t)) i j) (Icc a b) := fun i j ↦
    ((hA i j).comp hcont_rev hmap).neg
  have hZ_d : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ fundMatSol A a b (a + b - u) i j)
        ((-A (a + b - t) * fundMatSol A a b (a + b - t)) i j) (Icc a b) t := by
    intro t ht i j
    have hdY := fundMatSol_hasDerivWithinAt hab hA (a + b - t) (hmap ht) i j
    have hdrev : HasDerivWithinAt (fun u : ℝ ↦ a + b - u) (-1) (Icc a b) t :=
      ((hasDerivAt_id t).const_sub (a + b)).hasDerivWithinAt
    have hcomp := hdY.scomp t hdrev hmap
    have hderiv : (-A (a + b - t) * fundMatSol A a b (a + b - t)) i j =
        (-1 : ℝ) • ((A (a + b - t) * fundMatSol A a b (a + b - t)) i j) := by
      simp [Matrix.mul_apply]
    rw [hderiv]
    exact hcomp
  have h := fundMat_eq_of_hasDerivWithinAt hab hArev hZ_d
  have h1 : a + b - b = a := by ring
  have h2 : a + b - a = b := by ring
  rw [h1, h2, fundMatSol_initial] at h
  exact h.symm

/-- Right-inverse companion to `Dynamics.fundMat_reverse_mul`: the time-reversed transport
matrix is also a right inverse of `fundMat A a b`. -/
lemma fundMat_mul_reverse {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b)) :
    fundMat A a b * fundMat (fun t ↦ -A (a + b - t)) a b = 1 := by
  have hrev := fundMat_reverse_mul hab hA
  have hdet : (fundMat (fun t ↦ -A (a + b - t)) a b).det * (fundMat A a b).det = 1 := by
    rw [← Matrix.det_mul, hrev, Matrix.det_one]
  have hu : IsUnit (fundMat A a b).det :=
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  have hinv : (fundMat A a b)⁻¹ = fundMat (fun t ↦ -A (a + b - t)) a b := by
    calc
      (fundMat A a b)⁻¹ = 1 * (fundMat A a b)⁻¹ := (Matrix.one_mul _).symm
      _ = (fundMat (fun t ↦ -A (a + b - t)) a b * fundMat A a b) * (fundMat A a b)⁻¹ := by
            rw [hrev]
      _ = fundMat (fun t ↦ -A (a + b - t)) a b * (fundMat A a b * (fundMat A a b)⁻¹) := by
            rw [Matrix.mul_assoc]
      _ = fundMat (fun t ↦ -A (a + b - t)) a b := by
            rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  rw [← hinv]
  exact Matrix.mul_nonsing_inv _ hu

/-- Every fundamental transport matrix of an entrywise continuous $n \times n$ complex linear ODE
is invertible. -/
lemma isUnit_fundMat {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b) (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b)) :
    IsUnit (fundMat A a b) :=
  ⟨⟨fundMat A a b, fundMat (fun t ↦ -A (a + b - t)) a b,
    fundMat_mul_reverse hab hA, fundMat_reverse_mul hab hA⟩, rfl⟩

/-- Gauge transformation law: under $Z(t) = G(t) Y(t) G(a)^{-1}$, the fundamental matrix
transforms by $G(b) \cdot \mathrm{fundMat}(A, a, b) \cdot G_{\mathrm{inv}}(a)$. -/
lemma fundMat_gauge {n : ℕ} {A G G' Ginv : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hab : a ≤ b)
    (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    (hG : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun u ↦ G u i j) (G' t i j) (Icc a b) t)
    (hG' : ∀ i j, ContinuousOn (fun t ↦ G' t i j) (Icc a b))
    (hGinv_cont : ∀ i j, ContinuousOn (fun t ↦ Ginv t i j) (Icc a b))
    (hGinv_left : ∀ t ∈ Icc a b, Ginv t * G t = 1)
    (hGinv_right : ∀ t ∈ Icc a b, G t * Ginv t = 1) :
    fundMat (fun t ↦ G' t * Ginv t + G t * A t * Ginv t) a b =
      G b * fundMat A a b * Ginv a := by
  have hG_cont : ∀ i j, ContinuousOn (fun t ↦ G t i j) (Icc a b) :=
    fun i j t ht ↦ (hG t ht i j).continuousWithinAt
  have hmul_cont : ∀ {X Y : ℝ → Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, ContinuousOn (fun t ↦ X t i j) (Icc a b)) →
      (∀ i j, ContinuousOn (fun t ↦ Y t i j) (Icc a b)) →
      ∀ i j, ContinuousOn (fun t ↦ (X t * Y t) i j) (Icc a b) := fun hX hY i j ↦ by
    simpa [Matrix.mul_apply] using
      continuousOn_finsetSum Finset.univ fun k _ ↦ (hX i k).mul (hY k j)
  have hB : ∀ i j,
      ContinuousOn (fun t ↦ (G' t * Ginv t + G t * A t * Ginv t) i j) (Icc a b) := fun i j ↦
    (hmul_cont hG' hGinv_cont i j).add (hmul_cont (hmul_cont hG_cont hA) hGinv_cont i j)
  let Z : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ G t * fundMatSol A a b t * Ginv a
  have hZ_d : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun u ↦ Z u i j)
        (((G' t * Ginv t + G t * A t * Ginv t) * Z t) i j) (Icc a b) t := by
    intro t ht i j
    have h1 := hasDerivWithinAt_matN_mul (hG t ht) (fundMatSol_hasDerivWithinAt hab hA t ht)
    have h2 := hasDerivWithinAt_mat_mul_const (C := Ginv a) h1 i j
    convert h2 using 1
    have hmat :
        (G' t * Ginv t + G t * A t * Ginv t) * (G t * fundMatSol A a b t * Ginv a) =
        (G' t * fundMatSol A a b t + G t * (A t * fundMatSol A a b t)) * Ginv a := by
      rw [Matrix.add_mul]
      have hL : G' t * Ginv t * (G t * fundMatSol A a b t * Ginv a) =
          G' t * fundMatSol A a b t * Ginv a := by
        calc
          G' t * Ginv t * (G t * fundMatSol A a b t * Ginv a)
              = G' t * (Ginv t * G t) * fundMatSol A a b t * Ginv a := by
                simp only [Matrix.mul_assoc]
          _ = G' t * fundMatSol A a b t * Ginv a := by rw [hGinv_left t ht, Matrix.mul_one]
      have hR : G t * A t * Ginv t * (G t * fundMatSol A a b t * Ginv a) =
          G t * (A t * fundMatSol A a b t) * Ginv a := by
        calc
          G t * A t * Ginv t * (G t * fundMatSol A a b t * Ginv a)
              = G t * A t * (Ginv t * G t) * fundMatSol A a b t * Ginv a := by
                simp only [Matrix.mul_assoc]
          _ = G t * (A t * fundMatSol A a b t) * Ginv a := by
                rw [hGinv_left t ht, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
      rw [hL, hR, Matrix.add_mul]
    exact congrFun (congrFun hmat i) j
  have h := fundMat_eq_of_hasDerivWithinAt hab hB hZ_d
  have hZa : Z a = 1 := by
    dsimp [Z]
    rw [fundMatSol_initial, Matrix.mul_one, hGinv_right a (left_mem_Icc.mpr hab)]
  rw [hZa, Matrix.mul_one] at h
  exact h.symm

/-- Grönwall perturbation estimate for two continuous $n \times n$ complex linear matrix ODEs on
$[a, b]$. -/
lemma fundMat_dist_le {n : ℕ} {A₁ A₂ : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ} {M ε : ℝ}
    (hab : a ≤ b) (hM0 : 0 ≤ M) (hε0 : 0 ≤ ε)
    (hA₁ : ∀ i j, ContinuousOn (fun t ↦ A₁ t i j) (Icc a b))
    (hA₂ : ∀ i j, ContinuousOn (fun t ↦ A₂ t i j) (Icc a b))
    (hM₁ : ∀ t ∈ Icc a b, ∀ i j, ‖A₁ t i j‖ ≤ M)
    (hM₂ : ∀ t ∈ Icc a b, ∀ i j, ‖A₂ t i j‖ ≤ M)
    (hε : ∀ t ∈ Icc a b, ∀ i j, ‖A₁ t i j - A₂ t i j‖ ≤ ε) :
    ∀ i j, ‖fundMat A₁ a b i j - fundMat A₂ a b i j‖ ≤
      gronwallBound 0 ((n : ℝ) * M)
        ((n : ℝ) * ε * Real.exp ((n : ℝ) * M * (b - a))) (b - a) := by
  let Mnn : ℝ≥0 := ⟨M, hM0⟩
  have hK_eq : ((n * Mnn : ℝ≥0) : ℝ) = (n : ℝ) * M := by push_cast [Mnn]; rfl
  let Af₁ : ℝ → MFun n := fun t i j ↦ A₁ t i j
  let Af₂ : ℝ → MFun n := fun t i j ↦ A₂ t i j
  let f₁ : ℝ → MFun n := fun t i j ↦ fundMatSol A₁ a b t i j
  let f₂ : ℝ → MFun n := fun t i j ↦ fundMatSol A₂ a b t i j
  have hM₁' : ∀ t ∈ Icc a b, ‖Af₁ t‖ ≤ M := fun t ht ↦ (mFun_norm_le_iff hM0).mpr (hM₁ t ht)
  have hM₂' : ∀ t ∈ Icc a b, ‖Af₂ t‖ ≤ M := fun t ht ↦ (mFun_norm_le_iff hM0).mpr (hM₂ t ht)
  have hε' : ∀ t ∈ Icc a b, ‖Af₁ t - Af₂ t‖ ≤ ε := fun t ht ↦
    (mFun_norm_le_iff hε0).mpr (hε t ht)
  have hf1_d : ∀ t ∈ Icc a b, HasDerivWithinAt f₁ (mMul (Af₁ t) (f₁ t)) (Icc a b) t :=
    fun t ht ↦ hasDerivWithinAt_mFun_iff.mpr fun i j ↦ by
      simpa [Af₁, f₁, mMul_of] using fundMatSol_hasDerivWithinAt hab hA₁ t ht i j
  have hf2_d : ∀ t ∈ Icc a b, HasDerivWithinAt f₂ (mMul (Af₂ t) (f₂ t)) (Icc a b) t :=
    fun t ht ↦ hasDerivWithinAt_mFun_iff.mpr fun i j ↦ by
      simpa [Af₂, f₂, mMul_of] using fundMatSol_hasDerivWithinAt hab hA₂ t ht i j
  have hnhds_Ici : ∀ t ∈ Ico a b, Icc a b ∈ 𝓝[Ici t] t := fun t ht ↦
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun _ hu ↦ ⟨ht.1.trans hu.2, hu.1.le⟩⟩
  have hlip : ∀ t ∈ Ico a b, LipschitzOnWith (n * Mnn) (fun Y ↦ mMul (Af₁ t) Y) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun X₁ _ X₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, mMul_sub_right]
    calc
      ‖mMul (Af₁ t) (X₁ - X₂)‖ ≤ (n : ℝ) * ‖Af₁ t‖ * ‖X₁ - X₂‖ := mMul_norm_le _ _
      _ ≤ (n : ℝ) * M * ‖X₁ - X₂‖ := by gcongr; exact hM₁' t (Ico_subset_Icc_self ht)
      _ = ((n * Mnn : ℝ≥0) : ℝ) * ‖X₁ - X₂‖ := by rw [hK_eq]
  have hlip₂ : ∀ t ∈ Ico a b, LipschitzOnWith (n * Mnn) (fun Y ↦ mMul (Af₂ t) Y) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun X₁ _ X₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, mMul_sub_right]
    calc
      ‖mMul (Af₂ t) (X₁ - X₂)‖ ≤ (n : ℝ) * ‖Af₂ t‖ * ‖X₁ - X₂‖ := mMul_norm_le _ _
      _ ≤ (n : ℝ) * M * ‖X₁ - X₂‖ := by gcongr; exact hM₂' t (Ico_subset_Icc_self ht)
      _ = ((n * Mnn : ℝ≥0) : ℝ) * ‖X₁ - X₂‖ := by rw [hK_eq]
  have hf2_bound : ∀ t ∈ Icc a b, ‖f₂ t‖ ≤ Real.exp ((n : ℝ) * M * (b - a)) := by
    have h0_d : ∀ t ∈ Ico a b,
        HasDerivWithinAt (fun _ : ℝ ↦ (0 : MFun n)) (mMul (Af₂ t) 0) (Ici t) t := by
      intro t _
      have hz : mMul (Af₂ t) 0 = 0 := by ext i j; simp [mMul]
      rw [hz]
      exact hasDerivWithinAt_const t (Ici t) 0
    have hdist0 : dist (f₂ a) (0 : MFun n) ≤ 1 := by
      have hf2a : f₂ a = mOne n := by ext i j; simp [f₂, mOne_of]
      rw [hf2a, dist_zero_right]
      exact mOne_norm_le n
    have hg := dist_le_of_trajectories_ODE_of_mem hlip₂
      (fun t ht ↦ (hf2_d t ht).continuousWithinAt)
      (fun t ht ↦ (hf2_d t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds_Ici t ht))
      (fun _ _ ↦ trivial) continuousOn_const h0_d (fun _ _ ↦ trivial) hdist0
    intro t ht
    have h1 := hg t ht
    rw [dist_zero_right, one_mul, hK_eq] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hnM : 0 ≤ (n : ℝ) * M := mul_nonneg (Nat.cast_nonneg n) hM0
    nlinarith [ht.2, hnM]
  have happrox := dist_le_of_approx_trajectories_ODE_of_mem hlip
    (fun t ht ↦ (hf1_d t ht).continuousWithinAt)
    (fun t ht ↦ (hf1_d t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds_Ici t ht))
    (εf := 0) (fun t _ ↦ by simp) (fun _ _ ↦ trivial)
    (fun t ht ↦ (hf2_d t ht).continuousWithinAt)
    (fun t ht ↦ (hf2_d t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds_Ici t ht))
    (εg := (n : ℝ) * ε * Real.exp ((n : ℝ) * M * (b - a)))
    (fun t ht ↦ by
      rw [dist_eq_norm, mMul_sub_left]
      calc
        ‖mMul (Af₂ t - Af₁ t) (f₂ t)‖ ≤ (n : ℝ) * ‖Af₂ t - Af₁ t‖ * ‖f₂ t‖ := mMul_norm_le _ _
        _ = (n : ℝ) * ‖Af₁ t - Af₂ t‖ * ‖f₂ t‖ := by rw [norm_sub_rev]
        _ ≤ (n : ℝ) * ε * Real.exp ((n : ℝ) * M * (b - a)) := by
          gcongr
          · exact hε' t (Ico_subset_Icc_self ht)
          · exact hf2_bound t (Ico_subset_Icc_self ht))
    (fun _ _ ↦ trivial)
    (δ := 0) (by
      have hfa : f₁ a = f₂ a := by ext i j; simp [f₁, f₂]
      rw [hfa, dist_self])
    b (right_mem_Icc.mpr hab)
  rw [dist_eq_norm, zero_add, hK_eq] at happrox
  intro i j
  exact (mFun_entry_norm_le (f₁ b - f₂ b) i j).trans happrox

private lemma exists_upperTriangular_conj_mat2 (R : Matrix (Fin 2) (Fin 2) ℂ)
    {l₁ l₂ : ℂ} (htr : l₁ + l₂ = R.trace) (hdet : l₁ * l₂ = R.det) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ),
      IsUnit P.det ∧ P⁻¹ * R * P = !![l₁, b; 0, l₂] := by
  have hdet0 : (R - l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    have htr' : R 0 0 + R 1 1 = l₁ + l₂ := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr.symm
    have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = l₁ * l₂ := by
      simpa [Matrix.det_fin_two] using hdet.symm
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
    linear_combination hdet' - l₁ * htr'
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hRv : R.mulVec v = l₁ • v := by
    have h1 : R.mulVec v - l₁ • v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv_zero
    exact sub_eq_zero.mp h1
  have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv_ne
    ext i; fin_cases i <;> simp [h.1, h.2]
  obtain ⟨w, hdetP⟩ : ∃ w : Fin 2 → ℂ, v 0 * w 1 - w 0 * v 1 ≠ 0 := by
    rcases hv_nz with h0 | h1
    · exact ⟨![0, 1], by simp [h0]⟩
    · exact ⟨![1, 0], by simp [h1]⟩
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, w 0; v 1, w 1]
  have hPdet : P.det ≠ 0 := by
    simpa [P, Matrix.det_fin_two] using hdetP
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  let T : Matrix (Fin 2) (Fin 2) ℂ := P⁻¹ * R * P
  have hPT : P * T = R * P := by
    dsimp [T]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPunit, Matrix.one_mul]
  have hcol0 : P.mulVec (fun i ↦ T i 0) = P.mulVec ![l₁, 0] := by
    have h1 : (P * T).mulVec ![1, 0] = (R * P).mulVec ![1, 0] := by rw [hPT]
    have hPv : P.mulVec ![1, 0] = v := by
      ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct]
    have hPT0 : (P * T).mulVec ![1, 0] = P.mulVec (fun i ↦ T i 0) := by
      rw [← Matrix.mulVec_mulVec]
      congr 1
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    have hRP0 : (R * P).mulVec ![1, 0] = P.mulVec ![l₁, 0] := by
      rw [← Matrix.mulVec_mulVec, hPv, hRv]
      ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, mul_comm]
    rw [← hPT0, h1, hRP0]
  have hTcol0 : (fun i ↦ T i 0) = ![l₁, 0] := by
    have h := congrArg P⁻¹.mulVec hcol0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPunit,
      Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact h
  have hT00 : T 0 0 = l₁ := congrFun hTcol0 0
  have hT10 : T 1 0 = 0 := congrFun hTcol0 1
  have hTtr : T.trace = R.trace := by
    dsimp [T]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPunit, Matrix.one_mul]
  have hT11 : T 1 1 = l₂ := by
    have h1 : T.trace = l₁ + l₂ := hTtr.trans htr.symm
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hT00] at h1
    exact add_left_cancel h1
  refine ⟨P, T 0 1, hPunit, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, hT00, hT10, hT11]

/-- Spectral trace and determinant formula for a constant-coefficient $2 \times 2$ complex linear
ODE $Y'(t) = (c R) Y(t)$ on $[0, 1]$ with eigenvalues $l_1, l_2$ of $R$. -/
theorem fundMat_const_trace_det (R : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) {l₁ l₂ : ℂ}
    (htr : l₁ + l₂ = R.trace) (hdet : l₁ * l₂ = R.det) :
    (fundMat (fun _ ↦ c • R) 0 1).trace = Complex.exp (c * l₁) + Complex.exp (c * l₂) ∧
      (fundMat (fun _ ↦ c • R) 0 1).det = Complex.exp (c * (l₁ + l₂)) := by
  obtain ⟨P, b, hPunit, hT_eq⟩ := exists_upperTriangular_conj_mat2 R htr hdet
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![l₁, b; 0, l₂]
  have hA_cont : ∀ i j, ContinuousOn (fun _ : ℝ ↦ (c • R) i j) (Icc 0 1) :=
    fun _ _ ↦ continuousOn_const
  have hT_cont : ∀ i j, ContinuousOn (fun _ : ℝ ↦ (c • T) i j) (Icc 0 1) :=
    fun _ _ ↦ continuousOn_const
  have hconj : fundMat (fun _ ↦ c • T) 0 1 = P⁻¹ * fundMat (fun _ ↦ c • R) 0 1 * P := by
    have hg := fundMat_gauge (A := fun _ ↦ c • R) (G := fun _ ↦ P⁻¹) (G' := fun _ ↦ 0)
      (Ginv := fun _ ↦ P) zero_le_one hA_cont
      (fun t _ i j ↦ hasDerivWithinAt_const t (Icc 0 1) (P⁻¹ i j))
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const)
      (fun _ _ ↦ Matrix.mul_nonsing_inv _ hPunit)
      (fun _ _ ↦ Matrix.nonsing_inv_mul _ hPunit)
    have hB_eq : (fun _ : ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ) * P + P⁻¹ * (c • R) * P) =
        fun _ ↦ c • T := by
      ext _ i j
      have h1 : (0 : Matrix (Fin 2) (Fin 2) ℂ) * P + P⁻¹ * (c • R) * P = c • T := by
        rw [Matrix.zero_mul, zero_add, Matrix.mul_smul, Matrix.smul_mul, hT_eq]
      exact congrFun (congrFun h1 i) j
    rwa [hB_eq] at hg
  have htr_eq : (fundMat (fun _ ↦ c • T) 0 1).trace = (fundMat (fun _ ↦ c • R) 0 1).trace := by
    rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPunit,
      Matrix.one_mul]
  have hdet_eq : (fundMat (fun _ ↦ c • T) 0 1).det = (fundMat (fun _ ↦ c • R) 0 1).det := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm,
      Ring.inverse_mul_cancel _ hPunit, one_mul]
  rw [← htr_eq, ← hdet_eq]
  have hd_exp : ∀ (α : ℂ) (t : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (α * (u : ℂ)))
        (α * Complex.exp (α * (t : ℂ))) (Icc 0 1) t := by
    intro α t
    have h1 : HasDerivAt (fun u : ℝ ↦ α * (u : ℂ)) α t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (α * (u : ℂ)))
        (Complex.exp (α * (t : ℂ)) * α) t :=
      (Complex.hasDerivAt_exp (α * (t : ℂ))).comp t h1
    simpa [mul_comm] using h2.hasDerivWithinAt
  by_cases hl : l₁ = l₂
  · subst hl
    let Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
      !![Complex.exp (c * l₁ * (t : ℂ)), c * b * (t : ℂ) * Complex.exp (c * l₁ * (t : ℂ));
         0, Complex.exp (c * l₁ * (t : ℂ))]
    have hY_d : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
        HasDerivWithinAt (fun u ↦ Y u i j) (((c • T) * Y t) i j) (Icc 0 1) t := by
      intro t _ i j
      fin_cases i <;> fin_cases j
      · simpa [Y, T, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using hd_exp (c * l₁) t
      · have hd1 : HasDerivWithinAt (fun u : ℝ ↦ c * b * (u : ℂ)) (c * b) (Icc 0 1) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (c * b)).hasDerivWithinAt
        have hmul := hd1.fun_mul (hd_exp (c * l₁) t)
        convert hmul using 1
        · ext u; simp [Y]
        · simp [Y, T, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simpa [Y, T, Matrix.mul_apply, Fin.sum_univ_two] using
          hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ)
      · simpa [Y, T, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using hd_exp (c * l₁) t
    have hY0 : Y 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
    have hY1 : Y 1 = fundMat (fun _ ↦ c • T) 0 1 := by
      have h := fundMat_eq_of_hasDerivWithinAt zero_le_one hT_cont hY_d
      simpa [hY0] using h
    rw [← hY1]
    constructor
    · simp [Y, Matrix.trace, Fin.sum_univ_two]
    · simp [Y, Matrix.det_fin_two, ← Complex.exp_add, mul_add]
  · have hsub_ne : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hl
    let Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
      !![Complex.exp (c * l₁ * (t : ℂ)),
         b / (l₁ - l₂) * (Complex.exp (c * l₁ * (t : ℂ)) - Complex.exp (c * l₂ * (t : ℂ)));
         0, Complex.exp (c * l₂ * (t : ℂ))]
    have hY_d : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
        HasDerivWithinAt (fun u ↦ Y u i j) (((c • T) * Y t) i j) (Icc 0 1) t := by
      intro t _ i j
      fin_cases i <;> fin_cases j
      · simpa [Y, T, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using hd_exp (c * l₁) t
      · have hd := ((hd_exp (c * l₁) t).fun_sub (hd_exp (c * l₂) t)).const_mul (b / (l₁ - l₂))
        convert hd using 1
        · ext u; simp [Y]
        · simp [Y, T, Matrix.mul_apply, Fin.sum_univ_two]
          field_simp [hsub_ne]
          ring
      · simpa [Y, T, Matrix.mul_apply, Fin.sum_univ_two] using
          hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ)
      · simpa [Y, T, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using hd_exp (c * l₂) t
    have hY0 : Y 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
    have hY1 : Y 1 = fundMat (fun _ ↦ c • T) 0 1 := by
      have h := fundMat_eq_of_hasDerivWithinAt zero_le_one hT_cont hY_d
      simpa [hY0] using h
    rw [← hY1]
    constructor
    · simp [Y, Matrix.trace, Fin.sum_univ_two]
    · simp [Y, Matrix.det_fin_two, ← Complex.exp_add, mul_add]

end FundamentalMatrix

end Dynamics
