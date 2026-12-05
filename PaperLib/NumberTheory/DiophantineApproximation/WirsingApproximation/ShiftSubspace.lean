/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.Analysis.Polynomial.SupNorm.Basic

/-!
# Polynomial Shift Subspaces, Generalized Resultants, and Hasse-Derivative Determinants

This file develops the linear-algebraic theory of polynomial shift subspaces (generalized resultant
filtration spaces) over an arbitrary field `K`, together with Taylor invariance of Hasse-derivative
determinants, real determinant lower bounds for integer polynomials, and coprime degree-padding for
integer polynomials, under standard Lean axioms.

Given a degree cutoff `N : ℕ` and a family `A : Set K[X]`, `PaperLib.Polynomial.shiftBasis N A`
consists of the monomial shifts `X ^ j * Q` for `Q ∈ A \ {0}` with `Q.natDegree ≤ N` and
`j ≤ N - Q.natDegree`. Its `K`-linear span `PaperLib.Polynomial.shiftSubspace N A` lies in
`Polynomial.degreeLE K N` and has finite dimension `PaperLib.Polynomial.shiftSubspaceDim A N`.
When every `Q ∈ A` has degree at most `n`, the sequence `N ↦ shiftSubspaceDim A N` is strictly
increasing and concave for `N ≥ n`; when `Ideal.span A = ⊤`, the space reaches full dimension
`2 * n` at `N = 2 * n - 1`, yielding quantitative dimension lower bounds at intermediate degrees
`n + k`.

## Main definitions

* `PaperLib.Polynomial.shiftBasis`, `PaperLib.Polynomial.shiftSubspace`,
  `PaperLib.Polynomial.shiftSubspaceDim`: monomial shift basis, spanned `K`-submodule, and
  dimension function.

## Main results

* `PaperLib.Polynomial.shiftSubspaceDim_le_succ`: one-step monotonicity of `shiftSubspaceDim A`.
* `PaperLib.Polynomial.shiftSubspace_succ_eq_sup_map_mulX`,
  `PaperLib.Polynomial.shiftSubspaceDim_lt_succ`, `PaperLib.Polynomial.shiftSubspaceDim_concave`,
  `PaperLib.Polynomial.shiftSubspaceDim_sub_le_sub`,
  `PaperLib.Polynomial.shiftSubspaceDim_sub_ge_sub`: one-step recurrence, strict monotonicity, and
  concavity of `shiftSubspaceDim A`.
* `PaperLib.Polynomial.shiftSubspace_two_mul_sub_one_eq_degreeLE`,
  `PaperLib.Polynomial.shiftSubspaceDim_two_mul_sub_one`: full generation at degree `2 * n - 1`
  when `Ideal.span A = ⊤`.
* `PaperLib.Polynomial.two_mul_add_card_le_shiftSubspaceDim`: lower bound
  `2 * k + s.card ≤ shiftSubspaceDim (s : Set K[X]) (n + k)` for linearly independent coprime
  families.
* `PaperLib.Polynomial.shiftSubspaceDim_ge_of_coprime_pair`,
  `PaperLib.Polynomial.shiftSubspace_eq_degreeLE_of_coprime_pair`,
  `PaperLib.Polynomial.shiftSubspaceDim_eq_of_coprime_pair`: dimension bounds and full generation
  for linearly independent families whose first two polynomials are coprime.
* `PaperLib.Polynomial.det_hasseDeriv_eval_eq_det_coeff`,
  `PaperLib.Polynomial.abs_aeval_hasseDeriv_le_supNorm`,
  `PaperLib.Polynomial.one_le_const_mul_sum_abs_aeval_mul_prod_supNorm`,
  `PaperLib.Polynomial.one_le_const_mul_prod_supNorm_mul_sum_div`,
  `PaperLib.Polynomial.one_le_const_mul_sum_aeval_mul_derivative_mul_prod_supNorm`: Taylor
  invariance of Hasse-derivative determinants and cofactor lower bounds for integer polynomials.
* `PaperLib.Polynomial.isCoprime_map_rat_iff_map_real`,
  `PaperLib.Polynomial.exists_shift_coprime_exact_natDegree`: equivalence of `ℚ`- and
  `ℝ`-coprimality and coprime degree-padding by linear powers.

## References

* H. Davenport and W. M. Schmidt, *Approximation to real numbers by quadratic irrationals*,
  Acta Arith. 13 (1967), DOI: `10.4064/aa-13-2-169-176`.
* H. Davenport and W. M. Schmidt, *Approximation to real numbers by algebraic integers*,
  Acta Arith. 15 (1969), DOI: `10.4064/aa-15-4-393-416`.
* H. Esnault and E. Viehweg, *Dyson's lemma for polynomials in several variables (and the theorem
  of Roth)*, Invent. Math. 78 (1984), DOI: `10.1007/bf01388445`.
* W. M. Schmidt, *On heights of algebraic subspaces and Diophantine approximations*,
  Ann. of Math. 85 (1967), DOI: `10.2307/1970352`.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Math., Springer, 1980,
  DOI: `10.1007/978-3-540-38645-2`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Shift basis, shift subspace, and dimension API -/

section ShiftSubspace

variable {K : Type*} [Field K]

/-- The set of monomial shifts `X ^ j * Q` of nonzero polynomials `Q ∈ A` of degree at most `N`,
with `j ≤ N - Q.natDegree` (`\label{def:wa-shift-subspace}`). -/
def shiftBasis (N : ℕ) (A : Set K[X]) : Set K[X] :=
  {P | ∃ Q ∈ A, Q ≠ 0 ∧ Q.natDegree ≤ N ∧ ∃ j ≤ N - Q.natDegree, P = X ^ j * Q}

/-- Explicit set-builder formula for `PaperLib.Polynomial.shiftBasis`. -/
theorem shiftBasis_def (N : ℕ) (A : Set K[X]) :
    shiftBasis N A =
      {P | ∃ Q ∈ A, Q ≠ 0 ∧ Q.natDegree ≤ N ∧ ∃ j ≤ N - Q.natDegree, P = X ^ j * Q} := by rfl

@[grind =]
theorem mem_shiftBasis_iff {N : ℕ} {A : Set K[X]} {P : K[X]} :
    P ∈ shiftBasis N A ↔
      ∃ Q ∈ A, Q ≠ 0 ∧ Q.natDegree ≤ N ∧ ∃ j ≤ N - Q.natDegree, P = X ^ j * Q := by rfl

/-- Monotonicity of `PaperLib.Polynomial.shiftBasis` in both the degree bound and the generator
set. -/
theorem shiftBasis_mono {M N : ℕ} {A B : Set K[X]} (hMN : M ≤ N) (hAB : A ⊆ B) :
    shiftBasis M A ⊆ shiftBasis N B := fun _ ⟨Q, hQA, hQ0, hQdeg, j, hj, hP⟩ ↦
  ⟨Q, hAB hQA, hQ0, hQdeg.trans hMN, j, hj.trans (Nat.sub_le_sub_right hMN _), hP⟩

/-- Nonzero elements of `A` of degree at most `N` belong to `shiftBasis N A` (via `j = 0`). -/
theorem subset_shiftBasis_of_natDegree_le {N : ℕ} {A : Set K[X]}
    (hdeg : ∀ Q ∈ A, Q.natDegree ≤ N) : A \ {0} ⊆ shiftBasis N A :=
  fun Q ⟨hQA, hQ0⟩ ↦ ⟨Q, hQA, hQ0, hdeg Q hQA, 0, Nat.zero_le _, by simp⟩

@[simp] theorem shiftBasis_empty (N : ℕ) : shiftBasis N (∅ : Set K[X]) = ∅ := by
  ext; simp [mem_shiftBasis_iff]

@[simp] theorem shiftBasis_singleton_zero (N : ℕ) : shiftBasis N ({0} : Set K[X]) = ∅ := by
  ext; simp [mem_shiftBasis_iff]

@[simp] theorem shiftBasis_union (N : ℕ) (A B : Set K[X]) :
    shiftBasis N (A ∪ B) = shiftBasis N A ∪ shiftBasis N B := by
  ext; simp only [mem_shiftBasis_iff, Set.mem_union]; aesop

@[simp] theorem shiftBasis_diff_zero (N : ℕ) (A : Set K[X]) :
    shiftBasis N (A \ {0}) = shiftBasis N A := by
  ext; simp only [mem_shiftBasis_iff, Set.mem_sdiff, Set.mem_singleton_iff]; aesop

/-- The `K`-submodule of `K[X]` spanned by `PaperLib.Polynomial.shiftBasis N A`
(`\label{def:wa-shift-subspace}`). -/
noncomputable def shiftSubspace (N : ℕ) (A : Set K[X]) : Submodule K K[X] :=
  Submodule.span K (shiftBasis N A)

/-- Explicit span formula for `PaperLib.Polynomial.shiftSubspace`. -/
theorem shiftSubspace_def (N : ℕ) (A : Set K[X]) :
    shiftSubspace N A = Submodule.span K (shiftBasis N A) := by rfl

/-- Monotonicity of `PaperLib.Polynomial.shiftSubspace` in both the degree bound and the generator
set. -/
theorem shiftSubspace_mono {M N : ℕ} {A B : Set K[X]} (hMN : M ≤ N) (hAB : A ⊆ B) :
    shiftSubspace M A ≤ shiftSubspace N B := Submodule.span_mono (shiftBasis_mono hMN hAB)

/-- Monotonicity of `PaperLib.Polynomial.shiftSubspace` in the generator set `A`. -/
theorem shiftSubspace_mono_set (N : ℕ) {A B : Set K[X]} (hAB : A ⊆ B) :
    shiftSubspace N A ≤ shiftSubspace N B := shiftSubspace_mono le_rfl hAB

/-- Monotonicity of `PaperLib.Polynomial.shiftSubspace` in the degree bound `N`. -/
theorem shiftSubspace_mono_deg {M N : ℕ} (hMN : M ≤ N) (A : Set K[X]) :
    shiftSubspace M A ≤ shiftSubspace N A := shiftSubspace_mono hMN Set.Subset.rfl

@[simp] theorem shiftSubspace_empty (N : ℕ) : shiftSubspace N (∅ : Set K[X]) = ⊥ := by
  simp [shiftSubspace]

@[simp] theorem shiftSubspace_singleton_zero (N : ℕ) : shiftSubspace N ({0} : Set K[X]) = ⊥ := by
  simp [shiftSubspace]

@[simp] theorem shiftSubspace_union (N : ℕ) (A B : Set K[X]) :
    shiftSubspace N (A ∪ B) = shiftSubspace N A ⊔ shiftSubspace N B := by
  rw [shiftSubspace, shiftBasis_union, Submodule.span_union, ← shiftSubspace, ← shiftSubspace]

@[simp] theorem shiftSubspace_diff_zero (N : ℕ) (A : Set K[X]) :
    shiftSubspace N (A \ {0}) = shiftSubspace N A := by
  rw [shiftSubspace, shiftBasis_diff_zero, ← shiftSubspace]

/-- Every polynomial in `PaperLib.Polynomial.shiftSubspace N A` has degree at most `N`. -/
theorem shiftSubspace_le_degreeLE (N : ℕ) (A : Set K[X]) :
    shiftSubspace N A ≤ degreeLE K N := by
  rw [shiftSubspace, Submodule.span_le]; rintro P ⟨Q, -, hQ0, _, j, hj, rfl⟩
  rw [SetLike.mem_coe, mem_degreeLE]; refine degree_le_of_natDegree_le ?_
  rw [natDegree_mul (pow_ne_zero j X_ne_zero) hQ0, natDegree_X_pow]; omega

private lemma finrank_degreeLE_eq (N : ℕ) :
    Module.finrank K (degreeLE K (N : WithBot ℕ)) = N + 1 := by
  rw [← degreeLT_succ_eq_degreeLE, Module.finrank_eq_card_basis (degreeLT.basis K (N + 1)),
    Fintype.card_fin]

private instance finiteDimensional_degreeLE (N : ℕ) :
    FiniteDimensional K (degreeLE K (N : WithBot ℕ)) := by
  rw [← degreeLT_succ_eq_degreeLE]; infer_instance

/-- `PaperLib.Polynomial.shiftSubspace N A` is finite-dimensional over `K`. -/
instance instFiniteDimensionalShiftSubspace (N : ℕ) (A : Set K[X]) :
    FiniteDimensional K (shiftSubspace N A) :=
  Submodule.finiteDimensional_of_le (shiftSubspace_le_degreeLE N A)

/-- The `K`-dimension of `PaperLib.Polynomial.shiftSubspace N A`
(`\label{def:wa-shift-subspace}`). -/
noncomputable def shiftSubspaceDim (A : Set K[X]) (N : ℕ) : ℕ :=
  Module.finrank K (shiftSubspace N A)

/-- Explicit `Module.finrank` formula for `PaperLib.Polynomial.shiftSubspaceDim`. -/
theorem shiftSubspaceDim_def (A : Set K[X]) (N : ℕ) :
    shiftSubspaceDim A N = Module.finrank K (shiftSubspace N A) := by rfl

/-- Monotonicity of `PaperLib.Polynomial.shiftSubspaceDim` in both arguments. -/
theorem shiftSubspaceDim_mono {M N : ℕ} {A B : Set K[X]} (hMN : M ≤ N) (hAB : A ⊆ B) :
    shiftSubspaceDim A M ≤ shiftSubspaceDim B N :=
  Submodule.finrank_mono (shiftSubspace_mono hMN hAB)

/-- One-step monotonicity `shiftSubspaceDim A N ≤ shiftSubspaceDim A (N + 1)` in the degree
cutoff. -/
theorem shiftSubspaceDim_le_succ (A : Set K[X]) (N : ℕ) :
    shiftSubspaceDim A N ≤ shiftSubspaceDim A (N + 1) :=
  shiftSubspaceDim_mono (Nat.le_succ N) Set.Subset.rfl

/-- Upper bound `shiftSubspaceDim A N ≤ N + 1` coming from `shiftSubspace N A ≤ degreeLE K N`. -/
theorem shiftSubspaceDim_le (A : Set K[X]) (N : ℕ) : shiftSubspaceDim A N ≤ N + 1 := by
  rw [shiftSubspaceDim, ← finrank_degreeLE_eq (K := K) N]
  exact Submodule.finrank_mono (shiftSubspace_le_degreeLE N A)

@[simp] theorem shiftSubspaceDim_empty (N : ℕ) : shiftSubspaceDim (∅ : Set K[X]) N = 0 := by
  simp [shiftSubspaceDim]

@[simp] theorem shiftSubspaceDim_singleton_zero (N : ℕ) :
    shiftSubspaceDim ({0} : Set K[X]) N = 0 := by simp [shiftSubspaceDim]

/-! ### 2. One-step recurrence, strict monotonicity, and concavity -/

/-- Multiplying any element of `shiftSubspace N A` by `X` lands in `shiftSubspace (N + 1) A`. -/
theorem map_mulX_shiftSubspace_le (N : ℕ) (A : Set K[X]) :
    (shiftSubspace N A).map (LinearMap.mulLeft K (X : K[X])) ≤ shiftSubspace (N + 1) A := by
  rw [shiftSubspace, Submodule.map_span_le]; rintro Q ⟨P, hPA, hP0, hPdeg, j, hj, rfl⟩
  exact Submodule.subset_span ⟨P, hPA, hP0, hPdeg.trans (Nat.le_succ N), j + 1, by omega,
    by simp [pow_succ', mul_assoc]⟩

/-- One-step recurrence: once `N` is at least the maximum degree `n` of polynomials in `A`,
`shiftSubspace (N + 1) A = shiftSubspace N A ⊔ X · shiftSubspace N A`
(`\label{lem:wa-shift-concavity}`). -/
theorem shiftSubspace_succ_eq_sup_map_mulX {n N : ℕ} {A : Set K[X]}
    (hdeg : ∀ Q ∈ A, Q.natDegree ≤ n) (hnN : n ≤ N) :
    shiftSubspace (N + 1) A =
      shiftSubspace N A ⊔ (shiftSubspace N A).map (LinearMap.mulLeft K (X : K[X])) := by
  apply le_antisymm _
    (sup_le (shiftSubspace_mono_deg (Nat.le_succ N) A) (map_mulX_shiftSubspace_le N A))
  rw [shiftSubspace, Submodule.span_le]; rintro P ⟨Q, hQA, hQ0, -, j, hj, rfl⟩
  have hQN : Q.natDegree ≤ N := (hdeg Q hQA).trans hnN
  rcases j with _ | j
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Q, hQA, hQ0, hQN, 0, Nat.zero_le _, rfl⟩)
  · exact Submodule.mem_sup_right ⟨X ^ j * Q,
      Submodule.subset_span ⟨Q, hQA, hQ0, hQN, j, by omega, rfl⟩, by simp [pow_succ', mul_assoc]⟩

/-- Strict monotonicity of `shiftSubspaceDim A`: if `A` contains a nonzero polynomial and every
polynomial in `A` has degree at most `n ≤ N`, then
`shiftSubspaceDim A N + 1 ≤ shiftSubspaceDim A (N + 1)` (`\label{lem:wa-shift-concavity}`). -/
theorem shiftSubspaceDim_lt_succ {n N : ℕ} {A : Set K[X]}
    (hne : ∃ Q ∈ A, Q ≠ 0) (hdeg : ∀ Q ∈ A, Q.natDegree ≤ n) (hnN : n ≤ N) :
    shiftSubspaceDim A N + 1 ≤ shiftSubspaceDim A (N + 1) := by
  obtain ⟨Q, hQA, hQ0⟩ := hne
  let S : Set ℕ := {d | ∃ P ∈ shiftSubspace N A, P ≠ 0 ∧ P.natDegree = d}
  have hSne : S.Nonempty := ⟨Q.natDegree, Q,
    Submodule.subset_span ⟨Q, hQA, hQ0, (hdeg Q hQA).trans hnN, 0, Nat.zero_le _, by simp⟩,
    hQ0, rfl⟩
  have hSbdd : BddAbove S := ⟨N, by
    rintro d ⟨P, hPV, -, rfl⟩
    exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (shiftSubspace_le_degreeLE N A hPV))⟩
  obtain ⟨P, hPV, hP0, hPd⟩ := Nat.sSup_mem hSne hSbdd
  have hXP0 : X * P ≠ 0 := mul_ne_zero X_ne_zero hP0
  have hXP_notMem : X * P ∉ shiftSubspace N A := fun hmem ↦ by
    have hle : (X * P).natDegree ≤ P.natDegree :=
      hPd ▸ le_csSup hSbdd ⟨X * P, hmem, hXP0, rfl⟩
    rw [natDegree_mul X_ne_zero hP0, natDegree_X] at hle; omega
  have hle : shiftSubspace N A ⊔ Submodule.span K {X * P} ≤ shiftSubspace (N + 1) A :=
    sup_le (shiftSubspace_mono_deg (Nat.le_succ N) A)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (map_mulX_shiftSubspace_le N A ⟨P, hPV, rfl⟩))
  have : FiniteDimensional K ↥(shiftSubspace N A ⊔ Submodule.span K {X * P}) :=
    Submodule.finiteDimensional_of_le hle
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (shiftSubspace N A) (Submodule.span K {X * P})
  rw [(Submodule.disjoint_span_singleton_of_notMem hXP_notMem).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hXP0] at hfin
  exact hfin ▸ Submodule.finrank_mono hle

/-- Concavity of `shiftSubspaceDim A` above the maximum generator degree `n`: for `n ≤ m`,
`shiftSubspaceDim A (m + 2) + shiftSubspaceDim A m ≤ 2 * shiftSubspaceDim A (m + 1)`
(`\label{lem:wa-shift-concavity}`). -/
theorem shiftSubspaceDim_concave {n m : ℕ} {A : Set K[X]}
    (hdeg : ∀ Q ∈ A, Q.natDegree ≤ n) (hnm : n ≤ m) :
    shiftSubspaceDim A (m + 2) + shiftSubspaceDim A m ≤ 2 * shiftSubspaceDim A (m + 1) := by
  let V₀ := shiftSubspace m A
  let V₁ := shiftSubspace (m + 1) A
  let V₂ := shiftSubspace (m + 2) A
  let mulX₁₂ : V₁ →ₗ[K] V₂ :=
    { toFun := fun v ↦ ⟨X * v.1, map_mulX_shiftSubspace_le (m + 1) A ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (mul_add X u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (mul_smul_comm c X v.1) }
  let φ := Submodule.mapQ (V₀.comap V₁.subtype) (V₁.comap V₂.subtype) mulX₁₂
    (fun v hv ↦ map_mulX_shiftSubspace_le m A ⟨v.1, hv, rfl⟩)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hv₂ : v.1 ∈ V₁ ⊔ V₁.map (LinearMap.mulLeft K (X : K[X])) := by
      rw [← shiftSubspace_succ_eq_sup_map_mulX hdeg (by omega : n ≤ m + 1)]; exact v.2
    obtain ⟨u, hu, _, ⟨z, hz, rfl⟩, huv⟩ := Submodule.mem_sup.mp hv₂
    refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq]; change X * z - v.1 ∈ V₁
    have hsub : X * z - v.1 = -u := by change u + X * z = v.1 at huv; rw [← huv]; ring
    exact hsub ▸ V₁.neg_mem hu
  have hdim_le := LinearMap.finrank_le_finrank_of_surjective hφ_surj
  have hq₁ := Submodule.finrank_quotient_add_finrank (V₀.comap V₁.subtype)
  have hq₂ := Submodule.finrank_quotient_add_finrank (V₁.comap V₂.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe (shiftSubspace_mono_deg (Nat.le_succ m) A)).finrank_eq]
    at hq₁
  rw [(Submodule.comapSubtypeEquivOfLe (shiftSubspace_mono_deg (Nat.le_succ (m + 1)) A)).finrank_eq]
    at hq₂
  change _ + shiftSubspaceDim A m = shiftSubspaceDim A (m + 1) at hq₁
  change _ + shiftSubspaceDim A (m + 1) = shiftSubspaceDim A (m + 2) at hq₂
  omega

/-- Integer first-difference formulation of concavity for `shiftSubspaceDim A`: for `n < i`,
`(shiftSubspaceDim A (i + 1) : ℤ) - shiftSubspaceDim A i ≤
  shiftSubspaceDim A i - shiftSubspaceDim A (i - 1)` (`\label{lem:wa-shift-concavity}`). -/
theorem shiftSubspaceDim_sub_ge_sub {n i : ℕ} {A : Set K[X]}
    (hdeg : ∀ Q ∈ A, Q.natDegree ≤ n) (hni : n < i) :
    (shiftSubspaceDim A (i + 1) : ℤ) - shiftSubspaceDim A i ≤
      shiftSubspaceDim A i - shiftSubspaceDim A (i - 1) := by
  have hconc := shiftSubspaceDim_concave hdeg (by omega : n ≤ i - 1)
  rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at hconc; omega

/-- Natural-number first-difference formulation of concavity for `shiftSubspaceDim A`: for `n < N`,
`shiftSubspaceDim A (N + 1) - shiftSubspaceDim A N ≤
  shiftSubspaceDim A N - shiftSubspaceDim A (N - 1)` (`\label{lem:wa-shift-concavity}`). -/
theorem shiftSubspaceDim_sub_le_sub {n N : ℕ} {A : Set K[X]}
    (hdeg : ∀ Q ∈ A, Q.natDegree ≤ n) (hnN : n < N) :
    shiftSubspaceDim A (N + 1) - shiftSubspaceDim A N ≤
      shiftSubspaceDim A N - shiftSubspaceDim A (N - 1) := by
  have hconc := shiftSubspaceDim_concave hdeg (by omega : n ≤ N - 1)
  have hmono₁ := shiftSubspaceDim_le_succ A (N - 1)
  have hmono₂ := shiftSubspaceDim_le_succ A N
  rw [show N - 1 + 2 = N + 1 by omega, show N - 1 + 1 = N by omega] at hconc
  rw [show N - 1 + 1 = N by omega] at hmono₁; omega

/-! ### 3. Full generation of `degreeLE` for coprime families -/

private lemma mul_mem_shiftSubspace_of_natDegree_le {N : ℕ} {A : Set K[X]} {P₀ q : K[X]}
    (hP₀A : P₀ ∈ A) (hP₀0 : P₀ ≠ 0) (hP₀N : P₀.natDegree ≤ N)
    (hq : q = 0 ∨ q.natDegree + P₀.natDegree ≤ N) : q * P₀ ∈ shiftSubspace N A := by
  rw [← sum_monomial_eq q, sum_def, Finset.sum_mul]; refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hi_deg : i ≤ q.natDegree := le_natDegree_of_mem_supp i hi
  have hiN : i ≤ N - P₀.natDegree := by rcases hq with rfl | hle <;> [simp at hi; omega]
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨P₀, hP₀A, hP₀0, hP₀N, i, hiN, rfl⟩)

/-- Full generation of `degreeLE K (2 * n - 1)`: if `1 ≤ n`, every `Q ∈ A` has degree at most `n`,
and `Ideal.span A = ⊤`, then `shiftSubspace (2 * n - 1) A = degreeLE K (2 * n - 1)`
(`\label{prop:wa-shift-full}`). -/
theorem shiftSubspace_two_mul_sub_one_eq_degreeLE {n : ℕ} {A : Set K[X]}
    (hn : 1 ≤ n) (hdeg : ∀ Q ∈ A, Q.natDegree ≤ n) (hspan : Ideal.span A = ⊤) :
    shiftSubspace (2 * n - 1) A = degreeLE K (2 * n - 1 : ℕ) := by
  have hne : ∃ P₀ ∈ A, P₀ ≠ 0 := by
    by_contra! hzero; exact top_ne_bot (hspan.symm.trans (Ideal.span_eq_bot.mpr hzero))
  obtain ⟨P₀, hP₀A, hP₀0⟩ := hne
  by_cases hd0 : P₀.natDegree = 0
  · apply le_antisymm (shiftSubspace_le_degreeLE _ _); intro f hf
    obtain ⟨c, hc0, rfl⟩ : ∃ c : K, c ≠ 0 ∧ C c = P₀ :=
      ⟨P₀.coeff 0, fun h ↦ hP₀0 (eq_C_of_natDegree_eq_zero hd0 ▸ by simp [h]),
        (eq_C_of_natDegree_eq_zero hd0).symm⟩
    have hmul : (C c⁻¹ * f) * C c ∈ shiftSubspace (2 * n - 1) A := by
      refine mul_mem_shiftSubspace_of_natDegree_le hP₀A hP₀0 (by omega) ?_
      by_cases hcf : C c⁻¹ * f = 0
      · exact Or.inl hcf
      · have hf_deg := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hf)
        have h1 := natDegree_C_mul_le c⁻¹ f; exact Or.inr (by omega)
    have heq : (C c⁻¹ * f) * C c = f := by
      rw [mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
    rwa [heq] at hmul
  · set d₀ := P₀.natDegree
    have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero hd0
    have hd₀_le : d₀ ≤ n := hdeg P₀ hP₀A
    let I : Ideal K[X] := Ideal.span {P₀}
    let π : K[X] →ₐ[K] K[X] ⧸ I := Ideal.Quotient.mkₐ K I
    let W : ℕ → Submodule K (K[X] ⧸ I) := fun N ↦ (shiftSubspace N A).map π.toLinearMap
    have hfinQ : Module.finrank K (K[X] ⧸ I) = d₀ := finrank_quotient_span_eq_natDegree
    have : FiniteDimensional K (K[X] ⧸ I) :=
      FiniteDimensional.of_finrank_pos (by rw [hfinQ]; omega)
    have hW_rec : ∀ N ≥ n, W (N + 1) = W N ⊔ (W N).map (LinearMap.mulLeft K (π X)) := fun N hN ↦ by
      simp only [W]; rw [shiftSubspace_succ_eq_sup_map_mulX hdeg hN, Submodule.map_sup,
        ← Submodule.map_comp, ← Submodule.map_comp]
      rw [show π.toLinearMap.comp (LinearMap.mulLeft K (X : K[X])) =
        (LinearMap.mulLeft K (π X)).comp π.toLinearMap from
          LinearMap.ext fun f ↦ by simp [LinearMap.mulLeft_apply, map_mul]]
    have hW_top_of_eq : ∀ N ≥ n, W (N + 1) = W N → W N = ⊤ := fun N hN heq ↦ by
      have hmul_closed : ∀ w ∈ W N, π X * w ∈ W N := fun w hw ↦
        heq ▸ (hW_rec N hN).symm ▸ Submodule.mem_sup_right ⟨w, hw, rfl⟩
      have hpoly_closed : ∀ p : K[X], ∀ w ∈ W N, π p * w ∈ W N := fun p ↦ by
        induction p using Polynomial.induction_on with
        | C a =>
          refine fun w hw ↦ ?_
          have hC : π (C a) * w = a • w := by
            rw [show C a = a • (1 : K[X]) by rw [smul_eq_C_mul, mul_one], map_smul, map_one,
              smul_mul_assoc, one_mul]
          exact hC ▸ (W N).smul_mem a hw
        | add p q hp hq =>
          exact fun w hw ↦ by rw [map_add, add_mul]; exact (W N).add_mem (hp w hw) (hq w hw)
        | monomial m a _ =>
          refine fun w hw ↦ ?_
          have hpow : ∀ k : ℕ, π (X ^ k) * w ∈ W N := fun k ↦ by
            induction k with
            | zero => simpa using hw
            | succ k ih => rw [pow_succ', map_mul, mul_assoc]; exact hmul_closed _ ih
          rw [← smul_eq_C_mul, map_smul, smul_mul_assoc]
          exact (W N).smul_mem a (hpow (m + 1))
      have hone_mem : (1 : K[X] ⧸ I) ∈ W N := by
        refine Submodule.span_induction (p := fun r _ ↦ π r ∈ W N) ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [map_add]; exact (W N).add_mem hx hy)
          (fun a x _ hx ↦ by rw [smul_eq_mul, map_mul]; exact hpoly_closed a (π x) hx)
          (hspan ▸ Submodule.mem_top : (1 : K[X]) ∈ Ideal.span A)
        intro Q hQA; rcases eq_or_ne Q 0 with rfl | hQ0
        · simp
        · exact ⟨Q, Submodule.subset_span
            ⟨Q, hQA, hQ0, (hdeg Q hQA).trans hN, 0, Nat.zero_le _, by simp⟩, rfl⟩
      rw [eq_top_iff]; rintro y -; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      simpa [π, Ideal.Quotient.mkₐ_eq_mk] using hpoly_closed p 1 hone_mem
    have hWn_pos : 1 ≤ Module.finrank K (W n) := by
      have hne_bot : W n ≠ ⊥ := fun hbot ↦ by
        have hsub : A ⊆ (I : Set K[X]) := fun Q hQA ↦ by
          rcases eq_or_ne Q 0 with rfl | hQ0
          · exact I.zero_mem
          · have hQmem : π Q ∈ W n := ⟨Q, Submodule.subset_span
              ⟨Q, hQA, hQ0, hdeg Q hQA, 0, Nat.zero_le _, by simp⟩, rfl⟩
            rw [hbot, Submodule.mem_bot] at hQmem; exact Ideal.Quotient.eq_zero_iff_mem.mp hQmem
        have hdeg0 := natDegree_eq_zero_of_isUnit
          (Ideal.span_singleton_eq_top.mp (top_unique (hspan ▸ Ideal.span_le.mpr hsub)))
        omega
      obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff (W n)).mp hne_bot
      have : Nontrivial (W n) := ⟨⟨⟨x, hxW⟩, 0, Subtype.coe_ne_coe.mp hx0⟩⟩
      exact Module.finrank_pos
    have hW_step : ∀ k : ℕ, d₀ ≤ Module.finrank K (W (n + k)) ∨
        k + 1 ≤ Module.finrank K (W (n + k)) := fun k ↦ by
      induction k with
      | zero => exact Or.inr hWn_pos
      | succ k ih =>
        rw [show n + (k + 1) = n + k + 1 by omega]
        have hmono : W (n + k) ≤ W (n + k + 1) :=
          Submodule.map_mono (shiftSubspace_mono_deg (Nat.le_succ _) A)
        rcases ih with hfull | hge
        · exact Or.inl (hfull.trans (Submodule.finrank_mono hmono))
        · by_cases heq : W (n + k + 1) = W (n + k)
          · left; rw [heq, hW_top_of_eq (n + k) (Nat.le_add_right n k) heq, finrank_top, hfinQ]
          · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hmono (Ne.symm heq))
            exact Or.inr (by omega)
    have hW_2n1 : W (2 * n - 1) = ⊤ := by
      have hdim_d0 : d₀ ≤ Module.finrank K (W (n + (d₀ - 1))) := by
        rcases hW_step (d₀ - 1) with h1 | h2 <;> [exact h1; omega]
      have hdim_2n1 : d₀ ≤ Module.finrank K (W (2 * n - 1)) :=
        hdim_d0.trans (Submodule.finrank_mono
          (Submodule.map_mono (shiftSubspace_mono_deg (by omega) A)))
      have hle_top := Submodule.finrank_le (W (2 * n - 1))
      exact Submodule.eq_top_of_finrank_eq (by omega)
    apply le_antisymm (shiftSubspace_le_degreeLE _ _); intro f hf
    obtain ⟨v, hv, hπeq⟩ : π f ∈ W (2 * n - 1) := hW_2n1 ▸ Submodule.mem_top
    have hsub_mem : f - v ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      change π f - π.toLinearMap v = 0; rw [hπeq, sub_self]
    obtain ⟨q, hqeq⟩ := Ideal.mem_span_singleton.mp hsub_mem
    have hfv_deg : f - v ∈ degreeLE K (2 * n - 1 : ℕ) :=
      (degreeLE K (2 * n - 1 : ℕ)).sub_mem hf (shiftSubspace_le_degreeLE _ _ hv)
    have hmul_mem : P₀ * q ∈ shiftSubspace (2 * n - 1) A := by
      rw [mul_comm P₀ q]; refine mul_mem_shiftSubspace_of_natDegree_le hP₀A hP₀0 (by omega) ?_
      rcases eq_or_ne q 0 with rfl | hq0
      · exact Or.inl rfl
      · have hprod_deg : (P₀ * q).natDegree ≤ 2 * n - 1 := by
          rw [← hqeq]; exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hfv_deg)
        rw [natDegree_mul hP₀0 hq0] at hprod_deg; exact Or.inr (by omega)
    rw [show f = v + (f - v) by ring, hqeq]
    exact (shiftSubspace (2 * n - 1) A).add_mem hv hmul_mem

/-- Dimension form of `PaperLib.Polynomial.shiftSubspace_two_mul_sub_one_eq_degreeLE`: under
`1 ≤ n`, `∀ Q ∈ A, Q.natDegree ≤ n`, and `Ideal.span A = ⊤`,
`shiftSubspaceDim A (2 * n - 1) = 2 * n` (`\label{prop:wa-shift-full}`). -/
theorem shiftSubspaceDim_two_mul_sub_one {n : ℕ} {A : Set K[X]}
    (hn : 1 ≤ n) (hdeg : ∀ Q ∈ A, Q.natDegree ≤ n) (hspan : Ideal.span A = ⊤) :
    shiftSubspaceDim A (2 * n - 1) = 2 * n := by
  rw [shiftSubspaceDim, shiftSubspace_two_mul_sub_one_eq_degreeLE hn hdeg hspan,
    finrank_degreeLE_eq]; omega

/-! ### 4. Dimension lower bounds for linearly independent coprime families -/

/-- Lower bound on `shiftSubspaceDim` for a `K`-linearly independent coprime family
`s : Finset K[X]` of cardinality `2 ≤ s.card ≤ n + 1` and shift `k ≤ n + 1 - s.card`:
`2 * k + s.card ≤ shiftSubspaceDim (s : Set K[X]) (n + k)` (`\label{lem:wa-shift-dim-lower}`). -/
theorem two_mul_add_card_le_shiftSubspaceDim {n k : ℕ} {s : Finset K[X]}
    (hj2 : 2 ≤ s.card) (hjn : s.card ≤ n + 1) (hkn : k ≤ n + 1 - s.card)
    (hli : LinearIndependent K (fun P : s ↦ (P : K[X]))) (hdeg : ∀ Q ∈ s, Q.natDegree ≤ n)
    (hspan : Ideal.span (s : Set K[X]) = ⊤) :
    2 * k + s.card ≤ shiftSubspaceDim (s : Set K[X]) (n + k) := by
  set j := s.card; have hn1 : 1 ≤ n := by omega
  have hgn : j ≤ shiftSubspaceDim (s : Set K[X]) n := by
    have hsub : (s : Set K[X]) ⊆ shiftBasis n (s : Set K[X]) := fun x hx ↦
      subset_shiftBasis_of_natDegree_le (fun Q hQ ↦ hdeg Q hQ)
        ⟨hx, fun h0 ↦ hli.ne_zero ⟨0, h0 ▸ hx⟩ rfl⟩
    have hrange : Set.range (fun P : s ↦ (P : K[X])) = (s : Set K[X]) := Subtype.range_coe
    have hdim_span : Module.finrank K ↥(Submodule.span K (s : Set K[X])) = j := by
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    exact hdim_span ▸ Submodule.finrank_mono (Submodule.span_mono hsub)
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hgn
  · by_contra! hlt; have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hstep : shiftSubspaceDim (s : Set K[X]) (n + k - 1) + 2 ≤
        shiftSubspaceDim (s : Set K[X]) (n + k)
    · have hback : ∀ m ≤ k - 1, shiftSubspaceDim (s : Set K[X]) (n + k - 1 - m) + 2 ≤
          shiftSubspaceDim (s : Set K[X]) (n + k - m) := fun m hm ↦ by
        induction m with
        | zero => simpa using hstep
        | succ m ih =>
          have hih := ih (by omega)
          have hconc := shiftSubspaceDim_concave (A := (s : Set K[X]))
            (fun Q hQ ↦ hdeg Q hQ) (by omega : n ≤ n + k - 1 - (m + 1))
          rw [show n + k - 1 - (m + 1) + 2 = n + k - m by omega,
            show n + k - 1 - (m + 1) + 1 = n + k - 1 - m by omega] at hconc
          rw [show n + k - (m + 1) = n + k - 1 - m by omega]; omega
      have hsum : ∀ m ≤ k, shiftSubspaceDim (s : Set K[X]) n + 2 * m ≤
          shiftSubspaceDim (s : Set K[X]) (n + m) := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          have hih := ih (by omega); have hb := hback (k - 1 - m) (by omega)
          rw [show n + k - 1 - (k - 1 - m) = n + m by omega,
            show n + k - (k - 1 - m) = n + (m + 1) by omega] at hb; omega
      have hk_bound := hsum k le_rfl; omega
    · push Not at hstep
      have hne : ∃ Q ∈ (s : Set K[X]), Q ≠ 0 := by
        by_contra! hzero; exact top_ne_bot (hspan.symm.trans (Ideal.span_eq_bot.mpr hzero))
      have hstep1 : ∀ t : ℕ, shiftSubspaceDim (s : Set K[X]) (n + k + t) ≤
          shiftSubspaceDim (s : Set K[X]) (n + k + t - 1) + 1 := fun t ↦ by
        induction t with
        | zero => simpa using Nat.le_of_lt_succ hstep
        | succ t ih =>
          have hconc := shiftSubspaceDim_concave (A := (s : Set K[X]))
            (fun Q hQ ↦ hdeg Q hQ) (by omega : n ≤ n + k + t - 1)
          have hstrict := shiftSubspaceDim_lt_succ hne (fun Q hQ ↦ hdeg Q hQ)
            (by omega : n ≤ n + k + t - 1)
          rw [show n + k + t - 1 + 1 = n + k + t by omega] at hstrict
          rw [show n + k + t - 1 + 1 = n + k + t by omega,
            show n + k + t - 1 + 2 = n + k + (t + 1) by omega] at hconc
          rw [show n + k + (t + 1) - 1 = n + k + t by omega]; omega
      have hfwd : ∀ t : ℕ, shiftSubspaceDim (s : Set K[X]) (n + k + t) ≤
          shiftSubspaceDim (s : Set K[X]) (n + k) + t := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          have hs := hstep1 (t + 1); rw [show n + k + (t + 1) - 1 = n + k + t by omega] at hs; omega
      have hfull := shiftSubspaceDim_two_mul_sub_one hn1 (fun Q hQ ↦ hdeg Q hQ) hspan
      have h2n1 := hfwd (2 * n - 1 - (n + k))
      rw [Nat.add_sub_of_le (by omega : n + k ≤ 2 * n - 1), hfull] at h2n1; omega

/-! ### 5. Corollaries for families with a coprime leading pair -/

/-- For a `K`-linearly independent family `P : Fin k → K[X]` (`2 ≤ k ≤ n + 1`) of degree at most
`n` with `IsCoprime (P 0) (P 1)`, the first `j` polynomials (`2 ≤ j ≤ k`) satisfy
`2 * (n + 1 - k) + j ≤ shiftSubspaceDim (P '' {i | i.val < j}) (2 * n + 1 - k)`
(`\label{cor:wa-shift-coprime-pair}`). -/
theorem shiftSubspaceDim_ge_of_coprime_pair {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n + 1)
    {P : Fin k → K[X]} (hli : LinearIndependent K P) (hdeg : ∀ i, (P i).natDegree ≤ n)
    (hcop : IsCoprime (P ⟨0, by omega⟩) (P ⟨1, by omega⟩)) {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    2 * (n + 1 - k) + j ≤
      shiftSubspaceDim (P '' {i : Fin k | i.val < j}) (2 * n + 1 - k) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.val < j
  let s : Finset K[X] := S.image P
  have hs_coe : (s : Set K[X]) = P '' {i : Fin k | i.val < j} := by ext f; simp [s, S]
  have hS_card : S.card = j := by
    have hbij : S = Finset.map ⟨fun i : Fin j ↦ ⟨i.val, by omega⟩,
        fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩ Finset.univ := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ by subst hy; exact y.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hs_card : s.card = j := by rw [Finset.card_image_of_injective S hli.injective, hS_card]
  have hli_s : LinearIndependent K (fun p : s ↦ (p : K[X])) := by
    let idx : s → Fin k := fun p ↦ (Finset.mem_image.mp p.2).choose
    have hidx : ∀ p : s, P (idx p) = (p : K[X]) := fun p ↦ (Finset.mem_image.mp p.2).choose_spec.2
    convert hli.comp idx (fun p q hpq ↦ Subtype.ext (by rw [← hidx p, ← hidx q, hpq])) with p
    exact (hidx p).symm
  have hdeg_s : ∀ Q ∈ s, Q.natDegree ≤ n := fun Q hQ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hQ; exact hdeg i
  have hspan_s : Ideal.span (s : Set K[X]) = ⊤ := by
    rw [Ideal.eq_top_iff_one]; obtain ⟨u, v, huv⟩ := hcop
    have h0 : P ⟨0, by omega⟩ ∈ (s : Set K[X]) := hs_coe ▸ ⟨⟨0, by omega⟩, by simp; omega, rfl⟩
    have h1 : P ⟨1, by omega⟩ ∈ (s : Set K[X]) := hs_coe ▸ ⟨⟨1, by omega⟩, by simp; omega, rfl⟩
    exact huv ▸ Ideal.add_mem _
      (Ideal.mul_mem_left _ u (Ideal.subset_span h0))
      (Ideal.mul_mem_left _ v (Ideal.subset_span h1))
  have hk_sub : n + 1 - k ≤ n + 1 - s.card := by omega
  have hmain := two_mul_add_card_le_shiftSubspaceDim
    (hs_card.symm ▸ hj2) (hs_card.symm ▸ hjk.trans hkn) hk_sub hli_s hdeg_s hspan_s
  rwa [hs_coe, hs_card, show n + (n + 1 - k) = 2 * n + 1 - k by omega] at hmain

/-- Under the hypotheses of `PaperLib.Polynomial.shiftSubspaceDim_ge_of_coprime_pair`, the shift
subspace of the full family `Set.range P` at degree `N = 2 * n + 1 - k` equals `degreeLE K N`
(`\label{cor:wa-shift-coprime-pair}`). -/
theorem shiftSubspace_eq_degreeLE_of_coprime_pair {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n + 1)
    {P : Fin k → K[X]} (hli : LinearIndependent K P) (hdeg : ∀ i, (P i).natDegree ≤ n)
    (hcop : IsCoprime (P ⟨0, by omega⟩) (P ⟨1, by omega⟩)) :
    shiftSubspace (2 * n + 1 - k) (Set.range P) = degreeLE K (2 * n + 1 - k : ℕ) := by
  have hrange : P '' {i : Fin k | i.val < k} = Set.range P := by ext f; simp
  have hdim_ge := shiftSubspaceDim_ge_of_coprime_pair hk2 hkn hli hdeg hcop hk2 le_rfl
  rw [hrange] at hdim_ge
  have hle := shiftSubspace_le_degreeLE (2 * n + 1 - k) (Set.range P)
  have hdim_deg := finrank_degreeLE_eq (K := K) (2 * n + 1 - k)
  have hdim_le : shiftSubspaceDim (Set.range P) (2 * n + 1 - k) ≤
      Module.finrank K (degreeLE K (2 * n + 1 - k : ℕ)) := Submodule.finrank_mono hle
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  change shiftSubspaceDim (Set.range P) (2 * n + 1 - k) = _; rw [hdim_deg] at hdim_le ⊢; omega

/-- Dimension form of `PaperLib.Polynomial.shiftSubspace_eq_degreeLE_of_coprime_pair`: under
the same hypotheses, `shiftSubspaceDim (Set.range P) (2 * n + 1 - k) = (2 * n + 1 - k) + 1`
(`\label{cor:wa-shift-coprime-pair}`). -/
theorem shiftSubspaceDim_eq_of_coprime_pair {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n + 1)
    {P : Fin k → K[X]} (hli : LinearIndependent K P) (hdeg : ∀ i, (P i).natDegree ≤ n)
    (hcop : IsCoprime (P ⟨0, by omega⟩) (P ⟨1, by omega⟩)) :
    shiftSubspaceDim (Set.range P) (2 * n + 1 - k) = 2 * n + 1 - k + 1 := by
  rw [shiftSubspaceDim, shiftSubspace_eq_degreeLE_of_coprime_pair hk2 hkn hli hdeg hcop,
    finrank_degreeLE_eq]

/-! ### 6. Non-vacuity witnesses over `ℚ` -/

/-- Over `ℚ`, the coprime linear pair `{X - 1, X + 1}` reaches full dimension `4` at degree `3`,
whereas the non-coprime pair `{X ^ 2 - 1, X - 1}` has strictly smaller positive dimension at
degree `3`. -/
theorem exists_shiftSubspaceDim_coprime_vs_noncoprime_rat :
    ∃ A B : Set ℚ[X],
      shiftSubspaceDim A 3 = 4 ∧ shiftSubspaceDim B 3 < 4 ∧ 0 < shiftSubspaceDim B 3 := by
  let P : Fin 2 → ℚ[X] := ![X - 1, X + 1]
  have hdegP : ∀ i, (P i).natDegree ≤ 2 := fun i ↦ by
    fin_cases i <;> [change (X - 1 : ℚ[X]).natDegree ≤ 2; change (X + 1 : ℚ[X]).natDegree ≤ 2] <;>
      compute_degree!
  have hcopP : IsCoprime (P 0) (P 1) := by
    refine ⟨C (-2⁻¹ : ℚ), C (2⁻¹ : ℚ), ?_⟩
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ext k; rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]; norm_num
  have hliP : LinearIndependent ℚ P := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    have h0 := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hab
    have h1 := congrArg (fun q : ℚ[X] ↦ q.coeff 1) hab
    simp [coeff_one] at h0 h1; constructor <;> linarith
  have hdimA : shiftSubspaceDim (Set.range P) 3 = 4 := by
    simpa using shiftSubspaceDim_eq_of_coprime_pair (n := 2) (k := 2) le_rfl (by omega)
      hliP hdegP hcopP
  let B : Set ℚ[X] := {X ^ 2 - 1, X - 1}
  have hB_pos : 0 < shiftSubspaceDim B 3 :=
    (Nat.add_le_add_right (Nat.zero_le _) 1).trans <|
      shiftSubspaceDim_lt_succ (n := 2) (N := 2) (A := B)
        ⟨X - 1, Or.inr rfl, X_sub_C_ne_zero 1⟩
        (by rintro Q (rfl | rfl) <;> compute_degree!) le_rfl
  have hB_lt : shiftSubspaceDim B 3 < 4 := by
    have hvanish : ∀ R ∈ shiftSubspace 3 B, R.eval 1 = 0 := fun R hR ↦ by
      refine Submodule.span_induction (p := fun R _ ↦ R.eval 1 = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun a x _ hx ↦ by simp [hx]) hR
      rintro _ ⟨Q, rfl | rfl, -, -, j, -, rfl⟩ <;> simp
    have hstrict : shiftSubspace 3 B < degreeLE ℚ (3 : ℕ) :=
      lt_of_le_of_ne (shiftSubspace_le_degreeLE 3 B) fun heq ↦ by
        have h1 : (1 : ℚ[X]) ∈ shiftSubspace 3 B := by rw [heq, mem_degreeLE]; simp
        simpa using hvanish 1 h1
    have hlt_fin := Submodule.finrank_lt_finrank_of_lt hstrict
    rwa [finrank_degreeLE_eq] at hlt_fin
  exact ⟨Set.range P, B, hdimA, hB_lt, hB_pos⟩

end ShiftSubspace

/-! ### 7. Taylor invariance of Hasse-derivative determinants and cofactor bounds -/

section HasseDeterminant

/-- Over any commutative ring `R`, if `S : Fin (N + 1) → R[X]` all have degree at most `N`, then
the `(N + 1) × (N + 1)` determinant of Hasse derivatives `(S j).hasseDeriv i` evaluated at `ξ : R`
equals the coefficient determinant `(S j).coeff i` (`\label{lem:wa-hasse-det}`). -/
theorem det_hasseDeriv_eval_eq_det_coeff {R : Type*} [CommRing R] {N : ℕ}
    (S : Fin (N + 1) → R[X]) (hdeg : ∀ j, (S j).natDegree ≤ N) (ξ : R) :
    (Matrix.of fun i j : Fin (N + 1) ↦ ((S j).hasseDeriv i.val).eval ξ).det =
      (Matrix.of fun i j : Fin (N + 1) ↦ (S j).coeff i.val).det := by
  let b := degreeLT.basis R (N + 1)
  let T : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    LinearMap.toMatrix b b (taylorLinearEquiv ξ (N + 1)).toLinearMap
  have hT_det : T.det = 1 := by rw [LinearMap.det_toMatrix, det_taylorLinearEquiv_toLinearMap]
  let Cmat : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    Matrix.of fun i j : Fin (N + 1) ↦ (S j).coeff i.val
  have hmul : (Matrix.of fun i j : Fin (N + 1) ↦ ((S j).hasseDeriv i.val).eval ξ) = T * Cmat := by
    ext i j
    have hSj_mem : S j ∈ degreeLT R (N + 1) := by
      rw [mem_degreeLT]; rcases eq_or_ne (S j) 0 with h0 | hne
      · simp [h0]
      · exact (degree_eq_natDegree hne).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hdeg j)))
    have hcoord := (congrFun (LinearMap.toMatrix_mulVec_repr b b
      (taylorLinearEquiv ξ (N + 1)).toLinearMap ⟨S j, hSj_mem⟩) i).symm
    change ((taylor ξ (S j)).coeff i.val) = T.mulVec (fun k ↦ (S j).coeff k.val) i at hcoord
    rw [taylor_coeff] at hcoord
    rw [Matrix.of_apply, hcoord, Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl
  rw [hmul, Matrix.det_mul, hT_det, one_mul]

/-- Sup-norm bound on the `i`-th Hasse derivative of an integer polynomial `Q` of degree at most
`N` evaluated at `ξ : ℝ`:
`|aeval ξ (Q.hasseDeriv i)| ≤ (N + 1) * 2 ^ N * max 1 |ξ| ^ N * Q.supNorm`
(`\label{lem:wa-hasse-det}`). -/
theorem abs_aeval_hasseDeriv_le_supNorm {N : ℕ} {Q : ℤ[X]} (hdeg : Q.natDegree ≤ N)
    (i : ℕ) (ξ : ℝ) :
    |Polynomial.aeval ξ (Q.hasseDeriv i)| ≤
      (N + 1 : ℝ) * (2 : ℝ) ^ N * max 1 |ξ| ^ N * Q.supNorm := by
  let QR : ℝ[X] := Q.map (Int.castRingHom ℝ)
  have haeval : Polynomial.aeval ξ (Q.hasseDeriv i) = (QR.hasseDeriv i).eval ξ := by
    rw [aeval_def, eval₂_eq_eval_map]
    rw [show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl, ← hasseDeriv_map]
  rw [haeval, ← Real.norm_eq_abs]
  have hQR_deg : QR.natDegree ≤ N := natDegree_map_le.trans hdeg
  have hhd_deg : (QR.hasseDeriv i).natDegree ≤ N :=
    (natDegree_hasseDeriv_le QR i).trans (Nat.sub_le _ _ |>.trans hQR_deg)
  calc
    ‖(QR.hasseDeriv i).eval ξ‖
      ≤ (QR.hasseDeriv i).l1Norm * max 1 ‖ξ‖ ^ (QR.hasseDeriv i).natDegree :=
        norm_eval_le_l1Norm_mul _ ξ
    _ ≤ (2 ^ QR.natDegree * QR.l1Norm) * max 1 ‖ξ‖ ^ N :=
        mul_le_mul (QR.l1Norm_hasseDeriv_le i) (pow_le_pow_right₀ (le_max_left 1 ‖ξ‖) hhd_deg)
          (pow_nonneg (le_trans zero_le_one (le_max_left 1 ‖ξ‖)) _)
          (mul_nonneg (by positivity) QR.l1Norm_nonneg)
    _ ≤ (2 ^ N * ((N + 1 : ℝ) * QR.supNorm)) * max 1 ‖ξ‖ ^ N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_right₀ (by norm_num) hQR_deg)
            (QR.l1Norm_le_natDegree_add_one_mul_supNorm.trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hQR_deg 1)
                QR.supNorm_nonneg))
            QR.l1Norm_nonneg (by positivity))
          (pow_nonneg (le_trans zero_le_one (le_max_left 1 ‖ξ‖)) N)
    _ = (N + 1 : ℝ) * (2 : ℝ) ^ N * max 1 |ξ| ^ N * Q.supNorm := by
        rw [Real.norm_eq_abs, supNorm_map Q (Int.castRingHom ℝ)]; ring

private lemma abs_det_le_factorial_mul_pow_mul_prod {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) {C : ℝ} {B : Fin m → ℝ} (hM : ∀ i j, |M i j| ≤ C * B j) :
    |M.det| ≤ (m.factorial : ℝ) * C ^ m * ∏ j : Fin m, B j := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, M (σ j) j|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, M (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), C ^ m * ∏ j : Fin m, B j := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hsign, one_mul, Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hM (σ j) j)).trans_eq
          (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    _ = (m.factorial : ℝ) * C ^ m * ∏ j : Fin m, B j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc]

private lemma finset_sum_coeff_apply {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := map_sum (lcoeff R k) f s

private lemma one_le_abs_det_hasseDeriv_of_linearIndependent {N : ℕ} (ξ : ℝ)
    {P : Fin (N + 1) → ℤ[X]} (hdeg : ∀ j, (P j).natDegree ≤ N)
    (hli : LinearIndependent ℝ (fun j ↦ (P j).map (algebraMap ℤ ℝ))) :
    (1 : ℝ) ≤ |(Matrix.of fun i j : Fin (N + 1) ↦
      Polynomial.aeval ξ ((P j).hasseDeriv i.val)).det| := by
  let Mℤ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
    Matrix.of fun i j : Fin (N + 1) ↦ (P j).coeff i.val
  let Mℝ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun i j : Fin (N + 1) ↦ ((P j).map (algebraMap ℤ ℝ)).coeff i.val
  have hcol_li : LinearIndependent ℝ Mℝ.col := by
    rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg; apply hli g; ext k
    by_cases hk : k < N + 1
    · have hgk := congrFun hg ⟨k, hk⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Mℝ, Matrix.of_apply,
        smul_eq_mul, Pi.zero_apply] at hgk
      simpa [finset_sum_coeff_apply] using hgk
    · rw [finset_sum_coeff_apply, coeff_zero]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_eq_zero_of_natDegree_lt]
      · simp
      · have hj := hdeg j; have hmap := @natDegree_map_le ℤ ℝ _ _ (algebraMap ℤ ℝ) (P j); omega
  have hdetR_ne : Mℝ.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hcol_li)
  have hdet_cast : Mℝ.det = (Mℤ.det : ℝ) := by
    rw [show Mℝ = Mℤ.map (fun x : ℤ ↦ (x : ℝ)) by ext i j; simp [Mℝ, Mℤ], Int.cast_det]
  have hdetℤ_ne : Mℤ.det ≠ 0 := fun h0 ↦ hdetR_ne (by rw [hdet_cast, h0, Int.cast_zero])
  have hone_le_Z : (1 : ℝ) ≤ |(Mℤ.det : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hdetℤ_ne
  have hhasse_eq : (Matrix.of fun i j : Fin (N + 1) ↦
      Polynomial.aeval ξ ((P j).hasseDeriv i.val)).det = Mℝ.det := by
    rw [show (Matrix.of fun i j : Fin (N + 1) ↦ Polynomial.aeval ξ ((P j).hasseDeriv i.val)) =
      (Matrix.of fun i j : Fin (N + 1) ↦
        (((P j).map (algebraMap ℤ ℝ)).hasseDeriv i.val).eval ξ) by
      ext i j; rw [Matrix.of_apply, Matrix.of_apply, hasseDeriv_map, aeval_def, eval₂_eq_eval_map]]
    exact det_hasseDeriv_eval_eq_det_coeff (fun j ↦ (P j).map (algebraMap ℤ ℝ))
      (fun j ↦ natDegree_map_le.trans (hdeg j)) ξ
  rwa [hhasse_eq, hdet_cast]

/-- Row-`0` cofactor bound for `ℝ`-linearly independent integer polynomials
`P : Fin (N + 1) → ℤ[X]` of degree at most `N`: there exists `c > 0` depending only on `N` and `ξ`
such that `1 ≤ c * ∑ k, |aeval ξ (P k)| * ∏ j ≠ k, (P j).supNorm`
(`\label{lem:wa-hasse-det}`). -/
theorem one_le_const_mul_sum_abs_aeval_mul_prod_supNorm (N : ℕ) (ξ : ℝ) :
    ∃ c > (0 : ℝ), ∀ P : Fin (N + 1) → ℤ[X],
      (∀ j, (P j).natDegree ≤ N) →
      LinearIndependent ℝ (fun j ↦ (P j).map (algebraMap ℤ ℝ)) →
      1 ≤ c * ∑ k : Fin (N + 1),
        |Polynomial.aeval ξ (P k)| * ∏ j ∈ Finset.univ.erase k, (P j).supNorm := by
  let K : ℝ := (N + 1 : ℝ) * (2 : ℝ) ^ N * max 1 |ξ| ^ N
  refine ⟨(N.factorial : ℝ) * K ^ N, by positivity, fun P hdeg hli ↦ ?_⟩
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun i j : Fin (N + 1) ↦ Polynomial.aeval ξ ((P j).hasseDeriv i.val)
  have hone : (1 : ℝ) ≤ |A.det| := one_le_abs_det_hasseDeriv_of_linearIndependent ξ hdeg hli
  rw [Matrix.det_succ_row_zero] at hone
  calc
    (1 : ℝ) ≤ |∑ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) * A 0 k *
        (A.submatrix Fin.succ k.succAbove).det| := hone
    _ ≤ ∑ k : Fin (N + 1), |(-1 : ℝ) ^ (k : ℕ) * A 0 k *
        (A.submatrix Fin.succ k.succAbove).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (N + 1), |Polynomial.aeval ξ (P k)| *
        ((N.factorial : ℝ) * K ^ N * ∏ j : Fin N, (P (k.succAbove j)).supNorm) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          show A 0 k = Polynomial.aeval ξ (P k) by simp [A]]
        exact mul_le_mul_of_nonneg_left (abs_det_le_factorial_mul_pow_mul_prod _ fun i j ↦
          abs_aeval_hasseDeriv_le_supNorm (hdeg (k.succAbove j)) _ ξ) (abs_nonneg _)
    _ = ((N.factorial : ℝ) * K ^ N) * ∑ k : Fin (N + 1),
        |Polynomial.aeval ξ (P k)| * ∏ j ∈ Finset.univ.erase k, (P j).supNorm := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heq : Finset.univ.erase k = Finset.univ.map k.succAboveEmb := by
          ext x; simp [Fin.exists_succAbove_eq_iff]
        have hprod : ∏ j : Fin N, (P (k.succAbove j)).supNorm =
            ∏ j ∈ Finset.univ.erase k, (P j).supNorm := by rw [heq, Finset.prod_map]; rfl
        rw [hprod]; ring

/-- Ratio form of `PaperLib.Polynomial.one_le_const_mul_sum_abs_aeval_mul_prod_supNorm`: for
`N : ℕ` and `ξ : ℝ`, there exists `c > 0` such that every `ℝ`-linearly independent family
`P : Fin (N + 1) → ℤ[X]` of degree at most `N` satisfies
`1 ≤ c * (∏ j, (P j).supNorm) * ∑ k, |aeval ξ (P k)| / (P k).supNorm`
(`\label{lem:wa-hasse-det}`). -/
theorem one_le_const_mul_prod_supNorm_mul_sum_div (N : ℕ) (ξ : ℝ) :
    ∃ c > (0 : ℝ), ∀ P : Fin (N + 1) → ℤ[X],
      (∀ j, (P j).natDegree ≤ N) →
      LinearIndependent ℝ (fun j ↦ (P j).map (algebraMap ℤ ℝ)) →
      1 ≤ c * (∏ j : Fin (N + 1), (P j).supNorm) *
        ∑ k : Fin (N + 1), |Polynomial.aeval ξ (P k)| / (P k).supNorm := by
  obtain ⟨c, hc, hbound⟩ := one_le_const_mul_sum_abs_aeval_mul_prod_supNorm N ξ
  refine ⟨c, hc, fun P hdeg hli ↦ (hbound P hdeg hli).trans_eq ?_⟩
  rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsup_ne : (P k).supNorm ≠ 0 :=
    (supNorm_eq_zero_iff (P k)).not.mpr fun h0 ↦ hli.ne_zero k (by simp [h0])
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (P j).supNorm) (Finset.mem_univ k)]
  field_simp [hsup_ne]

/-- Two-row cofactor expansion along row `0` (evaluations at `ξ`) and row `1` (derivatives at `ξ`)
for `1 ≤ N` (`\label{lem:wa-hasse-det}`). -/
theorem one_le_const_mul_sum_aeval_mul_derivative_mul_prod_supNorm {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ) :
    ∃ c > (0 : ℝ), ∀ S : Fin (N + 1) → ℤ[X],
      (∀ j, (S j).natDegree ≤ N) →
      LinearIndependent ℝ (fun j ↦ (S j).map (algebraMap ℤ ℝ)) →
      1 ≤ c * ∑ j₀ : Fin (N + 1), ∑ j₁ ∈ Finset.univ.erase j₀,
        |Polynomial.aeval ξ (S j₀)| * |Polynomial.aeval ξ (S j₁).derivative| *
          ∏ j ∈ (Finset.univ.erase j₀).erase j₁, (S j).supNorm := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_add_of_le' hN
  let K : ℝ := (m + 1 + 1 : ℝ) * (2 : ℝ) ^ (m + 1) * max 1 |ξ| ^ (m + 1)
  refine ⟨(m.factorial : ℝ) * K ^ m, by positivity, fun S hdeg hli ↦ ?_⟩
  let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun i j : Fin (m + 2) ↦ Polynomial.aeval ξ ((S j).hasseDeriv i.val)
  have hone : (1 : ℝ) ≤ |A.det| := one_le_abs_det_hasseDeriv_of_linearIndependent ξ hdeg hli
  rw [Matrix.det_succ_row_zero] at hone
  calc
    (1 : ℝ) ≤ |∑ j₀ : Fin (m + 2), (-1 : ℝ) ^ (j₀ : ℕ) * A 0 j₀ *
        (A.submatrix Fin.succ j₀.succAbove).det| := hone
    _ ≤ ∑ j₀ : Fin (m + 2), |(-1 : ℝ) ^ (j₀ : ℕ) * A 0 j₀ *
        (A.submatrix Fin.succ j₀.succAbove).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j₀ : Fin (m + 2), |Polynomial.aeval ξ (S j₀)| *
        ∑ k : Fin (m + 1), |Polynomial.aeval ξ (S (j₀.succAbove k)).derivative| *
          ((m.factorial : ℝ) * K ^ m *
            ∏ l : Fin m, (S (j₀.succAbove (k.succAbove l))).supNorm) := by
        refine Finset.sum_le_sum fun j₀ _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          show A 0 j₀ = Polynomial.aeval ξ (S j₀) by simp [A]]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [Matrix.det_succ_row_zero]
        refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          show (A.submatrix Fin.succ j₀.succAbove) 0 k =
            Polynomial.aeval ξ (S (j₀.succAbove k)).derivative by simp [A, hasseDeriv_one]]
        exact mul_le_mul_of_nonneg_left (abs_det_le_factorial_mul_pow_mul_prod _ fun i l ↦ by
          simpa [A] using abs_aeval_hasseDeriv_le_supNorm
            (hdeg (j₀.succAbove (k.succAbove l))) _ ξ) (abs_nonneg _)
    _ = ((m.factorial : ℝ) * K ^ m) * ∑ j₀ : Fin (m + 2), ∑ j₁ ∈ Finset.univ.erase j₀,
        |Polynomial.aeval ξ (S j₀)| * |Polynomial.aeval ξ (S j₁).derivative| *
          ∏ j ∈ (Finset.univ.erase j₀).erase j₁, (S j).supNorm := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        have herase1 : Finset.univ.erase j₀ = Finset.univ.map j₀.succAboveEmb := by
          ext x; simp [Fin.exists_succAbove_eq_iff]
        have herase2 : ∀ k : Fin (m + 1),
            (Finset.univ.erase j₀).erase (j₀.succAbove k) =
              (Finset.univ.erase k).map j₀.succAboveEmb := fun k ↦ by
          ext x; rw [herase1]
          simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_univ, true_and, and_true,
            Fin.succAboveEmb_apply]
          exact ⟨fun ⟨hne, a, ha⟩ ↦ by subst ha; exact ⟨a, fun hak ↦ hne (congrArg _ hak), rfl⟩,
            fun ⟨a, hne, ha⟩ ↦ by subst ha; exact ⟨fun h ↦ hne (j₀.succAbove_right_injective h),
              a, rfl⟩⟩
        rw [Finset.mul_sum, Finset.mul_sum]; nth_rw 1 [herase1]; rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [Fin.succAboveEmb_apply]
        have herase3 : Finset.univ.erase k = Finset.univ.map k.succAboveEmb := by
          ext y; simp [Fin.exists_succAbove_eq_iff]
        have hprod : ∏ l : Fin m, (S (j₀.succAbove (k.succAbove l))).supNorm =
            ∏ j ∈ (Finset.univ.erase j₀).erase (j₀.succAbove k), (S j).supNorm := by
          rw [herase2 k, herase3, Finset.prod_map, Finset.prod_map]; rfl
        rw [hprod]; ring

end HasseDeterminant

/-! ### 8. Coprime degree-padding for integer polynomials -/

section DegreePadding

/-- Two integer polynomials are coprime after base change to `ℚ` if and only if they are coprime
after base change to `ℝ`. -/
theorem isCoprime_map_rat_iff_map_real {P₁ P₂ : ℤ[X]} :
    IsCoprime (P₁.map (algebraMap ℤ ℚ)) (P₂.map (algebraMap ℤ ℚ)) ↔
      IsCoprime (P₁.map (algebraMap ℤ ℝ)) (P₂.map (algebraMap ℤ ℝ)) := by
  have hcomp : algebraMap ℤ ℝ = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) :=
    RingHom.ext fun z ↦ by simp
  rw [hcomp, ← Polynomial.map_map, ← Polynomial.map_map, isCoprime_map]

private lemma exists_nat_le_aeval_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P : ℤ[X]} (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ n) :
    ∃ m ≤ n, (P.map (algebraMap ℤ K)).eval (m : K) ≠ 0 := by
  classical
  by_contra! hall; let PK : K[X] := P.map (algebraMap ℤ K)
  have hPK0 : PK ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ K)).mpr hP0
  let S : Finset K := (Finset.range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hsub : S.val ⊆ PK.roots := fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hx)
    exact (mem_roots hPK0).mpr (hall m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
  have hcard : n + 1 ≤ PK.natDegree := by simpa [S] using card_le_degree_of_subset_roots hsub
  have hPK_deg : PK.natDegree ≤ n := natDegree_map_le.trans hdeg; omega

/-- Coprime degree-padding lemma: given nonzero integer polynomials `P₁, P₂` of degree at most `n`
that are coprime over `ℚ`, there exist `m₁, m₂ ≤ n` such that
`Qᵢ = (X - C mᵢ) ^ (n - Pᵢ.natDegree) * Pᵢ` (`i = 1, 2`) are nonzero, have exact degree `n`, and
remain coprime over both `ℚ` and `ℝ`. -/
theorem exists_shift_coprime_exact_natDegree {n : ℕ} {P₁ P₂ : ℤ[X]}
    (hP₁0 : P₁ ≠ 0) (hP₂0 : P₂ ≠ 0) (hdeg₁ : P₁.natDegree ≤ n) (hdeg₂ : P₂.natDegree ≤ n)
    (hcop : IsCoprime (P₁.map (algebraMap ℤ ℚ)) (P₂.map (algebraMap ℤ ℚ))) :
    ∃ m₁ ≤ n, ∃ m₂ ≤ n,
      let Q₁ : ℤ[X] := (X - C (m₁ : ℤ)) ^ (n - P₁.natDegree) * P₁
      let Q₂ : ℤ[X] := (X - C (m₂ : ℤ)) ^ (n - P₂.natDegree) * P₂
      Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ Q₁.natDegree = n ∧ Q₂.natDegree = n ∧
        IsCoprime (Q₁.map (algebraMap ℤ ℚ)) (Q₂.map (algebraMap ℤ ℚ)) ∧
        IsCoprime (Q₁.map (algebraMap ℤ ℝ)) (Q₂.map (algebraMap ℤ ℝ)) := by
  obtain ⟨m₁, hm₁_le, hm₁_eval⟩ := exists_nat_le_aeval_ne_zero (K := ℚ) hP₂0 hdeg₂
  set Q₁ : ℤ[X] := (X - C (m₁ : ℤ)) ^ (n - P₁.natDegree) * P₁
  have hlin₁0 : (X - C (m₁ : ℤ) : ℤ[X]) ^ (n - P₁.natDegree) ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero (m₁ : ℤ))
  have hQ₁0 : Q₁ ≠ 0 := mul_ne_zero hlin₁0 hP₁0
  have hQ₁_deg : Q₁.natDegree = n := by
    rw [natDegree_mul hlin₁0 hP₁0, natDegree_pow, natDegree_X_sub_C, mul_one]; omega
  obtain ⟨m₂, hm₂_le, hm₂_eval⟩ := exists_nat_le_aeval_ne_zero (K := ℚ) hQ₁0 hQ₁_deg.le
  set Q₂ : ℤ[X] := (X - C (m₂ : ℤ)) ^ (n - P₂.natDegree) * P₂
  have hlin₂0 : (X - C (m₂ : ℤ) : ℤ[X]) ^ (n - P₂.natDegree) ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero (m₂ : ℤ))
  have hQ₂0 : Q₂ ≠ 0 := mul_ne_zero hlin₂0 hP₂0
  have hQ₂_deg : Q₂.natDegree = n := by
    rw [natDegree_mul hlin₂0 hP₂0, natDegree_pow, natDegree_X_sub_C, mul_one]; omega
  have hcop_lin₁ : IsCoprime ((X - C (m₁ : ℚ)) ^ (n - P₁.natDegree)) (P₂.map (algebraMap ℤ ℚ)) :=
    IsCoprime.pow_left <|
      ((irreducible_X_sub_C (m₁ : ℚ)).coprime_iff_not_dvd).mpr (mt dvd_iff_isRoot.mp hm₁_eval)
  have hcop_Q₁_P₂ : IsCoprime (Q₁.map (algebraMap ℤ ℚ)) (P₂.map (algebraMap ℤ ℚ)) := by
    rw [show Q₁.map (algebraMap ℤ ℚ) =
      (X - C (m₁ : ℚ)) ^ (n - P₁.natDegree) * P₁.map (algebraMap ℤ ℚ) by simp [Q₁]]
    exact hcop_lin₁.mul_left hcop
  have hcop_lin₂ : IsCoprime (Q₁.map (algebraMap ℤ ℚ)) ((X - C (m₂ : ℚ)) ^ (n - P₂.natDegree)) :=
    IsCoprime.pow_right <| isCoprime_comm.mp <|
      ((irreducible_X_sub_C (m₂ : ℚ)).coprime_iff_not_dvd).mpr (mt dvd_iff_isRoot.mp hm₂_eval)
  have hcop_Q : IsCoprime (Q₁.map (algebraMap ℤ ℚ)) (Q₂.map (algebraMap ℤ ℚ)) := by
    rw [show Q₂.map (algebraMap ℤ ℚ) =
      (X - C (m₂ : ℚ)) ^ (n - P₂.natDegree) * P₂.map (algebraMap ℤ ℚ) by simp [Q₂]]
    exact hcop_lin₂.mul_right hcop_Q₁_P₂
  exact ⟨m₁, hm₁_le, m₂, hm₂_le, hQ₁0, hQ₂0, hQ₁_deg, hQ₂_deg, hcop_Q,
    isCoprime_map_rat_iff_map_real.mp hcop_Q⟩

end DegreePadding
end PaperLib.Polynomial
