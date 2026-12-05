/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

/-!
# Hestenes--Stiefel Conjugate Gradient Algorithm and Krylov Equivalence

For a real symmetric positive definite system $A x = b$ on $\ell^2(I, \mathbb{R})$, while
`Matrix.cgIterate` defines the $k$-th Conjugate Gradient iterate variationally via $A$-energy
projection, practical computation executes the coupled three-vector recurrence of Hestenes and
Stiefel (1952) updating $(x_k, r_k, p_k)$ with one matrix-vector product per step.

This module defines `Matrix.HestenesStiefelIter` and its recurrence (`Matrix.hestenesStiefelInit`,
`Matrix.hestenesStiefelStep`, `Matrix.hestenesStiefelIter`), establishes residual consistency,
zero-residual stationarity, and Krylov containment for arbitrary square matrices, proves the joint
orthogonality, $A$-conjugacy, denominator-positivity, and Krylov-basis invariants for $A > 0$,
deduces `(A.hestenesStiefelIter b x₀ k).x = A.cgIterate b x₀ k` and finite termination in at most
$|I|$ steps, bridges the negative-residual convention $v_k = A x_k - b = -r_k$, and gives a
non-diagonal `Fin 2` witness separating $k = 1$ from $k = 2$ under standard Lean axioms.

## Main declarations

- `Matrix.HestenesStiefelIter`, `Matrix.hestenesStiefelInit`, `Matrix.hestenesStiefelStep`,
  `Matrix.hestenesStiefelIter`, `Matrix.hestenesStiefelIter_eq_iterate`,
  `Matrix.hestenesStiefelIter_r_eq`, `Matrix.hestenesStiefelIter_stationary_of_r_eq_zero`,
  `Matrix.hestenesStiefelIter_mem_krylovSubspace`,
  `Matrix.hestenesStiefelIter_x_sub_mem_krylovSubspace`.
- `Matrix.hestenesStiefelIter_inner_p_r`, `Matrix.hestenesStiefelIter_inner_p_r_succ`,
  `Matrix.hestenesStiefelIter_pos_of_r_ne_zero`, `Matrix.hestenesStiefelIter_orthog_and_conj_lt`,
  `Matrix.hestenesStiefelIter_inner_r_eq_zero`, `Matrix.hestenesStiefelIter_inner_p_mul_eq_zero`,
  `Matrix.hestenesStiefelIter_krylovSubspace_eq_span`, `Matrix.hestenesStiefelIter_orthog`.
- `Matrix.hestenesStiefelIter_x_eq_cgIterate`,
  `Matrix.isLeast_energyNorm_hestenesStiefelIter_x_sub`,
  `Matrix.energyNorm_hestenesStiefelIter_x_sub_le_l2CondNumber`,
  `Matrix.hestenesStiefelIter_x_eq_inv_of_finrank_le`,
  `Matrix.hestenesStiefelIter_x_eq_inv_of_card_le`,
  `Matrix.hestenesStiefelIter_r_eq_zero_of_card_le`,
  `Matrix.hestenesStiefelIter_p_eq_zero_of_card_le`,
  `Matrix.mulVec_hestenesStiefelIter_x_of_card_le`.
- `Matrix.hestenesStiefelNegResInit`, `Matrix.hestenesStiefelNegResStep`,
  `Matrix.hestenesStiefelNegResIter`, `Matrix.hestenesStiefelNegResIter_eq`,
  `Matrix.hestenesStiefelIter_of_negRes_rec`, `Matrix.hestenesStiefelIter_of_negRes_mulVec_rec`,
  `Matrix.exists_hestenesStiefelIter_nondiag_fin_two`.
-/

public section

open Polynomial

namespace Matrix

open scoped Matrix InnerProductSpace

/-- Iterate triple $(x_k, r_k, p_k)$ of the Hestenes--Stiefel Conjugate Gradient recurrence on
$\ell^2(I, \mathbb{R})$: approximate solution $x_k$, residual $r_k$, and search direction $p_k$. -/
@[ext]
structure HestenesStiefelIter (I : Type*) where
  /-- Current approximate solution $x_k \in \ell^2(I, \mathbb{R})$. -/
  x : EuclideanSpace ℝ I
  /-- Current residual vector $r_k \in \ell^2(I, \mathbb{R})$. -/
  r : EuclideanSpace ℝ I
  /-- Current conjugate search direction $p_k \in \ell^2(I, \mathbb{R})$. -/
  p : EuclideanSpace ℝ I

section Recurrence
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Initial Hestenes--Stiefel iterate $(x_0, b - A x_0, b - A x_0)$ for $A x = b$. -/
noncomputable def hestenesStiefelInit (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    HestenesStiefelIter I := ⟨x₀, b - A.toEuclideanLin x₀, b - A.toEuclideanLin x₀⟩

/-- Definitional expansion of `Matrix.hestenesStiefelInit`. -/
theorem hestenesStiefelInit_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    A.hestenesStiefelInit b x₀ = ⟨x₀, b - A.toEuclideanLin x₀, b - A.toEuclideanLin x₀⟩ := by rfl

@[simp, grind =] theorem hestenesStiefelInit_x (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    (A.hestenesStiefelInit b x₀).x = x₀ := by rfl

@[simp, grind =] theorem hestenesStiefelInit_r (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    (A.hestenesStiefelInit b x₀).r = b - A.toEuclideanLin x₀ := by rfl

@[simp, grind =] theorem hestenesStiefelInit_p (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    (A.hestenesStiefelInit b x₀).p = b - A.toEuclideanLin x₀ := by rfl

/-- One step of the Hestenes--Stiefel Conjugate Gradient recurrence: with $u = A p$ and
$\alpha = \langle r, r \rangle / \langle p, u \rangle$, updates $x' = x + \alpha p$,
$r' = r - \alpha u$, $\beta = \langle r', r' \rangle / \langle r, r \rangle$, and
$p' = r' + \beta p$. -/
noncomputable def hestenesStiefelStep (A : Matrix I I ℝ) (it : HestenesStiefelIter I) :
    HestenesStiefelIter I :=
  let u := A.toEuclideanLin it.p; let α := ⟪it.r, it.r⟫_ℝ / ⟪it.p, u⟫_ℝ
  let r' := it.r - α • u
  ⟨it.x + α • it.p, r', r' + (⟪r', r'⟫_ℝ / ⟪it.r, it.r⟫_ℝ) • it.p⟩

/-- Definitional expansion of `Matrix.hestenesStiefelStep`. -/
theorem hestenesStiefelStep_def (A : Matrix I I ℝ) (it : HestenesStiefelIter I) :
    A.hestenesStiefelStep it =
      let u := A.toEuclideanLin it.p; let α := ⟪it.r, it.r⟫_ℝ / ⟪it.p, u⟫_ℝ
      let r' := it.r - α • u
      ⟨it.x + α • it.p, r', r' + (⟪r', r'⟫_ℝ / ⟪it.r, it.r⟫_ℝ) • it.p⟩ := by rfl

@[simp, grind =] theorem hestenesStiefelStep_x (A : Matrix I I ℝ) (it : HestenesStiefelIter I) :
    (A.hestenesStiefelStep it).x =
      it.x + (⟪it.r, it.r⟫_ℝ / ⟪it.p, A.toEuclideanLin it.p⟫_ℝ) • it.p := by rfl

@[simp, grind =] theorem hestenesStiefelStep_r (A : Matrix I I ℝ) (it : HestenesStiefelIter I) :
    (A.hestenesStiefelStep it).r =
      it.r - (⟪it.r, it.r⟫_ℝ / ⟪it.p, A.toEuclideanLin it.p⟫_ℝ) • A.toEuclideanLin it.p := by rfl

@[simp, grind =] theorem hestenesStiefelStep_p (A : Matrix I I ℝ) (it : HestenesStiefelIter I) :
    (A.hestenesStiefelStep it).p = (A.hestenesStiefelStep it).r +
      (⟪(A.hestenesStiefelStep it).r, (A.hestenesStiefelStep it).r⟫_ℝ / ⟪it.r, it.r⟫_ℝ) •
        it.p := by rfl

/-- When `it.r = 0`, one Hestenes--Stiefel step maps `it` to `⟨it.x, 0, 0⟩`. -/
theorem hestenesStiefelStep_of_r_eq_zero (A : Matrix I I ℝ) {it : HestenesStiefelIter I}
    (hr : it.r = 0) : A.hestenesStiefelStep it = ⟨it.x, 0, 0⟩ := by ext1 <;> simp [hr]

/-- The $k$-th Hestenes--Stiefel iterate triple $(x_k, r_k, p_k)$ for $A x = b$ from $x_0$. -/
noncomputable def hestenesStiefelIter (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ℕ → HestenesStiefelIter I
  | 0 => A.hestenesStiefelInit b x₀
  | k + 1 => A.hestenesStiefelStep (A.hestenesStiefelIter b x₀ k)

@[simp, grind =] theorem hestenesStiefelIter_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    A.hestenesStiefelIter b x₀ 0 = A.hestenesStiefelInit b x₀ := by rfl

@[simp, grind =] theorem hestenesStiefelIter_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (k : ℕ) : A.hestenesStiefelIter b x₀ (k + 1) =
      A.hestenesStiefelStep (A.hestenesStiefelIter b x₀ k) := by rfl

/-- Equivalence between `Matrix.hestenesStiefelIter` and `Function.iterate` of the step map. -/
theorem hestenesStiefelIter_eq_iterate (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    A.hestenesStiefelIter b x₀ k = (A.hestenesStiefelStep)^[k] (A.hestenesStiefelInit b x₀) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hestenesStiefelIter_succ, ih, Function.iterate_succ_apply']

private lemma iter_succ_r_eq_p_sub (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (t : ℕ) :
    (A.hestenesStiefelIter b x₀ (t + 1)).r = (A.hestenesStiefelIter b x₀ (t + 1)).p -
      (⟪(A.hestenesStiefelIter b x₀ (t + 1)).r, (A.hestenesStiefelIter b x₀ (t + 1)).r⟫_ℝ /
        ⟪(A.hestenesStiefelIter b x₀ t).r, (A.hestenesStiefelIter b x₀ t).r⟫_ℝ) •
        (A.hestenesStiefelIter b x₀ t).p := by
  rw [hestenesStiefelIter_succ, hestenesStiefelStep_p]; abel

/-- Exact residual consistency $r_k = b - A x_k$ for all $k \in \mathbb{N}$ and arbitrary $A$. -/
theorem hestenesStiefelIter_r_eq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.hestenesStiefelIter b x₀ k).r = b - A.toEuclideanLin (A.hestenesStiefelIter b x₀ k).x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [hestenesStiefelIter_succ, hestenesStiefelStep_r, hestenesStiefelStep_x, ih,
      map_add, map_smul]; abel

/-- Whenever `(A.hestenesStiefelIter b x₀ k).r = 0`, the search direction `p_k` also vanishes. -/
theorem hestenesStiefelIter_p_eq_zero_of_r_eq_zero (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) {k : ℕ} (hr : (A.hestenesStiefelIter b x₀ k).r = 0) :
    (A.hestenesStiefelIter b x₀ k).p = 0 := by
  cases k with
  | zero => simpa using hr
  | succ j =>
    have hr' : (A.hestenesStiefelStep (A.hestenesStiefelIter b x₀ j)).r = 0 := hr
    rw [hestenesStiefelIter_succ, hestenesStiefelStep_p, hr']; simp

/-- Breakdown stationarity: once $r_k = 0$, every $m \ge k$ has $(x_m, r_m, p_m) = (x_k, 0, 0)$. -/
theorem hestenesStiefelIter_stationary_of_r_eq_zero (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) {k m : ℕ}
    (hr : (A.hestenesStiefelIter b x₀ k).r = 0) (hkm : k ≤ m) :
    (A.hestenesStiefelIter b x₀ m).x = (A.hestenesStiefelIter b x₀ k).x ∧
      (A.hestenesStiefelIter b x₀ m).r = 0 ∧ (A.hestenesStiefelIter b x₀ m).p = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => exact ⟨rfl, hr, hestenesStiefelIter_p_eq_zero_of_r_eq_zero A b x₀ hr⟩
  | succ d ih =>
    rw [Nat.add_succ, hestenesStiefelIter_succ, hestenesStiefelStep_of_r_eq_zero A ih.2.1]
    exact ⟨ih.1, rfl, rfl⟩

/-- Iterate stationarity after zero residual: if $r_k = 0$ and $k \le m$, then $x_m = x_k$. -/
theorem hestenesStiefelIter_x_eq_of_r_eq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {k m : ℕ} (hr : (A.hestenesStiefelIter b x₀ k).r = 0) (hkm : k ≤ m) :
    (A.hestenesStiefelIter b x₀ m).x = (A.hestenesStiefelIter b x₀ k).x :=
  (hestenesStiefelIter_stationary_of_r_eq_zero A b x₀ hr hkm).1

/-- Residual stationarity after zero residual: if $r_k = 0$ and $k \le m$, then $r_m = 0$. -/
theorem hestenesStiefelIter_r_eq_zero_of_r_eq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {k m : ℕ} (hr : (A.hestenesStiefelIter b x₀ k).r = 0) (hkm : k ≤ m) :
    (A.hestenesStiefelIter b x₀ m).r = 0 :=
  (hestenesStiefelIter_stationary_of_r_eq_zero A b x₀ hr hkm).2.1

private lemma apply_mem_krylovSubspace_succ {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (f : Module.End R M) (v : M) {m : ℕ} {w : M}
    (hw : w ∈ f.krylovSubspace v m) : f w ∈ f.krylovSubspace v (m + 1) := by
  rw [Module.End.krylovSubspace_def] at hw
  refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hw
  rcases hu with ⟨j, hj, rfl⟩
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact Module.End.pow_apply_mem_krylovSubspace f v (Nat.succ_lt_succ hj)

/-- Krylov subspace containment: for all $k \in \mathbb{N}$ and $r_0 = b - A x_0$,
$x_k - x_0 \in \mathcal{K}_k(A, r_0)$ and $r_k, p_k \in \mathcal{K}_{k+1}(A, r_0)$. -/
theorem hestenesStiefelIter_mem_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    (A.hestenesStiefelIter b x₀ k).x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧
      (A.hestenesStiefelIter b x₀ k).r ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) ∧
      (A.hestenesStiefelIter b x₀ k).p ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) := by
  intro r₀
  induction k with
  | zero => refine ⟨by simp, ?_, ?_⟩ <;> exact Module.End.mem_krylovSubspace_self (Nat.le_refl 1)
  | succ k ih =>
    rcases ih with ⟨hx, hr, hp⟩
    let it := A.hestenesStiefelIter b x₀ k
    let fA := A.toEuclideanLin
    have hr' : (A.hestenesStiefelStep it).r ∈ Module.End.krylovSubspace fA r₀ (k + 2) :=
      Submodule.sub_mem _ (Module.End.krylovSubspace_mono fA r₀ (Nat.le_succ _) hr)
        (Submodule.smul_mem _ _ (apply_mem_krylovSubspace_succ fA r₀ hp))
    refine ⟨?_, hr', Submodule.add_mem _ hr'
      (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono fA r₀ (Nat.le_succ _) hp))⟩
    rw [hestenesStiefelIter_succ, hestenesStiefelStep_x,
      show it.x + (⟪it.r, it.r⟫_ℝ / ⟪it.p, fA it.p⟫_ℝ) • it.p - x₀ =
        (it.x - x₀) + (⟪it.r, it.r⟫_ℝ / ⟪it.p, fA it.p⟫_ℝ) • it.p by abel]
    exact Submodule.add_mem _ (Module.End.krylovSubspace_mono fA r₀ (Nat.le_succ k) hx)
      (Submodule.smul_mem _ _ hp)

/-- Affine Krylov membership $x_k - x_0 \in \mathcal{K}_k(A, b - A x_0)$. -/
theorem hestenesStiefelIter_x_sub_mem_krylovSubspace (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.hestenesStiefelIter b x₀ k).x - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k :=
  (hestenesStiefelIter_mem_krylovSubspace A b x₀ k).1

end Recurrence

section PosDefInvariants
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_toEuclideanLin_left_eq_right {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ I) : ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma inner_toEuclideanLin_pos_of_posDef {A : Matrix I I ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ I} (hv : v ≠ 0) : 0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hpos : 0 < A.energyNorm v := lt_of_le_of_ne (A.energyNorm_nonneg v)
    (fun h0 ↦ hv ((A.energyNorm_eq_zero_iff hA).mp h0.symm))
  rw [A.energyNorm_def, RCLike.re_to_real] at hpos
  by_contra hle; push Not at hle; exact hpos.ne' (Real.sqrt_eq_zero_of_nonpos hle)

private lemma inv_toEuclideanLin_cancel {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

private lemma step_inner_p_r_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef) {it : HestenesStiefelIter I}
    (hpr : ⟪it.p, it.r⟫_ℝ = ⟪it.r, it.r⟫_ℝ) : ⟪it.p, (A.hestenesStiefelStep it).r⟫_ℝ = 0 := by
  rcases eq_or_ne it.r 0 with hr0 | hr0
  · simp [hestenesStiefelStep_of_r_eq_zero A hr0]
  · have hrr : 0 < ⟪it.r, it.r⟫_ℝ := real_inner_self_pos.mpr hr0
    have hp : it.p ≠ 0 := fun hp0 ↦ by rw [hp0, inner_zero_left] at hpr; linarith
    have hpAp : 0 < ⟪it.p, A.toEuclideanLin it.p⟫_ℝ := inner_toEuclideanLin_pos_of_posDef hA hp
    rw [hestenesStiefelStep_r, inner_sub_right, inner_smul_right, hpr,
      div_mul_cancel₀ _ hpAp.ne', sub_self]

/-- Direction-residual identity $\langle p_k, r_k \rangle = \langle r_k, r_k \rangle$ for
$A > 0$. -/
theorem hestenesStiefelIter_inner_p_r {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    ⟪(A.hestenesStiefelIter b x₀ k).p, (A.hestenesStiefelIter b x₀ k).r⟫_ℝ =
      ⟪(A.hestenesStiefelIter b x₀ k).r, (A.hestenesStiefelIter b x₀ k).r⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hestenesStiefelIter_succ, hestenesStiefelStep_p, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, step_inner_p_r_eq_zero hA ih, mul_zero, add_zero]

/-- Exact line-search orthogonality $\langle p_k, r_{k+1} \rangle = 0$ for $A > 0$. -/
theorem hestenesStiefelIter_inner_p_r_succ {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    ⟪(A.hestenesStiefelIter b x₀ k).p, (A.hestenesStiefelIter b x₀ (k + 1)).r⟫_ℝ = 0 :=
  step_inner_p_r_eq_zero hA (hestenesStiefelIter_inner_p_r hA b x₀ k)

/-- Strict denominator positivity prior to convergence: if $A > 0$ and $r_k \ne 0$, then
$p_k \ne 0$, $0 < \langle r_k, r_k \rangle$, and $0 < \langle p_k, A p_k \rangle$. -/
theorem hestenesStiefelIter_pos_of_r_ne_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {k : ℕ} (hr : (A.hestenesStiefelIter b x₀ k).r ≠ 0) :
    (A.hestenesStiefelIter b x₀ k).p ≠ 0 ∧
      0 < ⟪(A.hestenesStiefelIter b x₀ k).r, (A.hestenesStiefelIter b x₀ k).r⟫_ℝ ∧
      0 < ⟪(A.hestenesStiefelIter b x₀ k).p,
        A.toEuclideanLin (A.hestenesStiefelIter b x₀ k).p⟫_ℝ := by
  have hrr : 0 < ⟪(A.hestenesStiefelIter b x₀ k).r, (A.hestenesStiefelIter b x₀ k).r⟫_ℝ :=
    real_inner_self_pos.mpr hr
  have hpr := hestenesStiefelIter_inner_p_r hA b x₀ k
  have hp : (A.hestenesStiefelIter b x₀ k).p ≠ 0 := fun hp0 ↦ by
    have h0 : ⟪(A.hestenesStiefelIter b x₀ k).p, (A.hestenesStiefelIter b x₀ k).r⟫_ℝ = 0 := by
      simp [hp0]
    linarith
  exact ⟨hp, hrr, inner_toEuclideanLin_pos_of_posDef hA hp⟩

/-- Joint Hestenes--Stiefel orthogonality and $A$-conjugacy invariants for $A > 0$: whenever
$i < j$, $\langle r_i, r_j \rangle = 0$, $\langle p_i, A p_j \rangle = 0$, and
$\langle p_i, r_j \rangle = 0$. -/
theorem hestenesStiefelIter_orthog_and_conj_lt {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) :
    ∀ {i j : ℕ}, i < j →
      ⟪(A.hestenesStiefelIter b x₀ i).r, (A.hestenesStiefelIter b x₀ j).r⟫_ℝ = 0 ∧
        ⟪(A.hestenesStiefelIter b x₀ i).p,
          A.toEuclideanLin (A.hestenesStiefelIter b x₀ j).p⟫_ℝ = 0 ∧
        ⟪(A.hestenesStiefelIter b x₀ i).p, (A.hestenesStiefelIter b x₀ j).r⟫_ℝ = 0 := by
  let it := A.hestenesStiefelIter b x₀
  let fA := A.toEuclideanLin
  have hall : ∀ k i j : ℕ, i < j → j ≤ k →
      ⟪(it i).r, (it j).r⟫_ℝ = 0 ∧ ⟪(it i).p, fA (it j).p⟫_ℝ = 0 ∧
        ⟪(it i).p, (it j).r⟫_ℝ = 0 := by
    intro k; induction k with
    | zero => intro i j hij hjk; omega
    | succ k ih =>
      have hpr_next : ∀ i ≤ k, ⟪(it i).p, (it (k + 1)).r⟫_ℝ = 0 := fun i hik ↦ by
        rcases eq_or_lt_of_le hik with rfl | hilt
        · exact hestenesStiefelIter_inner_p_r_succ hA b x₀ i
        · have ⟨_, hpA, hpr⟩ := ih i k hilt le_rfl
          rw [show it (k + 1) = A.hestenesStiefelStep (it k) from rfl, hestenesStiefelStep_r,
            inner_sub_right, inner_smul_right, hpr, hpA, mul_zero, sub_zero]
      have hrr_next : ∀ i ≤ k, ⟪(it i).r, (it (k + 1)).r⟫_ℝ = 0 := fun i hik ↦ by
        cases i with
        | zero =>
          have hp0 : (it 0).r = (it 0).p := by simp [it]
          rw [hp0]; exact hpr_next 0 hik
        | succ m =>
          rw [show (it (m + 1)).r = _ from iter_succ_r_eq_p_sub A b x₀ m, inner_sub_left,
            inner_smul_left, RCLike.conj_to_real, hpr_next (m + 1) hik,
            hpr_next m (Nat.le_of_succ_le hik), mul_zero, sub_zero]
      have hpAp_next : ∀ i ≤ k, ⟪(it i).p, fA (it (k + 1)).p⟫_ℝ = 0 := fun i hik ↦ by
        rcases eq_or_ne (it (k + 1)).r 0 with hrk1 | hrk1
        · have hp0 : (it (k + 1)).p = 0 := hestenesStiefelIter_p_eq_zero_of_r_eq_zero A b x₀ hrk1
          simp [hp0]
        · have hri_ne : (it i).r ≠ 0 := fun hri0 ↦ hrk1
            (hestenesStiefelIter_r_eq_zero_of_r_eq_zero A b x₀ hri0 (Nat.le_succ_of_le hik))
          obtain ⟨_, hrri_pos, hpApi_pos⟩ := hestenesStiefelIter_pos_of_r_ne_zero hA b x₀ hri_ne
          let αi := ⟪(it i).r, (it i).r⟫_ℝ / ⟪(it i).p, fA (it i).p⟫_ℝ
          have hαi_ne : αi ≠ 0 := div_ne_zero hrri_pos.ne' hpApi_pos.ne'
          have hαi_fA : αi • fA (it i).p = (it i).r - (it (i + 1)).r := by
            change αi • fA (it i).p = (it i).r - (A.hestenesStiefelStep (it i)).r
            rw [hestenesStiefelStep_r]; abel
          suffices hmul : αi * ⟪(it i).p, fA (it (k + 1)).p⟫_ℝ = 0 from
            (mul_eq_zero.mp hmul).resolve_left hαi_ne
          rw [← inner_toEuclideanLin_left_eq_right hA.isHermitian, ← RCLike.conj_to_real (x := αi),
            ← inner_smul_left, hαi_fA]
          change ⟪(it i).r - (it (i + 1)).r, (A.hestenesStiefelStep (it k)).p⟫_ℝ = 0
          rw [hestenesStiefelStep_p]
          change ⟪(it i).r - (it (i + 1)).r, (it (k + 1)).r +
            (⟪(it (k + 1)).r, (it (k + 1)).r⟫_ℝ / ⟪(it k).r, (it k).r⟫_ℝ) • (it k).p⟫_ℝ = 0
          rw [inner_add_right, inner_smul_right, inner_sub_left]
          rcases eq_or_lt_of_le hik with rfl | hilt
          · have hstep_pk : ⟪(it i).r - (it (i + 1)).r, (it i).p⟫_ℝ = ⟪(it i).r, (it i).r⟫_ℝ := by
              rw [← hαi_fA, inner_smul_left, RCLike.conj_to_real,
                inner_toEuclideanLin_left_eq_right hA.isHermitian]
              exact div_mul_cancel₀ _ hpApi_pos.ne'
            rw [hrr_next i le_rfl, hstep_pk, div_mul_cancel₀ _ hrri_pos.ne']; ring
          · have hpik : ⟪(it i).r - (it (i + 1)).r, (it k).p⟫_ℝ = 0 := by
              rw [← hαi_fA, inner_smul_left, RCLike.conj_to_real,
                inner_toEuclideanLin_left_eq_right hA.isHermitian, (ih i k hilt le_rfl).2.1,
                mul_zero]
            rw [hrr_next i hik, hrr_next (i + 1) hilt, hpik]; ring
      intro i j hij hjk
      rcases eq_or_lt_of_le hjk with rfl | hjlt
      · exact ⟨hrr_next i (Nat.lt_succ_iff.mp hij), hpAp_next i (Nat.lt_succ_iff.mp hij),
          hpr_next i (Nat.lt_succ_iff.mp hij)⟩
      · exact ih i j hij (Nat.lt_succ_iff.mp hjlt)
  exact fun {i j} hij ↦ hall j i j hij le_rfl

/-- Unconditional mutual orthogonality $\langle r_i, r_j \rangle = 0$ for all $i \ne j$
when $A > 0$. -/
theorem hestenesStiefelIter_inner_r_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {i j : ℕ} (hij : i ≠ j) :
    ⟪(A.hestenesStiefelIter b x₀ i).r, (A.hestenesStiefelIter b x₀ j).r⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hestenesStiefelIter_orthog_and_conj_lt hA b x₀ hlt).1
  · rw [real_inner_comm]; exact (hestenesStiefelIter_orthog_and_conj_lt hA b x₀ hgt).1

/-- Unconditional $A$-conjugacy $\langle p_i, A p_j \rangle = 0$ for all $i \ne j$ ($A > 0$). -/
theorem hestenesStiefelIter_inner_p_mul_eq_zero {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {i j : ℕ} (hij : i ≠ j) :
    ⟪(A.hestenesStiefelIter b x₀ i).p,
      A.toEuclideanLin (A.hestenesStiefelIter b x₀ j).p⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hestenesStiefelIter_orthog_and_conj_lt hA b x₀ hlt).2.1
  · rw [← inner_toEuclideanLin_left_eq_right hA.isHermitian, real_inner_comm]
    exact (hestenesStiefelIter_orthog_and_conj_lt hA b x₀ hgt).2.1

private lemma span_p_eq_span_r (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    Submodule.span ℝ ((fun i ↦ (A.hestenesStiefelIter b x₀ i).p) '' Set.Iio k) =
      Submodule.span ℝ ((fun i ↦ (A.hestenesStiefelIter b x₀ i).r) '' Set.Iio k) := by
  let it := A.hestenesStiefelIter b x₀
  have hp_mem : ∀ i < k, (it i).p ∈ Submodule.span ℝ ((fun m ↦ (it m).r) '' Set.Iio k) := by
    intro i; induction i with
    | zero => exact fun hk ↦ Submodule.subset_span ⟨0, hk, by simp [it]⟩
    | succ t iht =>
      intro hk
      rw [show (it (t + 1)).p = _ from hestenesStiefelStep_p A (it t)]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨t + 1, hk, rfl⟩)
        (Submodule.smul_mem _ _ (iht (Nat.lt_of_succ_lt hk)))
  have hr_mem : ∀ i < k, (it i).r ∈ Submodule.span ℝ ((fun m ↦ (it m).p) '' Set.Iio k) := by
    rintro (_ | t) hk
    · exact Submodule.subset_span ⟨0, hk, by simp [it]⟩
    · rw [show (it (t + 1)).r = _ from iter_succ_r_eq_p_sub A b x₀ t]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨t + 1, hk, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, Nat.lt_of_succ_lt hk, rfl⟩))
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩; exact hp_mem i hi
  · rintro _ ⟨i, hi, rfl⟩; exact hr_mem i hi

/-- Prior to convergence (`r_i ≠ 0` for all `i + 1 < k`), `{r_0, ..., r_{k-1}}` and
`{p_0, ..., p_{k-1}}` both span $\mathcal{K}_k(A, b - A x_0)$. -/
theorem hestenesStiefelIter_krylovSubspace_eq_span {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ)
    (hno_break : ∀ i : ℕ, i + 1 < k → (A.hestenesStiefelIter b x₀ i).r ≠ 0) :
    let r₀ := b - A.toEuclideanLin x₀
    Module.End.krylovSubspace A.toEuclideanLin r₀ k =
      Submodule.span ℝ ((fun i ↦ (A.hestenesStiefelIter b x₀ i).r) '' Set.Iio k) ∧
    Module.End.krylovSubspace A.toEuclideanLin r₀ k =
      Submodule.span ℝ ((fun i ↦ (A.hestenesStiefelIter b x₀ i).p) '' Set.Iio k) := by
  intro r₀
  let it := A.hestenesStiefelIter b x₀
  let fA := A.toEuclideanLin
  let R : ℕ → Submodule ℝ (EuclideanSpace ℝ I) := fun m ↦
    Submodule.span ℝ ((fun i ↦ (it i).r) '' Set.Iio m)
  have hR_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → R m₁ ≤ R m₂ := fun hle ↦
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hle))
  have hfA_p : ∀ i : ℕ, i + 1 < k → fA (it i).p ∈ R (i + 2) := fun i hi ↦ by
    obtain ⟨_, hrri, hpApi⟩ := hestenesStiefelIter_pos_of_r_ne_zero hA b x₀ (hno_break i hi)
    let αi := ⟪(it i).r, (it i).r⟫_ℝ / ⟪(it i).p, fA (it i).p⟫_ℝ
    have hsub : αi • fA (it i).p = (it i).r - (it (i + 1)).r := by
      change αi • fA (it i).p = (it i).r - (A.hestenesStiefelStep (it i)).r
      rw [hestenesStiefelStep_r]; abel
    rw [show fA (it i).p = αi⁻¹ • ((it i).r - (it (i + 1)).r) by
      rw [← hsub, inv_smul_smul₀ (div_ne_zero hrri.ne' hpApi.ne')]]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨i, Set.mem_Iio.mpr (by omega), rfl⟩)
      (Submodule.subset_span ⟨i + 1, Set.mem_Iio.mpr (by omega), rfl⟩))
  have hfA_r : ∀ i : ℕ, i + 1 < k → fA (it i).r ∈ R (i + 2) := by
    rintro (_ | t) hi
    · have hp0 : (it 0).r = (it 0).p := by simp [it]
      rw [hp0]; exact hfA_p 0 hi
    · rw [show (it (t + 1)).r = _ from iter_succ_r_eq_p_sub A b x₀ t, map_sub, map_smul]
      exact Submodule.sub_mem _ (hfA_p (t + 1) hi)
        (Submodule.smul_mem _ _ (hR_mono (by omega : t + 2 ≤ t + 3) (hfA_p t (by omega))))
  have hpow : ∀ j < k, (fA ^ j) r₀ ∈ R (j + 1) := by
    intro j; induction j with
    | zero =>
      exact fun _ ↦ Submodule.subset_span ⟨0, Set.mem_Iio.mpr Nat.zero_lt_one, by simp [it, r₀]⟩
    | succ j ih =>
      intro hj
      have hmap : (R (j + 1)).map fA ≤ R (j + 2) := by
        rw [Submodule.map_span_le]; rintro _ ⟨i, hi, rfl⟩
        exact hR_mono (by simp only [Set.mem_Iio] at hi; omega)
          (hfA_r i (by simp only [Set.mem_Iio] at hi; omega))
      rw [pow_succ', mul_apply_eq_comp]
      exact hmap (Submodule.mem_map_of_mem (ih (Nat.lt_of_succ_lt hj)))
  have hKR : Module.End.krylovSubspace fA r₀ k = R k := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [Module.End.krylovSubspace_def, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩; exact hR_mono (Nat.succ_le_of_lt hj) (hpow j hj)
    · rintro _ ⟨i, hi, rfl⟩
      exact Module.End.krylovSubspace_mono fA r₀ (Nat.succ_le_of_lt hi)
        (hestenesStiefelIter_mem_krylovSubspace A b x₀ i).2.1
  exact ⟨hKR, hKR.trans (span_p_eq_span_r A b x₀ k).symm⟩

/-- Petrov--Galerkin residual orthogonality $\langle b - A x_k, w \rangle = 0$ on
$\mathcal{K}_k(A, b - A x_0)$ when $A > 0$. -/
theorem hestenesStiefelIter_orthog {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) {w : EuclideanSpace ℝ I}
    (hw : w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k) :
    ⟪b - A.toEuclideanLin (A.hestenesStiefelIter b x₀ k).x, w⟫_ℝ = 0 := by
  rw [← hestenesStiefelIter_r_eq]
  rcases eq_or_ne (A.hestenesStiefelIter b x₀ k).r 0 with hr0 | hr0
  · simp [hr0]
  · have hno_break : ∀ i : ℕ, i + 1 < k → (A.hestenesStiefelIter b x₀ i).r ≠ 0 :=
      fun i hi hri0 ↦ hr0 (hestenesStiefelIter_r_eq_zero_of_r_eq_zero A b x₀ hri0 (by omega))
    rw [(hestenesStiefelIter_krylovSubspace_eq_span hA b x₀ k hno_break).1] at hw
    refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hw
    rcases hv with ⟨i, hi, rfl⟩
    exact hestenesStiefelIter_inner_r_eq_zero hA b x₀ (Nat.ne_of_gt hi)

/-- **Exact equivalence of Hestenes--Stiefel and variational Conjugate Gradient iterates**:
for $A > 0$, `(A.hestenesStiefelIter b x₀ k).x = A.cgIterate b x₀ k` for all $k \in \mathbb{N}$. -/
theorem hestenesStiefelIter_x_eq_cgIterate {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.hestenesStiefelIter b x₀ k).x = A.cgIterate b x₀ k :=
  ((existsUnique_cgIterate_orthog hA b x₀ k).2 (A.hestenesStiefelIter b x₀ k).x
    (hestenesStiefelIter_x_sub_mem_krylovSubspace A b x₀ k)).2.mp
    fun _ hw ↦ hestenesStiefelIter_orthog hA b x₀ k hw

/-- Residual-polynomial $A$-energy optimality of the $k$-th Hestenes--Stiefel iterate $x_k$. -/
theorem isLeast_energyNorm_hestenesStiefelIter_x_sub {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    let e₀ := x₀ - x_star
    IsLeast ((fun p : ℝ[X] ↦ A.energyNorm ((aeval A.toEuclideanLin p) e₀)) ''
      Polynomial.residualPolySet ℝ k)
      (A.energyNorm ((A.hestenesStiefelIter b x₀ k).x - x_star)) := by
  simpa only [hestenesStiefelIter_x_eq_cgIterate hA b x₀ k] using
    isLeast_energyNorm_cgIterate_sub hA b x₀ k

/-- Spectral condition-number Chebyshev convergence bound for Hestenes--Stiefel iterates. -/
theorem energyNorm_hestenesStiefelIter_x_sub_le_l2CondNumber [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm ((A.hestenesStiefelIter b x₀ k).x - x_star) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ k *
        A.energyNorm (x₀ - x_star) := by
  simpa only [hestenesStiefelIter_x_eq_cgIterate hA b x₀ k] using
    energyNorm_cgIterate_sub_le_l2CondNumber hA b x₀ k

/-- Exact finite termination of Hestenes--Stiefel for $k \ge \dim_{\mathbb{R}} K_A(b - A x_0)$. -/
theorem hestenesStiefelIter_x_eq_inv_of_finrank_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {k : ℕ}
    (hk : Module.finrank ℝ
      (Module.End.krylovSubmodule A.toEuclideanLin (b - A.toEuclideanLin x₀)) ≤ k) :
    (A.hestenesStiefelIter b x₀ k).x = A⁻¹.toEuclideanLin b := by
  rw [hestenesStiefelIter_x_eq_cgIterate hA b x₀ k]; exact cgIterate_eq_of_finrank_le hA b x₀ hk

/-- Exact finite termination of $x_k$ in at most $|I|$ steps ($k \ge |I|$ implies
$x_k = A^{-1} b$). -/
theorem hestenesStiefelIter_x_eq_inv_of_card_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    (A.hestenesStiefelIter b x₀ k).x = A⁻¹.toEuclideanLin b := by
  rw [hestenesStiefelIter_x_eq_cgIterate hA b x₀ k]; exact cgIterate_eq_of_card_le hA b x₀ hk

/-- Exact residual termination in at most $|I|$ steps: $k \ge |I| \implies r_k = 0$. -/
theorem hestenesStiefelIter_r_eq_zero_of_card_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    (A.hestenesStiefelIter b x₀ k).r = 0 := by
  rw [hestenesStiefelIter_r_eq, hestenesStiefelIter_x_eq_inv_of_card_le hA b x₀ hk,
    (inv_toEuclideanLin_cancel hA.isUnit b).2, sub_self]

/-- Exact direction termination in at most $|I|$ steps: $k \ge |I| \implies p_k = 0$. -/
theorem hestenesStiefelIter_p_eq_zero_of_card_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    (A.hestenesStiefelIter b x₀ k).p = 0 :=
  hestenesStiefelIter_p_eq_zero_of_r_eq_zero A b x₀
    (hestenesStiefelIter_r_eq_zero_of_card_le hA b x₀ hk)

/-- Coordinate-vector finite termination on `I → ℝ`: for $A > 0$ and $k \ge |I|$, the coordinate
vector of `(A.hestenesStiefelIter (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) k).x` is `A⁻¹ *ᵥ b`. -/
theorem mulVec_hestenesStiefelIter_x_of_card_le {A : Matrix I I ℝ} (hA : A.PosDef)
    (b x₀ : I → ℝ) {k : ℕ} (hk : Fintype.card I ≤ k) :
    let xk := (A.hestenesStiefelIter (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) k).x.ofLp
    xk = A⁻¹ *ᵥ b ∧ A *ᵥ xk = b := by
  intro xk
  have hxeq := congr_arg (WithLp.ofLp (p := 2))
    (hestenesStiefelIter_x_eq_inv_of_card_le hA (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) hk)
  simp only [toEuclideanLin, toLpLin_apply] at hxeq
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  exact ⟨hxeq, by dsimp only [xk]; rw [hxeq, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]⟩
end PosDefInvariants

section NegativeResidualVariant
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Initial state $(x_0, A x_0 - b, -(A x_0 - b))$ of the negative-residual Hestenes--Stiefel
recurrence tracking $v_k = A x_k - b = -r_k$. -/
noncomputable def hestenesStiefelNegResInit (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    HestenesStiefelIter I := ⟨x₀, A.toEuclideanLin x₀ - b, -(A.toEuclideanLin x₀ - b)⟩

/-- Definitional expansion of `Matrix.hestenesStiefelNegResInit`. -/
theorem hestenesStiefelNegResInit_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    A.hestenesStiefelNegResInit b x₀ =
      ⟨x₀, A.toEuclideanLin x₀ - b, -(A.toEuclideanLin x₀ - b)⟩ := by rfl

@[simp, grind =] theorem hestenesStiefelNegResInit_x (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) : (A.hestenesStiefelNegResInit b x₀).x = x₀ := by rfl

@[simp, grind =] theorem hestenesStiefelNegResInit_r (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) :
    (A.hestenesStiefelNegResInit b x₀).r = A.toEuclideanLin x₀ - b := by rfl

@[simp, grind =] theorem hestenesStiefelNegResInit_p (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) :
    (A.hestenesStiefelNegResInit b x₀).p = -(A.toEuclideanLin x₀ - b) := by rfl

/-- One step of the negative-residual Hestenes--Stiefel recurrence ($v' = v + \alpha A p$,
$p' = -v' + \beta p$). -/
noncomputable def hestenesStiefelNegResStep (A : Matrix I I ℝ) (it : HestenesStiefelIter I) :
    HestenesStiefelIter I :=
  let u := A.toEuclideanLin it.p
  let α := ⟪it.r, it.r⟫_ℝ / ⟪it.p, u⟫_ℝ
  let v' := it.r + α • u
  ⟨it.x + α • it.p, v', -v' + (⟪v', v'⟫_ℝ / ⟪it.r, it.r⟫_ℝ) • it.p⟩

/-- Definitional expansion of `Matrix.hestenesStiefelNegResStep`. -/
theorem hestenesStiefelNegResStep_def (A : Matrix I I ℝ) (it : HestenesStiefelIter I) :
    A.hestenesStiefelNegResStep it =
      let u := A.toEuclideanLin it.p; let α := ⟪it.r, it.r⟫_ℝ / ⟪it.p, u⟫_ℝ
      let v' := it.r + α • u
      ⟨it.x + α • it.p, v', -v' + (⟪v', v'⟫_ℝ / ⟪it.r, it.r⟫_ℝ) • it.p⟩ := by rfl

@[simp, grind =] theorem hestenesStiefelNegResStep_x (A : Matrix I I ℝ)
    (it : HestenesStiefelIter I) : (A.hestenesStiefelNegResStep it).x =
      it.x + (⟪it.r, it.r⟫_ℝ / ⟪it.p, A.toEuclideanLin it.p⟫_ℝ) • it.p := by rfl

@[simp, grind =] theorem hestenesStiefelNegResStep_r (A : Matrix I I ℝ)
    (it : HestenesStiefelIter I) : (A.hestenesStiefelNegResStep it).r =
      it.r + (⟪it.r, it.r⟫_ℝ / ⟪it.p, A.toEuclideanLin it.p⟫_ℝ) • A.toEuclideanLin it.p := by rfl

@[simp, grind =] theorem hestenesStiefelNegResStep_p (A : Matrix I I ℝ)
    (it : HestenesStiefelIter I) : (A.hestenesStiefelNegResStep it).p =
      -(A.hestenesStiefelNegResStep it).r +
        (⟪(A.hestenesStiefelNegResStep it).r, (A.hestenesStiefelNegResStep it).r⟫_ℝ /
          ⟪it.r, it.r⟫_ℝ) • it.p := by rfl

/-- The $k$-th negative-residual Hestenes--Stiefel iterate triple $(x_k, v_k, p_k)$. -/
noncomputable def hestenesStiefelNegResIter (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ℕ → HestenesStiefelIter I
  | 0 => A.hestenesStiefelNegResInit b x₀
  | k + 1 => A.hestenesStiefelNegResStep (A.hestenesStiefelNegResIter b x₀ k)

@[simp, grind =] theorem hestenesStiefelNegResIter_zero (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) :
    A.hestenesStiefelNegResIter b x₀ 0 = A.hestenesStiefelNegResInit b x₀ := by rfl

@[simp, grind =] theorem hestenesStiefelNegResIter_succ (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) : A.hestenesStiefelNegResIter b x₀ (k + 1) =
      A.hestenesStiefelNegResStep (A.hestenesStiefelNegResIter b x₀ k) := by rfl

/-- Exact sign-duality bridge: `(x_k, v_k, p_k)` in the negative-residual convention equals
`⟨x_k, -r_k, p_k⟩` at every step $k \in \mathbb{N}$. -/
theorem hestenesStiefelNegResIter_eq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    A.hestenesStiefelNegResIter b x₀ k =
      ⟨(A.hestenesStiefelIter b x₀ k).x, -(A.hestenesStiefelIter b x₀ k).r,
        (A.hestenesStiefelIter b x₀ k).p⟩ := by
  induction k with
  | zero => ext1 <;> simp
  | succ k ih =>
    rw [hestenesStiefelNegResIter_succ, ih, hestenesStiefelIter_succ]
    let it := A.hestenesStiefelIter b x₀ k
    have hv' : (A.hestenesStiefelNegResStep ⟨it.x, -it.r, it.p⟩).r =
        -(A.hestenesStiefelStep it).r := by
      simp only [hestenesStiefelNegResStep_r, hestenesStiefelStep_r, inner_neg_neg]; abel
    ext1
    · simp only [hestenesStiefelNegResStep_x, hestenesStiefelStep_x, inner_neg_neg]
    · exact hv'
    · rw [hestenesStiefelNegResStep_p, hv', neg_neg, inner_neg_neg, inner_neg_neg,
        hestenesStiefelStep_p]

@[simp, grind =] theorem hestenesStiefelNegResIter_x (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.hestenesStiefelNegResIter b x₀ k).x = (A.hestenesStiefelIter b x₀ k).x := by
  rw [hestenesStiefelNegResIter_eq]

@[simp, grind =] theorem hestenesStiefelNegResIter_r (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.hestenesStiefelNegResIter b x₀ k).r = -(A.hestenesStiefelIter b x₀ k).r := by
  rw [hestenesStiefelNegResIter_eq]

@[simp, grind =] theorem hestenesStiefelNegResIter_p (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (A.hestenesStiefelNegResIter b x₀ k).p = (A.hestenesStiefelIter b x₀ k).p := by
  rw [hestenesStiefelNegResIter_eq]

/-- Sequence recurrence characterization of the negative-residual Hestenes--Stiefel algorithm on
`EuclideanSpace ℝ I`. -/
theorem hestenesStiefelIter_of_negRes_rec (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (x v p : ℕ → EuclideanSpace ℝ I)
    (hx0 : x 0 = x₀) (hv0 : v 0 = A.toEuclideanLin x₀ - b) (hp0 : p 0 = -v 0)
    (hstep : ∀ k : ℕ,
      let u := A.toEuclideanLin (p k)
      let α := ⟪v k, v k⟫_ℝ / ⟪p k, u⟫_ℝ
      x (k + 1) = x k + α • p k ∧ v (k + 1) = v k + α • u ∧
        p (k + 1) = -v (k + 1) + (⟪v (k + 1), v (k + 1)⟫_ℝ / ⟪v k, v k⟫_ℝ) • p k)
    (k : ℕ) :
    x k = (A.hestenesStiefelIter b x₀ k).x ∧
      v k = -(A.hestenesStiefelIter b x₀ k).r ∧ p k = (A.hestenesStiefelIter b x₀ k).p := by
  suffices h : HestenesStiefelIter.mk (x k) (v k) (p k) = A.hestenesStiefelNegResIter b x₀ k by
    rw [hestenesStiefelNegResIter_eq] at h
    exact ⟨congr_arg HestenesStiefelIter.x h, congr_arg HestenesStiefelIter.r h,
      congr_arg HestenesStiefelIter.p h⟩
  induction k with
  | zero => rw [hp0, hv0, hx0]; rfl
  | succ k ih =>
    rcases hstep k with ⟨hxk, hvk, hpk⟩
    rw [hestenesStiefelNegResIter_succ, ← ih]; ext1
    · exact hxk
    · exact hvk
    · rw [hestenesStiefelNegResStep_p, hpk, hvk]; rfl

omit [DecidableEq I] in
private lemma inner_toLp_two_eq_dotProduct (u w : I → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫_ℝ = u ⬝ᵥ w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Raw coordinate-vector (`I → ℝ`) sequence recurrence characterization via `dotProduct` (`⬝ᵥ`)
and `mulVec` (`*ᵥ`) for the negative-residual Hestenes--Stiefel algorithm. -/
theorem hestenesStiefelIter_of_negRes_mulVec_rec (A : Matrix I I ℝ) (b x₀ : I → ℝ)
    (x v p : ℕ → I → ℝ)
    (hx0 : x 0 = x₀) (hv0 : v 0 = A *ᵥ x₀ - b) (hp0 : p 0 = -v 0)
    (hstep : ∀ k : ℕ,
      let u := A *ᵥ p k
      let α := (v k ⬝ᵥ v k) / (p k ⬝ᵥ u)
      x (k + 1) = x k + α • p k ∧ v (k + 1) = v k + α • u ∧
        p (k + 1) = -v (k + 1) + ((v (k + 1) ⬝ᵥ v (k + 1)) / (v k ⬝ᵥ v k)) • p k)
    (k : ℕ) :
    let it := A.hestenesStiefelIter (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) k
    WithLp.toLp 2 (x k) = it.x ∧ WithLp.toLp 2 (v k) = -it.r ∧ WithLp.toLp 2 (p k) = it.p := by
  refine hestenesStiefelIter_of_negRes_rec A (WithLp.toLp 2 b) (WithLp.toLp 2 x₀)
    (fun m ↦ WithLp.toLp 2 (x m)) (fun m ↦ WithLp.toLp 2 (v m)) (fun m ↦ WithLp.toLp 2 (p m))
    (congr_arg (WithLp.toLp 2) hx0) ?_ ?_ (fun m ↦ ?_) k
  · apply WithLp.ofLp_injective 2; simpa [toEuclideanLin, toLpLin_apply] using hv0
  · apply WithLp.ofLp_injective 2; simpa using hp0
  · rcases hstep m with ⟨hxm, hvm, hpm⟩
    have hu : A.toEuclideanLin (WithLp.toLp 2 (p m)) = WithLp.toLp 2 (A *ᵥ p m) := by
      apply WithLp.ofLp_injective 2; simp [toEuclideanLin, toLpLin_apply]
    simp only [hu, inner_toLp_two_eq_dotProduct]
    exact ⟨WithLp.ofLp_injective 2 (by simpa using hxm),
      WithLp.ofLp_injective 2 (by simpa using hvm),
      WithLp.ofLp_injective 2 (by simpa using hpm)⟩

end NegativeResidualVariant

section FinTwoWitness

/-- Concrete non-diagonal symmetric positive definite witness on `Matrix (Fin 2) (Fin 2) ℝ`:
for $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and $b = (1, 0)^{\top}$ with $x_0 = 0$,
$A$ is positive definite and not diagonal ($A_{0, 1} = 1 \ne 0$), step $k = 1$ gives
$x_1 \ne A^{-1} b$ and $r_1 \ne 0$, and step $k = 2$ terminates at $x_2 = A^{-1} b$, $r_2 = 0$. -/
theorem exists_hestenesStiefelIter_nondiag_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ (∀ d : Fin 2 → ℝ, A ≠ Matrix.diagonal d) ∧
        (A.hestenesStiefelIter b 0 1).x ≠ A⁻¹.toEuclideanLin b ∧
        (A.hestenesStiefelIter b 0 1).r ≠ 0 ∧
        (A.hestenesStiefelIter b 0 2).x = A⁻¹.toEuclideanLin b ∧
        (A.hestenesStiefelIter b 0 2).r = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hA_herm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]; refine ⟨hA_herm, fun v hv ↦ ?_⟩
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
    have hexp : star v ⬝ᵥ A *ᵥ v = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, A, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      norm_num; ring
    rw [hexp]; rcases hv01 with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hA_nondiag : ∀ d : Fin 2 → ℝ, A ≠ Matrix.diagonal d := fun d hd ↦ by
    have h01 := congr_fun (congr_fun hd 0) 1; simp [A] at h01
  have hr1_val : ((A.hestenesStiefelIter b 0 1).r).ofLp 1 = -1 / 2 := by
    have h00 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq]; simp [b]
    have hbAb : ⟪b, A.toEuclideanLin b⟫_ℝ = 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [A, b, toEuclideanLin, toLpLin_apply, dotProduct]
    simp only [hestenesStiefelIter_succ, hestenesStiefelIter_zero, hestenesStiefelStep_r,
      hestenesStiefelInit_r, hestenesStiefelInit_p, map_zero, sub_zero, h00, hbAb]
    simp [A, b, toEuclideanLin, toLpLin_apply]; norm_num
  have hr1_ne : (A.hestenesStiefelIter b 0 1).r ≠ 0 := fun hr0 ↦ by
    have h1 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hr0) 1
    rw [hr1_val] at h1; simp at h1
  have hx1_ne : (A.hestenesStiefelIter b 0 1).x ≠ A⁻¹.toEuclideanLin b := fun hxeq ↦
    hr1_ne (by rw [hestenesStiefelIter_r_eq, hxeq, (inv_toEuclideanLin_cancel hA.isUnit b).2,
      sub_self])
  exact ⟨A, b, hA, hA_nondiag, hx1_ne, hr1_ne,
    hestenesStiefelIter_x_eq_inv_of_card_le hA b 0 (by simp),
    hestenesStiefelIter_r_eq_zero_of_card_le hA b 0 (by simp)⟩

end FinTwoWitness

end Matrix
