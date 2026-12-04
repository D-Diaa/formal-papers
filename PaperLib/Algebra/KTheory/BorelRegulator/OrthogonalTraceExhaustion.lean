/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.BorelRationalVanish.InvariantExteriorRank

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Orthogonal Invariant Exhaustion and Parity Decomposition on Symmetric Matrices

Building on `PaperLib.NumberTheory.Iwasawa.BorelRationalVanish.InvariantExteriorRank`, this module
establishes the orthogonal parity decomposition and full $\mathrm{O}(N)$-invariant trace exhaustion
on the real symmetric Cartan complement $\mathfrak{p}_{\mathbb{R}}(N)$
(H. Weyl, *The Classical Groups*, 1939, Ch. II; A. Borel, *Ann. Sci. Éc. Norm. Supér.* (4) **7**
(1974), 235–272, §§7–9):

1. **Orthogonal Parity Decomposition**: `fullOrthogInvSubmodule`, `antiOrthogInvSubmodule`,
   `coordReflect`, and `weylUnitaryInvRealSubmodule_eq_full_sup_anti` splitting every
   $\mathrm{SO}(N)$-invariant exterior form ($N > 0$) into its $\mathrm{O}(N)$-invariant and
   $\mathrm{O}(N)$-anti-invariant parts.
2. **Symmetric Matrix Units and Multigraph Degrees**: `symmUnit`, `permMat`, `comm_skew_symmUnit`,
   `multilin_eq_zero_of_symmUnit`, `edgeDeg`, and `edgeVerts`.
3. **Full $\mathrm{O}(N)$-Invariant Exhaustion ($q \le N$)**:
   `fullOrthogInvSubmodule_eq_orthogTraceSpan`, proving that every $\mathrm{O}(N)$-invariant
   alternating $q$-form on `compactDualCartanSubmodule N` with $q \le N$ lies in
   `orthogTraceSpan N q`.
-/

public noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator

namespace PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion

/-! ### 1. Full and Anti-Invariant $\mathrm{O}(N)$ Submodules and Parity Splitting -/

/-- Submodule of $\mathrm{O}(N)$-invariant alternating $q$-forms on `compactDualCartanSubmodule N`
(`\label{def:br-ote-submodules}`). -/
@[expose] def fullOrthogInvSubmodule (N q : ℕ) :
    Submodule ℝ (compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ) where
  carrier := {ω | ∀ (k : Matrix (Fin N) (Fin N) ℝ) (hk : k * kᵀ = 1),
    ω.compLinearMap (weylUnitaryConjCartanReal N k hk) = ω}
  zero_mem' _ _ := AlternatingMap.ext fun _ ↦ rfl
  add_mem' {ω η} hω hη k hk := by rw [AlternatingMap.add_compLinearMap, hω k hk, hη k hk]
  smul_mem' c {ω} hω k hk := by
    ext v; exact congrArg (c • ·) (AlternatingMap.congr_fun (hω k hk) v)

/-- Submodule of $\mathrm{O}(N)$-anti-invariant alternating $q$-forms on
`compactDualCartanSubmodule N`, transforming by $\det(k)$ (`\label{def:br-ote-submodules}`). -/
@[expose] def antiOrthogInvSubmodule (N q : ℕ) :
    Submodule ℝ (compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ) where
  carrier := {ω | ∀ (k : Matrix (Fin N) (Fin N) ℝ) (hk : k * kᵀ = 1),
    ω.compLinearMap (weylUnitaryConjCartanReal N k hk) = k.det • ω}
  zero_mem' _ _ := AlternatingMap.ext fun _ ↦ by simp
  add_mem' {ω η} hω hη k hk := by
    rw [AlternatingMap.add_compLinearMap, hω k hk, hη k hk, smul_add]
  smul_mem' c {ω} hω k hk := by
    ext v
    change c * (ω.compLinearMap (weylUnitaryConjCartanReal N k hk) v) = k.det * (c * ω v)
    rw [hω k hk]; simp [smul_eq_mul]; ring

/-- Every $\mathrm{O}(N)$-invariant form is $\mathrm{SO}(N)$-invariant. -/
theorem fullOrthogInvSubmodule_le_so (N q : ℕ) :
    fullOrthogInvSubmodule N q ≤ weylUnitaryInvRealSubmodule N q := fun _ hω k hk _ ↦ hω k hk

/-- Every $\mathrm{O}(N)$-anti-invariant form is $\mathrm{SO}(N)$-invariant. -/
theorem antiOrthogInvSubmodule_le_so (N q : ℕ) :
    antiOrthogInvSubmodule N q ≤ weylUnitaryInvRealSubmodule N q := fun _ hω k hk hdet ↦ by
  rw [hω k hk, hdet, one_smul]

/-- Coordinate reflection matrix $\mathrm{diag}(1, \dots, -1, \dots, 1)$ negating coordinate `x`
(`\label{def:br-ote-units}`). -/
@[expose] def coordReflect {N : ℕ} (x : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun y ↦ if y = x then (-1 : ℝ) else 1

/-- Every `coordReflect x` is symmetric. -/
@[simp] theorem coordReflect_transpose {N : ℕ} (x : Fin N) :
    (coordReflect x)ᵀ = coordReflect x := by simp [coordReflect, Matrix.diagonal_transpose]

/-- Every `coordReflect x` is involutive. -/
@[simp] theorem coordReflect_mul_self {N : ℕ} (x : Fin N) :
    coordReflect x * coordReflect x = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hix : i = x <;> simp [coordReflect, hix]
  · simp [coordReflect, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Every `coordReflect x` is orthogonal. -/
theorem coordReflect_orthog {N : ℕ} (x : Fin N) :
    coordReflect x * (coordReflect x)ᵀ = 1 := by
  rw [coordReflect_transpose]; exact coordReflect_mul_self x

/-- Every `coordReflect x` has determinant `-1`. -/
@[simp] theorem coordReflect_det {N : ℕ} (x : Fin N) : (coordReflect x).det = -1 := by
  rw [coordReflect, Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hrest : ∏ y ∈ Finset.univ.erase x, (if y = x then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1]
  simp [hrest]

private theorem orthog_det_sq_eq_one {N : ℕ} {k : Matrix (Fin N) (Fin N) ℝ} (hk : k * kᵀ = 1) :
    k.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hk
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h

private theorem conjCartan_comp {N : ℕ} {k₁ k₂ : Matrix (Fin N) (Fin N) ℝ}
    (hk₁ : k₁ * k₁ᵀ = 1) (hk₂ : k₂ * k₂ᵀ = 1) (hk₁₂ : (k₁ * k₂) * (k₁ * k₂)ᵀ = 1)
    (P : compactDualCartanSubmodule N) :
    weylUnitaryConjCartanReal N k₁ hk₁ (weylUnitaryConjCartanReal N k₂ hk₂ P) =
      weylUnitaryConjCartanReal N (k₁ * k₂) hk₁₂ P := by
  apply Subtype.ext
  change k₁ * (k₂ * P.1 * k₂ᵀ) * k₁ᵀ = (k₁ * k₂) * P.1 * (k₁ * k₂)ᵀ
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- **Orthogonal Parity Decomposition**: for every $N > 0$, every $\mathrm{SO}(N)$-invariant
$q$-form splits as an $\mathrm{O}(N)$-invariant part plus an $\mathrm{O}(N)$-anti-invariant part
(`\label{prop:br-ote-parity-split}`). -/
theorem weylUnitaryInvRealSubmodule_eq_full_sup_anti {N q : ℕ} (hN : 0 < N) :
    weylUnitaryInvRealSubmodule N q =
      fullOrthogInvSubmodule N q ⊔ antiOrthogInvSubmodule N q := by
  refine le_antisymm ?_ (sup_le (fullOrthogInvSubmodule_le_so N q)
    (antiOrthogInvSubmodule_le_so N q))
  intro ω hω
  let r₀ : Matrix (Fin N) (Fin N) ℝ := coordReflect ⟨0, hN⟩
  have hr₀ : r₀ * r₀ᵀ = 1 := coordReflect_orthog ⟨0, hN⟩
  have hr₀_det : r₀.det = -1 := coordReflect_det ⟨0, hN⟩
  let ωR : compactDualCartanSubmodule N [⋀^Fin q]→ₗ[ℝ] ℝ :=
    ω.compLinearMap (weylUnitaryConjCartanReal N r₀ hr₀)
  have hω_act : ∀ (k : Matrix (Fin N) (Fin N) ℝ) (hk : k * kᵀ = 1),
      ω.compLinearMap (weylUnitaryConjCartanReal N k hk) =
        if k.det = 1 then ω else ωR := fun k hk ↦ by
    split_ifs with hdet
    · exact hω k hk hdet
    · have hkneg : k.det = -1 := (sq_eq_one_iff.mp (orthog_det_sq_eq_one hk)).resolve_left hdet
      have hkr_orth : (k * r₀) * (k * r₀)ᵀ = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc r₀, hr₀, one_mul, hk]
      have hkr_det : (k * r₀).det = 1 := by rw [Matrix.det_mul, hkneg, hr₀_det]; norm_num
      have hrr : r₀ * r₀ = 1 := coordReflect_mul_self ⟨0, hN⟩
      have hcomp := hω (k * r₀) hkr_orth hkr_det
      ext v
      have hv := AlternatingMap.congr_fun hcomp (fun s ↦ weylUnitaryConjCartanReal N r₀ hr₀ (v s))
      simp only [AlternatingMap.compLinearMap_apply] at hv ⊢
      have hfn : (fun s ↦ weylUnitaryConjCartanReal N (k * r₀) hkr_orth
          (weylUnitaryConjCartanReal N r₀ hr₀ (v s))) =
          fun s ↦ weylUnitaryConjCartanReal N k hk (v s) := funext fun s ↦ Subtype.ext <| by
        change (k * r₀) * (r₀ * (v s).1 * r₀ᵀ) * (k * r₀)ᵀ = k * (v s).1 * kᵀ
        rw [Matrix.transpose_mul, coordReflect_transpose]
        calc (k * r₀) * (r₀ * (v s).1 * r₀) * (r₀ * kᵀ)
            = (k * (r₀ * r₀)) * (v s).1 * ((r₀ * r₀) * kᵀ) := by simp only [Matrix.mul_assoc]
          _ = k * (v s).1 * kᵀ := by rw [hrr, mul_one, one_mul]
      rwa [hfn] at hv
  have hωR_act : ∀ (k : Matrix (Fin N) (Fin N) ℝ) (hk : k * kᵀ = 1),
      ωR.compLinearMap (weylUnitaryConjCartanReal N k hk) =
        if k.det = 1 then ωR else ω := fun k hk ↦ by
    have hrk_orth : (r₀ * k) * (r₀ * k)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, hk, one_mul, hr₀]
    have hcomp : ωR.compLinearMap (weylUnitaryConjCartanReal N k hk) =
        ω.compLinearMap (weylUnitaryConjCartanReal N (r₀ * k) hrk_orth) :=
      AlternatingMap.ext fun v ↦ congrArg ω (funext fun s ↦ conjCartan_comp hr₀ hk hrk_orth (v s))
    rw [hcomp, hω_act (r₀ * k) hrk_orth, Matrix.det_mul, hr₀_det]
    rcases sq_eq_one_iff.mp (orthog_det_sq_eq_one hk) with hdet | hdet <;>
      simp [hdet, show (-1 : ℝ) ≠ 1 by norm_num]
  let ωEven := (2⁻¹ : ℝ) • (ω + ωR)
  let ωOdd := (2⁻¹ : ℝ) • (ω - ωR)
  have hEven : ωEven ∈ fullOrthogInvSubmodule N q := fun k hk ↦ AlternatingMap.ext fun v ↦ by
    have h1 := AlternatingMap.congr_fun (hω_act k hk) v
    have h2 := AlternatingMap.congr_fun (hωR_act k hk) v
    simp only [AlternatingMap.compLinearMap_apply] at h1 h2
    change (2⁻¹ : ℝ) * (ω (fun s ↦ weylUnitaryConjCartanReal N k hk (v s)) +
        ωR (fun s ↦ weylUnitaryConjCartanReal N k hk (v s))) = (2⁻¹ : ℝ) * (ω v + ωR v)
    rw [h1, h2]; split_ifs <;> ring
  have hOdd : ωOdd ∈ antiOrthogInvSubmodule N q := fun k hk ↦ AlternatingMap.ext fun v ↦ by
    have h1 := AlternatingMap.congr_fun (hω_act k hk) v
    have h2 := AlternatingMap.congr_fun (hωR_act k hk) v
    simp only [AlternatingMap.compLinearMap_apply] at h1 h2
    change (2⁻¹ : ℝ) * (ω (fun s ↦ weylUnitaryConjCartanReal N k hk (v s)) -
        ωR (fun s ↦ weylUnitaryConjCartanReal N k hk (v s))) = k.det * ((2⁻¹ : ℝ) * (ω v - ωR v))
    rw [h1, h2]
    rcases sq_eq_one_iff.mp (orthog_det_sq_eq_one hk) with hdet | hdet
    · simp [hdet]
    · simp only [hdet, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; ring
  rw [show ω = ωEven + ωOdd from AlternatingMap.ext fun v ↦ by
    simp only [ωEven, ωOdd, add_apply, smul_apply, sub_apply, smul_eq_mul]; ring]
  exact Submodule.add_mem_sup hEven hOdd

/-! ### 2. Symmetric Matrix Units, Permutation Matrices, and Multigraph Degrees -/

/-- Symmetric elementary matrix $S_{a,b} = E_{a,b} + E_{b,a}$ (`\label{def:br-ote-units}`). -/
@[expose] def symmUnit {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single a b 1 + Matrix.single b a 1

/-- Formula expressing `symmUnit a b` as a sum of two matrix units. -/
theorem symmUnit_eq_single_add {N : ℕ} (a b : Fin N) :
    symmUnit a b = Matrix.single a b 1 + Matrix.single b a 1 := rfl

/-- Symmetry in the indices of `symmUnit`. -/
theorem symmUnit_comm {N : ℕ} (a b : Fin N) : symmUnit a b = symmUnit b a := add_comm _ _

/-- Every `symmUnit a b` is a symmetric matrix. -/
@[simp] theorem symmUnit_transpose {N : ℕ} (a b : Fin N) : (symmUnit a b)ᵀ = symmUnit a b := by
  ext x y; simp [symmUnit, Matrix.single_apply, add_comm, and_comm]

/-- Every entry of `symmUnit a b` is nonnegative. -/
theorem symmUnit_nonneg {N : ℕ} (a b x y : Fin N) : 0 ≤ symmUnit a b x y := by
  simp only [symmUnit, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> norm_num

/-- Support characterization of `symmUnit a b`. -/
theorem symmUnit_apply_ne_zero_iff {N : ℕ} (a b x y : Fin N) :
    symmUnit a b x y ≠ 0 ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [symmUnit, Matrix.add_apply, Matrix.single_apply]
  constructor
  · intro h
    by_cases h1 : a = x ∧ b = y; · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
    by_cases h2 : b = x ∧ a = y; · exact Or.inr ⟨h2.1.symm, h2.2.symm⟩
    simp [h1, h2] at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> by_cases h : x = y <;> simp [h]

private theorem single_mul_ne {N : ℕ} (i : Fin N) {j k : Fin N} (l : Fin N) (h : j ≠ k) :
    (Matrix.single i j (1 : ℝ)) * Matrix.single k l 1 = 0 := by
  ext x y; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmj : m = j
  · subst hmj; simp [Matrix.single_apply, h.symm]
  · simp [Matrix.single_apply, Ne.symm hmj]

/-- Conjugation action of `coordReflect x` on `symmUnit a b`. -/
theorem coordReflect_conj_symmUnit {N : ℕ} (x a b : Fin N) :
    coordReflect x * symmUnit a b * (coordReflect x)ᵀ =
      ((if a = x then (-1 : ℝ) else 1) * (if b = x then (-1 : ℝ) else 1)) • symmUnit a b := by
  rw [coordReflect_transpose]; ext u v
  simp only [coordReflect, symmUnit, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : a = u ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h2 : b = a ∧ a = b
    · obtain ⟨hba, _⟩ := h2; subst hba; by_cases hbx : b = x <;> simp [hbx]
    · simp only [and_self, ↓reduceIte, h2, add_zero]; ring
  · by_cases h2 : b = u ∧ a = v
    · obtain ⟨rfl, rfl⟩ := h2; simp only [h1, ↓reduceIte, and_self, zero_add]; ring
    · simp [h1, h2]

/-- Permutation matrix $P_\tau$ sending $e_y \mapsto e_{\tau(y)}$ (`\label{def:br-ote-units}`). -/
@[expose] def permMat {N : ℕ} (τ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun x y ↦ if x = τ y then 1 else 0

/-- Every `permMat τ` is orthogonal. -/
theorem permMat_orthog {N : ℕ} (τ : Equiv.Perm (Fin N)) : permMat τ * (permMat τ)ᵀ = 1 := by
  ext x z; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (τ⁻¹ x)]
  · simp only [permMat, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hxz : x = z <;> simp [hxz, Ne.symm]
  · intro y _ hy; simp [permMat, show x ≠ τ y from fun h ↦ hy (by simp [h])]
  · intro habs; exact False.elim (habs (Finset.mem_univ _))

/-- Determinant of `permMat τ` equals `Equiv.Perm.sign τ`. -/
theorem permMat_det {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    (permMat τ).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
  rw [Matrix.det_apply, Finset.sum_eq_single τ]
  · simp [permMat, Units.smul_def]
  · intro ρ _ hρ
    obtain ⟨y, hy⟩ : ∃ y, ρ y ≠ τ y := by
      by_contra hall; push Not at hall; exact hρ (Equiv.ext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ y) (by simp [permMat, hy]), smul_zero]
  · intro habs; exact False.elim (habs (Finset.mem_univ τ))

private theorem permMat_conj_single {N : ℕ} (τ : Equiv.Perm (Fin N)) (a b : Fin N) :
    permMat τ * Matrix.single a b 1 * (permMat τ)ᵀ = Matrix.single (τ a) (τ b) 1 := by
  ext x z; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [permMat, Matrix.of_apply, Matrix.single_apply, and_self, ↓reduceIte, mul_one]
      by_cases hxa : x = τ a <;> by_cases hzb : z = τ b <;> simp [hxa, hzb, Ne.symm]
    · intro k _ hka; simp [hka.symm]
    · intro habs; exact False.elim (habs (Finset.mem_univ a))
  · intro k _ hkb; rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hkb.symm], zero_mul]
  · intro habs; exact False.elim (habs (Finset.mem_univ b))

/-- Conjugation of `symmUnit a b` by `permMat τ` yields `symmUnit (τ a) (τ b)`. -/
theorem permMat_conj_symmUnit {N : ℕ} (τ : Equiv.Perm (Fin N)) (a b : Fin N) :
    permMat τ * symmUnit a b * (permMat τ)ᵀ = symmUnit (τ a) (τ b) := by
  simp only [symmUnit, mul_add, add_mul, permMat_conj_single]

/-- Commutator $[E_{a,u} - E_{u,a}, S_{x,y}]$ for distinct $a \ne u$
(`\label{lem:br-ote-comm-units}`). -/
theorem comm_skew_symmUnit {N : ℕ} {a u : Fin N} (hau : a ≠ u) (x y : Fin N) :
    let K : Matrix (Fin N) (Fin N) ℝ := Matrix.single a u 1 - Matrix.single u a 1
    K * symmUnit x y - symmUnit x y * K =
      (if x = u then symmUnit a y else 0) - (if x = a then symmUnit u y else 0) +
      ((if y = u then symmUnit a x else 0) - (if y = a then symmUnit u x else 0)) := by
  intro K
  have hsingle : ∀ p q : Fin N,
      K * Matrix.single p q 1 - Matrix.single p q 1 * K =
        (if p = u then Matrix.single a q 1 else 0) -
        (if p = a then Matrix.single u q 1 else 0) -
        ((if q = a then Matrix.single p u 1 else 0) -
         (if q = u then Matrix.single p a 1 else 0)) := fun p q ↦ by
    have hmul : ∀ i j k l : Fin N, (Matrix.single i j (1 : ℝ)) * Matrix.single k l 1 =
        if k = j then Matrix.single i l 1 else 0 := fun i j k l ↦ by
      split_ifs with h
      · subst h; simp [Matrix.single_mul_single_same]
      · exact single_mul_ne i l (Ne.symm h)
    have hmul' : ∀ i j k l : Fin N, (Matrix.single i j (1 : ℝ)) * Matrix.single k l 1 =
        if j = k then Matrix.single i l 1 else 0 := fun i j k l ↦ by
      split_ifs with h
      · subst h; simp [Matrix.single_mul_single_same]
      · exact single_mul_ne i l h
    simp only [K, sub_mul, mul_sub, hmul a u p q, hmul u a p q, hmul' p q a u, hmul' p q u a]
  have hsum : K * symmUnit x y - symmUnit x y * K =
      (K * Matrix.single x y 1 - Matrix.single x y 1 * K) +
      (K * Matrix.single y x 1 - Matrix.single y x 1 * K) := by
    simp only [symmUnit, mul_add, add_mul]; abel
  rw [hsum, hsingle x y, hsingle y x]
  by_cases hxu : x = u <;> by_cases hxa : x = a <;>
    by_cases hyu : y = u <;> by_cases hya : y = a
  all_goals first
    | exact False.elim (hau (hxa.symm.trans hxu))
    | exact False.elim (hau (hya.symm.trans hyu))
    | (simp only [hxu, hxa, hyu, hya, hau, hau.symm, ↓reduceIte, symmUnit]; abel)

/-- A real multilinear matrix form invariant under transpose in every slot vanishes identically once
it vanishes on all tuples of `symmUnit` (`\label{lem:br-ote-comm-units}`). -/
theorem multilin_eq_zero_of_symmUnit {N q : ℕ}
    (Ψ : (Fin q → Matrix (Fin N) (Fin N) ℝ) →ₘₗ[ℝ] ℝ)
    (htrans : ∀ A r X, Ψ (Function.update A r Xᵀ) = Ψ (Function.update A r X))
    (hsymm : ∀ (i j : Fin q → Fin N), Ψ (fun r ↦ symmUnit (i r) (j r)) = 0) :
    ∀ A : Fin q → Matrix (Fin N) (Fin N) ℝ, Ψ A = 0 := by
  have hsingle : ∀ idx : Fin q → Fin N × Fin N,
      Ψ (fun r ↦ Matrix.single (idx r).1 (idx r).2 1) = 0 := by
    suffices hstep : ∀ (m : ℕ), m ≤ q → ∀ A : Fin q → Matrix (Fin N) (Fin N) ℝ,
        (∀ r : Fin q, m ≤ r.1 → ∃ a b : Fin N, A r = symmUnit a b) →
        (∀ r : Fin q, r.1 < m → ∃ a b : Fin N, A r = Matrix.single a b 1) → Ψ A = 0 from
      fun idx ↦ hstep q le_rfl (fun r ↦ Matrix.single (idx r).1 (idx r).2 1)
        (fun r hr ↦ False.elim (by omega)) (fun r _ ↦ ⟨(idx r).1, (idx r).2, rfl⟩)
    intro m; induction m with
    | zero =>
      intro _ A hA _
      choose i j hij using fun r : Fin q ↦ hA r (Nat.zero_le _)
      rw [show A = fun r ↦ symmUnit (i r) (j r) from funext hij]; exact hsymm i j
    | succ m ih =>
      intro hm A hhi hlo
      let r₀ : Fin q := ⟨m, hm⟩
      obtain ⟨a, b, hab⟩ := hlo r₀ (Nat.lt_succ_self m)
      have hupd_eq : Ψ (Function.update A r₀ (Matrix.single b a 1)) = Ψ A := by
        have ht : (Matrix.single a b (1 : ℝ))ᵀ = Matrix.single b a 1 := by simp
        rw [← ht, htrans, ← hab, Function.update_eq_self]
      have hsum : Ψ (Function.update A r₀ (symmUnit a b)) = Ψ A + Ψ A := by
        rw [symmUnit, Ψ.map_update_add, hupd_eq, ← hab, Function.update_eq_self]
      have hzero : Ψ (Function.update A r₀ (symmUnit a b)) = 0 := by
        refine ih (by omega) _ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · by_cases hrr : r = r₀
          · subst hrr; exact ⟨a, b, Function.update_self r₀ _ A⟩
          · rw [Function.update_of_ne hrr]
            have hne : r.1 ≠ m := Fin.val_ne_of_ne hrr
            exact hhi r (by omega)
        · have hrr : r ≠ r₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hr
          rw [Function.update_of_ne hrr]; exact hlo r (by omega)
      linarith
  suffices hstep : ∀ (m : ℕ), m ≤ q → ∀ A : Fin q → Matrix (Fin N) (Fin N) ℝ,
      (∀ r : Fin q, m ≤ r.1 → ∃ p : Fin N × Fin N, A r = Matrix.single p.1 p.2 1) → Ψ A = 0 from
    fun A ↦ hstep q le_rfl A fun _ hr ↦ False.elim (by omega)
  intro m; induction m with
  | zero =>
    intro _ A hA
    choose idx hidx using fun r : Fin q ↦ hA r (Nat.zero_le _)
    rw [show A = fun r ↦ Matrix.single (idx r).1 (idx r).2 1 from funext hidx]; exact hsingle idx
  | succ m ih =>
    intro hm A hA
    let r₀ : Fin q := ⟨m, hm⟩
    have hexp : A r₀ = ∑ p : Fin N × Fin N, A r₀ p.1 p.2 • Matrix.single p.1 p.2 1 := by
      ext x y; rw [Matrix.sum_apply, Finset.sum_eq_single (x, y)]
      · simp
      · intro p _ hp; simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        split_ifs with h
        · exact False.elim (hp (Prod.ext h.1 h.2))
        · rw [mul_zero]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    conv_lhs => rw [← Function.update_eq_self r₀ A, hexp]
    rw [Ψ.map_update_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Ψ.map_update_smul, RingHom.id_apply, ih (by omega) _ fun r hr ↦ ?_, smul_zero]
    by_cases hrr : r = r₀
    · subst hrr; exact ⟨p, Function.update_self r₀ _ A⟩
    · rw [Function.update_of_ne hrr]
      have hne : r.1 ≠ m := Fin.val_ne_of_ne hrr
      exact hA r (by omega)

/-- Vertex degree of `x` in the multigraph with edges `(i r, j r)` (`\label{def:br-ote-units}`). -/
@[expose] def edgeDeg {N q : ℕ} (i j : Fin q → Fin N) (x : Fin N) : ℕ :=
  (Finset.univ.filter fun r ↦ i r = x).card + (Finset.univ.filter fun r ↦ j r = x).card

/-- Vertex support of the multigraph with edges `(i r, j r)` (`\label{def:br-ote-units}`). -/
@[expose] def edgeVerts {N q : ℕ} (i j : Fin q → Fin N) : Finset (Fin N) :=
  Finset.univ.image i ∪ Finset.univ.image j

/-- Membership characterization of `edgeVerts`. -/
theorem mem_edgeVerts_iff {N q : ℕ} (i j : Fin q → Fin N) (x : Fin N) :
    x ∈ edgeVerts i j ↔ ∃ r : Fin q, i r = x ∨ j r = x := by
  simp only [edgeVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨r, hr⟩ ↦ ⟨r, Or.inl hr⟩) (fun ⟨r, hr⟩ ↦ ⟨r, Or.inr hr⟩),
    fun ⟨r, hr⟩ ↦ hr.elim (fun h ↦ Or.inl ⟨r, h⟩) (fun h ↦ Or.inr ⟨r, h⟩)⟩

/-- Positivity of `edgeDeg` characterizes membership in `edgeVerts`. -/
theorem edgeDeg_pos_iff {N q : ℕ} (i j : Fin q → Fin N) (x : Fin N) :
    0 < edgeDeg i j x ↔ x ∈ edgeVerts i j := by
  rw [edgeDeg, add_pos_iff, Finset.card_pos, Finset.card_pos, mem_edgeVerts_iff]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨r, hr⟩ ↦ ⟨r, Or.inl hr⟩) (fun ⟨r, hr⟩ ↦ ⟨r, Or.inr hr⟩),
    fun ⟨r, hr⟩ ↦ hr.elim (fun h ↦ Or.inl ⟨r, h⟩) (fun h ↦ Or.inr ⟨r, h⟩)⟩

/-- Sum expression for the vertex multigraph degree `edgeDeg i j x`. -/
theorem edgeDeg_eq_sum {N q : ℕ} (i j : Fin q → Fin N) (x : Fin N) :
    edgeDeg i j x = ∑ r : Fin q, ((if i r = x then 1 else 0) + (if j r = x then 1 else 0)) := by
  simp only [edgeDeg, Finset.card_filter, ← Finset.sum_add_distrib]

/-- Handshaking lemma: the sum of `edgeDeg` over all vertices equals `2 * q`. -/
theorem sum_edgeDeg {N q : ℕ} (i j : Fin q → Fin N) :
    ∑ x : Fin N, edgeDeg i j x = 2 * q := by
  simp only [edgeDeg, Finset.sum_add_distrib]
  have h1 : ∀ f : Fin q → Fin N, ∑ x : Fin N, (Finset.univ.filter fun r ↦ f r = x).card = q := by
    intro f
    have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin N))) (fun _ _ ↦ Finset.mem_univ _)
    simpa using hcard.symm
  rw [h1 i, h1 j]; omega

private theorem sum_edgeDeg_verts {N q : ℕ} (i j : Fin q → Fin N) :
    ∑ x ∈ edgeVerts i j, edgeDeg i j x = 2 * q := by
  rw [← sum_edgeDeg i j]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  have h0 : ¬ 0 < edgeDeg i j x := mt (edgeDeg_pos_iff i j x).mp hx; omega

/-- Product of reflection eigenvalues across `Fin q` equals `(-1) ^ (edgeDeg i j x)`. -/
theorem prod_coordReflect_sign {N q : ℕ} (i j : Fin q → Fin N) (x : Fin N) :
    (∏ r : Fin q, ((if i r = x then (-1 : ℝ) else 1) * (if j r = x then (-1 : ℝ) else 1))) =
      (-1 : ℝ) ^ (edgeDeg i j x) := by
  rw [Finset.prod_mul_distrib, edgeDeg, pow_add]
  have h1 : ∀ f : Fin q → Fin N,
      (∏ r : Fin q, (if f r = x then (-1 : ℝ) else 1)) =
        (-1 : ℝ) ^ (Finset.univ.filter fun r ↦ f r = x).card := fun f ↦ by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h1 i, h1 j]

private theorem symmUnit_parity_even_vanish {N q : ℕ}
    (Φ : (Fin q → Matrix (Fin N) (Fin N) ℝ) →ₘₗ[ℝ] ℝ)
    (hO : ∀ k : Matrix (Fin N) (Fin N) ℝ, k * kᵀ = 1 →
      ∀ A, Φ (fun r ↦ k * A r * kᵀ) = Φ A)
    {i j : Fin q → Fin N} {x : Fin N} (hodd : Odd (edgeDeg i j x)) :
    Φ (fun r ↦ symmUnit (i r) (j r)) = 0 := by
  have h1 := hO (coordReflect x) (coordReflect_orthog x) (fun r ↦ symmUnit (i r) (j r))
  simp only [coordReflect_conj_symmUnit] at h1
  rw [Φ.map_smul_univ] at h1
  simp only [RingHom.id_apply, prod_coordReflect_sign, hodd.neg_one_pow, neg_one_smul] at h1
  linarith

/-! ### 3. Full $\mathrm{O}(N)$-Invariant Trace Exhaustion ($q \le N$) -/

private def symmProjMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun X := (2⁻¹ : ℝ) • (X + Xᵀ)
  map_add' X Y := by rw [Matrix.transpose_add, smul_add]; ext u v; simp; ring
  map_smul' c X := by rw [Matrix.transpose_smul, ← smul_add, smul_comm]; rfl

private theorem symmProjMat_transpose {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    symmProjMat N Xᵀ = symmProjMat N X := by
  change (2⁻¹ : ℝ) • (Xᵀ + (Xᵀ)ᵀ) = (2⁻¹ : ℝ) • (X + Xᵀ)
  rw [Matrix.transpose_transpose, add_comm]

private theorem symmProjMat_of_isSymm {N : ℕ} {X : Matrix (Fin N) (Fin N) ℝ} (hX : Xᵀ = X) :
    symmProjMat N X = X := by
  change (2⁻¹ : ℝ) • (X + Xᵀ) = X
  rw [hX, ← two_smul ℝ X, smul_smul]; norm_num

private theorem symmProjMat_conj_orthog {N : ℕ} {k : Matrix (Fin N) (Fin N) ℝ}
    (X : Matrix (Fin N) (Fin N) ℝ) :
    symmProjMat N (k * X * kᵀ) = k * symmProjMat N X * kᵀ := by
  change (2⁻¹ : ℝ) • (k * X * kᵀ + (k * X * kᵀ)ᵀ) = k * ((2⁻¹ : ℝ) • (X + Xᵀ)) * kᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc k Xᵀ kᵀ, ← add_mul, ← mul_add, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc]

private def symPermTraceForm (N q : ℕ) (σ : Equiv.Perm (Fin q)) :
    (Fin q → Matrix (Fin N) (Fin N) ℝ) →ₘₗ[ℝ] ℝ :=
  (permTraceForm ℝ N q σ).compLinearMap fun _ ↦ symmProjMat N

private theorem symPermTraceForm_symmUnit {N q : ℕ} (σ : Equiv.Perm (Fin q))
    (i j : Fin q → Fin N) :
    symPermTraceForm N q σ (fun r ↦ symmUnit (i r) (j r)) =
      permTraceForm ℝ N q σ (fun r ↦ symmUnit (i r) (j r)) := by
  simp only [symPermTraceForm, MultilinearMap.compLinearMap_apply]
  exact congrArg (permTraceForm ℝ N q σ)
    (funext fun r ↦ symmProjMat_of_isSymm (symmUnit_transpose (i r) (j r)))

private theorem permTraceForm_orthog_inv {N q : ℕ} (σ : Equiv.Perm (Fin q))
    (k : Matrix (Fin N) (Fin N) ℝ) (hk : k * kᵀ = 1)
    (A : Fin q → Matrix (Fin N) (Fin N) ℝ) :
    permTraceForm ℝ N q σ (fun r ↦ k * A r * kᵀ) = permTraceForm ℝ N q σ A := by
  have h1 : ∀ f : Fin q → Fin N,
      (∏ r : Fin q, (k * A r * kᵀ) (f r) (f (σ r))) =
        ∑ g : Fin q → Fin N, ∑ h : Fin q → Fin N,
          ∏ r : Fin q, k (f r) (g r) * A r (g r) (h r) * k (f (σ r)) (h r) := fun f ↦ by
    have hmul : ∀ r : Fin q, (k * A r * kᵀ) (f r) (f (σ r)) =
        ∑ g : Fin N, ∑ h : Fin N, k (f r) g * A r g h * k (f (σ r)) h := fun r ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hmul, Fintype.prod_sum]
  rw [permTraceForm_apply, permTraceForm_apply]
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
  have hinner : ∀ (g h : Fin q → Fin N),
      (∑ f : Fin q → Fin N,
        ∏ r : Fin q, k (f r) (g r) * A r (g r) (h r) * k (f (σ r)) (h r)) =
      (∏ r : Fin q, A r (g r) (h r)) *
        (∏ r : Fin q, (kᵀ * k) (g r) (h (σ⁻¹ r))) := fun g h ↦ by
    have hre : ∀ f : Fin q → Fin N,
        (∏ r : Fin q, k (f r) (g r) * A r (g r) (h r) * k (f (σ r)) (h r)) =
        (∏ r : Fin q, A r (g r) (h r)) *
          (∏ r : Fin q, k (f r) (g r) * k (f r) (h (σ⁻¹ r))) := fun f ↦ by
      have hsplit : (∏ r : Fin q, k (f r) (g r) * A r (g r) (h r) * k (f (σ r)) (h r)) =
          (∏ r : Fin q, A r (g r) (h r)) *
            ((∏ r : Fin q, k (f r) (g r)) * (∏ r : Fin q, k (f (σ r)) (h r))) := by
        simp only [Finset.prod_mul_distrib]; ring
      rw [hsplit]; congr 1
      have hshift : (∏ r : Fin q, k (f (σ r)) (h r)) = ∏ r : Fin q, k (f r) (h (σ⁻¹ r)) :=
        Fintype.prod_equiv σ _ _ fun r ↦ by simp
      rw [hshift, ← Finset.prod_mul_distrib]
    simp_rw [hre, ← Finset.mul_sum]; congr 1
    have hprod : (∏ r : Fin q, (kᵀ * k) (g r) (h (σ⁻¹ r))) =
        ∏ r : Fin q, ∑ x : Fin N, k x (g r) * k x (h (σ⁻¹ r)) :=
      Finset.prod_congr rfl fun r _ ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hprod, Fintype.prod_sum]
  simp_rw [hinner]
  have hk' : kᵀ * k = 1 := mul_eq_one_comm.mp hk
  have hprod_one : ∀ g h : Fin q → Fin N,
      (∏ r : Fin q, (kᵀ * k) (g r) (h (σ⁻¹ r))) =
        if h = fun r ↦ g (σ r) then 1 else 0 := fun g h ↦ by
    split_ifs with hh
    · subst hh
      exact Finset.prod_eq_one fun r _ ↦ by
        rw [hk']; change (1 : Matrix (Fin N) (Fin N) ℝ) (g r) (g ((σ * σ⁻¹) r)) = 1
        rw [mul_inv_cancel, Equiv.Perm.one_apply]; exact Matrix.one_apply_eq _
    · obtain ⟨r, hr⟩ : ∃ r, h r ≠ g (σ r) := by
        by_contra hall; push Not at hall; exact hh (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ (σ r)) <| by
        rw [hk']; change (1 : Matrix (Fin N) (Fin N) ℝ) (g (σ r)) (h ((σ⁻¹ * σ) r)) = 0
        rw [inv_mul_cancel, Equiv.Perm.one_apply]; exact Matrix.one_apply_ne (Ne.symm hr)
  simp_rw [hprod_one]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single (fun r ↦ g (σ r))] <;> simp +contextual

private theorem symPermTraceForm_orthog_inv {N q : ℕ} (σ : Equiv.Perm (Fin q))
    (k : Matrix (Fin N) (Fin N) ℝ) (hk : k * kᵀ = 1)
    (A : Fin q → Matrix (Fin N) (Fin N) ℝ) :
    symPermTraceForm N q σ (fun r ↦ k * A r * kᵀ) = symPermTraceForm N q σ A := by
  simp only [symPermTraceForm, MultilinearMap.compLinearMap_apply, symmProjMat_conj_orthog]
  exact permTraceForm_orthog_inv σ k hk (fun r ↦ symmProjMat N (A r))

private theorem exists_perm_pos_of_deg_two {N q : ℕ} {i j : Fin q → Fin N}
    (hdeg : ∀ x ∈ edgeVerts i j, edgeDeg i j x = 2) :
    ∃ ρ : Equiv.Perm (Fin q), 0 < permTraceForm ℝ N q ρ (fun r ↦ symmUnit (i r) (j r)) := by
  classical
  let endpt : Fin q × Bool → Fin N := fun p ↦ if p.2 then j p.1 else i p.1
  have hfib_card : ∀ x ∈ edgeVerts i j, (Finset.univ.filter fun p ↦ endpt p = x).card = 2 := by
    intro x hx
    have hsplit : (Finset.univ.filter fun p : Fin q × Bool ↦ endpt p = x) =
        ((Finset.univ.filter fun r ↦ i r = x).image fun r ↦ (r, false)) ∪
        ((Finset.univ.filter fun r ↦ j r = x).image fun r ↦ (r, true)) := by
      ext ⟨r, b⟩; cases b <;> simp [endpt]
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
      Finset.card_image_of_injective]
    · exact hdeg x hx
    · intro a b h; exact congrArg Prod.fst h
    · intro a b h; exact congrArg Prod.fst h
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨r₂, _, h2⟩ := Finset.mem_image.mp hp2
      exact Bool.noConfusion (congrArg Prod.snd h2)
  have hmate_ex : ∀ p : Fin q × Bool, ∃! p', p' ≠ p ∧ endpt p' = endpt p := fun p ↦ by
    have hx : endpt p ∈ edgeVerts i j := by
      rw [mem_edgeVerts_iff]; cases hb : p.2 <;> [exact ⟨p.1, Or.inl (by simp [endpt, hb])⟩;
        exact ⟨p.1, Or.inr (by simp [endpt, hb])⟩]
    have hc_er : ((Finset.univ.filter fun q' ↦ endpt q' = endpt p).erase p).card = 1 := by
      rw [Finset.card_erase_of_mem (by simp), hfib_card (endpt p) hx]
    obtain ⟨p', hp'⟩ := Finset.card_eq_one.mp hc_er
    refine ⟨p', ?_, fun y hy ↦ Finset.mem_singleton.mp (hp' ▸
      Finset.mem_erase.mpr ⟨hy.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩)⟩
    obtain ⟨hne, hf⟩ := Finset.mem_erase.mp (hp' ▸ Finset.mem_singleton_self p')
    exact ⟨hne, (Finset.mem_filter.mp hf).2⟩
  choose mate hmate_spec hmate_uniq using hmate_ex
  have hmate_inv : ∀ p, mate (mate p) = p := fun p ↦
    (hmate_uniq (mate p) p ⟨(hmate_spec p).1.symm, (hmate_spec p).2.symm⟩).symm
  let mateE : Equiv.Perm (Fin q × Bool) := ⟨mate, mate, hmate_inv, hmate_inv⟩
  let flipE : Equiv.Perm (Fin q × Bool) :=
    ⟨fun p ↦ (p.1, !p.2), fun p ↦ (p.1, !p.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  let step : Equiv.Perm (Fin q × Bool) := mateE * flipE
  have hf2 : ∀ x, flipE (flipE x) = x := fun ⟨_, _⟩ ↦ by simp [flipE]
  have hstep_ord : 1 ≤ orderOf step ∧ step ^ orderOf step = 1 :=
    ⟨Nat.pos_of_ne_zero (orderOf_ne_zero_iff.mpr (isOfFinOrder_of_finite step)),
      pow_orderOf_eq_one step⟩
  have hinv_pow : ∀ n : ℕ, step⁻¹ ^ n = step ^ (n * (orderOf step - 1)) := fun n ↦ by
    rw [inv_pow]; apply mul_left_cancel (a := step ^ n); rw [mul_inv_cancel, ← pow_add]
    have hmul : n + n * (orderOf step - 1) = orderOf step * n := by
      cases hk : orderOf step with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, pow_mul, hstep_ord.2, one_pow]
  have hconj_step : ∀ n : ℕ, ∀ p, flipE ((step ^ n) p) = (step⁻¹ ^ n) (flipE p) := by
    have h1 : ∀ z, flipE (step z) = step⁻¹ (flipE z) := fun z ↦ by
      have hm : mateE⁻¹ = mateE := Equiv.ext fun x ↦ mateE.injective (by simp [mateE, hmate_inv])
      have hf : flipE⁻¹ = flipE := Equiv.ext fun x ↦ flipE.injective (by simp [hf2])
      rw [show step⁻¹ = flipE * mateE by rw [_root_.mul_inv_rev, hm, hf]]; rfl
    intro n; induction n with
    | zero => intro p; rfl
    | succ n ih => intro p; rw [pow_succ', Equiv.Perm.mul_apply, h1, ih, ← Equiv.Perm.mul_apply,
        ← pow_succ']
  have hflip_not_orbit : ∀ (p : Fin q × Bool) (n : ℕ), (step ^ n) p ≠ flipE p := by
    intro p n h
    rcases Nat.even_or_odd n with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have hfix : flipE ((step ^ c) p) = (step ^ c) p := by
        rw [hconj_step c p, inv_pow]
        apply (step ^ c).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          ← Equiv.Perm.mul_apply, ← pow_add]
        exact h.symm
      have hne : (!((step ^ c) p).2) = ((step ^ c) p).2 := congrArg Prod.snd hfix
      cases hb : ((step ^ c) p).2 <;> simp [hb] at hne
    · have hfix : mateE (flipE ((step ^ c) p)) = flipE ((step ^ c) p) := by
        have h1 : (step ^ (c + 1)) p = flipE ((step ^ c) p) := by
          rw [hconj_step c p, inv_pow]
          apply (step ^ c).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show c + (c + 1) = 2 * c + 1 by omega, h,
            ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        have h2 : step ((step ^ c) p) = flipE ((step ^ c) p) := by simpa [pow_succ'] using h1
        exact h2
      exact (hmate_spec (flipE ((step ^ c) p))).1 hfix
  let orb (p : Fin q × Bool) : Finset (Fin q × Bool) :=
    Finset.univ.filter fun y ↦ ∃ n : ℕ, (step ^ n) p = y
  have horb_mem : ∀ p, p ∈ orb p := fun p ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩
  have horb_step : ∀ p y, y ∈ orb p ↔ step y ∈ orb p := fun p y ↦ by
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨n, h⟩ ↦ ⟨n + 1, by rw [← h, pow_succ', Equiv.Perm.mul_apply]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n + (orderOf step - 1), step.injective ?_⟩⟩
    rw [← Equiv.Perm.mul_apply, ← pow_succ',
      show n + (orderOf step - 1) + 1 = n + orderOf step by omega,
      pow_add, hstep_ord.2, mul_one, hn]
  have horb_eq : ∀ p y, y ∈ orb p → orb y = orb p := fun p y hy ↦ by
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hy).2
    ext z; simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨n, h⟩ ↦ ⟨n + m, by rw [← h, pow_add, Equiv.Perm.mul_apply]⟩,
      fun ⟨n, h⟩ ↦ ⟨n + m * (orderOf step - 1), ?_⟩⟩
    rw [← h, pow_add, ← hinv_pow, inv_pow, ← Equiv.Perm.mul_apply, mul_assoc, inv_mul_cancel,
      mul_one]
  have horb_flip : ∀ p, orb (flipE p) = (orb p).image flipE := fun p ↦ by
    ext z; simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨n, h⟩ ↦ ⟨(step⁻¹ ^ n) p, ⟨n * (orderOf step - 1), by rw [← hinv_pow]⟩,
        flipE.injective (by rw [hf2, ← h, hconj_step n, hf2])⟩,
      fun ⟨y, ⟨n, hy⟩, hz⟩ ↦ ⟨n * (orderOf step - 1), by rw [← hz, ← hy, hconj_step n p, hinv_pow]⟩⟩
  have horb_ne_flip : ∀ p, orb p ≠ orb (flipE p) := fun p h ↦ by
    obtain ⟨n, hn⟩ := (Finset.mem_filter.mp (h ▸ horb_mem (flipE p))).2
    exact hflip_not_orbit p n hn
  let key : Fin q × Bool → ℕ := fun p ↦ 2 * p.1.1 + if p.2 then 1 else 0
  have hkey_inj : Function.Injective key := fun ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h ↦ by
    cases b₁ <;> cases b₂ <;> simp [key] at h <;>
      first | exact Prod.ext (Fin.ext (by omega)) rfl | omega
  let orbMin (p : Fin q × Bool) : ℕ :=
    ((orb p).image key).min' (Finset.Nonempty.image ⟨p, horb_mem p⟩ key)
  have horbMin_ne : ∀ p, orbMin p ≠ orbMin (flipE p) := fun p h ↦ by
    obtain ⟨y₁, hy₁, hk₁⟩ := Finset.mem_image.mp (Finset.min'_mem ((orb p).image key) _)
    have h2 : orbMin (flipE p) ∈ (orb (flipE p)).image key :=
      Finset.min'_mem ((orb (flipE p)).image key) _
    obtain ⟨y₂, hy₂, hk₂⟩ := Finset.mem_image.mp (h ▸ h2)
    obtain rfl : y₁ = y₂ := hkey_inj (hk₁.trans hk₂.symm)
    exact horb_ne_flip p ((horb_eq p y₁ hy₁).symm.trans (horb_eq (flipE p) y₁ hy₂))
  let chosen (p : Fin q × Bool) : Prop := orbMin p < orbMin (flipE p)
  have hchosen_step : ∀ p, chosen (step p) ↔ chosen p := fun p ↦ by
    have h1 : orb (step p) = orb p := horb_eq p (step p) ((horb_step p p).mp (horb_mem p))
    simp only [chosen, orbMin, horb_flip, h1]
  have hchosen_xor : ∀ p, chosen p ↔ ¬ chosen (flipE p) := fun p ↦ by
    simp only [chosen, hf2]; have := horbMin_ne p; omega
  let b_fn (r : Fin q) : Bool := if chosen (r, false) then false else true
  have hb_chosen : ∀ r, chosen (r, b_fn r) := fun r ↦ by
    dsimp only [b_fn]; split_ifs with h; exacts [h, (hchosen_xor (r, true)).mpr h]
  have hb_unique : ∀ r b, chosen (r, b) → b = b_fn r := fun r b h ↦ by
    cases b
    · simp [b_fn, h]
    · simp [b_fn, show ¬ chosen (r, false) from fun h0 ↦ (hchosen_xor (r, false)).mp h0 h]
  let ρ_fn (r : Fin q) : Fin q := (step (r, b_fn r)).1
  have hstep_b : ∀ r, step (r, b_fn r) = (ρ_fn r, b_fn (ρ_fn r)) := fun r ↦
    Prod.ext rfl (hb_unique _ _ ((hchosen_step _).mpr (hb_chosen r)))
  let ρ : Equiv.Perm (Fin q) := Equiv.ofBijective ρ_fn
    ((Fintype.bijective_iff_injective_and_card ρ_fn).mpr ⟨fun r₁ r₂ h ↦
      congrArg Prod.fst (step.injective ((hstep_b r₁).trans (h ▸ (hstep_b r₂).symm))), rfl⟩)
  refine ⟨ρ, ?_⟩
  rw [permTraceForm_apply]
  refine Finset.sum_pos' (fun g _ ↦ Finset.prod_nonneg fun r _ ↦ symmUnit_nonneg _ _ _ _)
    ⟨fun r ↦ endpt (r, b_fn r), Finset.mem_univ _, Finset.prod_pos fun r _ ↦ ?_⟩
  have hne : symmUnit (i r) (j r) (endpt (r, b_fn r)) (endpt (ρ r, b_fn (ρ r))) ≠ 0 := by
    have hfr : endpt (ρ r, b_fn (ρ r)) = endpt (r, !b_fn r) := by
      change endpt (ρ_fn r, b_fn (ρ_fn r)) = endpt (r, !b_fn r)
      rw [← hstep_b r]; exact (hmate_spec (flipE (r, b_fn r))).2
    rw [symmUnit_apply_ne_zero_iff, hfr]; cases b_fn r <;> simp [endpt]
  exact lt_of_le_of_ne (symmUnit_nonneg _ _ _ _) hne.symm

private theorem exists_permMat_conj_of_permTraceForm_ne_zero {N q : ℕ}
    {i j : Fin q → Fin N} (hdeg : ∀ x ∈ edgeVerts i j, edgeDeg i j x = 2)
    {i₀ : Fin q → Fin N} (hi₀ : Function.Injective i₀) {ρ : Equiv.Perm (Fin q)}
    (hne : permTraceForm ℝ N q ρ (fun r ↦ symmUnit (i r) (j r)) ≠ 0) :
    ∃ τ : Equiv.Perm (Fin N), ∀ r : Fin q,
      permMat τ * symmUnit (i₀ r) (i₀ (ρ r)) * (permMat τ)ᵀ = symmUnit (i r) (j r) := by
  classical
  rw [permTraceForm_apply] at hne
  obtain ⟨f, _, hf_prod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hf_match : ∀ r : Fin q, (f r = i r ∧ f (ρ r) = j r) ∨ (f r = j r ∧ f (ρ r) = i r) := by
    intro r
    exact (symmUnit_apply_ne_zero_iff _ _ _ _).mp fun h0 ↦
      hf_prod (Finset.prod_eq_zero (Finset.mem_univ r) h0)
  have hf_deg : ∀ x : Fin N, 2 * (Finset.univ.filter fun r ↦ f r = x).card = edgeDeg i j x := by
    intro x
    have hshift : (Finset.univ.filter fun r ↦ f (ρ r) = x).card =
        (Finset.univ.filter fun r ↦ f r = x).card :=
      Finset.card_bij (fun r _ ↦ ρ r) (fun r hr ↦ by simpa using hr)
        (fun _ _ _ _ h ↦ ρ.injective h)
        (fun r hr ↦ ⟨ρ⁻¹ r, by simpa using hr, ρ.apply_symm_apply r⟩)
    rw [two_mul]
    conv_lhs => arg 2; rw [← hshift]
    rw [edgeDeg]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases hf_match r with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [add_comm]
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have hmem : f r₁ ∈ edgeVerts i j := by
      rw [mem_edgeVerts_iff]; rcases hf_match r₁ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨r₁, Or.inl h1.symm⟩
      · exact ⟨r₁, Or.inr h1.symm⟩
    have hc1 : (Finset.univ.filter fun r ↦ f r = f r₁).card = 1 := by
      have := hf_deg (f r₁); rw [hdeg _ hmem] at this; omega
    have hsub : ({r₁, r₂} : Finset (Fin q)) ⊆ Finset.univ.filter fun r ↦ f r = f r₁ := by
      intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr2
      · simp
      · rw [Finset.mem_singleton.mp hr2]; simp [h]
    by_contra hne_r
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne_r, hc1] at hle; omega
  let S₁ : Finset (Fin N) := Finset.univ.image i₀
  let S₂ : Finset (Fin N) := Finset.univ.image f
  have hS₁ : S₁.card = q := by rw [Finset.card_image_of_injective _ hi₀]; simp
  have hS₂ : S₂.card = q := by rw [Finset.card_image_of_injective _ hf_inj]; simp
  let eC : {x : Fin N // x ∉ S₁} ≃ {x : Fin N // x ∉ S₂} := Fintype.equivOfCardEq <| by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS₁, hS₂]
  let eI₁ : Fin q ≃ {x : Fin N // x ∈ S₁} := Equiv.ofBijective
    (fun r ↦ ⟨i₀ r, Finset.mem_image_of_mem i₀ (Finset.mem_univ r)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hi₀ (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe, hS₁]⟩)
  let τ_fn (x : Fin N) : Fin N :=
    if hx : x ∈ S₁ then f (eI₁.symm ⟨x, hx⟩) else (eC ⟨x, hx⟩).1
  let τ : Equiv.Perm (Fin N) := Equiv.ofBijective τ_fn
    ((Fintype.bijective_iff_injective_and_card τ_fn).mpr ⟨fun x y h ↦ by
      dsimp only [τ_fn] at h; split_ifs at h with hx hy
      · exact congrArg Subtype.val (eI₁.symm.injective (hf_inj h))
      · exact False.elim ((eC ⟨y, hy⟩).2 (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)))
      · exact False.elim ((eC ⟨x, hx⟩).2 (h.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)))
      · exact congrArg Subtype.val (eC.injective (Subtype.ext h)), rfl⟩)
  have hτ_on : ∀ r : Fin q, τ (i₀ r) = f r := fun r ↦ by
    have hm : i₀ r ∈ S₁ := Finset.mem_image_of_mem i₀ (Finset.mem_univ r)
    change τ_fn (i₀ r) = f r; simp only [τ_fn, hm, ↓reduceDIte]
    exact congrArg f (eI₁.symm_apply_apply r)
  refine ⟨τ, fun r ↦ ?_⟩
  rw [permMat_conj_symmUnit, hτ_on r, hτ_on (ρ r)]
  rcases hf_match r with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, symmUnit_comm]

/-- Helper for the inductive step: if `edgeDeg i₁ j₁ a ≥ 4` and we replace two occurrences of `a`
(one at `r₀` and one at `r ≠ r₀`, or both at `r₀`) by `u`, vertex `a` remains in `edgeVerts`. -/
private theorem mem_edgeVerts_after_drop_two {N q : ℕ} {i₁ j₁ : Fin q → Fin N} {a : Fin N}
    (ha_deg : 4 ≤ edgeDeg i₁ j₁ a) {r₀ : Fin q}
    {i' j' : Fin q → Fin N} {r : Fin q} (hrr : r ≠ r₀)
    (hother : ∀ s : Fin q, s ≠ r₀ → s ≠ r → i' s = i₁ s ∧ j' s = j₁ s)
    (hcnt : (if i₁ r₀ = a then 1 else 0) + (if j₁ r₀ = a then 1 else 0) +
      ((if i₁ r = a then 1 else 0) + (if j₁ r = a then 1 else 0)) ≤
      3 + (if i' r₀ = a then 1 else 0) + (if j' r₀ = a then 1 else 0) +
      (if i' r = a then 1 else 0) + (if j' r = a then 1 else 0)) :
    a ∈ edgeVerts i' j' := by
  by_cases hnow : i' r₀ = a ∨ j' r₀ = a ∨ i' r = a ∨ j' r = a
  · rw [mem_edgeVerts_iff]
    rcases hnow with h | h | h | h
    exacts [⟨r₀, Or.inl h⟩, ⟨r₀, Or.inr h⟩, ⟨r, Or.inl h⟩, ⟨r, Or.inr h⟩]
  · push Not at hnow
    have hsum_a : edgeDeg i₁ j₁ a =
        ((if i₁ r₀ = a then 1 else 0) + (if j₁ r₀ = a then 1 else 0)) +
        ((if i₁ r = a then 1 else 0) + (if j₁ r = a then 1 else 0)) +
        ∑ s ∈ (Finset.univ.erase r₀).erase r,
          ((if i₁ s = a then 1 else 0) + (if j₁ s = a then 1 else 0)) := by
      simp only [edgeDeg, Finset.card_filter, ← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
        ← Finset.add_sum_erase (Finset.univ.erase r₀) _
          (Finset.mem_erase.mpr ⟨hrr, Finset.mem_univ r⟩)]
      ring
    simp only [hnow.1, hnow.2.1, hnow.2.2.1, hnow.2.2.2, ↓reduceIte, add_zero] at hcnt
    have hrem : 0 < ∑ s ∈ (Finset.univ.erase r₀).erase r,
        ((if i₁ s = a then 1 else 0) + (if j₁ s = a then 1 else 0)) := by omega
    obtain ⟨s, hs, hs_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem.ne'
    obtain ⟨hi_s, hj_s⟩ := hother s (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      (Finset.mem_erase.mp hs).1
    rw [mem_edgeVerts_iff]; refine ⟨s, ?_⟩
    by_cases his : i₁ s = a; · exact Or.inl (hi_s.trans his)
    by_cases hjs : j₁ s = a; · exact Or.inr (hj_s.trans hjs)
    simp [his, hjs] at hs_pos

/-- **Full $\mathrm{O}(N)$-Invariant Exhaustion ($q \le N$)**: every $\mathrm{O}(N)$-invariant
alternating $q$-form on `compactDualCartanSubmodule N` with $q \le N$ belongs to
`orthogTraceSpan N q` (`\label{thm:br-ote-full-orthog}`). -/
theorem fullOrthogInvSubmodule_eq_orthogTraceSpan {N q : ℕ} (hq : q ≤ N) :
    fullOrthogInvSubmodule N q = orthogTraceSpan N q := by
  refine le_antisymm ?_ ?_
  · intro ω hω
    let Φ_alt : Matrix (Fin N) (Fin N) ℝ [⋀^Fin q]→ₗ[ℝ] ℝ :=
      ω.compLinearMap (symmCartanProj N)
    let Φ : (Fin q → Matrix (Fin N) (Fin N) ℝ) →ₘₗ[ℝ] ℝ := Φ_alt.toMultilinearMap
    have hΦ_O : ∀ (k : Matrix (Fin N) (Fin N) ℝ), k * kᵀ = 1 →
        ∀ A, Φ (fun r ↦ k * A r * kᵀ) = Φ A := fun k hk A ↦ by
      simp only [Φ, Φ_alt, AlternatingMap.coe_multilinearMap, AlternatingMap.compLinearMap_apply,
        symmCartanProj_conj_orthog hk]
      exact AlternatingMap.congr_fun (hω k hk) (fun r ↦ symmCartanProj N (A r))
    let i₀ : Fin q → Fin N := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 hq⟩
    have hi₀ : Function.Injective i₀ := fun _ _ h ↦ Fin.ext (by simpa [i₀] using congrArg Fin.val h)
    let A_std : Equiv.Perm (Fin q) → Fin q → Matrix (Fin N) (Fin N) ℝ :=
      fun σ r ↦ symmUnit (i₀ r) (i₀ (σ r))
    let D : Equiv.Perm (Fin q) → ℝ :=
      fun σ ↦ ∑ ρ : Equiv.Perm (Fin q), permTraceForm ℝ N q ρ (A_std σ)
    let c : Equiv.Perm (Fin q) → ℝ := fun σ ↦ Φ (A_std σ) / D σ
    let Ψ : (Fin q → Matrix (Fin N) (Fin N) ℝ) →ₘₗ[ℝ] ℝ :=
      Φ - ∑ σ : Equiv.Perm (Fin q), c σ • symPermTraceForm N q σ
    have hΨ_O : ∀ (k : Matrix (Fin N) (Fin N) ℝ), k * kᵀ = 1 →
        ∀ A, Ψ (fun r ↦ k * A r * kᵀ) = Ψ A := fun k hk A ↦ by
      simp only [Ψ, sub_apply, sum_apply, smul_apply, hΦ_O k hk A,
        symPermTraceForm_orthog_inv _ k hk A]
    have hΨ_lie : ∀ {a u : Fin N}, a ≠ u → ∀ A,
        lieDerivMultilin (Matrix.single a u 1 - Matrix.single u a 1) Ψ A = 0 := fun hau A ↦
      lieDerivMultilin_orthog_eq_zero Ψ (fun k hk _ B ↦ hΨ_O k hk B) hau A
    have hΨ_trans : ∀ A r X, Ψ (Function.update A r Xᵀ) = Ψ (Function.update A r X) := by
      intro A r X
      have h1 : Φ (Function.update A r Xᵀ) = Φ (Function.update A r X) := by
        change ω (fun s ↦ symmCartanProj N (Function.update A r Xᵀ s)) =
          ω (fun s ↦ symmCartanProj N (Function.update A r X s))
        exact congrArg ω (funext fun s ↦ by
          by_cases hsr : s = r
          · subst hsr; simp [symmCartanProj_transpose]
          · simp [hsr])
      have h2 : ∀ σ : Equiv.Perm (Fin q),
          symPermTraceForm N q σ (Function.update A r Xᵀ) =
            symPermTraceForm N q σ (Function.update A r X) := fun σ ↦ by
        simp only [symPermTraceForm, MultilinearMap.compLinearMap_apply]
        exact congrArg (permTraceForm ℝ N q σ) (funext fun s ↦ by
          by_cases hsr : s = r
          · subst hsr; simp [symmProjMat_transpose]
          · simp [hsr])
      simp only [Ψ, sub_apply, sum_apply, smul_apply, h1, h2]
    have hΨ_symm : ∀ (i j : Fin q → Fin N), Ψ (fun r ↦ symmUnit (i r) (j r)) = 0 := by
      suffices hrec : ∀ d : ℕ, ∀ (i j : Fin q → Fin N),
          q - (edgeVerts i j).card ≤ d → Ψ (fun r ↦ symmUnit (i r) (j r)) = 0 from
        fun i j ↦ hrec q i j (Nat.sub_le _ _)
      intro d; induction d with
      | zero =>
        intro i j hd
        by_cases heven : ∀ x : Fin N, Even (edgeDeg i j x)
        · have hge2 : ∀ x ∈ edgeVerts i j, 2 ≤ edgeDeg i j x := fun x hx ↦ by
            have := (edgeDeg_pos_iff i j x).mpr hx; obtain ⟨t, ht⟩ := heven x; omega
          have hcard_le : (edgeVerts i j).card ≤ q := by
            have hlb := Finset.sum_le_sum fun x hx ↦ hge2 x hx
            rw [Finset.sum_const, smul_eq_mul, sum_edgeDeg_verts] at hlb; omega
          have hcard_eq : (edgeVerts i j).card = q := by omega
          have hdeg2 : ∀ x ∈ edgeVerts i j, edgeDeg i j x = 2 := fun x hx ↦ by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun y hy ↦ hge2 y hy)
              ⟨x, hx, lt_of_le_of_ne (hge2 x hx) (Ne.symm hne)⟩
            rw [Finset.sum_const, smul_eq_mul, hcard_eq, sum_edgeDeg_verts] at hlt; omega
          obtain ⟨ρ₀, hρ₀⟩ := exists_perm_pos_of_deg_two hdeg2
          let G : Fin q → Matrix (Fin N) (Fin N) ℝ := fun r ↦ symmUnit (i r) (j r)
          let DG : ℝ := ∑ ρ : Equiv.Perm (Fin q), permTraceForm ℝ N q ρ G
          have hDG_pos : 0 < DG :=
            Finset.sum_pos' (fun ρ _ ↦ by
              rw [permTraceForm_apply]
              exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ symmUnit_nonneg ..)
              ⟨ρ₀, Finset.mem_univ ρ₀, hρ₀⟩
          have hterm : ∀ ρ : Equiv.Perm (Fin q),
              c ρ * permTraceForm ℝ N q ρ G = (Φ G / DG) * permTraceForm ℝ N q ρ G := fun ρ ↦ by
            by_cases hz : permTraceForm ℝ N q ρ G = 0
            · simp [hz]
            · obtain ⟨τ, hτ⟩ := exists_permMat_conj_of_permTraceForm_ne_zero hdeg2 hi₀ hz
              have hΦ_eq : Φ (A_std ρ) = Φ G := by
                rw [← hΦ_O (permMat τ) (permMat_orthog τ) (A_std ρ)]; exact congrArg Φ (funext hτ)
              have hD_eq : D ρ = DG := Finset.sum_congr rfl fun π _ ↦ by
                rw [← permTraceForm_orthog_inv π (permMat τ) (permMat_orthog τ) (A_std ρ)]
                exact congrArg (permTraceForm ℝ N q π) (funext hτ)
              simp only [c, hΦ_eq, hD_eq]
          simp only [Ψ, sub_apply, sum_apply, smul_apply, smul_eq_mul, symPermTraceForm_symmUnit]
          change Φ G - ∑ ρ : Equiv.Perm (Fin q), c ρ * permTraceForm ℝ N q ρ G = 0
          rw [Finset.sum_congr rfl fun ρ _ ↦ hterm ρ, ← Finset.mul_sum]
          change Φ G - (Φ G / DG) * DG = 0; rw [div_mul_cancel₀ _ hDG_pos.ne', sub_self]
        · push Not at heven; obtain ⟨x, hx⟩ := heven; exact symmUnit_parity_even_vanish Ψ hΨ_O hx
      | succ d ih =>
        intro i j hd
        by_cases heven : ∀ x : Fin N, Even (edgeDeg i j x)
        · by_cases hcard_eq : (edgeVerts i j).card = q
          · exact ih i j (by omega)
          · have hge2 : ∀ x ∈ edgeVerts i j, 2 ≤ edgeDeg i j x := fun x hx ↦ by
              have := (edgeDeg_pos_iff i j x).mpr hx; obtain ⟨t, ht⟩ := heven x; omega
            have hcard_lt : (edgeVerts i j).card < q := by
              have hlb := Finset.sum_le_sum fun x hx ↦ hge2 x hx
              rw [Finset.sum_const, smul_eq_mul, sum_edgeDeg_verts] at hlb; omega
            have hex_high : ∃ a ∈ edgeVerts i j, 4 ≤ edgeDeg i j a := by
              by_contra hall; push Not at hall
              have hub : ∑ x ∈ edgeVerts i j, edgeDeg i j x ≤ ∑ x ∈ edgeVerts i j, 2 :=
                Finset.sum_le_sum fun x hx ↦ by
                  have := hall x hx; obtain ⟨t, ht⟩ := heven x; omega
              rw [sum_edgeDeg_verts, Finset.sum_const, smul_eq_mul] at hub; omega
            obtain ⟨a, ha_mem, ha_deg⟩ := hex_high
            have hv_lt_N : (edgeVerts i j).card < (Finset.univ : Finset (Fin N)).card := by
              rw [Finset.card_univ, Fintype.card_fin]; omega
            obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hv_lt_N
            have hau : a ≠ u := fun h ↦ hu_not (h ▸ ha_mem)
            have hu_ij : ∀ r : Fin q, i r ≠ u ∧ j r ≠ u := fun r ↦
              ⟨fun h ↦ hu_not ((mem_edgeVerts_iff i j u).mpr ⟨r, Or.inl h⟩),
               fun h ↦ hu_not ((mem_edgeVerts_iff i j u).mpr ⟨r, Or.inr h⟩)⟩
            obtain ⟨r₀, hr₀⟩ := (mem_edgeVerts_iff i j a).mp ha_mem
            let i₁ : Fin q → Fin N := fun r ↦ if r = r₀ then a else i r
            let j₁ : Fin q → Fin N :=
              fun r ↦ if r = r₀ then (if i r₀ = a then j r₀ else i r₀) else j r
            have hsymm_eq : (fun r ↦ symmUnit (i r) (j r)) =
                fun r ↦ symmUnit (i₁ r) (j₁ r) := funext fun r ↦ by
              by_cases hrr : r = r₀
              · subst hrr; rcases hr₀ with h1 | h2
                · simp [i₁, j₁, h1]
                · by_cases h1 : i r = a <;> simp [i₁, j₁, h1, h2, symmUnit_comm]
              · simp [i₁, j₁, hrr]
            have hdeg_eq : ∀ x, edgeDeg i₁ j₁ x = edgeDeg i j x := fun x ↦ by
              simp only [edgeDeg, Finset.card_filter, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              by_cases hrr : r = r₀
              · subst hrr; rcases hr₀ with h1 | h2
                · simp [i₁, j₁, h1]
                · by_cases h1 : i r = a
                  · simp [i₁, j₁, h1]
                  · simp [i₁, j₁, h1, h2]; omega
              · simp [i₁, j₁, hrr]
            have hverts_eq : edgeVerts i₁ j₁ = edgeVerts i j := by
              ext x; rw [← edgeDeg_pos_iff, ← edgeDeg_pos_iff, hdeg_eq x]
            rw [hsymm_eq]
            have hkill : ∀ (i' j' : Fin q → Fin N),
                insert u (edgeVerts i₁ j₁) ⊆ edgeVerts i' j' →
                Ψ (fun r ↦ symmUnit (i' r) (j' r)) = 0 := fun i' j' hsub ↦ by
              refine ih i' j' ?_
              have hle := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by rwa [hverts_eq]), hverts_eq] at hle; omega
            let i' : Fin q → Fin N := Function.update i₁ r₀ u
            have hlie0 := hΨ_lie hau (fun r ↦ symmUnit (i' r) (j₁ r))
            rw [lieDerivMultilin_def] at hlie0
            have hdeg1_a : 4 ≤ edgeDeg i₁ j₁ a := by rwa [hdeg_eq a]
            have hother : ∀ r : Fin q, r ≠ r₀ →
                Ψ (Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r
                  ((Matrix.single a u 1 - Matrix.single u a 1) * symmUnit (i' r) (j₁ r) -
                    symmUnit (i' r) (j₁ r) * (Matrix.single a u 1 - Matrix.single u a 1))) = 0 := by
              intro r hrr
              rw [comm_skew_symmUnit hau]
              have hir_eq : i' r = i₁ r := Function.update_of_ne hrr u i₁
              have hiu : i' r ≠ u := by rw [hir_eq]; simp [i₁, hrr, (hu_ij r).1]
              have hju : j₁ r ≠ u := by simp [j₁, hrr, (hu_ij r).2]
              simp only [hiu, hju, ↓reduceIte, zero_sub]
              rw [show -(if i' r = a then symmUnit u (j₁ r) else 0) +
                  -(if j₁ r = a then symmUnit u (i' r) else 0) =
                  (-1 : ℝ) • (if i' r = a then symmUnit u (j₁ r) else 0) +
                  (-1 : ℝ) • (if j₁ r = a then symmUnit u (i' r) else 0) by split_ifs <;> simp,
                Ψ.map_update_add, Ψ.map_update_smul, Ψ.map_update_smul, RingHom.id_apply]
              have hpart1 : Ψ (Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r
                  (if i' r = a then symmUnit u (j₁ r) else 0)) = 0 := by
                split_ifs with hira
                · rw [show Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r (symmUnit u (j₁ r)) =
                      fun s ↦ symmUnit (Function.update i' r u s) (j₁ s) from funext fun s ↦ by
                    by_cases hs : s = r <;> simp [hs]]
                  refine hkill (Function.update i' r u) j₁ fun x hx ↦ ?_
                  rcases Finset.mem_insert.mp hx with rfl | hx_old
                  · exact (mem_edgeVerts_iff _ _ _).mpr ⟨r₀, Or.inl (by simp [i', hrr.symm])⟩
                  · rcases eq_or_ne a x with rfl | hax
                    · refine mem_edgeVerts_after_drop_two hdeg1_a hrr
                        (fun s hs₀ hs ↦ ⟨by simp [hs, i', hs₀], rfl⟩) ?_
                      have h1 : i₁ r₀ = a ∧ Function.update i' r u r₀ = u ∧
                          Function.update i' r u r = u ∧ i₁ r = a :=
                        ⟨by simp [i₁], by simp [i', hrr.symm], Function.update_self r u i',
                          hir_eq.symm.trans hira⟩
                      simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hau.symm, ↓reduceIte]
                      split_ifs <;> omega
                    · obtain ⟨s, his | hjs⟩ := (mem_edgeVerts_iff i₁ j₁ x).mp hx_old
                      · have hsr₀ : s ≠ r₀ :=
                          fun h ↦ hax ((by simp [i₁, h] : i₁ s = a).symm.trans his)
                        have hsr : s ≠ r := fun h ↦ hax (his ▸ by rw [h, ← hir_eq, hira])
                        exact (mem_edgeVerts_iff _ _ _).mpr
                          ⟨s, Or.inl (by simp [Function.update_of_ne hsr, i', hsr₀, his])⟩
                      · exact (mem_edgeVerts_iff _ _ _).mpr ⟨s, Or.inr hjs⟩
                · exact Ψ.map_coord_zero r (Function.update_self r 0 _)
              have hpart2 : Ψ (Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r
                  (if j₁ r = a then symmUnit u (i' r) else 0)) = 0 := by
                split_ifs with hjra
                · rw [show Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r (symmUnit u (i' r)) =
                      fun s ↦ symmUnit (i' s) (Function.update j₁ r u s) from funext fun s ↦ by
                    by_cases hs : s = r
                    · subst hs; simp [symmUnit_comm]
                    · simp [hs]]
                  refine hkill i' (Function.update j₁ r u) fun x hx ↦ ?_
                  rcases Finset.mem_insert.mp hx with rfl | hx_old
                  · exact (mem_edgeVerts_iff _ _ _).mpr ⟨r₀, Or.inl (by simp [i'])⟩
                  · rcases eq_or_ne a x with rfl | hax
                    · refine mem_edgeVerts_after_drop_two hdeg1_a hrr
                        (fun s hs₀ hs ↦ ⟨by simp [i', hs₀], by simp [hs]⟩) ?_
                      have h1 : i₁ r₀ = a ∧ i' r₀ = u ∧ Function.update j₁ r u r = u ∧
                          Function.update j₁ r u r₀ = j₁ r₀ :=
                        ⟨by simp [i₁], Function.update_self r₀ u i₁, Function.update_self r u j₁,
                          Function.update_of_ne hrr.symm u j₁⟩
                      simp only [h1.1, hjra, h1.2.1, h1.2.2.1, hir_eq, h1.2.2.2, hau.symm,
                        ↓reduceIte]
                      split_ifs <;> omega
                    · obtain ⟨s, his | hjs⟩ := (mem_edgeVerts_iff i₁ j₁ x).mp hx_old
                      · have hsr₀ : s ≠ r₀ :=
                          fun h ↦ hax ((by simp [i₁, h] : i₁ s = a).symm.trans his)
                        exact (mem_edgeVerts_iff _ _ _).mpr ⟨s, Or.inl (by simp [i', hsr₀, his])⟩
                      · have hsr : s ≠ r := fun h ↦ hax (hjra.symm.trans (h ▸ hjs))
                        exact (mem_edgeVerts_iff _ _ _).mpr
                          ⟨s, Or.inr (by simp [Function.update_of_ne hsr, hjs])⟩
                · exact Ψ.map_coord_zero r (Function.update_self r 0 _)
              rw [hpart1, hpart2, smul_zero, add_zero]
            rw [Finset.sum_eq_single r₀ (fun r _ hrr ↦ hother r hrr)
              (fun habs ↦ False.elim (habs (Finset.mem_univ r₀))), comm_skew_symmUnit hau] at hlie0
            have hir₀_u : i' r₀ = u := Function.update_self r₀ u i₁
            have hbu : j₁ r₀ ≠ u := fun h ↦ hu_not (h ▸ hverts_eq ▸
              (mem_edgeVerts_iff i₁ j₁ _).mpr ⟨r₀, Or.inr rfl⟩)
            simp only [hir₀_u, hbu, hau.symm, ↓reduceIte, sub_zero, zero_sub] at hlie0
            by_cases hba : j₁ r₀ = a
            · simp only [hba, ↓reduceIte] at hlie0
              rw [show symmUnit a a + -symmUnit u u = symmUnit a a + (-1 : ℝ) • symmUnit u u by
                  simp [neg_smul, one_smul],
                Ψ.map_update_add, Ψ.map_update_smul, RingHom.id_apply] at hlie0
              have huu : Ψ (Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r₀ (symmUnit u u)) =
                  0 := by
                rw [show Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r₀ (symmUnit u u) =
                    fun s ↦ symmUnit (i' s) (Function.update j₁ r₀ u s) from funext fun s ↦ by
                  by_cases hs : s = r₀ <;> simp [hs, hir₀_u]]
                refine hkill i' (Function.update j₁ r₀ u) fun x hx ↦ ?_
                rcases Finset.mem_insert.mp hx with rfl | hx_old
                · exact (mem_edgeVerts_iff _ _ _).mpr ⟨r₀, Or.inl hir₀_u⟩
                · rcases eq_or_ne a x with rfl | hax
                  · have hsum_a : edgeDeg i₁ j₁ a =
                        ((if i₁ r₀ = a then 1 else 0) + (if j₁ r₀ = a then 1 else 0)) +
                        ∑ s ∈ Finset.univ.erase r₀,
                          ((if i₁ s = a then 1 else 0) + (if j₁ s = a then 1 else 0)) := by
                      simp only [edgeDeg, Finset.card_filter, ← Finset.sum_add_distrib]
                      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)).symm
                    have hrem : 0 < ∑ s ∈ Finset.univ.erase r₀,
                        ((if i₁ s = a then 1 else 0) + (if j₁ s = a then 1 else 0)) := by
                      have : (if i₁ r₀ = a then 1 else 0) ≤ 1 := by split_ifs <;> omega
                      have : (if j₁ r₀ = a then 1 else 0) ≤ 1 := by simp [hba]
                      omega
                    obtain ⟨s, hs, hs_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem.ne'
                    have hsr₀ : s ≠ r₀ := (Finset.mem_erase.mp hs).1
                    refine (mem_edgeVerts_iff _ _ _).mpr ⟨s, ?_⟩
                    by_cases his : i₁ s = a; · exact Or.inl (by simp [i', hsr₀, his])
                    by_cases hjs : j₁ s = a
                    · exact Or.inr (by simp [Function.update_of_ne hsr₀, hjs])
                    simp [his, hjs] at hs_pos
                  · obtain ⟨s, his | hjs⟩ := (mem_edgeVerts_iff i₁ j₁ x).mp hx_old
                    · have hsr₀ : s ≠ r₀ :=
                        fun h ↦ hax ((by simp [i₁, h] : i₁ s = a).symm.trans his)
                      exact (mem_edgeVerts_iff _ _ _).mpr ⟨s, Or.inl (by simp [i', hsr₀, his])⟩
                    · have hsr₀ : s ≠ r₀ := fun h ↦ hax (hba.symm.trans (h ▸ hjs))
                      exact (mem_edgeVerts_iff _ _ _).mpr
                        ⟨s, Or.inr (by simp [Function.update_of_ne hsr₀, hjs])⟩
              rw [huu, smul_zero, add_zero] at hlie0
              have horig : Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r₀ (symmUnit a a) =
                  fun s ↦ symmUnit (i₁ s) (j₁ s) := funext fun s ↦ by
                by_cases hs : s = r₀ <;> simp [hs, i₁, i', hba]
              rwa [horig] at hlie0
            · simp only [hba, ↓reduceIte, neg_zero, add_zero] at hlie0
              have horig : Function.update (fun s ↦ symmUnit (i' s) (j₁ s)) r₀
                  (symmUnit a (j₁ r₀)) = fun s ↦ symmUnit (i₁ s) (j₁ s) := funext fun s ↦ by
                by_cases hs : s = r₀ <;> simp [hs, i₁, i']
              rwa [horig] at hlie0
        · push Not at heven; obtain ⟨x, hx⟩ := heven; exact symmUnit_parity_even_vanish Ψ hΨ_O hx
    have hΨ_zero : Ψ = 0 := MultilinearMap.ext (multilin_eq_zero_of_symmUnit Ψ hΨ_trans hΨ_symm)
    have halt := congrArg MultilinearMap.alternatization (sub_eq_zero.mp hΨ_zero)
    have hfac : MultilinearMap.alternatization Φ = (Nat.factorial q) • Φ_alt := by
      simpa [Φ] using AlternatingMap.coe_alternatization Φ_alt
    rw [hfac, _root_.map_sum] at halt
    have hsmul_alt : ∀ (a : ℝ) (M : (Fin q → Matrix (Fin N) (Fin N) ℝ) →ₘₗ[ℝ] ℝ),
        MultilinearMap.alternatization (a • M) = a • MultilinearMap.alternatization M := fun a M ↦
      AlternatingMap.ext fun v ↦ by
        simp only [MultilinearMap.alternatization_def, sum_apply, smul_apply,
          MultilinearMap.domDomCongr_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ smul_comm _ _ _
    simp only [hsmul_alt] at halt
    have hω_eq : ω = (Nat.factorial q : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin q),
        c σ • ((MultilinearMap.alternatization (permTraceForm ℝ N q σ)).compLinearMap
          (compactDualCartanSubmodule N).subtype) := AlternatingMap.ext fun X ↦ by
      have h1 := congrArg (fun α : Matrix (Fin N) (Fin N) ℝ [⋀^Fin q]→ₗ[ℝ] ℝ ↦
        α (fun r ↦ (X r).1)) halt
      simp only [smul_apply, sum_apply, nsmul_eq_mul, smul_eq_mul] at h1 ⊢
      rw [show Φ_alt (fun r ↦ (X r).1) = ω X from
        congrArg ω (funext fun r ↦ symmCartanProj_coe (X r))] at h1
      have hsym : ∀ σ : Equiv.Perm (Fin q),
          MultilinearMap.alternatization (symPermTraceForm N q σ) (fun r ↦ (X r).1) =
            MultilinearMap.alternatization (permTraceForm ℝ N q σ) (fun r ↦ (X r).1) := fun σ ↦ by
        simp only [MultilinearMap.alternatization_def, sum_apply, smul_apply,
          MultilinearMap.domDomCongr_apply, symPermTraceForm, MultilinearMap.compLinearMap_apply]
        exact Finset.sum_congr rfl fun ρ _ ↦ congrArg _ (congrArg _
          (funext fun r ↦ symmProjMat_of_isSymm (X (ρ r)).2.1))
      simp_rw [hsym] at h1
      have hfac_ne : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      simp only [AlternatingMap.compLinearMap_apply, Submodule.coe_subtype]
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
    rw [hω_eq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦
      Submodule.smul_mem _ _ (alternatization_permTraceForm_mem_orthogTraceSpan hq σ))
  · change Submodule.span ℝ _ ≤ _; rw [Submodule.span_le]
    have hL : ∀ L : List ℕ, realTraceWedge N L ∈ fullOrthogInvSubmodule N (realTraceDeg L) := by
      intro L; induction L with
      | nil => intro _ _; ext _; rfl
      | cons m rest ih =>
        intro k' hk'
        change (altWedge (4 * m + 1) (realTraceDeg rest)
          (realTraceSubspace N (4 * m + 1)) (realTraceWedge N rest)).compLinearMap
          (weylUnitaryConjCartanReal N k' hk') = _
        rw [altWedge_compLinearMap, ih k' hk']
        have h1 : (realTraceSubspace N (4 * m + 1)).compLinearMap
            (weylUnitaryConjCartanReal N k' hk') = realTraceSubspace N (4 * m + 1) := by
          ext X; let gk : GL (Fin N) ℝ := ⟨k', k'ᵀ, hk', mul_eq_one_comm.mp hk'⟩
          exact SymmetricTraceForms.alternatingTraceForm_conj_units
            ℝ N (4 * m + 1) gk (fun r ↦ (X r).1)
        rw [h1]; rfl
    rintro _ ⟨L, hq_eq, _, rfl⟩ k hk
    ext X; exact AlternatingMap.congr_fun (hL L k hk) (X ∘ finCongr hq_eq)

end PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
