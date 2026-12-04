/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Triangular Biorthogonalization of Local Derivative Jets

Given a finite block of `M` functionals `D 0, …, D (M - 1)` and `M` vectors `φ 0, …, φ (M - 1)` in
a complex vector space `E` satisfying the upper-triangular nondegeneracy condition
- `D j' (φ j) = 0` for `j' < M - 1 - j` (equivalently, setting `v r = φ (M - 1 - r)`,
  `D j' (v r) = 0` for `j' < r`), and
- `D r (v r) ≠ 0` for all `0 ≤ r < M`,

back-substitution constructs a unique biorthogonal family `ψ 0, …, ψ (M - 1)` inside the span of
`v 0, …, v (M - 1)` such that:
1. `ψ m` is a finite linear combination of `v r` for `m ≤ r < M` (so `ψ m` lies in the submodule
   spanned by `v m, …, v (M - 1)` — in particular, for `m ≥ 1`, `ψ m` vanishes under `D 0` and
   lies in any submodule containing `v 1, …, v (M - 1)`, such as `P_{γ₁} S_E(G)` when `M ≥ 2`);
2. `D j' (ψ m) = if j' = m then 1 else 0` for all `j', m < M`;
3. For any seminorm `q` on `E` and any uniform upper bound `B ≥ 0` on `‖D j' (v r)‖` and lower
   bound `0 < δ ≤ ‖D r (v r)‖`, the coefficients of `ψ m` in the `v`-basis satisfy an explicit
   polynomial bound in `B / δ`, yielding an explicit bound on `q (ψ m)` in terms of
   `max_r q (v r)`.

## Main declarations

- `TriangularBiorth.IsLowerTriangularUnit`: triangularity & diagonal nonvanishing predicate on a
  pairing `A : Fin M → Fin M → ℂ` (`A i j = 0` for `i < j`, `A i i ≠ 0`).
- `TriangularBiorth.invCoeff`: explicit lower-triangular inverse entries `C r m` for `r, m : Fin M`.
- `TriangularBiorth.sum_mul_invCoeff`: exact biorthogonality
  `∑ r, A i r * C r m = if i = m then 1 else 0`.
- `TriangularBiorth.invCoeff_eq_zero_of_lt`: lower-triangular support `C r m = 0` for `r < m`.
- `TriangularBiorth.norm_invCoeff_le`: explicit bound `‖C r m‖ ≤ (1 + B / δ) ^ (r - m) / δ`.
- `TriangularBiorth.biorthVec`: biorthogonal vectors `ψ m = ∑ r, C r m • v r` in any `ℂ`-module `E`.
- `TriangularBiorth.seminorm_biorthVec_le`: explicit seminorm bound on `q (ψ m)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace TriangularBiorth

section MatrixInversion

variable {M : ℕ}

/-- A matrix `A : Fin M → Fin M → ℂ` is **lower-triangular with nonzero diagonal** if
`A i j = 0` whenever `i < j` and `A i i ≠ 0` for all `i`.
(Equivalently, column `j` has first nonzero entry at row `j`: `D i (v j) = 0` for `i < j`
and `D j (v j) ≠ 0`.) -/
def IsLowerTriangularUnit (A : Fin M → Fin M → ℂ) : Prop :=
  (∀ i j : Fin M, i < j → A i j = 0) ∧ (∀ i : Fin M, A i i ≠ 0)

theorem isLowerTriangularUnit_def (A : Fin M → Fin M → ℂ) :
    IsLowerTriangularUnit A =
      ((∀ i j : Fin M, i < j → A i j = 0) ∧ (∀ i : Fin M, A i i ≠ 0)) := rfl

@[simp, grind =]
theorem isLowerTriangularUnit_iff {A : Fin M → Fin M → ℂ} :
    IsLowerTriangularUnit A ↔
      (∀ i j : Fin M, i < j → A i j = 0) ∧ (∀ i : Fin M, A i i ≠ 0) := Iff.rfl

/-- Recursive construction of the lower-triangular right inverse `C : Fin M → Fin M → ℂ` of `A`
satisfying `∑ r, A i r * C r m = δ_{i, m}` and `C r m = 0` for `r < m`.
Defined by recursion on the row index `r : ℕ`. -/
def invCoeffAux (A : Fin M → Fin M → ℂ) (m : Fin M) : ℕ → ℂ
  | 0 => if h0 : 0 < M then
      if (⟨0, h0⟩ : Fin M) = m then (A ⟨0, h0⟩ ⟨0, h0⟩)⁻¹ else 0
    else 0
  | r + 1 => if hr : r + 1 < M then
      if (⟨r + 1, hr⟩ : Fin M) < m then 0
      else if (⟨r + 1, hr⟩ : Fin M) = m then (A ⟨r + 1, hr⟩ ⟨r + 1, hr⟩)⁻¹
      else -(A ⟨r + 1, hr⟩ ⟨r + 1, hr⟩)⁻¹ *
        ∑ k : Fin (r + 1), A ⟨r + 1, hr⟩ ⟨k.1, Nat.lt_trans k.2 hr⟩ * invCoeffAux A m k.1
    else 0

/-- The `(r, m)` coefficient of the lower-triangular inverse of `A`. -/
def invCoeff (A : Fin M → Fin M → ℂ) (r m : Fin M) : ℂ :=
  invCoeffAux A m r.1

theorem invCoeff_def (A : Fin M → Fin M → ℂ) (r m : Fin M) :
    invCoeff A r m = invCoeffAux A m r.1 := rfl

/-- Support property: `invCoeff A r m = 0` whenever `r < m`. -/
theorem invCoeff_eq_zero_of_lt (A : Fin M → Fin M → ℂ) {r m : Fin M} (h : r < m) :
    invCoeff A r m = 0 := by
  cases r with | mk rv hr =>
  cases rv with
  | zero =>
    simp [invCoeff, invCoeffAux, hr, ne_of_lt h]
  | succ r' =>
    simp [invCoeff, invCoeffAux, hr, h]

/-- Diagonal value: `invCoeff A m m = (A m m)⁻¹`. -/
@[simp, grind =]
theorem invCoeff_diag (A : Fin M → Fin M → ℂ) (m : Fin M) :
    invCoeff A m m = (A m m)⁻¹ := by
  cases m with | mk mv hm =>
  cases mv with
  | zero =>
    simp [invCoeff, invCoeffAux, hm]
  | succ m' =>
    simp [invCoeff, invCoeffAux, hm]

/-- Strictly below-diagonal recurrence: for `m < r`,
`invCoeff A r m = -(A r r)⁻¹ * ∑ k with k < r, A r k * invCoeff A k m`. -/
theorem invCoeff_of_lt (A : Fin M → Fin M → ℂ) {r m : Fin M} (h : m < r) :
    invCoeff A r m = -(A r r)⁻¹ *
      ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k < r), A r k * invCoeff A k m := by
  cases r with | mk rv hr =>
  cases rv with
  | zero =>
    exact absurd h (not_lt_of_ge (Nat.zero_le m.1))
  | succ r' =>
    simp only [invCoeff, invCoeffAux, hr, dite_true, not_lt_of_gt h, ite_false, ne_of_gt h]
    congr 1
    refine Finset.sum_bij (fun (k : Fin (r' + 1)) _ ↦ (⟨k.1, Nat.lt_trans k.2 hr⟩ : Fin M))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun k₁ _ k₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ rfl)

/-- Exact inverse identity: for any lower-triangular matrix `A` with nonzero diagonal,
`∑ r : Fin M, A i r * invCoeff A r m = if i = m then 1 else 0`. -/
theorem sum_mul_invCoeff {A : Fin M → Fin M → ℂ} (hA : IsLowerTriangularUnit A)
    (i m : Fin M) :
    ∑ r : Fin M, A i r * invCoeff A r m = if i = m then 1 else 0 := by
  classical
  have hsplit : ∑ r : Fin M, A i r * invCoeff A r m =
      A i i * invCoeff A i m +
        ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ r < i), A i r * invCoeff A r m := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin M ↦ r < i)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single i]
    · intro r hr hri
      have hge : i ≤ r := not_lt.mp (Finset.mem_filter.mp hr).2
      have hlt : i < r := lt_of_le_of_ne hge (Ne.symm hri)
      rw [hA.1 i r hlt, zero_mul]
    · intro hi
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
  rw [hsplit]
  rcases lt_trichotomy i m with him | rfl | hmi
  · simp only [ne_of_lt him, ite_false, invCoeff_eq_zero_of_lt A him, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [invCoeff_eq_zero_of_lt A (lt_trans (Finset.mem_filter.mp hr).2 him), mul_zero]
  · simp only [ite_true, invCoeff_diag, mul_inv_cancel₀ (hA.2 i)]
    have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ r < i), A i r * invCoeff A r i = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [invCoeff_eq_zero_of_lt A (Finset.mem_filter.mp hr).2, mul_zero]
    rw [hzero, add_zero]
  · simp only [ne_of_gt hmi, ite_false, invCoeff_of_lt A hmi]
    have hcancel : A i i * (-(A i i)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k < i), A i k * invCoeff A k m) =
        -(∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k < i), A i k * invCoeff A k m) := by
      have hne : A i i ≠ 0 := hA.2 i
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]
    rw [hcancel, neg_add_cancel]

/-- Quantitative bound on `‖invCoeff A r m‖`:
if `δ > 0`, `‖A k k‖ ≥ δ` for all `k`, and `‖A i j‖ ≤ B` for all `i, j` (with `B ≥ 0`), then
`‖invCoeff A r m‖ ≤ (1 + B / δ) ^ (r.1 - m.1) / δ`. -/
theorem norm_invCoeff_le {A : Fin M → Fin M → ℂ} {B δ : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B)
    (hdiag : ∀ k : Fin M, δ ≤ ‖A k k‖)
    (hoff : ∀ i j : Fin M, j < i → ‖A i j‖ ≤ B)
    (r m : Fin M) :
    ‖invCoeff A r m‖ ≤ (1 + B / δ) ^ (r.1 - m.1) / δ := by
  classical
  obtain ⟨rv, hr⟩ := r
  induction rv using Nat.strong_induction_on with
  | ind rv ih =>
    let r : Fin M := ⟨rv, hr⟩
    change ‖invCoeff A r m‖ ≤ (1 + B / δ) ^ (rv - m.1) / δ
    rcases lt_trichotomy r m with hlt | rfl | hgt
    · rw [invCoeff_eq_zero_of_lt A hlt, norm_zero]
      positivity
    · rw [invCoeff_diag, norm_inv, Nat.sub_self, pow_zero]
      exact inv_eq_one_div ‖A r r‖ ▸ one_div_le_one_div_of_le hδ (hdiag r)
    · rw [invCoeff_of_lt A hgt, norm_mul, norm_neg, norm_inv]
      have hinv : ‖A r r‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hdiag r)
      have hsum : ‖∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k < r), A r k * invCoeff A k m‖ ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ m ≤ k ∧ k < r),
            B * ((1 + B / δ) ^ (k.1 - m.1) / δ) := by
        calc ‖∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k < r), A r k * invCoeff A k m‖
            ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k < r), ‖A r k * invCoeff A k m‖ :=
              norm_sum_le _ _
          _ = ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ m ≤ k ∧ k < r),
                ‖A r k * invCoeff A k m‖ := by
              symm
              refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩
              · have hkr : k < r := (Finset.mem_filter.mp hk).2
                have hkm : k < m := by
                  by_contra hge
                  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge, hkr⟩)
                rw [invCoeff_eq_zero_of_lt A hkm, mul_zero, norm_zero]
          _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ m ≤ k ∧ k < r),
                B * ((1 + B / δ) ^ (k.1 - m.1) / δ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkr : k < r := (Finset.mem_filter.mp hk).2.2
              rw [norm_mul]
              exact mul_le_mul (hoff r k hkr) (ih k.1 hkr k.2) (norm_nonneg _) hB
      -- Evaluate geometric sum: `(B / δ) * ∑_{t=0}^{d-1} (1 + B / δ)^t = (1 + B / δ)^d - 1`
      set q : ℝ := B / δ
      have hq : 0 ≤ q := div_nonneg hB hδ.le
      set d : ℕ := rv - m.1
      have hd_pos : 1 ≤ d := by
        have : m.1 < rv := hgt
        omega
      have hgeom : ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ m ≤ k ∧ k < r),
            B * ((1 + q) ^ (k.1 - m.1) / δ) =
          (∑ t ∈ Finset.range d, q * (1 + q) ^ t) := by
        refine Finset.sum_bij (fun k _ ↦ k.1 - m.1)
          (fun k hk ↦ by
            have ⟨hmk, hkr⟩ := (Finset.mem_filter.mp hk).2
            rw [Finset.mem_range]
            have h1 : m.1 ≤ k.1 := hmk
            have h2 : k.1 < rv := hkr
            omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            have h1 : m.1 ≤ k₁.1 := (Finset.mem_filter.mp hk₁).2.1
            have h2 : m.1 ≤ k₂.1 := (Finset.mem_filter.mp hk₂).2.1
            exact Fin.ext (by omega))
          (fun t ht ↦ by
            rw [Finset.mem_range] at ht
            have hlt : m.1 + t < M := by omega
            refine ⟨⟨m.1 + t, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              Nat.add_sub_cancel_left m.1 t⟩
            · exact Nat.le_add_right m.1 t
            · change m.1 + t < rv; omega)
          (fun k _ ↦ by simp only [q]; ring)
      have htele : ∑ t ∈ Finset.range d, q * (1 + q) ^ t = (1 + q) ^ d - 1 := by
        have hstep : ∀ t : ℕ, q * (1 + q) ^ t = (1 + q) ^ (t + 1) - (1 + q) ^ t := fun t ↦ by
          rw [pow_succ]; ring
        simp_rw [hstep]
        rw [Finset.sum_range_sub (fun t ↦ (1 + q) ^ t) d, pow_zero]
      calc ‖A r r‖⁻¹ * ‖∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k < r), A r k * invCoeff A k m‖
          ≤ δ⁻¹ * ((1 + q) ^ d - 1) := by
            refine mul_le_mul hinv ?_ (norm_nonneg _) (inv_nonneg.mpr hδ.le)
            exact hsum.trans_eq (hgeom.trans htele)
        _ ≤ δ⁻¹ * (1 + q) ^ d := by
            have : (1 + q) ^ d - 1 ≤ (1 + q) ^ d := by linarith
            exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hδ.le)
        _ = (1 + B / δ) ^ (rv - m.1) / δ := by rw [div_eq_inv_mul]

end MatrixInversion

section VectorConstruction

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Given `M` vectors `v : Fin M → E` and `M` linear functionals `D : Fin M → (E →ₗ[ℂ] ℂ)`
whose pairing matrix `A i j = D i (v j)` is lower-triangular with nonzero diagonal, construct the
biorthogonal family `ψ m = ∑ r : Fin M, invCoeff A r m • v r`. -/
def biorthVec {M : ℕ} (D : Fin M → E →ₗ[ℂ] ℂ) (v : Fin M → E) (m : Fin M) : E :=
  ∑ r : Fin M, invCoeff (fun i j ↦ D i (v j)) r m • v r

theorem biorthVec_def {M : ℕ} (D : Fin M → E →ₗ[ℂ] ℂ) (v : Fin M → E) (m : Fin M) :
    biorthVec D v m = ∑ r : Fin M, invCoeff (fun i j ↦ D i (v j)) r m • v r := rfl

/-- `biorthVec D v m` is a finite linear combination of `v r` for `m ≤ r`. -/
theorem biorthVec_eq_sum_ge {M : ℕ} (D : Fin M → E →ₗ[ℂ] ℂ) (v : Fin M → E) (m : Fin M) :
    biorthVec D v m =
      ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ m ≤ r),
        invCoeff (fun i j ↦ D i (v j)) r m • v r := by
  classical
  rw [biorthVec_def]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot ↦ ?_
  have hlt : r < m := not_le.mp (fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [invCoeff_eq_zero_of_lt _ hlt, zero_smul]

/-- Consequently, `biorthVec D v m` belongs to any submodule `S : Submodule ℂ E` containing all
`v r` with `m ≤ r`. (This directly proves `FS/γ₁(χ|G₁) ⊂ P_{γ₁} S_E(G)(χ|G₁)`!) -/
theorem biorthVec_mem_submodule {M : ℕ} (D : Fin M → E →ₗ[ℂ] ℂ) (v : Fin M → E) (m : Fin M)
    (S : Submodule ℂ E) (hS : ∀ r : Fin M, m ≤ r → v r ∈ S) :
    biorthVec D v m ∈ S := by
  rw [biorthVec_eq_sum_ge]
  exact S.sum_mem fun r hr ↦ S.smul_mem _ (hS r (Finset.mem_filter.mp hr).2)

/-- Exact biorthogonality: `D i (biorthVec D v m) = if i = m then 1 else 0`. -/
theorem apply_biorthVec {M : ℕ} (D : Fin M → E →ₗ[ℂ] ℂ) (v : Fin M → E)
    (hA : IsLowerTriangularUnit (fun i j ↦ D i (v j))) (i m : Fin M) :
    D i (biorthVec D v m) = if i = m then 1 else 0 := by
  rw [biorthVec_def, map_sum]
  simp_rw [map_smul, smul_eq_mul, mul_comm (invCoeff _ _ _)]
  exact sum_mul_invCoeff hA i m

/-- Vanishing under any external linear functional `L : E →ₗ[ℂ] ℂ` that annihilates all `v r`
with `m ≤ r`. -/
theorem external_apply_biorthVec_eq_zero {M : ℕ} (D : Fin M → E →ₗ[ℂ] ℂ) (v : Fin M → E)
    (m : Fin M) (L : E →ₗ[ℂ] ℂ) (hL : ∀ r : Fin M, m ≤ r → L (v r) = 0) :
    L (biorthVec D v m) = 0 := by
  rw [biorthVec_eq_sum_ge, map_sum]
  exact Finset.sum_eq_zero fun r hr ↦ by
    rw [map_smul, hL r (Finset.mem_filter.mp hr).2, smul_zero]

/-- Explicit seminorm bound on `q (biorthVec D v m)`:
if `‖D k (v k)‖ ≥ δ > 0`, `‖D i (v j)‖ ≤ B` (`j < i`), and `q (v r) ≤ V` for all `r`, then
`q (biorthVec D v m) ≤ (M : ℝ) * ((1 + B / δ) ^ M / δ) * V`. -/
theorem seminorm_biorthVec_le {M : ℕ} (D : Fin M → E →ₗ[ℂ] ℂ) (v : Fin M → E)
    (q : Seminorm ℂ E) {B δ V : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hdiag : ∀ k : Fin M, δ ≤ ‖D k (v k)‖)
    (hoff : ∀ i j : Fin M, j < i → ‖D i (v j)‖ ≤ B)
    (hqv : ∀ r : Fin M, q (v r) ≤ V)
    (m : Fin M) :
    q (biorthVec D v m) ≤ (M : ℝ) * ((1 + B / δ) ^ M / δ) * V := by
  rw [biorthVec_def]
  calc q (∑ r : Fin M, invCoeff (fun i j ↦ D i (v j)) r m • v r)
      ≤ ∑ r : Fin M, q (invCoeff (fun i j ↦ D i (v j)) r m • v r) :=
        Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
    _ = ∑ r : Fin M, ‖invCoeff (fun i j ↦ D i (v j)) r m‖ * q (v r) := by
        simp_rw [map_smul_eq_mul]
    _ ≤ ∑ _r : Fin M, ((1 + B / δ) ^ M / δ) * V := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hc := norm_invCoeff_le hδ hB hdiag hoff r m
        have hpow : (1 + B / δ) ^ (r.1 - m.1) ≤ (1 + B / δ) ^ M := by
          apply pow_le_pow_right₀
          · have : 0 ≤ B / δ := div_nonneg hB hδ.le; linarith
          · exact le_trans (Nat.sub_le r.1 m.1) r.2.le
        have hcoeff : ‖invCoeff (fun i j ↦ D i (v j)) r m‖ ≤ (1 + B / δ) ^ M / δ :=
          hc.trans (div_le_div_of_nonneg_right hpow hδ.le)
        exact mul_le_mul hcoeff (hqv r) (apply_nonneg q _) (by positivity)
    _ = (M : ℝ) * ((1 + B / δ) ^ M / δ) * V := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc]

end VectorConstruction

end TriangularBiorth
