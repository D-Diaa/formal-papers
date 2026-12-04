/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Topology.Algebra.Polynomial

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.Matrix.Order

/-!
# Affine Matrix Pencils, First Singularity Root, and Resolvent Limits

This module develops spectral, definiteness, rank-nullity, and resolvent-limit theory for real
symmetric affine matrix pencils `t ↦ A + (t - 1) • B` anchored at a positive-definite matrix `A`
at `t = 1` with `B` symmetric, proved under standard Lean axioms:

1. **Affine pencil and determinant polynomial API**: `Matrix.affinePencil`, its determinant
   polynomial `Matrix.affinePencilDetPoly`, evaluation identities, and nonvanishing when `A` is
   positive definite.
2. **Smallest root greater than `1`**: `Matrix.pencilMinRootGtOne` and its multiplicity
   `Matrix.pencilMinRootGtOneMult`, with characterization of nonvanishing on `[1, τ₁)` and `[1, ∞)`.
3. **Simultaneous congruence factorization and pencil spectrum**: factoring
   `affinePencilDetPoly A B` via simultaneous congruence diagonalization of `(A, B)`, proving
   positive definiteness and full rank on `[1, ∞)` when no root exceeds `1`, and establishing
   positive definiteness on `[1, τ₁)`, positive semidefiniteness at `τ₁`, failure of positive
   semidefiniteness for `t > τ₁`, and equality of root multiplicity and nullity at `τ₁`.
4. **Pencil resolvent limit theorem**: for an affine vector curve `d t = d₀ + (t - 1) • d₁`,
   showing that `(1 / 4) * (d t ⬝ᵥ (affinePencil A B t)⁻¹ *ᵥ d t)` converges as `t → τ₁⁻` to
   `α ⬝ᵥ (affinePencil A B τ₁ *ᵥ α)` when `(2 : ℝ) • (affinePencil A B τ₁ *ᵥ α) = d τ₁` (and that
   this limit equals `(1 / 2) * (α ⬝ᵥ d τ₁)` independently of `α`), while diverging to `+∞`
   (`Filter.atTop`) when no such `α` exists.
5. **Nontrivial `Fin 2` witnesses**: explicit `2 × 2` examples illustrating both a pencil with a
   root `> 1` (covering both convergent and divergent resolvent curves) and a pencil with no root
   `> 1`.

## Main declarations

- `Matrix.affinePencil`, `Matrix.affinePencil_def`, `Matrix.affinePencil_apply`,
  `Matrix.affinePencil_one`, `Matrix.isSymm_affinePencil`.
- `Matrix.affinePencilDetPoly`, `Matrix.affinePencilDetPoly_def`,
  `Matrix.eval_affinePencilDetPoly`, `Matrix.eval_one_affinePencilDetPoly`,
  `Matrix.affinePencilDetPoly_ne_zero`.
- `Matrix.pencilMinRootGtOne`, `Matrix.pencilMinRootGtOne_def`, `Matrix.pencilMinRootGtOneMult`,
  `Matrix.pencilMinRootGtOneMult_def`, `Matrix.pencilMinRootGtOneMult_pos_iff`,
  `Matrix.one_lt_pencilMinRootGtOne`, `Matrix.isRoot_pencilMinRootGtOne`,
  `Matrix.pencilMinRootGtOne_le_of_isRoot`, `Matrix.rootMultiplicity_pencilMinRootGtOne`,
  `Matrix.eval_ne_zero_of_Ico_one_pencilMinRootGtOne`,
  `Matrix.eval_ne_zero_of_pencilMinRootGtOneMult_eq_zero`.
- `Matrix.affinePencil_congruence`, `Matrix.affinePencilDetPoly_eq_C_det_mul_prod`,
  `Matrix.exists_simultaneous_congruence_diag_affinePencilDetPoly`,
  `Matrix.affinePencil_posDef_of_no_root_gt_one`, `Matrix.rank_affinePencil_of_no_root_gt_one`,
  `Matrix.affinePencil_posDef_of_mem_Ico`, `Matrix.rank_affinePencil_of_mem_Ico`,
  `Matrix.affinePencil_posSemidef_at_minRoot`, `Matrix.not_posSemidef_affinePencil_of_gt`,
  `Matrix.affinePencil_rootMultiplicity_eq_nullity`,
  `Matrix.affinePencil_rootMultiplicity_eq_finrank_ker`.
- `Matrix.dotProduct_mulVec_eq_half_dotProduct_of_two_smul`,
  `Matrix.dotProduct_mulVec_eq_of_two_smul_eq`,
  `Matrix.tendsto_affinePencil_resolvent_of_exists_mulVec`,
  `Matrix.tendsto_affinePencil_resolvent_atTop_of_not_exists_mulVec`.
- `Matrix.affinePencil_root_gt_one_fin_two_witness`,
  `Matrix.affinePencil_no_root_gt_one_fin_two_witness`.
-/

public section

noncomputable section

open Filter Polynomial
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Affine Matrix Pencils and Determinant Polynomials -/

section AffinePencil

/-- The affine matrix pencil `t ↦ A + (t - 1) • B` anchored at `A` when `t = 1`. -/
def affinePencil {n : Type*} (A B : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  A + (t - 1) • B

/-- Unfolded definition of `Matrix.affinePencil`. -/
theorem affinePencil_def {n : Type*} (A B : Matrix n n ℝ) (t : ℝ) :
    affinePencil A B t = A + (t - 1) • B := by rfl

/-- Entrywise evaluation of `Matrix.affinePencil`. -/
@[simp, grind =]
theorem affinePencil_apply {n : Type*} (A B : Matrix n n ℝ) (t : ℝ) (i j : n) :
    affinePencil A B t i j = A i j + (t - 1) * B i j := by rfl

/-- At `t = 1`, `Matrix.affinePencil A B 1` evaluates to `A`. -/
@[simp]
theorem affinePencil_one {n : Type*} (A B : Matrix n n ℝ) :
    affinePencil A B 1 = A := by
  simp [affinePencil_def]

/-- The affine pencil `affinePencil A B t` is symmetric whenever `A` and `B` are symmetric. -/
theorem isSymm_affinePencil {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (t : ℝ) :
    (affinePencil A B t).IsSymm := by
  rw [affinePencil_def, IsSymm, transpose_add, transpose_smul, hA.eq, hB.eq]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant polynomial `t ↦ det (A + (t - 1) • B)` of the affine pencil `(A, B)`. -/
def affinePencilDetPoly (A B : Matrix n n ℝ) : ℝ[X] :=
  (A.map Polynomial.C + (Polynomial.X - 1 : ℝ[X]) • B.map Polynomial.C).det

/-- Unfolded definition of `Matrix.affinePencilDetPoly`. -/
theorem affinePencilDetPoly_def (A B : Matrix n n ℝ) :
    affinePencilDetPoly A B =
      (A.map Polynomial.C + (Polynomial.X - 1 : ℝ[X]) • B.map Polynomial.C).det := by rfl

/-- Evaluating `Matrix.affinePencilDetPoly A B` at `t` gives `(affinePencil A B t).det`. -/
@[simp]
theorem eval_affinePencilDetPoly (A B : Matrix n n ℝ) (t : ℝ) :
    (affinePencilDetPoly A B).eval t = (affinePencil A B t).det := by
  rw [affinePencilDetPoly_def, ← Polynomial.coe_evalRingHom,
    RingHom.map_det (Polynomial.evalRingHom t)]
  congr 1
  ext i j
  simp [affinePencil_apply]

/-- Evaluating `Matrix.affinePencilDetPoly A B` at `1` gives `A.det`. -/
theorem eval_one_affinePencilDetPoly (A B : Matrix n n ℝ) :
    (affinePencilDetPoly A B).eval 1 = A.det := by
  simp

/-- When `A` is positive definite, `Matrix.affinePencilDetPoly A B` is a nonzero polynomial. -/
theorem affinePencilDetPoly_ne_zero {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix n n ℝ) :
    affinePencilDetPoly A B ≠ 0 := by
  intro h
  have h1 : (affinePencilDetPoly A B).eval 1 = 0 := by rw [h, Polynomial.eval_zero]
  rw [eval_one_affinePencilDetPoly] at h1
  exact hA.det_pos.ne' h1

end AffinePencil

/-! ### 2. Smallest Root Greater Than `1` and Multiplicity -/

section MinRootGtOne

/-- The smallest real root strictly greater than `1` of a polynomial `p : ℝ[X]`, defaulting to
`0` when `p` has no real root strictly greater than `1`. -/
def pencilMinRootGtOne (p : ℝ[X]) : ℝ :=
  if h : (p.roots.toFinset.filter (1 < ·)).Nonempty then
    (p.roots.toFinset.filter (1 < ·)).min' h
  else 0

/-- Unfolded definition of `Matrix.pencilMinRootGtOne`. -/
theorem pencilMinRootGtOne_def (p : ℝ[X]) :
    pencilMinRootGtOne p =
      if h : (p.roots.toFinset.filter (1 < ·)).Nonempty then
        (p.roots.toFinset.filter (1 < ·)).min' h
      else 0 := by rfl

/-- The multiplicity of `pencilMinRootGtOne p` as a root of `p : ℝ[X]`, or `0` when `p` has no
real root strictly greater than `1`. -/
def pencilMinRootGtOneMult (p : ℝ[X]) : ℕ :=
  if h : (p.roots.toFinset.filter (1 < ·)).Nonempty then
    p.rootMultiplicity ((p.roots.toFinset.filter (1 < ·)).min' h)
  else 0

/-- Unfolded definition of `Matrix.pencilMinRootGtOneMult`. -/
theorem pencilMinRootGtOneMult_def (p : ℝ[X]) :
    pencilMinRootGtOneMult p =
      if h : (p.roots.toFinset.filter (1 < ·)).Nonempty then
        p.rootMultiplicity ((p.roots.toFinset.filter (1 < ·)).min' h)
      else 0 := by rfl

private lemma nonempty_roots_gt_one_of_mult_pos {p : ℝ[X]}
    (hpos : 0 < pencilMinRootGtOneMult p) :
    (p.roots.toFinset.filter (1 < ·)).Nonempty := by
  rw [pencilMinRootGtOneMult_def] at hpos
  split_ifs at hpos with h
  · exact h
  · exact False.elim ((Nat.lt_irrefl 0) hpos)

private lemma ne_zero_of_pencilMinRootGtOneMult_pos {p : ℝ[X]}
    (hpos : 0 < pencilMinRootGtOneMult p) : p ≠ 0 := by
  obtain ⟨r, hr⟩ := nonempty_roots_gt_one_of_mult_pos hpos
  exact (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)).1

/-- For a nonzero polynomial `p : ℝ[X]`, `0 < pencilMinRootGtOneMult p` holds if and only if
`p` has a real root strictly greater than `1`. -/
theorem pencilMinRootGtOneMult_pos_iff {p : ℝ[X]} (hp : p ≠ 0) :
    0 < pencilMinRootGtOneMult p ↔ ∃ r : ℝ, 1 < r ∧ p.IsRoot r := by
  rw [pencilMinRootGtOneMult_def]
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp] at hm
    exact ⟨fun _ ↦ ⟨_, hm.2, hm.1⟩, fun _ ↦ (Polynomial.rootMultiplicity_pos hp).mpr hm.1⟩
  · refine ⟨fun hlt ↦ False.elim ((Nat.lt_irrefl 0) hlt), fun ⟨r, hr1, hrr⟩ ↦ False.elim ?_⟩
    exact h ⟨r, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hrr), hr1⟩⟩

/-- Whenever `0 < pencilMinRootGtOneMult p`, the selected root `pencilMinRootGtOne p` is strictly
greater than `1`. -/
theorem one_lt_pencilMinRootGtOne {p : ℝ[X]} (hpos : 0 < pencilMinRootGtOneMult p) :
    1 < pencilMinRootGtOne p := by
  have h := nonempty_roots_gt_one_of_mult_pos hpos
  rw [pencilMinRootGtOne_def]; split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

/-- Whenever `0 < pencilMinRootGtOneMult p`, `pencilMinRootGtOne p` is a root of `p`. -/
theorem isRoot_pencilMinRootGtOne {p : ℝ[X]} (hpos : 0 < pencilMinRootGtOneMult p) :
    p.IsRoot (pencilMinRootGtOne p) := by
  have h := nonempty_roots_gt_one_of_mult_pos hpos
  have hp : p ≠ 0 := ne_zero_of_pencilMinRootGtOneMult_pos hpos
  rw [pencilMinRootGtOne_def]; split_ifs
  exact (Polynomial.mem_roots hp).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)

/-- Every real root `r > 1` of a nonzero polynomial `p : ℝ[X]` bounds `pencilMinRootGtOne p`
from above. -/
theorem pencilMinRootGtOne_le_of_isRoot {p : ℝ[X]} (hp : p ≠ 0) {r : ℝ} (hr1 : 1 < r)
    (hrr : p.IsRoot r) : pencilMinRootGtOne p ≤ r := by
  have hr_mem : r ∈ p.roots.toFinset.filter (1 < ·) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hrr), hr1⟩
  have h : (p.roots.toFinset.filter (1 < ·)).Nonempty := ⟨r, hr_mem⟩
  rw [pencilMinRootGtOne_def]; split_ifs
  exact Finset.min'_le _ r hr_mem

/-- When `0 < pencilMinRootGtOneMult p`, `pencilMinRootGtOneMult p` equals the root multiplicity
of `p` at `pencilMinRootGtOne p`. -/
theorem rootMultiplicity_pencilMinRootGtOne {p : ℝ[X]} (hpos : 0 < pencilMinRootGtOneMult p) :
    pencilMinRootGtOneMult p = p.rootMultiplicity (pencilMinRootGtOne p) := by
  have h := nonempty_roots_gt_one_of_mult_pos hpos
  rw [pencilMinRootGtOneMult_def, pencilMinRootGtOne_def]; split_ifs; rfl

/-- If `0 < pencilMinRootGtOneMult p` and `p.eval 1 ≠ 0`, then `p.eval t ≠ 0` throughout
`Set.Ico 1 (pencilMinRootGtOne p)`. -/
theorem eval_ne_zero_of_Ico_one_pencilMinRootGtOne {p : ℝ[X]}
    (hpos : 0 < pencilMinRootGtOneMult p) {t : ℝ}
    (ht : t ∈ Set.Ico 1 (pencilMinRootGtOne p)) (hp1 : p.eval 1 ≠ 0) :
    p.eval t ≠ 0 := by
  intro hpt
  rcases eq_or_lt_of_le ht.1 with rfl | ht1
  · exact hp1 hpt
  · exact ht.2.not_ge
      (pencilMinRootGtOne_le_of_isRoot (ne_zero_of_pencilMinRootGtOneMult_pos hpos) ht1 hpt)

/-- If `p ≠ 0`, `pencilMinRootGtOneMult p = 0`, and `p.eval 1 ≠ 0`, then `p.eval t ≠ 0` for all
`t ≥ 1`. -/
theorem eval_ne_zero_of_pencilMinRootGtOneMult_eq_zero {p : ℝ[X]} (hp : p ≠ 0)
    (h0 : pencilMinRootGtOneMult p = 0) {t : ℝ} (ht : 1 ≤ t) (hp1 : p.eval 1 ≠ 0) :
    p.eval t ≠ 0 := by
  intro hpt
  rcases eq_or_lt_of_le ht with rfl | ht1
  · exact hp1 hpt
  · have hpos := (pencilMinRootGtOneMult_pos_iff hp).mpr ⟨t, ht1, hpt⟩; omega

end MinRootGtOne

/-! ### 3. Simultaneous Congruence Factorization and Pencil Spectrum -/

section CongruenceAndSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under simultaneous congruence `Pᵀ * A * P = 1` and `Pᵀ * B * P = diagonal d`, the affine
pencil `affinePencil A B t` is congruent via `P` to `diagonal (fun i ↦ 1 + (t - 1) * d i)`. -/
theorem affinePencil_congruence {A B P : Matrix n n ℝ} {d : n → ℝ}
    (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d) (t : ℝ) :
    Pᵀ * affinePencil A B t * P = diagonal (fun i ↦ 1 + (t - 1) * d i) := by
  rw [affinePencil_def, Matrix.mul_add, Matrix.add_mul, hPAP, Matrix.mul_smul,
    Matrix.smul_mul, hPBP, ← diagonal_one]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Under simultaneous congruence `Pᵀ * A * P = 1` and `Pᵀ * B * P = diagonal d`, the determinant
polynomial factors as `C A.det * ∏ i, (1 + (X - 1) * C (d i))`. -/
theorem affinePencilDetPoly_eq_C_det_mul_prod {A B P : Matrix n n ℝ} {d : n → ℝ}
    (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d) :
    affinePencilDetPoly A B =
      Polynomial.C A.det * ∏ i : n, (1 + (Polynomial.X - 1) * Polynomial.C (d i)) := by
  let φ : ℝ →+* ℝ[X] := Polynomial.C
  have hPt : (P.map φ)ᵀ = Pᵀ.map φ := by ext i j; rfl
  have hmap_PAP : (P.map φ)ᵀ * A.map φ * P.map φ = 1 := by
    rw [hPt, ← Matrix.map_mul, ← Matrix.map_mul, hPAP]
    ext i j; by_cases hij : i = j <;> simp [φ, hij, Matrix.one_apply]
  have hmap_PBP : (P.map φ)ᵀ * B.map φ * P.map φ = diagonal (fun i ↦ φ (d i)) := by
    rw [hPt, ← Matrix.map_mul, ← Matrix.map_mul, hPBP, diagonal_map (map_zero φ)]
  have hcongr :
      (P.map φ)ᵀ * (A.map φ + (Polynomial.X - 1 : ℝ[X]) • B.map φ) * P.map φ =
        diagonal (fun i ↦ 1 + (Polynomial.X - 1) * φ (d i)) := by
    rw [Matrix.mul_add, Matrix.add_mul, hmap_PAP, Matrix.mul_smul, Matrix.smul_mul,
      hmap_PBP, ← diagonal_one]
    ext i j; by_cases hij : i = j <;> simp [φ, hij]
  have hdet_poly := congr_arg Matrix.det hcongr
  have hdet_P : (P.map φ).det = φ P.det := by
    simpa only [RingHom.mapMatrix_apply] using (RingHom.map_det φ P).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    ← affinePencilDetPoly_def, hdet_P] at hdet_poly
  have hdet_real : P.det * A.det * P.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congr_arg Matrix.det hPAP
  have hmul : A.det * (P.det * P.det) = 1 := by linear_combination hdet_real
  calc
    affinePencilDetPoly A B = φ (A.det * (P.det * P.det)) * affinePencilDetPoly A B := by
      rw [hmul, map_one, one_mul]
    _ = φ A.det * (φ P.det * affinePencilDetPoly A B * φ P.det) := by
      simp only [map_mul, φ]; ring
    _ = Polynomial.C A.det * ∏ i : n, (1 + (Polynomial.X - 1) * Polynomial.C (d i)) := by
      rw [hdet_poly]

/-- Simultaneous congruence diagonalization of `(A, B)` when `A` is positive definite and `B` is
symmetric, bundled with the factored determinant polynomial. -/
theorem exists_simultaneous_congruence_diag_affinePencilDetPoly {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.IsSymm) :
    ∃ (P : Matrix n n ℝ) (d : n → ℝ),
      IsUnit P ∧ Pᵀ * A * P = 1 ∧ Pᵀ * B * P = diagonal d ∧
        affinePencilDetPoly A B =
          Polynomial.C A.det * ∏ i : n, (1 + (Polynomial.X - 1) * Polynomial.C (d i)) := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  exact ⟨P, d, hP, hPAP, hPBP, affinePencilDetPoly_eq_C_det_mul_prod hPAP hPBP⟩

private lemma one_add_X_sub_one_mul_C_ne_zero (c : ℝ) :
    (1 + (Polynomial.X - 1) * Polynomial.C c : ℝ[X]) ≠ 0 := by
  intro h; have h1 := congr_arg (Polynomial.eval 1) h; simp at h1

private lemma rootMultiplicity_one_add_X_sub_one_mul_C (c t : ℝ) :
    (1 + (Polynomial.X - 1) * Polynomial.C c).rootMultiplicity t =
      if 1 + (t - 1) * c = 0 then 1 else 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc1 : c * (1 - c⁻¹) = c - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hc]
    have heq : (1 + (Polynomial.X - 1) * Polynomial.C c : ℝ[X]) =
        Polynomial.C c * (Polynomial.X - Polynomial.C (1 - c⁻¹)) := by
      calc
        (1 + (Polynomial.X - 1) * Polynomial.C c : ℝ[X])
          = Polynomial.C c * Polynomial.X - Polynomial.C (c - 1) := by rw [map_sub, map_one]; ring
        _ = Polynomial.C c * (Polynomial.X - Polynomial.C (1 - c⁻¹)) := by
            rw [← hc1, map_mul, mul_sub]
    rw [heq, Polynomial.rootMultiplicity_C_mul hc, Polynomial.rootMultiplicity_X_sub_C]
    have hiff : t = 1 - c⁻¹ ↔ 1 + (t - 1) * c = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [h]; field_simp [hc]; ring
      · have h' : (t - 1) * c = -1 := by linarith
        have h'' : t - 1 = -c⁻¹ := mul_right_cancel₀ hc (by rw [h', neg_mul, inv_mul_cancel₀ hc])
        linarith
    simp [hiff]

private lemma rootMultiplicity_prod_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (t : ℝ) :
    (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Polynomial.rootMultiplicity_mul (mul_ne_zero ha_ne (Finset.prod_ne_zero_iff.mpr hs_ne)),
        ih hs_ne]

private lemma rootMultiplicity_affinePencilDetPoly_of_congruence {A B P : Matrix n n ℝ}
    {d : n → ℝ} (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d) (t : ℝ) :
    (affinePencilDetPoly A B).rootMultiplicity t =
      (Finset.univ.filter (fun i : n ↦ 1 + (t - 1) * d i = 0)).card := by
  have hdet_real : P.det * A.det * P.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congr_arg Matrix.det hPAP
  have hAdet : A.det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at hdet_real; exact zero_ne_one hdet_real
  rw [affinePencilDetPoly_eq_C_det_mul_prod hPAP hPBP,
    Polynomial.rootMultiplicity_C_mul hAdet,
    rootMultiplicity_prod_eq_sum Finset.univ _
      (fun i _ ↦ one_add_X_sub_one_mul_C_ne_zero (d i))]
  simp only [rootMultiplicity_one_add_X_sub_one_mul_C, Finset.sum_boole, Nat.cast_id]

private lemma rank_congruence {M P : Matrix n n ℝ} (hP : IsUnit P) :
    (Pᵀ * M * P).rank = M.rank := by
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPt_det : IsUnit Pᵀ.det := by simpa only [det_transpose] using hP_det
  have hrec : M = (Pᵀ)⁻¹ * (Pᵀ * M * P) * P⁻¹ := by
    calc
      M = ((Pᵀ)⁻¹ * Pᵀ) * M * (P * P⁻¹) := by
          rw [nonsing_inv_mul Pᵀ hPt_det, mul_nonsing_inv P hP_det, Matrix.one_mul, Matrix.mul_one]
      _ = (Pᵀ)⁻¹ * (Pᵀ * M * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
  refine le_antisymm
    ((Matrix.rank_mul_le_left (Pᵀ * M) P).trans (Matrix.rank_mul_le_right Pᵀ M)) ?_
  conv_lhs => rw [hrec]
  exact (Matrix.rank_mul_le_left _ P⁻¹).trans (Matrix.rank_mul_le_right (Pᵀ)⁻¹ _)

private lemma rank_affinePencil_of_congruence {A B P : Matrix n n ℝ} {d : n → ℝ}
    (hP : IsUnit P) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d) (t : ℝ) :
    (affinePencil A B t).rank =
      (Finset.univ.filter (fun i : n ↦ 1 + (t - 1) * d i ≠ 0)).card := by
  rw [← rank_congruence hP, affinePencil_congruence hPAP hPBP t, Matrix.rank_diagonal]
  exact Fintype.card_subtype _

private lemma finrank_ker_mulVecLin_eq_card_sub_rank {m : Type*} [Fintype m]
    (M : Matrix m m ℝ) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card m - M.rank := by
  have hrank : M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.range_mulVecLin]
  have hadd := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← hrank, Module.finrank_fintype_fun_eq_card] at hadd
  omega

private lemma isRoot_one_sub_inv_of_congruence {A B P : Matrix n n ℝ} {d : n → ℝ}
    (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d) {i : n} (hdi : d i ≠ 0) :
    (affinePencilDetPoly A B).IsRoot (1 - (d i)⁻¹) := by
  rw [Polynomial.IsRoot, eval_affinePencilDetPoly]
  have hdet_diag : (Pᵀ * affinePencil A B (1 - (d i)⁻¹) * P).det = 0 := by
    rw [affinePencil_congruence hPAP hPBP _, Matrix.det_diagonal]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    field_simp [hdi]; ring
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_diag
  have hdet_real : P.det * A.det * P.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congr_arg Matrix.det hPAP
  have hP0 : P.det ≠ 0 := fun hp0 ↦ by
    rw [hp0, zero_mul, zero_mul] at hdet_real; exact zero_ne_one hdet_real
  have h1 : P.det * ((affinePencil A B (1 - (d i)⁻¹)).det * P.det) = 0 := by
    linear_combination hdet_diag
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hP0)).resolve_right hP0

private lemma nonneg_diag_of_no_root_gt_one {A B P : Matrix n n ℝ} {d : n → ℝ}
    (hA : A.PosDef) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d)
    (hno : pencilMinRootGtOneMult (affinePencilDetPoly A B) = 0) :
    ∀ i : n, 0 ≤ d i := by
  intro i; by_contra hneg; push Not at hneg
  have hr1 : 1 < 1 - (d i)⁻¹ := by have := inv_lt_zero.mpr hneg; linarith
  have hpos := (pencilMinRootGtOneMult_pos_iff (affinePencilDetPoly_ne_zero hA B)).mpr
    ⟨1 - (d i)⁻¹, hr1, isRoot_one_sub_inv_of_congruence hPAP hPBP hneg.ne⟩
  omega

/-- **Pencil positive definiteness without roots `> 1`.** If `A` is positive definite, `B` is
symmetric, and `affinePencilDetPoly A B` has no real root strictly greater than `1`, then
`affinePencil A B t` is positive definite for all `t ≥ 1`. -/
theorem affinePencil_posDef_of_no_root_gt_one {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hno : pencilMinRootGtOneMult (affinePencilDetPoly A B) = 0)
    {t : ℝ} (ht : 1 ≤ t) : (affinePencil A B t).PosDef := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  have hd := nonneg_diag_of_no_root_gt_one hA hPAP hPBP hno
  rw [posDef_iff_forall_pos_of_congruence_diag hP (affinePencil_congruence hPAP hPBP t)]
  intro i; have := mul_nonneg (sub_nonneg.mpr ht) (hd i); linarith

/-- **Full rank without roots `> 1`.** If `A` is positive definite, `B` is symmetric, and
`affinePencilDetPoly A B` has no real root strictly greater than `1`, then `affinePencil A B t` has
full rank `Fintype.card n` for all `t ≥ 1`. -/
theorem rank_affinePencil_of_no_root_gt_one {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hno : pencilMinRootGtOneMult (affinePencilDetPoly A B) = 0)
    {t : ℝ} (ht : 1 ≤ t) : (affinePencil A B t).rank = Fintype.card n := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  have hd := nonneg_diag_of_no_root_gt_one hA hPAP hPBP hno
  rw [rank_affinePencil_of_congruence hP hPAP hPBP t]
  have huniv : Finset.univ.filter (fun i : n ↦ 1 + (t - 1) * d i ≠ 0) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := mul_nonneg (sub_nonneg.mpr ht) (hd i); linarith
  rw [huniv, Finset.card_univ]

private lemma one_add_minRoot_mul_diag_nonneg {A B P : Matrix n n ℝ} {d : n → ℝ}
    (hA : A.PosDef) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d)
    (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)) :
    ∀ i : n, 0 ≤ 1 + (pencilMinRootGtOne (affinePencilDetPoly A B) - 1) * d i := by
  let τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)
  have hτ₁ : 1 < τ₁ := one_lt_pencilMinRootGtOne hpos
  intro i
  by_cases hdi : 0 ≤ d i
  · have := mul_nonneg (sub_nonneg.mpr hτ₁.le) hdi; linarith
  · push Not at hdi
    have hr1 : 1 < 1 - (d i)⁻¹ := by have := inv_lt_zero.mpr hdi; linarith
    have hle := pencilMinRootGtOne_le_of_isRoot (affinePencilDetPoly_ne_zero hA B) hr1
      (isRoot_one_sub_inv_of_congruence hPAP hPBP hdi.ne)
    have hmul : (τ₁ - 1) * (-d i) ≤ -(d i)⁻¹ * (-d i) :=
      mul_le_mul_of_nonneg_right (by linarith) (neg_pos.mpr hdi).le
    rw [neg_mul_neg, inv_mul_cancel₀ hdi.ne] at hmul; linarith

private lemma one_add_mem_Ico_mul_diag_pos {A B P : Matrix n n ℝ} {d : n → ℝ}
    (hA : A.PosDef) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal d)
    (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B))
    {t : ℝ} (ht : t ∈ Set.Ico 1 (pencilMinRootGtOne (affinePencilDetPoly A B))) :
    ∀ i : n, 0 < 1 + (t - 1) * d i := by
  have hnonneg := one_add_minRoot_mul_diag_nonneg hA hPAP hPBP hpos
  intro i
  by_cases hdi : 0 ≤ d i
  · have := mul_nonneg (sub_nonneg.mpr ht.1) hdi; linarith
  · push Not at hdi
    have := mul_lt_mul_of_neg_right (sub_lt_sub_right ht.2 1) hdi; linarith [hnonneg i]

/-- **Positive definiteness up to the first singularity root.** When
`0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)`, `affinePencil A B t` is positive definite
for every `t ∈ Set.Ico 1 (pencilMinRootGtOne (affinePencilDetPoly A B))`. -/
theorem affinePencil_posDef_of_mem_Ico {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm)
    (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)) {t : ℝ}
    (ht : t ∈ Set.Ico 1 (pencilMinRootGtOne (affinePencilDetPoly A B))) :
    (affinePencil A B t).PosDef := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  rw [posDef_iff_forall_pos_of_congruence_diag hP (affinePencil_congruence hPAP hPBP t)]
  exact one_add_mem_Ico_mul_diag_pos hA hPAP hPBP hpos ht

/-- **Full rank up to the first singularity root.** When
`0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)`, `affinePencil A B t` has full rank
`Fintype.card n` for every `t ∈ Set.Ico 1 (pencilMinRootGtOne (affinePencilDetPoly A B))`. -/
theorem rank_affinePencil_of_mem_Ico {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm)
    (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)) {t : ℝ}
    (ht : t ∈ Set.Ico 1 (pencilMinRootGtOne (affinePencilDetPoly A B))) :
    (affinePencil A B t).rank = Fintype.card n := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  have hd_pos := one_add_mem_Ico_mul_diag_pos hA hPAP hPBP hpos ht
  rw [rank_affinePencil_of_congruence hP hPAP hPBP t]
  have huniv : Finset.univ.filter (fun i : n ↦ 1 + (t - 1) * d i ≠ 0) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (hd_pos i).ne'
  rw [huniv, Finset.card_univ]

/-- **Positive semidefiniteness at the first singularity root.** When
`0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)`, `affinePencil A B τ₁` is positive
semidefinite at `τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)`. -/
theorem affinePencil_posSemidef_at_minRoot {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)) :
    (affinePencil A B (pencilMinRootGtOne (affinePencilDetPoly A B))).PosSemidef := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  rw [posSemidef_iff_forall_nonneg_of_congruence_diag hP (affinePencil_congruence hPAP hPBP _)]
  exact one_add_minRoot_mul_diag_nonneg hA hPAP hPBP hpos

/-- **Loss of positive semidefiniteness past the first singularity root.** When
`0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)`, `affinePencil A B t` is not positive
semidefinite for any `t > pencilMinRootGtOne (affinePencilDetPoly A B)`. -/
theorem not_posSemidef_affinePencil_of_gt {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B))
    {t : ℝ} (ht : pencilMinRootGtOne (affinePencilDetPoly A B) < t) :
    ¬ (affinePencil A B t).PosSemidef := by
  let τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)
  have hτ₁ : 1 < τ₁ := one_lt_pencilMinRootGtOne hpos
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  have hmult_pos : 0 < (Finset.univ.filter (fun i : n ↦ 1 + (τ₁ - 1) * d i = 0)).card := by
    rw [← rootMultiplicity_affinePencilDetPoly_of_congruence hPAP hPBP τ₁,
      ← rootMultiplicity_pencilMinRootGtOne hpos]; exact hpos
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hmult_pos
  have hzero : 1 + (τ₁ - 1) * d i₀ = 0 := (Finset.mem_filter.mp hi₀).2
  have hd_neg : d i₀ < 0 := by
    by_contra hge; push Not at hge
    have := mul_nonneg (sub_nonneg.mpr hτ₁.le) hge; linarith
  rw [posSemidef_iff_forall_nonneg_of_congruence_diag hP (affinePencil_congruence hPAP hPBP t)]
  push Not
  refine ⟨i₀, ?_⟩
  have := mul_lt_mul_of_neg_right (sub_lt_sub_right ht 1) hd_neg; linarith

/-- **Root multiplicity equals matrix nullity at the first singularity root.** -/
theorem affinePencil_rootMultiplicity_eq_nullity {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)) :
    pencilMinRootGtOneMult (affinePencilDetPoly A B) =
      Fintype.card n -
        (affinePencil A B (pencilMinRootGtOne (affinePencilDetPoly A B))).rank := by
  let τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  rw [rootMultiplicity_pencilMinRootGtOne hpos,
    rootMultiplicity_affinePencilDetPoly_of_congruence hPAP hPBP τ₁,
    rank_affinePencil_of_congruence hP hPAP hPBP τ₁]
  have hsum :
      (Finset.univ.filter (fun i : n ↦ 1 + (τ₁ - 1) * d i = 0)).card +
        (Finset.univ.filter (fun i : n ↦ 1 + (τ₁ - 1) * d i ≠ 0)).card =
        Fintype.card n := by
    simpa only [Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
        (fun i : n ↦ 1 + (τ₁ - 1) * d i = 0))
  omega

/-- **Root multiplicity equals kernel dimension at the first singularity root.** -/
theorem affinePencil_rootMultiplicity_eq_finrank_ker {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsSymm) (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)) :
    pencilMinRootGtOneMult (affinePencilDetPoly A B) =
      Module.finrank ℝ (LinearMap.ker
        (affinePencil A B (pencilMinRootGtOne (affinePencilDetPoly A B))).mulVecLin) := by
  rw [affinePencil_rootMultiplicity_eq_nullity hA hB hpos,
    finrank_ker_mulVecLin_eq_card_sub_rank]

end CongruenceAndSpectrum

/-! ### 4. Pencil Resolvent Limit Theorem -/

section ResolventLimit

section DotProductHelpers

variable {n : Type*} [Fintype n]

/-- If `(2 : ℝ) • (M *ᵥ α) = v`, then `α ⬝ᵥ (M *ᵥ α) = (1 / 2 : ℝ) * (α ⬝ᵥ v)`. -/
theorem dotProduct_mulVec_eq_half_dotProduct_of_two_smul {M : Matrix n n ℝ} {α v : n → ℝ}
    (hα : (2 : ℝ) • (M *ᵥ α) = v) :
    α ⬝ᵥ (M *ᵥ α) = (1 / 2 : ℝ) * (α ⬝ᵥ v) := by
  rw [← hα, dotProduct_smul, smul_eq_mul]; ring

/-- When `M` is symmetric, the value `α ⬝ᵥ (M *ᵥ α)` is independent of the choice of solution
`α` to `(2 : ℝ) • (M *ᵥ α) = v`. -/
theorem dotProduct_mulVec_eq_of_two_smul_eq {M : Matrix n n ℝ} (hM : M.IsSymm)
    {α₁ α₂ v : n → ℝ} (h₁ : (2 : ℝ) • (M *ᵥ α₁) = v) (h₂ : (2 : ℝ) • (M *ᵥ α₂) = v) :
    α₁ ⬝ᵥ (M *ᵥ α₁) = α₂ ⬝ᵥ (M *ᵥ α₂) := by
  have hhalf₁ : M *ᵥ α₁ = (1 / 2 : ℝ) • v := by rw [← h₁, smul_smul]; norm_num
  have hhalf₂ : M *ᵥ α₂ = (1 / 2 : ℝ) • v := by rw [← h₂, smul_smul]; norm_num
  calc
    α₁ ⬝ᵥ (M *ᵥ α₁) = α₁ ⬝ᵥ (M *ᵥ α₂) := by rw [hhalf₁, hhalf₂]
    _ = (M *ᵥ α₁) ⬝ᵥ α₂ := by rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
    _ = α₂ ⬝ᵥ (M *ᵥ α₂) := by rw [dotProduct_comm, hhalf₁, hhalf₂]

end DotProductHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inv_affinePencil_eq_mul_diagonal_mul_transpose {A B P : Matrix n n ℝ}
    {μ : n → ℝ} (hP : IsUnit P) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal μ)
    {t : ℝ} (ht : ∀ i, 1 + (t - 1) * μ i ≠ 0) :
    (affinePencil A B t)⁻¹ = P * diagonal (fun i ↦ (1 + (t - 1) * μ i)⁻¹) * Pᵀ := by
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hdiag_mul :
      diagonal (fun i ↦ (1 + (t - 1) * μ i)⁻¹) * diagonal (fun i ↦ 1 + (t - 1) * μ i) = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j <;> simp [hij, ht, Matrix.one_apply]
  refine inv_eq_left_inv ?_
  calc
    (P * diagonal (fun i ↦ (1 + (t - 1) * μ i)⁻¹) * Pᵀ) * affinePencil A B t
      = (P * (diagonal (fun i ↦ (1 + (t - 1) * μ i)⁻¹) * (Pᵀ * affinePencil A B t * P))) *
          P⁻¹ := by simp only [Matrix.mul_assoc, mul_nonsing_inv P hP_det, Matrix.mul_one]
    _ = 1 := by
        rw [affinePencil_congruence hPAP hPBP t, hdiag_mul, Matrix.mul_one,
          mul_nonsing_inv P hP_det]

private lemma resolvent_quad_eq_sum {A B P : Matrix n n ℝ} {μ : n → ℝ}
    (hP : IsUnit P) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal μ)
    {t : ℝ} (ht : ∀ i, 1 + (t - 1) * μ i ≠ 0) (v : n → ℝ) :
    (1 / 4 : ℝ) * (v ⬝ᵥ (affinePencil A B t)⁻¹ *ᵥ v) =
      (1 / 4 : ℝ) * ∑ i : n, ((Pᵀ *ᵥ v) i) ^ 2 / (1 + (t - 1) * μ i) := by
  rw [inv_affinePencil_eq_mul_diagonal_mul_transpose hP hPAP hPBP ht,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct]
  simp only [mulVec_diagonal]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma exists_two_smul_mulVec_iff_forall_eq_zero {A B P : Matrix n n ℝ} {μ : n → ℝ}
    (hP : IsUnit P) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = diagonal μ)
    (τ₁ : ℝ) (v : n → ℝ) :
    (∃ α : n → ℝ, (2 : ℝ) • (affinePencil A B τ₁ *ᵥ α) = v) ↔
      ∀ i : n, 1 + (τ₁ - 1) * μ i = 0 → (Pᵀ *ᵥ v) i = 0 := by
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPt_det : IsUnit Pᵀ.det := by simpa only [det_transpose] using hP_det
  constructor
  · rintro ⟨α, hα⟩ i hi
    have hγ : (Pᵀ * affinePencil A B τ₁ * P) *ᵥ (P⁻¹ *ᵥ ((2 : ℝ) • α)) = Pᵀ *ᵥ v := by
      calc
        (Pᵀ * affinePencil A B τ₁ * P) *ᵥ (P⁻¹ *ᵥ ((2 : ℝ) • α))
          = Pᵀ *ᵥ (affinePencil A B τ₁ *ᵥ ((P * P⁻¹) *ᵥ ((2 : ℝ) • α))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Pᵀ *ᵥ v := by rw [mul_nonsing_inv P hP_det, Matrix.one_mulVec, Matrix.mulVec_smul, hα]
    rw [affinePencil_congruence hPAP hPBP τ₁] at hγ
    have hi_eq := congr_fun hγ i
    rw [mulVec_diagonal, hi, zero_mul] at hi_eq; exact hi_eq.symm
  · intro hv
    let γ : n → ℝ := fun i ↦ (Pᵀ *ᵥ v) i / (1 + (τ₁ - 1) * μ i)
    refine ⟨(1 / 2 : ℝ) • (P *ᵥ γ), ?_⟩
    have hdiag : diagonal (fun i ↦ 1 + (τ₁ - 1) * μ i) *ᵥ γ = Pᵀ *ᵥ v := by
      ext i; rw [mulVec_diagonal]
      by_cases hi : 1 + (τ₁ - 1) * μ i = 0
      · simp [γ, hi, hv i hi]
      · dsimp [γ]; field_simp [hi]
    have hPt_eq : Pᵀ *ᵥ ((2 : ℝ) • (affinePencil A B τ₁ *ᵥ ((1 / 2 : ℝ) • (P *ᵥ γ)))) =
        Pᵀ *ᵥ v := by
      calc
        Pᵀ *ᵥ ((2 : ℝ) • (affinePencil A B τ₁ *ᵥ ((1 / 2 : ℝ) • (P *ᵥ γ))))
          = (Pᵀ * affinePencil A B τ₁ * P) *ᵥ γ := by
              simp only [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
              norm_num
        _ = Pᵀ *ᵥ v := by rw [affinePencil_congruence hPAP hPBP τ₁, hdiag]
    calc
      (2 : ℝ) • (affinePencil A B τ₁ *ᵥ ((1 / 2 : ℝ) • (P *ᵥ γ)))
        = (Pᵀ)⁻¹ *ᵥ (Pᵀ *ᵥ ((2 : ℝ) • (affinePencil A B τ₁ *ᵥ ((1 / 2 : ℝ) • (P *ᵥ γ))))) := by
            rw [Matrix.mulVec_mulVec, nonsing_inv_mul Pᵀ hPt_det, Matrix.one_mulVec]
      _ = v := by rw [hPt_eq, Matrix.mulVec_mulVec, nonsing_inv_mul Pᵀ hPt_det, Matrix.one_mulVec]

/-- **Resolvent convergence at the first singularity root.** Under `A.PosDef` and `B.IsSymm`, when
`0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)` and `α` solves
`(2 : ℝ) • (affinePencil A B τ₁ *ᵥ α) = d₀ + (τ₁ - 1) • d₁` at
`τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)`, the quadratic form
`(1 / 4) * ((d₀ + (t - 1) • d₁) ⬝ᵥ (affinePencil A B t)⁻¹ *ᵥ (d₀ + (t - 1) • d₁))`
converges as `t → τ₁⁻` (`𝓝[<] τ₁`) to `α ⬝ᵥ (affinePencil A B τ₁ *ᵥ α)`. -/
theorem tendsto_affinePencil_resolvent_of_exists_mulVec
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm)
    (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B))
    {d₀ d₁ α : n → ℝ}
    (hα : (2 : ℝ) • (affinePencil A B (pencilMinRootGtOne (affinePencilDetPoly A B)) *ᵥ α) =
      d₀ + (pencilMinRootGtOne (affinePencilDetPoly A B) - 1) • d₁) :
    Filter.Tendsto
      (fun t ↦ (1 / 4 : ℝ) *
        ((d₀ + (t - 1) • d₁) ⬝ᵥ (affinePencil A B t)⁻¹ *ᵥ (d₀ + (t - 1) • d₁)))
      (𝓝[<] (pencilMinRootGtOne (affinePencilDetPoly A B)))
      (nhds (α ⬝ᵥ (affinePencil A B (pencilMinRootGtOne (affinePencilDetPoly A B)) *ᵥ α))) := by
  let τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)
  have hτ₁ : 1 < τ₁ := one_lt_pencilMinRootGtOne hpos
  obtain ⟨P, μ, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  let γ : n → ℝ := P⁻¹ *ᵥ ((2 : ℝ) • α)
  have hPγ : P *ᵥ γ = (2 : ℝ) • α := by
    dsimp [γ]; rw [Matrix.mulVec_mulVec, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP),
      Matrix.one_mulVec]
  have hγ_diag : ∀ i : n, (1 + (τ₁ - 1) * μ i) * γ i = (Pᵀ *ᵥ (d₀ + (τ₁ - 1) • d₁)) i := by
    have hmul : (Pᵀ * affinePencil A B τ₁ * P) *ᵥ γ = Pᵀ *ᵥ (d₀ + (τ₁ - 1) • d₁) := by
      calc
        (Pᵀ * affinePencil A B τ₁ * P) *ᵥ γ
          = Pᵀ *ᵥ (affinePencil A B τ₁ *ᵥ (P *ᵥ γ)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Pᵀ *ᵥ (d₀ + (τ₁ - 1) • d₁) := by rw [hPγ, Matrix.mulVec_smul, hα]
    rw [affinePencil_congruence hPAP hPBP τ₁] at hmul
    intro i; simpa [mulVec_diagonal] using congr_fun hmul i
  let c₀ : n → ℝ := Pᵀ *ᵥ d₀
  let c₁ : n → ℝ := Pᵀ *ᵥ d₁
  have hw : ∀ t : ℝ, ∀ i : n, (Pᵀ *ᵥ (d₀ + (t - 1) • d₁)) i = c₀ i + (t - 1) * c₁ i := fun t i ↦ by
    simp [c₀, c₁, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hlim_coord : ∀ i : n,
      Filter.Tendsto (fun t ↦ (c₀ i + (t - 1) * c₁ i) ^ 2 / (1 + (t - 1) * μ i))
        (𝓝[<] τ₁) (nhds ((1 + (τ₁ - 1) * μ i) * (γ i) ^ 2)) := by
    intro i
    by_cases hi : 1 + (τ₁ - 1) * μ i = 0
    · have hwτ : c₀ i + (τ₁ - 1) * c₁ i = 0 := by rw [← hw τ₁ i, ← hγ_diag i, hi, zero_mul]
      have hμ_ne : μ i ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, add_zero] at hi; exact one_ne_zero hi
      have h_eq : ∀ᶠ t in 𝓝[<] τ₁,
          (c₀ i + (t - 1) * c₁ i) ^ 2 / (1 + (t - 1) * μ i) = (t - τ₁) * ((c₁ i) ^ 2 / μ i) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ₁)
        have hnum : c₀ i + (t - 1) * c₁ i = (t - τ₁) * c₁ i := by linear_combination hwτ
        have hden : 1 + (t - 1) * μ i = (t - τ₁) * μ i := by linear_combination hi
        rw [hnum, hden]; field_simp [sub_ne_zero.mpr ht.ne, hμ_ne]
      rw [hi, zero_mul]
      refine Filter.Tendsto.congr' (EventuallyEq.symm h_eq) ?_
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ ↦ (t - τ₁) * ((c₁ i) ^ 2 / μ i)).tendsto τ₁)
    · have hdiv :
          Filter.Tendsto (fun t ↦ (c₀ i + (t - 1) * c₁ i) ^ 2 / (1 + (t - 1) * μ i))
            (𝓝[<] τ₁) (nhds ((c₀ i + (τ₁ - 1) * c₁ i) ^ 2 / (1 + (τ₁ - 1) * μ i))) :=
        (tendsto_nhdsWithin_of_tendsto_nhds
          ((by fun_prop : Continuous fun t : ℝ ↦ (c₀ i + (t - 1) * c₁ i) ^ 2).tendsto τ₁)).div
          (tendsto_nhdsWithin_of_tendsto_nhds
            ((by fun_prop : Continuous fun t : ℝ ↦ 1 + (t - 1) * μ i).tendsto τ₁)) hi
      have heq_lim : (c₀ i + (τ₁ - 1) * c₁ i) ^ 2 / (1 + (τ₁ - 1) * μ i) =
          (1 + (τ₁ - 1) * μ i) * (γ i) ^ 2 := by rw [← hw τ₁ i, ← hγ_diag i]; field_simp [hi]
      rwa [heq_lim] at hdiv
  have hlim_eq :
      (1 / 4 : ℝ) * ∑ i : n, (1 + (τ₁ - 1) * μ i) * (γ i) ^ 2 =
        α ⬝ᵥ (affinePencil A B τ₁ *ᵥ α) := by
    have hsum_dot : ∑ i : n, (1 + (τ₁ - 1) * μ i) * (γ i) ^ 2 =
        γ ⬝ᵥ (diagonal (fun i ↦ 1 + (τ₁ - 1) * μ i) *ᵥ γ) := by
      rw [dotProduct]; simp only [mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hquad : γ ⬝ᵥ (diagonal (fun i ↦ 1 + (τ₁ - 1) * μ i) *ᵥ γ) =
        4 * (α ⬝ᵥ (affinePencil A B τ₁ *ᵥ α)) := by
      calc
        γ ⬝ᵥ (diagonal (fun i ↦ 1 + (τ₁ - 1) * μ i) *ᵥ γ)
          = ((2 : ℝ) • α) ⬝ᵥ (affinePencil A B τ₁ *ᵥ ((2 : ℝ) • α)) := by
              rw [← affinePencil_congruence hPAP hPBP τ₁, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                Matrix.transpose_transpose, hPγ]
        _ = 4 * (α ⬝ᵥ (affinePencil A B τ₁ *ᵥ α)) := by
              rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              ring
    rw [hsum_dot, hquad]; ring
  rw [← hlim_eq]
  refine Filter.Tendsto.congr' ?_
    ((tendsto_finsetSum Finset.univ fun i _ ↦ hlim_coord i).const_mul (1 / 4 : ℝ))
  filter_upwards [Ioo_mem_nhdsLT hτ₁] with t ht
  have hpos_diag := one_add_mem_Ico_mul_diag_pos hA hPAP hPBP hpos ⟨ht.1.le, ht.2⟩
  rw [resolvent_quad_eq_sum hP hPAP hPBP (fun i ↦ (hpos_diag i).ne') (d₀ + (t - 1) • d₁)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hw t i]

/-- **Resolvent divergence at the first singularity root.** Under `A.PosDef` and `B.IsSymm`, when
`0 < pencilMinRootGtOneMult (affinePencilDetPoly A B)` and `d₀ + (τ₁ - 1) • d₁` does not lie in
the range of `α ↦ (2 : ℝ) • (affinePencil A B τ₁ *ᵥ α)` at
`τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)`, the quadratic form
`(1 / 4) * ((d₀ + (t - 1) • d₁) ⬝ᵥ (affinePencil A B t)⁻¹ *ᵥ (d₀ + (t - 1) • d₁))`
diverges to `+∞` (`Filter.atTop`) as `t → τ₁⁻` (`𝓝[<] τ₁`). -/
theorem tendsto_affinePencil_resolvent_atTop_of_not_exists_mulVec
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm)
    (hpos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B))
    {d₀ d₁ : n → ℝ}
    (hnot : ¬ ∃ α : n → ℝ,
      (2 : ℝ) • (affinePencil A B (pencilMinRootGtOne (affinePencilDetPoly A B)) *ᵥ α) =
        d₀ + (pencilMinRootGtOne (affinePencilDetPoly A B) - 1) • d₁) :
    Filter.Tendsto
      (fun t ↦ (1 / 4 : ℝ) *
        ((d₀ + (t - 1) • d₁) ⬝ᵥ (affinePencil A B t)⁻¹ *ᵥ (d₀ + (t - 1) • d₁)))
      (𝓝[<] (pencilMinRootGtOne (affinePencilDetPoly A B)))
      Filter.atTop := by
  let τ₁ := pencilMinRootGtOne (affinePencilDetPoly A B)
  have hτ₁ : 1 < τ₁ := one_lt_pencilMinRootGtOne hpos
  obtain ⟨P, μ, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  have hiff := exists_two_smul_mulVec_iff_forall_eq_zero hP hPAP hPBP τ₁ (d₀ + (τ₁ - 1) • d₁)
  have hbad : ∃ i : n, 1 + (τ₁ - 1) * μ i = 0 ∧ (Pᵀ *ᵥ (d₀ + (τ₁ - 1) • d₁)) i ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hnot (hiff.mpr hnone)
  obtain ⟨i₀, hi₀_zero, hi₀_ne⟩ := hbad
  let c₀ : n → ℝ := Pᵀ *ᵥ d₀
  let c₁ : n → ℝ := Pᵀ *ᵥ d₁
  have hw : ∀ t : ℝ, ∀ i : n, (Pᵀ *ᵥ (d₀ + (t - 1) • d₁)) i = c₀ i + (t - 1) * c₁ i := fun t i ↦ by
    simp [c₀, c₁, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hnum_lim :
      Filter.Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * (c₀ i₀ + (t - 1) * c₁ i₀) ^ 2)
        (𝓝[<] τ₁) (nhds ((1 / 4 : ℝ) * (c₀ i₀ + (τ₁ - 1) * c₁ i₀) ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 / 4 : ℝ) * (c₀ i₀ + (t - 1) * c₁ i₀) ^ 2).tendsto
        τ₁)
  have hnum_pos : 0 < (1 / 4 : ℝ) * (c₀ i₀ + (τ₁ - 1) * c₁ i₀) ^ 2 := by
    rw [← hw τ₁ i₀]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hi₀_ne)
  have hmem : Set.Ioo 1 τ₁ ∈ 𝓝[<] τ₁ := Ioo_mem_nhdsLT hτ₁
  have hden_nhds : Filter.Tendsto (fun t : ℝ ↦ 1 + (t - 1) * μ i₀) (𝓝[<] τ₁) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [hi₀_zero] using tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ ↦ 1 + (t - 1) * μ i₀).tendsto τ₁)
    · filter_upwards [hmem] with t ht
      exact one_add_mem_Ico_mul_diag_pos hA hPAP hPBP hpos ⟨ht.1.le, ht.2⟩ i₀
  have hterm_atTop :
      Filter.Tendsto
        (fun t : ℝ ↦ (1 / 4 : ℝ) * ((c₀ i₀ + (t - 1) * c₁ i₀) ^ 2 / (1 + (t - 1) * μ i₀)))
        (𝓝[<] τ₁) Filter.atTop := by
    simpa only [Pi.inv_apply, div_eq_mul_inv, mul_assoc] using
      hnum_lim.pos_mul_atTop hnum_pos hden_nhds.inv_tendsto_nhdsGT_zero
  refine Filter.tendsto_atTop_mono' (𝓝[<] τ₁) ?_ hterm_atTop
  filter_upwards [hmem] with t ht
  have hpos_diag := one_add_mem_Ico_mul_diag_pos hA hPAP hPBP hpos ⟨ht.1.le, ht.2⟩
  rw [resolvent_quad_eq_sum hP hPAP hPBP (fun i ↦ (hpos_diag i).ne') (d₀ + (t - 1) • d₁),
    ← hw t i₀]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i : n ↦ ((Pᵀ *ᵥ (d₀ + (t - 1) • d₁)) i) ^ 2 / (1 + (t - 1) * μ i))
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hpos_diag i).le) (Finset.mem_univ i₀)) (by norm_num)

end ResolventLimit

/-! ### 5. Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- **Two-dimensional witness with a root strictly greater than `1`.** Taking `A = 1` and
`B = diagonal ![-1, 1]` yields `affinePencilDetPoly A B = (2 - X) * X` with unique root `2 > 1`
of multiplicity `1`, positive definiteness on `[1, 2)`, positive semidefiniteness with rank `1`
(nullity `1`) at `t = 2`, failure of positive semidefiniteness for `t > 2`, convergence of the
resolvent along `d₀ = ![-1, 2]`, `d₁ = ![1, 0]` to `1 / 2`, and divergence to `atTop` along
`d₀ = ![1, 0]`, `d₁ = 0`. -/
theorem affinePencil_root_gt_one_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
    let p := affinePencilDetPoly A B
    A.PosDef ∧ B.IsSymm ∧ 0 < pencilMinRootGtOneMult p ∧
      pencilMinRootGtOne p = 2 ∧ pencilMinRootGtOneMult p = 1 ∧
      (affinePencil A B (3 / 2 : ℝ)).PosDef ∧
      (affinePencil A B 2).PosSemidef ∧
      (affinePencil A B 2).rank = 1 ∧
      ¬ (affinePencil A B 3).PosSemidef ∧
      Filter.Tendsto
        (fun t ↦ (1 / 4 : ℝ) *
          ((![(-1 : ℝ), 2] + (t - 1) • ![(1 : ℝ), 0]) ⬝ᵥ
            (affinePencil A B t)⁻¹ *ᵥ (![(-1 : ℝ), 2] + (t - 1) • ![(1 : ℝ), 0])))
        (𝓝[<] (2 : ℝ)) (nhds (1 / 2 : ℝ)) ∧
      Filter.Tendsto
        (fun t ↦ (1 / 4 : ℝ) *
          ((![(1 : ℝ), 0] + (t - 1) • (0 : Fin 2 → ℝ)) ⬝ᵥ
            (affinePencil A B t)⁻¹ *ᵥ (![(1 : ℝ), 0] + (t - 1) • (0 : Fin 2 → ℝ))))
        (𝓝[<] (2 : ℝ)) Filter.atTop := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
  have hA : A.PosDef := PosDef.one
  have hB : B.IsSymm := isSymm_diagonal _
  have hPAP : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * A * 1 = 1 := by simp [A]
  have hPBP : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * B * 1 = diagonal ![-1, 1] := by simp [B]
  have hp_factor : affinePencilDetPoly A B = -(Polynomial.X - Polynomial.C 2) * Polynomial.X := by
    rw [affinePencilDetPoly_eq_C_det_mul_prod hPAP hPBP, Matrix.det_one, map_one, one_mul,
      Fin.prod_univ_two]
    change (1 + (Polynomial.X - 1) * Polynomial.C (-1)) *
      (1 + (Polynomial.X - 1) * Polynomial.C 1) = _
    simp only [map_neg, map_one, map_ofNat]; ring
  have hroot2 : (affinePencilDetPoly A B).IsRoot 2 := by rw [Polynomial.IsRoot, hp_factor]; simp
  have hmult_pos : 0 < pencilMinRootGtOneMult (affinePencilDetPoly A B) :=
    (pencilMinRootGtOneMult_pos_iff (affinePencilDetPoly_ne_zero hA B)).mpr ⟨2, by norm_num, hroot2⟩
  have hτ_gt1 := one_lt_pencilMinRootGtOne hmult_pos
  have hτ_root := isRoot_pencilMinRootGtOne hmult_pos
  have hτ_eq : pencilMinRootGtOne (affinePencilDetPoly A B) = 2 := by
    have hτ_eval : (-(Polynomial.X - Polynomial.C 2 : ℝ[X]) * Polynomial.X).eval
        (pencilMinRootGtOne (affinePencilDetPoly A B)) = 0 := by rw [← hp_factor]; exact hτ_root
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hτ_eval
    rcases mul_eq_zero.mp hτ_eval with h1 | h0 <;> linarith
  have hmult_eq : pencilMinRootGtOneMult (affinePencilDetPoly A B) = 1 := by
    rw [rootMultiplicity_pencilMinRootGtOne hmult_pos, hτ_eq,
      rootMultiplicity_affinePencilDetPoly_of_congruence hPAP hPBP 2]
    have hset : Finset.univ.filter
        (fun i : Fin 2 ↦ (1 : ℝ) + ((2 : ℝ) - 1) * (![-1, 1] : Fin 2 → ℝ) i = 0) = {0} := by
      ext i; fin_cases i <;> norm_num
    rw [hset, Finset.card_singleton]
  have hrank_2 : (affinePencil A B 2).rank = 1 := by
    have hnull := affinePencil_rootMultiplicity_eq_nullity hA hB hmult_pos
    rw [hmult_eq, hτ_eq, Fintype.card_fin] at hnull
    have hle : (affinePencil A B 2).rank ≤ 2 := by
      simpa only [Fintype.card_fin] using (affinePencil A B 2).rank_le_card_height
    omega
  have hα : (2 : ℝ) • (affinePencil A B 2 *ᵥ ![(0 : ℝ), 1 / 2]) =
      ![(-1 : ℝ), 2] + ((2 : ℝ) - 1) • ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;>
      simp [A, B, affinePencil_apply, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hq : (![(0 : ℝ), 1 / 2] ⬝ᵥ (affinePencil A B 2 *ᵥ ![(0 : ℝ), 1 / 2])) = 1 / 2 := by
    simp [A, B, affinePencil_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hnot_div : ¬ ∃ α : Fin 2 → ℝ,
      (2 : ℝ) • (affinePencil A B 2 *ᵥ α) =
        ![(1 : ℝ), 0] + ((2 : ℝ) - 1) • (0 : Fin 2 → ℝ) := by
    rintro ⟨α, hα'⟩; have h0 := congr_fun hα' 0
    simp [A, B, affinePencil_apply, mulVec, dotProduct, Fin.sum_univ_two] at h0; linarith
  have hlim_conv := tendsto_affinePencil_resolvent_of_exists_mulVec hA hB hmult_pos
    (by simpa only [hτ_eq] using hα)
  have hlim_div := tendsto_affinePencil_resolvent_atTop_of_not_exists_mulVec hA hB hmult_pos
    (by simpa only [hτ_eq] using hnot_div)
  rw [hτ_eq, hq] at hlim_conv; rw [hτ_eq] at hlim_div
  exact ⟨hA, hB, hmult_pos, hτ_eq, hmult_eq,
    affinePencil_posDef_of_mem_Ico hA hB hmult_pos ⟨by norm_num, by rw [hτ_eq]; norm_num⟩,
    by simpa only [hτ_eq] using affinePencil_posSemidef_at_minRoot hA hB hmult_pos,
    hrank_2, not_posSemidef_affinePencil_of_gt hA hB hmult_pos (by rw [hτ_eq]; norm_num),
    hlim_conv, hlim_div⟩

/-- **Two-dimensional witness without roots greater than `1`.** Taking `A = diagonal ![2, 3]`
and `B = diagonal ![0, 1]` yields `affinePencilDetPoly A B = C 6 * (1 + (X - 1) * C (1 / 3))`
with sole root `-2 < 1`, so `pencilMinRootGtOneMult p = 0`, `affinePencil A B t` stays positive
definite for every `t ≥ 1`, and its rank equals `2` for every `t ≥ 1`. -/
theorem affinePencil_no_root_gt_one_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    A.PosDef ∧ B.IsSymm ∧ pencilMinRootGtOneMult (affinePencilDetPoly A B) = 0 ∧
      (∀ t ≥ 1, (affinePencil A B t).PosDef) ∧
      (∀ t ≥ 1, (affinePencil A B t).rank = 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  have hA : A.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hB : B.IsSymm := isSymm_diagonal _
  have hno : pencilMinRootGtOneMult (affinePencilDetPoly A B) = 0 := by
    by_contra hne
    obtain ⟨r, hr1, hroot⟩ :=
      (pencilMinRootGtOneMult_pos_iff (affinePencilDetPoly_ne_zero hA B)).mp
        (Nat.pos_of_ne_zero hne)
    rw [Polynomial.IsRoot, eval_affinePencilDetPoly] at hroot
    have hdiag : affinePencil A B r = diagonal ![2, 3 + (r - 1)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, affinePencil_apply]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two] at hroot
    simp at hroot; linarith
  exact ⟨hA, hB, hno,
    fun t ht ↦ affinePencil_posDef_of_no_root_gt_one hA hB hno ht,
    fun t ht ↦ by simpa only [Fintype.card_fin] using
      rank_affinePencil_of_no_root_gt_one hA hB hno ht⟩

end Witnesses

end Matrix
