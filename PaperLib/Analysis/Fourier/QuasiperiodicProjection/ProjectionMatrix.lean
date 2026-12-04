/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# $\mathbb{Q}$-Linearly Independent Columns and Projection Band Finsets

Theory of real projection matrices `P : Matrix (Fin d) (Fin n) ℝ` with $\mathbb{Q}$-linearly
independent columns (`Matrix.HasQIndepCols`), integer box and projection band truncation finsets
(`Matrix.intBoxFinset`, `Matrix.projBandFinset`), the $O(N^{n - d}(1 + D)^d)$ degrees-of-freedom
reduction bound under full row rank, and concrete positive/negative witnesses.

## Main declarations

* `Matrix.HasQIndepCols`, `Matrix.hasQIndepCols_def`, `Matrix.hasQIndepCols_iff`,
  `Matrix.HasQIndepCols.eq_zero`, `Matrix.hasQIndepCols_iff_injective`,
  `Matrix.HasQIndepCols.smul_injective`, `Matrix.hasQIndepCols_iff_linearIndependent`,
  `Matrix.hasQIndepCols_of_det_ne_zero`, `Matrix.hasQIndepCols_finOneTwo_iff_irrational`,
  `Matrix.hasQIndepCols_finOneTwo_iff_not_exists_rat`, `Matrix.not_hasQIndepCols_of_map_ratCast`,
  `Matrix.HasQIndepCols.norm_euclidean_mulVec_pos`, `Matrix.norm_euclidean_mulVec_int_le`
* `Matrix.intBoxFinset`, `Matrix.intBoxFinset_def`, `Matrix.mem_intBoxFinset`,
  `Matrix.mem_intBoxFinset_iff_norm_le`, `Matrix.card_intBoxFinset`, `Matrix.intBoxFinset_mono`
* `Matrix.projBandFinset`, `Matrix.projBandFinset_def`, `Matrix.mem_projBandFinset`,
  `Matrix.mem_projBandFinset_iff_norm_le`, `Matrix.projBandFinset_subset_intBoxFinset`,
  `Matrix.card_projBandFinset_le`, `Matrix.projBandFinset_eq_empty_of_neg`,
  `Matrix.projBandFinset_mono`, `Matrix.card_projBandFinset_le_of_submatrix_det_ne_zero`
* `Matrix.oneSqrtTwoMatrix`, `Matrix.hasQIndepCols_oneSqrtTwo`, `Matrix.oneOneMatrix`,
  `Matrix.not_hasQIndepCols_oneOne`, `Matrix.det_eq_zero_and_hasQIndepCols_witness`
-/

@[expose] public section

noncomputable section

namespace Matrix

section QIndepCols

variable {d n : ℕ}

/-- A real `d × n` matrix `P` has `ℚ`-linearly independent columns if no nonzero integer vector
`k : Fin n → ℤ` lies in its kernel. -/
def HasQIndepCols (P : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ k : Fin n → ℤ, P *ᵥ (fun j ↦ (k j : ℝ)) = 0 → k = 0

/-- Definitional unfolding of `Matrix.HasQIndepCols`. -/
theorem hasQIndepCols_def (P : Matrix (Fin d) (Fin n) ℝ) :
    HasQIndepCols P = ∀ k : Fin n → ℤ, P *ᵥ (fun j ↦ (k j : ℝ)) = 0 → k = 0 := by
  rfl

@[simp, grind =]
theorem hasQIndepCols_iff (P : Matrix (Fin d) (Fin n) ℝ) :
    HasQIndepCols P ↔ ∀ k : Fin n → ℤ, P *ᵥ (fun j ↦ (k j : ℝ)) = 0 → k = 0 :=
  Iff.rfl

theorem HasQIndepCols.eq_zero {P : Matrix (Fin d) (Fin n) ℝ} (hP : HasQIndepCols P)
    {k : Fin n → ℤ} (hk : P *ᵥ (fun j ↦ (k j : ℝ)) = 0) : k = 0 :=
  hP k hk

/-- `HasQIndepCols P` holds iff the lattice map `k ↦ P *ᵥ k` on `Fin n → ℤ` is injective. -/
theorem hasQIndepCols_iff_injective (P : Matrix (Fin d) (Fin n) ℝ) :
    HasQIndepCols P ↔ Function.Injective (fun k : Fin n → ℤ ↦ P *ᵥ (fun j ↦ (k j : ℝ))) := by
  constructor
  · intro hP k₁ k₂ hEq
    refine sub_eq_zero.1 (hP (k₁ - k₂) ?_)
    have hsub : (fun j : Fin n ↦ ((k₁ - k₂) j : ℝ)) =
        (fun j ↦ (k₁ j : ℝ)) - fun j ↦ (k₂ j : ℝ) := by
      ext j; simp
    dsimp only at hEq
    rw [hsub, mulVec_sub, hEq, sub_self]
  · intro hinj k hk
    refine hinj ?_
    dsimp only
    rw [hk]
    ext i
    simp [mulVec, dotProduct]

/-- Nonzero scalar multiples of `k ↦ P *ᵥ k` remain injective when `HasQIndepCols P`. -/
theorem HasQIndepCols.smul_injective {P : Matrix (Fin d) (Fin n) ℝ} (hP : HasQIndepCols P)
    {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun k : Fin n → ℤ ↦ c • (P *ᵥ (fun j ↦ (k j : ℝ)))) := fun _ _ hEq ↦ by
  have hinv := congrArg (c⁻¹ • ·) hEq
  dsimp only at hinv
  rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc] at hinv
  exact (hasQIndepCols_iff_injective P).1 hP hinv

/-- Under `HasQIndepCols P`, every nonzero integer frequency `k ≠ 0` maps to a strictly positive
Euclidean norm `‖P *ᵥ k‖₂ > 0`. -/
theorem HasQIndepCols.norm_euclidean_mulVec_pos {P : Matrix (Fin d) (Fin n) ℝ}
    (hP : HasQIndepCols P) {k : Fin n → ℤ} (hk : k ≠ 0) :
    0 < ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ := by
  rw [norm_pos_iff]
  intro hzero
  exact hk (hP k (WithLp.toLp_injective 2 (by simpa using hzero)))

private theorem mulVec_rat_eq_smul_sum (P : Matrix (Fin d) (Fin n) ℝ) (c : Fin n → ℚ) :
    (∑ j : Fin n, c j • fun i : Fin d ↦ P i j) = P *ᵥ (fun j ↦ (c j : ℝ)) := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `HasQIndepCols P` holds iff the columns of `P` are `ℚ`-linearly independent in `Fin d → ℝ`. -/
theorem hasQIndepCols_iff_linearIndependent (P : Matrix (Fin d) (Fin n) ℝ) :
    HasQIndepCols P ↔ LinearIndependent ℚ (fun j : Fin n ↦ fun i : Fin d ↦ P i j) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hP c hc j
    let D : ℤ := ∏ m : Fin n, (c m).den
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ ↦
      Int.natCast_ne_zero.2 (c m).den_nz
    let k : Fin n → ℤ := fun m ↦ (c m).num * ∏ r ∈ Finset.univ.erase m, ((c r).den : ℤ)
    have hk_eq : ∀ m : Fin n, (k m : ℝ) = (D : ℝ) * (c m : ℝ) := fun m ↦ by
      have hden : (D : ℚ) * c m = (k m : ℚ) := by
        have hprod : D = ((c m).den : ℤ) * ∏ r ∈ Finset.univ.erase m, ((c r).den : ℤ) := by
          simpa [D] using (Finset.mul_prod_erase Finset.univ (fun r ↦ ((c r).den : ℤ))
            (Finset.mem_univ m)).symm
        calc (D : ℚ) * c m
            = (∏ r ∈ Finset.univ.erase m, ((c r).den : ℚ)) * ((c m).den * c m) := by
              rw [hprod]; push_cast; ring
          _ = (∏ r ∈ Finset.univ.erase m, ((c r).den : ℚ)) * (c m).num := by
              rw [mul_comm ((c m).den : ℚ), Rat.mul_den_eq_num]
          _ = (k m : ℚ) := by simp only [k]; push_cast; ring
      exact_mod_cast hden.symm
    have hmul : P *ᵥ (fun m ↦ (k m : ℝ)) = 0 := by
      have h1 : (fun m ↦ (k m : ℝ)) = (D : ℝ) • fun m ↦ (c m : ℝ) := funext hk_eq
      rw [h1, mulVec_smul, ← mulVec_rat_eq_smul_sum, hc, smul_zero]
    have hk0 := congrFun (hP k hmul) j
    rw [Pi.zero_apply] at hk0
    have hk0' : ((D : ℝ) * (c j : ℝ)) = 0 := by rw [← hk_eq j, hk0, Int.cast_zero]
    have hc0 : (c j : ℝ) = 0 := (mul_eq_zero.1 hk0').resolve_left (Int.cast_ne_zero.2 hD)
    exact_mod_cast hc0
  · intro hlin k hk
    have hsum : ∑ j : Fin n, (k j : ℚ) • (fun i : Fin d ↦ P i j) = 0 := by
      rw [mulVec_rat_eq_smul_sum]; simpa using hk
    ext j
    have hkj := hlin (fun j ↦ (k j : ℚ)) hsum j
    simp only [Pi.zero_apply] at hkj ⊢
    exact_mod_cast hkj

/-- A square matrix with nonzero determinant has `ℚ`-linearly independent columns. -/
theorem hasQIndepCols_of_det_ne_zero {P : Matrix (Fin n) (Fin n) ℝ} (hdet : P.det ≠ 0) :
    HasQIndepCols P := fun k hk ↦ by
  have hkR : (fun j : Fin n ↦ (k j : ℝ)) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hk
  ext j
  have hkj := congrFun hkR j
  simp only [Pi.zero_apply] at hkj ⊢
  exact_mod_cast hkj

/-- Characterization of `HasQIndepCols` for `1 × 2` real matrices via irrationality. -/
theorem hasQIndepCols_finOneTwo_iff_irrational (P : Matrix (Fin 1) (Fin 2) ℝ) :
    HasQIndepCols P ↔ P 0 1 ≠ 0 ∧ Irrational (P 0 0 / P 0 1) := by
  constructor
  · intro hP
    have h1 : P 0 1 ≠ 0 := fun h0 ↦ by
      have hk := congrFun (hP ![0, 1] (by ext i; fin_cases i; simp [mulVec, dotProduct, h0])) 1
      simp at hk
    refine ⟨h1, (irrational_iff_ne_rational _).2 fun a b hb hq ↦ ?_⟩
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
    have hmul : (b : ℝ) * P 0 0 + (-a : ℤ) * P 0 1 = 0 := by
      have h' := congrArg (· * (b : ℝ) * P 0 1) hq
      field_simp [h1, hbR] at h'; push_cast; linarith
    have hk := congrFun (hP ![b, -a] (by
      ext i; fin_cases i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Pi.zero_apply]
      linarith [hmul])) 0
    exact hb (by simpa using hk)
  · rintro ⟨h1, hirr⟩ k hk
    have hrow : (k 0 : ℝ) * P 0 0 + (k 1 : ℝ) * P 0 1 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hk 0
    have hk0 : k 0 = 0 := by
      by_contra hne
      have hrat : P 0 0 / P 0 1 = ((-k 1 : ℤ) : ℝ) / ((k 0 : ℤ) : ℝ) := by
        field_simp [h1, Int.cast_ne_zero.2 hne]; push_cast; linarith
      exact hirr.ne_rational (-k 1) (k 0) hrat
    have hk1 : k 1 = 0 := by
      rw [hk0, Int.cast_zero, zero_mul, zero_add] at hrow
      exact_mod_cast (mul_eq_zero.1 hrow).resolve_right h1
    ext j; fin_cases j <;> simp [hk0, hk1]

/-- Characterization of `HasQIndepCols` for `1 × 2` matrices via non-existence of a rational
ratio. -/
theorem hasQIndepCols_finOneTwo_iff_not_exists_rat (P : Matrix (Fin 1) (Fin 2) ℝ) :
    HasQIndepCols P ↔ P 0 0 ≠ 0 ∧ ¬ ∃ q : ℚ, P 0 1 = (q : ℝ) * P 0 0 := by
  rw [hasQIndepCols_finOneTwo_iff_irrational]
  constructor
  · rintro ⟨h1, hirr⟩
    have h0 : P 0 0 ≠ 0 := fun hz ↦ by
      rw [hz, zero_div] at hirr; exact not_irrational_zero hirr
    refine ⟨h0, ?_⟩
    rintro ⟨q, hq⟩
    by_cases hq0 : q = 0
    · rw [hq0, Rat.cast_zero, zero_mul] at hq; exact h1 hq
    · have hdiv : P 0 0 / P 0 1 = ((q⁻¹ : ℚ) : ℝ) := by
        rw [hq, Rat.cast_inv]; field_simp [h0, Rat.cast_ne_zero.2 hq0]
      exact (hirr.ne_rat q⁻¹) hdiv
  · rintro ⟨h0, hno⟩
    have h1 : P 0 1 ≠ 0 := fun h ↦ hno ⟨0, by simp [h]⟩
    refine ⟨h1, (irrational_iff_ne_rational _).2 fun a b hb hq ↦ ?_⟩
    have ha0 : a ≠ 0 := fun ha ↦ by
      rw [ha, Int.cast_zero, zero_div, div_eq_zero_iff] at hq
      exact hq.elim h0 h1
    refine hno ⟨(b : ℚ) / (a : ℚ), ?_⟩
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
    have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha0
    push_cast; field_simp [haR, hbR, h1] at hq ⊢; linarith

/-- Any `d × n` rational matrix with `d < n` fails `HasQIndepCols` after casting to `ℝ`. -/
theorem not_hasQIndepCols_of_map_ratCast (hdn : d < n) (Q : Matrix (Fin d) (Fin n) ℚ) :
    ¬ HasQIndepCols (Q.map (Rat.cast : ℚ → ℝ)) := by
  rw [hasQIndepCols_iff_linearIndependent]
  intro hlin
  have hlinQ : LinearIndependent ℚ (fun j : Fin n ↦ fun i : Fin d ↦ Q i j) := by
    rw [Fintype.linearIndependent_iff] at hlin ⊢
    intro c hc
    refine hlin c ?_
    ext i
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, Pi.zero_apply,
      Matrix.map_apply] at hci ⊢
    exact_mod_cast hci
  have hle := hlinQ.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- Explicit `ℓ²` norm upper bound `‖P *ᵥ k‖₂ ≤ (1 + ∑ i, ∑ j, |P i j|) * ‖k‖` for integer
vectors `k : Fin n → ℤ`. -/
theorem norm_euclidean_mulVec_int_le (P : Matrix (Fin d) (Fin n) ℝ) (k : Fin n → ℤ) :
    ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ≤
      (1 + ∑ i : Fin d, ∑ j : Fin n, |P i j|) * ‖k‖ := by
  let v : Fin d → ℝ := P *ᵥ (fun j ↦ (k j : ℝ))
  have hrow (i : Fin d) : |v i| ≤ (∑ j : Fin n, |P i j|) * ‖k‖ := by
    calc |v i| = |∑ j : Fin n, P i j * (k j : ℝ)| := rfl
      _ ≤ ∑ j : Fin n, |P i j * (k j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |P i j| * |(k j : ℝ)| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |P i j| * ‖k‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Int.norm_eq_abs] using norm_le_pi_norm k j)
            (abs_nonneg _)
      _ = (∑ j : Fin n, |P i j|) * ‖k‖ := by rw [Finset.sum_mul]
  rw [EuclideanSpace.norm_eq]
  have hsqrt : √(∑ i : Fin d, ‖v i‖ ^ 2) ≤ ∑ i : Fin d, |v i| := by
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)
  calc √(∑ i : Fin d, ‖v i‖ ^ 2)
      ≤ ∑ i : Fin d, |v i| := hsqrt
    _ ≤ ∑ i : Fin d, (∑ j : Fin n, |P i j|) * ‖k‖ := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : Fin d, ∑ j : Fin n, |P i j|) * ‖k‖ := by rw [Finset.sum_mul]
    _ ≤ (1 + ∑ i : Fin d, ∑ j : Fin n, |P i j|) * ‖k‖ := by gcongr; linarith

end QIndepCols

section TruncationSets

variable {d n : ℕ}

/-- The integer box `[-N, N]^n ⊆ (Fin n → ℤ)` of `ℓ^∞` radius `N`. -/
def intBoxFinset (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional unfolding of `Matrix.intBoxFinset`. -/
theorem intBoxFinset_def (n N : ℕ) :
    intBoxFinset n N = Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  rfl

@[simp, grind =]
theorem mem_intBoxFinset {n N : ℕ} {k : Fin n → ℤ} :
    k ∈ intBoxFinset n N ↔ ∀ j : Fin n, |k j| ≤ (N : ℤ) := by
  simp [intBoxFinset_def, abs_le]

theorem mem_intBoxFinset_iff_norm_le {n N : ℕ} {k : Fin n → ℤ} :
    k ∈ intBoxFinset n N ↔ ‖k‖ ≤ (N : ℝ) := by
  rw [mem_intBoxFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
  refine forall_congr' fun j ↦ ?_
  rw [Int.norm_eq_abs]
  exact_mod_cast Iff.rfl

@[simp]
theorem card_intBoxFinset (n N : ℕ) : (intBoxFinset n N).card = (2 * N + 1) ^ n := by
  rw [intBoxFinset_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Int.card_Icc]
  congr 1; omega

theorem intBoxFinset_mono {n N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    intBoxFinset n N₁ ⊆ intBoxFinset n N₂ := fun _ hk ↦
  mem_intBoxFinset.2 fun j ↦ (mem_intBoxFinset.1 hk j).trans (by exact_mod_cast hN)

/-- The reduced projection band finset `{k ∈ [-N, N]^n | ‖P *ᵥ k‖₂ ≤ D}`. -/
def projBandFinset (P : Matrix (Fin d) (Fin n) ℝ) (N : ℕ) (D : ℝ) : Finset (Fin n → ℤ) :=
  @Finset.filter _ (fun k ↦ ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ≤ D)
    (Classical.decPred _) (intBoxFinset n N)

/-- Definitional unfolding of `Matrix.projBandFinset`. -/
theorem projBandFinset_def (P : Matrix (Fin d) (Fin n) ℝ) (N : ℕ) (D : ℝ) :
    projBandFinset P N D =
      @Finset.filter _ (fun k ↦ ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ≤ D)
        (Classical.decPred _) (intBoxFinset n N) := by
  rfl

@[simp, grind =]
theorem mem_projBandFinset {P : Matrix (Fin d) (Fin n) ℝ} {N : ℕ} {D : ℝ} {k : Fin n → ℤ} :
    k ∈ projBandFinset P N D ↔
      ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ≤ D ∧ ∀ j : Fin n, |k j| ≤ (N : ℤ) := by
  rw [projBandFinset_def, Finset.mem_filter, mem_intBoxFinset, and_comm]

theorem mem_projBandFinset_iff_norm_le {P : Matrix (Fin d) (Fin n) ℝ} {N : ℕ} {D : ℝ}
    {k : Fin n → ℤ} :
    k ∈ projBandFinset P N D ↔
      ‖WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ)))‖ ≤ D ∧ ‖k‖ ≤ (N : ℝ) := by
  rw [mem_projBandFinset, ← mem_intBoxFinset, mem_intBoxFinset_iff_norm_le]

theorem projBandFinset_subset_intBoxFinset (P : Matrix (Fin d) (Fin n) ℝ) (N : ℕ) (D : ℝ) :
    projBandFinset P N D ⊆ intBoxFinset n N :=
  Finset.filter_subset _ _

theorem card_projBandFinset_le (P : Matrix (Fin d) (Fin n) ℝ) (N : ℕ) (D : ℝ) :
    (projBandFinset P N D).card ≤ (2 * N + 1) ^ n :=
  (Finset.card_le_card (projBandFinset_subset_intBoxFinset P N D)).trans_eq
    (card_intBoxFinset n N)

theorem projBandFinset_eq_empty_of_neg (P : Matrix (Fin d) (Fin n) ℝ) (N : ℕ) {D : ℝ}
    (hD : D < 0) : projBandFinset P N D = ∅ := by
  ext k
  simp only [mem_projBandFinset, Finset.notMem_empty, iff_false, not_and]
  intro hle
  linarith [norm_nonneg (WithLp.toLp 2 (P *ᵥ (fun j ↦ (k j : ℝ))))]

theorem projBandFinset_mono (P : Matrix (Fin d) (Fin n) ℝ) {N₁ N₂ : ℕ} {D₁ D₂ : ℝ}
    (hN : N₁ ≤ N₂) (hD : D₁ ≤ D₂) :
    projBandFinset P N₁ D₁ ⊆ projBandFinset P N₂ D₂ := fun _ hk ↦
  let ⟨h1, h2⟩ := mem_projBandFinset.1 hk
  mem_projBandFinset.2 ⟨h1.trans hD, fun j ↦ (h2 j).trans (by exact_mod_cast hN)⟩

/-- **Degrees-of-freedom reduction bound**: if `P` has an invertible `d × d` submatrix on column
indices `e : Fin d ↪ Fin n`, then `(projBandFinset P N D).card` is bounded by
`(2 * N + 1) ^ (n - d) * (2 * ⌈C_P * max D 0⌉₊ + 1) ^ d`, reducing `O(N^n)` to
`O(N^{n - d} (1 + D)^d)`. -/
theorem card_projBandFinset_le_of_submatrix_det_ne_zero {P : Matrix (Fin d) (Fin n) ℝ}
    (e : Fin d ↪ Fin n) (hdet : (P.submatrix id e).det ≠ 0) (N : ℕ) (D : ℝ) :
    (projBandFinset P N D).card ≤
      (2 * N + 1) ^ (n - d) *
        (2 * ⌈(∑ r : Fin d, ∑ i : Fin d, |(P.submatrix id e)⁻¹ r i|) * max D 0⌉₊ + 1) ^ d := by
  classical
  let P₁ : Matrix (Fin d) (Fin d) ℝ := P.submatrix id e
  let S : Finset (Fin n) := Finset.univ.map e
  let C_P : ℝ := ∑ r : Fin d, ∑ i : Fin d, |P₁⁻¹ r i|
  let R : ℝ := C_P * max D 0
  have hR : 0 ≤ R := mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right D 0)
  let freeIdx := {j : Fin n // j ∈ Sᶜ}
  let b : (freeIdx → ℤ) → Fin d → ℝ :=
    fun kf i ↦ -∑ j : freeIdx, P i j.1 * (kf j : ℝ)
  let v₀ : (freeIdx → ℤ) → Fin d → ℝ := fun kf ↦ P₁⁻¹ *ᵥ b kf
  let boxFree : Finset (freeIdx → ℤ) :=
    Fintype.piFinset fun _ : freeIdx ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let boxPivot : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (2 * (⌈R⌉₊ : ℤ))
  let φ : (Fin n → ℤ) → (freeIdx → ℤ) × (Fin d → ℤ) :=
    fun k ↦ (fun j ↦ k j.1, fun r ↦ k (e r) - ⌈v₀ (fun j ↦ k j.1) r - R⌉)
  have hcard_sc : Fintype.card freeIdx = n - d := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hcard_free : boxFree.card = (2 * N + 1) ^ (n - d) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_sc, Int.card_Icc]
    congr 1; omega
  have hcard_pivot : boxPivot.card = (2 * ⌈R⌉₊ + 1) ^ d := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
  refine (Finset.card_le_card_of_injOn (t := boxFree ×ˢ boxPivot) φ ?_ ?_).trans ?_
  · intro k hk
    rw [Finset.mem_coe, mem_projBandFinset] at hk
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨?_, ?_⟩
    · simp only [boxFree, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      exact abs_le.1 (hk.2 j.1)
    · have hdecomp : P₁ *ᵥ ((fun r ↦ (k (e r) : ℝ)) - v₀ (fun j ↦ k j.1)) =
          P *ᵥ (fun j ↦ (k j : ℝ)) := by
        ext i
        have hinv : (P₁ *ᵥ v₀ (fun j ↦ k j.1)) i = b (fun j ↦ k j.1) i := by
          have h1 : P₁ *ᵥ (P₁⁻¹ *ᵥ b (fun j ↦ k j.1)) = b (fun j ↦ k j.1) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P₁ (isUnit_iff_ne_zero.2 hdet),
              Matrix.one_mulVec]
          exact congrFun h1 i
        rw [mulVec_sub, Pi.sub_apply, hinv]
        have hS : (P₁ *ᵥ (fun r ↦ (k (e r) : ℝ))) i = ∑ j ∈ S, P i j * (k j : ℝ) := by
          simp only [P₁, S, mulVec, dotProduct, Finset.sum_map, submatrix_apply, id_eq]
        have hSc : -b (fun j ↦ k j.1) i = ∑ j ∈ Sᶜ, P i j * (k j : ℝ) := by
          simp only [b, neg_neg]
          exact Finset.sum_attach Sᶜ fun j ↦ P i j * (k j : ℝ)
        rw [sub_eq_add_neg, hS, hSc, Finset.sum_add_sum_compl S]
        rfl
      have hsol : (fun r : Fin d ↦ (k (e r) : ℝ)) - v₀ (fun j ↦ k j.1) =
          P₁⁻¹ *ᵥ (P *ᵥ (fun j ↦ (k j : ℝ))) := by
        rw [← hdecomp, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul P₁ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
      have hbound : ∀ r : Fin d, |(k (e r) : ℝ) - v₀ (fun j ↦ k j.1) r| ≤ R := fun r ↦ by
        have hr := congrFun hsol r
        rw [Pi.sub_apply] at hr
        rw [hr]
        let w : Fin d → ℝ := P *ᵥ (fun j ↦ (k j : ℝ))
        have hw_le (i : Fin d) : |w i| ≤ max D 0 := by
          have hsq : |w i| ^ 2 ≤ ∑ m : Fin d, ‖w m‖ ^ 2 := by
            simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun m ↦ ‖w m‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          have hnorm : |w i| ≤ ‖WithLp.toLp 2 w‖ := by
            rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (abs_nonneg (w i))]
            exact Real.sqrt_le_sqrt hsq
          exact hnorm.trans (hk.1.trans (le_max_left D 0))
        calc |(P₁⁻¹ *ᵥ w) r| = |∑ i : Fin d, P₁⁻¹ r i * w i| := rfl
          _ ≤ ∑ i : Fin d, |P₁⁻¹ r i * w i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin d, |P₁⁻¹ r i| * |w i| := by simp_rw [abs_mul]
          _ ≤ ∑ i : Fin d, |P₁⁻¹ r i| * max D 0 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw_le i) (abs_nonneg _)
          _ = (∑ i : Fin d, |P₁⁻¹ r i|) * max D 0 := by rw [Finset.sum_mul]
          _ ≤ C_P * max D 0 := by
              gcongr
              exact Finset.single_le_sum (f := fun r' ↦ ∑ i : Fin d, |P₁⁻¹ r' i|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
      simp only [boxPivot, Fintype.mem_piFinset, Finset.mem_Icc, φ]
      intro r
      have hkr := abs_le.1 (hbound r)
      have hlo : ⌈v₀ (fun j ↦ k j.1) r - R⌉ ≤ k (e r) :=
        Int.ceil_le.2 (by linarith [hkr.1])
      have hceil_le : v₀ (fun j ↦ k j.1) r - R ≤ (⌈v₀ (fun j ↦ k j.1) r - R⌉ : ℝ) :=
        Int.le_ceil _
      have hR_le : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      have hhi : (k (e r) : ℝ) - (⌈v₀ (fun j ↦ k j.1) r - R⌉ : ℝ) ≤ (2 * (⌈R⌉₊ : ℤ) : ℝ) := by
        push_cast
        linarith [hkr.2, hceil_le, hR_le]
      exact ⟨sub_nonneg.2 hlo, by exact_mod_cast hhi⟩
  · intro k₁ _ k₂ _ hEq
    have hfree : (fun j : freeIdx ↦ k₁ j.1) = (fun j : freeIdx ↦ k₂ j.1) :=
      congrArg Prod.fst hEq
    have hpiv : ∀ r : Fin d, k₁ (e r) = k₂ (e r) := fun r ↦ by
      have hr := congrFun (congrArg Prod.snd hEq) r
      simp only [φ] at hr
      rw [hfree] at hr
      exact sub_left_inj.1 hr
    ext j
    by_cases hj : j ∈ S
    · obtain ⟨r, _, rfl⟩ := Finset.mem_map.1 hj
      exact hpiv r
    · have hjc : j ∈ Sᶜ := Finset.mem_compl.2 hj
      exact congrFun hfree ⟨j, hjc⟩
  · rw [Finset.card_product, hcard_free, hcard_pivot]

end TruncationSets

section Witnesses

/-- Positive `1 × 2` irrationality witness: `P = [1, √2]` has `ℚ`-linearly independent columns. -/
def oneSqrtTwoMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else Real.sqrt 2

/-- Definitional unfolding of `Matrix.oneSqrtTwoMatrix`. -/
theorem oneSqrtTwoMatrix_def :
    oneSqrtTwoMatrix = Matrix.of fun _ j ↦ if j = 0 then 1 else Real.sqrt 2 := by
  rfl

@[simp, grind =]
theorem oneSqrtTwoMatrix_apply (i : Fin 1) (j : Fin 2) :
    oneSqrtTwoMatrix i j = if j = 0 then 1 else Real.sqrt 2 :=
  rfl

theorem hasQIndepCols_oneSqrtTwo : HasQIndepCols oneSqrtTwoMatrix := by
  rw [hasQIndepCols_finOneTwo_iff_irrational]
  refine ⟨by simp, ?_⟩
  simpa using irrational_sqrt_two.inv

/-- Negative `1 × 2` witness: `P = [1, 1]` fails `HasQIndepCols`. -/
def oneOneMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `Matrix.oneOneMatrix`. -/
theorem oneOneMatrix_def :
    oneOneMatrix = Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem oneOneMatrix_apply (i : Fin 1) (j : Fin 2) : oneOneMatrix i j = 1 :=
  rfl

theorem not_hasQIndepCols_oneOne : ¬ HasQIndepCols oneOneMatrix := fun hP ↦ by
  have hk := congrFun (hP ![1, -1] (by
    ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two])) 0
  simp at hk

/-- Square `2 × 2` separation witness: `det P = 0` yet `HasQIndepCols P` holds. -/
theorem det_eq_zero_and_hasQIndepCols_witness :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det = 0 ∧ HasQIndepCols P := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else Real.sqrt 2) else 0
  refine ⟨P, by simp [P, Matrix.det_fin_two], fun k hk ↦ ?_⟩
  have hrow : (k 0 : ℝ) * 1 + (k 1 : ℝ) * Real.sqrt 2 = 0 := by
    simpa [P, mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hk 0
  exact hasQIndepCols_oneSqrtTwo k (by
    ext i; fin_cases i
    simpa [oneSqrtTwoMatrix, mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hrow)

end Witnesses

end Matrix

end
