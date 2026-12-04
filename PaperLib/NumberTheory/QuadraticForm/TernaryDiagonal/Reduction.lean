module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Reduction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination

/-!
# Hermite Determinant-$3$ Ternary Reduction

This module establishes Hermite's determinant-$3$ $\mathrm{SL}_3(\mathbb{Z})$ reduction: every
positive-definite symmetric $3 \times 3$ integer matrix $A$ with $\det A = 3$ represents $1$, and
if in addition $4 \mid u^\top A u$ for some vector $u \in \mathbb{Z}^3$ not entrywise divisible by
$2$, then $A = R^\top \mathrm{diag}(1, 1, 3) R$ for some $R \in \mathrm{SL}_3(\mathbb{Z})$.

## Main declarations

- `Matrix.exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_three`:
  existence of $v \in \mathbb{Z}^3$ with $v^\top A v = 1$ for positive-definite symmetric
  $A \in \mathrm{M}_3(\mathbb{Z})$ with $\det A = 3$.
- `Matrix.exists_transpose_mul_diagonal_one_one_three_mul_of_isSymm_det_eq_three`:
  $\mathrm{SL}_3(\mathbb{Z})$ Gram factorization $A = R^\top \mathrm{diag}(1, 1, 3) R$ under the
  dyadic primitivity hypothesis.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

private lemma two_dvd_of_four_dvd_binary_two {b' c' w₀ w₁ w₂ : ℤ}
    (hdet : 2 * c' - b' ^ 2 = 3)
    (h4 : (4 : ℤ) ∣ w₀ ^ 2 + 2 * (w₁ ^ 2 + b' * w₁ * w₂) + c' * w₂ ^ 2) :
    (2 : ℤ) ∣ w₀ ∧ (2 : ℤ) ∣ w₁ ∧ (2 : ℤ) ∣ w₂ := by
  have hb4 := Int.sq_emod_four b'
  have hb_odd : b' % 2 = 1 := by omega
  have hb8 : b' ^ 2 % 8 = 1 := by
    have := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hb_odd); omega
  obtain ⟨qc, hqc⟩ : ∃ qc : ℤ, c' = 4 * qc + 2 := ⟨c' / 4, by omega⟩
  obtain ⟨k4, hk4⟩ := h4
  have hw0_even : w₀ % 2 = 0 := by
    have hw0_4 := Int.sq_emod_four w₀
    have hpar : w₀ ^ 2 + 2 * (w₁ ^ 2 + b' * w₁ * w₂) + (4 * qc + 2) * w₂ ^ 2 =
        w₀ ^ 2 + 2 * (w₁ ^ 2 + b' * w₁ * w₂ + (2 * qc + 1) * w₂ ^ 2) := by ring
    rw [hqc, hpar] at hk4
    omega
  obtain ⟨q0, rfl⟩ := Int.dvd_of_emod_eq_zero hw0_even
  have hm : (w₁ ^ 2 + b' * w₁ * w₂ + w₂ ^ 2) % 2 = 0 := by
    rw [hqc] at hk4
    have : w₁ ^ 2 + b' * w₁ * w₂ + w₂ ^ 2 = 2 * (k4 - q0 ^ 2 - qc * w₂ ^ 2) := by
      linarith [hk4, show (2 * q0) ^ 2 + 2 * (w₁ ^ 2 + b' * w₁ * w₂) + (4 * qc + 2) * w₂ ^ 2 =
        4 * q0 ^ 2 + 4 * qc * w₂ ^ 2 + 2 * (w₁ ^ 2 + b' * w₁ * w₂ + w₂ ^ 2) by ring]
    omega
  rw [Int.add_emod, Int.add_emod (w₁ ^ 2), Int.mul_emod, Int.mul_emod b', hb_odd,
    Int.sq_emod_two w₁, Int.sq_emod_two w₂] at hm
  rcases Int.emod_two_eq_zero_or_one w₁ with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one w₂ with h2 | h2 <;> rw [h1, h2] at hm
  · exact ⟨⟨q0, rfl⟩, Int.dvd_of_emod_eq_zero h1, Int.dvd_of_emod_eq_zero h2⟩
  all_goals norm_num at hm

/-- Every symmetric $A \in \mathrm{M}_3(\mathbb{Z})$ with $\det A = 3$ satisfying $v^\top A v > 0$
for all nonzero $v \in \mathbb{Z}^3$ admits $v \in \mathbb{Z}^3$ with $v^\top A v = 1$. -/
theorem exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_three {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.IsSymm) (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (A.mulVec v))
    (hdet : A.det = 3) :
    ∃ v : Fin 3 → ℤ, dotProduct v (A.mulVec v) = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ dotProduct v (A.mulVec v) = (n : ℤ) := by
    let e0 : Fin 3 → ℤ := ![1, 0, 0]
    have he0 : e0 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have hq0 := hpos e0 he0
    exact ⟨(dotProduct e0 (A.mulVec e0)).toNat, by omega, e0, he0, by omega⟩
  obtain ⟨hμ_pos, v₀, hv₀, hμ_eq⟩ := Nat.find_spec hex
  have hμ_min_raw : ∀ v : Fin 3 → ℤ, v ≠ 0 → (Nat.find hex : ℤ) ≤ dotProduct v (A.mulVec v) := by
    intro v hv
    have hq_pos := hpos v hv
    have hle := Nat.find_min' (m := (dotProduct v (A.mulVec v)).toNat) hex
      ⟨by omega, v, hv, by omega⟩
    omega
  generalize Nat.find hex = μ at hμ_pos hμ_eq hμ_min_raw
  have hgcd : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, hv_eq, hscale⟩ := exists_smul_and_dotProduct_eq_gcd_sq_mul A v₀
    have hw_ne : w ≠ 0 := fun h ↦ hv₀ (by rw [hv_eq, h, smul_zero])
    exact Int.eq_one_of_mul_sq_le (by exact_mod_cast hμ_pos) (hμ_min_raw w hw_ne) (hμ_eq ▸ hscale)
  obtain ⟨P, hP_det, _, hB_00⟩ := exists_det_eq_one_entry_zero_zero hμ_eq hgcd
  set B := Pᵀ * A * P
  have hB_symm : B.IsSymm := isSymm_transpose_mul_mul hA P
  have hB_det : B.det = 3 := by simp [B, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]
  have hB10 : B 1 0 = B 0 1 := hB_symm.apply 0 1
  have hB20 : B 2 0 = B 0 2 := hB_symm.apply 0 2
  have hB21 : B 2 1 = B 1 2 := hB_symm.apply 1 2
  let α₂ := (μ : ℤ) * B 1 1 - B 0 1 ^ 2
  let β₂ := (μ : ℤ) * B 1 2 - B 0 1 * B 0 2
  let γ₂ := (μ : ℤ) * B 2 2 - B 0 2 ^ 2
  have hschur : ∀ w : Fin 3 → ℤ, (μ : ℤ) * dotProduct w (B.mulVec w) =
      ((μ : ℤ) * w 0 + B 0 1 * w 1 + B 0 2 * w 2) ^ 2 +
        (α₂ * w 1 ^ 2 + 2 * β₂ * w 1 * w 2 + γ₂ * w 2 ^ 2) := fun w ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hB_00, hB10, hB20, hB21,
      α₂, β₂, γ₂]; ring
  have hschur_det : α₂ * γ₂ - β₂ ^ 2 = 3 * (μ : ℤ) := by
    have hdet_exp := Matrix.det_fin_three B
    rw [hB_det, hB_00, hB10, hB20, hB21] at hdet_exp
    dsimp only [α₂, β₂, γ₂]; linear_combination -(μ : ℤ) * hdet_exp
  have hschur_pos : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 → 0 < α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2 := by
    intro y z hyz
    let w : Fin 3 → ℤ := ![-(B 0 1 * y + B 0 2 * z), (μ : ℤ) * y, (μ : ℤ) * z]
    have hw_ne : w ≠ 0 := hyz.elim
      (fun hy h ↦ mul_ne_zero (by exact_mod_cast hμ_pos.ne') hy (congr_fun h 1))
      (fun hz h ↦ mul_ne_zero (by exact_mod_cast hμ_pos.ne') hz (congr_fun h 2))
    have hBw_pos : 0 < dotProduct w (B.mulVec w) := by
      rw [dotProduct_congr_transpose_mul_mul]
      exact hpos (P.mulVec w) (mulVec_ne_zero_of_det_eq_one hP_det hw_ne)
    have hsw : (μ : ℤ) * dotProduct w (B.mulVec w) =
        (μ : ℤ) ^ 2 * (α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2) := by
      have h := hschur w
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hμ_int : (0 : ℤ) < (μ : ℤ) := by exact_mod_cast hμ_pos
    nlinarith
  obtain ⟨y, z, hyz, h2d⟩ := Int.exists_three_mul_sq_le_four_mul_sub_sq hschur_pos
  let q := (2 * -(B 0 1 * y + B 0 2 * z) + (μ : ℤ)) / (2 * (μ : ℤ))
  have hq : 4 * ((μ : ℤ) * q + B 0 1 * y + B 0 2 * z) ^ 2 ≤ (μ : ℤ) ^ 2 := by
    have h0 := Int.four_mul_sub_mul_ediv_sq_le (-(B 0 1 * y + B 0 2 * z))
      (m := (μ : ℤ)) (by exact_mod_cast hμ_pos)
    linarith [h0, show (-(B 0 1 * y + B 0 2 * z) - (μ : ℤ) * q) ^ 2 =
      ((μ : ℤ) * q + B 0 1 * y + B 0 2 * z) ^ 2 by ring]
  let w : Fin 3 → ℤ := ![q, y, z]
  have hw_ne : w ≠ 0 := hyz.elim (fun hy h ↦ hy (congr_fun h 1)) (fun hz h ↦ hz (congr_fun h 2))
  have hBw_ge : (μ : ℤ) ≤ dotProduct w (B.mulVec w) := by
    rw [dotProduct_congr_transpose_mul_mul]
    exact hμ_min_raw (P.mulVec w) (mulVec_ne_zero_of_det_eq_one hP_det hw_ne)
  have hsw := hschur w
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsw
  have hμ1 : μ = 1 := by
    by_contra hne
    have h2 : (2 : ℤ) ≤ (μ : ℤ) := by omega
    generalize α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2 = s₂ at h2d hsw
    generalize (μ : ℤ) * q + B 0 1 * y + B 0 2 * z = r₀ at hsw hq
    generalize dotProduct w (B.mulVec w) = bw at hBw_ge hsw
    rw [hschur_det] at h2d
    have h3μ2 : 3 * (μ : ℤ) ^ 2 ≤ 4 * s₂ := by nlinarith only [h2, hBw_ge, hsw, hq]
    have hlin : 3 * (μ : ℤ) ≤ 2 * s₂ := by nlinarith only [h2, h2d, h3μ2]
    nlinarith only [h2, h2d, hlin]
  exact ⟨v₀, by simpa [hμ1] using hμ_eq⟩

/-- Every symmetric $A \in \mathrm{M}_3(\mathbb{Z})$ with $\det A = 3$, $v^\top A v > 0$ for all
nonzero $v \in \mathbb{Z}^3$, and some $u \in \mathbb{Z}^3$ not divisible entrywise by $2$ with
$4 \mid u^\top A u$ satisfies $A = R^\top \mathrm{diag}(1, 1, 3) R$ for some
$R \in \mathrm{SL}_3(\mathbb{Z})$. -/
theorem exists_transpose_mul_diagonal_one_one_three_mul_of_isSymm_det_eq_three
    {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A.IsSymm)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (A.mulVec v)) (hdet : A.det = 3)
    (hprim : ∃ u : Fin 3 → ℤ, (¬ ∀ i : Fin 3, (2 : ℤ) ∣ u i) ∧
      (4 : ℤ) ∣ dotProduct u (A.mulVec u)) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℤ, R.det = 1 ∧ Rᵀ * Matrix.diagonal ![1, 1, 3] * R = A := by
  obtain ⟨v₀, hv₀_eq⟩ := exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_three hA hpos hdet
  have hgcd₀ : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, _, hscale⟩ := exists_smul_and_dotProduct_eq_gcd_sq_mul A v₀
    exact Int.eq_one_of_sq_mul_eq_one (hv₀_eq ▸ hscale)
  obtain ⟨P₁, hP₁_det, _, hA₁_00⟩ := exists_det_eq_one_entry_zero_zero hv₀_eq hgcd₀
  set A₁ := P₁ᵀ * A * P₁
  have hA₁_symm : A₁.IsSymm := isSymm_transpose_mul_mul hA P₁
  let S₁ := A₁.firstRowShear
  have hS₁_det : S₁.det = 1 := A₁.det_firstRowShear
  have hA₂_00 : (S₁ᵀ * A₁ * S₁) 0 0 = 1 := transpose_firstRowShear_mul_self_zero_zero hA₁_00
  have hA₂_01 : (S₁ᵀ * A₁ * S₁) 0 1 = 0 :=
    transpose_firstRowShear_mul_self_zero_ne hA₁_00 (by decide)
  have hA₂_02 : (S₁ᵀ * A₁ * S₁) 0 2 = 0 :=
    transpose_firstRowShear_mul_self_zero_ne hA₁_00 (by decide)
  have hA₂_10 : (S₁ᵀ * A₁ * S₁) 1 0 = 0 :=
    transpose_firstRowShear_mul_self_ne_zero hA₁_symm hA₁_00 (by decide)
  have hA₂_20 : (S₁ᵀ * A₁ * S₁) 2 0 = 0 :=
    transpose_firstRowShear_mul_self_ne_zero hA₁_symm hA₁_00 (by decide)
  set A₂ := S₁ᵀ * A₁ * S₁
  have hA₂_symm : A₂.IsSymm := isSymm_transpose_mul_mul hA₁_symm S₁
  have hA₂_det : A₂.det = 3 := by
    simp [A₂, A₁, Matrix.det_mul, Matrix.det_transpose, hS₁_det, hP₁_det, hdet]
  have hA₂_21 : A₂ 2 1 = A₂ 1 2 := hA₂_symm.apply 1 2
  have hdet2 : A₂ 1 1 * A₂ 2 2 - A₂ 1 2 ^ 2 = 3 := by
    have h3 : A₂.det = A₂ 1 1 * A₂ 2 2 - A₂ 1 2 ^ 2 := by
      rw [Matrix.det_fin_three, hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]; ring
    linarith [h3, hA₂_det]
  have hpos2 : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 →
      0 < A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 := by
    intro x y hxy
    let w : Fin 3 → ℤ := ![0, x, y]
    have hw_ne : w ≠ 0 := hxy.elim (fun hx h ↦ hx (congr_fun h 1)) (fun hy h ↦ hy (congr_fun h 2))
    have hAw : 0 < dotProduct w (A₂.mulVec w) := by
      rw [dotProduct_congr_transpose_mul_mul, dotProduct_congr_transpose_mul_mul]
      exact hpos _
        (mulVec_ne_zero_of_det_eq_one hP₁_det (mulVec_ne_zero_of_det_eq_one hS₁_det hw_ne))
    have hexp : dotProduct w (A₂.mulVec w) =
        A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]
      ring
    linarith
  obtain ⟨x₀, y₀, hxy₀, hsq2⟩ := Int.exists_three_mul_sq_le_four_mul_sub_sq hpos2
  have hpos_xy₀ := hpos2 x₀ y₀ hxy₀
  set μ₂ := A₂ 1 1 * x₀ ^ 2 + 2 * A₂ 1 2 * x₀ * y₀ + A₂ 2 2 * y₀ ^ 2
  have hμ₂_le : μ₂ ≤ 2 := by rw [hdet2] at hsq2; nlinarith
  have hgcd2 : Int.gcd x₀ y₀ = 1 := by
    obtain ⟨x', hx'⟩ := Int.gcd_dvd_left x₀ y₀
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_right x₀ y₀
    generalize Int.gcd x₀ y₀ = g at hx' hy'
    have hxy' : x' ≠ 0 ∨ y' ≠ 0 :=
      hxy₀.imp (fun hx0 h ↦ hx0 (by rw [hx', h, mul_zero]))
        (fun hy0 h ↦ hy0 (by rw [hy', h, mul_zero]))
    have hpos' := hpos2 x' y' hxy'
    have hscale :
        μ₂ = (g : ℤ) ^ 2 * (A₂ 1 1 * x' ^ 2 + 2 * A₂ 1 2 * x' * y' + A₂ 2 2 * y' ^ 2) := by
      dsimp only [μ₂]; rw [hx', hy']; ring
    by_contra hg1
    rcases eq_or_ne g 0 with rfl | hg0
    · norm_num at hscale; omega
    · have hg2 : (2 : ℤ) ≤ (g : ℤ) := by omega
      have : 4 ≤ μ₂ := by rw [hscale]; nlinarith
      omega
  have hbez := Int.gcd_eq_gcd_ab x₀ y₀
  rw [hgcd2, Nat.cast_one] at hbez
  let P₂ : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of ![![1, 0, 0], ![0, x₀, -(x₀.gcdB y₀)], ![0, y₀, x₀.gcdA y₀]]
  have hP₂_det : P₂.det = 1 := by
    rw [Matrix.det_fin_three]; simp only [P₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linarith [hbez]
  set A₃ := P₂ᵀ * A₂ * P₂
  have hA₃_symm : A₃.IsSymm := isSymm_transpose_mul_mul hA₂_symm P₂
  have hA₃_entries : A₃ 0 0 = 1 ∧ A₃ 0 1 = 0 ∧ A₃ 0 2 = 0 ∧ A₃ 1 1 = μ₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [A₃, P₂, μ₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21] <;> ring
  have hA₃_10 : A₃ 1 0 = 0 := (hA₃_symm.apply 0 1).trans hA₃_entries.2.1
  have hA₃_20 : A₃ 2 0 = 0 := (hA₃_symm.apply 0 2).trans hA₃_entries.2.2.1
  have hA₃_21 : A₃ 2 1 = A₃ 1 2 := hA₃_symm.apply 1 2
  have hA₃_det : A₃.det = 3 := by
    simp [A₃, Matrix.det_mul, Matrix.det_transpose, hP₂_det, hA₂_det]
  have hdet3 : μ₂ * A₃ 2 2 - A₃ 1 2 ^ 2 = 3 := by
    have h3 : A₃.det = μ₂ * A₃ 2 2 - A₃ 1 2 ^ 2 := by
      rw [Matrix.det_fin_three, hA₃_entries.1, hA₃_entries.2.1, hA₃_entries.2.2.1,
        hA₃_entries.2.2.2, hA₃_10, hA₃_20, hA₃_21]; ring
    linarith [h3, hA₃_det]
  have hμ₂_eq_one : μ₂ = 1 := by
    rcases eq_or_lt_of_le (show 1 ≤ μ₂ from hpos_xy₀) with h1' | hlt1
    · exact h1'.symm
    · exfalso
      have h2' : μ₂ = 2 := le_antisymm hμ₂_le hlt1
      obtain ⟨u, hu_not2, hu4⟩ := hprim
      set P₀ := P₁ * S₁ * P₂
      have hP₀_det : P₀.det = 1 := by simp [P₀, Matrix.det_mul, hP₁_det, hS₁_det, hP₂_det]
      have hA₃_P₀ : P₀ᵀ * A * P₀ = A₃ := by
        simp only [P₀, A₃, A₂, A₁, Matrix.transpose_mul, Matrix.mul_assoc]
      let w := P₀.adjugate.mulVec u
      have hP₀w : P₀.mulVec w = u := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hP₀_det, one_smul, Matrix.one_mulVec]
      have hw4 : (4 : ℤ) ∣ dotProduct w (A₃.mulVec w) := by
        rw [← hA₃_P₀, dotProduct_congr_transpose_mul_mul, hP₀w]; exact hu4
      have hw_quad : dotProduct w (A₃.mulVec w) =
          w 0 ^ 2 + 2 * (w 1 ^ 2 + A₃ 1 2 * w 1 * w 2) + A₃ 2 2 * w 2 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
          hA₃_entries.1, hA₃_entries.2.1, hA₃_entries.2.2.1, hA₃_entries.2.2.2,
          hA₃_10, hA₃_20, hA₃_21, h2']; ring
      rw [hw_quad] at hw4
      rw [h2'] at hdet3
      obtain ⟨⟨d0, hd0⟩, ⟨d1, hd1⟩, ⟨d2, hd2⟩⟩ := two_dvd_of_four_dvd_binary_two hdet3 hw4
      exact hu_not2 fun i ↦ by
        rw [← hP₀w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact ⟨P₀ i 0 * d0 + P₀ i 1 * d1 + P₀ i 2 * d2, by rw [hd0, hd1, hd2]; ring⟩
  let S₂ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, -A₃ 1 2], ![0, 0, 1]]
  have hS₂_det : S₂.det = 1 := by rw [Matrix.det_fin_three]; simp [S₂]
  set Q := P₁ * S₁ * P₂ * S₂
  have hQ_det : Q.det = 1 := by simp [Q, Matrix.det_mul, hP₁_det, hS₁_det, hP₂_det, hS₂_det]
  set A₄ := S₂ᵀ * A₃ * S₂
  have hA₄_eq : Qᵀ * A * Q = A₄ := by
    simp only [Q, A₄, A₃, A₂, A₁, Matrix.transpose_mul, Matrix.mul_assoc]
  have hA₄_det : A₄.det = 3 := by
    rw [← hA₄_eq]; simp [Matrix.det_mul, Matrix.det_transpose, hQ_det, hdet]
  have hA₃_11 : A₃ 1 1 = 1 := hA₃_entries.2.2.2.trans hμ₂_eq_one
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21⟩ :
      A₄ 0 0 = 1 ∧ A₄ 0 1 = 0 ∧ A₄ 0 2 = 0 ∧ A₄ 1 0 = 0 ∧ A₄ 1 1 = 1 ∧
      A₄ 1 2 = 0 ∧ A₄ 2 0 = 0 ∧ A₄ 2 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [A₄, S₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₃_entries.1, hA₃_entries.2.1, hA₃_entries.2.2.1, hA₃_11,
        hA₃_10, hA₃_20, hA₃_21] <;> ring
  have h22 : A₄ 2 2 = 3 := by
    have hdet4 : A₄.det = A₄ 2 2 := by
      rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21]; ring
    linarith [hdet4, hA₄_det]
  have hA₄_diag : A₄ = Matrix.diagonal ![1, 1, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  set R := Q.adjugate
  have hQR : Q * R = 1 := by simp [R, Matrix.mul_adjugate, hQ_det]
  have hR_det : R.det = 1 := by simpa [Matrix.det_mul, hQ_det] using congr_arg Matrix.det hQR
  refine ⟨R, hR_det, ?_⟩
  calc Rᵀ * Matrix.diagonal ![1, 1, 3] * R = Rᵀ * (Qᵀ * A * Q) * R := by
        rw [hA₄_eq.trans hA₄_diag]
    _ = (Q * R)ᵀ * A * (Q * R) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hQR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end Matrix
