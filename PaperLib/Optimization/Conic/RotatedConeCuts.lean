module

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order and Rotated Second-Order Cone Cuts for Positive Semidefinite Matrices

This module develops second-order cone (`ProperCone.secondOrderCone`) and rotated second-order
cone (`ProperCone.rotatedSecondOrderCone`) valid inequalities for real symmetric positive
semidefinite matrices under standard Lean axioms:

1. **Coordinate-space Lorentz and rotated second-order cones**:
   `ProperCone.memLorentzCone` and `ProperCone.memRotatedSOC`, their algebraic characterizations
   (`ProperCone.memLorentzCone_iff`, `ProperCone.memLorentzCone_iff_sq`,
   `ProperCone.memRotatedSOC_iff`), and the invertible linear transformation equivalence
   `ProperCone.memRotatedSOC_iff_memLorentzCone`.
2. **Principal submatrix Schur-complement characterization**:
   deleting row and column `i` (`Matrix.removeIdxMat`, `Matrix.removeIdxRow`) yields
   `Matrix.posSemidef_iff_removeIdx`, characterizing `X.PosSemidef` via `0 ≤ X i i`,
   `(removeIdxMat X i).PosSemidef`, and
   `(X i i • removeIdxMat X i - vecMulVec (removeIdxRow X i) (removeIdxRow X i)).PosSemidef`
   for both `X i i > 0` and `X i i = 0`.
3. **Rotated and standard second-order cone cuts and `2 × 2` principal minors**:
   `Matrix.rsoc_cut_equiv`, `Matrix.rsoc_cut_of_posSemidef`,
   `Matrix.rsoc_cut_single_recovers_minor`, `Matrix.rsoc_cut_e_add_sub_recovers_minor`,
   `Matrix.minor_rsoc_of_posSemidef`, `Matrix.minor_rsoc_iff_soc_cut`,
   `Matrix.minor_soc_cut_of_posSemidef`,
   `Matrix.posSemidef_submatrix_two_iff_memRotatedSOC`, and
   `Matrix.abs_entry_mul_two_le_diag_sum_of_memRotatedSOC`.
-/

open scoped Matrix

public section

namespace ProperCone

private lemma euclideanSpace_norm_sq {n : ℕ} (t : Fin n → ℝ) :
    ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ i : Fin n, (t i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclideanSpace_norm_eq_sqrt {n : ℕ} (t : Fin n → ℝ) :
    ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))‖ = √(∑ i : Fin n, (t i) ^ 2) := by
  rw [← euclideanSpace_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Membership of `(r, t)` in the `(1 + n)`-dimensional Lorentz second-order cone
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))`. -/
@[expose] def memLorentzCone {n : ℕ} (r : ℝ) (t : Fin n → ℝ) : Prop :=
  WithLp.toLp 2 (r, (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))) ∈
    ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))

/-- Definitional formula for `ProperCone.memLorentzCone`. -/
lemma memLorentzCone_def {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    memLorentzCone r t =
      (WithLp.toLp 2 (r, (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))) := rfl

/-- Membership in `memLorentzCone r t` is equivalent to `√(∑ i, (t i) ^ 2) ≤ r`. -/
@[simp] theorem memLorentzCone_iff {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    memLorentzCone r t ↔ √(∑ i : Fin n, (t i) ^ 2) ≤ r := by
  rw [memLorentzCone_def, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst,
    euclideanSpace_norm_eq_sqrt]

/-- Squared-inequality characterization of `memLorentzCone r t`:
`0 ≤ r ∧ ∑ i, (t i) ^ 2 ≤ r ^ 2`. -/
theorem memLorentzCone_iff_sq {n : ℕ} (r : ℝ) (t : Fin n → ℝ) :
    memLorentzCone r t ↔ 0 ≤ r ∧ ∑ i : Fin n, (t i) ^ 2 ≤ r ^ 2 := by
  rw [memLorentzCone_iff, Real.sqrt_le_iff]

/-- Membership of `(r, s, t)` in the `(2 + n)`-dimensional rotated second-order cone
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n))`. -/
@[expose] def memRotatedSOC {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) : Prop :=
  WithLp.toLp 2
      (WithLp.toLp 2 (r, s), (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))) ∈
    ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n))

/-- Definitional formula for `ProperCone.memRotatedSOC`. -/
lemma memRotatedSOC_def {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) :
    memRotatedSOC r s t =
      (WithLp.toLp 2
          (WithLp.toLp 2 (r, s), (WithLp.toLp 2 t : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n))) := rfl

/-- Characterization of `memRotatedSOC r s t` as `0 ≤ r ∧ 0 ≤ s ∧ ∑ i, (t i) ^ 2 ≤ 2 * r * s`. -/
@[simp] theorem memRotatedSOC_iff {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) :
    memRotatedSOC r s t ↔ 0 ≤ r ∧ 0 ≤ s ∧ ∑ i : Fin n, (t i) ^ 2 ≤ 2 * r * s := by
  rw [memRotatedSOC_def, ProperCone.mem_rotatedSecondOrderCone_iff, WithLp.toLp_fst,
    WithLp.toLp_snd, WithLp.toLp_fst, WithLp.toLp_snd, euclideanSpace_norm_sq]

/-- **Invertible linear equivalence between rotated and standard second-order cones**:
`(r, s, t)` belongs to the rotated second-order cone if and only if
`(r + s, Fin.cons (r - s) (√2 • t))` belongs to the standard second-order cone. -/
theorem memRotatedSOC_iff_memLorentzCone {n : ℕ} (r s : ℝ) (t : Fin n → ℝ) :
    memRotatedSOC r s t ↔ memLorentzCone (r + s) (Fin.cons (r - s) (√2 • t)) := by
  let z : WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 (WithLp.toLp 2 (r, s), WithLp.toLp 2 t)
  have hz : memRotatedSOC r s t ↔
      ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin n)) z ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :=
    ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff.symm
  rw [hz, ProperCone.mem_secondOrderCone_iff, memLorentzCone_iff_sq]
  have hnorm_sq : ‖(ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin n)) z).snd‖ ^ 2 =
      ((r - s) ^ 2 + 2 * ∑ i : Fin n, (t i) ^ 2) / 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [z, ProperCone.rotatedSecondOrderEquiv_snd_fst,
      ProperCone.rotatedSecondOrderEquiv_snd_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two, euclideanSpace_norm_sq]
    ring
  have hsum : ∑ i : Fin (n + 1), (Fin.cons (r - s) (√2 • t) i) ^ 2 =
      (r - s) ^ 2 + 2 * ∑ i : Fin n, (t i) ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt zero_le_two, ← Finset.mul_sum]
  have hrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  change ‖(ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (Fin n)) z).snd‖ ≤
      (r + s) / √2 ↔ _
  rw [hsum]
  refine ⟨fun hle ↦ ?_, fun ⟨hrs_nn, hsq⟩ ↦ ?_⟩
  · have hrs_nn : 0 ≤ r + s := (div_nonneg_iff.mp ((norm_nonneg _).trans hle)).elim
      (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr hrt2))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hnorm_sq, div_pow, Real.sq_sqrt zero_le_two] at hsq
    exact ⟨hrs_nn, by linarith⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (div_nonneg hrs_nn hrt2.le)).mp ?_
    rw [hnorm_sq, div_pow, Real.sq_sqrt zero_le_two]
    linarith

end ProperCone

namespace Matrix

private lemma vecMulVec_mulVec_self {m : Type*} [Fintype m] (x y w : m → ℝ) :
    Matrix.vecMulVec x y *ᵥ w = (y ⬝ᵥ w) • x := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_vecMulVec_self {m : Type*} [Fintype m] (x w : m → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec x x *ᵥ w) = (w ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm x w, sq]

/-- Principal `n × n` submatrix obtained by deleting row `i` and column `i` from `X`. -/
@[expose] def removeIdxMat {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  X.submatrix i.succAbove i.succAbove

/-- Definitional formula for `Matrix.removeIdxMat`. -/
lemma removeIdxMat_def {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    removeIdxMat X i = X.submatrix i.succAbove i.succAbove := rfl

/-- Entrywise formula for `Matrix.removeIdxMat`. -/
@[simp, grind =] lemma removeIdxMat_apply {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (k l : Fin n) :
    removeIdxMat X i k l = X (i.succAbove k) (i.succAbove l) := rfl

/-- Symmetry of `Matrix.removeIdxMat X i` inherited from `X.IsSymm`. -/
theorem isSymm_removeIdxMat {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.IsSymm) (i : Fin (n + 1)) : (removeIdxMat X i).IsSymm :=
  hX.submatrix i.succAbove

/-- Off-diagonal vector obtained by deleting entry `i` from the `i`-th row of `X`. -/
@[expose] def removeIdxRow {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : Fin n → ℝ :=
  fun k ↦ X i (i.succAbove k)

/-- Definitional formula for `Matrix.removeIdxRow`. -/
lemma removeIdxRow_def {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    removeIdxRow X i = fun k ↦ X i (i.succAbove k) := rfl

/-- Entrywise formula for `Matrix.removeIdxRow`. -/
@[simp, grind =] lemma removeIdxRow_apply {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (k : Fin n) :
    removeIdxRow X i k = X i (i.succAbove k) := rfl

/-- Decomposition of the quadratic form `w ⬝ᵥ (X *ᵥ w)` around coordinate `i` for symmetric `X`.
-/
theorem dotProduct_mulVec_eq_removeIdx {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.IsSymm) (i : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    w ⬝ᵥ (X *ᵥ w) =
      X i i * (w i) ^ 2 +
        2 * w i * ((fun k ↦ w (i.succAbove k)) ⬝ᵥ removeIdxRow X i) +
        (fun k ↦ w (i.succAbove k)) ⬝ᵥ (removeIdxMat X i *ᵥ fun k ↦ w (i.succAbove k)) := by
  let wbar : Fin n → ℝ := fun k ↦ w (i.succAbove k)
  change w ⬝ᵥ (X *ᵥ w) =
    X i i * (w i) ^ 2 + 2 * w i * (wbar ⬝ᵥ removeIdxRow X i) +
      wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar)
  simp only [dotProduct, Matrix.mulVec]
  rw [Fin.sum_univ_succAbove _ i]
  have hinner : ∀ a : Fin (n + 1),
      ∑ l : Fin (n + 1), X a l * w l =
        X a i * w i + ∑ l : Fin n, X a (i.succAbove l) * w (i.succAbove l) :=
    fun a ↦ Fin.sum_univ_succAbove (fun l ↦ X a l * w l) i
  rw [hinner i]
  have hinner' :
      ∑ k : Fin n, w (i.succAbove k) * ∑ l : Fin (n + 1), X (i.succAbove k) l * w l =
        ∑ k : Fin n, w (i.succAbove k) *
          (X (i.succAbove k) i * w i +
            ∑ l : Fin n, X (i.succAbove k) (i.succAbove l) * w (i.succAbove l)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hinner (i.succAbove k)]
  rw [hinner']
  have hrow1 :
      w i * (X i i * w i + ∑ l : Fin n, X i (i.succAbove l) * w (i.succAbove l)) =
        X i i * (w i) ^ 2 + w i * ∑ l : Fin n, wbar l * removeIdxRow X i l := by
    have hsum : ∑ l : Fin n, X i (i.succAbove l) * w (i.succAbove l) =
        ∑ l : Fin n, wbar l * removeIdxRow X i l :=
      Finset.sum_congr rfl fun l _ ↦ by simp [wbar, mul_comm]
    rw [hsum]
    ring
  have hrow2 :
      ∑ k : Fin n,
          w (i.succAbove k) *
            (X (i.succAbove k) i * w i +
              ∑ l : Fin n, X (i.succAbove k) (i.succAbove l) * w (i.succAbove l)) =
        w i * (∑ k : Fin n, wbar k * removeIdxRow X i k) +
          ∑ k : Fin n, wbar k * ∑ l : Fin n, removeIdxMat X i k l * wbar l := by
    calc ∑ k : Fin n,
            w (i.succAbove k) *
              (X (i.succAbove k) i * w i +
                ∑ l : Fin n, X (i.succAbove k) (i.succAbove l) * w (i.succAbove l))
        = ∑ k : Fin n,
            (w i * (wbar k * removeIdxRow X i k) +
              wbar k * ∑ l : Fin n, removeIdxMat X i k l * wbar l) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsym := hX.apply (i.succAbove k) i
          simp only [wbar, removeIdxRow_apply, removeIdxMat_apply, hsym]
          ring
      _ = w i * (∑ k : Fin n, wbar k * removeIdxRow X i k) +
            ∑ k : Fin n, wbar k * ∑ l : Fin n, removeIdxMat X i k l * wbar l := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hrow1, hrow2]
  ring

/-- **Principal submatrix Schur-complement characterization of positive semidefiniteness**:
a symmetric `(n + 1) × (n + 1)` matrix `X` is positive semidefinite if and only if
`0 ≤ X i i`, `(removeIdxMat X i).PosSemidef`, and
`(X i i • removeIdxMat X i - vecMulVec (removeIdxRow X i) (removeIdxRow X i)).PosSemidef`.
This handles both `X i i > 0` and `X i i = 0`. -/
theorem posSemidef_iff_removeIdx {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.IsSymm) (i : Fin (n + 1)) :
    X.PosSemidef ↔
      0 ≤ X i i ∧
      (removeIdxMat X i).PosSemidef ∧
      (X i i • removeIdxMat X i -
        Matrix.vecMulVec (removeIdxRow X i) (removeIdxRow X i)).PosSemidef := by
  let Xbar := removeIdxMat X i
  let u := removeIdxRow X i
  have hXbar_symm : Xbar.IsSymm := isSymm_removeIdxMat hX i
  have hschur_herm : (X i i • Xbar - Matrix.vecMulVec u u).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine (hXbar_symm.smul (X i i)).sub ?_
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  refine ⟨fun hpsd ↦ ?_, fun ⟨hdiag, hXbar_psd, hschur_psd⟩ ↦ ?_⟩
  · have hdiag : 0 ≤ X i i := hpsd.diag_nonneg
    have hXbar_psd : Xbar.PosSemidef := hpsd.submatrix i.succAbove
    refine ⟨hdiag, hXbar_psd, ?_⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hschur_herm fun wbar ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_vecMulVec_self]
    rcases eq_or_lt_of_le hdiag with h0 | hpos
    · rw [← h0, zero_mul, zero_sub]
      have hlin : ∀ t : ℝ, 0 ≤ 2 * t * (wbar ⬝ᵥ u) + wbar ⬝ᵥ (Xbar *ᵥ wbar) := by
        intro t
        let w : Fin (n + 1) → ℝ := Fin.insertNth i t wbar
        have hw := hpsd.dotProduct_mulVec_nonneg w
        rw [star_trivial, dotProduct_mulVec_eq_removeIdx hX i w] at hw
        have hwi : w i = t := by simp [w]
        have hwbar : (fun k ↦ w (i.succAbove k)) = wbar := funext fun k ↦ by simp [w]
        simpa only [hwi, hwbar, ← h0, zero_mul, zero_add] using hw
      have hwu : wbar ⬝ᵥ u = 0 := by
        by_contra hne
        let t := (-(wbar ⬝ᵥ (Xbar *ᵥ wbar)) - 1) / (2 * (wbar ⬝ᵥ u))
        have ht := hlin t
        have h2ne : 2 * (wbar ⬝ᵥ u) ≠ 0 := mul_ne_zero two_ne_zero hne
        have hcalc : 2 * t * (wbar ⬝ᵥ u) = -(wbar ⬝ᵥ (Xbar *ᵥ wbar)) - 1 := by
          dsimp [t]
          field_simp [h2ne]
        linarith
      rw [hwu]
      norm_num
    · let t := -(wbar ⬝ᵥ u) / X i i
      let w : Fin (n + 1) → ℝ := Fin.insertNth i t wbar
      have hwi : w i = t := by simp [w]
      have hwbar : (fun k ↦ w (i.succAbove k)) = wbar := funext fun k ↦ by simp [w]
      have hmul : 0 ≤ X i i * (w ⬝ᵥ (X *ᵥ w)) :=
        mul_nonneg hpos.le (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg w)
      have hid : X i i *
          (X i i * t ^ 2 + 2 * t * (wbar ⬝ᵥ u) + wbar ⬝ᵥ (Xbar *ᵥ wbar)) =
          X i i * (wbar ⬝ᵥ (Xbar *ᵥ wbar)) - (wbar ⬝ᵥ u) ^ 2 := by
        dsimp [t]
        field_simp [hpos.ne']
        ring
      have hw_eq : w ⬝ᵥ (X *ᵥ w) =
          X i i * t ^ 2 + 2 * t * (wbar ⬝ᵥ u) + wbar ⬝ᵥ (Xbar *ᵥ wbar) := by
        rw [dotProduct_mulVec_eq_removeIdx hX i w, hwi, hwbar]
      rw [hw_eq, hid] at hmul
      exact hmul
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hX) fun w ↦ ?_
    rw [star_trivial, dotProduct_mulVec_eq_removeIdx hX i w]
    let wbar : Fin n → ℝ := fun k ↦ w (i.succAbove k)
    have hXbar_w : 0 ≤ wbar ⬝ᵥ (Xbar *ᵥ wbar) := by
      simpa only [star_trivial] using hXbar_psd.dotProduct_mulVec_nonneg wbar
    have hschur_w : 0 ≤ X i i * (wbar ⬝ᵥ (Xbar *ᵥ wbar)) - (wbar ⬝ᵥ u) ^ 2 := by
      have hnn := hschur_psd.dotProduct_mulVec_nonneg wbar
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, dotProduct_vecMulVec_self] at hnn
      exact hnn
    rcases eq_or_lt_of_le hdiag with h0 | hpos
    · rw [← h0, zero_mul, zero_sub, neg_nonneg] at hschur_w
      have hwu : wbar ⬝ᵥ u = 0 := by nlinarith [sq_nonneg (wbar ⬝ᵥ u)]
      change 0 ≤ X i i * (w i) ^ 2 + 2 * w i * (wbar ⬝ᵥ u) + wbar ⬝ᵥ (Xbar *ᵥ wbar)
      rw [← h0, hwu]
      linarith
    · have hid : X i i *
          (X i i * (w i) ^ 2 + 2 * w i * (wbar ⬝ᵥ u) + wbar ⬝ᵥ (Xbar *ᵥ wbar)) =
          (X i i * w i + wbar ⬝ᵥ u) ^ 2 +
            (X i i * (wbar ⬝ᵥ (Xbar *ᵥ wbar)) - (wbar ⬝ᵥ u) ^ 2) := by ring
      have hmul_nonneg : 0 ≤ X i i *
          (X i i * (w i) ^ 2 + 2 * w i * (wbar ⬝ᵥ u) + wbar ⬝ᵥ (Xbar *ᵥ wbar)) := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) hschur_w
      exact nonneg_of_mul_nonneg_right hmul_nonneg hpos

/-- Equivalence between the rotated second-order cone inequality
`ProperCone.memRotatedSOC (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar))
  ![√2 * (wbar ⬝ᵥ removeIdxRow X i)]`
and the pair of quadratic inequalities
`0 ≤ wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar)` and
`(wbar ⬝ᵥ removeIdxRow X i) ^ 2 ≤ wbar ⬝ᵥ ((X i i • removeIdxMat X i) *ᵥ wbar)` when `0 ≤ X i i`.
-/
theorem rsoc_cut_equiv {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (i : Fin (n + 1)) (hdiag : 0 ≤ X i i) (wbar : Fin n → ℝ) :
    ProperCone.memRotatedSOC (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar))
        ![√2 * (wbar ⬝ᵥ removeIdxRow X i)] ↔
      0 ≤ wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar) ∧
        (wbar ⬝ᵥ removeIdxRow X i) ^ 2 ≤
          wbar ⬝ᵥ ((X i i • removeIdxMat X i) *ᵥ wbar) := by
  rw [ProperCone.memRotatedSOC_iff, Fin.sum_univ_one, Matrix.cons_val_fin_one,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsq2 : (√2 * (wbar ⬝ᵥ removeIdxRow X i)) ^ 2 =
      2 * (wbar ⬝ᵥ removeIdxRow X i) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [hsq2]
  refine ⟨fun ⟨_, hquad, hineq⟩ ↦ ⟨hquad, by linarith⟩,
    fun ⟨hquad, hineq⟩ ↦ ⟨hdiag, hquad, by linarith⟩⟩

/-- Every positive semidefinite matrix `X` satisfies the rotated second-order cone disaggregation
cuts for every index `i : Fin (n + 1)` and test vector `wbar : Fin n → ℝ`. -/
theorem rsoc_cut_of_posSemidef {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.PosSemidef) (i : Fin (n + 1)) (wbar : Fin n → ℝ) :
    ProperCone.memRotatedSOC (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar))
      ![√2 * (wbar ⬝ᵥ removeIdxRow X i)] := by
  have hSymm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
  obtain ⟨hdiag, hXbar, hschur⟩ := (posSemidef_iff_removeIdx hSymm i).mp hX
  rw [rsoc_cut_equiv i hdiag wbar]
  refine ⟨?_, ?_⟩
  · simpa only [star_trivial] using hXbar.dotProduct_mulVec_nonneg wbar
  · have hnn := hschur.dotProduct_mulVec_nonneg wbar
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_self] at hnn
    linarith

/-- Specializing `rsoc_cut_of_posSemidef` to `wbar = Pi.single j 1` recovers the `2 × 2` principal
minor rotated second-order cone cut. -/
theorem rsoc_cut_single_recovers_minor {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.PosSemidef) (i : Fin (n + 1)) (j : Fin n) :
    ProperCone.memRotatedSOC (X i i) (X (i.succAbove j) (i.succAbove j))
      ![√2 * X i (i.succAbove j)] := by
  have hcut := rsoc_cut_of_posSemidef hX i (Pi.single j 1)
  have hquad : Pi.single j (1 : ℝ) ⬝ᵥ (removeIdxMat X i *ᵥ Pi.single j 1) =
      X (i.succAbove j) (i.succAbove j) := by
    simp [Matrix.mulVec_single]
  have hrow : Pi.single j (1 : ℝ) ⬝ᵥ removeIdxRow X i = X i (i.succAbove j) := by
    simp
  simpa only [hquad, hrow] using hcut

/-- Evaluating the rotated second-order cone cut at `w = e_i ± e_k` (`i ≠ k`, whose restriction
after deleting coordinate `i` is `±e_j` with `i.succAbove j = k`) recovers the `2 × 2` principal
minor rotated second-order cone cut `memRotatedSOC (X i i) (X k k) ![√2 * X i k]`. -/
theorem rsoc_cut_e_add_sub_recovers_minor {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (i : Fin (n + 1)) (j : Fin n) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let w : Fin (n + 1) → ℝ := Pi.single i 1 + s • Pi.single (i.succAbove j) 1
    let wbar : Fin n → ℝ := fun l ↦ w (i.succAbove l)
    ProperCone.memRotatedSOC (X i i) (wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar))
        ![√2 * (wbar ⬝ᵥ removeIdxRow X i)] ↔
      ProperCone.memRotatedSOC (X i i) (X (i.succAbove j) (i.succAbove j))
        ![√2 * X i (i.succAbove j)] := by
  intro w wbar
  have hwbar : wbar = s • Pi.single j (1 : ℝ) := by
    ext l
    simp only [wbar, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.succAbove_ne i l, ↓reduceIte, zero_add,
      (Fin.succAbove_right_injective (p := i)).eq_iff]
  have hquad : wbar ⬝ᵥ (removeIdxMat X i *ᵥ wbar) = X (i.succAbove j) (i.succAbove j) := by
    rw [hwbar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsingle : Pi.single j (1 : ℝ) ⬝ᵥ (removeIdxMat X i *ᵥ Pi.single j 1) =
        X (i.succAbove j) (i.succAbove j) := by
      simp [Matrix.mulVec_single]
    rw [hsingle]
    rcases hs with rfl | rfl <;> ring
  have hrow : (√2 * (wbar ⬝ᵥ removeIdxRow X i)) ^ 2 = (√2 * X i (i.succAbove j)) ^ 2 := by
    rw [hwbar, smul_dotProduct, smul_eq_mul]
    have hsingle : Pi.single j (1 : ℝ) ⬝ᵥ removeIdxRow X i = X i (i.succAbove j) := by simp
    rw [hsingle]
    rcases hs with rfl | rfl <;> ring
  rw [ProperCone.memRotatedSOC_iff, ProperCone.memRotatedSOC_iff, Fin.sum_univ_one,
    Fin.sum_univ_one, Matrix.cons_val_fin_one, Matrix.cons_val_fin_one, hquad, hrow]

/-- Rotated second-order cone minor cut `memRotatedSOC (X i i) (X k k) ![√2 * X i k]` for all
pairs `(i, k)` of indices of a positive semidefinite matrix `X`. -/
theorem rsoc_cut_minor_of_posSemidef {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.PosSemidef) (i k : Fin (n + 1)) :
    ProperCone.memRotatedSOC (X i i) (X k k) ![√2 * X i k] := by
  by_cases hik : k = i
  · subst hik
    rw [ProperCone.memRotatedSOC_iff, Fin.sum_univ_one, Matrix.cons_val_fin_one]
    refine ⟨hX.diag_nonneg, hX.diag_nonneg, ?_⟩
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring_nf
    exact le_rfl
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    exact rsoc_cut_single_recovers_minor hX i j

/-- **`2 × 2` principal minor rotated second-order cone cut** for any index type `n : Type*`:
every `X.PosSemidef` satisfies `ProperCone.memRotatedSOC (X i i) (X j j) ![√2 * X i j]`. -/
theorem minor_rsoc_of_posSemidef {n : Type*} {X : Matrix n n ℝ} (hX : X.PosSemidef) (i j : n) :
    ProperCone.memRotatedSOC (X i i) (X j j) ![√2 * X i j] := by
  have hsub : (X.submatrix ![i, j] ![i, j]).PosSemidef := hX.submatrix ![i, j]
  have hcut := rsoc_cut_minor_of_posSemidef hsub (0 : Fin 2) 1
  simpa only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hcut

/-- Equivalence between a `2 × 2` minor rotated SOC cut and the standard SOC cut. -/
theorem minor_rsoc_iff_soc_cut {n : Type*} (X : Matrix n n ℝ) (i j : n) :
    ProperCone.memRotatedSOC (X i i) (X j j) ![√2 * X i j] ↔
      ProperCone.memLorentzCone (X i i + X j j) ![2 * X i j, X i i - X j j] := by
  rw [ProperCone.memRotatedSOC_iff, ProperCone.memLorentzCone_iff_sq, Fin.sum_univ_one,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow,
    Real.sq_sqrt zero_le_two]
  refine ⟨fun ⟨ha, hb, hle⟩ ↦ ⟨add_nonneg ha hb, by nlinarith⟩, fun ⟨hab, hle⟩ ↦ ?_⟩
  have ha : 0 ≤ X i i := by by_contra h; nlinarith [sq_nonneg (X i j)]
  have hb : 0 ≤ X j j := by by_contra h; nlinarith [sq_nonneg (X i j)]
  exact ⟨ha, hb, by linarith⟩

/-- **`2 × 2` principal minor second-order cone cut**: every `X.PosSemidef` satisfies both
`ProperCone.memLorentzCone (X i i + X j j) ![2 * X i j, X i i - X j j]` and
`√((2 * X i j) ^ 2 + (X i i - X j j) ^ 2) ≤ X i i + X j j`. -/
theorem minor_soc_cut_of_posSemidef {n : Type*} {X : Matrix n n ℝ} (hX : X.PosSemidef)
    (i j : n) :
    ProperCone.memLorentzCone (X i i + X j j) ![2 * X i j, X i i - X j j] ∧
      √((2 * X i j) ^ 2 + (X i i - X j j) ^ 2) ≤ X i i + X j j := by
  have hmem : ProperCone.memLorentzCone (X i i + X j j) ![2 * X i j, X i i - X j j] :=
    (minor_rsoc_iff_soc_cut X i j).mp (minor_rsoc_of_posSemidef hX i j)
  refine ⟨hmem, ?_⟩
  simpa [Fin.sum_univ_two] using
    (ProperCone.memLorentzCone_iff (X i i + X j j) ![2 * X i j, X i i - X j j]).mp hmem

/-- **Exact characterization of `2 × 2` principal minor positive semidefiniteness**:
for any symmetric matrix `X : Matrix n n ℝ` and indices `i j : n` (whether `i = j` or `i ≠ j`),
the `2 × 2` principal submatrix `X.submatrix ![i, j] ![i, j]` is positive semidefinite if and only
if `(X i i, X j j, ![√2 * X i j])` belongs to the rotated second-order cone. -/
theorem posSemidef_submatrix_two_iff_memRotatedSOC {n : Type*}
    {X : Matrix n n ℝ} (hX : X.IsSymm) (i j : n) :
    (X.submatrix ![i, j] ![i, j]).PosSemidef ↔
      ProperCone.memRotatedSOC (X i i) (X j j) ![√2 * X i j] := by
  refine ⟨fun hsub ↦ ?_, fun hrs ↦ ?_⟩
  · have hcut := rsoc_cut_minor_of_posSemidef hsub (0 : Fin 2) 1
    simpa only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hcut
  · rw [ProperCone.memRotatedSOC_iff, Fin.sum_univ_one, Matrix.cons_val_fin_one, mul_pow,
      Real.sq_sqrt zero_le_two] at hrs
    rcases hrs with ⟨hii, hjj, hle⟩
    let A : Matrix (Fin 2) (Fin 2) ℝ := X.submatrix ![i, j] ![i, j]
    have hA_herm : A.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext a b
      fin_cases a <;> fin_cases b <;> dsimp [A]
      · exact (hX.apply j i).symm
      · exact hX.apply j i
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun w ↦ ?_
    rw [star_trivial]
    have hquad : w ⬝ᵥ (A *ᵥ w) =
        X i i * (w 0) ^ 2 + 2 * X i j * w 0 * w 1 + X j j * (w 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, Matrix.submatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hX.apply j i]
      ring
    rw [hquad]
    have hsum_nn : 0 ≤ X i i * (w 0) ^ 2 + X j j * (w 1) ^ 2 := by positivity
    have hcross_sq : (2 * X i j * w 0 * w 1) ^ 2 ≤
        (X i i * (w 0) ^ 2 + X j j * (w 1) ^ 2) ^ 2 := by
      calc (2 * X i j * w 0 * w 1) ^ 2
          = (2 * (X i j) ^ 2) * (2 * (w 0) ^ 2 * (w 1) ^ 2) := by ring
        _ ≤ (2 * X i i * X j j) * (2 * (w 0) ^ 2 * (w 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ (X i i * (w 0) ^ 2 + X j j * (w 1) ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (X i i * (w 0) ^ 2 - X j j * (w 1) ^ 2)]
    have habs : |2 * X i j * w 0 * w 1| ≤ X i i * (w 0) ^ 2 + X j j * (w 1) ^ 2 := by
      refine (sq_le_sq₀ (abs_nonneg _) hsum_nn).mp ?_
      rw [sq_abs]
      exact hcross_sq
    linarith [(abs_le.mp habs).1]

/-- Any `2 × 2` minor rotated second-order cone cut implies the polyhedral off-diagonal bound
`2 * |c| ≤ a + b`. -/
theorem abs_entry_mul_two_le_diag_sum_of_memRotatedSOC {a b c : ℝ}
    (h : ProperCone.memRotatedSOC a b ![√2 * c]) :
    2 * |c| ≤ a + b := by
  rw [ProperCone.memRotatedSOC_iff, Fin.sum_univ_one, Matrix.cons_val_fin_one, mul_pow,
    Real.sq_sqrt zero_le_two] at h
  rcases h with ⟨ha, hb, hle⟩
  have hsq : (2 * |c|) ^ 2 ≤ (a + b) ^ 2 := by
    calc (2 * |c|) ^ 2 = 4 * c ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ 4 * (a * b) := by linarith
      _ ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  exact (sq_le_sq₀ (by positivity) (add_nonneg ha hb)).mp hsq

/-- Non-vacuity and sharpness witness on `Fin 3`: for the rank-one PSD matrix `X = v vᵀ` with
`v = ![1, 1, 2]`, `posSemidef_iff_removeIdx` and `rsoc_cut_of_posSemidef` hold, whereas perturbing
`X 0 2` from `2` to `3` violates both the `2 × 2` minor rotated SOC cut and `PosSemidef`. -/
theorem rotatedSecondOrderCuts_fin_three_witness :
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec ![1, 1, 2] ![1, 1, 2]
    let Y : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 3; 1, 1, 2; 3, 2, 4]
    X.PosSemidef ∧
      ProperCone.memRotatedSOC (X 0 0)
        ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ (removeIdxMat X 0 *ᵥ ![1, 1]))
        ![√2 * ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ removeIdxRow X 0)] ∧
      ¬ ProperCone.memRotatedSOC (Y 0 0) (Y 2 2) ![√2 * Y 0 2] ∧
      ¬ Y.PosSemidef := by
  intro X Y
  have hX_herm : X.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    simp only [X, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hX : X.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX_herm fun w ↦ ?_
    rw [star_trivial, dotProduct_vecMulVec_self]
    exact sq_nonneg _
  have hYnot_rsoc : ¬ ProperCone.memRotatedSOC (Y 0 0) (Y 2 2) ![√2 * Y 0 2] := by
    rw [ProperCone.memRotatedSOC_iff, Fin.sum_univ_one, Matrix.cons_val_fin_one, mul_pow,
      Real.sq_sqrt zero_le_two]
    norm_num [Y]
  have hYnot_psd : ¬ Y.PosSemidef := fun hY ↦
    hYnot_rsoc (minor_rsoc_of_posSemidef hY 0 2)
  exact ⟨hX, rsoc_cut_of_posSemidef hX 0 ![1, 1], hYnot_rsoc, hYnot_psd⟩

end Matrix

end
