module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.BinaryNormCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Exact Inert Rank-Two Local Hermitian Siegel Polynomials

This module proves the exact closed-form bridge theorem identifying the canonical Shimura–Ikeda
local Hermitian Siegel polynomial `UnitarySiegel.siegelPoly` for rank `n = 2` on diagonal
uniformizer-power matrices `diag(ϖ^a, ϖ^b)` (`a ≤ b`) with `UnitarySiegel.siegelPolyTwo`
in the inert (`U.quadSign = -1`) unramified quadratic case, using the `2 × 2` Hermite normal form
and inert norm congruence counts from `BinaryNormCount`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

section InertRankTwo

private lemma quadNormInt_zero (U : UnramifiedQuadEtale O F O_E E) :
    U.quadNormInt 0 = 0 :=
  U.algebraMap_O_OE_inj (by simp [U.algebraMap_O_OE_quadNormInt])

private lemma hnf2_apply_00 {R : Type*} [CommRing R] (π : R) (c d : ℕ) (x : R) :
    hnf2 π c d x 0 0 = π ^ c := rfl

private lemma hnf2_apply_01 {R : Type*} [CommRing R] (π : R) (c d : ℕ) (x : R) :
    hnf2 π c d x 0 1 = x := rfl

private lemma hnf2_apply_10 {R : Type*} [CommRing R] (π : R) (c d : ℕ) (x : R) :
    hnf2 π c d x 1 0 = 0 := rfl

private lemma hnf2_apply_11 {R : Type*} [CommRing R] (π : R) (c d : ℕ) (x : R) :
    hnf2 π c d x 1 1 = π ^ d := rfl

private lemma hnf2_conj_mul_00 {R : Type*} [CommRing R] [StarRing R]
    (π : R) (c d : ℕ) (x : R) (B' : Matrix (Fin 2) (Fin 2) R) :
    ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 0 0 = star (π ^ c) * B' 0 0 * π ^ c := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    hnf2_apply_00, hnf2_apply_10]

private lemma hnf2_conj_mul_01 {R : Type*} [CommRing R] [StarRing R]
    (π : R) (c d : ℕ) (x : R) (B' : Matrix (Fin 2) (Fin 2) R) :
    ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 0 1 =
      star (π ^ c) * B' 0 0 * x + star (π ^ c) * B' 0 1 * π ^ d := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    hnf2_apply_00, hnf2_apply_01, hnf2_apply_10, hnf2_apply_11]

private lemma hnf2_conj_mul_10 {R : Type*} [CommRing R] [StarRing R]
    (π : R) (c d : ℕ) (x : R) (B' : Matrix (Fin 2) (Fin 2) R) :
    ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 1 0 =
      (star x * B' 0 0 + star (π ^ d) * B' 1 0) * π ^ c := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    hnf2_apply_00, hnf2_apply_01, hnf2_apply_10, hnf2_apply_11]

private lemma hnf2_conj_mul_11 {R : Type*} [CommRing R] [StarRing R]
    (π : R) (c d : ℕ) (x : R) (B' : Matrix (Fin 2) (Fin 2) R) :
    ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 1 1 =
      (star x * B' 0 0 + star (π ^ d) * B' 1 0) * x +
        (star x * B' 0 1 + star (π ^ d) * B' 1 1) * π ^ d := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    hnf2_apply_01, hnf2_apply_11]

private def inertFactorCond (U : UnramifiedQuadEtale O F O_E E) (m b d : ℕ) (x : O_E) : Prop :=
  algebraMap O O_E (U.ϖ ^ d) ∣ algebraMap O O_E (U.ϖ ^ m) * x ∧
  U.ϖ ^ (2 * d) ∣ U.ϖ ^ b + U.ϖ ^ m * U.quadNormInt x

private theorem inertFactorCond_mod (U : UnramifiedQuadEtale O F O_E E) {m b d : ℕ}
    {x₁ x₂ : O_E} (hmk : QuotOE.mk U d x₁ = QuotOE.mk U d x₂) :
    inertFactorCond U m b d x₁ ↔ inertFactorCond U m b d x₂ := by
  suffices ∀ a₁ a₂ : O_E, QuotOE.mk U d a₁ = QuotOE.mk U d a₂ →
      inertFactorCond U m b d a₁ → inertFactorCond U m b d a₂ from
    ⟨this x₁ x₂ hmk, this x₂ x₁ hmk.symm⟩
  intro a₁ a₂ h ⟨h1, h2⟩
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h.symm) with ⟨z, hz⟩
  have ha₂ : a₂ = a₁ + algebraMap O O_E (U.ϖ ^ d) * z := by linear_combination hz
  rcases h1 with ⟨w, hw⟩
  refine ⟨⟨w + algebraMap O O_E (U.ϖ ^ m) * z, by rw [ha₂, mul_add, hw]; ring⟩, ?_⟩
  have htr : U.ϖ ^ d ∣ U.ϖ ^ m * U.quadTraceInt (star a₁ * z) := by
    refine ⟨U.quadTraceInt (star w * z), ?_⟩
    have hw' : star (algebraMap O O_E (U.ϖ ^ m) * a₁) = star (algebraMap O O_E (U.ϖ ^ d) * w) :=
      congrArg star hw
    simp only [star_mul, U.star_algebraMap_O_OE] at hw'
    have hmul : algebraMap O O_E (U.ϖ ^ m) * (star a₁ * z) =
        algebraMap O O_E (U.ϖ ^ d) * (star w * z) := by
      calc algebraMap O O_E (U.ϖ ^ m) * (star a₁ * z)
            = (star a₁ * algebraMap O O_E (U.ϖ ^ m)) * z := by ring
        _ = (star w * algebraMap O O_E (U.ϖ ^ d)) * z := by rw [hw']
        _ = algebraMap O O_E (U.ϖ ^ d) * (star w * z) := by ring
    have h1' := congrArg U.quadTraceInt hmul
    simpa only [← Algebra.smul_def, map_smul, smul_eq_mul] using h1'
  have hdiff : U.ϖ ^ m * U.quadNormInt a₂ - U.ϖ ^ m * U.quadNormInt a₁ =
      U.ϖ ^ d * (U.ϖ ^ m * U.quadTraceInt (star a₁ * z)) +
        U.ϖ ^ (2 * d) * (U.ϖ ^ m * U.quadNormInt z) := by
    apply U.algebraMap_O_OE_inj
    simp only [map_sub, map_add, map_mul, map_pow, U.algebraMap_O_OE_quadNormInt,
      U.algebraMap_O_OE_quadTraceInt, ha₂, star_add, star_mul, star_pow, star_star,
      U.star_algebraMap_O_OE, two_mul, pow_add]
    ring
  rcases h2 with ⟨s, hs⟩; rcases htr with ⟨t, ht⟩
  refine ⟨s + t + U.ϖ ^ m * U.quadNormInt z, ?_⟩
  have h2d : U.ϖ ^ (2 * d) = U.ϖ ^ d * U.ϖ ^ d := by rw [two_mul, pow_add]
  linear_combination hdiff + hs + U.ϖ ^ d * ht - t * h2d

private theorem inert_hnf2_factor_iff (U : UnramifiedQuadEtale O F O_E E) {a b c d : ℕ}
    (_hab : a ≤ b) (x : O_E) :
    let π := algebraMap O O_E U.ϖ
    let B := Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]
    (∃ B' : Matrix (Fin 2) (Fin 2) O_E, B'.IsHermitian ∧ (hnf2 π c d x)ᴴ * B' * hnf2 π c d x = B) ↔
      2 * c ≤ a ∧ inertFactorCond U (a - 2 * c) b d x := by
  intro π B
  have hπpow : ∀ k, π ^ k = algebraMap O O_E (U.ϖ ^ k) := fun k ↦ (map_pow _ _ _).symm
  constructor
  · rintro ⟨B', hB', hfac⟩
    have h00 : algebraMap O O_E (U.ϖ ^ c) * B' 0 0 * algebraMap O O_E (U.ϖ ^ c) =
        algebraMap O O_E (U.ϖ ^ a) := by
      have h := congrFun (congrFun hfac 0) 0
      rw [hnf2_conj_mul_00, hπpow, U.star_algebraMap_O_OE] at h
      simpa [B] using h
    have h2c : 2 * c ≤ a := by
      have hdvd : algebraMap O O_E (U.ϖ ^ (2 * c)) ∣ algebraMap O O_E (U.ϖ ^ a) :=
        ⟨B' 0 0, by rw [two_mul, pow_add, map_mul]; linear_combination -h00⟩
      have hdvdO : U.ϖ ^ (2 * c) ∣ U.ϖ ^ a :=
        (U.algebraMap_mem_span_pow_iff (2 * c) (U.ϖ ^ a)).mp (Ideal.mem_span_singleton.mpr hdvd)
      exact (pow_varpi_dvd_iff_le_valO U (pow_ne_zero a U.hϖ.ne_zero) (2 * c)).mp hdvdO |>.trans
        (by rw [valO_pow, valO_varpi, mul_one])
    have hp : B' 0 0 = algebraMap O O_E (U.ϖ ^ (a - 2 * c)) :=
      mul_pow_varpi_cancel_OE U (2 * c) (by
        rw [← map_mul, ← pow_add, Nat.add_sub_of_le h2c, ← h00, two_mul, pow_add, map_mul]; ring)
    have h01 : algebraMap O O_E (U.ϖ ^ c) * algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * x +
        algebraMap O O_E (U.ϖ ^ c) * B' 0 1 * algebraMap O O_E (U.ϖ ^ d) = 0 := by
      have h := congrFun (congrFun hfac 0) 1
      rw [hnf2_conj_mul_01, hπpow, hπpow, U.star_algebraMap_O_OE, hp] at h
      simpa [B] using h
    have hr : algebraMap O O_E (U.ϖ ^ d) * B' 0 1 = -(algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * x) :=
      mul_pow_varpi_cancel_OE U c (by linear_combination h01)
    have hB10 : B' 1 0 = star (B' 0 1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hB' 1) 0).symm
    have h11 : (star x * algebraMap O O_E (U.ϖ ^ (a - 2 * c)) +
          algebraMap O O_E (U.ϖ ^ d) * star (B' 0 1)) * x +
        (star x * B' 0 1 + algebraMap O O_E (U.ϖ ^ d) * B' 1 1) *
          algebraMap O O_E (U.ϖ ^ d) = algebraMap O O_E (U.ϖ ^ b) := by
      have h := congrFun (congrFun hfac 1) 1
      rw [hnf2_conj_mul_11, hπpow, U.star_algebraMap_O_OE, hp, hB10] at h
      simpa [B] using h
    have hsOE : algebraMap O O_E (U.ϖ ^ (2 * d)) * B' 1 1 =
        algebraMap O O_E (U.ϖ ^ b + U.ϖ ^ (a - 2 * c) * U.quadNormInt x) := by
      have hrs : algebraMap O O_E (U.ϖ ^ d) * star (B' 0 1) =
          -(algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * star x) := by
        have h := congrArg star hr
        simp only [star_mul, star_neg, U.star_algebraMap_O_OE] at h
        linear_combination h
      rw [map_add, map_mul, U.algebraMap_O_OE_quadNormInt, two_mul, pow_add, map_mul]
      linear_combination h11 - star x * hr - x * hrs
    refine ⟨h2c, ⟨-B' 0 1, by linear_combination hr⟩, ?_⟩
    exact (U.algebraMap_mem_span_pow_iff (2 * d) _).mp
      (Ideal.mem_span_singleton.mpr ⟨B' 1 1, hsOE.symm⟩)
  · rintro ⟨h2c, ⟨r0, hr0⟩, ⟨s0, hs0⟩⟩
    let B' : Matrix (Fin 2) (Fin 2) O_E :=
      !![algebraMap O O_E (U.ϖ ^ (a - 2 * c)), -r0; -star r0, algebraMap O O_E s0]
    refine ⟨B', Matrix.IsHermitian.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [B', U.star_algebraMap_O_OE], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> dsimp only
    · change ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 0 0 = B 0 0
      rw [hnf2_conj_mul_00, hπpow, U.star_algebraMap_O_OE]
      simp only [B', B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq]
      rw [← map_mul, ← map_mul, ← pow_add, ← pow_add]
      exact congrArg (algebraMap O O_E) (congrArg (U.ϖ ^ ·) (by omega))
    · change ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 0 1 = B 0 1
      rw [hnf2_conj_mul_01, hπpow, hπpow, U.star_algebraMap_O_OE]
      simp only [B', B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
      linear_combination algebraMap O O_E (U.ϖ ^ c) * hr0
    · change ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 1 0 = B 1 0
      rw [hnf2_conj_mul_10, hπpow, hπpow, U.star_algebraMap_O_OE]
      simp only [B', B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      have hr0s : star (algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * x) =
          star (algebraMap O O_E (U.ϖ ^ d) * r0) := congrArg star hr0
      simp only [star_mul, U.star_algebraMap_O_OE] at hr0s
      linear_combination algebraMap O O_E (U.ϖ ^ c) * hr0s
    · change ((hnf2 π c d x)ᴴ * B' * hnf2 π c d x) 1 1 = B 1 1
      rw [hnf2_conj_mul_11, hπpow, U.star_algebraMap_O_OE]
      simp only [B', B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq]
      have hr0s : algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * star x =
          algebraMap O O_E (U.ϖ ^ d) * star r0 := by
        have h := congrArg star hr0; simp only [star_mul, U.star_algebraMap_O_OE] at h
        linear_combination h
      have hsOE := congrArg (algebraMap O O_E) hs0
      simp only [map_add, map_mul, U.algebraMap_O_OE_quadNormInt] at hsOE
      rw [show 2 * d = d + d by omega, pow_add, map_mul] at hsOE
      linear_combination -hsOE + star x * hr0 + x * hr0s

private theorem inert_hnf2_resRank_zero_iff (U : UnramifiedQuadEtale O F O_E E) {a b c d : ℕ}
    (hab : a ≤ b) (h2c : 2 * c ≤ a) {x : O_E} {B' : Matrix (Fin 2) (Fin 2) O_E}
    (hB' : B'.IsHermitian)
    (hfac : (hnf2 (algebraMap O O_E U.ϖ) c d x)ᴴ * B' * hnf2 (algebraMap O O_E U.ϖ) c d x =
      Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]) :
    denomExpQuot U (B'.map (QuotOE.mk U 1)) = 0 ↔
      2 * c < a ∧ inertFactorCond U (a - 2 * c - 1) (b - 1) d x := by
  have hdetB' : B'.det ≠ 0 := fun h0 ↦ diag2_hermDetInt_ne U a b (by
    rw [hermDetInt_mul_factor U (diag2_isHermitian U _ _) hB' hfac,
      (hermDetInt_eq_zero_iff U hB').mpr h0, mul_zero])
  rw [(denomExpQuot_two_cases U hB' hdetB').2.2]
  have hπpow : ∀ k, (algebraMap O O_E U.ϖ) ^ k = algebraMap O O_E (U.ϖ ^ k) :=
    fun k ↦ (map_pow _ _ _).symm
  have h00 : algebraMap O O_E (U.ϖ ^ c) * B' 0 0 * algebraMap O O_E (U.ϖ ^ c) =
      algebraMap O O_E (U.ϖ ^ a) := by
    have h := congrFun (congrFun hfac 0) 0
    rw [hnf2_conj_mul_00, hπpow, U.star_algebraMap_O_OE] at h
    simpa using h
  have hp : B' 0 0 = algebraMap O O_E (U.ϖ ^ (a - 2 * c)) :=
    mul_pow_varpi_cancel_OE U (2 * c) (by
      rw [← map_mul, ← pow_add, Nat.add_sub_of_le h2c, ← h00, two_mul, pow_add, map_mul]; ring)
  have h01 : algebraMap O O_E (U.ϖ ^ c) * algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * x +
      algebraMap O O_E (U.ϖ ^ c) * B' 0 1 * algebraMap O O_E (U.ϖ ^ d) = 0 := by
    have h := congrFun (congrFun hfac 0) 1
    rw [hnf2_conj_mul_01, hπpow, hπpow, U.star_algebraMap_O_OE, hp] at h
    simpa using h
  have hr : algebraMap O O_E (U.ϖ ^ d) * B' 0 1 = -(algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * x) :=
    mul_pow_varpi_cancel_OE U c (by linear_combination h01)
  have hB10 : B' 1 0 = star (B' 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hB' 1) 0).symm
  have h11 : (star x * algebraMap O O_E (U.ϖ ^ (a - 2 * c)) +
        algebraMap O O_E (U.ϖ ^ d) * star (B' 0 1)) * x +
      (star x * B' 0 1 + algebraMap O O_E (U.ϖ ^ d) * B' 1 1) *
        algebraMap O O_E (U.ϖ ^ d) = algebraMap O O_E (U.ϖ ^ b) := by
    have h := congrFun (congrFun hfac 1) 1
    rw [hnf2_conj_mul_11, hπpow, U.star_algebraMap_O_OE, hp, hB10] at h
    simpa using h
  have hsOE : algebraMap O O_E (U.ϖ ^ (2 * d)) * B' 1 1 =
      algebraMap O O_E (U.ϖ ^ b + U.ϖ ^ (a - 2 * c) * U.quadNormInt x) := by
    have hrs : algebraMap O O_E (U.ϖ ^ d) * star (B' 0 1) =
        -(algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * star x) := by
      have h := congrArg star hr
      simp only [star_mul, star_neg, U.star_algebraMap_O_OE] at h
      linear_combination h
    rw [map_add, map_mul, U.algebraMap_O_OE_quadNormInt, two_mul, pow_add, map_mul]
    linear_combination h11 - star x * hr - x * hrs
  constructor
  · intro hdvd
    have hlt : 2 * c < a := by
      by_contra hge
      have heq : a - 2 * c = 0 := by omega
      rcases hdvd 0 0 with ⟨w, hw⟩
      rw [hp, heq, pow_zero, map_one] at hw
      exact U.hϖ.not_isUnit ((isUnit_algebraMap_O_OE_iff U U.ϖ).mp
        (IsUnit.of_mul_eq_one w hw.symm))
    refine ⟨hlt, ?_, ?_⟩
    · rcases hdvd 0 1 with ⟨w, hw⟩
      refine ⟨-w, U.mul_varpi_cancel_OE ?_⟩
      have h1 : algebraMap O O_E U.ϖ * (algebraMap O O_E (U.ϖ ^ (a - 2 * c - 1)) * x) =
          algebraMap O O_E (U.ϖ ^ (a - 2 * c)) * x := by
        rw [← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a - 2 * c)]
      rw [h1, ← neg_eq_iff_eq_neg.mpr hr, hw]; ring
    · rcases hdvd 1 1 with ⟨w, hw⟩
      have hOE : algebraMap O O_E (U.ϖ ^ (2 * d + 1)) ∣
          algebraMap O O_E (U.ϖ ^ b + U.ϖ ^ (a - 2 * c) * U.quadNormInt x) :=
        ⟨w, by rw [← hsOE, hw, pow_succ, map_mul]; ring⟩
      rcases (U.algebraMap_mem_span_pow_iff (2 * d + 1) _).mp
          (Ideal.mem_span_singleton.mpr hOE) with ⟨s, hs⟩
      refine ⟨s, mul_left_cancel₀ U.hϖ.ne_zero ?_⟩
      calc U.ϖ * (U.ϖ ^ (b - 1) + U.ϖ ^ (a - 2 * c - 1) * U.quadNormInt x)
            = U.ϖ ^ b + U.ϖ ^ (a - 2 * c) * U.quadNormInt x := by
              rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b), ← mul_assoc,
                ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a - 2 * c)]
        _ = U.ϖ ^ (2 * d + 1) * s := hs
        _ = U.ϖ * (U.ϖ ^ (2 * d) * s) := by rw [pow_succ']; ring
  · rintro ⟨hlt, ⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ i j
    fin_cases i <;> fin_cases j
    · change algebraMap O O_E U.ϖ ∣ B' 0 0
      rw [hp]
      exact ⟨algebraMap O O_E (U.ϖ ^ (a - 2 * c - 1)), by
        rw [← map_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a - 2 * c)]⟩
    · change algebraMap O O_E U.ϖ ∣ B' 0 1
      refine ⟨-w1, mul_pow_varpi_cancel_OE U d ?_⟩
      have h1 : algebraMap O O_E (U.ϖ ^ d) * (algebraMap O O_E U.ϖ * (-w1)) =
          -(algebraMap O O_E U.ϖ * (algebraMap O O_E (U.ϖ ^ d) * w1)) := by ring
      rw [hr, h1, ← hw1, ← mul_assoc, ← map_mul, ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ a - 2 * c)]
    · change algebraMap O O_E U.ϖ ∣ B' 1 0
      rw [hB10]
      have h01_dvd : algebraMap O O_E U.ϖ ∣ B' 0 1 := by
        refine ⟨-w1, mul_pow_varpi_cancel_OE U d ?_⟩
        have h1 : algebraMap O O_E (U.ϖ ^ d) * (algebraMap O O_E U.ϖ * (-w1)) =
            -(algebraMap O O_E U.ϖ * (algebraMap O O_E (U.ϖ ^ d) * w1)) := by ring
        rw [hr, h1, ← hw1, ← mul_assoc, ← map_mul, ← pow_succ',
          Nat.sub_add_cancel (by omega : 1 ≤ a - 2 * c)]
      rcases h01_dvd with ⟨t, ht⟩
      exact ⟨star t, by rw [ht, star_mul, U.star_algebraMap_O_OE, mul_comm]⟩
    · change algebraMap O O_E U.ϖ ∣ B' 1 1
      refine ⟨algebraMap O O_E w2, mul_pow_varpi_cancel_OE U (2 * d) ?_⟩
      rw [hsOE]
      have h2 := congrArg (algebraMap O O_E) hw2
      have h3 : U.ϖ * (U.ϖ ^ (b - 1) + U.ϖ ^ (a - 2 * c - 1) * U.quadNormInt x) =
          U.ϖ ^ b + U.ϖ ^ (a - 2 * c) * U.quadNormInt x := by
        rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b), ← mul_assoc,
          ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a - 2 * c)]
      rw [← h3, map_mul, h2]; simp only [map_mul]; ring

private def inertCount (q m b d : ℕ) : ℕ :=
  if 2 * d ≤ b then q ^ (2 * min d (m / 2))
  else if Even (b - m) ∧ 2 * d ≤ m + b then (q + 1) * q ^ (m - 1)
  else 0

private theorem card_inert_valid_x (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) {m b : ℕ} (hmb : m ≤ b) (d : ℕ) :
    Nat.card { y : QuotOE U d // ∀ x, QuotOE.mk U d x = y → inertFactorCond U m b d x } =
      inertCount U.resCard m b d := by
  let _ : IsDomain O_E := U.inert_isDomain hinert
  let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
  have hπ : Irreducible (algebraMap O O_E U.ϖ) := U.inert_irr hinert
  unfold inertCount
  by_cases h2d : 2 * d ≤ b
  · rw [ite_eq_left h2d]
    have hiff : ∀ x : O_E, inertFactorCond U m b d x ↔
        algebraMap O O_E (U.ϖ ^ (d - min d (m / 2))) ∣ x := fun x ↦ by
      have hdvd_b : U.ϖ ^ (2 * d) ∣ U.ϖ ^ b := pow_dvd_pow U.ϖ h2d
      by_cases hx : x = 0
      · subst hx; simp [inertFactorCond, quadNormInt_zero, hdvd_b]
      rcases exists_unit_mul_pow_dvr hπ hx with ⟨k, u, rfl⟩
      have hnorm : U.quadNormInt ((u : O_E) * algebraMap O O_E U.ϖ ^ k) =
          U.quadNormInt (u : O_E) * U.ϖ ^ (2 * k) := by
        rw [map_mul, map_pow, U.quadNormInt_algebraMap, ← pow_mul]
      have huO : IsUnit (U.quadNormInt (u : O_E)) := u.isUnit.map U.quadNormInt
      have hdvd_pow : ∀ r : ℕ, algebraMap O O_E (U.ϖ ^ r) ∣
          (u : O_E) * algebraMap O O_E U.ϖ ^ k ↔ r ≤ k := fun r ↦ by
        rw [map_pow]
        constructor
        · rintro ⟨w, hw⟩
          have hv := congrArg (IsDiscreteValuationRing.addVal O_E) hw
          rw [AddValuation.map_mul, AddValuation.map_mul,
            IsDiscreteValuationRing.addVal_eq_zero_of_unit u, zero_add,
            IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
            IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_one, nsmul_one] at hv
          exact Nat.cast_le.mp (hv ▸ le_self_add)
        · intro hrk
          exact ⟨(u : O_E) * algebraMap O O_E U.ϖ ^ (k - r), by
            rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hrk]⟩
      constructor
      · rintro ⟨_, h2⟩
        have h2' : U.ϖ ^ (2 * d) ∣
            U.ϖ ^ m * U.quadNormInt ((u : O_E) * algebraMap O O_E U.ϖ ^ k) :=
          (dvd_add_right hdvd_b).mp h2
        rw [hnorm, show U.ϖ ^ m * (U.quadNormInt (u : O_E) * U.ϖ ^ (2 * k)) =
          U.quadNormInt (u : O_E) * U.ϖ ^ (m + 2 * k) by rw [pow_add]; ring] at h2'
        have hle := (pow_varpi_dvd_iff_le_valO U
          (mul_ne_zero huO.ne_zero (pow_ne_zero _ U.hϖ.ne_zero)) (2 * d)).mp h2'
        rw [valO_mul U huO.ne_zero (pow_ne_zero _ U.hϖ.ne_zero), valO_unit U huO, zero_add,
          valO_pow, valO_varpi, mul_one] at hle
        exact (hdvd_pow _).mpr (by omega)
      · intro hdiv
        have hk : d - min d (m / 2) ≤ k := (hdvd_pow _).mp hdiv
        refine ⟨⟨(u : O_E) * algebraMap O O_E U.ϖ ^ (m + k - d), ?_⟩,
          dvd_add hdvd_b ?_⟩
        · rw [map_pow, map_pow]
          calc algebraMap O O_E U.ϖ ^ m * ((u : O_E) * algebraMap O O_E U.ϖ ^ k)
                = (u : O_E) * algebraMap O O_E U.ϖ ^ (m + k) := by rw [pow_add]; ring
            _ = algebraMap O O_E U.ϖ ^ d * ((u : O_E) * algebraMap O O_E U.ϖ ^ (m + k - d)) := by
                  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
        · rw [hnorm]
          exact ⟨U.quadNormInt (u : O_E) * U.ϖ ^ (m + 2 * k - 2 * d), by
            calc U.ϖ ^ m * (U.quadNormInt (u : O_E) * U.ϖ ^ (2 * k))
                  = U.quadNormInt (u : O_E) * U.ϖ ^ (m + 2 * k) := by rw [pow_add]; ring
              _ = U.ϖ ^ (2 * d) * (U.quadNormInt (u : O_E) * U.ϖ ^ (m + 2 * k - 2 * d)) := by
                    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]⟩
    let k0 := d - min d (m / 2)
    have e : { y : QuotOE U d // ∀ x, QuotOE.mk U d x = y → inertFactorCond U m b d x } ≃
        { y : QuotOE U d // ∃ z : O_E, QuotOE.mk U d (algebraMap O O_E (U.ϖ ^ k0) * z) = y } :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y, by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          rcases (hiff x).mp (hy x rfl) with ⟨z, rfl⟩
          exact ⟨z, rfl⟩⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y, fun x hx ↦ by
          rcases hy with ⟨z, hz⟩
          exact (inertFactorCond_mod U (hx.trans hz.symm)).mpr ((hiff _).mpr ⟨z, rfl⟩)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, card_quotOE_dvd U (Nat.sub_le d _), show d - k0 = min d (m / 2) by omega]
  · rw [ite_eq_right h2d]
    have hneed : ∀ x : O_E, inertFactorCond U m b d x →
        Even (b - m) ∧ 2 * d ≤ m + b ∧
          ∃ y : O_E, x = algebraMap O O_E (U.ϖ ^ ((b - m) / 2)) * y ∧
            U.ϖ ^ (2 * d - b) ∣ U.quadNormInt y - ((-1 : Oˣ) : O) := fun x ⟨h1, h2⟩ ↦ by
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [quadNormInt_zero, mul_zero, add_zero] at h2
        have := (pow_varpi_dvd_iff_le_valO U (pow_ne_zero b U.hϖ.ne_zero) (2 * d)).mp h2
        rw [valO_pow, valO_varpi, mul_one] at this; omega
      rcases exists_unit_mul_pow_dvr hπ hx0 with ⟨k, u, rfl⟩
      have hnorm : U.quadNormInt ((u : O_E) * algebraMap O O_E U.ϖ ^ k) =
          U.quadNormInt (u : O_E) * U.ϖ ^ (2 * k) := by
        rw [map_mul, map_pow, U.quadNormInt_algebraMap, ← pow_mul]
      have huO : IsUnit (U.quadNormInt (u : O_E)) := u.isUnit.map U.quadNormInt
      have hmk_eq : m + 2 * k = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdiv1 : U.ϖ ^ (m + 2 * k + 1) ∣ U.ϖ ^ b := pow_dvd_pow U.ϖ (by omega)
          have hdiv2 : U.ϖ ^ (m + 2 * k + 1) ∣ U.ϖ ^ b + U.ϖ ^ m *
              U.quadNormInt ((u : O_E) * algebraMap O O_E U.ϖ ^ k) :=
            dvd_trans (pow_dvd_pow U.ϖ (by omega)) h2
          have hdiv3 := (dvd_add_right hdiv1).mp hdiv2
          rw [hnorm, show U.ϖ ^ m * (U.quadNormInt (u : O_E) * U.ϖ ^ (2 * k)) =
            U.quadNormInt (u : O_E) * U.ϖ ^ (m + 2 * k) by rw [pow_add]; ring] at hdiv3
          have := (pow_varpi_dvd_iff_le_valO U
            (mul_ne_zero huO.ne_zero (pow_ne_zero _ U.hϖ.ne_zero)) (m + 2 * k + 1)).mp hdiv3
          rw [valO_mul U huO.ne_zero (pow_ne_zero _ U.hϖ.ne_zero), valO_unit U huO, zero_add,
            valO_pow, valO_varpi, mul_one] at this; omega
        · have hdiv1 : U.ϖ ^ (b + 1) ∣ U.ϖ ^ m *
              U.quadNormInt ((u : O_E) * algebraMap O O_E U.ϖ ^ k) := by
            rw [hnorm, show U.ϖ ^ m * (U.quadNormInt (u : O_E) * U.ϖ ^ (2 * k)) =
              U.quadNormInt (u : O_E) * U.ϖ ^ (m + 2 * k) by rw [pow_add]; ring]
            exact dvd_mul_of_dvd_right (pow_dvd_pow U.ϖ (by omega)) _
          have hdiv2 := dvd_trans (pow_dvd_pow U.ϖ (by omega : b + 1 ≤ 2 * d)) h2
          have hdiv3 := (dvd_add_left hdiv1).mp hdiv2
          have := (pow_varpi_dvd_iff_le_valO U (pow_ne_zero b U.hϖ.ne_zero) (b + 1)).mp hdiv3
          rw [valO_pow, valO_varpi, mul_one] at this; omega
      have hle_mk : d ≤ m + k := by
        rcases h1 with ⟨w, hw⟩
        have hv := congrArg (IsDiscreteValuationRing.addVal O_E) hw
        rw [map_pow, map_pow, show algebraMap O O_E U.ϖ ^ m * ((u : O_E) *
          algebraMap O O_E U.ϖ ^ k) = (u : O_E) * algebraMap O O_E U.ϖ ^ (m + k) by
            rw [pow_add]; ring] at hv
        rw [AddValuation.map_mul, AddValuation.map_mul,
          IsDiscreteValuationRing.addVal_eq_zero_of_unit u, zero_add,
          IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
          IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_one, nsmul_one] at hv
        exact Nat.cast_le.mp (hv ▸ le_self_add)
      refine ⟨⟨k, by omega⟩, by omega, (u : O_E), by
        rw [show (b - m) / 2 = k by omega, map_pow, mul_comm], ?_⟩
      rcases h2 with ⟨s, hs⟩
      refine ⟨s, mul_left_cancel₀ (pow_ne_zero b U.hϖ.ne_zero) ?_⟩
      rw [hnorm] at hs
      have hs' : U.ϖ ^ b * (U.quadNormInt (u : O_E) + 1) = U.ϖ ^ b * (U.ϖ ^ (2 * d - b) * s) := by
        calc U.ϖ ^ b * (U.quadNormInt (u : O_E) + 1)
              = U.ϖ ^ b + U.ϖ ^ m * (U.quadNormInt (u : O_E) * U.ϖ ^ (2 * k)) := by
                rw [← hmk_eq, pow_add]; ring
          _ = U.ϖ ^ (2 * d) * s := hs
          _ = U.ϖ ^ b * (U.ϖ ^ (2 * d - b) * s) := by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      simpa [sub_neg_eq_add] using hs'
    split_ifs with hcond
    · rcases hcond with ⟨heven, hle_mb⟩
      set δ := (b - m) / 2
      have h2δ : 2 * δ = b - m := by rcases heven with ⟨k, hk⟩; omega
      have hδd : δ < d := by omega
      let S_lo := { z : QuotOE U (d - δ) //
        ∀ a, QuotOE.mk U (d - δ) a = z → U.ϖ ^ (2 * d - b) ∣ U.quadNormInt a - ((-1 : Oˣ) : O) }
      let S_hi := { y : QuotOE U d // ∀ x, QuotOE.mk U d x = y → inertFactorCond U m b d x }
      let mulδ : QuotOE U (d - δ) → QuotOE U d := fun z ↦
        Quotient.liftOn' z (fun a ↦ QuotOE.mk U d (algebraMap O O_E (U.ϖ ^ δ) * a))
          (fun a₁ a₂ hrel ↦ by
            have hq : QuotOE.mk U (d - δ) a₁ = QuotOE.mk U (d - δ) a₂ := Quotient.sound' hrel
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq) with ⟨w, hw⟩
            apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
            refine ⟨w, ?_⟩
            calc algebraMap O O_E (U.ϖ ^ δ) * a₁ - algebraMap O O_E (U.ϖ ^ δ) * a₂
                  = algebraMap O O_E (U.ϖ ^ δ) * (a₁ - a₂) := by ring
              _ = algebraMap O O_E (U.ϖ ^ δ) * (algebraMap O O_E (U.ϖ ^ (d - δ)) * w) := by rw [hw]
              _ = algebraMap O O_E (U.ϖ ^ d) * w := by
                    rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le (by omega)])
      let φ : S_lo → S_hi := fun ⟨z, hz⟩ ↦
        ⟨mulδ z, by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          intro x hx
          change QuotOE.mk U d x = QuotOE.mk U d (algebraMap O O_E (U.ϖ ^ δ) * a) at hx
          refine (inertFactorCond_mod U hx).mpr ⟨⟨algebraMap O O_E (U.ϖ ^ (m + δ - d)) * a, by
              calc algebraMap O O_E (U.ϖ ^ m) * (algebraMap O O_E (U.ϖ ^ δ) * a)
                    = algebraMap O O_E (U.ϖ ^ (m + δ)) * a := by
                      rw [← mul_assoc, ← map_mul, ← pow_add]
                _ = algebraMap O O_E (U.ϖ ^ (d + (m + δ - d))) * a := by
                      congr 3; omega
                _ = algebraMap O O_E (U.ϖ ^ d) * (algebraMap O O_E (U.ϖ ^ (m + δ - d)) * a) := by
                      rw [pow_add, map_mul, mul_assoc]⟩, ?_⟩
          rcases hz a rfl with ⟨s, hs⟩
          refine ⟨s, ?_⟩
          rw [map_mul, U.quadNormInt_algebraMap, ← pow_mul, mul_comm δ 2]
          have h1 : U.ϖ ^ m * (U.ϖ ^ (2 * δ) * U.quadNormInt a) =
              U.ϖ ^ b * U.quadNormInt a := by
            rw [← mul_assoc, ← pow_add, show m + 2 * δ = b by omega]
          rw [h1, show U.ϖ ^ b + U.ϖ ^ b * U.quadNormInt a =
            U.ϖ ^ b * (U.quadNormInt a - ((-1 : Oˣ) : O)) by simp; ring, hs, ← mul_assoc,
            ← pow_add, Nat.add_sub_of_le (by omega)]⟩
      have hφ_bij : Function.Bijective φ := by
        refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
          obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
          have h1 : QuotOE.mk U d (algebraMap O O_E (U.ϖ ^ δ) * a₁) =
              QuotOE.mk U d (algebraMap O O_E (U.ϖ ^ δ) * a₂) := congrArg Subtype.val heq
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨w, hw⟩
          apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
          refine ⟨w, mul_pow_varpi_cancel_OE U δ ?_⟩
          calc algebraMap O O_E (U.ϖ ^ δ) * (a₁ - a₂)
                = algebraMap O O_E (U.ϖ ^ δ) * a₁ - algebraMap O O_E (U.ϖ ^ δ) * a₂ := by ring
            _ = algebraMap O O_E (U.ϖ ^ d) * w := hw
            _ = algebraMap O O_E (U.ϖ ^ δ) * (algebraMap O O_E (U.ϖ ^ (d - δ)) * w) := by
                  rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
        · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨_, _, a, rfl, ha⟩ := hneed x (hy x rfl)
          refine ⟨⟨QuotOE.mk U (d - δ) a, fun a' ha' ↦ ?_⟩, Subtype.ext rfl⟩
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha') with ⟨w, hw⟩
          have ha'eq : a' = a + algebraMap O O_E (U.ϖ ^ (d - δ)) * w := by linear_combination hw
          have hdiff : U.quadNormInt a' - U.quadNormInt a =
              U.ϖ ^ (d - δ) * (U.quadTraceInt (star a * w) + U.ϖ ^ (d - δ) * U.quadNormInt w) := by
            apply U.algebraMap_O_OE_inj
            simp only [map_sub, map_mul, map_add, U.algebraMap_O_OE_quadNormInt,
              U.algebraMap_O_OE_quadTraceInt, ha'eq, star_add, star_mul, star_star,
              U.star_algebraMap_O_OE]
            ring
          have h1 := dvd_trans (pow_dvd_pow U.ϖ (by omega : 2 * d - b ≤ d - δ))
            (dvd_mul_right (U.ϖ ^ (d - δ))
              (U.quadTraceInt (star a * w) + U.ϖ ^ (d - δ) * U.quadNormInt w))
          rw [← hdiff] at h1
          rcases h1 with ⟨r, hr⟩; rcases ha with ⟨s, hs⟩
          exact ⟨r + s, by linear_combination hr + hs⟩
      rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
        card_inert_norm_mod_pow U hinert (by omega : 1 ≤ 2 * d - b) (by omega : 2 * d - b ≤ d - δ)
          (-1 : Oˣ)]
      congr 2; omega
    · have : IsEmpty { y : QuotOE U d //
          ∀ x, QuotOE.mk U d x = y → inertFactorCond U m b d x } :=
        ⟨fun ⟨y, hy⟩ ↦ by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨he, hle, _⟩ := hneed x (hy x rfl)
          exact hcond ⟨he, hle⟩⟩
      exact Nat.card_of_isEmpty

private def inertC {R : Type*} [CommRing R] (q : ℕ) (T : R) (m b : ℕ) : R :=
  ∑ d ∈ Finset.range ((m + b) / 2 + 1),
    T ^ (2 * d) *
      if 2 * d = m + b then (inertCount q m b d : R)
      else (1 - T) * ((inertCount q m b d : R) +
        (q : R) * T * (if m = 0 then 0 else (inertCount q (m - 1) (b - 1) d : R)))

private theorem sum_pair_alt {R : Type*} [CommRing R] (T : R) (n : ℕ) :
    ∑ d ∈ Finset.range n, T ^ (2 * d) * (1 - T) = ∑ j ∈ Finset.range (2 * n), (-T) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, show (-T) ^ (2 * n) = T ^ (2 * n) by
        rw [neg_pow, Even.neg_one_pow (even_two_mul n), one_mul],
      show (-T) ^ (2 * n + 1) = -(T ^ (2 * n) * T) by
        rw [pow_succ, neg_pow, Even.neg_one_pow (even_two_mul n), one_mul]; ring]
    ring

private theorem sum_pair_pos {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    ∑ d ∈ Finset.range n, z ^ (2 * d) * (1 + z) = ∑ k ∈ Finset.range (2 * n), z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]; ring

private theorem sum_telescoping_sq {R : Type*} [CommRing R] (T : R) (n : ℕ) :
    ∑ i ∈ Finset.range n, T ^ (2 * i) * (1 - T ^ 2) + T ^ (2 * n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    linear_combination ih

private theorem inertC_zero {R : Type*} [CommRing R] (q : ℕ) (T : R) (b : ℕ) :
    inertC q T 0 b = ∑ j ∈ Finset.range (b + 1), (-T) ^ j := by
  unfold inertC
  simp only [Nat.zero_add, ↓reduceIte, mul_zero, add_zero]
  have hcnt : ∀ d, 2 * d ≤ b → (inertCount q 0 b d : R) = 1 := fun d hd ↦ by
    simp [inertCount, hd]
  rcases Nat.even_or_odd b with ⟨β, rfl⟩ | ⟨β, rfl⟩
  · rw [show (β + β) / 2 = β by omega, Finset.sum_range_succ,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 * β = β + β) h),
      hcnt β (by omega), mul_one, show β + β + 1 = 2 * β + 1 by omega,
      Finset.sum_range_succ (fun j ↦ (-T) ^ j), ← sum_pair_alt T β,
      show (-T) ^ (2 * β) = T ^ (2 * β) by
        rw [neg_pow, Even.neg_one_pow (even_two_mul β), one_mul]]
    congr 1
    exact Finset.sum_congr rfl fun d hd ↦ by
      have := Finset.mem_range.mp hd
      rw [ite_eq_right_iff.mpr (by omega), hcnt d (by omega), mul_one]
  · rw [show (2 * β + 1) / 2 + 1 = β + 1 by omega,
      show 2 * β + 1 + 1 = 2 * (β + 1) by omega, ← sum_pair_alt T (β + 1)]
    exact Finset.sum_congr rfl fun d hd ↦ by
      have := Finset.mem_range.mp hd
      rw [ite_eq_right_iff.mpr (by omega), hcnt d (by omega), mul_one]

private theorem inertC_pos {R : Type*} [CommRing R] (q : ℕ) (T : R) {m b : ℕ}
    (hm : 1 ≤ m) (hmb : m ≤ b) :
    inertC q T m b =
      (1 - T) * (∑ k ∈ Finset.range (m - 1), ((q : R) * T) ^ k) +
      ((q : R) * T) ^ (m - 1) * (∑ j ∈ Finset.range (b - m + 3), (-T) ^ j) +
      ((q : R) * T) ^ m * (∑ j ∈ Finset.range (b - m + 1), (-T) ^ j) := by
  unfold inertC
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  set u := m / 2
  set β := b / 2
  have huβ : u ≤ β := by omega
  have hβmb : β ≤ (m + b) / 2 := by omega
  -- Split the sum at u, then at β (or β + 1)
  have hsplit1 : ∀ f : ℕ → R,
      ∑ d ∈ Finset.range ((m + b) / 2 + 1), f d =
        (∑ d ∈ Finset.range u, f d) +
        (∑ i ∈ Finset.range (β - u), f (u + i)) +
        f β +
        (∑ i ∈ Finset.range ((m + b) / 2 - β), f (β + 1 + i)) := fun f ↦ by
    have h1 : (m + b) / 2 + 1 = (β + 1) + ((m + b) / 2 - β) := by omega
    have h2 : β = u + (β - u) := by omega
    rw [h1, Finset.sum_range_add, Finset.sum_range_succ, h2, Finset.sum_range_add,
      show u + (β - u) = β by omega]
  rw [hsplit1]
  -- Part 1: d < u (so 2d < m ≤ b, 2d ≤ b - 1, and both inertCount equal q^(2d))
  have hpart1 : ∑ d ∈ Finset.range u, T ^ (2 * d) *
      (if 2 * d = m + b then (inertCount q m b d : R)
       else (1 - T) * ((inertCount q m b d : R) +
         (q : R) * T * (inertCount q (m - 1) (b - 1) d : R))) =
      (1 - T) * ∑ k ∈ Finset.range (2 * u), ((q : R) * T) ^ k := by
    rw [← sum_pair_pos ((q : R) * T) u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd ↦ by
      have hd' : d < u := Finset.mem_range.mp hd
      rw [ite_eq_right (by omega)]
      simp only [inertCount, show 2 * d ≤ b by omega, show 2 * d ≤ b - 1 by omega, ↓reduceIte,
        show min d (m / 2) = d by omega, show min d ((m - 1) / 2) = d by omega, Nat.cast_pow]
      rw [mul_pow]; ring
  rw [hpart1]
  -- Helper for Case 2 tail (d > β) when Even (b - m) vs Odd (b - m)
  have htail : ∑ i ∈ Finset.range ((m + b) / 2 - β),
      T ^ (2 * (β + 1 + i)) *
        (if 2 * (β + 1 + i) = m + b then (inertCount q m b (β + 1 + i) : R)
         else (1 - T) * ((inertCount q m b (β + 1 + i) : R) +
           (q : R) * T * (inertCount q (m - 1) (b - 1) (β + 1 + i) : R))) =
      if Even (b - m) then
        ((q : R) + 1) * (q : R) ^ (m - 1) * T ^ (2 * (β + 1))
      else 0 := by
    split_ifs with hev
    · have hlen : 1 ≤ (m + b) / 2 - β := by
        rcases hev with ⟨k, hk⟩; omega
      rw [show (m + b) / 2 - β = ((m + b) / 2 - β - 1) + 1 by omega, Finset.sum_range_succ]
      have hlast : 2 * (β + 1 + ((m + b) / 2 - β - 1)) = m + b := by
        rcases hev with ⟨k, hk⟩; omega
      rw [ite_eq_left hlast]
      have hcnt_hi : ∀ i, i ≤ (m + b) / 2 - β - 1 →
          (inertCount q m b (β + 1 + i) : R) = ((q : R) + 1) * (q : R) ^ (m - 1) := fun i hi ↦ by
        unfold inertCount
        rw [ite_eq_right (by omega), ite_eq_left ⟨hev, by omega⟩]
        push_cast; rfl
      have hcnt_lo : ∀ i, i < (m + b) / 2 - β - 1 →
          (inertCount q (m - 1) (b - 1) (β + 1 + i) : R) =
            ((q : R) + 1) * (q : R) ^ (m - 2) := fun i hi ↦ by
        unfold inertCount
        rw [ite_eq_right (by omega),
          ite_eq_left ⟨by rwa [show b - 1 - (m - 1) = b - m by omega], by omega⟩,
          show m - 1 - 1 = m - 2 by omega]
        push_cast; rfl
      have hpre : ∑ i ∈ Finset.range ((m + b) / 2 - β - 1),
            T ^ (2 * (β + 1 + i)) *
              (if 2 * (β + 1 + i) = m + b then (inertCount q m b (β + 1 + i) : R)
               else (1 - T) * ((inertCount q m b (β + 1 + i) : R) +
                 (q : R) * T * (inertCount q (m - 1) (b - 1) (β + 1 + i) : R))) =
          ((q : R) + 1) * (q : R) ^ (m - 1) * T ^ (2 * (β + 1)) *
            ∑ i ∈ Finset.range ((m + b) / 2 - β - 1), T ^ (2 * i) * (1 - T ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hi' := Finset.mem_range.mp hi
          have hm2 : 2 ≤ m := by rcases hev with ⟨k, hk⟩; omega
          rw [ite_eq_right (by omega), hcnt_hi i (by omega), hcnt_lo i hi',
            show 2 * (β + 1 + i) = 2 * (β + 1) + 2 * i by omega, pow_add,
            show (q : R) * T * (((q : R) + 1) * (q : R) ^ (m - 2)) =
              ((q : R) + 1) * ((q : R) * (q : R) ^ (m - 2)) * T by ring,
            ← pow_succ', show m - 2 + 1 = m - 1 by omega]
          ring
      rw [hpre, hcnt_hi _ le_rfl, show 2 * (β + 1 + ((m + b) / 2 - β - 1)) =
        2 * (β + 1) + 2 * ((m + b) / 2 - β - 1) by omega, pow_add]
      have htel := sum_telescoping_sq T ((m + b) / 2 - β - 1)
      linear_combination ((q : R) + 1) * (q : R) ^ (m - 1) * T ^ (2 * (β + 1)) * htel
    · exact Finset.sum_eq_zero fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        have hne : 2 * (β + 1 + i) ≠ m + b := by
          intro heq; apply hev; exact ⟨β + 1 + i - m, by omega⟩
        have hnev : ¬ Even (b - 1 - (m - 1)) := by
          rwa [show b - 1 - (m - 1) = b - m by omega]
        rw [ite_eq_right hne]
        simp [inertCount, show ¬ 2 * (β + 1 + i) ≤ b by omega,
          show ¬ 2 * (β + 1 + i) ≤ b - 1 by omega, hev, hnev]
  rw [htail]
  -- Now finish the 4 parity cases (m odd/even, b odd/even)
  have hmid_val : ∀ (A : R),
      ∑ i ∈ Finset.range (β - u), T ^ (2 * (u + i)) * (1 - T) * A =
        T ^ (2 * u) * A * ∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j := fun A ↦ by
    rw [← sum_pair_alt T (β - u), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, pow_add]; ring
  rcases Nat.even_or_odd m with ⟨m0, hm_eq⟩ | ⟨m0, hm_eq⟩
  · -- m = 2 * m0 (even, m0 ≥ 1 since m ≥ 1)
    have hu_eq : u = m0 := by omega
    have hm_sub : m - 1 = 2 * m0 - 1 := by omega
    have hpow_q : (q : R) ^ m = (q : R) * (q : R) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hpow_T : T ^ m = T ^ (m - 1) * T := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hpow_q2 : (q : R) * (q : R) ^ (m - 2) = (q : R) ^ (m - 1) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hpart1' : (1 - T) * ∑ k ∈ Finset.range (2 * u), ((q : R) * T) ^ k =
        (1 - T) * (∑ k ∈ Finset.range (m - 1), ((q : R) * T) ^ k) +
          (1 - T) * ((q : R) * T) ^ (m - 1) := by
      rw [show 2 * u = (m - 1) + 1 by omega, Finset.sum_range_succ, mul_add]
    have hmid : ∑ i ∈ Finset.range (β - u), T ^ (2 * (u + i)) *
        (if 2 * (u + i) = m + b then (inertCount q m b (u + i) : R)
         else (1 - T) * ((inertCount q m b (u + i) : R) +
           (q : R) * T * (inertCount q (m - 1) (b - 1) (u + i) : R))) =
        T ^ (2 * u) * ((q : R) ^ (m - 1) * ((q : R) + T)) *
          ∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j := by
      rw [← hmid_val]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        rw [ite_eq_right (by omega)]
        simp only [inertCount, show 2 * (u + i) ≤ b by omega, show 2 * (u + i) ≤ b - 1 by omega,
          ↓reduceIte, show min (u + i) (m / 2) = m0 by omega,
          show min (u + i) ((m - 1) / 2) = m0 - 1 by omega,
          show 2 * m0 = m by omega, show 2 * (m0 - 1) = m - 2 by omega, Nat.cast_pow]
        rw [show (q : R) * T * (q : R) ^ (m - 2) = ((q : R) * (q : R) ^ (m - 2)) * T by ring,
          hpow_q2, hpow_q]
        ring
    rw [hpart1', hmid]
    rcases Nat.even_or_odd b with ⟨b0, hb_eq⟩ | ⟨b0, hb_eq⟩
    · -- m = 2*m0 even, b = 2*b0 even
      have hβ_eq : β = b0 := by omega
      have hev : Even (b - m) := ⟨b0 - m0, by omega⟩
      rw [ite_eq_left hev, ite_eq_right (by omega : 2 * β ≠ m + b)]
      have hc1 : (inertCount q m b β : R) = (q : R) ^ m := by
        unfold inertCount
        rw [ite_eq_left (by omega), show min β (m / 2) = m0 by omega, show 2 * m0 = m by omega]
        push_cast; rfl
      have hc2 : (inertCount q (m - 1) (b - 1) β : R) = ((q : R) + 1) * (q : R) ^ (m - 2) := by
        unfold inertCount
        rw [ite_eq_right (by omega),
          ite_eq_left ⟨by rwa [show b - 1 - (m - 1) = b - m by omega], by omega⟩,
          show m - 1 - 1 = m - 2 by omega]
        push_cast; rfl
      rw [hc1, hc2]
      have hG1 : ∑ j ∈ Finset.range (b - m + 3), (-T) ^ j =
          1 - T + T ^ 2 * (∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j) +
            T ^ (2 * (β - u) + 2) := by
        rw [show b - m + 3 = (2 * (β - u) + 2) + 1 by omega, Finset.sum_range_succ,
          show 2 * (β - u) + 2 = 2 + 2 * (β - u) by omega, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, pow_one]
        have h2 : ∑ x ∈ Finset.range (2 * (β - u)), (-T) ^ (2 + x) =
            T ^ 2 * ∑ x ∈ Finset.range (2 * (β - u)), (-T) ^ x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
            rw [pow_add, neg_sq]
        have h3 : (-T) ^ (2 + 2 * (β - u)) = T ^ (2 * (β - u) + 2) := by
          rw [show 2 + 2 * (β - u) = 2 * (β - u + 1) by omega, neg_pow T,
            Even.neg_one_pow (even_two_mul _), one_mul, show 2 * (β - u + 1) =
              2 * (β - u) + 2 by omega]
        rw [h2, h3]; ring
      have hG2 : ∑ j ∈ Finset.range (b - m + 1), (-T) ^ j =
          (∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j) + T ^ (2 * (β - u)) := by
        rw [show b - m + 1 = 2 * (β - u) + 1 by omega, Finset.sum_range_succ, neg_pow T,
          Even.neg_one_pow (even_two_mul _), one_mul]
      rw [hG1, hG2, mul_pow, mul_pow, hpow_q, hpow_T,
        show (q : R) * T * (((q : R) + 1) * (q : R) ^ (m - 2)) =
          ((q : R) + 1) * ((q : R) * (q : R) ^ (m - 2)) * T by ring,
        hpow_q2,
        show 2 * u = (m - 1) + 1 by omega, show 2 * β = (m - 1) + (2 * (β - u) + 1) by omega,
        show 2 * (β + 1) = (m - 1) + (2 * (β - u) + 3) by omega]
      simp only [pow_add, pow_one]; ring
    · -- m = 2*m0 even, b = 2*b0 + 1 odd
      have hβ_eq : β = b0 := by omega
      have hnev : ¬ Even (b - m) := by rintro ⟨k, hk⟩; omega
      rw [ite_eq_right hnev, add_zero, ite_eq_right (by omega : 2 * β ≠ m + b)]
      simp only [inertCount, show 2 * β ≤ b by omega, show 2 * β ≤ b - 1 by omega, ↓reduceIte,
        show min β (m / 2) = m0 by omega, show min β ((m - 1) / 2) = m0 - 1 by omega,
        show 2 * m0 = m by omega, show 2 * (m0 - 1) = m - 2 by omega, Nat.cast_pow]
      have hG1 : ∑ j ∈ Finset.range (b - m + 3), (-T) ^ j =
          1 - T + T ^ 2 * (∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j) +
            T ^ (2 * (β - u) + 2) * (1 - T) := by
        rw [show b - m + 3 = (2 * (β - u) + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ,
          show 2 * (β - u) + 2 = 2 + 2 * (β - u) by omega, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, pow_one]
        have h2 : ∑ x ∈ Finset.range (2 * (β - u)), (-T) ^ (2 + x) =
            T ^ 2 * ∑ x ∈ Finset.range (2 * (β - u)), (-T) ^ x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_add, neg_sq]
        have h3 : (-T) ^ (2 + 2 * (β - u)) = T ^ (2 * (β - u) + 2) := by
          rw [show 2 + 2 * (β - u) = 2 * (β - u + 1) by omega, neg_pow T,
            Even.neg_one_pow (even_two_mul _), one_mul, show 2 * (β - u + 1) =
              2 * (β - u) + 2 by omega]
        rw [h2, show 2 * (β - u) + 3 = (2 + 2 * (β - u)) + 1 by omega,
          pow_succ (-T) (2 + 2 * (β - u)), h3, show 2 + 2 * (β - u) = 2 * (β - u) + 2 by omega]
        ring
      have hG2 : ∑ j ∈ Finset.range (b - m + 1), (-T) ^ j =
          (∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j) + T ^ (2 * (β - u)) * (1 - T) := by
        rw [show b - m + 1 = 2 * (β - u) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, neg_pow T,
          Even.neg_one_pow (even_two_mul _), one_mul]; ring
      rw [hG1, hG2, mul_pow, mul_pow, hpow_q, hpow_T,
        show (q : R) * T * (q : R) ^ (m - 2) = ((q : R) * (q : R) ^ (m - 2)) * T by ring,
        hpow_q2,
        show 2 * u = (m - 1) + 1 by omega, show 2 * β = (m - 1) + (2 * (β - u) + 1) by omega]
      simp only [pow_add, pow_one]; ring
  · -- m = 2 * m0 + 1 (odd)
    have hu_eq : u = m0 := by omega
    have h2u : 2 * u = m - 1 := by omega
    have hpow_q : (q : R) ^ m = (q : R) * (q : R) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hpow_T : T ^ m = T ^ (m - 1) * T := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hmid : ∑ i ∈ Finset.range (β - u), T ^ (2 * (u + i)) *
        (if 2 * (u + i) = m + b then (inertCount q m b (u + i) : R)
         else (1 - T) * ((inertCount q m b (u + i) : R) +
           (q : R) * T * (inertCount q (m - 1) (b - 1) (u + i) : R))) =
        T ^ (2 * u) * ((q : R) ^ (m - 1) * (1 + (q : R) * T)) *
          ∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j := by
      rw [← hmid_val]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_range.mp hi
        rw [ite_eq_right (by omega)]
        simp only [inertCount, show 2 * (u + i) ≤ b by omega, show 2 * (u + i) ≤ b - 1 by omega,
          ↓reduceIte, show min (u + i) (m / 2) = m0 by omega,
          show min (u + i) ((m - 1) / 2) = m0 by omega,
          show 2 * m0 = m - 1 by omega, Nat.cast_pow]
        ring
    rw [h2u, hmid]
    rcases Nat.even_or_odd b with ⟨b0, hb_eq⟩ | ⟨b0, hb_eq⟩
    · -- m = 2*m0 + 1 odd, b = 2*b0 even
      have hβ_eq : β = b0 := by omega
      have hnev : ¬ Even (b - m) := by rintro ⟨k, hk⟩; omega
      have hnev' : ¬ Even (b - 1 - (m - 1)) := by rwa [show b - 1 - (m - 1) = b - m by omega]
      rw [ite_eq_right hnev, add_zero, ite_eq_right (by omega : 2 * β ≠ m + b)]
      simp only [inertCount, show 2 * β ≤ b by omega, show ¬ 2 * β ≤ b - 1 by omega, hnev',
        false_and, ↓reduceIte, show min β (m / 2) = m0 by omega, show 2 * m0 = m - 1 by omega,
        Nat.cast_pow, Nat.cast_zero, mul_zero, add_zero]
      have hG1 : ∑ j ∈ Finset.range (b - m + 3), (-T) ^ j =
          (∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j) + T ^ (2 * (β - u)) * (1 - T) := by
        rw [show b - m + 3 = 2 * (β - u) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, pow_succ, neg_pow T, Even.neg_one_pow (even_two_mul _), one_mul]
        ring
      have hG2 : ∑ j ∈ Finset.range (b - m + 1), (-T) ^ j =
          ∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j := by
        rw [show b - m + 1 = 2 * (β - u) by omega]
      rw [hG1, hG2, mul_pow, mul_pow, hpow_q, hpow_T, h2u,
        show 2 * β = (m - 1) + 2 * (β - u) by omega]
      simp only [pow_add]; ring
    · -- m = 2*m0 + 1 odd, b = 2*b0 + 1 odd
      have hβ_eq : β = b0 := by omega
      have hev : Even (b - m) := ⟨b0 - m0, by omega⟩
      rw [ite_eq_left hev, ite_eq_right (by omega : 2 * β ≠ m + b)]
      simp only [inertCount, show 2 * β ≤ b by omega, show 2 * β ≤ b - 1 by omega, ↓reduceIte,
        show min β (m / 2) = m0 by omega, show min β ((m - 1) / 2) = m0 by omega,
        show 2 * m0 = m - 1 by omega, Nat.cast_pow]
      have hG1 : ∑ j ∈ Finset.range (b - m + 3), (-T) ^ j =
          (∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j) + T ^ (2 * (β - u)) * (1 - T) +
            T ^ (2 * (β - u) + 2) := by
        rw [show b - m + 3 = 2 * (β - u) + 1 + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ,
          show 2 * (β - u) + 1 + 1 = 2 * (β - u + 1) by omega,
          pow_succ (-T) (2 * (β - u)), neg_pow T (2 * (β - u)), neg_pow T (2 * (β - u + 1)),
          Even.neg_one_pow (even_two_mul _), Even.neg_one_pow (even_two_mul _), one_mul, one_mul,
          show 2 * (β - u + 1) = 2 * (β - u) + 2 by omega]
        ring
      have hG2 : ∑ j ∈ Finset.range (b - m + 1), (-T) ^ j =
          (∑ j ∈ Finset.range (2 * (β - u)), (-T) ^ j) + T ^ (2 * (β - u)) := by
        rw [show b - m + 1 = 2 * (β - u) + 1 by omega, Finset.sum_range_succ, neg_pow T,
          Even.neg_one_pow (even_two_mul _), one_mul]
      rw [hG1, hG2, mul_pow, mul_pow, hpow_q, hpow_T, h2u,
        show 2 * β = (m - 1) + 2 * (β - u) by omega,
        show 2 * (β + 1) = (m - 1) + (2 * (β - u) + 2) by omega]
      simp only [pow_add]; ring

private theorem inert_poly_sum {R : Type*} [CommRing R] (q : ℕ) (T : R) :
    ∀ a b : ℕ, a ≤ b →
      ∑ c ∈ Finset.range (a / 2 + 1), T ^ (2 * c) * inertC q T (a - 2 * c) b =
        ∑ k ∈ Finset.range (a + 1), ((q : R) * T) ^ k *
          ∑ j ∈ Finset.range (a + b - 2 * k + 1), (-T) ^ j := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    match a with
    | 0 => simp [inertC_zero]
    | 1 =>
      rw [show 1 / 2 + 1 = 1 by decide, Finset.sum_range_one, mul_zero, pow_zero, one_mul,
        Nat.sub_zero, inertC_pos q T le_rfl hab, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
        mul_zero, zero_add, pow_zero, one_mul, pow_one,
        Finset.sum_range_succ
          (fun k ↦ ((q : R) * T) ^ k * ∑ j ∈ Finset.range (1 + b - 2 * k + 1), (-T) ^ j) 1,
        Finset.sum_range_one]
      simp [show 1 + b + 1 = b - 1 + 3 by omega, show 1 + b - 2 + 1 = b - 1 + 1 by omega]
    | m + 2 =>
      rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ']
      have hshift : ∑ c ∈ Finset.range (m / 2 + 1),
            T ^ (2 * (c + 1)) * inertC q T (m + 2 - 2 * (c + 1)) b =
          T ^ 2 * ∑ c ∈ Finset.range (m / 2 + 1), T ^ (2 * c) * inertC q T (m - 2 * c) b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by
          rw [show 2 * (c + 1) = 2 + 2 * c by omega, pow_add,
            show m + 2 - (2 + 2 * c) = m - 2 * c by omega]; ring
      rw [hshift, ih m (by omega) b (by omega), mul_zero, pow_zero, one_mul, Nat.sub_zero,
        inertC_pos q T (by omega) hab, show m + 2 - 1 = m + 1 by omega,
        show b - (m + 2) + 3 = b - m + 1 by omega,
        Finset.sum_range_succ
          (fun k ↦ ((q : R) * T) ^ k * ∑ j ∈ Finset.range (m + 2 + b - 2 * k + 1), (-T) ^ j)
          (m + 2),
        Finset.sum_range_succ
          (fun k ↦ ((q : R) * T) ^ k * ∑ j ∈ Finset.range (m + 2 + b - 2 * k + 1), (-T) ^ j)
          (m + 1),
        show m + 2 + b - 2 * (m + 2) + 1 = b - (m + 2) + 1 by omega,
        show m + 2 + b - 2 * (m + 1) + 1 = b - m + 1 by omega]
      have hdiff : ∑ k ∈ Finset.range (m + 1), ((q : R) * T) ^ k *
            (∑ j ∈ Finset.range (m + 2 + b - 2 * k + 1), (-T) ^ j) -
          T ^ 2 * ∑ k ∈ Finset.range (m + 1), ((q : R) * T) ^ k *
            (∑ j ∈ Finset.range (m + b - 2 * k + 1), (-T) ^ j) =
          (1 - T) * ∑ k ∈ Finset.range (m + 1), ((q : R) * T) ^ k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hG : (∑ j ∈ Finset.range (m + 2 + b - 2 * k + 1), (-T) ^ j) -
              T ^ 2 * (∑ j ∈ Finset.range (m + b - 2 * k + 1), (-T) ^ j) = 1 - T := by
            rw [show m + 2 + b - 2 * k + 1 = 2 + (m + b - 2 * k + 1) by omega,
              Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one, Finset.mul_sum]
            simp only [pow_zero, pow_one]
            have heq : ∑ x ∈ Finset.range (m + b - 2 * k + 1), (-T) ^ (2 + x) =
                ∑ x ∈ Finset.range (m + b - 2 * k + 1), T ^ 2 * (-T) ^ x :=
              Finset.sum_congr rfl fun x _ ↦ by rw [pow_add, neg_sq]
            rw [heq]; ring
          linear_combination ((q : R) * T) ^ k * hG
      linear_combination -hdiff

/-- Exact closed form of `siegelPoly U B` for rank `n = 2` on `diag(ϖ^a, ϖ^b)` (`a ≤ b`)
in the inert case (`U.quadSign = -1`). -/
theorem siegelPoly_two_diag_pow_inert (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) {a b : ℕ} (hab : a ≤ b) :
    siegelPoly U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]) =
      siegelPolyTwo (-1) U.resCard a b := by
  classical
  let _ : IsDomain O_E := U.inert_isDomain hinert
  let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
  have hπ : Irreducible (algebraMap O O_E U.ϖ) := U.inert_irr hinert
  let π := algebraMap O O_E U.ϖ
  let B := Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]
  have hB := diag2_isHermitian U (U.ϖ ^ a) (U.ϖ ^ b)
  have hvalB := diag2_hermDetVal U a b
  have hdetB := diag2_hermDetInt_ne U a b
  let Idx := Σ c : Fin (a / 2 + 1), Σ d : Fin ((a + b) / 2 - c.1 + 1),
    { y : QuotOE U d.1 // ∀ x, QuotOE.mk U d.1 x = y → inertFactorCond U (a - 2 * c.1) b d.1 x }
  let liftX : ∀ (d : ℕ), QuotOE U d → O_E := fun _ y ↦ (Ideal.Quotient.mk_surjective y).choose
  have hliftX : ∀ (d : ℕ) (y : QuotOE U d), QuotOE.mk U d (liftX d y) = y :=
    fun _ y ↦ (Ideal.Quotient.mk_surjective y).choose_spec
  let Gmat : Idx → Matrix (Fin 2) (Fin 2) O_E := fun p ↦ hnf2 π p.1.1 p.2.1.1 (liftX _ p.2.2.1)
  have hB'ex : ∀ p : Idx, ∃ B' : Matrix (Fin 2) (Fin 2) O_E,
      B'.IsHermitian ∧ (Gmat p)ᴴ * B' * Gmat p = B := fun p ↦
    (inert_hnf2_factor_iff U hab _).mpr ⟨by omega, p.2.2.2 _ (hliftX _ _)⟩
  let toDiv : Idx → DivisorSublattice U B := fun p ↦
    ⟨LinearMap.range ((Gmat p).map (QuotOE.mk U (hermDetVal U B + 1)))ᵀ.mulVecLin,
      by
        rcases hB'ex p with ⟨B', hB', hfac⟩
        exact (isDivisorSublattice_iff U B _).mpr ⟨Gmat p, B', hB', hfac, rfl⟩⟩
  have hbij : Function.Bijective toDiv := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun M ↦ ?_⟩
    · rcases hB'ex p₁ with ⟨B₁', hB₁', hfac₁⟩; rcases hB'ex p₂ with ⟨B₂', hB₂', hfac₂⟩
      obtain ⟨u, hu, _⟩ := divisorSublattice_coset_unique U hB hdetB hB₁' hfac₁ hB₂' hfac₂
        (congrArg Subtype.val heq)
      obtain ⟨hc, hd, hdiv⟩ := (gl_mul_hnf2_eq_iff hπ).mp ⟨u, hu.symm⟩
      rcases p₁ with ⟨⟨c₁, hc₁⟩, ⟨d₁, hd₁⟩, ⟨y₁, hy₁⟩⟩
      rcases p₂ with ⟨⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩, ⟨y₂, hy₂⟩⟩
      dsimp only at hc hd hdiv; subst hc; subst hd
      have hy_eq : y₁ = y₂ := by
        rw [← hliftX d₁ y₁, ← hliftX d₁ y₂]
        exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
          (by simpa [π, map_pow] using hdiv))).symm
      subst hy_eq; rfl
    · obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M
      set G := divisorSublatticeMat M
      have hdetG : G.det ≠ 0 := fun h0 ↦ hdetB (by
        rw [hermDetInt_mul_factor U hB hB₀ hG₀, h0, quadNormInt_zero, zero_mul])
      obtain ⟨u, c, d, x, hu⟩ := exists_gl_mul_hnf2 hπ hdetG
      let B₁' := (u.inv)ᴴ * divisorSublatticeHerm M * u.inv
      have hB₁' : B₁'.IsHermitian := by
        change ((u.inv)ᴴ * divisorSublatticeHerm M * u.inv)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hB₀.eq, ← Matrix.mul_assoc]
      have hfac₁ : (hnf2 π c d x)ᴴ * B₁' * hnf2 π c d x = B := by
        rw [← hu, Matrix.conjTranspose_mul]
        calc Gᴴ * u.valᴴ * (u.invᴴ * divisorSublatticeHerm M * u.inv) * (u.val * G)
              = Gᴴ * ((u.valᴴ * u.invᴴ) * divisorSublatticeHerm M * (u.inv * u.val)) * G := by
                simp only [Matrix.mul_assoc]
          _ = Gᴴ * divisorSublatticeHerm M * G := by
                rw [← Matrix.conjTranspose_mul, u.inv_val, Matrix.conjTranspose_one, one_mul,
                  Matrix.mul_one]
          _ = B := hG₀
      obtain ⟨h2c, hcond⟩ := (inert_hnf2_factor_iff U hab x).mp ⟨B₁', hB₁', hfac₁⟩
      have hcd : 2 * (c + d) ≤ a + b := by
        have hle := divisorExp_le_hermDetVal U M hB hdetB
        rw [divisorExp_eq U M hB hdetB hB₁' hfac₁ (by
          rw [hM₀, ← hu]; exact (range_mul_gl_eq U u G).symm), hvalB, hnf2_det,
          ← pow_add, map_pow, U.quadNormInt_algebraMap, ← pow_mul,
          valO_pow, valO_varpi, mul_one] at hle
        exact hle
      let p : Idx := ⟨⟨c, by omega⟩, ⟨d, by dsimp only; omega⟩,
        ⟨QuotOE.mk U d x, fun x' hx' ↦ (inertFactorCond_mod U hx').mpr hcond⟩⟩
      refine ⟨p, Subtype.ext ?_⟩
      change LinearMap.range ((Gmat p).map _)ᵀ.mulVecLin = M.1
      rw [hM₀, ← range_mul_gl_eq U u G, hu]
      have hdiv : π ^ d ∣ x - liftX d (QuotOE.mk U d x) := by
        have hq := (hliftX d (QuotOE.mk U d x)).symm
        simpa [π, map_pow] using Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
      obtain ⟨w, hw⟩ := (gl_mul_hnf2_eq_iff hπ).mpr ⟨rfl, rfl, hdiv⟩
      rw [← hw]; exact (range_mul_gl_eq U w _).symm
  let _ : Finite (DivisorSublattice U B) := finite_divisorSublattice U B
  let _ : Fintype (DivisorSublattice U B) := Fintype.ofFinite (DivisorSublattice U B)
  let _ : ∀ (c : Fin (a / 2 + 1)) (d : ℕ),
      Fintype { y : QuotOE U d //
        ∀ x, QuotOE.mk U d x = y → inertFactorCond U (a - 2 * c.1) b d x } :=
    fun _ _ ↦ Fintype.ofFinite _
  let T : Polynomial ℤ := Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X
  let fTerm : Idx → Polynomial ℤ := fun p ↦
    T ^ (2 * (p.1.1 + p.2.1.1)) *
      if 2 * (p.1.1 + p.2.1.1) = a + b then 1
      else if 2 * p.1.1 < a ∧
          inertFactorCond U (a - 2 * p.1.1 - 1) (b - 1) p.2.1.1 (liftX _ p.2.2.1) then
        (1 - T) * (1 + Polynomial.C (U.resCard : ℤ) * T)
      else 1 - T
  have hterm : ∀ p : Idx, fTerm p =
      (Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X) ^ divisorExp U B (toDiv p) *
        ∏ j ∈ Finset.Ico 2 (2 * 2 - divisorResRank U B (toDiv p)),
          (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X) := fun p ↦ by
    rcases hB'ex p with ⟨B', hB', hfac⟩
    have hdetB' : B'.det ≠ 0 := fun h0 ↦ hdetB (by
      rw [hermDetInt_mul_factor U hB hB' hfac, (hermDetInt_eq_zero_iff U hB').mpr h0, mul_zero])
    have hexp : divisorExp U B (toDiv p) = 2 * (p.1.1 + p.2.1.1) := by
      rw [divisorExp_eq U (toDiv p) hB hdetB hB' hfac rfl, hnf2_det, ← pow_add, map_pow,
        U.quadNormInt_algebraMap, ← pow_mul, valO_pow, valO_varpi, mul_one]
    have hrank_eq : divisorResRank U B (toDiv p) = denomExpQuot U (B'.map (QuotOE.mk U 1)) :=
      divisorResRank_eq U (toDiv p) hB hdetB hB' hfac rfl
    obtain ⟨hle, h2, _⟩ := denomExpQuot_two_cases U hB' hdetB'
    rw [hexp, hrank_eq, eulerFactor_two U _ hle]
    have hvalB' : hermDetVal U B' = a + b - 2 * (p.1.1 + p.2.1.1) := by
      have h1 := hermDetVal_eq_divisorExp_add U (toDiv p) hB hdetB
      have h3 : hermDetVal U (divisorSublatticeHerm (toDiv p)) = hermDetVal U B' := by
        obtain ⟨u, _, hBu⟩ := divisorSublattice_coset_unique U hB hdetB
          (divisorSublattice_witness_spec (toDiv p)).1
          (divisorSublattice_witness_spec (toDiv p)).2.1
          hB' hfac (divisorSublattice_witness_spec (toDiv p)).2.2.symm
        rw [hBu, hermDetVal_conj_gl U u hB']
      rw [hvalB, h3, hexp] at h1; omega
    have h2iff : denomExpQuot U (B'.map (QuotOE.mk U 1)) = 2 ↔ 2 * (p.1.1 + p.2.1.1) = a + b := by
      rw [h2, hvalB']; have := p.2.1.2; omega
    have h0iff := inert_hnf2_resRank_zero_iff U hab (by omega : 2 * p.1.1 ≤ a) hB' hfac
    dsimp only [fTerm, T]
    by_cases htop : 2 * (p.1.1 + p.2.1.1) = a + b
    · rw [ite_eq_left htop, ite_eq_left (h2iff.mpr htop)]
    · rw [ite_eq_right htop, ite_eq_right (mt h2iff.mp htop)]
      by_cases h0 : 2 * p.1.1 < a ∧
          inertFactorCond U (a - 2 * p.1.1 - 1) (b - 1) p.2.1.1 (liftX _ p.2.2.1)
      · have hr0 : denomExpQuot U (B'.map (QuotOE.mk U 1)) = 0 := h0iff.mpr h0
        rw [ite_eq_left h0, ite_eq_right (by omega : denomExpQuot U (B'.map (QuotOE.mk U 1)) ≠ 1),
          hinert]
        simp only [map_mul, map_neg, neg_one_mul, pow_succ]
        ring
      · have hr1 : denomExpQuot U (B'.map (QuotOE.mk U 1)) = 1 := by
          have := mt h0iff.mp h0; have := mt h2iff.mp htop; omega
        rw [ite_eq_right h0, ite_eq_left hr1]
  rw [siegelPoly_eq_sum U B, ← Fintype.sum_equiv (Equiv.ofBijective toDiv hbij) _ _ hterm,
    Fintype.sum_sigma]
  have hinner : ∀ c : Fin (a / 2 + 1),
      ∑ p : Σ d : Fin ((a + b) / 2 - c.1 + 1),
          { y : QuotOE U d.1 // ∀ x, QuotOE.mk U d.1 x = y →
            inertFactorCond U (a - 2 * c.1) b d.1 x },
        fTerm ⟨c, p⟩ = T ^ (2 * c.1) * inertC U.resCard T (a - 2 * c.1) b := fun c ↦ by
    rw [Fintype.sum_sigma, inertC, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun d ↦ ∑ y : { y : QuotOE U d //
        ∀ x, QuotOE.mk U d x = y → inertFactorCond U (a - 2 * c.1) b d x },
        T ^ (2 * (c.1 + d)) *
          if 2 * (c.1 + d) = a + b then 1
          else if 2 * c.1 < a ∧
              inertFactorCond U (a - 2 * c.1 - 1) (b - 1) d (liftX d y.1) then
            (1 - T) * (1 + Polynomial.C (U.resCard : ℤ) * T)
          else 1 - T),
      show (a + b) / 2 - c.1 + 1 = (a - 2 * c.1 + b) / 2 + 1 by omega]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpow : T ^ (2 * (c.1 + d)) = T ^ (2 * c.1) * T ^ (2 * d) := by rw [mul_add, pow_add]
    have htop_iff : (2 * (c.1 + d) = a + b) ↔ (2 * d = a - 2 * c.1 + b) := by omega
    by_cases htop : 2 * d = a - 2 * c.1 + b
    · simp only [htop, htop_iff.mpr htop, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [card_inert_valid_x U hinert (by omega) d,
        show a + b = 2 * c.1 + (a - 2 * c.1 + b) by omega, pow_add]; ring
    · simp only [htop, htop_iff.not.mpr htop, ↓reduceIte]
      have hsplit_sum :
          ∑ y : { y : QuotOE U d //
              ∀ x, QuotOE.mk U d x = y → inertFactorCond U (a - 2 * c.1) b d x },
            T ^ (2 * (c.1 + d)) *
              (if 2 * c.1 < a ∧
                  inertFactorCond U (a - 2 * c.1 - 1) (b - 1) d (liftX d y.1) then
                (1 - T) * (1 + Polynomial.C (U.resCard : ℤ) * T)
               else 1 - T) =
          T ^ (2 * (c.1 + d)) * (1 - T) *
            ((inertCount U.resCard (a - 2 * c.1) b d : Polynomial ℤ) +
              (U.resCard : Polynomial ℤ) * T *
                if a - 2 * c.1 = 0 then 0
                else (inertCount U.resCard (a - 2 * c.1 - 1) (b - 1) d : Polynomial ℤ)) := by
        have hrew : ∀ y : { y : QuotOE U d //
              ∀ x, QuotOE.mk U d x = y → inertFactorCond U (a - 2 * c.1) b d x },
            T ^ (2 * (c.1 + d)) *
              (if 2 * c.1 < a ∧
                  inertFactorCond U (a - 2 * c.1 - 1) (b - 1) d (liftX d y.1) then
                (1 - T) * (1 + Polynomial.C (U.resCard : ℤ) * T)
               else 1 - T) =
            T ^ (2 * (c.1 + d)) * (1 - T) +
              if 2 * c.1 < a ∧
                  inertFactorCond U (a - 2 * c.1 - 1) (b - 1) d (liftX d y.1) then
                T ^ (2 * (c.1 + d)) * (1 - T) * ((U.resCard : Polynomial ℤ) * T)
              else 0 := fun y ↦ by
          split_ifs
          · rw [map_natCast]; ring
          · ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card,
          card_inert_valid_x U hinert (by omega : a - 2 * c.1 ≤ b) d, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        by_cases hm0 : a - 2 * c.1 = 0
        · have hnotlt : ¬ 2 * c.1 < a := by omega
          simp [hm0, hnotlt]; ring
        · have hlt : 2 * c.1 < a := by omega
          rw [ite_eq_right hm0]
          have hcard0 : (Finset.univ.filter fun y : { y : QuotOE U d //
                ∀ x, QuotOE.mk U d x = y → inertFactorCond U (a - 2 * c.1) b d x } ↦
                2 * c.1 < a ∧
                  inertFactorCond U (a - 2 * c.1 - 1) (b - 1) d (liftX d y.1)).card =
              inertCount U.resCard (a - 2 * c.1 - 1) (b - 1) d := by
            rw [← card_inert_valid_x U hinert (by omega : a - 2 * c.1 - 1 ≤ b - 1) d]
            let e0 : { y : { y : QuotOE U d //
                  ∀ x, QuotOE.mk U d x = y → inertFactorCond U (a - 2 * c.1) b d x } //
                  2 * c.1 < a ∧
                    inertFactorCond U (a - 2 * c.1 - 1) (b - 1) d (liftX d y.1) } ≃
                { y : QuotOE U d //
                  ∀ x, QuotOE.mk U d x = y → inertFactorCond U (a - 2 * c.1 - 1) (b - 1) d x } :=
              { toFun := fun ⟨⟨y, _⟩, ⟨_, h⟩⟩ ↦ ⟨y, fun x hx ↦
                  (inertFactorCond_mod U (hx.trans (hliftX d y).symm)).mpr h⟩
                invFun := fun ⟨y, hy⟩ ↦
                  ⟨⟨y, fun x hx ↦ by
                    rcases hy x hx with ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
                    refine ⟨⟨algebraMap O O_E U.ϖ * w1, ?_⟩, ⟨U.ϖ * w2, ?_⟩⟩
                    · calc algebraMap O O_E (U.ϖ ^ (a - 2 * c.1)) * x
                            = algebraMap O O_E U.ϖ *
                                (algebraMap O O_E (U.ϖ ^ (a - 2 * c.1 - 1)) * x) := by
                              rw [← mul_assoc, ← map_mul, ← pow_succ',
                                Nat.sub_add_cancel (by omega)]
                        _ = algebraMap O O_E (U.ϖ ^ d) * (algebraMap O O_E U.ϖ * w1) := by
                              rw [hw1]; ring
                    · calc U.ϖ ^ b + U.ϖ ^ (a - 2 * c.1) * U.quadNormInt x
                            = U.ϖ * (U.ϖ ^ (b - 1) +
                              U.ϖ ^ (a - 2 * c.1 - 1) * U.quadNormInt x) := by
                              rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega), ← mul_assoc,
                                ← pow_succ', Nat.sub_add_cancel (by omega)]
                        _ = U.ϖ ^ (2 * d) * (U.ϖ * w2) := by rw [hw2]; ring⟩,
                   ⟨hlt, hy _ (hliftX d y)⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [← Nat.card_congr e0, Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcard0]; ring
      rw [hsplit_sum, hpow]; ring
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ T ^ (2 * c) * inertC U.resCard T (a - 2 * c) b),
    inert_poly_sum U.resCard T a b hab, siegelPolyTwo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (U.resCard : Polynomial ℤ) * T = Polynomial.C ((U.resCard : ℤ) ^ 3) * Polynomial.X := by
    simp [T, pow_succ]; ring
  have h2 : -T = Polynomial.C ((-1 : ℤ) * (U.resCard : ℤ) ^ 2) * Polynomial.X := by
    simp [T]
  rw [h1, h2]

end InertRankTwo

end UnitarySiegel
