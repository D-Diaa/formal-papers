module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.BinaryNormCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Split Rank-Two Local Hermitian Siegel Polynomials

This module establishes the exact closed form of the canonical Shimura--Ikeda local Hermitian
Siegel polynomial `UnitarySiegel.siegelPoly` for rank-two diagonal matrices
$\mathrm{diag}(\varpi^a, \varpi^b)$ ($a \le b$) in the split case (`U.quadSign = 1`) over an
unramified quadratic étale algebra $E/F$ (all residue characteristics).

## Main Results

* `UnitarySiegel.siegelPoly_two_diag_pow_split`: In the split case (`U.quadSign = 1`), for every
  $a \le b$, the local Hermitian Siegel polynomial of $\mathrm{diag}(\varpi^a, \varpi^b)$ equals
  `UnitarySiegel.siegelPolyTwo 1 U.resCard a b`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

section SplitPairHelpers

variable {O O_E : Type*} [CommRing O] [CommRing O_E] [StarRing O_E] [Algebra O O_E]

private def splitFstHom (eO : O_E ≃⋆ₐ[O] SwapProd O) : O_E →+* O :=
  ⟨⟨⟨fun x ↦ (eO x).fst, by simp⟩, fun _ _ ↦ by simp⟩, by simp, fun _ _ ↦ by simp⟩

private def splitSndHom (eO : O_E ≃⋆ₐ[O] SwapProd O) : O_E →+* O :=
  ⟨⟨⟨fun x ↦ (eO x).snd, by simp⟩, fun _ _ ↦ by simp⟩, by simp, fun _ _ ↦ by simp⟩

private theorem split_ext (eO : O_E ≃⋆ₐ[O] SwapProd O) {x y : O_E}
    (h1 : splitFstHom eO x = splitFstHom eO y) (h2 : splitSndHom eO x = splitSndHom eO y) :
    x = y := eO.injective (SwapProd.ext h1 h2)

private theorem splitFstHom_symm (eO : O_E ≃⋆ₐ[O] SwapProd O) (p : SwapProd O) :
    splitFstHom eO (eO.symm p) = p.fst := congrArg SwapProd.fst (eO.apply_symm_apply p)

private theorem splitSndHom_symm (eO : O_E ≃⋆ₐ[O] SwapProd O) (p : SwapProd O) :
    splitSndHom eO (eO.symm p) = p.snd := congrArg SwapProd.snd (eO.apply_symm_apply p)

private theorem splitFstHom_alg (eO : O_E ≃⋆ₐ[O] SwapProd O) (x : O) :
    splitFstHom eO (algebraMap O O_E x) = x := by
  simpa [splitFstHom] using congrArg SwapProd.fst (AlgHomClass.commutes eO x)

private theorem splitSndHom_alg (eO : O_E ≃⋆ₐ[O] SwapProd O) (x : O) :
    splitSndHom eO (algebraMap O O_E x) = x := by
  simpa [splitSndHom] using congrArg SwapProd.snd (AlgHomClass.commutes eO x)

private def splitPairMat (eO : O_E ≃⋆ₐ[O] SwapProd O) (M₁ M₂ : Matrix (Fin 2) (Fin 2) O) :
    Matrix (Fin 2) (Fin 2) O_E := Matrix.of fun i j ↦ eO.symm ⟨M₁ i j, M₂ i j⟩

private theorem splitPairMat_map_fst (eO : O_E ≃⋆ₐ[O] SwapProd O)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) O) : (splitPairMat eO M₁ M₂).map (splitFstHom eO) = M₁ :=
  Matrix.ext fun i j ↦ splitFstHom_symm eO ⟨M₁ i j, M₂ i j⟩

private theorem splitPairMat_map_snd (eO : O_E ≃⋆ₐ[O] SwapProd O)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) O) : (splitPairMat eO M₁ M₂).map (splitSndHom eO) = M₂ :=
  Matrix.ext fun i j ↦ splitSndHom_symm eO ⟨M₁ i j, M₂ i j⟩

private theorem splitPairMat_mul (eO : O_E ≃⋆ₐ[O] SwapProd O)
    (M₁ M₂ N₁ N₂ : Matrix (Fin 2) (Fin 2) O) :
    splitPairMat eO M₁ M₂ * splitPairMat eO N₁ N₂ = splitPairMat eO (M₁ * N₁) (M₂ * N₂) :=
  Matrix.ext fun i j ↦ split_ext eO
    (by simp [splitPairMat, Matrix.mul_apply, map_mul, splitFstHom_symm])
    (by simp [splitPairMat, Matrix.mul_apply, map_mul, splitSndHom_symm])

private theorem splitPairMat_one (eO : O_E ≃⋆ₐ[O] SwapProd O) :
    splitPairMat eO 1 1 = (1 : Matrix (Fin 2) (Fin 2) O_E) := Matrix.ext fun i j ↦ split_ext eO
  (by fin_cases i <;> fin_cases j <;> simp [splitPairMat, splitFstHom_symm])
  (by fin_cases i <;> fin_cases j <;> simp [splitPairMat, splitSndHom_symm])

private theorem splitPairMat_conjTranspose (eO : O_E ≃⋆ₐ[O] SwapProd O)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) O) : (splitPairMat eO M₁ M₂)ᴴ = splitPairMat eO M₂ᵀ M₁ᵀ :=
  Matrix.ext fun i j ↦ split_ext eO (by simp [splitPairMat, splitFstHom, map_star])
    (by simp [splitPairMat, splitSndHom, map_star])

private def splitPairGL (eO : O_E ≃⋆ₐ[O] SwapProd O) (u₁ u₂ : GL (Fin 2) O) : GL (Fin 2) O_E :=
  ⟨splitPairMat eO u₁.val u₂.val, splitPairMat eO u₁.inv u₂.inv,
    by rw [splitPairMat_mul, u₁.val_inv, u₂.val_inv, splitPairMat_one],
    by rw [splitPairMat_mul, u₁.inv_val, u₂.inv_val, splitPairMat_one]⟩

private theorem hnf2_00 (π : O) (c d : ℕ) (x : O) : hnf2 π c d x 0 0 = π ^ c := rfl

private theorem hnf2_01 (π : O) (c d : ℕ) (x : O) : hnf2 π c d x 0 1 = x := rfl

private theorem hnf2_10 (π : O) (c d : ℕ) (x : O) : hnf2 π c d x 1 0 = 0 := rfl

private theorem hnf2_11 (π : O) (c d : ℕ) (x : O) : hnf2 π c d x 1 1 = π ^ d := rfl

end SplitPairHelpers

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-! ### Split Rank-Two Local Hermitian Siegel Polynomial -/

section SplitRankTwo

private def splitFactorCond (U : UnramifiedQuadEtale O F O_E E) (m b d₁ d₂ : ℕ) (x₁ x₂ : O) :
    Prop :=
  U.ϖ ^ d₁ ∣ U.ϖ ^ m * x₁ ∧ U.ϖ ^ d₂ ∣ U.ϖ ^ m * x₂ ∧
    U.ϖ ^ (d₁ + d₂) ∣ U.ϖ ^ b + U.ϖ ^ m * x₁ * x₂

private abbrev ValidPair (U : UnramifiedQuadEtale O F O_E E) (m b d₁ d₂ : ℕ) :=
  { p : QuotO U d₁ × QuotO U d₂ // ∀ x₁ x₂ : O, QuotO.mk U d₁ x₁ = p.1 →
    QuotO.mk U d₂ x₂ = p.2 → splitFactorCond U m b d₁ d₂ x₁ x₂ }

private theorem splitFactorCond_mod (U : UnramifiedQuadEtale O F O_E E) {m b d₁ d₂ : ℕ}
    {x₁ y₁ x₂ y₂ : O} (h₁ : QuotO.mk U d₁ x₁ = QuotO.mk U d₁ y₁)
    (h₂ : QuotO.mk U d₂ x₂ = QuotO.mk U d₂ y₂) :
    splitFactorCond U m b d₁ d₂ x₁ x₂ ↔ splitFactorCond U m b d₁ d₂ y₁ y₂ := by
  suffices ∀ a₁ b₁ a₂ b₂ : O, QuotO.mk U d₁ a₁ = QuotO.mk U d₁ b₁ →
      QuotO.mk U d₂ a₂ = QuotO.mk U d₂ b₂ →
      splitFactorCond U m b d₁ d₂ a₁ a₂ → splitFactorCond U m b d₁ d₂ b₁ b₂ from
    ⟨this x₁ y₁ x₂ y₂ h₁ h₂, this y₁ x₁ y₂ x₂ h₁.symm h₂.symm⟩
  intro a₁ b₁ a₂ b₂ hq₁ hq₂ ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, ⟨s, hs⟩⟩
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq₁.symm) with ⟨z₁, hz₁⟩
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq₂.symm) with ⟨z₂, hz₂⟩
  have hb₁ : b₁ = a₁ + U.ϖ ^ d₁ * z₁ := by linear_combination hz₁
  have hb₂ : b₂ = a₂ + U.ϖ ^ d₂ * z₂ := by linear_combination hz₂
  exact ⟨⟨w₁ + U.ϖ ^ m * z₁, by rw [hb₁, mul_add, hw₁]; ring⟩,
    ⟨w₂ + U.ϖ ^ m * z₂, by rw [hb₂, mul_add, hw₂]; ring⟩,
    ⟨s + z₁ * w₂ + z₂ * w₁ + U.ϖ ^ m * z₁ * z₂, by
      rw [hb₁, hb₂, pow_add]; rw [pow_add] at hs
      linear_combination hs + U.ϖ ^ d₁ * z₁ * hw₂ + U.ϖ ^ d₂ * z₂ * hw₁⟩⟩

private theorem split_hnf2_entries (U : UnramifiedQuadEtale O F O_E E) {a b c₁ d₁ c₂ d₂ : ℕ}
    {x₁ x₂ : O} {A : Matrix (Fin 2) (Fin 2) O}
    (hA : (hnf2 U.ϖ c₂ d₂ x₂)ᵀ * A * hnf2 U.ϖ c₁ d₁ x₁ = Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b]) :
    c₁ + c₂ ≤ a ∧ A 0 0 = U.ϖ ^ (a - (c₁ + c₂)) ∧
      U.ϖ ^ d₁ * A 0 1 = -(U.ϖ ^ (a - (c₁ + c₂)) * x₁) ∧
      U.ϖ ^ d₂ * A 1 0 = -(U.ϖ ^ (a - (c₁ + c₂)) * x₂) ∧
      U.ϖ ^ (d₁ + d₂) * A 1 1 = U.ϖ ^ b + U.ϖ ^ (a - (c₁ + c₂)) * x₁ * x₂ := by
  have h00 : U.ϖ ^ (c₁ + c₂) * A 0 0 = U.ϖ ^ a := by
    have h := congrFun (congrFun hA 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_00, hnf2_10,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, zero_mul, mul_zero, add_zero] at h
    rw [pow_add]; linear_combination h
  have hc : c₁ + c₂ ≤ a := by simpa [valO_pow, valO_varpi] using
    (pow_varpi_dvd_iff_le_valO U (pow_ne_zero a U.hϖ.ne_zero) (c₁ + c₂)).mp ⟨A 0 0, h00.symm⟩
  have hA00 : A 0 0 = U.ϖ ^ (a - (c₁ + c₂)) := mul_left_cancel₀ (pow_ne_zero _ U.hϖ.ne_zero)
    (by rw [h00, ← pow_add, Nat.add_sub_of_le hc])
  have h01 : U.ϖ ^ d₁ * A 0 1 = -(U.ϖ ^ (a - (c₁ + c₂)) * x₁) := by
    have h := congrFun (congrFun hA 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_00, hnf2_01,
      hnf2_10, hnf2_11, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), zero_mul,
      add_zero, hA00] at h
    exact mul_left_cancel₀ (pow_ne_zero c₂ U.hϖ.ne_zero) (by linear_combination h)
  have h10 : U.ϖ ^ d₂ * A 1 0 = -(U.ϖ ^ (a - (c₁ + c₂)) * x₂) := by
    have h := congrFun (congrFun hA 1) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_00, hnf2_01,
      hnf2_10, hnf2_11, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero,
      add_zero, hA00] at h
    exact mul_left_cancel₀ (pow_ne_zero c₁ U.hϖ.ne_zero) (by linear_combination h)
  have h11 : U.ϖ ^ (d₁ + d₂) * A 1 1 = U.ϖ ^ b + U.ϖ ^ (a - (c₁ + c₂)) * x₁ * x₂ := by
    have h := congrFun (congrFun hA 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_01, hnf2_11,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, hA00] at h
    rw [pow_add]; linear_combination h - x₁ * h10 - x₂ * h01
  exact ⟨hc, hA00, h01, h10, h11⟩

private theorem split_hnf2_factor_iff (U : UnramifiedQuadEtale O F O_E E) {a b c₁ d₁ c₂ d₂ : ℕ}
    (x₁ x₂ : O) :
    (∃ A : Matrix (Fin 2) (Fin 2) O,
      (hnf2 U.ϖ c₂ d₂ x₂)ᵀ * A * hnf2 U.ϖ c₁ d₁ x₁ = Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b]) ↔
      c₁ + c₂ ≤ a ∧ splitFactorCond U (a - (c₁ + c₂)) b d₁ d₂ x₁ x₂ := by
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun ⟨hc, ⟨q, hq⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩ ↦ ?_⟩
  · obtain ⟨hc, _, h01, h10, h11⟩ := split_hnf2_entries U hA
    exact ⟨hc, ⟨-A 0 1, by linear_combination h01⟩, ⟨-A 1 0, by linear_combination h10⟩,
      ⟨A 1 1, h11.symm⟩⟩
  · let A : Matrix (Fin 2) (Fin 2) O := !![U.ϖ ^ (a - (c₁ + c₂)), -q; -r, s]
    have hA0 : A 0 0 = U.ϖ ^ (a - (c₁ + c₂)) ∧ A 0 1 = -q ∧ A 1 0 = -r ∧ A 1 1 = s :=
      ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨A, Matrix.ext fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j
    · change ((hnf2 U.ϖ c₂ d₂ x₂)ᵀ * A * hnf2 U.ϖ c₁ d₁ x₁) 0 0 =
        Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b] 0 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_00, hnf2_10,
        hA0.1, zero_mul, mul_zero, add_zero, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      rw [← pow_add, ← pow_add]; congr 1; omega
    · change ((hnf2 U.ϖ c₂ d₂ x₂)ᵀ * A * hnf2 U.ϖ c₁ d₁ x₁) 0 1 =
        Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b] 0 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_00, hnf2_01,
        hnf2_10, hnf2_11, hA0.1, hA0.2.1, zero_mul, add_zero,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
      linear_combination U.ϖ ^ c₂ * hq
    · change ((hnf2 U.ϖ c₂ d₂ x₂)ᵀ * A * hnf2 U.ϖ c₁ d₁ x₁) 1 0 =
        Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b] 1 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_00, hnf2_01,
        hnf2_10, hnf2_11, hA0.1, hA0.2.2.1, mul_zero, add_zero,
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      linear_combination U.ϖ ^ c₁ * hr
    · change ((hnf2 U.ϖ c₂ d₂ x₂)ᵀ * A * hnf2 U.ϖ c₁ d₁ x₁) 1 1 =
        Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b] 1 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hnf2_01, hnf2_11,
        hA0.1, hA0.2.1, hA0.2.2.1, hA0.2.2.2, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [pow_add] at hs; linear_combination -hs + x₁ * hr + x₂ * hq

private theorem split_hnf2_resRank_zero_iff (U : UnramifiedQuadEtale O F O_E E)
    {a b c₁ d₁ c₂ d₂ : ℕ} (hab : a ≤ b) {x₁ x₂ : O} {A : Matrix (Fin 2) (Fin 2) O}
    (hA : (hnf2 U.ϖ c₂ d₂ x₂)ᵀ * A * hnf2 U.ϖ c₁ d₁ x₁ = Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b]) :
    (∀ i j : Fin 2, U.ϖ ∣ A i j) ↔
      c₁ + c₂ < a ∧ splitFactorCond U (a - (c₁ + c₂) - 1) (b - 1) d₁ d₂ x₁ x₂ := by
  obtain ⟨hc, hA00, h01, h10, h11⟩ := split_hnf2_entries U hA
  have hpow : ∀ k, 1 ≤ k → U.ϖ * U.ϖ ^ (k - 1) = U.ϖ ^ k := fun k hk ↦ by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  refine ⟨fun hdvd ↦ ?_, fun ⟨hlt, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, ⟨w₃, hw₃⟩⟩ i j ↦ ?_⟩
  · have hlt : c₁ + c₂ < a := by
      by_contra hge; rcases hdvd 0 0 with ⟨w, hw⟩
      rw [hA00, show a - (c₁ + c₂) = 0 by omega, pow_zero] at hw
      exact U.hϖ.not_isUnit (isUnit_of_dvd_one ⟨w, hw⟩)
    have hm := hpow _ (by omega : 1 ≤ a - (c₁ + c₂)); have hb := hpow b (by omega)
    rcases hdvd 0 1 with ⟨w₁, hw₁⟩; rcases hdvd 1 0 with ⟨w₂, hw₂⟩; rcases hdvd 1 1 with ⟨w₃, hw₃⟩
    exact ⟨hlt,
      ⟨-w₁, mul_left_cancel₀ U.hϖ.ne_zero (by linear_combination h01 - U.ϖ ^ d₁ * hw₁ + x₁ * hm)⟩,
      ⟨-w₂, mul_left_cancel₀ U.hϖ.ne_zero (by linear_combination h10 - U.ϖ ^ d₂ * hw₂ + x₂ * hm)⟩,
      ⟨w₃, mul_left_cancel₀ U.hϖ.ne_zero
        (by linear_combination -h11 + U.ϖ ^ (d₁ + d₂) * hw₃ + hb + x₁ * x₂ * hm)⟩⟩
  · have hm := hpow _ (by omega : 1 ≤ a - (c₁ + c₂)); have hb := hpow b (by omega)
    fin_cases i <;> fin_cases j
    · change U.ϖ ∣ A 0 0; rw [hA00]; exact ⟨U.ϖ ^ (a - (c₁ + c₂) - 1), hm.symm⟩
    · change U.ϖ ∣ A 0 1
      exact ⟨-w₁, mul_left_cancel₀ (pow_ne_zero d₁ U.hϖ.ne_zero)
        (by linear_combination h01 - U.ϖ * hw₁ + x₁ * hm)⟩
    · change U.ϖ ∣ A 1 0
      exact ⟨-w₂, mul_left_cancel₀ (pow_ne_zero d₂ U.hϖ.ne_zero)
        (by linear_combination h10 - U.ϖ * hw₂ + x₂ * hm)⟩
    · change U.ϖ ∣ A 1 1
      exact ⟨w₃, mul_left_cancel₀ (pow_ne_zero (d₁ + d₂) U.hϖ.ne_zero)
        (by linear_combination h11 + U.ϖ * hw₃ - hb - x₁ * x₂ * hm)⟩

private theorem quotO_surjective (U : UnramifiedQuadEtale O F O_E E) (d : ℕ) (y : QuotO U d) :
    ∃ x : O, QuotO.mk U d x = y := Ideal.Quotient.mk_surjective y

private noncomputable def liftQuotO (U : UnramifiedQuadEtale O F O_E E) (d : ℕ) (y : QuotO U d) :
    O := (quotO_surjective U d y).choose

private theorem mk_liftQuotO (U : UnramifiedQuadEtale O F O_E E) (d : ℕ) (y : QuotO U d) :
    QuotO.mk U d (liftQuotO U d y) = y := (quotO_surjective U d y).choose_spec

private def quotO_factor (U : UnramifiedQuadEtale O F O_E E) {k s : ℕ} (h : s ≤ k) :
    QuotO U k →+* QuotO U s :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow U.ϖ h))

private theorem quotO_factor_mk (U : UnramifiedQuadEtale O F O_E E) {k s : ℕ} (h : s ≤ k) (a : O) :
    quotO_factor U h (QuotO.mk U k a) = QuotO.mk U s a := Ideal.Quotient.factor_mk _ a

private def quotO_mulPow_emb (U : UnramifiedQuadEtale O F O_E E) {d k r : ℕ} (h : d = r + k) :
    QuotO U k → QuotO U d := fun y ↦
  Quotient.liftOn' y (fun z ↦ QuotO.mk U d (U.ϖ ^ r * z)) fun _ _ hab ↦ by
    rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨w, hw⟩
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨w, by rw [h, pow_add]; linear_combination U.ϖ ^ r * hw⟩)

private theorem quotO_mulPow_emb_inj (U : UnramifiedQuadEtale O F O_E E) {d k r : ℕ}
    (h : d = r + k) : Function.Injective (quotO_mulPow_emb U h) := fun y₁ y₂ heq ↦ by
  obtain ⟨a, rfl⟩ := quotO_surjective U k y₁; obtain ⟨b, rfl⟩ := quotO_surjective U k y₂
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq) with ⟨w, hw⟩
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    ⟨w, mul_left_cancel₀ (pow_ne_zero r U.hϖ.ne_zero)
      (by rw [h, pow_add] at hw; linear_combination hw)⟩)

private theorem card_quotO_lift_prod (U : UnramifiedQuadEtale O F O_E E) {k₁ k₂ s : ℕ}
    (h₁ : s ≤ k₁) (h₂ : s ≤ k₂) (P : O → O → Prop)
    (hP : ∀ x₁ y₁ x₂ y₂, QuotO.mk U s x₁ = QuotO.mk U s y₁ →
      QuotO.mk U s x₂ = QuotO.mk U s y₂ → (P x₁ x₂ ↔ P y₁ y₂)) :
    Nat.card { p : QuotO U k₁ × QuotO U k₂ //
        ∀ x₁ x₂, QuotO.mk U k₁ x₁ = p.1 → QuotO.mk U k₂ x₂ = p.2 → P x₁ x₂ } =
      U.resCard ^ (k₁ - s + (k₂ - s)) * Nat.card { p : QuotO U s × QuotO U s //
        ∀ x₁ x₂, QuotO.mk U s x₁ = p.1 → QuotO.mk U s x₂ = p.2 → P x₁ x₂ } := by
  let π₁ := quotO_factor U h₁; let π₂ := quotO_factor U h₂
  let K (k : ℕ) := { z : QuotO U k // ∃ r : O, QuotO.mk U k (U.ϖ ^ s * r) = z }
  have hπK : ∀ {k} (h : s ≤ k) (z : K k), quotO_factor U h z.1 = 0 := fun h ⟨_, r, hr⟩ ↦ by
    dsimp only; rw [← hr, quotO_factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have hsubK : ∀ {k} (h : s ≤ k) (q : QuotO U k), ∃ r : O, QuotO.mk U k (U.ϖ ^ s * r) =
      q - QuotO.mk U k (liftQuotO U s (quotO_factor U h q)) := fun {k} h q ↦ by
    obtain ⟨b, rfl⟩ := quotO_surjective U k q
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (show QuotO.mk U s b =
      QuotO.mk U s (liftQuotO U s (quotO_factor U h (QuotO.mk U k b))) by
        rw [mk_liftQuotO, quotO_factor_mk])) with ⟨r, hr⟩
    exact ⟨r, by rw [← hr, map_sub]⟩
  let e : { p : QuotO U s × QuotO U s //
        ∀ x₁ x₂, QuotO.mk U s x₁ = p.1 → QuotO.mk U s x₂ = p.2 → P x₁ x₂ } × (K k₁ × K k₂) ≃
      { p : QuotO U k₁ × QuotO U k₂ //
        ∀ x₁ x₂, QuotO.mk U k₁ x₁ = p.1 → QuotO.mk U k₂ x₂ = p.2 → P x₁ x₂ } :=
    ⟨fun ⟨⟨⟨u₁, u₂⟩, hu⟩, ⟨z₁, z₂⟩⟩ ↦
      ⟨⟨QuotO.mk U k₁ (liftQuotO U s u₁) + z₁.1, QuotO.mk U k₂ (liftQuotO U s u₂) + z₂.1⟩,
       fun w₁ w₂ hw₁ hw₂ ↦ hu w₁ w₂
        (by simpa [π₁, quotO_factor_mk, map_add, mk_liftQuotO, hπK h₁ z₁] using congrArg π₁ hw₁)
        (by simpa [π₂, quotO_factor_mk, map_add, mk_liftQuotO, hπK h₂ z₂] using congrArg π₂ hw₂)⟩,
     fun ⟨⟨q₁, q₂⟩, hq⟩ ↦
      ⟨⟨⟨π₁ q₁, π₂ q₂⟩, fun w₁ w₂ hw₁ hw₂ ↦ by
        obtain ⟨z₁, rfl⟩ := quotO_surjective U k₁ q₁; obtain ⟨z₂, rfl⟩ := quotO_surjective U k₂ q₂
        exact (hP w₁ z₁ w₂ z₂ (hw₁.trans (quotO_factor_mk U h₁ z₁))
          (hw₂.trans (quotO_factor_mk U h₂ z₂))).mpr (hq z₁ z₂ rfl rfl)⟩,
       ⟨⟨q₁ - QuotO.mk U k₁ (liftQuotO U s (π₁ q₁)), hsubK h₁ q₁⟩,
        ⟨q₂ - QuotO.mk U k₂ (liftQuotO U s (π₂ q₂)), hsubK h₂ q₂⟩⟩⟩,
     fun ⟨⟨⟨u₁, u₂⟩, _⟩, ⟨z₁, z₂⟩⟩ ↦ by
      have hq1 : π₁ (QuotO.mk U k₁ (liftQuotO U s u₁) + z₁.1) = u₁ := by
        rw [map_add, quotO_factor_mk, mk_liftQuotO, hπK h₁ z₁, add_zero]
      have hq2 : π₂ (QuotO.mk U k₂ (liftQuotO U s u₂) + z₂.1) = u₂ := by
        rw [map_add, quotO_factor_mk, mk_liftQuotO, hπK h₂ z₂, add_zero]
      exact Prod.ext (Subtype.ext (Prod.ext hq1 hq2)) (Prod.ext
        (Subtype.ext (by dsimp only; rw [hq1, add_sub_cancel_left]))
        (Subtype.ext (by dsimp only; rw [hq2, add_sub_cancel_left]))),
     fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _))⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, card_quotO_dvd U h₁, card_quotO_dvd U h₂,
    ← pow_add, mul_comm]

private theorem mul_add_pow_mod (U : UnramifiedQuadEtale O F O_E E) (s t : ℕ)
    {x₁ y₁ x₂ y₂ : O} (h₁ : QuotO.mk U s x₁ = QuotO.mk U s y₁)
    (h₂ : QuotO.mk U s x₂ = QuotO.mk U s y₂) :
    U.ϖ ^ s ∣ x₁ * x₂ + U.ϖ ^ t ↔ U.ϖ ^ s ∣ y₁ * y₂ + U.ϖ ^ t := by
  suffices ∀ a₁ b₁ a₂ b₂, QuotO.mk U s a₁ = QuotO.mk U s b₁ →
      QuotO.mk U s a₂ = QuotO.mk U s b₂ →
      U.ϖ ^ s ∣ a₁ * a₂ + U.ϖ ^ t → U.ϖ ^ s ∣ b₁ * b₂ + U.ϖ ^ t from
    ⟨this x₁ y₁ x₂ y₂ h₁ h₂, this y₁ x₁ y₂ x₂ h₁.symm h₂.symm⟩
  intro a₁ b₁ a₂ b₂ hq₁ hq₂ ⟨w, hw⟩
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq₁.symm) with ⟨r₁, hr₁⟩
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq₂.symm) with ⟨r₂, hr₂⟩
  exact ⟨w + r₁ * a₂ + b₁ * r₂, by linear_combination hw + a₂ * hr₁ + b₁ * hr₂⟩

private theorem card_mul_add_pow_quotO (U : UnramifiedQuadEtale O F O_E E) :
    ∀ s t : ℕ,
      Nat.card { p : QuotO U s × QuotO U s // ∀ x₁ x₂ : O, QuotO.mk U s x₁ = p.1 →
        QuotO.mk U s x₂ = p.2 → U.ϖ ^ s ∣ x₁ * x₂ + U.ϖ ^ t } =
        if t < s then (t + 1) * (U.resCard - 1) * U.resCard ^ (s - 1)
        else s * (U.resCard - 1) * U.resCard ^ (s - 1) + U.resCard ^ s
  | 0, t => by
    rw [Nat.card_congr (⟨Subtype.val, fun p ↦ ⟨p, fun _ _ _ _ ↦ by simp⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩ : _ ≃ QuotO U 0 × QuotO U 0), Nat.card_prod, QuotO.card, pow_zero]; simp
  | s + 1, t => by
    classical
    let S := { p : QuotO U (s + 1) × QuotO U (s + 1) // ∀ x₁ x₂ : O, QuotO.mk U (s + 1) x₁ = p.1 →
      QuotO.mk U (s + 1) x₂ = p.2 → U.ϖ ^ (s + 1) ∣ x₁ * x₂ + U.ϖ ^ t }
    let isDiv : QuotO U (s + 1) → Prop := fun y ↦ ∃ a : O, QuotO.mk U (s + 1) (U.ϖ * a) = y
    let _ : Fintype S := Fintype.ofFinite _; let _ : Fintype (QuotO U (s + 1)) := Fintype.ofFinite _
    have hunit_card : Nat.card { p : S // ¬ isDiv p.1.1 } = (U.resCard - 1) * U.resCard ^ s := by
      have hunit_of : ∀ y, ¬ isDiv y → IsUnit (liftQuotO U (s + 1) y) := fun y hy ↦ by
        by_contra hnu; rcases Ideal.mem_span_singleton.mp
          (U.hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu) with ⟨a, ha⟩
        exact hy ⟨a, by rw [← ha, mk_liftQuotO]⟩
      let eU : { p : S // ¬ isDiv p.1.1 } ≃ { y : QuotO U (s + 1) // ¬ isDiv y } :=
        ⟨fun ⟨p, hp⟩ ↦ ⟨p.1.1, hp⟩,
         fun ⟨y₁, hy₁⟩ ↦
          let u := (hunit_of y₁ hy₁).unit; have hu := (hunit_of y₁ hy₁).unit_spec
          ⟨⟨⟨y₁, QuotO.mk U (s + 1) (-(((u⁻¹ : Oˣ) : O) * U.ϖ ^ t))⟩, fun x₁ x₂ hx₁ hx₂ ↦
            (mul_add_pow_mod U (s + 1) t (hx₁.trans (mk_liftQuotO U (s + 1) y₁).symm) hx₂).mpr
              ⟨0, by rw [← hu]; linear_combination -U.ϖ ^ t * Units.mul_inv u⟩⟩, hy₁⟩,
         fun ⟨⟨⟨y₁, y₂⟩, hy⟩, hy₁⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by
          let u := (hunit_of y₁ hy₁).unit; have hu := (hunit_of y₁ hy₁).unit_spec
          obtain ⟨a₂, ha₂⟩ := quotO_surjective U (s + 1) y₂
          rcases hy (liftQuotO U (s + 1) y₁) a₂ (mk_liftQuotO U (s + 1) y₁) ha₂ with ⟨r, hr⟩
          refine (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
            ⟨-(((u⁻¹ : Oˣ) : O) * r), ?_⟩)).trans ha₂
          rw [← hu] at hr; linear_combination -(((u⁻¹ : Oˣ) : O) * hr) + a₂ * Units.inv_mul u))),
         fun _ ↦ rfl⟩
      rw [Nat.card_congr eU, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (QuotO U (s + 1)))) (p := isDiv)
      rw [show (Finset.univ.filter isDiv).card = U.resCard ^ s by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          simpa [isDiv, pow_one] using card_quotO_dvd U (by omega : 1 ≤ s + 1),
        show (Finset.univ : Finset (QuotO U (s + 1))).card = U.resCard ^ (s + 1) by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card, QuotO.card], pow_succ'] at htot
      zify [U.resCard_pos, Nat.le_mul_of_pos_left _ U.resCard_pos]; linarith
    have hdiv_card : Nat.card { p : S // isDiv p.1.1 } = if t = 0 then 0 else U.resCard *
        Nat.card { p : QuotO U s × QuotO U s // ∀ z₁ z₂ : O, QuotO.mk U s z₁ = p.1 →
          QuotO.mk U s z₂ = p.2 → U.ϖ ^ s ∣ z₁ * z₂ + U.ϖ ^ (t - 1) } := by
      cases t with
      | zero =>
        simp only [↓reduceIte]
        have : IsEmpty { p : S // isDiv p.1.1 } := ⟨fun ⟨⟨⟨_, y₂⟩, hy⟩, ⟨a₁, ha₁⟩⟩ ↦ by
          obtain ⟨a₂, ha₂⟩ := quotO_surjective U (s + 1) y₂
          have hd := dvd_trans (dvd_pow_self U.ϖ (Nat.succ_ne_zero s)) (hy _ a₂ ha₁ ha₂)
          rw [pow_zero] at hd
          exact U.hϖ.not_isUnit (isUnit_of_dvd_one ((dvd_add_right ⟨a₁ * a₂, by ring⟩).mp hd))⟩
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
      | succ t₀ =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hs1 : s + 1 = 1 + s := by omega
        let emb1 := quotO_mulPow_emb U hs1
        have hemb1 : ∀ a, emb1 (QuotO.mk U s a) = QuotO.mk U (s + 1) (U.ϖ * a) := fun a ↦ by
          change QuotO.mk U (s + 1) (U.ϖ ^ 1 * a) = _; rw [pow_one]
        let S_mid := { p : QuotO U s × QuotO U (s + 1) // ∀ z₁ z₂ : O, QuotO.mk U s z₁ = p.1 →
          QuotO.mk U (s + 1) z₂ = p.2 → U.ϖ ^ s ∣ z₁ * z₂ + U.ϖ ^ t₀ }
        let φ : S_mid → { p : S // isDiv p.1.1 } := fun ⟨⟨q₁, y₂⟩, hq⟩ ↦
          ⟨⟨⟨emb1 q₁, y₂⟩, fun x₁ x₂ hx₁ hx₂ ↦ by
            obtain ⟨a₁, rfl⟩ := quotO_surjective U s q₁; dsimp only at hx₁ hx₂
            rw [hemb1] at hx₁; refine (mul_add_pow_mod U (s + 1) (t₀ + 1) hx₁ rfl).mpr ?_
            rcases hq a₁ x₂ rfl hx₂ with ⟨w, hw⟩
            exact ⟨w, by rw [pow_succ', pow_succ']; linear_combination U.ϖ * hw⟩⟩,
           ⟨liftQuotO U s q₁, by rw [← hemb1, mk_liftQuotO]⟩⟩
        have hφ_bij : Function.Bijective φ :=
          ⟨fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Prod.ext
            (quotO_mulPow_emb_inj U hs1 (congrArg (fun x : { p : S // isDiv p.1.1 } ↦ x.1.1.1) h))
            (congrArg (fun x : { p : S // isDiv p.1.1 } ↦ x.1.1.2) h)),
          fun ⟨⟨⟨_, y₂⟩, hy⟩, ⟨a₁, ha₁⟩⟩ ↦ ⟨⟨⟨QuotO.mk U s a₁, y₂⟩, fun z₁ z₂ hz₁ hz₂ ↦ by
            rcases hy (U.ϖ * z₁) z₂ (by rw [← hemb1, hz₁, hemb1, ha₁]) hz₂ with ⟨w, hw⟩
            exact ⟨w, mul_left_cancel₀ U.hϖ.ne_zero
              (by rw [pow_succ', pow_succ'] at hw; linear_combination hw)⟩⟩,
            Subtype.ext (Subtype.ext (Prod.ext ((hemb1 a₁).trans ha₁) rfl))⟩⟩
        rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
          card_quotO_lift_prod U le_rfl (Nat.le_succ s) (fun z₁ z₂ ↦ U.ϖ ^ s ∣ z₁ * z₂ + U.ϖ ^ t₀)
            (fun _ _ _ _ h₁ h₂ ↦ mul_add_pow_mod U s t₀ h₁ h₂),
          show s - s + (s + 1 - s) = 1 by omega, pow_one]
    rw [show Nat.card S = Nat.card { p : S // ¬ isDiv p.1.1 } + Nat.card { p : S // isDiv p.1.1 } by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm, hunit_card, hdiv_card]
    cases t with
    | zero => simp
    | succ t₀ =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, card_mul_add_pow_quotO U s t₀]
      by_cases hlt : t₀ < s
      · simp only [hlt, show t₀ + 1 < s + 1 by omega, ↓reduceIte]
        have hpow : U.resCard * U.resCard ^ (s - 1) = U.resCard ^ s := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        linear_combination (t₀ + 1) * (U.resCard - 1) * hpow
      · simp only [hlt, show ¬ t₀ + 1 < s + 1 by omega, ↓reduceIte]
        cases s with
        | zero => simp
        | succ s₀ =>
          simp only [Nat.add_sub_cancel]; rw [pow_succ' U.resCard (s₀ + 1), pow_succ' U.resCard s₀]
          ring

private def splitCount (q m b d₁ d₂ : ℕ) : ℕ :=
  let k₁ := min d₁ m; let k₂ := min d₂ m
  let E := m + (d₁ - m) + (d₂ - m); let s := d₁ + d₂ - E
  if b < E then 0
  else let t := b - E; q ^ (k₁ - s + (k₂ - s)) *
    if t < s then (t + 1) * (q - 1) * q ^ (s - 1) else s * (q - 1) * q ^ (s - 1) + q ^ s

private theorem card_splitFactorCond (U : UnramifiedQuadEtale O F O_E E) {m b : ℕ} (hmb : m ≤ b)
    (d₁ d₂ : ℕ) : Nat.card (ValidPair U m b d₁ d₂) = splitCount U.resCard m b d₁ d₂ := by
  classical
  set k₁ := min d₁ m; set k₂ := min d₂ m; set E := m + (d₁ - m) + (d₂ - m); set s := d₁ + d₂ - E
  have hdvd_red : ∀ (d : ℕ) (x : O), U.ϖ ^ d ∣ U.ϖ ^ m * x ↔ U.ϖ ^ (d - m) ∣ x := fun d x ↦ by
    by_cases h : d ≤ m
    · rw [Nat.sub_eq_zero_of_le h, pow_zero]
      exact ⟨fun _ ↦ one_dvd x, fun _ ↦ dvd_mul_of_dvd_left (pow_dvd_pow U.ϖ h) x⟩
    · refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, mul_left_cancel₀ (pow_ne_zero m U.hϖ.ne_zero) ?_⟩,
        fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩ <;> rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  change Nat.card (ValidPair U m b d₁ d₂) = if b < E then 0 else _
  by_cases hbE : b < E
  · simp only [hbE, ↓reduceIte]
    have : IsEmpty (ValidPair U m b d₁ d₂) := ⟨fun ⟨⟨y₁, y₂⟩, hy⟩ ↦ by
      obtain ⟨x₁, hx₁⟩ := quotO_surjective U d₁ y₁; obtain ⟨x₂, hx₂⟩ := quotO_surjective U d₂ y₂
      obtain ⟨h1, h2, h3⟩ := hy x₁ x₂ hx₁ hx₂
      obtain ⟨z₁, hz₁⟩ := (hdvd_red d₁ x₁).mp h1; obtain ⟨z₂, hz₂⟩ := (hdvd_red d₂ x₂).mp h2
      rw [show U.ϖ ^ m * x₁ * x₂ = U.ϖ ^ E * (z₁ * z₂) by
        rw [hz₁, hz₂, show E = m + (d₁ - m) + (d₂ - m) from rfl, pow_add, pow_add]; ring] at h3
      have hle := (pow_varpi_dvd_iff_le_valO U (pow_ne_zero b U.hϖ.ne_zero) (b + 1)).mp
        ((dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow U.ϖ (by omega)) _)).mp
          (dvd_trans (pow_dvd_pow U.ϖ (by omega)) h3))
      simp [valO_pow, valO_varpi] at hle⟩
    let _ : Fintype (ValidPair U m b d₁ d₂) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  · simp only [hbE, ↓reduceIte]; set t := b - E
    have hcond_red : ∀ z₁ z₂ : O,
        (U.ϖ ^ (d₁ + d₂) ∣ U.ϖ ^ b + U.ϖ ^ E * (z₁ * z₂)) ↔ U.ϖ ^ s ∣ z₁ * z₂ + U.ϖ ^ t :=
      fun z₁ z₂ ↦ by
        by_cases hEd : E ≤ d₁ + d₂
        · rw [show d₁ + d₂ = E + s by omega, show b = E + t by omega, pow_add, pow_add]
          exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, mul_left_cancel₀ (pow_ne_zero E U.hϖ.ne_zero)
              (by linear_combination hw)⟩, fun ⟨w, hw⟩ ↦ ⟨w, by linear_combination U.ϖ ^ E * hw⟩⟩
        · rw [show s = 0 by omega, pow_zero]
          exact ⟨fun _ ↦ one_dvd _, fun _ ↦ dvd_add (pow_dvd_pow U.ϖ (by omega))
            (dvd_mul_of_dvd_left (pow_dvd_pow U.ϖ (by omega)) _)⟩
    have hd1 : d₁ = (d₁ - m) + k₁ := by omega
    have hd2 : d₂ = (d₂ - m) + k₂ := by omega
    let S₂ := { p : QuotO U k₁ × QuotO U k₂ // ∀ z₁ z₂ : O, QuotO.mk U k₁ z₁ = p.1 →
      QuotO.mk U k₂ z₂ = p.2 → U.ϖ ^ s ∣ z₁ * z₂ + U.ϖ ^ t }
    let φ : S₂ → ValidPair U m b d₁ d₂ := fun ⟨⟨q₁, q₂⟩, hq⟩ ↦
      ⟨⟨quotO_mulPow_emb U hd1 q₁, quotO_mulPow_emb U hd2 q₂⟩, fun x₁ x₂ hx₁ hx₂ ↦ by
        obtain ⟨z₁, rfl⟩ := quotO_surjective U k₁ q₁; obtain ⟨z₂, rfl⟩ := quotO_surjective U k₂ q₂
        refine (splitFactorCond_mod U hx₁ hx₂).mpr ⟨(hdvd_red d₁ _).mpr (dvd_mul_right _ _),
          (hdvd_red d₂ _).mpr (dvd_mul_right _ _), ?_⟩
        rw [show U.ϖ ^ m * (U.ϖ ^ (d₁ - m) * z₁) * (U.ϖ ^ (d₂ - m) * z₂) = U.ϖ ^ E * (z₁ * z₂) by
          rw [show E = m + (d₁ - m) + (d₂ - m) from rfl, pow_add, pow_add]; ring, hcond_red]
        exact hq z₁ z₂ rfl rfl⟩
    have hφ_bij : Function.Bijective φ :=
      ⟨fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Prod.ext
        (quotO_mulPow_emb_inj U hd1 (congrArg (fun x : ValidPair U m b d₁ d₂ ↦ x.1.1) h))
        (quotO_mulPow_emb_inj U hd2 (congrArg (fun x : ValidPair U m b d₁ d₂ ↦ x.1.2) h))),
      fun ⟨⟨y₁, y₂⟩, hy⟩ ↦ by
        obtain ⟨x₁, rfl⟩ := quotO_surjective U d₁ y₁; obtain ⟨x₂, rfl⟩ := quotO_surjective U d₂ y₂
        obtain ⟨h1, h2, h3⟩ := hy x₁ x₂ rfl rfl
        obtain ⟨z₁, hz₁⟩ := (hdvd_red d₁ x₁).mp h1; obtain ⟨z₂, hz₂⟩ := (hdvd_red d₂ x₂).mp h2
        have h3' : U.ϖ ^ s ∣ z₁ * z₂ + U.ϖ ^ t := by
          rw [← hcond_red, ← show U.ϖ ^ m * x₁ * x₂ = U.ϖ ^ E * (z₁ * z₂) by
            rw [hz₁, hz₂, show E = m + (d₁ - m) + (d₂ - m) from rfl, pow_add, pow_add]; ring]
          exact h3
        exact ⟨⟨⟨QuotO.mk U k₁ z₁, QuotO.mk U k₂ z₂⟩, fun w₁ w₂ hw₁ hw₂ ↦
          (mul_add_pow_mod U s t
            (by have h := congrArg (quotO_factor U (by omega : s ≤ k₁)) hw₁
                rwa [quotO_factor_mk, quotO_factor_mk] at h)
            (by have h := congrArg (quotO_factor U (by omega : s ≤ k₂)) hw₂
                rwa [quotO_factor_mk, quotO_factor_mk] at h)).mpr
            h3'⟩,
          Subtype.ext (Prod.ext (by change QuotO.mk U d₁ (U.ϖ ^ (d₁ - m) * z₁) = _; rw [← hz₁])
            (by change QuotO.mk U d₂ (U.ϖ ^ (d₂ - m) * z₂) = _; rw [← hz₂]))⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
      card_quotO_lift_prod U (by omega : s ≤ k₁) (by omega : s ≤ k₂)
        (fun z₁ z₂ ↦ U.ϖ ^ s ∣ z₁ * z₂ + U.ϖ ^ t) (fun _ _ _ _ h₁ h₂ ↦ mul_add_pow_mod U s t h₁ h₂),
      card_mul_add_pow_quotO U s t]

private theorem sum_min_symm (L u : ℕ) (hu : 2 * u ≤ L) :
    ∑ i ∈ Finset.range (L + 1), min (min i (L - i)) u = u * (L - u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_congr rfl fun i hi ↦ show min (min i (L - i)) (u + 1) = min (min i (L - i)) u +
        if u + 1 ≤ i ∧ i ≤ L - (u + 1) then 1 else 0 by
        have := Finset.mem_range.mp hi; split_ifs <;> omega,
      Finset.sum_add_distrib, ih (by omega), Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one, show (Finset.range (L + 1)).filter
        (fun i ↦ u + 1 ≤ i ∧ i ≤ L - (u + 1)) = Finset.Icc (u + 1) (L - (u + 1)) by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega, Nat.card_Icc]
    zify [show u ≤ L by omega, show u + 1 ≤ L by omega, show u + 1 ≤ L - (u + 1) + 1 by omega]; ring

private def splitRowSum (q m b D : ℕ) : ℕ :=
  if D ≤ m then (D + 1) * q ^ D
  else if D ≤ b then (D + 1) * q ^ m + m * (D - m) * (q - 1) * q ^ (m - 1)
  else (b - m + 1) * (m + b - D + 1) * (q - 1) * q ^ (m - 1)

private theorem splitCount_le_b {q m b d₁ d₂ : ℕ} (hgt : m < d₁ + d₂) (hle : d₁ + d₂ ≤ b) :
    splitCount q m b d₁ d₂ =
      q ^ m + min (min d₁ d₂) (min m (d₁ + d₂ - m)) * (q - 1) * q ^ (m - 1) := by
  dsimp only [splitCount]; set E := m + (d₁ - m) + (d₂ - m); set s := d₁ + d₂ - E
  have hs : s = min (min d₁ d₂) (min m (d₁ + d₂ - m)) := by omega
  simp only [show ¬ b < E by omega, show ¬ b - E < s by omega, ↓reduceIte]
  by_cases hs0 : s = 0
  · rw [show min d₁ m - s + (min d₂ m - s) = m by omega, ← hs, hs0]; simp
  · rw [← hs]
    have h1 : q ^ (min d₁ m - s + (min d₂ m - s)) * q ^ (s - 1) = q ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2 : q ^ (min d₁ m - s + (min d₂ m - s)) * q ^ s = q ^ m := by
      rw [← pow_add]; congr 1; omega
    linear_combination s * (q - 1) * h1 + h2

private theorem splitCount_gt_b {q m b D i : ℕ} (hmb : m ≤ b) (hbD : b < D) (hDmb : D ≤ m + b)
    (hi : i ≤ 2 * b - D) :
    splitCount q m b (D - b + i) (b - i) =
      (min (min i (2 * b - D - i)) (min (b - m) (m + b - D)) + 1) * (q - 1) * q ^ (m - 1) := by
  dsimp only [splitCount]; set d₁ := D - b + i; set d₂ := b - i
  set E := m + (d₁ - m) + (d₂ - m); set s := d₁ + d₂ - E
  have ht : b - E = min (min i (2 * b - D - i)) (min (b - m) (m + b - D)) := by omega
  simp only [show ¬ b < E by omega, ht,
    show min (min i (2 * b - D - i)) (min (b - m) (m + b - D)) < s by omega, ↓reduceIte]
  have h1 : q ^ (min d₁ m - s + (min d₂ m - s)) * q ^ (s - 1) = q ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  linear_combination (min (min i (2 * b - D - i)) (min (b - m) (m + b - D)) + 1) * (q - 1) * h1

private theorem sum_splitCount {q m b D : ℕ} (hmb : m ≤ b) :
    ∑ d₁ ∈ Finset.range (D + 1), splitCount q m b d₁ (D - d₁) =
      if D ≤ m + b then splitRowSum q m b D else 0 := by
  by_cases hDmb : D ≤ m + b
  · simp only [hDmb, ↓reduceIte, splitRowSum]
    by_cases hDm : D ≤ m
    · simp only [hDm, ↓reduceIte]
      rw [Finset.sum_congr rfl fun d₁ hd₁ ↦ show splitCount q m b d₁ (D - d₁) = q ^ D by
          have := Finset.mem_range.mp hd₁; dsimp only [splitCount]
          simp only [show m + (d₁ - m) + (D - d₁ - m) = m by omega, show ¬ b < m by omega,
            ↓reduceIte, min_eq_left (by omega : d₁ ≤ m), min_eq_left (by omega : D - d₁ ≤ m),
            show d₁ + (D - d₁) = D by omega, show D - m = 0 by omega]
          simp [show d₁ + (D - d₁) = D by omega],
        Finset.sum_const, Finset.card_range, smul_eq_mul]
    · simp only [hDm, ↓reduceIte]; by_cases hDb : D ≤ b
      · simp only [hDb, ↓reduceIte]
        rw [Finset.sum_congr rfl fun d₁ hd₁ ↦ show splitCount q m b d₁ (D - d₁) =
              q ^ m + min (min d₁ (D - d₁)) (min m (D - m)) * (q - 1) * q ^ (m - 1) by
            have := Finset.mem_range.mp hd₁
            have h := splitCount_le_b (q := q) (m := m) (b := b) (d₁ := d₁) (d₂ := D - d₁)
              (by omega) (by omega)
            rw [show d₁ + (D - d₁) = D by omega] at h; exact h,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          ← Finset.sum_mul, ← Finset.sum_mul, sum_min_symm D (min m (D - m)) (by omega)]
        by_cases h : m ≤ D - m
        · rw [min_eq_left h]
        · rw [min_eq_right (by omega), show D - (D - m) = m by omega]; ring
      · simp only [hDb, ↓reduceIte]; set L := 2 * b - D; set v := min (b - m) (m + b - D)
        have hreindex : ∑ d₁ ∈ Finset.range (D + 1), splitCount q m b d₁ (D - d₁) =
            ∑ i ∈ Finset.range (L + 1), splitCount q m b (D - b + i) (b - i) := by
          rw [← Finset.sum_subset (s₁ := Finset.Icc (D - b) b) (fun d₁ hd₁ ↦ by
              rw [Finset.mem_Icc] at hd₁; rw [Finset.mem_range]; omega) (fun d₁ hd₁ hnot ↦ by
              rw [Finset.mem_range] at hd₁; rw [Finset.mem_Icc] at hnot
              dsimp only [splitCount]; simp [show b < m + (d₁ - m) + (D - d₁ - m) by omega])]
          refine Finset.sum_bij (fun d₁ _ ↦ d₁ - (D - b))
            (fun d₁ hd₁ ↦ by rw [Finset.mem_Icc] at hd₁; rw [Finset.mem_range]; omega)
            (fun _ ha₁ _ ha₂ heq ↦ by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
            (fun i hi ↦ ⟨D - b + i, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega),
              by omega⟩)
            (fun d₁ hd₁ ↦ by rw [Finset.mem_Icc] at hd₁; rw [show D - b + (d₁ - (D - b)) = d₁ by
              omega, show b - (d₁ - (D - b)) = D - d₁ by omega])
        rw [hreindex, Finset.sum_congr rfl fun i hi ↦
          splitCount_gt_b hmb (by omega) hDmb (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
          ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, sum_min_symm L v (by omega),
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          show v * (L - v) + (L + 1) = (v + 1) * (L - v + 1) by zify [show v ≤ L by omega]; ring]
        by_cases h : b - m ≤ m + b - D
        · rw [show v = b - m from min_eq_left h, show L - (b - m) = m + b - D by omega]
        · rw [show v = m + b - D from min_eq_right (by omega),
            show L - (m + b - D) = b - m by omega]; ring
  · simp only [hDmb, ↓reduceIte]; exact Finset.sum_eq_zero fun d₁ hd₁ ↦ by
      have := Finset.mem_range.mp hd₁; dsimp only [splitCount]
      simp [show b < m + (d₁ - m) + (D - d₁ - m) by omega]

private def splitF {R : Type*} [CommRing R] (q : ℕ) (T : R) (a b : ℕ) : R :=
  ∑ k ∈ Finset.range (a + 1), ((q : R) * T) ^ k * ∑ j ∈ Finset.range (a + b - 2 * k + 1), T ^ j

private def splitH {R : Type*} [CommRing R] (q : ℕ) (T : R) (m b : ℕ) : R :=
  (∑ k ∈ Finset.range m, ((q : R) * T) ^ k) +
    ((q : R) * T) ^ m * ∑ j ∈ Finset.range (b - m + 1), T ^ j

private def splitS {R : Type*} [CommRing R] (q : ℕ) (T : R) (m b : ℕ) : R :=
  ∑ D ∈ Finset.range (m + b + 1), T ^ D *
    if D = m + b then (splitRowSum q m b D : R)
    else (1 - T) * ((splitRowSum q m b D : R) - (q : R) * T * if m = 0 then 0 else
      if D ≤ m - 1 + (b - 1) then (splitRowSum q (m - 1) (b - 1) D : R) else 0)

private theorem one_sub_mul_sum_add_top {R : Type*} [CommRing R] (T : R) (f : ℕ → R) :
    ∀ N : ℕ, (1 - T) * (∑ D ∈ Finset.range N, T ^ D * f D) + T ^ N * f N =
      f 0 + ∑ D ∈ Finset.range N, T ^ (D + 1) * (f (D + 1) - f D)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, pow_succ]
    linear_combination one_sub_mul_sum_add_top T f N

private theorem splitF_sub_mul_eq_splitH {R : Type*} [CommRing R] (q : ℕ) (T : R) {m b : ℕ}
    (hm : 1 ≤ m) (hmb : m ≤ b) : splitF q T m b - T * splitF q T (m - 1) b = splitH q T m b := by
  dsimp only [splitF, splitH]
  rw [Finset.sum_range_succ (f := fun k ↦ ((q : R) * T) ^ k *
      ∑ j ∈ Finset.range (m + b - 2 * k + 1), T ^ j), show m - 1 + 1 = m by omega,
    Finset.mul_sum (a := T), show m + b - 2 * m + 1 = b - m + 1 by omega, add_sub_right_comm]
  congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have := Finset.mem_range.mp hk
  have hgeom : (∑ j ∈ Finset.range (m + b - 2 * k + 1), T ^ j) -
      T * ∑ j ∈ Finset.range (m - 1 + b - 2 * k + 1), T ^ j = 1 := by
    rw [show m + b - 2 * k + 1 = (m - 1 + b - 2 * k + 1) + 1 by omega, Finset.sum_range_succ',
      Finset.mul_sum, pow_zero, Finset.sum_congr rfl fun x _ ↦ pow_succ' T x]; ring
  linear_combination ((q : R) * T) ^ k * hgeom

private theorem splitS_zero {R : Type*} [CommRing R] (q : ℕ) (T : R) (b : ℕ) :
    splitS q T 0 b = splitH q T 0 b := by
  have hrow : ∀ D ≤ b, (splitRowSum q 0 b D : R) = (D : R) + 1 := fun D hD ↦ by
    simp only [splitRowSum, hD, ↓reduceIte]; by_cases h0 : D = 0
    · subst h0; simp
    · simp [show ¬ D ≤ 0 by omega]
  rw [show splitS q T 0 b = (1 - T) * (∑ D ∈ Finset.range b, T ^ D * ((D : R) + 1)) +
        T ^ b * ((b : R) + 1) by
      dsimp only [splitS]; rw [zero_add, Finset.sum_range_succ, Finset.mul_sum]
      simp only [↓reduceIte, hrow b le_rfl]; congr 1
      exact Finset.sum_congr rfl fun D hD ↦ by
        have := Finset.mem_range.mp hD
        simp only [show D ≠ b by omega, ↓reduceIte, mul_zero, sub_zero, hrow D (by omega)]; ring,
    one_sub_mul_sum_add_top T (fun D : ℕ ↦ (D : R) + 1) b, splitH, Finset.sum_range_zero, zero_add,
    pow_zero, one_mul, Nat.sub_zero, Finset.sum_range_succ', pow_zero, Nat.cast_zero, zero_add,
    add_comm 1]
  congr 1; exact Finset.sum_congr rfl fun D _ ↦ by push_cast; ring

private theorem splitS_pos {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q) (T : R) {m b : ℕ}
    (hm : 1 ≤ m) (hmb : m ≤ b) :
    splitS q T m b = splitH q T m b - T * splitH q T (m - 1) b := by
  have hqsub : ((q - 1 : ℕ) : R) = (q : R) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
  have hqpow : ∀ k, 1 ≤ k → (q : R) ^ k = (q : R) * (q : R) ^ (k - 1) := fun k hk ↦ by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  let A : ℕ → R := fun D ↦ (splitRowSum q m b D : R)
  let A' : ℕ → R := fun D ↦ (splitRowSum q (m - 1) (b - 1) D : R)
  let C : ℕ → R := fun D ↦
    if D ≤ m then (q : R) ^ D
    else if D ≤ b then (q : R) ^ m + ((D - m : ℕ) : R) * ((q : R) - 1) * (q : R) ^ (m - 1)
    else ((b - m + 1 : ℕ) : R) * ((q : R) - 1) * (q : R) ^ (m - 1)
  have hC_eq : ∀ D, 0 < D → D < m + b → A D - (q : R) * A' (D - 1) = C D := fun D hD0 hD ↦ by
    simp only [A, A', C, splitRowSum]
    by_cases hDm : D ≤ m
    · simp only [hDm, show D - 1 ≤ m - 1 by omega, ↓reduceIte, show D - 1 + 1 = D by omega]
      push_cast; rw [hqpow D (by omega)]; ring
    · simp only [hDm, ↓reduceIte]; by_cases hDb : D ≤ b
      · simp only [hDb, show ¬ D - 1 ≤ m - 1 by omega, show D - 1 ≤ b - 1 by omega, ↓reduceIte,
          show D - 1 - (m - 1) = D - m by omega, show D - 1 + 1 = D by omega]
        by_cases hm1 : m = 1
        · subst hm1; simp [hqsub]; ring
        · push_cast; rw [hqsub, Nat.cast_sub hm, Nat.cast_one, hqpow m hm, hqpow (m - 1) (by omega)]
          ring
      · simp only [hDb, show ¬ D - 1 ≤ m - 1 by omega, show ¬ D - 1 ≤ b - 1 by omega, ↓reduceIte]
        rw [show b - 1 - (m - 1) = b - m by omega,
          show m - 1 + (b - 1) - (D - 1) + 1 = m + b - D by omega,
          show m + b - D + 1 = (m + b - D) + 1 by omega]; push_cast
        rw [hqsub, hqpow (m - 1) (by omega)]; ring
  have hstep : splitS q T m b =
      (1 - T) * (∑ D ∈ Finset.range (m + b), T ^ D * C D) + T ^ (m + b) * C (m + b) := by
    dsimp only [splitS]; rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    change _ + T ^ (m + b) * A (m + b) = _
    rw [show A (m + b) = C (m + b) by
      simp only [A, C, splitRowSum, show ¬ m + b ≤ m by omega, show ¬ m + b ≤ b by omega,
        ↓reduceIte, Nat.sub_self, zero_add, mul_one]; push_cast; rw [hqsub]]; congr 1
    set N := m + b - 1; have hmb1 : m + b = N + 1 := by omega
    rw [show ∑ D ∈ Finset.range (m + b), T ^ D * (if D = m + b then A D else (1 - T) *
          (A D - (q : R) * T * if m = 0 then 0 else if D ≤ m - 1 + (b - 1) then A' D else 0)) =
        (1 - T) * ((∑ D ∈ Finset.range (m + b), T ^ D * A D) -
          ∑ D ∈ Finset.range N, T ^ (D + 1) * ((q : R) * A' D)) by
      rw [mul_sub, Finset.mul_sum (a := 1 - T), Finset.mul_sum (a := 1 - T), hmb1,
        Finset.sum_range_succ, Finset.sum_range_succ, add_sub_right_comm, ← Finset.sum_sub_distrib,
        show T ^ N * (if N = N + 1 then A N else (1 - T) * (A N - (q : R) * T *
            if m = 0 then 0 else if N ≤ m - 1 + (b - 1) then A' N else 0)) =
          (1 - T) * (T ^ N * A N) by
          simp only [show N ≠ N + 1 by omega, show m ≠ 0 by omega,
            show ¬ N ≤ m - 1 + (b - 1) by omega, ↓reduceIte]; ring]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦ by
        have := Finset.mem_range.mp hx; simp only [show x ≠ N + 1 by omega, show m ≠ 0 by omega,
          show x ≤ m - 1 + (b - 1) by omega, ↓reduceIte, pow_succ]; ring]
    congr 1; rw [hmb1, Finset.sum_range_succ', Finset.sum_range_succ', add_sub_right_comm,
      ← Finset.sum_sub_distrib, show A 0 = 1 by simp [A, splitRowSum], show C 0 = 1 by simp [C]]
    congr 1; exact Finset.sum_congr rfl fun D hD ↦ by
      have := Finset.mem_range.mp hD; rw [← hC_eq (D + 1) (by omega) (by omega)]; simp; ring
  rw [hstep, one_sub_mul_sum_add_top T C (m + b), show C 0 = 1 by simp [C],
    show m + b = (b + 1) + (m - 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range (m - 1)) (fun x _ ↦ by
      simp only [C, show ¬ b + 1 + x + 1 ≤ m by omega, show ¬ b + 1 + x + 1 ≤ b by omega,
        show ¬ b + 1 + x ≤ m by omega, show ¬ b + 1 + x ≤ b by omega, ↓reduceIte, sub_self,
        mul_zero]), add_zero, Finset.sum_range_succ]
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
  rw [show C (b + 1) - C b = -(q : R) ^ m₀ by
      simp only [C, Nat.add_sub_cancel, show ¬ b + 1 ≤ m₀ + 1 by omega, show ¬ b + 1 ≤ b by omega,
        ↓reduceIte]
      by_cases hbm : b ≤ m₀ + 1
      · obtain rfl : b = m₀ + 1 := by omega
        simp only [le_rfl, ↓reduceIte, Nat.sub_self, zero_add, Nat.cast_one, one_mul, pow_succ]
        ring
      · simp only [hbm, le_rfl, ↓reduceIte]; push_cast; rw [pow_succ]; ring,
    show b = m₀ + (b - m₀) by omega, Finset.sum_range_add,
    show ∑ D ∈ Finset.range m₀, T ^ (D + 1) * (C (D + 1) - C D) =
      (∑ k ∈ Finset.range m₀, ((q : R) * T) ^ (k + 1)) -
        T * ∑ k ∈ Finset.range m₀, ((q : R) * T) ^ k by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun D hD ↦ by
        have := Finset.mem_range.mp hD
        simp only [C, show D + 1 ≤ m₀ + 1 by omega, show D ≤ m₀ + 1 by omega, ↓reduceIte,
          mul_pow, pow_succ]; ring,
    show ∑ x ∈ Finset.range (b - m₀), T ^ (m₀ + x + 1) * (C (m₀ + x + 1) - C (m₀ + x)) =
      ((q : R) - 1) * (q : R) ^ m₀ * T ^ (m₀ + 1) * ∑ x ∈ Finset.range (b - m₀), T ^ x by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have := Finset.mem_range.mp hx
      cases x with
      | zero =>
        simp only [C, add_zero, le_rfl, show m₀ ≤ m₀ + 1 by omega, ↓reduceIte, pow_succ]; ring
      | succ x' =>
        by_cases hx' : x' = 0
        · subst hx'; simp only [C, Nat.add_sub_cancel, show ¬ m₀ + 1 + 1 ≤ m₀ + 1 by omega,
            show m₀ + 1 + 1 ≤ b by omega, le_rfl, ↓reduceIte, show m₀ + 1 + 1 - (m₀ + 1) = 1 by
              omega, Nat.cast_one, one_mul, pow_succ]; ring
        · simp only [C, Nat.add_sub_cancel, show ¬ m₀ + (x' + 1) + 1 ≤ m₀ + 1 by omega,
            show m₀ + (x' + 1) + 1 ≤ b by omega, show ¬ m₀ + (x' + 1) ≤ m₀ + 1 by omega,
            show m₀ + (x' + 1) ≤ b by omega, ↓reduceIte,
            show m₀ + (x' + 1) + 1 - (m₀ + 1) = x' + 1 by omega,
            show m₀ + (x' + 1) - (m₀ + 1) = x' by omega, Nat.cast_succ]
          rw [show m₀ + (x' + 1) + 1 = (m₀ + 1) + (x' + 1) by omega, pow_add]; ring,
    splitH, splitH, Nat.add_sub_cancel, Finset.sum_range_succ' (fun k ↦ ((q : R) * T) ^ k),
    pow_zero, show m₀ + (b - m₀) - m₀ + 1 = (b - m₀) + 1 by omega,
    show m₀ + (b - m₀) - (m₀ + 1) + 1 = b - m₀ by omega, Finset.sum_range_succ (n := b - m₀),
    mul_pow, mul_pow, pow_succ, pow_succ, pow_succ, pow_add]; ring

private theorem split_poly_sum {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q) (T : R) :
    ∀ a b : ℕ, a ≤ b →
      ∑ c ∈ Finset.range (a + 1), ((c + 1 : ℕ) : R) * T ^ c * splitS q T (a - c) b =
        splitF q T a b := by
  have hsum1 : ∀ a b : ℕ, a ≤ b → ∑ c ∈ Finset.range (a + 1), T ^ c * splitS q T (a - c) b =
      splitH q T a b := fun a ↦ by
    induction a with
    | zero => intro b _; simp [splitS_zero]
    | succ a ih =>
      intro b hab; rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
        splitS_pos hq T (Nat.succ_pos a) hab, Nat.succ_sub_one,
        show ∑ c ∈ Finset.range (a + 1), T ^ (c + 1) * splitS q T (a + 1 - (c + 1)) b =
          T * ∑ c ∈ Finset.range (a + 1), T ^ c * splitS q T (a - c) b by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
            rw [pow_succ', Nat.succ_sub_succ]; ring, ih b (by omega)]; ring
  intro a; induction a with
  | zero => intro b _; simp [splitS_zero, splitH, splitF]
  | succ a ih =>
    intro b hab
    rw [show ∑ c ∈ Finset.range (a + 2), ((c + 1 : ℕ) : R) * T ^ c * splitS q T (a + 1 - c) b =
        (∑ c ∈ Finset.range (a + 2), T ^ c * splitS q T (a + 1 - c) b) +
          T * ∑ c ∈ Finset.range (a + 1), ((c + 1 : ℕ) : R) * T ^ c * splitS q T (a - c) b by
        rw [Finset.sum_range_succ' (fun c ↦ ((c + 1 : ℕ) : R) * T ^ c * splitS q T (a + 1 - c) b),
          Finset.sum_range_succ' (fun c ↦ T ^ c * splitS q T (a + 1 - c) b), Finset.mul_sum,
          show ∑ c ∈ Finset.range (a + 1),
              ((c + 1 + 1 : ℕ) : R) * T ^ (c + 1) * splitS q T (a + 1 - (c + 1)) b =
            (∑ c ∈ Finset.range (a + 1), T ^ (c + 1) * splitS q T (a + 1 - (c + 1)) b) +
              ∑ c ∈ Finset.range (a + 1), T * (((c + 1 : ℕ) : R) * T ^ c * splitS q T (a - c) b) by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by
              rw [Nat.succ_sub_succ, pow_succ', Nat.cast_succ, Nat.cast_succ]; ring]
        simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.cast_one]; ring,
      hsum1 (a + 1) b hab, ih b (by omega)]
    have hsub := splitF_sub_mul_eq_splitH q T (Nat.succ_pos a) hab
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsub; linear_combination -hsub

private abbrev diag2B (U : UnramifiedQuadEtale O F O_E E) (a b : ℕ) : Matrix (Fin 2) (Fin 2) O_E :=
  Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]

private abbrev SplitIdx (U : UnramifiedQuadEtale O F O_E E) (a b : ℕ) :=
  Σ c : Fin (a + 1), Fin (c.1 + 1) × Σ Dtot : Fin (a + b - c.1 + 1),
    Σ d₁ : Fin (Dtot.1 + 1), ValidPair U (a - c.1) b d₁.1 (Dtot.1 - d₁.1)

private def splitZeroPred (U : UnramifiedQuadEtale O F O_E E) (a b c D d₁ : ℕ)
    (p : QuotO U d₁ × QuotO U (D - d₁)) : Prop :=
  c < a ∧ splitFactorCond U (a - c - 1) (b - 1) d₁ (D - d₁)
    (liftQuotO U d₁ p.1) (liftQuotO U (D - d₁) p.2)

private noncomputable def splitTerm (U : UnramifiedQuadEtale O F O_E E) (T : Polynomial ℤ)
    (a b c D d₁ : ℕ) (p : QuotO U d₁ × QuotO U (D - d₁)) : Polynomial ℤ := by
  classical
  exact T ^ (c + D) * if c + D = a + b then 1
    else if splitZeroPred U a b c D d₁ p then
      (1 - T) * (1 - Polynomial.C (U.resCard : ℤ) * T) else 1 - T

private theorem splitPairMat_quadNorm_det (U : UnramifiedQuadEtale O F O_E E)
    (eO : O_E ≃⋆ₐ[O] SwapProd O) (M₁ M₂ : Matrix (Fin 2) (Fin 2) O) :
    U.quadNormInt (splitPairMat eO M₁ M₂).det = M₁.det * M₂.det := by
  have h := congrArg (splitFstHom eO) (U.algebraMap_O_OE_quadNormInt (splitPairMat eO M₁ M₂).det)
  rw [splitFstHom_alg] at h
  change U.quadNormInt _ =
    (eO ((splitPairMat eO M₁ M₂).det * star (splitPairMat eO M₁ M₂).det)).fst at h
  rw [map_mul, map_star, SwapProd.fst_mul, SwapProd.fst_star] at h
  rw [h, show (eO (splitPairMat eO M₁ M₂).det).fst = M₁.det from by
      change splitFstHom eO _ = _; simp [Matrix.det_fin_two, splitPairMat, splitFstHom_symm],
    show (eO (splitPairMat eO M₁ M₂).det).snd = M₂.det from by
      change splitSndHom eO _ = _; simp [Matrix.det_fin_two, splitPairMat, splitSndHom_symm]]

private noncomputable def splitGmat (U : UnramifiedQuadEtale O F O_E E)
    (eO : O_E ≃⋆ₐ[O] SwapProd O) {a b : ℕ} (q : SplitIdx U a b) : Matrix (Fin 2) (Fin 2) O_E :=
  splitPairMat eO (hnf2 U.ϖ q.2.1.1 q.2.2.2.1.1 (liftQuotO U q.2.2.2.1.1 q.2.2.2.2.1.1))
    (hnf2 U.ϖ (q.1.1 - q.2.1.1) (q.2.2.1.1 - q.2.2.2.1.1)
      (liftQuotO U (q.2.2.1.1 - q.2.2.2.1.1) q.2.2.2.2.1.2))

private theorem splitGmat_factor (U : UnramifiedQuadEtale O F O_E E) (eO : O_E ≃⋆ₐ[O] SwapProd O)
    {a b : ℕ} (q : SplitIdx U a b) :
    ∃ A : Matrix (Fin 2) (Fin 2) O, (splitPairMat eO A Aᵀ).IsHermitian ∧
      (splitGmat U eO q)ᴴ * splitPairMat eO A Aᵀ * splitGmat U eO q = diag2B U a b := by
  rcases q with ⟨c, c₁, Dtot, d₁, p⟩
  obtain ⟨A, hA⟩ := (split_hnf2_factor_iff U (a := a) (b := b) (c₁ := c₁.1) (d₁ := d₁.1)
    (c₂ := c.1 - c₁.1) (d₂ := Dtot.1 - d₁.1) (liftQuotO U d₁.1 p.1.1)
    (liftQuotO U (Dtot.1 - d₁.1) p.1.2)).mpr
    ⟨by omega, by rw [show c₁.1 + (c.1 - c₁.1) = c.1 by omega]
                  exact p.2 _ _ (mk_liftQuotO U _ _) (mk_liftQuotO U _ _)⟩
  have hB_pair : splitPairMat eO (Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b])
      (Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b]) = diag2B U a b := Matrix.ext fun i j ↦ split_ext eO
    (by fin_cases i <;> fin_cases j <;> simp [diag2B, splitPairMat, splitFstHom_symm,
      splitFstHom_alg])
    (by fin_cases i <;> fin_cases j <;> simp [diag2B, splitPairMat, splitSndHom_symm,
      splitSndHom_alg])
  refine ⟨A, by rw [Matrix.IsHermitian, splitPairMat_conjTranspose, Matrix.transpose_transpose], ?_⟩
  dsimp only [splitGmat]; rw [splitPairMat_conjTranspose, splitPairMat_mul, splitPairMat_mul, hA]
  have hAT := congrArg Matrix.transpose hA
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.diagonal_transpose] at hAT; rw [hAT, hB_pair]

private theorem split_toDiv_bijective (U : UnramifiedQuadEtale O F O_E E)
    (eO : O_E ≃⋆ₐ[O] SwapProd O) {a b : ℕ} :
    Function.Bijective (fun q : SplitIdx U a b ↦
      (⟨LinearMap.range ((splitGmat U eO q).map
          (QuotOE.mk U (hermDetVal U (diag2B U a b) + 1)))ᵀ.mulVecLin,
        (isDivisorSublattice_iff U (diag2B U a b) _).mpr (by
          rcases splitGmat_factor U eO q with ⟨A, hAh, hfac⟩
          exact ⟨splitGmat U eO q, splitPairMat eO A Aᵀ, hAh, hfac, rfl⟩)⟩ :
        DivisorSublattice U (diag2B U a b))) := by
  have hB := diag2_isHermitian U (U.ϖ ^ a) (U.ϖ ^ b)
  have hvalB := diag2_hermDetVal U a b; have hdetB := diag2_hermDetInt_ne U a b
  refine ⟨fun q₁ q₂ heq ↦ ?_, fun M ↦ ?_⟩
  · rcases splitGmat_factor U eO q₁ with ⟨A₁, hA₁, hfac₁⟩
    rcases splitGmat_factor U eO q₂ with ⟨A₂, hA₂, hfac₂⟩
    obtain ⟨u, hu, _⟩ := divisorSublattice_coset_unique U hB hdetB hA₁ hfac₁ hA₂ hfac₂
      (congrArg Subtype.val heq)
    obtain ⟨hc1, hd1, hdiv1⟩ := (gl_mul_hnf2_eq_iff U.hϖ).mp
      ⟨Matrix.GeneralLinearGroup.map (splitFstHom eO) u, by
        simpa [splitGmat, Matrix.map_mul, splitPairMat_map_fst] using
          congrArg (Matrix.map · (splitFstHom eO)) hu.symm⟩
    obtain ⟨hc2, hd2, hdiv2⟩ := (gl_mul_hnf2_eq_iff U.hϖ).mp
      ⟨Matrix.GeneralLinearGroup.map (splitSndHom eO) u, by
        simpa [splitGmat, Matrix.map_mul, splitPairMat_map_snd] using
          congrArg (Matrix.map · (splitSndHom eO)) hu.symm⟩
    rcases q₁ with ⟨⟨c₁, hc₁⟩, ⟨c₁a, hc₁a⟩, ⟨D₁, hD₁⟩, ⟨d₁a, hd₁a⟩, ⟨⟨y₁a, y₁b⟩, hy₁⟩⟩
    rcases q₂ with ⟨⟨c₂, hc₂⟩, ⟨c₂a, hc₂a⟩, ⟨D₂, hD₂⟩, ⟨d₂a, hd₂a⟩, ⟨⟨y₂a, y₂b⟩, hy₂⟩⟩
    dsimp only at hc₁a hD₁ hd₁a hc₂a hD₂ hd₂a hc1 hd1 hdiv1 hc2 hd2 hdiv2
    obtain rfl : c₁ = c₂ := by omega
    subst hc1
    obtain rfl : D₁ = D₂ := by omega
    subst hd1
    obtain rfl : y₁a = y₂a := by
      rw [← mk_liftQuotO U d₁a y₁a, ← mk_liftQuotO U d₁a y₂a]
      exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdiv1)).symm
    obtain rfl : y₁b = y₂b := by
      rw [← mk_liftQuotO U (D₁ - d₁a) y₁b, ← mk_liftQuotO U (D₁ - d₁a) y₂b]
      exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdiv2)).symm
    rfl
  · obtain ⟨hB₀, hG₀, hM₀⟩ := divisorSublattice_witness_spec M; set G := divisorSublatticeMat M
    have hG_pair : G = splitPairMat eO (G.map (splitFstHom eO)) (G.map (splitSndHom eO)) :=
      Matrix.ext fun i j ↦ split_ext eO
        (by simp [splitPairMat, splitFstHom_symm]) (by simp [splitPairMat, splitSndHom_symm])
    have hdet12 : (G.map (splitFstHom eO)).det * (G.map (splitSndHom eO)).det ≠ 0 := by
      rw [← splitPairMat_quadNorm_det U eO, ← hG_pair]
      exact fun h0 ↦ hdetB (by rw [hermDetInt_mul_factor U hB hB₀ hG₀, h0, zero_mul])
    obtain ⟨u₁, c₁, d₁, x₁, hu₁⟩ := exists_gl_mul_hnf2 U.hϖ (left_ne_zero_of_mul hdet12)
    obtain ⟨u₂, c₂, d₂, x₂, hu₂⟩ := exists_gl_mul_hnf2 U.hϖ (right_ne_zero_of_mul hdet12)
    let u := splitPairGL eO u₁ u₂
    have huG : u.val * G = splitPairMat eO (hnf2 U.ϖ c₁ d₁ x₁) (hnf2 U.ϖ c₂ d₂ x₂) := by
      rw [hG_pair]; dsimp only [u, splitPairGL]; rw [splitPairMat_mul, hu₁, hu₂]
    let B₁' := u.invᴴ * divisorSublatticeHerm M * u.inv
    have hB₁' : B₁'.IsHermitian := by
      change (u.invᴴ * divisorSublatticeHerm M * u.inv)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hB₀.eq, ← Matrix.mul_assoc]
    have hfac₁ : (splitPairMat eO (hnf2 U.ϖ c₁ d₁ x₁) (hnf2 U.ϖ c₂ d₂ x₂))ᴴ * B₁' *
        splitPairMat eO (hnf2 U.ϖ c₁ d₁ x₁) (hnf2 U.ϖ c₂ d₂ x₂) = diag2B U a b := by
      rw [← huG, Matrix.conjTranspose_mul, show Gᴴ * u.valᴴ * B₁' * (u.val * G) =
        Gᴴ * ((u.inv * u.val)ᴴ * divisorSublatticeHerm M * (u.inv * u.val)) * G by
          simp only [B₁', Matrix.conjTranspose_mul, Matrix.mul_assoc],
        u.inv_val, Matrix.conjTranspose_one, one_mul, Matrix.mul_one, hG₀]
    have hA_eq : (hnf2 U.ϖ c₂ d₂ x₂)ᵀ * (B₁'.map (splitFstHom eO)) * hnf2 U.ϖ c₁ d₁ x₁ =
        Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b] := by
      have h := congrArg (Matrix.map · (splitFstHom eO)) hfac₁
      rw [splitPairMat_conjTranspose, Matrix.map_mul, Matrix.map_mul, splitPairMat_map_fst,
        splitPairMat_map_fst] at h
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [diag2B, splitFstHom_alg]
    obtain ⟨hc, hcond⟩ := (split_hnf2_factor_iff U x₁ x₂).mp ⟨B₁'.map (splitFstHom eO), hA_eq⟩
    have hcd : c₁ + c₂ + (d₁ + d₂) ≤ a + b := by
      have hle := divisorExp_le_hermDetVal U M hB hdetB
      rw [divisorExp_eq U M hB hdetB hB₁' hfac₁ (by
          rw [hM₀, ← huG]; exact (range_mul_gl_eq U u G).symm),
        hvalB, splitPairMat_quadNorm_det U eO, hnf2_det, hnf2_det, ← pow_add, ← pow_add, ← pow_add,
        valO_pow, valO_varpi, mul_one] at hle; omega
    let q : SplitIdx U a b := ⟨⟨c₁ + c₂, by omega⟩, ⟨c₁, by dsimp only; omega⟩,
      ⟨d₁ + d₂, by dsimp only; omega⟩, ⟨d₁, by dsimp only; omega⟩,
      ⟨⟨QuotO.mk U d₁ x₁, QuotO.mk U (d₁ + d₂ - d₁) x₂⟩, fun w₁ w₂ hw₁ hw₂ ↦
        (splitFactorCond_mod U hw₁ hw₂).mpr (by simpa [Nat.add_sub_cancel_left] using hcond)⟩⟩
    refine ⟨q, Subtype.ext ?_⟩
    change LinearMap.range ((splitGmat U eO q).map _)ᵀ.mulVecLin = M.1
    rw [hM₀, ← range_mul_gl_eq U u G, huG]
    obtain ⟨w₁, hw₁⟩ := (gl_mul_hnf2_eq_iff U.hϖ (c₁ := c₁) (d₁ := d₁) (c₂ := c₁) (d₂ := d₁)
      (x₁ := liftQuotO U d₁ (QuotO.mk U d₁ x₁)) (x₂ := x₁)).mpr ⟨rfl, rfl,
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (mk_liftQuotO U d₁ _).symm)⟩
    have hw₂_dvd : U.ϖ ^ d₂ ∣
        x₂ - liftQuotO U (d₁ + d₂ - d₁) (QuotO.mk U (d₁ + d₂ - d₁) x₂) := by
      have h := Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq.mp (mk_liftQuotO U (d₁ + d₂ - d₁) (QuotO.mk U (d₁ + d₂ - d₁) x₂)).symm)
      simpa [Nat.add_sub_cancel_left] using h
    obtain ⟨w₂, hw₂⟩ := (gl_mul_hnf2_eq_iff U.hϖ (c₁ := c₂) (d₁ := d₂) (c₂ := c₂) (d₂ := d₂)
      (x₁ := liftQuotO U (d₁ + d₂ - d₁) (QuotO.mk U (d₁ + d₂ - d₁) x₂)) (x₂ := x₂)).mpr
      ⟨rfl, rfl, hw₂_dvd⟩
    rw [← show (splitPairGL eO w₁ w₂).val * splitGmat U eO q =
        splitPairMat eO (hnf2 U.ϖ c₁ d₁ x₁) (hnf2 U.ϖ c₂ d₂ x₂) by
      dsimp only [splitPairGL, splitGmat, q]; rw [splitPairMat_mul, hw₁]; congr 1
      simpa [Nat.add_sub_cancel_left] using hw₂]
    exact (range_mul_gl_eq U (splitPairGL eO w₁ w₂) _).symm

private theorem split_inner_sum (U : UnramifiedQuadEtale O F O_E E) {a b : ℕ} (hab : a ≤ b)
    (c : Fin (a + 1)) (T : Polynomial ℤ)
    [∀ (Dtot d₁ : ℕ), Fintype (ValidPair U (a - c.1) b d₁ (Dtot - d₁))] :
    ∑ r : Fin (c.1 + 1) × Σ Dtot : Fin (a + b - c.1 + 1), Σ d₁ : Fin (Dtot.1 + 1),
        ValidPair U (a - c.1) b d₁.1 (Dtot.1 - d₁.1),
      splitTerm U T a b c.1 r.2.1.1 r.2.2.1.1 r.2.2.2.1 =
      ((c.1 + 1 : ℕ) : Polynomial ℤ) * T ^ c.1 * splitS U.resCard T (a - c.1) b := by
  classical
  have hqC : Polynomial.C (U.resCard : ℤ) = (U.resCard : Polynomial ℤ) := by simp
  rw [Fintype.sum_prod_type]
  have hconst := Finset.sum_const (s := (Finset.univ : Finset (Fin (c.1 + 1))))
    (∑ y : Σ Dtot : Fin (a + b - c.1 + 1), Σ d₁ : Fin (Dtot.1 + 1),
      ValidPair U (a - c.1) b d₁.1 (Dtot.1 - d₁.1), splitTerm U T a b c.1 y.1.1 y.2.1.1 y.2.2.1)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst
  rw [hconst, mul_assoc]; congr 1
  rw [Fintype.sum_sigma, splitS, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun Dtot ↦ ∑ r : Σ d₁ : Fin (Dtot + 1),
      ValidPair U (a - c.1) b d₁.1 (Dtot - d₁.1), splitTerm U T a b c.1 Dtot r.1.1 r.2.1),
    show a + b - c.1 + 1 = a - c.1 + b + 1 by omega]
  refine Finset.sum_congr rfl fun Dtot hDtot ↦ ?_
  have hDtot' : Dtot ≤ a - c.1 + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hDtot)
  have hpow : T ^ (c.1 + Dtot) = T ^ c.1 * T ^ Dtot := pow_add T c.1 Dtot
  rw [Fintype.sum_sigma]
  by_cases htop : Dtot = a - c.1 + b
  · have htop' : c.1 + Dtot = a + b := by omega
    simp_rw [show ∀ (d₁ : Fin (Dtot + 1)) (p : ValidPair U (a - c.1) b d₁.1 (Dtot - d₁.1)),
      splitTerm U T a b c.1 Dtot d₁.1 p.1 = T ^ (c.1 + Dtot) from fun _ _ ↦ by
        simp [splitTerm, htop']]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      card_splitFactorCond U (by omega : a - c.1 ≤ b)]
    rw [Fin.sum_univ_eq_sum_range (fun d₁ ↦ (splitCount U.resCard (a - c.1) b d₁ (Dtot - d₁) :
        Polynomial ℤ) * T ^ (c.1 + Dtot)), ← Finset.sum_mul, ← Nat.cast_sum,
      sum_splitCount (by omega), hpow]; simp only [htop, le_rfl, ↓reduceIte]; ring
  · have htop' : c.1 + Dtot ≠ a + b := by omega
    have hd1_sum : ∀ d₁ : Fin (Dtot + 1),
        ∑ p : ValidPair U (a - c.1) b d₁.1 (Dtot - d₁.1), splitTerm U T a b c.1 Dtot d₁.1 p.1 =
          T ^ (c.1 + Dtot) * (1 - T) *
            ((splitCount U.resCard (a - c.1) b d₁.1 (Dtot - d₁.1) : Polynomial ℤ) -
              (U.resCard : Polynomial ℤ) * T * if a - c.1 = 0 then 0
                else (splitCount U.resCard (a - c.1 - 1) (b - 1) d₁.1 (Dtot - d₁.1) :
                  Polynomial ℤ)) := fun d₁ ↦ by
      simp_rw [show ∀ p : ValidPair U (a - c.1) b d₁.1 (Dtot - d₁.1),
          splitTerm U T a b c.1 Dtot d₁.1 p.1 = T ^ (c.1 + Dtot) * (1 - T) -
            if splitZeroPred U a b c.1 Dtot d₁.1 p.1 then
              T ^ (c.1 + Dtot) * (1 - T) * ((U.resCard : Polynomial ℤ) * T) else 0 from fun p ↦ by
          by_cases h0 : splitZeroPred U a b c.1 Dtot d₁.1 p.1
          · simp [splitTerm, htop', h0, hqC]; ring
          · simp [splitTerm, htop', h0],
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, card_splitFactorCond U (by omega : a - c.1 ≤ b), Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      by_cases hm0 : a - c.1 = 0
      · simp [hm0, splitZeroPred, show ¬ c.1 < a by omega]; ring
      · simp only [hm0, ↓reduceIte]
        have hcard0 : (Finset.univ.filter fun p : ValidPair U (a - c.1) b d₁.1 (Dtot - d₁.1) ↦
              splitZeroPred U a b c.1 Dtot d₁.1 p.1).card =
            splitCount U.resCard (a - c.1 - 1) (b - 1) d₁.1 (Dtot - d₁.1) := by
          rw [← card_splitFactorCond U (by omega : a - c.1 - 1 ≤ b - 1) d₁.1 (Dtot - d₁.1),
            ← Nat.card_congr (⟨fun ⟨⟨p, _⟩, ⟨_, h⟩⟩ ↦ ⟨p, fun x₁ x₂ hx₁ hx₂ ↦
              (splitFactorCond_mod U (hx₁.trans (mk_liftQuotO U _ _).symm)
                (hx₂.trans (mk_liftQuotO U _ _).symm)).mpr h⟩,
             fun ⟨p, hp⟩ ↦ ⟨⟨p, fun x₁ x₂ hx₁ hx₂ ↦ by
                rcases hp x₁ x₂ hx₁ hx₂ with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, ⟨w₃, hw₃⟩⟩
                have hm : U.ϖ * U.ϖ ^ (a - c.1 - 1) = U.ϖ ^ (a - c.1) := by
                  rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                have hb : U.ϖ * U.ϖ ^ (b - 1) = U.ϖ ^ b := by
                  rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                exact ⟨⟨U.ϖ * w₁, by linear_combination U.ϖ * hw₁ - x₁ * hm⟩,
                  ⟨U.ϖ * w₂, by linear_combination U.ϖ * hw₂ - x₂ * hm⟩,
                  ⟨U.ϖ * w₃, by linear_combination U.ϖ * hw₃ - hb - x₁ * x₂ * hm⟩⟩⟩,
                ⟨by omega, hp _ _ (mk_liftQuotO U _ _) (mk_liftQuotO U _ _)⟩⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩ : { p : ValidPair U (a - c.1) b d₁.1 (Dtot - d₁.1) //
                splitZeroPred U a b c.1 Dtot d₁.1 p.1 } ≃
              ValidPair U (a - c.1 - 1) (b - 1) d₁.1 (Dtot - d₁.1)),
            Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [hcard0]; ring
    simp_rw [hd1_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun d₁ ↦ (splitCount U.resCard (a - c.1) b d₁ (Dtot - d₁) :
          Polynomial ℤ)), ← Nat.cast_sum, sum_splitCount (by omega)]
    simp only [htop, hDtot', ↓reduceIte]
    by_cases hm0 : a - c.1 = 0
    · simp [hm0, hpow]; ring
    · simp only [hm0, ↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun d₁ ↦
          (splitCount U.resCard (a - c.1 - 1) (b - 1) d₁ (Dtot - d₁) : Polynomial ℤ)),
        ← Nat.cast_sum, sum_splitCount (by omega), hpow]
      by_cases hle : Dtot ≤ a - c.1 - 1 + (b - 1) <;>
        simp only [hle, ↓reduceIte, Nat.cast_zero] <;> ring

private theorem split_term_eq (U : UnramifiedQuadEtale O F O_E E) (hsplit : U.quadSign = 1)
    (eO : O_E ≃⋆ₐ[O] SwapProd O) {a b : ℕ} (hab : a ≤ b) (q : SplitIdx U a b)
    (M : DivisorSublattice U (diag2B U a b))
    (hM : M.1 = LinearMap.range ((splitGmat U eO q).map
      (QuotOE.mk U (hermDetVal U (diag2B U a b) + 1)))ᵀ.mulVecLin) :
    splitTerm U (Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X) a b
        q.1.1 q.2.2.1.1 q.2.2.2.1.1 q.2.2.2.2.1 =
      (Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X) ^ divisorExp U _ M *
        ∏ j ∈ Finset.Ico 2 (2 * 2 - divisorResRank U _ M),
          (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X) := by
  have hB := diag2_isHermitian U (U.ϖ ^ a) (U.ϖ ^ b)
  have hvalB := diag2_hermDetVal U a b; have hdetB := diag2_hermDetInt_ne U a b
  rcases splitGmat_factor U eO q with ⟨A, hAh, hfac⟩; set B' := splitPairMat eO A Aᵀ
  have hdetB' : B'.det ≠ 0 := fun h0 ↦ hdetB (by
    rw [hermDetInt_mul_factor U hB hAh hfac, (hermDetInt_eq_zero_iff U hAh).mpr h0, mul_zero])
  have hexp : divisorExp U _ M = q.1.1 + q.2.2.1.1 := by
    rw [divisorExp_eq U M hB hdetB hAh hfac hM]; dsimp only [splitGmat]
    rw [splitPairMat_quadNorm_det U eO, hnf2_det, hnf2_det, ← pow_add, ← pow_add, ← pow_add,
      valO_pow, valO_varpi, mul_one]; have := q.2.1.2; have := q.2.2.2.1.2; omega
  have hrank_eq := divisorResRank_eq U M hB hdetB hAh hfac hM
  obtain ⟨hle, h2, h0_iff⟩ := denomExpQuot_two_cases U hAh hdetB'
  have hvalB' : hermDetVal U B' = a + b - (q.1.1 + q.2.2.1.1) := by
    have h1 := hermDetVal_eq_divisorExp_add U M hB hdetB
    obtain ⟨u, _, hBu⟩ := divisorSublattice_coset_unique U hB hdetB
      (divisorSublattice_witness_spec M).1 (divisorSublattice_witness_spec M).2.1
      hAh hfac ((divisorSublattice_witness_spec M).2.2.symm.trans hM)
    rw [hvalB, hBu, hermDetVal_conj_gl U u hAh, hexp] at h1; omega
  have h2iff : divisorResRank U _ M = 2 ↔ q.1.1 + q.2.2.1.1 = a + b := by
    rw [hrank_eq, h2, hvalB']; have := q.2.2.1.2; omega
  have h0iff : divisorResRank U _ M = 0 ↔ splitZeroPred U a b q.1.1 q.2.2.1.1 q.2.2.2.1.1
      q.2.2.2.2.1 := by
    rw [hrank_eq]; refine h0_iff.trans ?_
    have hdvd : (∀ i j : Fin 2, algebraMap O O_E U.ϖ ∣ B' i j) ↔ ∀ i j : Fin 2, U.ϖ ∣ A i j :=
      ⟨fun h i j ↦ let ⟨w, hw⟩ := h i j; ⟨splitFstHom eO w, by
        have hw' := congrArg (splitFstHom eO) hw
        change splitFstHom eO (eO.symm ⟨A i j, A j i⟩) = _ at hw'
        rwa [splitFstHom_symm, map_mul, splitFstHom_alg] at hw'⟩,
       fun h i j ↦ let ⟨w₁, hw₁⟩ := h i j; let ⟨w₂, hw₂⟩ := h j i; ⟨eO.symm ⟨w₁, w₂⟩, split_ext eO
        (by change splitFstHom eO (eO.symm _) = _
            simp [map_mul, splitFstHom_symm, splitFstHom_alg, hw₁])
        (by change splitSndHom eO (eO.symm _) = _
            simp [map_mul, splitSndHom_symm, splitSndHom_alg, hw₂])⟩⟩
    rcases q with ⟨⟨c, hc⟩, ⟨c₁, hc₁⟩, ⟨D, hD⟩, ⟨d₁, hd₁⟩, ⟨⟨y₁, y₂⟩, hy⟩⟩
    dsimp only at hc₁ hD hd₁
    have hAfac : (hnf2 U.ϖ (c - c₁) (D - d₁) (liftQuotO U (D - d₁) y₂))ᵀ * A *
        hnf2 U.ϖ c₁ d₁ (liftQuotO U d₁ y₁) = Matrix.diagonal ![U.ϖ ^ a, U.ϖ ^ b] := by
      have h := congrArg (Matrix.map · (splitFstHom eO)) hfac
      dsimp only [splitGmat] at h
      rw [splitPairMat_conjTranspose, splitPairMat_mul, splitPairMat_mul, splitPairMat_map_fst] at h
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [diag2B, splitFstHom_alg]
    have h0 := split_hnf2_resRank_zero_iff U (c₁ := c₁) (d₁ := d₁) (c₂ := c - c₁) (d₂ := D - d₁)
      hab hAfac
    rw [show c₁ + (c - c₁) = c by omega] at h0; exact hdvd.trans h0
  set T : Polynomial ℤ := Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X
  rw [hexp, eulerFactor_two U _ (hrank_eq ▸ hle)]
  by_cases htop : q.1.1 + q.2.2.1.1 = a + b
  · simp [splitTerm, htop, h2iff.mpr htop]
  · simp only [mt h2iff.mp htop, ↓reduceIte]
    by_cases h0 : splitZeroPred U a b q.1.1 q.2.2.1.1 q.2.2.2.1.1 q.2.2.2.2.1
    · have hr0 := h0iff.mpr h0
      simp only [splitTerm, htop, h0, ↓reduceIte, show divisorResRank U _ M ≠ 1 by omega, hsplit,
        one_mul]
      congr 1; congr 1
      rw [show ((U.resCard : ℤ) ^ 3) = (U.resCard : ℤ) * (U.resCard : ℤ) ^ 2 by ring, map_mul,
        mul_assoc]
    · have hr1 : divisorResRank U _ M = 1 := by
        have := mt h0iff.mp h0; have := mt h2iff.mp htop; omega
      simp [splitTerm, htop, h0, hr1, T]

/-- Exact closed form of `siegelPoly U B` for rank `n = 2` on `diag(ϖ^a, ϖ^b)` (`a ≤ b`)
in the split case (`U.quadSign = 1`). -/
theorem siegelPoly_two_diag_pow_split (U : UnramifiedQuadEtale O F O_E E)
    (hsplit : U.quadSign = 1) {a b : ℕ} (hab : a ≤ b) :
    siegelPoly U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]) =
      siegelPolyTwo 1 U.resCard a b := by
  classical
  obtain ⟨eO, _, _⟩ := U.split_compat hsplit
  let toDiv : SplitIdx U a b → DivisorSublattice U (diag2B U a b) := fun q ↦
    ⟨LinearMap.range ((splitGmat U eO q).map
        (QuotOE.mk U (hermDetVal U (diag2B U a b) + 1)))ᵀ.mulVecLin,
      (isDivisorSublattice_iff U (diag2B U a b) _).mpr (by
        rcases splitGmat_factor U eO q with ⟨A, hAh, hfac⟩
        exact ⟨splitGmat U eO q, splitPairMat eO A Aᵀ, hAh, hfac, rfl⟩)⟩
  let _ : Finite (DivisorSublattice U (diag2B U a b)) := finite_divisorSublattice U (diag2B U a b)
  let _ : Fintype (DivisorSublattice U (diag2B U a b)) := Fintype.ofFinite _
  let _ : ∀ (m b' d₁ d₂ : ℕ), Fintype (ValidPair U m b' d₁ d₂) := fun _ _ _ _ ↦ Fintype.ofFinite _
  set T : Polynomial ℤ := Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X
  rw [show Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)] = diag2B U a b
      from rfl, siegelPoly_eq_sum U (diag2B U a b),
    ← Fintype.sum_equiv (Equiv.ofBijective toDiv (split_toDiv_bijective U eO))
      (fun q : SplitIdx U a b ↦ splitTerm U T a b q.1.1 q.2.2.1.1 q.2.2.2.1.1 q.2.2.2.2.1) _
      (fun q ↦ split_term_eq U hsplit eO hab q (toDiv q) rfl), Fintype.sum_sigma]
  simp_rw [split_inner_sum U hab _ T]
  rw [Fin.sum_univ_eq_sum_range (fun c ↦
      ((c + 1 : ℕ) : Polynomial ℤ) * T ^ c * splitS U.resCard T (a - c) b),
    split_poly_sum U.resCard_pos T a b hab, splitF, siegelPolyTwo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (U.resCard : Polynomial ℤ) * T = Polynomial.C ((U.resCard : ℤ) ^ 3) * Polynomial.X by
      simp [T, pow_succ]; ring,
    ← show T = Polynomial.C ((1 : ℤ) * (U.resCard : ℤ) ^ 2) * Polynomial.X by simp [T]]

end SplitRankTwo

end UnitarySiegel

