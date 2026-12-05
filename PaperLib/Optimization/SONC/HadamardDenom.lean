module

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.SONC.Circuit
public import PaperLib.Optimization.SONC.MediatedSet
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conic Lifts, Supported SONC Cones, and Hadamard Denominator Bounds

Foundational conic-lift and complexity infrastructure for sums of nonnegative circuit polynomials
(SONC):

1. **Conic lifts via `2 × 2` symmetric PSD blocks and 3D rotated second-order cones**:
   `Optimization.SONC.HasPsdTwoLift`, `Optimization.SONC.HasRotatedSOCLift`, the canonical linear
   equivalence `Optimization.SONC.rotatedSOCToSymmTwo` mapping `((a, b), c)` to `[[2a, c], [c, b]]`,
   the $2 \times 2$ Sylvester characterization `Optimization.SONC.mem_psdCone_fin_two_iff`, and
   the equivalence `Optimization.SONC.hasPsdTwoLift_iff_hasRotatedSOCLift`.
2. **Supported SONC cones**: `Optimization.SONC.soncSupportedPoly` and the convex cone
   `Optimization.SONC.soncSupportedCone` of coefficient tuples representing supported SONC
   polynomials.
3. **Hadamard determinant and barycentric denominator bounds**: integer simplex-extension + Cramer's
   rule + Hadamard inequality proof of `Optimization.SONC.barycentric_denom_sq_le_hadamard` and
   `Optimization.SONC.barycentric_denom_le_hadamard`, combined with
   `Optimization.SONC.exists_medSet_of_posWeights` into
   `Optimization.SONC.exists_medSet_hadamard_bound`.
4. **Benchmark witnesses**: `Fin 2` witnesses for the `psdCone (Fin 2)` / rotated SOC
   correspondence, supported SONC membership, and the Motzkin simplex denominator bound
   `3 ^ 2 ≤ 73 ^ 3`.

## Main declarations

- `Optimization.SONC.HasPsdTwoLift`, `Optimization.SONC.HasRotatedSOCLift`,
  `Optimization.SONC.rotatedSOCToSymmTwo`, `Optimization.SONC.mem_psdCone_fin_two_iff`,
  `Optimization.SONC.rotatedSOCToSymmTwo_mem_psdCone_iff`,
  `Optimization.SONC.hasPsdTwoLift_iff_hasRotatedSOCLift`.
- `Optimization.SONC.soncSupportedPoly`, `Optimization.SONC.soncSupportedCone`,
  `Optimization.SONC.mem_soncSupportedCone_iff`, `Optimization.SONC.zero_mem_soncSupportedCone`.
- `Optimization.SONC.IsTrellis.card_le_succ`,
  `Optimization.SONC.barycentric_denom_sq_le_hadamard`,
  `Optimization.SONC.barycentric_denom_le_hadamard`,
  `Optimization.SONC.exists_medSet_hadamard_bound`.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix

namespace Optimization.SONC

/-! ### 1. Linear conic lifts via `ProperCone.psdCone (Fin 2)` and rotated SOC -/

section ConicLifts

/-- A subset `C ⊆ V` admits a `k`-block `2 × 2` PSD lift if it is the image under a linear map
`π` of `(ProperCone.psdCone (Fin 2))^k ∩ L` for a linear subspace `L`. -/
def HasPsdTwoLift {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) (k : ℕ) : Prop :=
  ∃ (L : Submodule ℝ (Fin k → Matrix.SymmFrobenius (Fin 2)))
    (π : (Fin k → Matrix.SymmFrobenius (Fin 2)) →ₗ[ℝ] V),
    C = π '' {X | X ∈ L ∧ ∀ i : Fin k, X i ∈ ProperCone.psdCone (Fin 2)}

/-- Definitional formula for `Optimization.SONC.HasPsdTwoLift`. -/
theorem hasPsdTwoLift_def {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) (k : ℕ) :
    HasPsdTwoLift C k ↔
      ∃ (L : Submodule ℝ (Fin k → Matrix.SymmFrobenius (Fin 2)))
        (π : (Fin k → Matrix.SymmFrobenius (Fin 2)) →ₗ[ℝ] V),
        C = π '' {X | X ∈ L ∧ ∀ i : Fin k, X i ∈ ProperCone.psdCone (Fin 2)} := Iff.rfl

/-- Characterization of `Optimization.SONC.HasPsdTwoLift`. -/
@[grind =]
theorem hasPsdTwoLift_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V} {k : ℕ} :
    HasPsdTwoLift C k ↔
      ∃ (L : Submodule ℝ (Fin k → Matrix.SymmFrobenius (Fin 2)))
        (π : (Fin k → Matrix.SymmFrobenius (Fin 2)) →ₗ[ℝ] V),
        C = π '' {X | X ∈ L ∧ ∀ i : Fin k, X i ∈ ProperCone.psdCone (Fin 2)} := Iff.rfl

/-- A subset `C ⊆ V` admits a `k`-block rotated second-order cone lift if it is the image under a
linear map `π` of `(ProperCone.rotatedSecondOrderCone ℝ)^k ∩ L` for a linear subspace `L`. -/
def HasRotatedSOCLift {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) (k : ℕ) : Prop :=
  ∃ (L : Submodule ℝ (Fin k → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)))
    (π : (Fin k → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) →ₗ[ℝ] V),
    C = π '' {z | z ∈ L ∧ ∀ i : Fin k, z i ∈ ProperCone.rotatedSecondOrderCone ℝ}

/-- Definitional formula for `Optimization.SONC.HasRotatedSOCLift`. -/
theorem hasRotatedSOCLift_def {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) (k : ℕ) :
    HasRotatedSOCLift C k ↔
      ∃ (L : Submodule ℝ (Fin k → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)))
        (π : (Fin k → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) →ₗ[ℝ] V),
        C = π '' {z | z ∈ L ∧ ∀ i : Fin k, z i ∈ ProperCone.rotatedSecondOrderCone ℝ} := Iff.rfl

/-- Characterization of `Optimization.SONC.HasRotatedSOCLift`. -/
@[grind =]
theorem hasRotatedSOCLift_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V} {k : ℕ} :
    HasRotatedSOCLift C k ↔
      ∃ (L : Submodule ℝ (Fin k → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)))
        (π : (Fin k → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) →ₗ[ℝ] V),
        C = π '' {z | z ∈ L ∧ ∀ i : Fin k, z i ∈ ProperCone.rotatedSecondOrderCone ℝ} := Iff.rfl

/-- Linear isomorphism between `WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)` and `Matrix.SymmFrobenius (Fin 2)`
mapping `((a, b), c)` to the symmetric `2 × 2` matrix `[[2 * a, c], [c, b]]`. -/
noncomputable def rotatedSOCToSymmTwo :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin 2) where
  toFun z := Matrix.SymmFrobenius.ofIsSymm
    ![![2 * z.fst.fst, z.snd], ![z.snd, z.fst.snd]]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  invFun X := WithLp.toLp 2 (WithLp.toLp 2 (X.toMatrix 0 0 / 2, X.toMatrix 1 1), X.toMatrix 0 1)
  left_inv z := by
    apply (WithLp.equiv 2 (WithLp 2 (ℝ × ℝ) × ℝ)).injective
    apply Prod.ext
    · apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      ext
      · change 2 * z.fst.fst / 2 = z.fst.fst; ring
      · rfl
    · rfl
  right_inv X := by
    ext i j
    fin_cases i <;> fin_cases j
    · change 2 * (X.toMatrix 0 0 / 2) = X.toMatrix 0 0; ring
    · rfl
    · change X.toMatrix 0 1 = X.toMatrix 1 0
      exact X.toMatrix_apply_comm 0 1
    · rfl
  map_add' z₁ z₂ := by
    ext i j
    fin_cases i <;> fin_cases j
    · change 2 * (z₁.fst.fst + z₂.fst.fst) = 2 * z₁.fst.fst + 2 * z₂.fst.fst; ring
    · rfl
    · rfl
    · rfl
  map_smul' r z := by
    ext i j
    fin_cases i <;> fin_cases j
    · change 2 * (r * z.fst.fst) = r * (2 * z.fst.fst); ring
    · rfl
    · rfl
    · rfl

/-- Definitional formula for `Optimization.SONC.rotatedSOCToSymmTwo`. -/
theorem rotatedSOCToSymmTwo_def (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    rotatedSOCToSymmTwo z = Matrix.SymmFrobenius.ofIsSymm
      ![![2 * z.fst.fst, z.snd], ![z.snd, z.fst.snd]]
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl) := rfl

/-- Top-left entry of `rotatedSOCToSymmTwo z`. -/
@[simp, grind =]
theorem toMatrix_rotatedSOCToSymmTwo_00 (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    (rotatedSOCToSymmTwo z).toMatrix 0 0 = 2 * z.fst.fst := rfl

/-- Top-right entry of `rotatedSOCToSymmTwo z`. -/
@[simp, grind =]
theorem toMatrix_rotatedSOCToSymmTwo_01 (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    (rotatedSOCToSymmTwo z).toMatrix 0 1 = z.snd := rfl

/-- Bottom-left entry of `rotatedSOCToSymmTwo z`. -/
@[simp, grind =]
theorem toMatrix_rotatedSOCToSymmTwo_10 (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    (rotatedSOCToSymmTwo z).toMatrix 1 0 = z.snd := rfl

/-- Bottom-right entry of `rotatedSOCToSymmTwo z`. -/
@[simp, grind =]
theorem toMatrix_rotatedSOCToSymmTwo_11 (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    (rotatedSOCToSymmTwo z).toMatrix 1 1 = z.fst.snd := rfl

/-- Explicit formula for `rotatedSOCToSymmTwo.symm X`. -/
theorem rotatedSOCToSymmTwo_symm_apply (X : Matrix.SymmFrobenius (Fin 2)) :
    rotatedSOCToSymmTwo.symm X =
      WithLp.toLp 2 (WithLp.toLp 2 (X.toMatrix 0 0 / 2, X.toMatrix 1 1), X.toMatrix 0 1) := rfl

/-- First scalar coordinate of `rotatedSOCToSymmTwo.symm X`. -/
@[simp, grind =]
theorem rotatedSOCToSymmTwo_symm_fst_fst (X : Matrix.SymmFrobenius (Fin 2)) :
    (rotatedSOCToSymmTwo.symm X).fst.fst = X.toMatrix 0 0 / 2 := rfl

/-- Second scalar coordinate of `rotatedSOCToSymmTwo.symm X`. -/
@[simp, grind =]
theorem rotatedSOCToSymmTwo_symm_fst_snd (X : Matrix.SymmFrobenius (Fin 2)) :
    (rotatedSOCToSymmTwo.symm X).fst.snd = X.toMatrix 1 1 := rfl

/-- Off-diagonal coordinate of `rotatedSOCToSymmTwo.symm X`. -/
@[simp, grind =]
theorem rotatedSOCToSymmTwo_symm_snd (X : Matrix.SymmFrobenius (Fin 2)) :
    (rotatedSOCToSymmTwo.symm X).snd = X.toMatrix 0 1 := rfl

private lemma fin_two_quad_form (X : Matrix.SymmFrobenius (Fin 2)) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (X.toMatrix *ᵥ v) =
      X.toMatrix 0 0 * v 0 ^ 2 + 2 * X.toMatrix 0 1 * v 0 * v 1 +
        X.toMatrix 1 1 * v 1 ^ 2 := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
  ring

/-- Sylvester criterion for `2 × 2` real symmetric matrices: `X ∈ ProperCone.psdCone (Fin 2)` iff
both diagonal entries are nonnegative and `X 0 1 ^ 2 ≤ X 0 0 * X 1 1`. -/
theorem mem_psdCone_fin_two_iff (X : Matrix.SymmFrobenius (Fin 2)) :
    X ∈ ProperCone.psdCone (Fin 2) ↔
      0 ≤ X.toMatrix 0 0 ∧ 0 ≤ X.toMatrix 1 1 ∧
        X.toMatrix 0 1 ^ 2 ≤ X.toMatrix 0 0 * X.toMatrix 1 1 := by
  rw [ProperCone.mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  set a := X.toMatrix 0 0
  set b := X.toMatrix 1 1
  set c := X.toMatrix 0 1
  constructor
  · rintro ⟨_, hquad⟩
    have ha : 0 ≤ a := by
      have h := hquad ![1, 0]
      rw [fin_two_quad_form] at h
      simpa [a] using h
    have hb : 0 ≤ b := by
      have h := hquad ![0, 1]
      rw [fin_two_quad_form] at h
      simpa [b] using h
    refine ⟨ha, hb, ?_⟩
    rcases ha.eq_or_lt with ha0 | hapos
    · rw [← ha0, zero_mul]
      by_cases hc : c = 0
      · simp [hc]
      · have h := hquad ![-(b + 1) / (2 * c), 1]
        rw [fin_two_quad_form] at h
        change 0 ≤ a * (-(b + 1) / (2 * c)) ^ 2 + 2 * c * (-(b + 1) / (2 * c)) * 1 + b * 1 ^ 2 at h
        rw [← ha0, zero_mul, zero_add, mul_one, one_pow, mul_one] at h
        have hcalc : 2 * c * (-(b + 1) / (2 * c)) + b = -1 := by
          field_simp [hc]
          ring
        linarith
    · have h := hquad ![-c, a]
      rw [fin_two_quad_form] at h
      change 0 ≤ a * (-c) ^ 2 + 2 * c * (-c) * a + b * a ^ 2 at h
      have hfac : a * (-c) ^ 2 + 2 * c * (-c) * a + b * a ^ 2 = a * (a * b - c ^ 2) := by ring
      rw [hfac] at h
      have hdiff : 0 ≤ a * b - c ^ 2 := nonneg_of_mul_nonneg_right h hapos
      linarith
  · rintro ⟨ha, hb, hdet⟩
    refine ⟨X.isHermitian_toMatrix, fun v ↦ ?_⟩
    rw [fin_two_quad_form]
    rcases ha.eq_or_lt with ha0 | hapos
    · have hc0 : c = 0 := by
        have hcsq : c ^ 2 ≤ 0 := by
          change c ^ 2 ≤ a * b at hdet
          rw [← ha0, zero_mul] at hdet
          exact hdet
        exact sq_eq_zero_iff.mp (le_antisymm hcsq (sq_nonneg c))
      change 0 ≤ a * v 0 ^ 2 + 2 * c * v 0 * v 1 + b * v 1 ^ 2
      rw [← ha0, hc0]
      simp only [zero_mul, zero_add, mul_zero]
      exact mul_nonneg hb (sq_nonneg _)
    · have hsq : 0 ≤ (a * v 0 + c * v 1) ^ 2 + (a * b - c ^ 2) * v 1 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
      have hmul :
          a * (a * v 0 ^ 2 + 2 * c * v 0 * v 1 + b * v 1 ^ 2) =
            (a * v 0 + c * v 1) ^ 2 + (a * b - c ^ 2) * v 1 ^ 2 := by ring
      change 0 ≤ a * v 0 ^ 2 + 2 * c * v 0 * v 1 + b * v 1 ^ 2
      exact nonneg_of_mul_nonneg_right (hmul ▸ hsq) hapos

/-- `rotatedSOCToSymmTwo z` lies in `ProperCone.psdCone (Fin 2)` if and only if `z` lies in
`ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem rotatedSOCToSymmTwo_mem_psdCone_iff (z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) :
    rotatedSOCToSymmTwo z ∈ ProperCone.psdCone (Fin 2) ↔
      z ∈ ProperCone.rotatedSecondOrderCone ℝ := by
  rw [mem_psdCone_fin_two_iff, ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [toMatrix_rotatedSOCToSymmTwo_00, toMatrix_rotatedSOCToSymmTwo_11,
    toMatrix_rotatedSOCToSymmTwo_01, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨ha, hb, hdet⟩
    exact ⟨by linarith, hb, by linarith⟩
  · rintro ⟨ha, hb, hdet⟩
    exact ⟨by linarith, hb, by linarith⟩

/-- A set `C ⊆ V` admits a `k`-block `2 × 2` PSD lift if and only if it admits a `k`-block
rotated second-order cone lift. -/
theorem hasPsdTwoLift_iff_hasRotatedSOCLift {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) (k : ℕ) : HasPsdTwoLift C k ↔ HasRotatedSOCLift C k := by
  let e : (Fin k → WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ)) ≃ₗ[ℝ]
      (Fin k → Matrix.SymmFrobenius (Fin 2)) :=
    LinearEquiv.piCongrRight fun _ ↦ rotatedSOCToSymmTwo
  constructor
  · rintro ⟨L, π, hC⟩
    refine ⟨L.comap e.toLinearMap, π.comp e.toLinearMap, ?_⟩
    rw [hC]; ext v; constructor
    · rintro ⟨X, ⟨hXL, hX⟩, rfl⟩
      exact ⟨e.symm X, ⟨by simpa only [Submodule.mem_comap, LinearEquiv.coe_coe,
        e.apply_symm_apply] using hXL, fun i ↦
        (rotatedSOCToSymmTwo_mem_psdCone_iff _).mp (by simpa [e] using hX i)⟩, by simp⟩
    · rintro ⟨z, ⟨hzL, hz⟩, rfl⟩
      exact ⟨e z, ⟨hzL, fun i ↦ (rotatedSOCToSymmTwo_mem_psdCone_iff _).mpr (hz i)⟩, rfl⟩
  · rintro ⟨L, π, hC⟩
    refine ⟨L.comap e.symm.toLinearMap, π.comp e.symm.toLinearMap, ?_⟩
    rw [hC]; ext v; constructor
    · rintro ⟨z, ⟨hzL, hz⟩, rfl⟩
      exact ⟨e z, ⟨by simpa only [Submodule.mem_comap, LinearEquiv.coe_coe,
        e.symm_apply_apply] using hzL, fun i ↦
        (rotatedSOCToSymmTwo_mem_psdCone_iff _).mpr (hz i)⟩, by simp⟩
    · rintro ⟨X, ⟨hXL, hX⟩, rfl⟩
      exact ⟨e.symm X, ⟨hXL, fun i ↦
        (rotatedSOCToSymmTwo_mem_psdCone_iff _).mp (by simpa [e] using hX i)⟩, rfl⟩

end ConicLifts

/-! ### 2. Supported SONC cone `SONC_{A, B₁, B₂}` -/

section SupportedSONCCone

open MvPolynomial

variable {σ : Type*}

/-- Linear map sending coefficient vectors `(cA, dB₁, dB₂)` supported on `(A, B₁, B₂)` to the
multivariate polynomial
`∑ α ∈ A, cA α * x^α - ∑ β ∈ B₁, dB₁ β * x^β - ∑ β ∈ B₂, dB₂ β * x^β`. -/
noncomputable def soncSupportedPoly (A B₁ B₂ : Finset (σ →₀ ℕ)) :
    ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun v :=
    (∑ α : ↥A, C (v.1 α) * monomial α.1 1) -
      (∑ β : ↥B₁, C (v.2.1 β) * monomial β.1 1) -
      ∑ β : ↥B₂, C (v.2.2 β) * monomial β.1 1
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_sub, Finset.smul_sum, smul_eq_C_mul, ← mul_assoc, ← C_mul]

/-- Definitional formula for `Optimization.SONC.soncSupportedPoly`. -/
theorem soncSupportedPoly_def (A B₁ B₂ : Finset (σ →₀ ℕ))
    (v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) :
    soncSupportedPoly A B₁ B₂ v =
      (∑ α : ↥A, C (v.1 α) * monomial α.1 1) -
        (∑ β : ↥B₁, C (v.2.1 β) * monomial β.1 1) -
        ∑ β : ↥B₂, C (v.2.2 β) * monomial β.1 1 := rfl

/-- Evaluation formula for `Optimization.SONC.soncSupportedPoly` at `x : σ → ℝ`. -/
@[simp, grind =]
theorem eval_soncSupportedPoly (A B₁ B₂ : Finset (σ →₀ ℕ))
    (v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) (x : σ → ℝ) :
    eval x (soncSupportedPoly A B₁ B₂ v) =
      (∑ α : ↥A, v.1 α * eval x (monomial α.1 1)) -
        (∑ β : ↥B₁, v.2.1 β * eval x (monomial β.1 1)) -
        ∑ β : ↥B₂, v.2.2 β * eval x (monomial β.1 1) := by
  simp [soncSupportedPoly_def]

private lemma coeff_sum_subtype_monomial [DecidableEq σ] (S : Finset (σ →₀ ℕ))
    (f : ↥S → ℝ) (γ : σ →₀ ℕ) :
    (∑ α : ↥S, C (f α) * monomial α.1 (1 : ℝ)).coeff γ =
      if h : γ ∈ S then f ⟨γ, h⟩ else 0 := by
  rw [coeff_sum]
  split_ifs with hγ
  · rw [Finset.sum_eq_single (⟨γ, hγ⟩ : ↥S)]
    · simp
    · intro α _ hne
      have hval : α.1 ≠ γ := fun h ↦ hne (Subtype.ext h)
      simp [C_mul_monomial, coeff_monomial, hval]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hval : α.1 ≠ γ := fun h ↦ hγ (h ▸ α.2)
    simp [C_mul_monomial, coeff_monomial, hval]

/-- Coefficient extraction formula for `Optimization.SONC.soncSupportedPoly`. -/
@[simp]
theorem coeff_soncSupportedPoly [DecidableEq σ] (A B₁ B₂ : Finset (σ →₀ ℕ))
    (v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) (γ : σ →₀ ℕ) :
    (soncSupportedPoly A B₁ B₂ v).coeff γ =
      (if h : γ ∈ A then v.1 ⟨γ, h⟩ else 0) -
        (if h : γ ∈ B₁ then v.2.1 ⟨γ, h⟩ else 0) -
        if h : γ ∈ B₂ then v.2.2 ⟨γ, h⟩ else 0 := by
  rw [soncSupportedPoly_def, coeff_sub, coeff_sub,
    coeff_sum_subtype_monomial, coeff_sum_subtype_monomial, coeff_sum_subtype_monomial]

/-- Outside `A ∪ B₁ ∪ B₂`, every coefficient of `soncSupportedPoly A B₁ B₂ v` vanishes. -/
theorem coeff_soncSupportedPoly_of_notMem {A B₁ B₂ : Finset (σ →₀ ℕ)}
    (v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) {γ : σ →₀ ℕ}
    (hA : γ ∉ A) (hB₁ : γ ∉ B₁) (hB₂ : γ ∉ B₂) :
    (soncSupportedPoly A B₁ B₂ v).coeff γ = 0 := by
  classical
  simp [coeff_soncSupportedPoly, hA, hB₁, hB₂]

/-- The monomial support of `soncSupportedPoly A B₁ B₂ v` is contained in `A ∪ B₁ ∪ B₂`. -/
theorem support_soncSupportedPoly_subset [DecidableEq σ] (A B₁ B₂ : Finset (σ →₀ ℕ))
    (v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) :
    (soncSupportedPoly A B₁ B₂ v).support ⊆ A ∪ B₁ ∪ B₂ := by
  intro γ hγ
  rw [mem_support_iff] at hγ
  by_contra hnot
  simp only [Finset.mem_union, not_or] at hnot
  exact hγ (coeff_soncSupportedPoly_of_notMem v hnot.1.1 hnot.1.2 hnot.2)

/-- The *supported SONC cone* `SONC_{A, B₁, B₂}` consisting of coefficient tuples
`(cA, dB₁, dB₂)` with `cA ≥ 0`, `dB₁ ≥ 0`, and
`soncSupportedPoly A B₁ B₂ (cA, dB₁, dB₂) ∈ soncCone σ`. -/
noncomputable def soncSupportedCone (A B₁ B₂ : Finset (σ →₀ ℕ)) :
    ConvexCone ℝ ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) where
  carrier := {v | (∀ α, 0 ≤ v.1 α) ∧ (∀ β, 0 ≤ v.2.1 β) ∧
    soncSupportedPoly A B₁ B₂ v ∈ soncCone σ}
  smul_mem' c hc {v} hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    refine ⟨fun α ↦ mul_nonneg hc.le (hv.1 α), fun β ↦ mul_nonneg hc.le (hv.2.1 β), ?_⟩
    rw [map_smul]
    exact (soncCone σ).smul_mem hc hv.2.2
  add_mem' {u} hu {v} hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    refine ⟨fun α ↦ add_nonneg (hu.1 α) (hv.1 α), fun β ↦ add_nonneg (hu.2.1 β) (hv.2.1 β), ?_⟩
    rw [map_add]
    exact (soncCone σ).add_mem hu.2.2 hv.2.2

/-- Definitional carrier formula for `Optimization.SONC.soncSupportedCone`. -/
theorem soncSupportedCone_def (A B₁ B₂ : Finset (σ →₀ ℕ)) :
    (soncSupportedCone A B₁ B₂ : Set ((↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ))) =
      {v | (∀ α, 0 ≤ v.1 α) ∧ (∀ β, 0 ≤ v.2.1 β) ∧
        soncSupportedPoly A B₁ B₂ v ∈ soncCone σ} := rfl

/-- Membership characterization for `Optimization.SONC.soncSupportedCone`. -/
@[simp, grind =]
theorem mem_soncSupportedCone_iff {A B₁ B₂ : Finset (σ →₀ ℕ)}
    {v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)} :
    v ∈ soncSupportedCone A B₁ B₂ ↔
      (∀ α, 0 ≤ v.1 α) ∧ (∀ β, 0 ≤ v.2.1 β) ∧
        soncSupportedPoly A B₁ B₂ v ∈ soncCone σ := Iff.rfl

/-- Zero belongs to `Optimization.SONC.soncSupportedCone`. -/
theorem zero_mem_soncSupportedCone (A B₁ B₂ : Finset (σ →₀ ℕ)) :
    (0 : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)) ∈ soncSupportedCone A B₁ B₂ := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
  rw [map_zero]
  exact zero_mem_soncCone

/-- Every element of `soncSupportedCone A B₁ B₂` yields a globally nonnegative polynomial. -/
theorem soncSupportedCone_eval_nonneg {A B₁ B₂ : Finset (σ →₀ ℕ)}
    {v : (↥A → ℝ) × (↥B₁ → ℝ) × (↥B₂ → ℝ)} (hv : v ∈ soncSupportedCone A B₁ B₂) (x : σ → ℝ) :
    0 ≤ eval x (soncSupportedPoly A B₁ B₂ v) :=
  soncCone_eval_nonneg hv.2.2 x

end SupportedSONCCone

/-! ### 3. Hadamard Determinant & Barycentric Denominator Bound -/

section HadamardDenom

variable {σ : Type*}

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi => simp [Finset.sum_insert hi]

private lemma linearIndependent_one_expToReal {T : Finset (σ →₀ ℕ)}
    (haff : AffineIndependent ℝ (fun x : T ↦ expToReal x.1)) :
    LinearIndependent ℝ (fun x : T ↦ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (expToReal x.1) :
      Unit ⊕ σ → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum0 : ∑ x : T, c x = 0 := by
    have h := congrFun hc (.inl ())
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, mul_one,
      Pi.zero_apply] using h
  have hvec0 : ∑ x : T, c x • expToReal x.1 = 0 := by
    ext i
    have h := congrFun hc (.inr i)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, Pi.zero_apply] using h
  have hweighted : Finset.univ.weightedVSub (fun x : T ↦ expToReal x.1) c = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum0]
    exact hvec0
  exact (affineIndependent_iff_of_fintype ℝ (fun x : T ↦ expToReal x.1)).mp haff c hsum0 hweighted

/-- Every trellis `T` in `σ →₀ ℕ` has cardinality at most `Fintype.card σ + 1`. -/
theorem IsTrellis.card_le_succ [Fintype σ] {T : Finset (σ →₀ ℕ)} (hT : IsTrellis T) :
    T.card ≤ Fintype.card σ + 1 := by
  have hli := linearIndependent_one_expToReal hT.2
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe] at hle
  have hU : Fintype.card Unit = 1 := Fintype.card_unique
  omega

/-- **Hadamard barycentric denominator bound (squared integer form)**: for a trellis `T` whose
vertices satisfy `∑ i, α i ≤ d`, if `β` has positive barycentric weights `q x / p` with
`Nat.Coprime p (Finset.univ.gcd q)`, then
`p ^ 2 ≤ (1 + Fintype.card σ * d ^ 2) ^ (Fintype.card σ + 1)`. -/
theorem barycentric_denom_sq_le_hadamard [Fintype σ] {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    {q : T → ℕ} (hT : IsTrellis T) (hq : ∀ x : T, 0 < q x)
    (hcop : Nat.Coprime (∑ x : T, q x) (Finset.univ.gcd q))
    (hβ : ∑ x : T, ((q x : ℚ) / (∑ y : T, q y : ℕ)) • natVecToRat x.1 = natVecToRat β)
    {d : ℕ} (hd : ∀ α ∈ T, (∑ i : σ, α i) ≤ d) :
    (∑ x : T, q x) ^ 2 ≤ (1 + Fintype.card σ * d ^ 2) ^ (Fintype.card σ + 1) := by
  classical
  set p := ∑ x : T, q x
  by_cases hemp : IsEmpty T
  · have hp0 : p = 0 := Finset.sum_eq_zero fun x _ ↦ isEmptyElim x
    rw [hp0]
    simp
  have hnonempty : Nonempty T := not_isEmpty_iff.mp hemp
  have hp_pos : 0 < p := by
    obtain ⟨x₀⟩ := hnonempty
    exact lt_of_lt_of_le (hq x₀)
      (Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀))
  let v : T → (Unit ⊕ σ → ℝ) := fun x ↦ Sum.elim (fun _ ↦ 1) (expToReal x.1)
  have hv_li : LinearIndependent ℝ v := linearIndependent_one_expToReal hT.2
  let B : Set (Unit ⊕ σ → ℝ) := Set.range (fun k : Unit ⊕ σ ↦ Pi.single k (1 : ℝ))
  have hspan_B : (⊤ : Submodule ℝ (Unit ⊕ σ → ℝ)) ≤ Submodule.span ℝ (Set.range v ∪ B) := by
    have hpi : (⊤ : Submodule ℝ (Unit ⊕ σ → ℝ)) ≤ Submodule.span ℝ B := by
      have hsp := (Pi.basisFun ℝ (Unit ⊕ σ)).span_eq
      have hrg : Set.range (Pi.basisFun ℝ (Unit ⊕ σ)) = B := by
        ext w
        simp [B, Pi.basisFun_apply]
      rw [← hrg, hsp]
    exact hpi.trans (Submodule.span_mono Set.subset_union_right)
  let hs := hv_li.linearIndepOn_id
  have hsub : Set.range v ⊆ Set.range v ∪ B := Set.subset_union_left
  let b := Module.Basis.extendLe hs hsub hspan_B
  let I : Set (Unit ⊕ σ → ℝ) := hs.extend hsub
  have _ : Finite I := Module.Finite.finite_basis b
  have _ : Fintype I := Fintype.ofFinite I
  let eI : T ⊕ ↑(I \ Set.range v) ≃ I :=
    ((Equiv.ofInjective v hv_li.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumDiffSubset (hs.subset_extend hsub))
  let b' : Module.Basis (T ⊕ ↑(I \ Set.range v)) ℝ (Unit ⊕ σ → ℝ) := b.reindex eI.symm
  have hcard_eq : Fintype.card (Unit ⊕ σ) = Fintype.card (T ⊕ ↑(I \ Set.range v)) := by
    rw [← Module.finrank_fintype_fun_eq_card (R := ℝ), Module.finrank_eq_card_basis b']
  let e : (Unit ⊕ σ) ≃ (T ⊕ ↑(I \ Set.range v)) := Fintype.equivOfCardEq hcard_eq
  have hb'_inl : ∀ x : T, b' (.inl x) = v x := fun x ↦ by
    simp [b', eI, b]
  have hb'_inr : ∀ u : ↑(I \ Set.range v), b' (.inr u) = u.1 := fun u ↦ by
    simp [b', eI, b]
  have hu_mem_B : ∀ u : ↑(I \ Set.range v), ∃ k : Unit ⊕ σ, u.1 = Pi.single k (1 : ℝ) := by
    intro u
    have huI : u.1 ∈ I := u.2.1
    have hu_not_v : u.1 ∉ Set.range v := u.2.2
    have hut := hs.extend_subset hsub huI
    rcases hut with hv | hB
    · exact absurd hv hu_not_v
    · rcases hB with ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
  let kExtra : ↑(I \ Set.range v) → Unit ⊕ σ := fun u ↦ (hu_mem_B u).choose
  have hkExtra_spec : ∀ u : ↑(I \ Set.range v), u.1 = Pi.single (kExtra u) (1 : ℝ) :=
    fun u ↦ (hu_mem_B u).choose_spec
  let colInt : (T ⊕ ↑(I \ Set.range v)) → (Unit ⊕ σ → ℤ)
    | .inl x => Sum.elim (fun _ ↦ 1) (fun i ↦ (x.1 i : ℤ))
    | .inr u => Pi.single (kExtra u) 1
  have hcolInt_cast : ∀ (y : T ⊕ ↑(I \ Set.range v)) (r : Unit ⊕ σ),
      (colInt y r : ℝ) = b' y r := by
    rintro (x | u) r
    · rw [hb'_inl]
      rcases r with ⟨⟨⟩⟩ | i <;> simp [colInt, v]
    · rw [hb'_inr, hkExtra_spec u]
      dsimp only [colInt]
      by_cases hr : r = kExtra u
      · subst hr; simp
      · simp [Pi.single_eq_of_ne hr]
  let A : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℤ := Matrix.of fun r j ↦ colInt (e j) r
  let e0 := EuclideanSpace.basisFun (Unit ⊕ σ) ℝ
  let eLp : (Unit ⊕ σ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Unit ⊕ σ) :=
    (WithLp.linearEquiv 2 ℝ (Unit ⊕ σ → ℝ)).symm
  let bE : Module.Basis (Unit ⊕ σ) ℝ (EuclideanSpace ℝ (Unit ⊕ σ)) := (b'.reindex e.symm).map eLp
  have hdet_eq : e0.toBasis.det bE = (A.det : ℝ) := by
    rw [Module.Basis.det_apply]
    have hmat : e0.toBasis.toMatrix bE = A.map (Int.castRingHom ℝ) := by
      ext r j
      rw [Module.Basis.toMatrix_apply, e0.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have h1 : (bE j).ofLp r = b' (e j) r := by simp [bE, eLp]
      have h2 : A.map (Int.castRingHom ℝ) r j = (colInt (e j) r : ℝ) := rfl
      rw [h1, h2, hcolInt_cast]
    rw [hmat]
    exact ((Int.castRingHom ℝ).map_det A).symm
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have hunit := e0.toBasis.isUnit_det bE
    rw [hdet_eq, h0, Int.cast_zero] at hunit
    exact not_isUnit_zero hunit
  have hhad :
      (A.det : ℝ) ^ 2 ≤ (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (Fintype.card σ + 1) := by
    have hnorm := OrthonormalBasis.norm_det_le_prod_norm e0 bE
    rw [hdet_eq, Real.norm_eq_abs] at hnorm
    have hsq_le : (A.det : ℝ) ^ 2 ≤ ∏ j : Unit ⊕ σ, ‖bE j‖ ^ 2 := by
      calc
        (A.det : ℝ) ^ 2 = |(A.det : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ (∏ j : Unit ⊕ σ, ‖bE j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
        _ = ∏ j : Unit ⊕ σ, ‖bE j‖ ^ 2 := (Finset.prod_pow _ _ _).symm
    have hcol_sq : ∀ j : Unit ⊕ σ, ‖bE j‖ ^ 2 ≤ 1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2 := by
      intro j
      have hnorm_sq : ‖bE j‖ ^ 2 = ∑ r : Unit ⊕ σ, (b' (e j) r) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hval : (bE j).ofLp r = b' (e j) r := by
          simp [bE, eLp]
        rw [hval, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq]
      cases hcase : e j with
      | inl x =>
        have hsum_split : ∑ r : Unit ⊕ σ, (b' (.inl x) r) ^ 2 =
            1 + ∑ i : σ, (x.1 i : ℝ) ^ 2 := by
          rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
          simp [hb'_inl, v]
        rw [hsum_split]
        have hsum_sq_le : ∑ i : σ, (x.1 i : ℝ) ^ 2 ≤ (∑ i : σ, (x.1 i : ℝ)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Nat.cast_nonneg _
        have hsum_le_d : ∑ i : σ, (x.1 i : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast hd x.1 x.2
        have hsum_sq_d : ∑ i : σ, (x.1 i : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
          hsum_sq_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)
            hsum_le_d 2)
        rcases Nat.eq_zero_or_pos (Fintype.card σ) with hcard0 | hcard_pos
        · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hcard0
          rw [Fintype.sum_empty, hcard0]
          norm_num
        · have h1le : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast hcard_pos
          have hd2_le : (d : ℝ) ^ 2 ≤ (Fintype.card σ : ℝ) * (d : ℝ) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) h1le
          linarith
      | inr u =>
        have hsum_one : ∑ r : Unit ⊕ σ, (b' (.inr u) r) ^ 2 = 1 := by
          rw [hb'_inr, hkExtra_spec u]
          rw [Finset.sum_eq_single (kExtra u)]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_one]
        have hnn : 0 ≤ (Fintype.card σ : ℝ) * (d : ℝ) ^ 2 := by positivity
        linarith
    have hprod_le : ∏ j : Unit ⊕ σ, ‖bE j‖ ^ 2 ≤
        (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (Fintype.card σ + 1) := by
      have hU : Fintype.card Unit = 1 := Fintype.card_unique
      calc
        ∏ j : Unit ⊕ σ, ‖bE j‖ ^ 2 ≤
            ∏ _j : Unit ⊕ σ, (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg (‖bE j‖)) fun j _ ↦ hcol_sq j
        _ = (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ Fintype.card (Unit ⊕ σ) := by simp
        _ = (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (Fintype.card σ + 1) := by
          rw [Fintype.card_sum, hU, add_comm 1 (Fintype.card σ)]
    exact hsq_le.trans hprod_le
  let bInt : Unit ⊕ σ → ℤ := Sum.elim (fun _ ↦ 1) (fun i ↦ (β i : ℤ))
  let qFull : Unit ⊕ σ → ℤ := fun j ↦ match e j with
    | .inl x => (q x : ℤ)
    | .inr _ => 0
  have hmulVec : A *ᵥ qFull = (p : ℤ) • bInt := by
    have hcoord_q : ∀ i : σ, ∑ x : T, (q x : ℚ) * (x.1 i : ℚ) = (p : ℚ) * (β i : ℚ) := by
      intro i
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      have hcongr := DFunLike.congr_fun hβ i
      rw [finsupp_finset_sum_apply] at hcongr
      have hsum_q : ∑ x : T, ((q x : ℚ) / (p : ℚ)) * (x.1 i : ℚ) = (β i : ℚ) := by
        simpa only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, natVecToRat_apply] using hcongr
      calc
        ∑ x : T, (q x : ℚ) * (x.1 i : ℚ) =
            (p : ℚ) * ∑ x : T, ((q x : ℚ) / (p : ℚ)) * (x.1 i : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          field_simp [hp0]
        _ = (p : ℚ) * (β i : ℚ) := by rw [hsum_q]
    have hcoord_z : ∀ i : σ, ∑ x : T, (x.1 i : ℤ) * (q x : ℤ) = (p : ℤ) * (β i : ℤ) := fun i ↦ by
      have hq' : (∑ x : T, (x.1 i : ℚ) * (q x : ℚ)) = (p : ℚ) * (β i : ℚ) := by
        simpa only [mul_comm] using hcoord_q i
      exact_mod_cast hq'
    ext r
    change (∑ j : Unit ⊕ σ, colInt (e j) r * qFull j) = (p : ℤ) * bInt r
    have hreindex := Equiv.sum_comp e (fun y : T ⊕ ↑(I \ Set.range v) ↦
      colInt y r * (match y with | .inl x => (q x : ℤ) | .inr _ => 0))
    have hmatch : ∀ j : Unit ⊕ σ, colInt (e j) r * qFull j =
        colInt (e j) r * (match e j with | .inl x => (q x : ℤ) | .inr _ => 0) :=
      fun _ ↦ rfl
    simp_rw [hmatch]
    rw [hreindex, Fintype.sum_sum_type]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    rcases r with ⟨⟨⟩⟩ | i
    · simp only [colInt, Sum.elim_inl, one_mul, bInt]
      exact_mod_cast (mul_one p).symm
    · simp only [colInt, Sum.elim_inr, bInt]
      exact hcoord_z i
  have hcramer : ∀ j : Unit ⊕ σ, A.det * qFull j = (p : ℤ) * (A.adjugate *ᵥ bInt) j := by
    intro j
    have h := congrFun (congrArg (A.adjugate *ᵥ ·) hmulVec) j
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    exact h
  have hdvd_each : ∀ x : T, p ∣ A.det.natAbs * q x := by
    intro x
    have hx := hcramer (e.symm (.inl x))
    have hq_val : qFull (e.symm (.inl x)) = (q x : ℤ) := by simp [qFull]
    rw [hq_val] at hx
    have hnat : A.det.natAbs * q x = p * ((A.adjugate *ᵥ bInt) (e.symm (.inl x))).natAbs := by
      have habs := congrArg Int.natAbs hx
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
    exact ⟨((A.adjugate *ᵥ bInt) (e.symm (.inl x))).natAbs, hnat⟩
  have hdvd_gcd : p ∣ A.det.natAbs * Finset.univ.gcd q := by
    have hgcd : Finset.univ.gcd (fun x ↦ A.det.natAbs * q x) =
        A.det.natAbs * Finset.univ.gcd q := by
      rw [Finset.gcd_mul_left, normalize_eq]
    rw [← hgcd]
    exact Finset.dvd_gcd fun x _ ↦ hdvd_each x
  have hp_dvd_det : p ∣ A.det.natAbs := hcop.dvd_of_dvd_mul_right hdvd_gcd
  have hdet_pos : 0 < A.det.natAbs := Int.natAbs_pos.mpr hdet_ne
  have hp_le_det : p ≤ A.det.natAbs := Nat.le_of_dvd hdet_pos hp_dvd_det
  have hp_sq_le_det : (p : ℝ) ^ 2 ≤ (A.det : ℝ) ^ 2 := by
    have h1 : (p : ℝ) ≤ (A.det.natAbs : ℝ) := by exact_mod_cast hp_le_det
    have h2 : (A.det.natAbs : ℝ) ^ 2 = (A.det : ℝ) ^ 2 := by
      have hsq := congrArg ((↑) : ℤ → ℝ) (Int.natAbs_sq A.det)
      simpa only [Int.cast_pow, Int.cast_natCast] using hsq
    calc
      (p : ℝ) ^ 2 ≤ (A.det.natAbs : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = (A.det : ℝ) ^ 2 := h2
  have hp_sq_real :
      (p : ℝ) ^ 2 ≤ (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (Fintype.card σ + 1) :=
    hp_sq_le_det.trans hhad
  exact_mod_cast hp_sq_real

/-- **Hadamard barycentric denominator bound (real `rpow` form)**: under the hypotheses of
`barycentric_denom_sq_le_hadamard`,
`(p : ℝ) ≤ (1 + Fintype.card σ * d ^ 2) ^ ((Fintype.card σ + 1) / 2)`. -/
theorem barycentric_denom_le_hadamard [Fintype σ] {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    {q : T → ℕ} (hT : IsTrellis T) (hq : ∀ x : T, 0 < q x)
    (hcop : Nat.Coprime (∑ x : T, q x) (Finset.univ.gcd q))
    (hβ : ∑ x : T, ((q x : ℚ) / (∑ y : T, q y : ℕ)) • natVecToRat x.1 = natVecToRat β)
    {d : ℕ} (hd : ∀ α ∈ T, (∑ i : σ, α i) ≤ d) :
    ((∑ x : T, q x : ℕ) : ℝ) ≤
      (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (((Fintype.card σ : ℝ) + 1) / 2) := by
  have hsq : ((∑ x : T, q x : ℕ) : ℝ) ^ 2 ≤
      (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (Fintype.card σ + 1) := by
    exact_mod_cast barycentric_denom_sq_le_hadamard hT hq hcop hβ hd
  have hbase_nn : 0 ≤ 1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2 := by positivity
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (((∑ x : T, q x : ℕ) : ℝ) ^ 2) ^ (1 / 2 : ℝ) = ((∑ x : T, q x : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hrhs : ((1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (Fintype.card σ + 1)) ^ (1 / 2 : ℝ) =
      (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) ^ (((Fintype.card σ : ℝ) + 1) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    push_cast
    ring_nf
  rwa [hlhs, hrhs] at hrpow

/-- **Simplex rational mediated set with Hadamard denominator and cardinality bounds**: for any
trellis `T` (`2 ≤ T.card`) with vertex `ℓ¹`-norms bounded by `d` and any integer point `β` in its
relative interior with reduced positive barycentric weights `q x / p`, there exists a `T`-rational
mediated set `M` containing `natVecToRat β` whose coordinate denominators are at most
`(1 + n d^2)^(n + 1)` and whose cardinality is strictly less than
`(n / 2) * (((n + 1) / 2) * log₂(1 + n d^2) + 3 / 2)^2`, where `n = Fintype.card σ`. -/
theorem exists_medSet_hadamard_bound [Fintype σ] [DecidableEq σ]
    {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} {q : T → ℕ}
    (hT : IsTrellis T) (hcard : 2 ≤ T.card) (hq : ∀ x : T, 0 < q x)
    (hcop : Nat.Coprime (∑ x : T, q x) (Finset.univ.gcd q))
    (hβ : ∑ x : T, ((q x : ℚ) / (∑ y : T, q y : ℕ)) • natVecToRat x.1 = natVecToRat β)
    {d : ℕ} (hd : ∀ α ∈ T, (∑ i : σ, α i) ≤ d) :
    ∃ M : Finset (σ →₀ ℚ),
      IsRatMediatedSet (T.image natVecToRat) M ∧
      natVecToRat β ∈ M ∧
      (∀ u ∈ M, ∀ c, 0 ≤ u c) ∧
      (∀ u ∈ M, ∀ c, (u c).den ≤ (1 + Fintype.card σ * d ^ 2) ^ (Fintype.card σ + 1)) ∧
      (M.card : ℝ) < ((Fintype.card σ : ℝ) / 2) *
        ((((Fintype.card σ : ℝ) + 1) / 2) *
          Real.logb 2 (1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2) + 3 / 2) ^ 2 := by
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let α : Fin T.card → (σ →₀ ℚ) := fun i ↦ natVecToRat (eT i).1
  let q' : Fin T.card → ℕ := fun i ↦ q (eT i)
  have hq' : ∀ i, 0 < q' i := fun i ↦ hq (eT i)
  have hp_eq : ∑ i : Fin T.card, q' i = ∑ x : T, q x := Equiv.sum_comp eT q
  have hT_img : Finset.univ.image α = T.image natVecToRat := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, α]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(eT i).1, (eT i).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨eT.symm ⟨y, hy⟩, by simp⟩
  have hβ_eq : ∑ i : Fin T.card, ((q' i : ℚ) / (∑ j : Fin T.card, q' j : ℕ)) • α i =
      natVecToRat β := by
    rw [hp_eq]
    have hcomp := Equiv.sum_comp eT
      (fun x : T ↦ ((q x : ℚ) / (∑ y : T, q y : ℕ)) • natVecToRat x.1)
    exact hcomp.trans hβ
  have haff_rat : AffineIndependent ℚ α := by
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    intro w₁ w₂ hw₁ hw₂ hcomb
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂] at hcomb
    have hr₁ : ∑ i : Fin T.card, (w₁ i : ℝ) = 1 := by exact_mod_cast hw₁
    have hr₂ : ∑ i : Fin T.card, (w₂ i : ℝ) = 1 := by exact_mod_cast hw₂
    have haff_real : AffineIndependent ℝ (fun i : Fin T.card ↦ expToReal (eT i).1) :=
      hT.2.comp_embedding ⟨eT, eT.injective⟩
    have hcomb_real :
        Finset.univ.affineCombination ℝ (fun i : Fin T.card ↦ expToReal (eT i).1)
          (fun i ↦ (w₁ i : ℝ)) =
        Finset.univ.affineCombination ℝ (fun i : Fin T.card ↦ expToReal (eT i).1)
          (fun i ↦ (w₂ i : ℝ)) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hr₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hr₂]
      ext c
      have hrat := DFunLike.congr_fun hcomb c
      have hcast :
          ((∑ i : Fin T.card, ((w₁ i • α i) c : ℚ) : ℚ) : ℝ) =
          ((∑ i : Fin T.card, ((w₂ i • α i) c : ℚ) : ℚ) : ℝ) := by
        rw [finsupp_finset_sum_apply, finsupp_finset_sum_apply] at hrat
        exact congrArg ((↑) : ℚ → ℝ) hrat
      simp only [Rat.cast_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
        natVecToRat_apply, Rat.cast_natCast, α] at hcast
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expToReal_apply] using hcast
    have hweq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      (fun i : Fin T.card ↦ expToReal (eT i).1)).mp haff_real _ _ hr₁ hr₂ hcomb_real
    ext i
    exact Rat.cast_injective (congrFun hweq i)
  obtain ⟨hmed, hβM, hcardM, hdenM, hnnM⟩ :=
    exists_medSet_of_posWeights hcard α q' haff_rat hq'
  rw [hT_img] at hmed
  rw [hβ_eq] at hβM
  rw [hp_eq] at hcardM hdenM
  have hden_all : ∀ (i : Fin T.card) (c : σ), (α i c).den = 1 := fun i c ↦ by
    simp [α]
  have hnn_all : ∀ (i : Fin T.card) (c : σ), 0 ≤ α i c := fun i c ↦ by
    simp [α]
  have hp_sq_le := barycentric_denom_sq_le_hadamard hT hq hcop hβ hd
  have hp_real_le := barycentric_denom_le_hadamard hT hq hcop hβ hd
  refine ⟨medSet α q', hmed, hβM, hnnM hnn_all,
    fun u hu c ↦ (hdenM hden_all u hu c).trans hp_sq_le, ?_⟩
  have hcard_le : T.card ≤ Fintype.card σ + 1 := hT.card_le_succ
  set p := ∑ x : T, q x
  have hp2 : 2 ≤ p := by
    have hcard_univ : 1 < (Finset.univ : Finset T).card := by
      rw [Finset.card_univ, Fintype.card_coe]
      omega
    obtain ⟨i₀, _, i₁, _, hi01⟩ := Finset.one_lt_card.mp hcard_univ
    have hle : ∑ x ∈ ({i₀, i₁} : Finset T), q x ≤ p :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hi01] at hle
    have h0 := hq i₀
    have h1 := hq i₁
    omega
  set B : ℝ := 1 + (Fintype.card σ : ℝ) * (d : ℝ) ^ 2
  have hB_pos : 0 < B := by positivity
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_p : 1 ≤ Real.logb 2 (p : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp2)
  have hlog_le : Real.logb 2 (p : ℝ) ≤ (((Fintype.card σ : ℝ) + 1) / 2) * Real.logb 2 B := by
    calc
      Real.logb 2 (p : ℝ) ≤ Real.logb 2 (B ^ (((Fintype.card σ : ℝ) + 1) / 2)) :=
        Real.logb_le_logb_of_le (by norm_num) hp_pos hp_real_le
      _ = (((Fintype.card σ : ℝ) + 1) / 2) * Real.logb 2 B :=
        Real.logb_rpow_eq_mul_logb_of_pos hB_pos
  have hsq_log : (Real.logb 2 (p : ℝ) + 3 / 2) ^ 2 ≤
      ((((Fintype.card σ : ℝ) + 1) / 2) * Real.logb 2 B + 3 / 2) ^ 2 := by
    have hnn1 : 0 ≤ Real.logb 2 (p : ℝ) + 3 / 2 := by linarith
    have hnn2 : 0 ≤ (((Fintype.card σ : ℝ) + 1) / 2) * Real.logb 2 B + 3 / 2 := by linarith
    exact pow_le_pow_left₀ hnn1 (by linarith) 2
  have hcoeff_le : ((T.card - 1 : ℕ) : ℝ) / 2 ≤ (Fintype.card σ : ℝ) / 2 := by
    have hsub : T.card - 1 ≤ Fintype.card σ := by omega
    have hsub_real : ((T.card - 1 : ℕ) : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast hsub
    linarith
  have hrhs_le : ((T.card - 1 : ℕ) : ℝ) / 2 * (Real.logb 2 (p : ℝ) + 3 / 2) ^ 2 ≤
      ((Fintype.card σ : ℝ) / 2) *
        ((((Fintype.card σ : ℝ) + 1) / 2) * Real.logb 2 B + 3 / 2) ^ 2 :=
    mul_le_mul hcoeff_le hsq_log (sq_nonneg _) (by positivity)
  exact lt_of_lt_of_le hcardM hrhs_le

end HadamardDenom

/-! ### 4. Benchmark Witnesses on `Fin 2` -/

section BenchmarkWitnesses

/-- Concrete `Fin 2` conic correspondence witness: `((1/2, 1), -1/2)` lies in
`ProperCone.rotatedSecondOrderCone ℝ` and maps via `rotatedSOCToSymmTwo` to `[[1, -1/2], [-1/2, 1]]`
in `ProperCone.psdCone (Fin 2)`. -/
theorem rotatedSOC_psdTwo_benchmark_mem :
    let z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), (1 : ℝ)), (-1 / 2 : ℝ))
    z ∈ ProperCone.rotatedSecondOrderCone ℝ ∧
      rotatedSOCToSymmTwo z ∈ ProperCone.psdCone (Fin 2) ∧
      (rotatedSOCToSymmTwo z).toMatrix 0 0 = 1 ∧
      (rotatedSOCToSymmTwo z).toMatrix 0 1 = -1 / 2 ∧
      (rotatedSOCToSymmTwo z).toMatrix 1 1 = 1 := by
  let z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), (1 : ℝ)), (-1 / 2 : ℝ))
  have hz : z ∈ ProperCone.rotatedSecondOrderCone ℝ := by
    rw [ProperCone.mem_rotatedSecondOrderCone_iff]
    norm_num [z, Real.norm_eq_abs]
  refine ⟨hz, (rotatedSOCToSymmTwo_mem_psdCone_iff z).mpr hz, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

/-- Concrete `Fin 2` non-membership witness for `rotatedSOCToSymmTwo` and `psdCone (Fin 2)`. -/
theorem rotatedSOC_psdTwo_benchmark_notMem :
    let z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), (1 : ℝ)), (2 : ℝ))
    z ∉ ProperCone.rotatedSecondOrderCone ℝ ∧
      rotatedSOCToSymmTwo z ∉ ProperCone.psdCone (Fin 2) := by
  let z : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), (1 : ℝ)), (2 : ℝ))
  have hnot : z ∉ ProperCone.rotatedSecondOrderCone ℝ := by
    rw [ProperCone.mem_rotatedSecondOrderCone_iff]
    norm_num [z, Real.norm_eq_abs]
  exact ⟨hnot, fun h ↦ hnot ((rotatedSOCToSymmTwo_mem_psdCone_iff z).mp h)⟩

/-- Concrete `1`-block conic lift witness: the carrier of `ProperCone.rotatedSecondOrderCone ℝ`
admits both a `1`-block rotated SOC lift and a `1`-block `2 × 2` PSD lift. -/
theorem rotatedSOC_carrier_hasPsdTwoLift :
    HasRotatedSOCLift (ProperCone.rotatedSecondOrderCone ℝ :
      Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))) 1 ∧
    HasPsdTwoLift (ProperCone.rotatedSecondOrderCone ℝ :
      Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))) 1 := by
  have hsoc : HasRotatedSOCLift (ProperCone.rotatedSecondOrderCone ℝ :
      Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))) 1 := by
    refine ⟨⊤, LinearMap.proj (0 : Fin 1), ?_⟩
    ext z
    constructor
    · intro hz
      exact ⟨fun _ ↦ z, ⟨Submodule.mem_top, fun _ ↦ hz⟩, rfl⟩
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩
      exact hw 0
  exact ⟨hsoc, (hasPsdTwoLift_iff_hasRotatedSOCLift _ 1).mpr hsoc⟩

/-- Supported SONC cone witness: the Motzkin coefficient vector lies in
`soncSupportedCone {motzkinAlpha1, motzkinAlpha2, 0} {motzkinBeta} ∅`. -/
theorem motzkin_mem_soncSupportedCone :
    let A : Finset (Fin 2 →₀ ℕ) := {motzkinAlpha1, motzkinAlpha2, 0}
    let B₁ : Finset (Fin 2 →₀ ℕ) := {motzkinBeta}
    let B₂ : Finset (Fin 2 →₀ ℕ) := ∅
    ((fun _ ↦ (1 : ℝ)), (fun _ ↦ (3 : ℝ)), (fun _ : ↥B₂ ↦ (0 : ℝ))) ∈
      soncSupportedCone A B₁ B₂ := by
  let A : Finset (Fin 2 →₀ ℕ) := {motzkinAlpha1, motzkinAlpha2, 0}
  let B₁ : Finset (Fin 2 →₀ ℕ) := {motzkinBeta}
  let B₂ : Finset (Fin 2 →₀ ℕ) := ∅
  rw [mem_soncSupportedCone_iff]
  refine ⟨fun _ ↦ zero_le_one, fun _ ↦ by norm_num, ?_⟩
  have hpoly : soncSupportedPoly A B₁ B₂
      ((fun _ ↦ (1 : ℝ)), (fun _ ↦ (3 : ℝ)), (fun _ : ↥B₂ ↦ (0 : ℝ))) =
      circuitPoly (fun _ ↦ (1 : ℝ)) A 3 motzkinBeta := by
    rw [soncSupportedPoly_def, circuitPoly_def]
    have hA : (∑ α : ↥A, MvPolynomial.C (1 : ℝ) * MvPolynomial.monomial α.1 1) =
        ∑ α ∈ A, MvPolynomial.C (1 : ℝ) * MvPolynomial.monomial α 1 := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach A (fun α ↦ MvPolynomial.C (1 : ℝ) * MvPolynomial.monomial α 1)]
    have hB₁ : (∑ β : ↥B₁, MvPolynomial.C (3 : ℝ) * MvPolynomial.monomial β.1 1) =
        MvPolynomial.C (3 : ℝ) * MvPolynomial.monomial motzkinBeta 1 := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach B₁ (fun β ↦ MvPolynomial.C (3 : ℝ) * MvPolynomial.monomial β 1)]
      simp [B₁]
    have hB₂ : (∑ β : ↥B₂, MvPolynomial.C (0 : ℝ) * MvPolynomial.monomial β.1 1) = 0 := by
      simp
    rw [hA, hB₁, hB₂, sub_zero]
  rw [hpoly]
  exact motzkin_mem_soncCone

private noncomputable def mAlpha1 : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 2

private noncomputable def mAlpha2 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 4

private noncomputable def mBeta : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2

private lemma motzkinAlpha1_0 : motzkinAlpha1 0 = 4 := by
  change mAlpha1 0 = 4; simp [mAlpha1]

private lemma motzkinAlpha1_1 : motzkinAlpha1 1 = 2 := by
  change mAlpha1 1 = 2; simp [mAlpha1]

private lemma motzkinAlpha2_0 : motzkinAlpha2 0 = 2 := by
  change mAlpha2 0 = 2; simp [mAlpha2]

private lemma motzkinAlpha2_1 : motzkinAlpha2 1 = 4 := by
  change mAlpha2 1 = 4; simp [mAlpha2]

private lemma motzkinBeta_0 : motzkinBeta 0 = 2 := by
  change mBeta 0 = 2; simp [mBeta]

private lemma motzkinBeta_1 : motzkinBeta 1 = 2 := by
  change mBeta 1 = 2; simp [mBeta]

private lemma motzkin_pts_ne' :
    motzkinAlpha1 ≠ motzkinAlpha2 ∧ motzkinAlpha1 ≠ 0 ∧ motzkinAlpha2 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrArg DFunLike.coe h) 0
    rw [motzkinAlpha1_0, motzkinAlpha2_0] at h0
    omega
  · have h0 := congrFun (congrArg DFunLike.coe h) 0
    rw [motzkinAlpha1_0, Finsupp.coe_zero, Pi.zero_apply] at h0
    omega
  · have h0 := congrFun (congrArg DFunLike.coe h) 0
    rw [motzkinAlpha2_0, Finsupp.coe_zero, Pi.zero_apply] at h0
    omega

private lemma motzkin_trellis :
    IsTrellis ({motzkinAlpha1, motzkinAlpha2, 0} : Finset (Fin 2 →₀ ℕ)) := by
  obtain ⟨hne12, hne10, hne20⟩ := motzkin_pts_ne'
  refine ⟨fun α hα i ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl <;> fin_cases i <;>
      simp [motzkinAlpha1_0, motzkinAlpha1_1, motzkinAlpha2_0, motzkinAlpha2_1, even_iff_two_dvd]
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨0, by simp⟩,
      Fintype.linearIndependent_iff]
    intro g hg x
    let T : Finset (Fin 2 →₀ ℕ) := {motzkinAlpha1, motzkinAlpha2, 0}
    let S0 := {y : T // y ≠ ⟨0, by simp [T]⟩}
    let y₁ : S0 := ⟨⟨motzkinAlpha1, by simp [T]⟩, fun h ↦ hne10 (congrArg Subtype.val h)⟩
    let y₂ : S0 := ⟨⟨motzkinAlpha2, by simp [T]⟩, fun h ↦ hne20 (congrArg Subtype.val h)⟩
    have huniv : Finset.univ = ({y₁, y₂} : Finset S0) := by
      ext ⟨⟨a, ha⟩, hne⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, T] at ha ⊢
      rcases ha with rfl | rfl | rfl
      exacts [Or.inl (Subtype.ext (Subtype.ext rfl)), Or.inr (Subtype.ext (Subtype.ext rfl)),
        absurd (Subtype.ext rfl) hne]
    rw [huniv, Finset.sum_pair (fun h ↦ hne12 (congrArg (·.1.1) h))] at hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
      expToReal_apply, Finsupp.coe_zero, Nat.cast_zero, sub_zero] at h0 h1
    have h1a : y₁.1.1 0 = 4 ∧ y₁.1.1 1 = 2 := ⟨motzkinAlpha1_0, motzkinAlpha1_1⟩
    have h2a : y₂.1.1 0 = 2 ∧ y₂.1.1 1 = 4 := ⟨motzkinAlpha2_0, motzkinAlpha2_1⟩
    rw [h1a.1, h2a.1] at h0
    rw [h1a.2, h2a.2] at h1
    norm_num at h0 h1
    rcases x with ⟨⟨a, ha⟩, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [by linarith, by linarith, absurd (Subtype.ext rfl) hne]

/-- Motzkin simplex Hadamard denominator bound witness (`p = 3`, `d = 6`, `n = 2`):
`3 ^ 2 ≤ (1 + 2 * 6 ^ 2) ^ 3 = 73 ^ 3`, together with the mediated set cardinality bound. -/
theorem motzkin_hadamard_denom_benchmark :
    let T : Finset (Fin 2 →₀ ℕ) := {motzkinAlpha1, motzkinAlpha2, 0}
    let q : T → ℕ := fun _ ↦ 1
    (∑ x : T, q x) = 3 ∧
      (∑ x : T, q x) ^ 2 ≤ (1 + Fintype.card (Fin 2) * 6 ^ 2) ^ (Fintype.card (Fin 2) + 1) ∧
      (1 + Fintype.card (Fin 2) * 6 ^ 2) ^ (Fintype.card (Fin 2) + 1) = 73 ^ 3 ∧
      ∃ M : Finset (Fin 2 →₀ ℚ),
        IsRatMediatedSet (T.image natVecToRat) M ∧
        natVecToRat motzkinBeta ∈ M ∧
        (∀ u ∈ M, ∀ c, (u c).den ≤ 73 ^ 3) ∧
        (M.card : ℝ) < (1 : ℝ) * ((3 / 2 : ℝ) * Real.logb 2 73 + 3 / 2) ^ 2 := by
  let T : Finset (Fin 2 →₀ ℕ) := {motzkinAlpha1, motzkinAlpha2, 0}
  let q : T → ℕ := fun _ ↦ 1
  obtain ⟨hne12, hne10, hne20⟩ := motzkin_pts_ne'
  have hcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne10]),
      Finset.card_insert_of_notMem (by simp [hne20]), Finset.card_singleton]
  have hp : ∑ x : T, q x = 3 := by
    simp [q, hcard]
  have hcop : Nat.Coprime (∑ x : T, q x) (Finset.univ.gcd q) := by
    let x₀ : T := ⟨0, by simp [T]⟩
    have hg : Finset.univ.gcd q ∣ q x₀ := Finset.gcd_dvd (Finset.mem_univ x₀)
    have hq0 : q x₀ = 1 := rfl
    rw [hq0, Nat.dvd_one] at hg
    rw [hg]
    exact Nat.coprime_one_right _
  have hβ : ∑ x : T, ((q x : ℚ) / (∑ y : T, q y : ℕ)) • natVecToRat x.1 =
      natVecToRat motzkinBeta := by
    rw [hp, Finset.univ_eq_attach]
    change (∑ x ∈ T.attach, ((1 : ℚ) / (3 : ℕ)) • natVecToRat x.1) = natVecToRat motzkinBeta
    rw [Finset.sum_attach T (fun α ↦ ((1 : ℚ) / (3 : ℕ)) • natVecToRat α)]
    ext i
    rw [Finset.sum_insert (by simp [hne12, hne10]), Finset.sum_insert (by simp [hne20]),
      Finset.sum_singleton]
    fin_cases i <;>
      simp [motzkinAlpha1_0, motzkinAlpha1_1, motzkinAlpha2_0, motzkinAlpha2_1,
        motzkinBeta_0, motzkinBeta_1] <;> norm_num
  have hd : ∀ α ∈ T, (∑ i : Fin 2, α i) ≤ 6 := fun α hα ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, T] at hα
    rcases hα with rfl | rfl | rfl <;>
      simp [Fin.sum_univ_two, motzkinAlpha1_0, motzkinAlpha1_1, motzkinAlpha2_0, motzkinAlpha2_1]
  have hsq := barycentric_denom_sq_le_hadamard motzkin_trellis (fun _ ↦ one_pos) hcop hβ hd
  obtain ⟨M, hM, hβM, _, hdenM, hcardM⟩ :=
    exists_medSet_hadamard_bound motzkin_trellis (by rw [hcard]; decide)
      (fun _ ↦ one_pos) hcop hβ hd
  have h73 : (1 + Fintype.card (Fin 2) * 6 ^ 2) ^ (Fintype.card (Fin 2) + 1) = 73 ^ 3 := by
    norm_num
  refine ⟨hp, hsq, h73, M, hM, hβM, fun u hu c ↦ h73 ▸ hdenM u hu c, ?_⟩
  norm_num at hcardM
  simpa using hcardM

end BenchmarkWitnesses

end Optimization.SONC
