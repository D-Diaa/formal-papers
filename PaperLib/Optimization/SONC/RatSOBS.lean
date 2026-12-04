module

public import PaperLib.Optimization.SONC.MediatedSet
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Algebra.MonoidAlgebra.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational-Exponent Monoid Algebra and SOBS Forms

This module develops the rational-exponent monoid algebra `AddMonoidAlgebra ℝ (σ →₀ ℚ)`
and rational-exponent sum of binomial squares (SOBS) representations for SONC polynomials:

- `Optimization.SONC.mvToRatPoly`, `Optimization.SONC.scaleRatPoly`,
  `Optimization.SONC.scaleMvPoly`: embeddings and integer/rational exponent scalings.
- `Optimization.SONC.ratBinomSq`, `Optimization.SONC.ratQuadraticForm`: binomial squares and
  `2 × 2` quadratic forms indexed by `Matrix.SymmFrobenius (Fin 2)`.
- `Optimization.SONC.ratQuadraticForm_eq_add_ratBinomSq_of_mem_psdCone`: spectral decomposition
  of `2 × 2` PSD quadratic forms into two binomial squares.
- `Optimization.SONC.IsRationalSOBS` and `Optimization.SONC.evalRatSum`: the SOBS cone,
  `rpowProd_pos`, and positive-orthant evaluation compatibility lemmas.

## Main declarations

- `Optimization.SONC.mvToRatPoly`, `Optimization.SONC.scaleRatPoly`,
  `Optimization.SONC.scaleMvPoly`.
- `Optimization.SONC.ratBinomSq`, `Optimization.SONC.ratQuadraticForm`,
  `Optimization.SONC.IsRationalSOBS`, `Optimization.SONC.evalRatSum`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Optimization.SONC

open MvPolynomial

/-! ### 1. Rational-exponent monoid algebra and SOBS forms -/

section MonoidAlgebraSOBS

variable {σ : Type*}

/-- Canonical `ℝ`-algebra embedding of `MvPolynomial σ ℝ` into the rational-exponent monoid
algebra `AddMonoidAlgebra ℝ (σ →₀ ℚ)`. -/
noncomputable def mvToRatPoly : MvPolynomial σ ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ (σ →₀ ℚ) :=
  MvPolynomial.aeval fun i ↦ AddMonoidAlgebra.single (Finsupp.single i (1 : ℚ)) (1 : ℝ)

/-- Definitional formula for `Optimization.SONC.mvToRatPoly`. -/
theorem mvToRatPoly_def :
    (mvToRatPoly : MvPolynomial σ ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ (σ →₀ ℚ)) =
      MvPolynomial.aeval fun i ↦ AddMonoidAlgebra.single (Finsupp.single i (1 : ℚ)) (1 : ℝ) := rfl

theorem mvToRatPoly_C (c : ℝ) :
    (mvToRatPoly (C c) : AddMonoidAlgebra ℝ (σ →₀ ℚ)) = AddMonoidAlgebra.single 0 c := by
  simp only [mvToRatPoly, MvPolynomial.aeval_C, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]

@[simp]
theorem mvToRatPoly_X (i : σ) :
    (mvToRatPoly (X i) : AddMonoidAlgebra ℝ (σ →₀ ℚ)) =
      AddMonoidAlgebra.single (Finsupp.single i (1 : ℚ)) 1 := by
  simp [mvToRatPoly]

@[simp]
theorem mvToRatPoly_monomial (α : σ →₀ ℕ) (c : ℝ) :
    mvToRatPoly (monomial α c) = AddMonoidAlgebra.single (natVecToRat α) c := by
  classical
  rw [monomial_eq, map_mul, mvToRatPoly_C, Finsupp.prod, map_prod]
  have hprod : ∏ i ∈ α.support, mvToRatPoly (X i ^ α i) =
      AddMonoidAlgebra.single (natVecToRat α) (1 : ℝ) := by
    simp only [map_pow, mvToRatPoly_X, AddMonoidAlgebra.single_pow, one_pow]
    have hsum : ∑ i ∈ α.support, α i • Finsupp.single i (1 : ℚ) = natVecToRat α := by
      ext j
      rw [natVecToRat_apply]
      have hval : ∀ s : Finset σ,
          (∑ i ∈ s, α i • Finsupp.single i (1 : ℚ)) j = if j ∈ s then (α j : ℚ) else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.smul_apply, ih]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
      rw [hval α.support]
      by_cases hj : j ∈ α.support
      · simp [hj]
      · simp [hj, Finsupp.notMem_support_iff.mp hj]
    rw [← hsum]
    induction α.support using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hprod, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem coeff_mvToRatPoly_natVecToRat (f : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (mvToRatPoly f).coeff (natVecToRat α) = f.coeff α := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial β b =>
    simp [mvToRatPoly_monomial, Finsupp.single_apply, natVecToRat_injective.eq_iff,
      coeff_monomial]
  | add p q hp hq => simp [hp, hq]

theorem coeff_mvToRatPoly_eq_zero_of_forall_ne (f : MvPolynomial σ ℝ) {u : σ →₀ ℚ}
    (hu : ∀ α : σ →₀ ℕ, natVecToRat α ≠ u) : (mvToRatPoly f).coeff u = 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial β b =>
    simp [mvToRatPoly_monomial, hu β]
  | add p q hp hq => simp [hp, hq]

theorem mvToRatPoly_injective : Function.Injective (mvToRatPoly (σ := σ)) := by
  intro f g h
  ext α
  rw [← coeff_mvToRatPoly_natVecToRat f α, ← coeff_mvToRatPoly_natVecToRat g α, h]

@[simp]
theorem mvToRatPoly_inj {f g : MvPolynomial σ ℝ} : mvToRatPoly f = mvToRatPoly g ↔ f = g :=
  mvToRatPoly_injective.eq_iff

/-- Rational exponent dilation `x^u ↦ x^(r • u)` on `AddMonoidAlgebra ℝ (σ →₀ ℚ)`. -/
noncomputable def scaleRatPoly (r : ℚ) :
    AddMonoidAlgebra ℝ (σ →₀ ℚ) →ₐ[ℝ] AddMonoidAlgebra ℝ (σ →₀ ℚ) :=
  AddMonoidAlgebra.lift ℝ _ _
    { toFun := fun u ↦ AddMonoidAlgebra.single (r • u.toAdd) (1 : ℝ)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun u v ↦ by
        simp [toAdd_mul, smul_add, AddMonoidAlgebra.single_mul_single] }

/-- Definitional formula for `Optimization.SONC.scaleRatPoly`. -/
theorem scaleRatPoly_def (r : ℚ) :
    (scaleRatPoly r : AddMonoidAlgebra ℝ (σ →₀ ℚ) →ₐ[ℝ] AddMonoidAlgebra ℝ (σ →₀ ℚ)) =
      AddMonoidAlgebra.lift ℝ _ _
        { toFun := fun u ↦ AddMonoidAlgebra.single (r • u.toAdd) (1 : ℝ)
          map_one' := by simp [AddMonoidAlgebra.one_def]
          map_mul' := fun u v ↦ by
            simp [toAdd_mul, smul_add, AddMonoidAlgebra.single_mul_single] } := rfl

@[simp]
theorem scaleRatPoly_single (r : ℚ) (u : σ →₀ ℚ) (c : ℝ) :
    scaleRatPoly r (AddMonoidAlgebra.single u c) = AddMonoidAlgebra.single (r • u) c := by
  simp [scaleRatPoly]

@[simp]
theorem scaleRatPoly_one (h : AddMonoidAlgebra ℝ (σ →₀ ℚ)) :
    scaleRatPoly (1 : ℚ) h = h := by
  have heq : scaleRatPoly (1 : ℚ) = AlgHom.id ℝ (AddMonoidAlgebra ℝ (σ →₀ ℚ)) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro u; simp
    · exact Subsingleton.elim _ _
  exact DFunLike.congr_fun heq h

@[simp]
theorem scaleRatPoly_mul (r s : ℚ) (h : AddMonoidAlgebra ℝ (σ →₀ ℚ)) :
    scaleRatPoly r (scaleRatPoly s h) = scaleRatPoly (r * s) h := by
  have heq : (scaleRatPoly r).comp (scaleRatPoly s) =
      (scaleRatPoly (r * s) : AddMonoidAlgebra ℝ (σ →₀ ℚ) →ₐ[ℝ] _) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro u; simp [mul_smul]
    · exact Subsingleton.elim _ _
  exact DFunLike.congr_fun heq h

theorem scaleRatPoly_injective {r : ℚ} (hr : r ≠ 0) :
    Function.Injective (scaleRatPoly (σ := σ) r) := by
  intro x y h
  have h' := congrArg (scaleRatPoly r⁻¹) h
  simpa [inv_mul_cancel₀ hr] using h'

/-- Natural-number exponent dilation `x_i ↦ x_i ^ r` on `MvPolynomial σ ℝ`. -/
noncomputable def scaleMvPoly (r : ℕ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  MvPolynomial.aeval fun i ↦ X i ^ r

/-- Definitional formula for `Optimization.SONC.scaleMvPoly`. -/
theorem scaleMvPoly_def (r : ℕ) :
    (scaleMvPoly r : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ) =
      MvPolynomial.aeval fun i ↦ X i ^ r := rfl

theorem scaleMvPoly_C (r : ℕ) (c : ℝ) : scaleMvPoly (σ := σ) r (C c) = C c := by
  simp [scaleMvPoly]

theorem scaleMvPoly_X (r : ℕ) (i : σ) : scaleMvPoly (σ := σ) r (X i) = X i ^ r := by
  simp [scaleMvPoly]

@[simp]
theorem scaleMvPoly_monomial (r : ℕ) (α : σ →₀ ℕ) (c : ℝ) :
    scaleMvPoly r (monomial α c) = monomial (r • α) c := by
  classical
  rw [monomial_eq, map_mul, scaleMvPoly_C, Finsupp.prod, map_prod]
  have hprod : ∏ i ∈ α.support, scaleMvPoly r (X i ^ α i) = monomial (r • α) (1 : ℝ) := by
    simp only [map_pow, scaleMvPoly_X, ← pow_mul]
    rw [monomial_eq, C_1, one_mul, Finsupp.prod]
    have hfun : (fun i ↦ (X i : MvPolynomial σ ℝ) ^ (r * α i)) =
        fun i ↦ X i ^ ((r • α) i) := by
      ext i; simp [Finsupp.smul_apply, smul_eq_mul]
    rw [hfun]
    refine (Finset.prod_subset (Finsupp.support_smul : (r • α).support ⊆ α.support)
      fun i _ hi ↦ ?_).symm
    have h0 : (r • α) i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [h0, pow_zero]
  rw [hprod, C_mul_monomial, mul_one]

theorem eval_scaleMvPoly (r : ℕ) (f : MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval x (scaleMvPoly r f) = eval (fun i ↦ x i ^ r) f := by
  change (MvPolynomial.aeval x) (scaleMvPoly r f) = (MvPolynomial.aeval fun i ↦ x i ^ r) f
  rw [← AlgHom.comp_apply, scaleMvPoly, MvPolynomial.comp_aeval]
  congr 1; ext i; simp

@[simp]
theorem mvToRatPoly_scaleMvPoly (r : ℕ) (f : MvPolynomial σ ℝ) :
    mvToRatPoly (scaleMvPoly r f) = scaleRatPoly (r : ℚ) (mvToRatPoly f) := by
  have heq : mvToRatPoly.comp (scaleMvPoly r) =
      (scaleRatPoly (σ := σ) (r : ℚ)).comp mvToRatPoly := by
    ext i
    simp [scaleMvPoly_X, AddMonoidAlgebra.single_pow]
  exact DFunLike.congr_fun heq f

theorem coeff_scaleMvPoly_nsmul {r : ℕ} (hr : 0 < r) (f : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (scaleMvPoly r f).coeff (r • α) = f.coeff α := by
  classical
  rw [← coeff_mvToRatPoly_natVecToRat, mvToRatPoly_scaleMvPoly, natVecToRat_nsmul]
  induction f using MvPolynomial.induction_on' with
  | monomial β b =>
    simp only [mvToRatPoly_monomial, scaleRatPoly_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, coeff_monomial]
    have hinj : (r : ℚ) • natVecToRat β = (r : ℚ) • natVecToRat α ↔ β = α := by
      rw [(smul_right_injective (σ →₀ ℚ) (Nat.cast_ne_zero.mpr hr.ne')).eq_iff,
        natVecToRat_injective.eq_iff]
    simp [hinj]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hp hq ⊢
    rw [hp, hq]

theorem coeff_scaleMvPoly_eq_zero_of_forall_ne (r : ℕ) (f : MvPolynomial σ ℝ) {δ : σ →₀ ℕ}
    (hδ : ∀ α : σ →₀ ℕ, r • α ≠ δ) : (scaleMvPoly r f).coeff δ = 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial β b =>
    rw [scaleMvPoly_monomial, coeff_monomial]
    simp [hδ β]
  | add p q hp hq => simp [hp, hq]

theorem scaleMvPoly_injective {r : ℕ} (hr : 0 < r) :
    Function.Injective (scaleMvPoly (σ := σ) r) := by
  intro f g h
  ext α
  rw [← coeff_scaleMvPoly_nsmul hr f α, ← coeff_scaleMvPoly_nsmul hr g α, h]

/-- Rational binomial square `(a x^γ - b x^δ)^2` in `AddMonoidAlgebra ℝ (σ →₀ ℚ)`. -/
noncomputable def ratBinomSq (a b : ℝ) (γ δ : σ →₀ ℚ) : AddMonoidAlgebra ℝ (σ →₀ ℚ) :=
  (AddMonoidAlgebra.single γ a - AddMonoidAlgebra.single δ b) ^ 2

/-- Definitional formula for `Optimization.SONC.ratBinomSq`. -/
theorem ratBinomSq_def (a b : ℝ) (γ δ : σ →₀ ℚ) :
    ratBinomSq a b γ δ = (AddMonoidAlgebra.single γ a - AddMonoidAlgebra.single δ b) ^ 2 := rfl

/-- Expanded polynomial form of `Optimization.SONC.ratBinomSq`. -/
theorem ratBinomSq_eq (a b : ℝ) (γ δ : σ →₀ ℚ) :
    ratBinomSq a b γ δ =
      AddMonoidAlgebra.single (2 • γ) (a ^ 2) +
      AddMonoidAlgebra.single (2 • δ) (b ^ 2) -
      AddMonoidAlgebra.single (γ + δ) (2 * a * b) := by
  rw [ratBinomSq, sub_sq, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, mul_assoc,
    AddMonoidAlgebra.single_mul_single]
  have h2 : (2 : AddMonoidAlgebra ℝ (σ →₀ ℚ)) * AddMonoidAlgebra.single (γ + δ) (a * b) =
      AddMonoidAlgebra.single (γ + δ) (2 * a * b) := by
    rw [two_mul, ← AddMonoidAlgebra.single_add]
    congr 1; ring
  rw [h2]; ring

/-- Rational `2 × 2` symmetric quadratic form
`[x^γ, x^δ] Q [x^γ, x^δ]ᵀ = Q₀₀ x^(2γ) + Q₁₁ x^(2δ) + 2 Q₀₁ x^(γ + δ)`. -/
noncomputable def ratQuadraticForm (Q : Matrix.SymmFrobenius (Fin 2)) (γ δ : σ →₀ ℚ) :
    AddMonoidAlgebra ℝ (σ →₀ ℚ) :=
  AddMonoidAlgebra.single (2 • γ) (Q.toMatrix 0 0) +
    AddMonoidAlgebra.single (2 • δ) (Q.toMatrix 1 1) +
    AddMonoidAlgebra.single (γ + δ) (2 * Q.toMatrix 0 1)

/-- Definitional formula for `Optimization.SONC.ratQuadraticForm`. -/
theorem ratQuadraticForm_def (Q : Matrix.SymmFrobenius (Fin 2)) (γ δ : σ →₀ ℚ) :
    ratQuadraticForm Q γ δ =
      AddMonoidAlgebra.single (2 • γ) (Q.toMatrix 0 0) +
      AddMonoidAlgebra.single (2 • δ) (Q.toMatrix 1 1) +
      AddMonoidAlgebra.single (γ + δ) (2 * Q.toMatrix 0 1) := rfl

@[simp]
theorem ratQuadraticForm_zero (γ δ : σ →₀ ℚ) :
    ratQuadraticForm (0 : Matrix.SymmFrobenius (Fin 2)) γ δ = 0 := by
  simp [ratQuadraticForm]

theorem ratQuadraticForm_add (Q₁ Q₂ : Matrix.SymmFrobenius (Fin 2)) (γ δ : σ →₀ ℚ) :
    ratQuadraticForm (Q₁ + Q₂) γ δ = ratQuadraticForm Q₁ γ δ + ratQuadraticForm Q₂ γ δ := by
  simp only [ratQuadraticForm, map_add, Matrix.add_apply, mul_add, AddMonoidAlgebra.single_add]
  ring

theorem ratQuadraticForm_smul (c : ℝ) (Q : Matrix.SymmFrobenius (Fin 2)) (γ δ : σ →₀ ℚ) :
    ratQuadraticForm (c • Q) γ δ = c • ratQuadraticForm Q γ δ := by
  simp only [ratQuadraticForm, map_smul, Matrix.smul_apply, smul_eq_mul, smul_add,
    AddMonoidAlgebra.smul_single]
  congr 1; congr 1; simp [mul_left_comm]

theorem ratBinomSq_eq_ratQuadraticForm (a b : ℝ) (γ δ : σ →₀ ℚ) :
    ratBinomSq a b γ δ =
      ratQuadraticForm (Matrix.SymmFrobenius.outerSelf !₂[a, -b]) γ δ := by
  rw [ratBinomSq_eq, ratQuadraticForm]
  ext u
  classical
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
    Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> ring

/-- Sylvester criterion for `2 × 2` symmetric positive semidefinite matrices in
`ProperCone.psdCone`. -/
theorem mem_psdCone_fin2_iff {Q : Matrix.SymmFrobenius (Fin 2)} :
    Q ∈ ProperCone.psdCone (Fin 2) ↔
      0 ≤ Q.toMatrix 0 0 ∧ 0 ≤ Q.toMatrix 1 1 ∧
        Q.toMatrix 0 1 ^ 2 ≤ Q.toMatrix 0 0 * Q.toMatrix 1 1 := by
  rw [ProperCone.mem_psdCone_iff]
  constructor
  · intro hQ
    refine ⟨hQ.diag_nonneg, hQ.diag_nonneg, ?_⟩
    have h10 : Q.toMatrix 1 0 = Q.toMatrix 0 1 := Q.toMatrix_apply_comm 1 0
    rcases eq_or_lt_of_le (hQ.diag_nonneg (i := 0)) with h0 | hpos
    · have h01 : Q.toMatrix 0 1 = 0 := by
        by_contra hne
        let t : ℝ := -(Q.toMatrix 1 1 + 1) / (2 * Q.toMatrix 0 1)
        let x : Fin 2 → ℝ := ![t, 1]
        have hx := hQ.dotProduct_mulVec_nonneg x
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, x,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, ← h0] at hx
        have hval : t * (0 * t + Q.toMatrix 0 1 * 1) +
            1 * (Q.toMatrix 0 1 * t + Q.toMatrix 1 1 * 1) = -1 := by
          dsimp only [t]; field_simp [hne]; ring
        linarith
      rw [h01, ← h0]; norm_num
    · let x : Fin 2 → ℝ := ![Q.toMatrix 0 1, -Q.toMatrix 0 0]
      have hx := hQ.dotProduct_mulVec_nonneg x
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, x,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h10] at hx
      have hfac :
          Q.toMatrix 0 1 * (Q.toMatrix 0 0 * Q.toMatrix 0 1 + Q.toMatrix 0 1 * -Q.toMatrix 0 0) +
          -Q.toMatrix 0 0 * (Q.toMatrix 0 1 * Q.toMatrix 0 1 + Q.toMatrix 1 1 * -Q.toMatrix 0 0) =
          Q.toMatrix 0 0 * (Q.toMatrix 0 0 * Q.toMatrix 1 1 - Q.toMatrix 0 1 ^ 2) := by ring
      rw [hfac] at hx
      have := nonneg_of_mul_nonneg_right hx hpos
      linarith
  · rintro ⟨h00, h11, hdet⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Q.isHermitian_toMatrix fun x ↦ ?_
    have h10 : Q.toMatrix 1 0 = Q.toMatrix 0 1 := Q.toMatrix_apply_comm 1 0
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    rcases eq_or_lt_of_le h00 with h0 | hpos
    · have h01 : Q.toMatrix 0 1 = 0 := by
        rw [← h0, zero_mul] at hdet
        nlinarith [sq_nonneg (Q.toMatrix 0 1)]
      rw [← h0, h01]
      nlinarith [sq_nonneg (x 1)]
    · have hcs : x 0 * (Q.toMatrix 0 0 * x 0 + Q.toMatrix 0 1 * x 1) +
          x 1 * (Q.toMatrix 0 1 * x 0 + Q.toMatrix 1 1 * x 1) =
          Q.toMatrix 0 0 * (x 0 + Q.toMatrix 0 1 / Q.toMatrix 0 0 * x 1) ^ 2 +
          (Q.toMatrix 0 0 * Q.toMatrix 1 1 - Q.toMatrix 0 1 ^ 2) / Q.toMatrix 0 0 * x 1 ^ 2 := by
        field_simp [hpos.ne']; ring
      rw [hcs]
      exact add_nonneg (mul_nonneg hpos.le (sq_nonneg _))
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hdet) hpos.le) (sq_nonneg _))

/-- Every `2 × 2` PSD quadratic form decomposes as a sum of two rational binomial squares. -/
theorem ratQuadraticForm_eq_add_ratBinomSq_of_mem_psdCone {Q : Matrix.SymmFrobenius (Fin 2)}
    (hQ : Q ∈ ProperCone.psdCone (Fin 2)) (γ δ : σ →₀ ℚ) :
    ∃ a₁ b₁ a₂ b₂ : ℝ,
      ratQuadraticForm Q γ δ = ratBinomSq a₁ b₁ γ δ + ratBinomSq a₂ b₂ γ δ := by
  obtain ⟨h00, h11, hdet⟩ := mem_psdCone_fin2_iff.mp hQ
  rcases eq_or_lt_of_le h00 with h0 | hpos
  · have h01 : Q.toMatrix 0 1 = 0 := by
      rw [← h0, zero_mul] at hdet; nlinarith [sq_nonneg (Q.toMatrix 0 1)]
    refine ⟨0, √(Q.toMatrix 1 1), 0, 0, ?_⟩
    rw [ratQuadraticForm, ratBinomSq_eq, ratBinomSq_eq, ← h0, h01]
    simp [Real.sq_sqrt h11]
  · have hrem : 0 ≤ Q.toMatrix 1 1 - Q.toMatrix 0 1 ^ 2 / Q.toMatrix 0 0 := by
      rw [sub_nonneg, div_le_iff₀ hpos]; linarith
    refine ⟨√(Q.toMatrix 0 0), -Q.toMatrix 0 1 / √(Q.toMatrix 0 0), 0,
      √(Q.toMatrix 1 1 - Q.toMatrix 0 1 ^ 2 / Q.toMatrix 0 0), ?_⟩
    rw [ratQuadraticForm, ratBinomSq_eq, ratBinomSq_eq]
    have hsq0 : √(Q.toMatrix 0 0) ^ 2 = Q.toMatrix 0 0 := Real.sq_sqrt h00
    have hsq_pos : 0 < √(Q.toMatrix 0 0) := Real.sqrt_pos.mpr hpos
    have hb1 : (-Q.toMatrix 0 1 / √(Q.toMatrix 0 0)) ^ 2 =
        Q.toMatrix 0 1 ^ 2 / Q.toMatrix 0 0 := by
      rw [div_pow, neg_sq, hsq0]
    have hsq_rem : √(Q.toMatrix 1 1 - Q.toMatrix 0 1 ^ 2 / Q.toMatrix 0 0) ^ 2 =
        Q.toMatrix 1 1 - Q.toMatrix 0 1 ^ 2 / Q.toMatrix 0 0 := Real.sq_sqrt hrem
    have hcross : 2 * √(Q.toMatrix 0 0) * (-Q.toMatrix 0 1 / √(Q.toMatrix 0 0)) =
        -(2 * Q.toMatrix 0 1) := by
      field_simp [hsq_pos.ne']
    rw [hsq0, hb1, hsq_rem, hcross]
    ext u
    classical
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> ring

/-- Predicate characterizing sums of binomial squares with nonnegative rational exponents
(`SOBS`) in `AddMonoidAlgebra ℝ (σ →₀ ℚ)`. -/
def IsRationalSOBS (h : AddMonoidAlgebra ℝ (σ →₀ ℚ)) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → ℝ) (γ δ : Fin k → (σ →₀ ℚ)),
    (∀ j i, 0 ≤ γ j i ∧ 0 ≤ δ j i) ∧
    h = ∑ j, ratBinomSq (a j) (b j) (γ j) (δ j)

/-- Definitional formula for `Optimization.SONC.IsRationalSOBS`. -/
theorem isRationalSOBS_def (h : AddMonoidAlgebra ℝ (σ →₀ ℚ)) :
    IsRationalSOBS h ↔
      ∃ (k : ℕ) (a b : Fin k → ℝ) (γ δ : Fin k → (σ →₀ ℚ)),
        (∀ j i, 0 ≤ γ j i ∧ 0 ≤ δ j i) ∧
        h = ∑ j, ratBinomSq (a j) (b j) (γ j) (δ j) := Iff.rfl

/-- Characterization of `Optimization.SONC.IsRationalSOBS`. -/
@[grind =]
theorem isRationalSOBS_iff {h : AddMonoidAlgebra ℝ (σ →₀ ℚ)} :
    IsRationalSOBS h ↔
      ∃ (k : ℕ) (a b : Fin k → ℝ) (γ δ : Fin k → (σ →₀ ℚ)),
        (∀ j i, 0 ≤ γ j i ∧ 0 ≤ δ j i) ∧
        h = ∑ j, ratBinomSq (a j) (b j) (γ j) (δ j) := Iff.rfl

theorem isRationalSOBS_zero : IsRationalSOBS (0 : AddMonoidAlgebra ℝ (σ →₀ ℚ)) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

theorem ratBinomSq_isRationalSOBS (a b : ℝ) {γ δ : σ →₀ ℚ}
    (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) :
    IsRationalSOBS (ratBinomSq a b γ δ) :=
  ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ γ, fun _ ↦ δ, fun _ i ↦ ⟨hγ i, hδ i⟩, by simp⟩

theorem IsRationalSOBS.add {h₁ h₂ : AddMonoidAlgebra ℝ (σ →₀ ℚ)}
    (hh₁ : IsRationalSOBS h₁) (hh₂ : IsRationalSOBS h₂) :
    IsRationalSOBS (h₁ + h₂) := by
  obtain ⟨k₁, a₁, b₁, γ₁, δ₁, hnn₁, rfl⟩ := hh₁
  obtain ⟨k₂, a₂, b₂, γ₂, δ₂, hnn₂, rfl⟩ := hh₂
  refine ⟨k₁ + k₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, Fin.addCases γ₁ γ₂,
    Fin.addCases δ₁ δ₂, fun j i ↦ ?_, ?_⟩
  · cases j using Fin.addCases with
    | left j₁ => simpa using hnn₁ j₁ i
    | right j₂ => simpa using hnn₂ j₂ i
  · rw [Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by simp

theorem IsRationalSOBS.smul {c : ℝ} (hc : 0 ≤ c) {h : AddMonoidAlgebra ℝ (σ →₀ ℚ)}
    (hh : IsRationalSOBS h) : IsRationalSOBS (c • h) := by
  obtain ⟨k, a, b, γ, δ, hnn, rfl⟩ := hh
  refine ⟨k, fun j ↦ √c * a j, fun j ↦ √c * b j, γ, δ, hnn, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ratBinomSq_eq, ratBinomSq_eq, smul_sub, smul_add, AddMonoidAlgebra.smul_single,
    AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt hc]
  have hc2 : c * (2 * a j * b j) = 2 * (√c * a j) * (√c * b j) := by
    calc c * (2 * a j * b j) = √c ^ 2 * (2 * a j * b j) := by rw [Real.sq_sqrt hc]
      _ = 2 * (√c * a j) * (√c * b j) := by ring
  rw [hc2]

theorem isRationalSOBS_sum {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℝ (σ →₀ ℚ))
    (hf : ∀ i ∈ s, IsRationalSOBS (f i)) : IsRationalSOBS (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalSOBS_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem single_even_isRationalSOBS {γ : σ →₀ ℚ} (hγ : ∀ i, 0 ≤ γ i) {c : ℝ} (hc : 0 ≤ c) :
    IsRationalSOBS (AddMonoidAlgebra.single (2 • γ) c) := by
  have heq : AddMonoidAlgebra.single (2 • γ) c = ratBinomSq (√c) 0 γ 0 := by
    rw [ratBinomSq_eq, Real.sq_sqrt hc]
    simp
  rw [heq]
  exact ratBinomSq_isRationalSOBS (√c) 0 hγ (fun _ ↦ le_rfl)

theorem single_nonneg_isRationalSOBS {u : σ →₀ ℚ} (hu : ∀ i, 0 ≤ u i) {c : ℝ} (hc : 0 ≤ c) :
    IsRationalSOBS (AddMonoidAlgebra.single u c) := by
  have h2 : 2 • ((1 / 2 : ℚ) • u) = u := by
    ext i; simp [two_smul]; ring
  rw [← h2]
  exact single_even_isRationalSOBS (fun i ↦ mul_nonneg (by norm_num) (hu i)) hc

theorem ratQuadraticForm_isRationalSOBS {Q : Matrix.SymmFrobenius (Fin 2)}
    (hQ : Q ∈ ProperCone.psdCone (Fin 2)) {γ δ : σ →₀ ℚ}
    (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) :
    IsRationalSOBS (ratQuadraticForm Q γ δ) := by
  obtain ⟨a₁, b₁, a₂, b₂, heq⟩ := ratQuadraticForm_eq_add_ratBinomSq_of_mem_psdCone hQ γ δ
  rw [heq]
  exact (ratBinomSq_isRationalSOBS a₁ b₁ hγ hδ).add (ratBinomSq_isRationalSOBS a₂ b₂ hγ hδ)


/-- Positivity of rational monomial evaluations on positive orthant vectors. -/
lemma rpowProd_pos {x : σ → ℝ} (hx : ∀ i, 0 < x i) (u : σ →₀ ℚ) :
    0 < ∏ i ∈ u.support, x i ^ (u i : ℝ) :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _

private lemma rpowProd_eq_subset {x : σ → ℝ} (u : σ →₀ ℚ) {s : Finset σ} (hs : u.support ⊆ s) :
    ∏ i ∈ u.support, x i ^ (u i : ℝ) = ∏ i ∈ s, x i ^ (u i : ℝ) :=
  Finset.prod_subset hs fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, Rat.cast_zero, Real.rpow_zero]

/-- Multiplicativity of rational monomial evaluations over exponent addition. -/
lemma rpowProd_add {x : σ → ℝ} (hx : ∀ i, 0 < x i) (u v : σ →₀ ℚ) :
    (∏ i ∈ (u + v).support, x i ^ ((u + v) i : ℝ)) =
      (∏ i ∈ u.support, x i ^ (u i : ℝ)) * (∏ i ∈ v.support, x i ^ (v i : ℝ)) := by
  classical
  let s := u.support ∪ v.support
  have hs_uv : (u + v).support ⊆ s := Finsupp.support_add
  rw [rpowProd_eq_subset (u + v) hs_uv, rpowProd_eq_subset u Finset.subset_union_left,
    rpowProd_eq_subset v Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.add_apply, Rat.cast_add, Real.rpow_add (hx i)]

/-- Compatibility of rational monomial evaluation with natural-exponent monomials. -/
lemma rpowProd_natVecToRat {x : σ → ℝ} (α : σ →₀ ℕ) :
    ∏ i ∈ (natVecToRat α).support, x i ^ ((natVecToRat α) i : ℝ) = eval x (monomial α 1) := by
  have hsup : (natVecToRat α).support = α.support := by
    ext i
    simp [natVecToRat_apply]
  rw [hsup, eval_monomial, one_mul, Finsupp.prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [natVecToRat_apply, Rat.cast_natCast, Real.rpow_natCast]

/-- Evaluation of a rational-exponent sum in `AddMonoidAlgebra ℝ (σ →₀ ℚ)` on `x`. -/
noncomputable def evalRatSum (x : σ → ℝ) (h : AddMonoidAlgebra ℝ (σ →₀ ℚ)) : ℝ :=
  Finsupp.sum h.coeff fun u a ↦ a * ∏ i ∈ u.support, x i ^ (u i : ℝ)

/-- Definitional formula for `Optimization.SONC.evalRatSum`. -/
theorem evalRatSum_def (x : σ → ℝ) (h : AddMonoidAlgebra ℝ (σ →₀ ℚ)) :
    evalRatSum x h = Finsupp.sum h.coeff fun u a ↦ a * ∏ i ∈ u.support, x i ^ (u i : ℝ) :=
  rfl

/-- Additivity of `evalRatSum`. -/
lemma evalRatSum_add (x : σ → ℝ) (h₁ h₂ : AddMonoidAlgebra ℝ (σ →₀ ℚ)) :
    evalRatSum x (h₁ + h₂) = evalRatSum x h₁ + evalRatSum x h₂ := by
  rw [evalRatSum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

/-- Finite-sum linearity of `evalRatSum`. -/
lemma evalRatSum_sum {ι : Type*} (s : Finset ι) (x : σ → ℝ)
    (f : ι → AddMonoidAlgebra ℝ (σ →₀ ℚ)) :
    evalRatSum x (∑ i ∈ s, f i) = ∑ i ∈ s, evalRatSum x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRatSum]
  | @insert a t ha ih => rw [Finset.sum_insert ha, evalRatSum_add, ih, Finset.sum_insert ha]

/-- Evaluation of a single rational-exponent term via `evalRatSum`. -/
lemma evalRatSum_single (x : σ → ℝ) (u : σ →₀ ℚ) (a : ℝ) :
    evalRatSum x (AddMonoidAlgebra.single u a) = a * ∏ i ∈ u.support, x i ^ (u i : ℝ) := by
  rw [evalRatSum, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- Compatibility of `evalRatSum` with `mvToRatPoly` and `MvPolynomial.eval`. -/
lemma evalRatSum_mvToRatPoly (x : σ → ℝ) (f : MvPolynomial σ ℝ) :
    evalRatSum x (mvToRatPoly f) = eval x f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [mvToRatPoly_monomial, evalRatSum_single, rpowProd_natVecToRat, eval_monomial,
      eval_monomial, one_mul, mul_comm]
  | add p q hp hq =>
    rw [map_add, evalRatSum_add, eval_add, hp, hq]

/-- Evaluation of `ratBinomSq` as a squared difference on positive orthant points. -/
lemma evalRatSum_ratBinomSq {x : σ → ℝ} (hx : ∀ i, 0 < x i) (a b : ℝ) (γ δ : σ →₀ ℚ) :
    evalRatSum x (ratBinomSq a b γ δ) =
      (a * (∏ i ∈ γ.support, x i ^ (γ i : ℝ)) -
        b * (∏ i ∈ δ.support, x i ^ (δ i : ℝ))) ^ 2 := by
  rw [ratBinomSq_eq, sub_eq_add_neg, evalRatSum_add, evalRatSum_add,
    ← AddMonoidAlgebra.single_neg, evalRatSum_single, evalRatSum_single, evalRatSum_single]
  have h2γ : 2 • γ = γ + γ := two_smul ℕ γ
  have h2δ : 2 • δ = δ + δ := two_smul ℕ δ
  rw [h2γ, h2δ, rpowProd_add hx γ γ, rpowProd_add hx δ δ, rpowProd_add hx γ δ]
  ring

end MonoidAlgebraSOBS

end Optimization.SONC
