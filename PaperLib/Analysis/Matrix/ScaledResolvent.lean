module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Scaled Matrix Resolvents, Push-Through Identities, Sherman–Morrison Updates, and Neumann Bounds

This module develops algebraic and spectral-norm API for the scaled matrix resolvent
`R(A, a) = (1 - a⁻¹ • A)⁻¹` over arbitrary fields and over `[RCLike 𝕜]` / `ℝ` with the
Euclidean operator norm (`Matrix.Norms.L2Operator`). All results are universe-polymorphic over
finite index types and are proved under standard Lean axioms.

1. **Scaled resolvent and first resolvent identities**: definition `Matrix.scaledResolvent`,
   scaling relation `scaledResolvent A a = a • (a • 1 - A)⁻¹`, left/right resolvent expansions,
   the two-point resolvent difference identity, and transpose compatibility.
2. **Rectangular push-through and symmetric transpose commutation**: Sylvester–Jacobson unit
   equivalence `IsUnit (1 - a⁻¹ • (A * B)) ↔ IsUnit (1 - a⁻¹ • (B * A))` for rectangular matrices
   `A : Matrix m n K`, `B : Matrix n m K`, bullet-pencil push-through
   `A * (c • 1 - B * A)⁻¹ = (c • 1 - A * B)⁻¹ * A`, scaled-resolvent push-through, and
   transpose commutation `R(S₁ * S₂, a) * S₁ = S₁ * (R(S₁ * S₂, a))ᵀ` for symmetric `S₁, S₂`.
3. **Sherman–Morrison rank-one inverse update**: rank-one trace evaluation
   `(M * vecMulVec u v).trace = dotProduct v (M *ᵥ u)`, nonvanishing of the Sherman–Morrison
   denominator `1 + dotProduct v (B⁻¹ *ᵥ u) ≠ 0`, rank-one inverse update
   `A⁻¹ - B⁻¹ = -(1 + (B⁻¹ * (A - B)).trace)⁻¹ • (B⁻¹ * (A - B) * B⁻¹)`, and left/right
   action on the rank-one factors `u` and `v`.
4. **Neumann-series spectral-norm invertibility and bounds**: operator-norm lower bound for
   `1 - M`, invertibility and bound `‖(1 - M)⁻¹‖ ≤ (1 - ‖M‖)⁻¹` whenever `‖M‖ < 1` over
   `[RCLike 𝕜]`, and real scaled-resolvent invertibility, norm, and perturbation bounds for
   `‖A‖ < |a|`.
5. **Non-degenerate `Fin 2` witnesses**: explicit matrix witnesses (built with `Matrix.of`)
   verifying rectangular push-through, non-commuting symmetric transpose commutation,
   Sherman–Morrison updates, and sharp attainment of the Neumann spectral-norm bounds.

## Main declarations

- `Matrix.scaledResolvent`, `Matrix.scaledResolvent_def`,
  `Matrix.scaledResolvent_zero_matrix`, `Matrix.scaledResolvent_zero_scalar`,
  `Matrix.scaledResolvent_eq_smul_inv_sub`.
- `Matrix.scaledResolvent_mul_one_sub`, `Matrix.one_sub_mul_scaledResolvent`,
  `Matrix.scaledResolvent_eq_one_add_mul`, `Matrix.scaledResolvent_eq_one_add_mul_left`,
  `Matrix.scaledResolvent_sub_one`, `Matrix.scaledResolvent_sub_one_left`,
  `Matrix.scaledResolvent_sub_scaledResolvent`, `Matrix.scaledResolvent_transpose`.
- `Matrix.isUnit_one_sub_inv_smul_mul_iff`, `Matrix.isUnit_smul_one_sub_mul_iff`,
  `Matrix.mul_inv_sub_mul_eq_inv_sub_mul_mul`,
  `Matrix.scaledResolvent_mul_eq_mul_scaledResolvent`,
  `Matrix.mul_scaledResolvent_eq_scaledResolvent_mul`,
  `Matrix.scaledResolvent_mul_symm_eq_mul_transpose`,
  `Matrix.symm_mul_scaledResolvent_eq_transpose_mul`.
- `Matrix.trace_mul_vecMulVec_eq_dotProduct`, `Matrix.trace_vecMulVec_mul_eq_dotProduct`,
  `Matrix.shermanMorrison_denom_ne_zero`, `Matrix.shermanMorrison_trace_denom_ne_zero`,
  `Matrix.shermanMorrison_inv_mulVec`, `Matrix.shermanMorrison_vecMul_inv`,
  `Matrix.shermanMorrison_inv_sub_vecMulVec`, `Matrix.shermanMorrison_inv_sub`.
- `Matrix.l2_opNorm_one_sub_mulVec_ge`, `Matrix.isUnit_one_sub_of_l2_opNorm_lt`,
  `Matrix.l2_opNorm_one_sub_inv_le`, `Matrix.l2_opNorm_one_eq_one`,
  `Matrix.isUnit_one_sub_inv_smul_of_norm_lt`, `Matrix.isUnit_one_sub_inv_smul_of_l2_opNorm_le`,
  `Matrix.l2_opNorm_scaledResolvent_le`, `Matrix.l2_opNorm_scaledResolvent_sub_one_le`,
  `Matrix.abs_l2_opNorm_scaledResolvent_sub_one_le`.
- `Matrix.scaledResolvent_push_through_witness_fin_two`,
  `Matrix.scaledResolvent_symm_transpose_witness_fin_two`,
  `Matrix.shermanMorrison_witness_fin_two`,
  `Matrix.scaledResolvent_neumann_witness_fin_two`.

## Formalization notes

None.
-/

public section

namespace Matrix

/-! ### Scaled resolvent definition and first resolvent identities -/

section ScaledResolventAlgebra

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- The scaled matrix resolvent `(1 - a⁻¹ • A)⁻¹` of a square matrix `A` at scalar `a`. -/
noncomputable def scaledResolvent (A : Matrix n n K) (a : K) : Matrix n n K :=
  (1 - a⁻¹ • A)⁻¹

/-- Definitional unfolding lemma for `Matrix.scaledResolvent`. -/
theorem scaledResolvent_def (A : Matrix n n K) (a : K) :
    scaledResolvent A a = (1 - a⁻¹ • A)⁻¹ := by
  rfl

/-- The scaled resolvent of the zero matrix is the identity matrix. -/
@[simp]
theorem scaledResolvent_zero_matrix (a : K) :
    scaledResolvent (0 : Matrix n n K) a = 1 := by
  rw [scaledResolvent_def, smul_zero, sub_zero, inv_one]

/-- At scalar `0`, the totalized scaled resolvent evaluates to the identity matrix. -/
@[simp]
theorem scaledResolvent_zero_scalar (A : Matrix n n K) :
    scaledResolvent A (0 : K) = 1 := by
  rw [scaledResolvent_def, _root_.inv_zero, zero_smul, sub_zero, inv_one]

/-- For nonzero scalar `a`, the scaled resolvent equals `a • (a • 1 - A)⁻¹`. -/
theorem scaledResolvent_eq_smul_inv_sub (A : Matrix n n K) {a : K} (ha : a ≠ 0) :
    scaledResolvent A a = a • (a • (1 : Matrix n n K) - A)⁻¹ := by
  rw [scaledResolvent_def]
  have hfac : (1 : Matrix n n K) - a⁻¹ • A = a⁻¹ • (a • (1 : Matrix n n K) - A) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [hfac]
  by_cases hdet : IsUnit (a • (1 : Matrix n n K) - A).det
  · have hdet' : IsUnit (a⁻¹ • (a • (1 : Matrix n n K) - A)).det := by
      rw [det_smul]
      exact (IsUnit.mk0 a⁻¹ (inv_ne_zero ha)).pow _ |>.mul hdet
    have hmul : (a⁻¹ • (a • (1 : Matrix n n K) - A)) *
        (a • (a • (1 : Matrix n n K) - A)⁻¹) = 1 := by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, mul_nonsing_inv _ hdet]
    exact inv_eq_right_inv hmul
  · have hzero : (a • (1 : Matrix n n K) - A).det = 0 := by
      by_contra hne
      exact hdet (IsUnit.mk0 _ hne)
    have hzero' : (a⁻¹ • (a • (1 : Matrix n n K) - A)).det = 0 := by
      rw [det_smul, hzero, mul_zero]
    rw [nonsing_inv_apply_not_isUnit _ (by rw [hzero']; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ hdet, smul_zero]

/-- Right inverse identity for the scaled resolvent. -/
theorem scaledResolvent_mul_one_sub {A : Matrix n n K} {a : K}
    (h : IsUnit (1 - a⁻¹ • A)) :
    scaledResolvent A a * (1 - a⁻¹ • A) = 1 := by
  rw [scaledResolvent_def]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)

/-- Left inverse identity for the scaled resolvent. -/
theorem one_sub_mul_scaledResolvent {A : Matrix n n K} {a : K}
    (h : IsUnit (1 - a⁻¹ • A)) :
    (1 - a⁻¹ • A) * scaledResolvent A a = 1 := by
  rw [scaledResolvent_def]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)

/-- Right first-resolvent expansion `R(a) = 1 + a⁻¹ • (R(a) * A)`. -/
theorem scaledResolvent_eq_one_add_mul {A : Matrix n n K} {a : K}
    (h : IsUnit (1 - a⁻¹ • A)) :
    scaledResolvent A a = 1 + a⁻¹ • (scaledResolvent A a * A) := by
  have hmul := scaledResolvent_mul_one_sub h
  rw [mul_sub, mul_one, mul_smul_comm] at hmul
  exact eq_add_of_sub_eq hmul

/-- Left first-resolvent expansion `R(a) = 1 + a⁻¹ • (A * R(a))`. -/
theorem scaledResolvent_eq_one_add_mul_left {A : Matrix n n K} {a : K}
    (h : IsUnit (1 - a⁻¹ • A)) :
    scaledResolvent A a = 1 + a⁻¹ • (A * scaledResolvent A a) := by
  have hmul := one_sub_mul_scaledResolvent h
  rw [sub_mul, one_mul, smul_mul_assoc] at hmul
  exact eq_add_of_sub_eq hmul

/-- Right perturbation formula `R(a) - 1 = a⁻¹ • (R(a) * A)`. -/
theorem scaledResolvent_sub_one {A : Matrix n n K} {a : K}
    (h : IsUnit (1 - a⁻¹ • A)) :
    scaledResolvent A a - 1 = a⁻¹ • (scaledResolvent A a * A) :=
  sub_eq_iff_eq_add'.mpr (scaledResolvent_eq_one_add_mul h)

/-- Left perturbation formula `R(a) - 1 = a⁻¹ • (A * R(a))`. -/
theorem scaledResolvent_sub_one_left {A : Matrix n n K} {a : K}
    (h : IsUnit (1 - a⁻¹ • A)) :
    scaledResolvent A a - 1 = a⁻¹ • (A * scaledResolvent A a) :=
  sub_eq_iff_eq_add'.mpr (scaledResolvent_eq_one_add_mul_left h)

/-- Two-point first resolvent identity for the scaled resolvent. -/
theorem scaledResolvent_sub_scaledResolvent {A : Matrix n n K} {a b : K}
    (ha : IsUnit (1 - a⁻¹ • A)) (hb : IsUnit (1 - b⁻¹ • A)) :
    scaledResolvent A a - scaledResolvent A b =
      (a⁻¹ - b⁻¹) • (scaledResolvent A a * A * scaledResolvent A b) := by
  have hmid : (1 - b⁻¹ • A) - (1 - a⁻¹ • A) = (a⁻¹ - b⁻¹) • A := by
    rw [sub_smul]
    abel
  calc
    scaledResolvent A a - scaledResolvent A b
      = scaledResolvent A a * ((1 - b⁻¹ • A) * scaledResolvent A b) -
          (scaledResolvent A a * (1 - a⁻¹ • A)) * scaledResolvent A b := by
        rw [one_sub_mul_scaledResolvent hb, scaledResolvent_mul_one_sub ha, mul_one, one_mul]
    _ = scaledResolvent A a * ((1 - b⁻¹ • A) - (1 - a⁻¹ • A)) * scaledResolvent A b := by
        rw [← Matrix.mul_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = scaledResolvent A a * ((a⁻¹ - b⁻¹) • A) * scaledResolvent A b := by
        rw [hmid]
    _ = (a⁻¹ - b⁻¹) • (scaledResolvent A a * A * scaledResolvent A b) := by
        rw [mul_smul_comm, smul_mul_assoc]

/-- The transpose of a scaled resolvent is the scaled resolvent of the transpose. -/
theorem scaledResolvent_transpose (A : Matrix n n K) (a : K) :
    (scaledResolvent A a)ᵀ = scaledResolvent Aᵀ a := by
  rw [scaledResolvent_def, scaledResolvent_def, transpose_nonsing_inv,
    transpose_sub, transpose_one, transpose_smul]

end ScaledResolventAlgebra

/-! ### Rectangular push-through identities and symmetric transpose commutation -/

section PushThrough

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private theorem isUnit_one_sub_mul_aux {R : Type*} [Ring R]
    (A : Matrix m n R) (B : Matrix n m R) (h : IsUnit (1 - A * B)) :
    IsUnit (1 - B * A) := by
  rcases h with ⟨u, hu⟩
  set U : Matrix m m R := (↑u⁻¹ : Matrix m m R)
  refine ⟨⟨1 - B * A, 1 + B * U * A, ?_, ?_⟩, rfl⟩
  · have hmul : (1 - A * B) * U = 1 := by
      rw [← hu]
      exact u.mul_inv
    have hmul' : U - A * B * U = 1 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul] using hmul
    calc
      (1 - B * A) * (1 + B * U * A)
        = 1 - B * A + B * (U - A * B * U) * A := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 - B * A + B * (1 : Matrix m m R) * A := by rw [hmul']
      _ = 1 := by simp only [Matrix.mul_one, sub_add_cancel]
  · have hmul : U * (1 - A * B) = 1 := by
      rw [← hu]
      exact u.inv_mul
    have hmul' : U - U * A * B = 1 := by
      simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using hmul
    calc
      (1 + B * U * A) * (1 - B * A)
        = 1 - B * A + B * (U - U * A * B) * A := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_assoc]
          abel
      _ = 1 - B * A + B * (1 : Matrix m m R) * A := by rw [hmul']
      _ = 1 := by simp only [Matrix.mul_one, sub_add_cancel]

variable [Field K]

/-- Sylvester–Jacobson unit equivalence for scaled rectangular products
`1 - a⁻¹ • (A * B)` and `1 - a⁻¹ • (B * A)`. -/
theorem isUnit_one_sub_inv_smul_mul_iff (A : Matrix m n K) (B : Matrix n m K) (a : K) :
    IsUnit (1 - a⁻¹ • (A * B)) ↔ IsUnit (1 - a⁻¹ • (B * A)) := by
  constructor
  · intro h
    rw [← Matrix.smul_mul] at h
    have h' := isUnit_one_sub_mul_aux (a⁻¹ • A) B h
    rwa [Matrix.mul_smul] at h'
  · intro h
    rw [← Matrix.mul_smul] at h
    have h' := isUnit_one_sub_mul_aux B (a⁻¹ • A) h
    rwa [Matrix.smul_mul] at h'

/-- Sylvester–Jacobson unit equivalence for shifted pencils `c • 1 - A * B` and
`c • 1 - B * A` at any nonzero scalar `c`. -/
theorem isUnit_smul_one_sub_mul_iff (A : Matrix m n K) (B : Matrix n m K) {c : K}
    (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix m m K) - A * B) ↔ IsUnit (c • (1 : Matrix n n K) - B * A) := by
  have hL : c • (1 : Matrix m m K) - A * B =
      (c • (1 : Matrix m m K)) * (1 - c⁻¹ • (A * B)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hR : c • (1 : Matrix n n K) - B * A =
      (c • (1 : Matrix n n K)) * (1 - c⁻¹ • (B * A)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hcm : IsUnit (c • (1 : Matrix m m K)) := by
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (IsUnit.mk0 c hc).pow _
  have hcn : IsUnit (c • (1 : Matrix n n K)) := by
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (IsUnit.mk0 c hc).pow _
  rw [hL, hR, IsUnit.mul_iff, IsUnit.mul_iff, and_iff_right hcm, and_iff_right hcn]
  exact isUnit_one_sub_inv_smul_mul_iff A B c

/-- Rectangular bullet-pencil push-through identity
`A * (c • 1 - B * A)⁻¹ = (c • 1 - A * B)⁻¹ * A`. -/
theorem mul_inv_sub_mul_eq_inv_sub_mul_mul (A : Matrix m n K) (B : Matrix n m K) (c : K)
    (hBA : IsUnit (c • (1 : Matrix n n K) - B * A))
    (hAB : IsUnit (c • (1 : Matrix m m K) - A * B)) :
    A * (c • (1 : Matrix n n K) - B * A)⁻¹ =
      (c • (1 : Matrix m m K) - A * B)⁻¹ * A := by
  have hdetBA : IsUnit (c • (1 : Matrix n n K) - B * A).det :=
    (isUnit_iff_isUnit_det _).mp hBA
  have hdetAB : IsUnit (c • (1 : Matrix m m K) - A * B).det :=
    (isUnit_iff_isUnit_det _).mp hAB
  have hinter : (c • (1 : Matrix m m K) - A * B) * A =
      A * (c • (1 : Matrix n n K) - B * A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc
    A * (c • (1 : Matrix n n K) - B * A)⁻¹
      = ((c • (1 : Matrix m m K) - A * B)⁻¹ * (c • (1 : Matrix m m K) - A * B)) *
          (A * (c • (1 : Matrix n n K) - B * A)⁻¹) := by
        rw [nonsing_inv_mul _ hdetAB, Matrix.one_mul]
    _ = (c • (1 : Matrix m m K) - A * B)⁻¹ *
          ((c • (1 : Matrix m m K) - A * B) * A) *
          (c • (1 : Matrix n n K) - B * A)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (c • (1 : Matrix m m K) - A * B)⁻¹ *
          (A * (c • (1 : Matrix n n K) - B * A)) *
          (c • (1 : Matrix n n K) - B * A)⁻¹ := by
        rw [hinter]
    _ = (c • (1 : Matrix m m K) - A * B)⁻¹ *
          (A * ((c • (1 : Matrix n n K) - B * A) *
            (c • (1 : Matrix n n K) - B * A)⁻¹)) := by
        simp only [Matrix.mul_assoc]
    _ = (c • (1 : Matrix m m K) - A * B)⁻¹ * A := by
        rw [mul_nonsing_inv _ hdetBA, Matrix.mul_one]

/-- Rectangular push-through identity for scaled resolvents:
`scaledResolvent (A * B) a * A = A * scaledResolvent (B * A) a`. -/
theorem scaledResolvent_mul_eq_mul_scaledResolvent (A : Matrix m n K) (B : Matrix n m K) (a : K)
    (hAB : IsUnit (1 - a⁻¹ • (A * B))) :
    scaledResolvent (A * B) a * A = A * scaledResolvent (B * A) a := by
  have hBA : IsUnit (1 - a⁻¹ • (B * A)) := (isUnit_one_sub_inv_smul_mul_iff A B a).mp hAB
  rw [scaledResolvent_def, scaledResolvent_def]
  by_cases ha : a = 0
  · subst ha
    simp
  · have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero ha
    have hAB' : IsUnit ((1 : K) • (1 : Matrix m m K) - (a⁻¹ • A) * B) := by
      simpa only [one_smul, Matrix.smul_mul] using hAB
    have hBA' : IsUnit ((1 : K) • (1 : Matrix n n K) - B * (a⁻¹ • A)) := by
      simpa only [one_smul, Matrix.mul_smul] using hBA
    have hpt := mul_inv_sub_mul_eq_inv_sub_mul_mul (a⁻¹ • A) B 1 hBA' hAB'
    have hmul : a⁻¹ • (A * (1 - a⁻¹ • (B * A))⁻¹) =
        a⁻¹ • ((1 - a⁻¹ • (A * B))⁻¹ * A) := by
      simpa only [one_smul, Matrix.smul_mul, Matrix.mul_smul] using hpt
    exact (smul_right_injective _ ha_inv hmul).symm

/-- Reverse orientation of rectangular push-through for scaled resolvents:
`A * scaledResolvent (B * A) a = scaledResolvent (A * B) a * A`. -/
theorem mul_scaledResolvent_eq_scaledResolvent_mul (A : Matrix m n K) (B : Matrix n m K) (a : K)
    (hBA : IsUnit (1 - a⁻¹ • (B * A))) :
    A * scaledResolvent (B * A) a = scaledResolvent (A * B) a * A :=
  (scaledResolvent_mul_eq_mul_scaledResolvent A B a
    ((isUnit_one_sub_inv_smul_mul_iff A B a).mpr hBA)).symm

/-- Symmetric product transpose commutation on the right factor `S₁`:
`R(S₁ * S₂, a) * S₁ = S₁ * (R(S₁ * S₂, a))ᵀ` when `S₁ᵀ = S₁` and `S₂ᵀ = S₂`. -/
theorem scaledResolvent_mul_symm_eq_mul_transpose {S₁ S₂ : Matrix n n K}
    (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) {a : K}
    (h : IsUnit (1 - a⁻¹ • (S₁ * S₂))) :
    scaledResolvent (S₁ * S₂) a * S₁ = S₁ * (scaledResolvent (S₁ * S₂) a)ᵀ := by
  rw [scaledResolvent_transpose, transpose_mul, hS₁, hS₂]
  exact scaledResolvent_mul_eq_mul_scaledResolvent S₁ S₂ a h

/-- Symmetric product transpose commutation on the left factor `S₂`:
`S₂ * R(S₁ * S₂, a) = (R(S₁ * S₂, a))ᵀ * S₂` when `S₁ᵀ = S₁` and `S₂ᵀ = S₂`. -/
theorem symm_mul_scaledResolvent_eq_transpose_mul {S₁ S₂ : Matrix n n K}
    (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) {a : K}
    (h : IsUnit (1 - a⁻¹ • (S₁ * S₂))) :
    S₂ * scaledResolvent (S₁ * S₂) a = (scaledResolvent (S₁ * S₂) a)ᵀ * S₂ := by
  rw [scaledResolvent_transpose, transpose_mul, hS₁, hS₂]
  exact mul_scaledResolvent_eq_scaledResolvent_mul S₂ S₁ a h

end PushThrough

/-! ### Sherman–Morrison rank-one inverse update -/

section ShermanMorrison

variable {n R K : Type*} [Fintype n]

/-- Trace of a matrix multiplied on the right by a rank-one outer product. -/
theorem trace_mul_vecMulVec_eq_dotProduct [CommSemiring R]
    (M : Matrix n n R) (u v : n → R) :
    (M * vecMulVec u v).trace = dotProduct v (M *ᵥ u) := by
  simp only [trace, diag, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [vecMulVec_apply]
  ring

/-- Trace of a rank-one outer product multiplied on the right by a matrix. -/
theorem trace_vecMulVec_mul_eq_dotProduct [CommSemiring R]
    (M : Matrix n n R) (u v : n → R) :
    (vecMulVec u v * M).trace = dotProduct (v ᵥ* M) u := by
  rw [trace_mul_comm, trace_mul_vecMulVec_eq_dotProduct, dotProduct_mulVec]

private theorem vecMulVec_mulVec_eq_dotProduct_smul [Field K] (u v w : n → K) :
    vecMulVec u v *ᵥ w = dotProduct v w • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem vecMul_vecMulVec_eq_dotProduct_smul [Field K] (w u v : n → K) :
    w ᵥ* vecMulVec u v = dotProduct w u • v := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

variable [DecidableEq n] [Field K]

private theorem shermanMorrison_mulVec_aux {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hB : IsUnit B) :
    A *ᵥ (B⁻¹ *ᵥ u) = (1 + dotProduct v (B⁻¹ *ᵥ u)) • u := by
  have hAeq : A = B + vecMulVec u v := eq_add_of_sub_eq' hAB
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  rw [hAeq, add_mulVec, mulVec_mulVec, mul_nonsing_inv B hdetB, one_mulVec,
    vecMulVec_mulVec_eq_dotProduct_smul, add_smul, one_smul]

private theorem shermanMorrison_vecMul_aux {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hB : IsUnit B) :
    (v ᵥ* B⁻¹) ᵥ* A = (1 + dotProduct v (B⁻¹ *ᵥ u)) • v := by
  have hAeq : A = B + vecMulVec u v := eq_add_of_sub_eq' hAB
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  rw [hAeq, vecMul_add, vecMul_vecMul, nonsing_inv_mul B hdetB, vecMul_one,
    vecMul_vecMulVec_eq_dotProduct_smul, dotProduct_mulVec, add_smul, one_smul]

/-- Nonvanishing of the Sherman–Morrison scalar denominator `1 + v ⬝ᵥ (B⁻¹ *ᵥ u)` when both
`B` and its rank-one update `A = B + u vᵀ` are invertible. -/
theorem shermanMorrison_denom_ne_zero {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hA : IsUnit A) (hB : IsUnit B) :
    1 + dotProduct v (B⁻¹ *ᵥ u) ≠ 0 := by
  intro hzero
  have hmul : A *ᵥ (B⁻¹ *ᵥ u) = 0 := by
    rw [shermanMorrison_mulVec_aux hAB hB, hzero, zero_smul]
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hBu : B⁻¹ *ᵥ u = 0 := by
    calc
      B⁻¹ *ᵥ u = (A⁻¹ * A) *ᵥ (B⁻¹ *ᵥ u) := by rw [nonsing_inv_mul A hdetA, one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ (B⁻¹ *ᵥ u)) := (mulVec_mulVec (B⁻¹ *ᵥ u) A⁻¹ A).symm
      _ = 0 := by rw [hmul, mulVec_zero]
  rw [hBu, dotProduct_zero, add_zero] at hzero
  exact one_ne_zero hzero

/-- Trace form of the nonvanishing Sherman–Morrison denominator `1 + tr(B⁻¹ (A - B)) ≠ 0`. -/
theorem shermanMorrison_trace_denom_ne_zero {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hA : IsUnit A) (hB : IsUnit B) :
    1 + (B⁻¹ * (A - B)).trace ≠ 0 := by
  rw [hAB, trace_mul_vecMulVec_eq_dotProduct]
  exact shermanMorrison_denom_ne_zero hAB hA hB

/-- Right action of the rank-one updated inverse `A⁻¹` on the column factor `u`. -/
theorem shermanMorrison_inv_mulVec {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ *ᵥ u = (1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ • (B⁻¹ *ᵥ u) := by
  have hden : 1 + dotProduct v (B⁻¹ *ᵥ u) ≠ 0 := shermanMorrison_denom_ne_zero hAB hA hB
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have h1 : B⁻¹ *ᵥ u = (1 + dotProduct v (B⁻¹ *ᵥ u)) • (A⁻¹ *ᵥ u) := by
    calc
      B⁻¹ *ᵥ u = (A⁻¹ * A) *ᵥ (B⁻¹ *ᵥ u) := by rw [nonsing_inv_mul A hdetA, one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ (B⁻¹ *ᵥ u)) := (mulVec_mulVec (B⁻¹ *ᵥ u) A⁻¹ A).symm
      _ = A⁻¹ *ᵥ ((1 + dotProduct v (B⁻¹ *ᵥ u)) • u) := by
        rw [shermanMorrison_mulVec_aux hAB hB]
      _ = (1 + dotProduct v (B⁻¹ *ᵥ u)) • (A⁻¹ *ᵥ u) := by rw [mulVec_smul]
  calc
    A⁻¹ *ᵥ u = (1 : K) • (A⁻¹ *ᵥ u) := (one_smul K _).symm
    _ = ((1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ * (1 + dotProduct v (B⁻¹ *ᵥ u))) • (A⁻¹ *ᵥ u) := by
      rw [inv_mul_cancel₀ hden]
    _ = (1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ • ((1 + dotProduct v (B⁻¹ *ᵥ u)) • (A⁻¹ *ᵥ u)) := by
      rw [mul_smul]
    _ = (1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ • (B⁻¹ *ᵥ u) := by rw [← h1]

/-- Left action of the rank-one updated inverse `A⁻¹` on the row factor `v`. -/
theorem shermanMorrison_vecMul_inv {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hA : IsUnit A) (hB : IsUnit B) :
    v ᵥ* A⁻¹ = (1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ • (v ᵥ* B⁻¹) := by
  have hden : 1 + dotProduct v (B⁻¹ *ᵥ u) ≠ 0 := shermanMorrison_denom_ne_zero hAB hA hB
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have h1 : v ᵥ* B⁻¹ = (1 + dotProduct v (B⁻¹ *ᵥ u)) • (v ᵥ* A⁻¹) := by
    calc
      v ᵥ* B⁻¹ = (v ᵥ* B⁻¹) ᵥ* (A * A⁻¹) := by rw [mul_nonsing_inv A hdetA, vecMul_one]
      _ = ((v ᵥ* B⁻¹) ᵥ* A) ᵥ* A⁻¹ := (vecMul_vecMul (v ᵥ* B⁻¹) A A⁻¹).symm
      _ = ((1 + dotProduct v (B⁻¹ *ᵥ u)) • v) ᵥ* A⁻¹ := by
        rw [shermanMorrison_vecMul_aux hAB hB]
      _ = (1 + dotProduct v (B⁻¹ *ᵥ u)) • (v ᵥ* A⁻¹) := by rw [smul_vecMul]
  calc
    v ᵥ* A⁻¹ = (1 : K) • (v ᵥ* A⁻¹) := (one_smul K _).symm
    _ = ((1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ * (1 + dotProduct v (B⁻¹ *ᵥ u))) • (v ᵥ* A⁻¹) := by
      rw [inv_mul_cancel₀ hden]
    _ = (1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ • ((1 + dotProduct v (B⁻¹ *ᵥ u)) • (v ᵥ* A⁻¹)) := by
      rw [mul_smul]
    _ = (1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹ • (v ᵥ* B⁻¹) := by rw [← h1]

/-- Sherman–Morrison rank-one inverse difference in outer-product form. -/
theorem shermanMorrison_inv_sub_vecMulVec {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ = -((1 + dotProduct v (B⁻¹ *ᵥ u))⁻¹) • vecMulVec (B⁻¹ *ᵥ u) (v ᵥ* B⁻¹) := by
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hdiff : A⁻¹ - B⁻¹ = -(A⁻¹ * (A - B) * B⁻¹) := by
    rw [mul_sub, sub_mul, nonsing_inv_mul A hdetA, one_mul, Matrix.mul_assoc,
      mul_nonsing_inv B hdetB, mul_one, neg_sub]
  rw [hdiff, hAB, Matrix.mul_assoc, vecMulVec_mul, mul_vecMulVec,
    shermanMorrison_inv_mulVec hAB hA hB, smul_vecMulVec, neg_smul]

/-- Sherman–Morrison rank-one inverse update in trace-normalized matrix form. -/
theorem shermanMorrison_inv_sub {A B : Matrix n n K} {u v : n → K}
    (hAB : A - B = vecMulVec u v) (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ =
      -((1 + (B⁻¹ * (A - B)).trace)⁻¹) • (B⁻¹ * (A - B) * B⁻¹) := by
  rw [shermanMorrison_inv_sub_vecMulVec hAB hA hB, hAB, trace_mul_vecMulVec_eq_dotProduct,
    Matrix.mul_assoc, vecMulVec_mul, mul_vecMulVec]

end ShermanMorrison

/-! ### Neumann-series spectral-norm invertibility and bounds -/

section NeumannBounds

open scoped Matrix.Norms.L2Operator

section RCLikeBounds

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Operator-norm lower bound `(1 - ‖M‖) * ‖x‖ ≤ ‖toEuclideanCLM (1 - M) x‖` on
`EuclideanSpace 𝕜 n`. -/
theorem l2_opNorm_one_sub_mulVec_ge (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (1 - ‖M‖) * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - M) x‖ := by
  have hlin : Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - M) x =
      x - Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M x := by
    rw [map_sub, map_one, sub_apply, one_apply_eq_self]
  have hMx : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M x‖ ≤ ‖M‖ * ‖x‖ := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M).le_opNorm x
  have hrev : ‖x‖ - ‖Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M x‖ ≤
      ‖x - Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M x‖ :=
    norm_sub_norm_le x (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) M x)
  rw [hlin, sub_mul, one_mul]
  linarith

/-- If `‖M‖ < 1` in the Euclidean operator norm, then `1 - M` is invertible. -/
theorem isUnit_one_sub_of_l2_opNorm_lt {M : Matrix n n 𝕜} (hM : ‖M‖ < 1) :
    IsUnit (1 - M) := by
  have hpos : 0 < 1 - ‖M‖ := sub_pos.mpr hM
  have hinj : Function.Injective (Matrix.toLin' (1 - M)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
    have hx0 : Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - M) x = 0 := by
      rw [Matrix.toEuclideanCLM_toLp]
      change WithLp.toLp 2 (Matrix.toLin' (1 - M) v) = 0
      rw [hv]
      rfl
    have hge := l2_opNorm_one_sub_mulVec_ge M x
    rw [hx0, norm_zero] at hge
    have hxle : ‖x‖ ≤ 0 := by nlinarith
    have hx : x = 0 := norm_eq_zero.mp (le_antisymm hxle (norm_nonneg x))
    exact congrArg WithLp.ofLp hx
  have hbij : Function.Bijective (Matrix.toLin' (1 - M)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (n → 𝕜) ≃ₗ[𝕜] (n → 𝕜) := LinearEquiv.ofBijective (Matrix.toLin' (1 - M)) hbij
  let N : Matrix n n 𝕜 := Matrix.toLin'.symm e.symm.toLinearMap
  refine ⟨⟨1 - M, N, ?_, ?_⟩, rfl⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    exact LinearMap.ext fun v ↦ by
      change Matrix.toLin' (1 - M) (Matrix.toLin' N v) = v
      dsimp only [N]
      rw [LinearEquiv.apply_symm_apply]
      exact e.apply_symm_apply v
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    exact LinearMap.ext fun v ↦ by
      change Matrix.toLin' N (Matrix.toLin' (1 - M) v) = v
      dsimp only [N]
      rw [LinearEquiv.apply_symm_apply]
      exact e.symm_apply_apply v

/-- Neumann spectral-norm bound `‖(1 - M)⁻¹‖ ≤ (1 - ‖M‖)⁻¹` whenever `‖M‖ < 1`. -/
theorem l2_opNorm_one_sub_inv_le {M : Matrix n n 𝕜} (hM : ‖M‖ < 1) :
    ‖(1 - M)⁻¹‖ ≤ (1 - ‖M‖)⁻¹ := by
  have hpos : 0 < 1 - ‖M‖ := sub_pos.mpr hM
  have hunit : IsUnit (1 - M) := isUnit_one_sub_of_l2_opNorm_lt hM
  have hdet : IsUnit (1 - M).det := (isUnit_iff_isUnit_det (1 - M)).mp hunit
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun y ↦ ?_
  set x : EuclideanSpace 𝕜 n := Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - M)⁻¹ y
  have hge := l2_opNorm_one_sub_mulVec_ge M x
  have hcancel : Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - M) x = y := by
    change (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - M) *
      Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 - M)⁻¹) y = y
    rw [← map_mul, mul_nonsing_inv (1 - M) hdet, map_one, one_apply_eq_self]
  rw [hcancel] at hge
  exact (le_inv_mul_iff₀ hpos).mpr hge

/-- On a nonempty finite index type, the identity matrix has Euclidean operator norm `1`. -/
theorem l2_opNorm_one_eq_one [Nonempty n] : ‖(1 : Matrix n n 𝕜)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  obtain ⟨i⟩ := ‹Nonempty n›
  have h := Matrix.norm_apply_le_l2_opNorm (1 : Matrix n n 𝕜) i i
  simpa only [one_apply_eq, norm_one] using h

end RCLikeBounds

section RealScaledResolventBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `‖A‖ < |a|` in the Euclidean operator norm over `ℝ`, then `1 - a⁻¹ • A` is invertible. -/
theorem isUnit_one_sub_inv_smul_of_norm_lt {A : Matrix n n ℝ} {a : ℝ} (h : ‖A‖ < |a|) :
    IsUnit (1 - a⁻¹ • A) := by
  have ha_pos : 0 < |a| := lt_of_le_of_lt (norm_nonneg A) h
  have hnorm : ‖a⁻¹ • A‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_lt_iff₀ ha_pos, mul_one]
    exact h
  exact isUnit_one_sub_of_l2_opNorm_lt hnorm

/-- Convenience invertibility criterion when `‖A‖ ≤ C` and `C < |a|`. -/
theorem isUnit_one_sub_inv_smul_of_l2_opNorm_le {A : Matrix n n ℝ} {C a : ℝ}
    (hA : ‖A‖ ≤ C) (hCa : C < |a|) :
    IsUnit (1 - a⁻¹ • A) :=
  isUnit_one_sub_inv_smul_of_norm_lt (lt_of_le_of_lt hA hCa)

/-- Neumann spectral-norm bound for the real scaled resolvent when `‖A‖ < |a|`. -/
theorem l2_opNorm_scaledResolvent_le {A : Matrix n n ℝ} {a : ℝ} (h : ‖A‖ < |a|) :
    ‖scaledResolvent A a‖ ≤ (1 - ‖A‖ / |a|)⁻¹ := by
  have ha_pos : 0 < |a| := lt_of_le_of_lt (norm_nonneg A) h
  have hnorm_eq : ‖a⁻¹ • A‖ = ‖A‖ / |a| := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, div_eq_inv_mul]
  have hnorm : ‖a⁻¹ • A‖ < 1 := by
    rw [hnorm_eq]
    exact (div_lt_one ha_pos).mpr h
  rw [scaledResolvent_def, ← hnorm_eq]
  exact l2_opNorm_one_sub_inv_le hnorm

/-- Spectral-norm bound on `scaledResolvent A a - 1` when `‖A‖ < |a|`. -/
theorem l2_opNorm_scaledResolvent_sub_one_le {A : Matrix n n ℝ} {a : ℝ} (h : ‖A‖ < |a|) :
    ‖scaledResolvent A a - 1‖ ≤ (‖A‖ / |a|) * (1 - ‖A‖ / |a|)⁻¹ := by
  have ha_pos : 0 < |a| := lt_of_le_of_lt (norm_nonneg A) h
  have hunit : IsUnit (1 - a⁻¹ • A) := isUnit_one_sub_inv_smul_of_norm_lt h
  have hR : ‖scaledResolvent A a‖ ≤ (1 - ‖A‖ / |a|)⁻¹ := l2_opNorm_scaledResolvent_le h
  have hratio_nonneg : 0 ≤ ‖A‖ / |a| := div_nonneg (norm_nonneg A) ha_pos.le
  rw [scaledResolvent_sub_one hunit, norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    |a|⁻¹ * ‖scaledResolvent A a * A‖
      ≤ |a|⁻¹ * (‖scaledResolvent A a‖ * ‖A‖) := by
        gcongr
        exact Matrix.l2_opNorm_mul (scaledResolvent A a) A
    _ = (‖A‖ / |a|) * ‖scaledResolvent A a‖ := by
        rw [div_eq_inv_mul]
        ring
    _ ≤ (‖A‖ / |a|) * (1 - ‖A‖ / |a|)⁻¹ := by
        gcongr

/-- Deviation of `‖scaledResolvent A a‖` from `1` on a nonempty index type when `‖A‖ < |a|`. -/
theorem abs_l2_opNorm_scaledResolvent_sub_one_le [Nonempty n] {A : Matrix n n ℝ} {a : ℝ}
    (h : ‖A‖ < |a|) :
    |‖scaledResolvent A a‖ - 1| ≤ (‖A‖ / |a|) * (1 - ‖A‖ / |a|)⁻¹ := by
  calc
    |‖scaledResolvent A a‖ - 1|
      = |‖scaledResolvent A a‖ - ‖(1 : Matrix n n ℝ)‖| := by rw [l2_opNorm_one_eq_one]
    _ ≤ ‖scaledResolvent A a - 1‖ := abs_norm_sub_norm_le _ _
    _ ≤ (‖A‖ / |a|) * (1 - ‖A‖ / |a|)⁻¹ := l2_opNorm_scaledResolvent_sub_one_le h

end RealScaledResolventBounds

end NeumannBounds

/-! ### Non-degenerate `Fin 2` witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Non-degenerate rectangular (`Fin 2 × Fin 3` and `Fin 3 × Fin 2`) push-through witness. -/
theorem scaledResolvent_push_through_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 0 else 1) else (if j = 1 then 1 else 0)
    let B : Matrix (Fin 3) (Fin 2) ℝ := Aᵀ
    IsUnit (1 - (4 : ℝ)⁻¹ • (A * B)) ∧
      IsUnit (1 - (4 : ℝ)⁻¹ • (B * A)) ∧
      scaledResolvent (A * B) 4 * A = A * scaledResolvent (B * A) 4 := by
  intro A B
  have hdetAB : (1 - (4 : ℝ)⁻¹ • (A * B)).det = 3 / 8 := by
    rw [Matrix.det_fin_two]
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hAB : IsUnit (1 - (4 : ℝ)⁻¹ • (A * B)) := by
    rw [isUnit_iff_isUnit_det, hdetAB]
    exact IsUnit.mk0 _ (by norm_num)
  have hBA : IsUnit (1 - (4 : ℝ)⁻¹ • (B * A)) :=
    (isUnit_one_sub_inv_smul_mul_iff A B 4).mp hAB
  exact ⟨hAB, hBA, scaledResolvent_mul_eq_mul_scaledResolvent A B 4 hAB⟩

/-- Non-commuting symmetric `Fin 2` witness verifying transpose commutation on both factors. -/
theorem scaledResolvent_symm_transpose_witness_fin_two :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else 0
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun _ _ ↦ 1
    S₁ᵀ = S₁ ∧ S₂ᵀ = S₂ ∧ S₁ * S₂ ≠ S₂ * S₁ ∧
      IsUnit (1 - (5 : ℝ)⁻¹ • (S₁ * S₂)) ∧
      scaledResolvent (S₁ * S₂) 5 * S₁ = S₁ * (scaledResolvent (S₁ * S₂) 5)ᵀ ∧
      S₂ * scaledResolvent (S₁ * S₂) 5 = (scaledResolvent (S₁ * S₂) 5)ᵀ * S₂ := by
  intro S₁ S₂
  have hS₁ : S₁ᵀ = S₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S₁]
  have hS₂ : S₂ᵀ = S₂ := by
    ext i j
    simp [S₂]
  have hne : S₁ * S₂ ≠ S₂ * S₁ := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [S₁, S₂, Matrix.mul_apply] at h01
  have hdet : (1 - (5 : ℝ)⁻¹ • (S₁ * S₂)).det = 2 / 5 := by
    rw [Matrix.det_fin_two]
    simp [S₁, S₂, Matrix.mul_apply]
    norm_num
  have hunit : IsUnit (1 - (5 : ℝ)⁻¹ • (S₁ * S₂)) := by
    rw [isUnit_iff_isUnit_det, hdet]
    exact IsUnit.mk0 _ (by norm_num)
  exact ⟨hS₁, hS₂, hne, hunit,
    scaledResolvent_mul_symm_eq_mul_transpose hS₁ hS₂ hunit,
    symm_mul_scaledResolvent_eq_transpose_mul hS₁ hS₂ hunit⟩

/-- Non-degenerate `Fin 2` witness verifying the Sherman–Morrison rank-one inverse update. -/
theorem shermanMorrison_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 3) else 0
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let v : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := B + vecMulVec u v
    IsUnit A ∧ IsUnit B ∧
      1 + (B⁻¹ * (A - B)).trace = 19 / 6 ∧
      A⁻¹ - B⁻¹ = -((19 / 6 : ℝ)⁻¹) • (B⁻¹ * (A - B) * B⁻¹) ∧
      A⁻¹ *ᵥ u = (19 / 6 : ℝ)⁻¹ • (B⁻¹ *ᵥ u) := by
  intro B u v A
  have hAB : A - B = vecMulVec u v := by simp [A]
  have hdetB : B.det = 6 := by
    rw [Matrix.det_fin_two]
    simp [B]
    norm_num
  have hB : IsUnit B := by
    rw [isUnit_iff_isUnit_det, hdetB]
    exact IsUnit.mk0 _ (by norm_num)
  have hdetA : A.det = 19 := by
    rw [Matrix.det_fin_two]
    simp [A, B, u, v, vecMulVec_apply]
    norm_num
  have hA : IsUnit A := by
    rw [isUnit_iff_isUnit_det, hdetA]
    exact IsUnit.mk0 _ (by norm_num)
  have hBinv : B⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (2 : ℝ)⁻¹ else (3 : ℝ)⁻¹) else 0 := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hdot : 1 + dotProduct v (B⁻¹ *ᵥ u) = 19 / 6 := by
    rw [hBinv]
    simp [u, v, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  have htr : 1 + (B⁻¹ * (A - B)).trace = 19 / 6 := by
    rw [hAB, trace_mul_vecMulVec_eq_dotProduct, hdot]
  have hupd := shermanMorrison_inv_sub hAB hA hB
  rw [htr] at hupd
  have hvec := shermanMorrison_inv_mulVec hAB hA hB
  rw [hdot] at hvec
  exact ⟨hA, hB, htr, hupd, hvec⟩

/-- Non-diagonal `Fin 2` sharpness witness for the Neumann scaled-resolvent norm bounds. -/
theorem scaledResolvent_neumann_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else 1
    ‖A‖ = 1 ∧
      IsUnit (1 - (2 : ℝ)⁻¹ • A) ∧
      ‖scaledResolvent A 2‖ ≤ 2 ∧
      |‖scaledResolvent A 2‖ - 1| ≤ 1 := by
  intro A
  have hAtA : Aᴴ * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hnorm_sq : ‖A‖ * ‖A‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hAtA, l2_opNorm_one_eq_one]
  have hnorm : ‖A‖ = 1 := by nlinarith [norm_nonneg A]
  have hlt : ‖A‖ < |(2 : ℝ)| := by rw [hnorm]; norm_num
  have hunit : IsUnit (1 - (2 : ℝ)⁻¹ • A) := isUnit_one_sub_inv_smul_of_norm_lt hlt
  have hle : ‖scaledResolvent A 2‖ ≤ 2 := by
    have h1 := l2_opNorm_scaledResolvent_le hlt
    rw [hnorm] at h1
    norm_num at h1
    exact h1
  have habs : |‖scaledResolvent A 2‖ - 1| ≤ 1 := by
    have h1 := abs_l2_opNorm_scaledResolvent_sub_one_le hlt
    rw [hnorm] at h1
    norm_num at h1
    exact h1
  exact ⟨hnorm, hunit, hle, habs⟩

end Witnesses

end Matrix
