module

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.WalpoleProjector

/-!
# Fourth-Order Hooke Compliance-Trace Bounds and Drained Bulk Modulus

For a major-symmetric, positive-semidefinite fourth-order elasticity tensor `C` on symmetric
matrices over a finite index type `ι` together with a symmetric matrix `X` satisfying
`applyMatrix C X = 1` (representing $\mathbb{C}^{-1} : I$), this module proves `0 ≤ X.trace` and
the compliance-trace inequality `E.trace ^ 2 ≤ X.trace * ⟪applyMatrix C E, E⟫_ℝ` for every symmetric
strain matrix `E`. It also defines the drained isotropic bulk modulus
`drainedBulkModulus d lam μs = lam + 2 * μs / d` and specializes the bound to `hookeStress lam μs`,
including negative Lamé first parameters `lam` satisfying `0 < lam + 2 * μs / d`.

## Main declarations

- `Elasticity.trace_nonneg_of_applyMatrix_eq_one`,
  `Elasticity.trace_sq_le_trace_inv_mul_inner_applyMatrix`.
- `Elasticity.drainedBulkModulus`, `Elasticity.drainedBulkModulus_def`,
  `Elasticity.drainedBulkModulus_pos`, `Elasticity.drainedBulkModulus_pos_of_nonneg_of_pos`.
- `Elasticity.hookeStress_inv_one`, `Elasticity.trace_inv_one_eq_inv_drainedBulkModulus`,
  `Elasticity.frobenius_inner_hookeStress_self_eq_drainedBulkModulus`,
  `Elasticity.frobenius_inner_hookeStress_self_nonneg_of_drainedBulkModulus`,
  `Elasticity.trace_sq_le_inv_drainedBulkModulus_mul_hookeStress`.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

section ComplianceTraceBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma frobenius_inner_one_left (A : Matrix ι ι ℝ) :
    ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- If a positive-semidefinite fourth-order tensor `C` maps a symmetric matrix `X` to the identity
matrix `1`, then `0 ≤ X.trace`. -/
theorem trace_nonneg_of_applyMatrix_eq_one {C : FourthOrderTensor ι}
    (hC_psd : ∀ A : Matrix ι ι ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ)
    {X : Matrix ι ι ℝ} (hX_symm : X.IsSymm) (hCX : applyMatrix C X = 1) :
    0 ≤ X.trace := by
  have h := hC_psd X hX_symm
  rwa [hCX, frobenius_inner_one_left] at h

/-- **Fourth-order compliance-trace inequality.** Let `C` be a major-symmetric fourth-order tensor
that is positive semidefinite on symmetric matrices, and let `X` be a symmetric matrix with
`applyMatrix C X = 1` (representing $\mathbb{C}^{-1} : I$). Then for every symmetric matrix `E`,
`E.trace ^ 2 ≤ X.trace * ⟪applyMatrix C E, E⟫_ℝ`. -/
theorem trace_sq_le_trace_inv_mul_inner_applyMatrix {C : FourthOrderTensor ι}
    (hC_maj : HasMajorSymm C)
    (hC_psd : ∀ A : Matrix ι ι ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ)
    {X : Matrix ι ι ℝ} (hX_symm : X.IsSymm) (hCX : applyMatrix C X = 1)
    {E : Matrix ι ι ℝ} (hE : E.IsSymm) :
    E.trace ^ 2 ≤ X.trace * ⟪applyMatrix C E, E⟫_ℝ := by
  have hquad : ∀ t : ℝ,
      0 ≤ ⟪applyMatrix C E, E⟫_ℝ + 2 * t * E.trace + t ^ 2 * X.trace := fun t ↦ by
    have hpsd := hC_psd (E + t • X) (hE.add (hX_symm.smul t))
    have hCXE : ⟪applyMatrix C X, E⟫_ℝ = E.trace := by rw [hCX, frobenius_inner_one_left]
    have hCEX : ⟪applyMatrix C E, X⟫_ℝ = E.trace := by
      rw [← frobenius_inner_applyMatrix_of_hasMajorSymm hC_maj, real_inner_comm, hCXE]
    have hCXX : ⟪applyMatrix C X, X⟫_ℝ = X.trace := by rw [hCX, frobenius_inner_one_left]
    have hsmul_r : ∀ (r : ℝ) (A B : Matrix ι ι ℝ), ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := fun r A B ↦ by
      rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    have hsmul_l : ∀ (r : ℝ) (A B : Matrix ι ι ℝ), ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := fun r A B ↦ by
      rw [frobenius_inner_smul_left, RCLike.conj_to_real]
    rw [applyMatrix_add_right, applyMatrix_smul_right, inner_add_left, inner_add_right,
      inner_add_right, hsmul_r, hsmul_l, hsmul_l, hsmul_r, hCXE, hCEX, hCXX] at hpsd
    linarith
  rcases eq_or_lt_of_le (trace_nonneg_of_applyMatrix_eq_one hC_psd hX_symm hCX) with hX0 | hXpos
  · have hE0 : E.trace = 0 := by
      by_contra hne
      have ht := hquad (-(⟪applyMatrix C E, E⟫_ℝ + 1) / (2 * E.trace))
      rw [← hX0, mul_zero, add_zero] at ht
      have hcalc : 2 * (-(⟪applyMatrix C E, E⟫_ℝ + 1) / (2 * E.trace)) * E.trace =
          -(⟪applyMatrix C E, E⟫_ℝ + 1) := by field_simp [mul_ne_zero two_ne_zero hne]
      linarith
    rw [hE0, ← hX0]; norm_num
  · have hmul := mul_nonneg hXpos.le (hquad (-E.trace / X.trace))
    have hident : X.trace *
        (⟪applyMatrix C E, E⟫_ℝ + 2 * (-E.trace / X.trace) * E.trace +
          (-E.trace / X.trace) ^ 2 * X.trace) =
        X.trace * ⟪applyMatrix C E, E⟫_ℝ - E.trace ^ 2 := by field_simp [hXpos.ne']; ring
    linarith

end ComplianceTraceBound

section DrainedBulkModulus

/-- Drained isotropic bulk modulus $K_{\mathrm{dr}} = \lambda + 2 \mu_s / d$ in dimension `d`. -/
noncomputable def drainedBulkModulus (d : ℕ) (lam μs : ℝ) : ℝ := lam + 2 * μs / (d : ℝ)

/-- Definitional unfolding of `Elasticity.drainedBulkModulus`. -/
theorem drainedBulkModulus_def (d : ℕ) (lam μs : ℝ) :
    drainedBulkModulus d lam μs = lam + 2 * μs / (d : ℝ) := by rfl

/-- Positivity of the drained bulk modulus when `0 < d`, `0 ≤ μs`, and `0 < lam + 2 * μs / d`. -/
theorem drainedBulkModulus_pos {d : ℕ} {lam μs : ℝ} (hd : 0 < d) (hμs : 0 ≤ μs)
    (hK : 0 < lam + 2 * μs / (d : ℝ)) : 0 < drainedBulkModulus d lam μs := by
  have hterm : 0 ≤ 2 * μs / (d : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [drainedBulkModulus_def]; linarith [hterm, hd_pos]

/-- Positivity of the drained bulk modulus when `0 < d`, `0 ≤ lam`, and `0 < μs`. -/
theorem drainedBulkModulus_pos_of_nonneg_of_pos {d : ℕ} {lam μs : ℝ} (hd : 0 < d) (hlam : 0 ≤ lam)
    (hμs : 0 < μs) : 0 < drainedBulkModulus d lam μs := by
  rw [drainedBulkModulus_def]
  have hterm : 0 < 2 * μs / (d : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hd)
  linarith

end DrainedBulkModulus

section IsotropicComplianceBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- In dimension $d = |\iota|$, the scaled identity matrix
`X = (d * drainedBulkModulus d lam μs)⁻¹ • 1` is mapped to `1` by `hookeStress lam μs`. -/
theorem hookeStress_inv_one {lam μs : ℝ}
    (hK : 0 < drainedBulkModulus (Fintype.card ι) lam μs) :
    hookeStress lam μs
      (((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ •
        (1 : Matrix ι ι ℝ)) = 1 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprod_ne : (Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs ≠ 0 :=
    mul_ne_zero hd hK.ne'
  rw [hookeStress_def, trace_smul, trace_one, smul_eq_mul, smul_smul, ← add_smul]
  have hnum : 2 * μs + lam * (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs := by
    rw [drainedBulkModulus_def]; field_simp [hd]; ring
  have hcoeff :
      2 * μs * ((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ +
        lam * (((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ *
          (Fintype.card ι : ℝ)) = 1 := by
    calc 2 * μs * ((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ +
          lam * (((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ *
            (Fintype.card ι : ℝ))
        = (2 * μs + lam * (Fintype.card ι : ℝ)) *
            ((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ := by ring
      _ = ((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs) *
            ((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ := by rw [hnum]
      _ = 1 := mul_inv_cancel₀ hprod_ne
  rw [hcoeff, one_smul]

/-- The trace of `(d * drainedBulkModulus d lam μs)⁻¹ • 1` equals
`(drainedBulkModulus d lam μs)⁻¹`. -/
theorem trace_inv_one_eq_inv_drainedBulkModulus (lam μs : ℝ) :
    (((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ •
      (1 : Matrix ι ι ℝ)).trace = (drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [trace_smul, trace_one, smul_eq_mul, mul_inv]
  calc (Fintype.card ι : ℝ)⁻¹ * (drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ *
        (Fintype.card ι : ℝ)
      = (drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ *
          ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)) := by ring
    _ = (drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ := by rw [inv_mul_cancel₀ hd, mul_one]

/-- Spherical–deviatoric energy identity for the isotropic Hooke stress tensor:
`⟪hookeStress lam μs A, A⟫_ℝ` equals
`drainedBulkModulus d lam μs * A.trace ^ 2 + 2 * μs * ‖deviatoric A‖ ^ 2`. -/
theorem frobenius_inner_hookeStress_self_eq_drainedBulkModulus (lam μs : ℝ) (A : Matrix ι ι ℝ) :
    ⟪hookeStress lam μs A, A⟫_ℝ =
      drainedBulkModulus (Fintype.card ι) lam μs * A.trace ^ 2 +
        2 * μs * ‖deviatoric A‖ ^ 2 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [frobenius_inner_hookeStress_self, frobenius_norm_sq_eq_trace_add_deviatoric,
    drainedBulkModulus_def]
  field_simp [hd]; ring

/-- Nonnegativity of the isotropic Hooke strain energy whenever `0 ≤ μs` and
`0 ≤ drainedBulkModulus (Fintype.card ι) lam μs` (allowing negative `lam`). -/
theorem frobenius_inner_hookeStress_self_nonneg_of_drainedBulkModulus {lam μs : ℝ}
    (hμs : 0 ≤ μs) (hK : 0 ≤ drainedBulkModulus (Fintype.card ι) lam μs) (A : Matrix ι ι ℝ) :
    0 ≤ ⟪hookeStress lam μs A, A⟫_ℝ := by
  rw [frobenius_inner_hookeStress_self_eq_drainedBulkModulus]; positivity

/-- **Isotropic Hooke compliance-trace bound.** When `0 ≤ μs` and
`0 < drainedBulkModulus (Fintype.card ι) lam μs`, every symmetric strain matrix `E` satisfies
`E.trace ^ 2 ≤ (drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ * ⟪hookeStress lam μs E, E⟫_ℝ`. -/
theorem trace_sq_le_inv_drainedBulkModulus_mul_hookeStress {lam μs : ℝ}
    (hμs : 0 ≤ μs) (hK : 0 < drainedBulkModulus (Fintype.card ι) lam μs)
    {E : Matrix ι ι ℝ} (hE : E.IsSymm) :
    E.trace ^ 2 ≤
      (drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ * ⟪hookeStress lam μs E, E⟫_ℝ := by
  let C : FourthOrderTensor ι :=
    isotropicElasticity (drainedBulkModulus (Fintype.card ι) lam μs) μs
  have hC_eq : C = isotropicTensor
      ((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs) (2 * μs) :=
    isotropicElasticity_def _ _
  have hC_apply : ∀ A : Matrix ι ι ℝ, A.IsSymm → applyMatrix C A = hookeStress lam μs A := by
    intro A hA
    have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hC_eq, applyMatrix_isotropicTensor_of_isSymm _ _ hA, deviatoric_def, smul_sub, smul_smul,
      smul_smul, hookeStress_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      drainedBulkModulus_def]
    field_simp [hd]; ring
  have hC_maj : HasMajorSymm C := by rw [hC_eq]; exact hasMajorSymm_isotropicTensor _ _
  have hC_psd : ∀ A : Matrix ι ι ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ := fun A hA ↦ by
    rw [hC_apply A hA]
    exact frobenius_inner_hookeStress_self_nonneg_of_drainedBulkModulus hμs hK.le A
  let X : Matrix ι ι ℝ :=
    ((Fintype.card ι : ℝ) * drainedBulkModulus (Fintype.card ι) lam μs)⁻¹ • (1 : Matrix ι ι ℝ)
  have hX_symm : X.IsSymm := isSymm_one.smul _
  have hCX : applyMatrix C X = 1 := by rw [hC_apply X hX_symm]; exact hookeStress_inv_one hK
  have hbound := trace_sq_le_trace_inv_mul_inner_applyMatrix hC_maj hC_psd hX_symm hCX hE
  rw [trace_inv_one_eq_inv_drainedBulkModulus, hC_apply E hE] at hbound
  exact hbound

end IsotropicComplianceBound

end Elasticity
