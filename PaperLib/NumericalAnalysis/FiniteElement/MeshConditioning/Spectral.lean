module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

/-!
# SPD Spectral Conditioning

For real symmetric positive definite matrices on finite index types, this module connects the
`L2Operator` condition number `Matrix.l2CondNumber` with the spectral condition number
`Matrix.PosDef.spectralCond = λ_max(A) / λ_min(A)`, derives two-sided Rayleigh quotient bounds for
`l2CondNumber` and for positively weighted sums `c₁ • M + c₂ • K` and
`c₁ • M + c₂ • T + c₃ • K` of SPD and positive semidefinite matrices, and provides a `Fin 2`
non-vacuity and strict separation witness.

## Main declarations

* `Matrix.posDef_transpose_mul_self` and
  `Matrix.l2CondNumber_eq_sqrt_eigenvalues_transpose_mul_self`: `Aᵀ * A` is SPD for nonsingular
  `A`, and `A.l2CondNumber = √(λ_max(Aᵀ * A)) / √(λ_min(Aᵀ * A))`.
* `Matrix.PosDef.l2CondNumber_eq_spectralCond`: `A.l2CondNumber = hA.spectralCond` for real SPD
  matrices `A` on a nonempty finite index type.
* `Matrix.PosDef.l2CondNumber_le_of_rayleigh_bounds`: two-sided Rayleigh quotient upper bound
  `A.l2CondNumber ≤ hi / lo`.
* `Matrix.PosDef.spectralCond_add_posSemidef_le`: Rayleigh upper bound on the spectral condition
  number of `c₁ • M + c₂ • K` for `M` SPD and `K` positive semidefinite.
* `Matrix.PosDef.spectralCond_posSemidef_enclosure_le` and
  `Matrix.PosDef.spectralCond_weighted_add_posSemidef_le`: general and factored three-term
  Rayleigh upper bounds on the spectral condition number of `c₁ • M + c₂ • T + c₃ • K` for `M` SPD
  and `T`, `K` positive semidefinite.
* `Matrix.exists_posDef_add_posSemidef_cond_witness`: concrete `Fin 2` witness computing
  `l2CondNumber = spectralCond = 5` on `diagonal ![1, 5]` and strictly separating the actual
  condition number of `2 • M + 1 • K` from the additive Rayleigh bound.
-/

public section

namespace Matrix

section SpectralConditioning

variable {I : Type*} [Fintype I]

/-- For a nonsingular real matrix `A` on a finite index type, the Gram matrix `Aᵀ * A` is symmetric
positive definite. -/
theorem posDef_transpose_mul_self [DecidableEq I] {A : Matrix I I ℝ} (hA : IsUnit A) :
    (Aᵀ * A).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (isSymm_transpose_mul_self A))
    fun x hx ↦ ?_
  simp only [star_trivial, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦
    hx (mulVec_injective_iff_isUnit.mpr hA (h0.trans (mulVec_zero A).symm))
  exact dotProduct_self_star_pos_iff.mpr hAx_ne

/-- Singular-value ratio characterization of `Matrix.l2CondNumber`: for any nonsingular real matrix
`A` on a nonempty finite index type, `A.l2CondNumber` equals the ratio
`√(λ_max(Aᵀ * A)) / √(λ_min(Aᵀ * A))` of extreme singular values. -/
theorem l2CondNumber_eq_sqrt_eigenvalues_transpose_mul_self [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : IsUnit A) :
    A.l2CondNumber =
      Real.sqrt (posDef_transpose_mul_self hA).isHermitian.isSymm.maxEigenvalue /
        Real.sqrt (posDef_transpose_mul_self hA).isHermitian.isSymm.minEigenvalue := by
  open scoped Matrix.Norms.L2Operator in
  let hG := posDef_transpose_mul_self hA
  have hmax : hG.isHermitian.isSymm.maxEigenvalue = ‖A‖ ^ 2 := by
    have heq : hG.isHermitian.isSymm.maxEigenvalue = ‖Aᵀ * A‖ :=
      hG.posSemidef.maxEigenvalue_eq_l2_opNorm
    have hcs : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
        CStarRing.norm_star_mul_self]
    rw [heq, hcs, sq]
  have hinv_eq : (Aᵀ * A)⁻¹ = A⁻¹ * (A⁻¹)ᵀ := by
    rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
  have hmin_inv : (hG.isHermitian.isSymm.minEigenvalue)⁻¹ = ‖A⁻¹‖ ^ 2 := by
    have heq : hG.inv.isHermitian.isSymm.maxEigenvalue = ‖(Aᵀ * A)⁻¹‖ :=
      hG.inv.posSemidef.maxEigenvalue_eq_l2_opNorm
    have hcs : ‖A⁻¹ * (A⁻¹)ᵀ‖ = ‖A⁻¹‖ * ‖A⁻¹‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
        CStarRing.norm_self_mul_star]
    rw [← hG.maxEigenvalue_inv, heq, hinv_eq, hcs, sq]
  have hsqrt_max : Real.sqrt hG.isHermitian.isSymm.maxEigenvalue = ‖A‖ := by
    rw [hmax, Real.sqrt_sq (norm_nonneg A)]
  have hsqrt_min_inv : (Real.sqrt hG.isHermitian.isSymm.minEigenvalue)⁻¹ = ‖A⁻¹‖ := by
    rw [← Real.sqrt_inv, hmin_inv, Real.sqrt_sq (norm_nonneg A⁻¹)]
  change A.l2CondNumber =
    Real.sqrt hG.isHermitian.isSymm.maxEigenvalue /
      Real.sqrt hG.isHermitian.isSymm.minEigenvalue
  rw [l2CondNumber_def, div_eq_mul_inv, hsqrt_max, hsqrt_min_inv]

/-- For a real symmetric positive definite matrix `A` on a nonempty finite index type, the
`L2Operator` condition number `A.l2CondNumber` equals `hA.spectralCond = λ_max(A) / λ_min(A)`. -/
theorem PosDef.l2CondNumber_eq_spectralCond [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) : A.l2CondNumber = hA.spectralCond := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2CondNumber_def, PosDef.spectralCond_def, div_eq_mul_inv]
  have hnormA : ‖A‖ = hA.isHermitian.isSymm.maxEigenvalue := by
    have heq := hA.posSemidef.maxEigenvalue_eq_l2_opNorm
    change hA.isHermitian.isSymm.maxEigenvalue = ‖A‖ at heq
    exact heq.symm
  have hnormAinv : ‖A⁻¹‖ = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ := by
    have heq := hA.inv.posSemidef.maxEigenvalue_eq_l2_opNorm
    change hA.inv.isHermitian.isSymm.maxEigenvalue = ‖A⁻¹‖ at heq
    rw [← heq, hA.maxEigenvalue_inv]
  rw [hnormA, hnormAinv]

/-- Two-sided Rayleigh quotient upper bound for the `L2Operator` condition number of a real
symmetric positive definite matrix on a nonempty finite index type: if `0 < lo` and
`lo * (c ⬝ᵥ c) ≤ c ⬝ᵥ (A *ᵥ c) ≤ hi * (c ⬝ᵥ c)` for all `c : I → ℝ`, then
`A.l2CondNumber ≤ hi / lo`. -/
theorem PosDef.l2CondNumber_le_of_rayleigh_bounds [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {lo hi : ℝ} (hlo_pos : 0 < lo)
    (hlo : ∀ c : I → ℝ, lo * dotProduct c c ≤ dotProduct c (A *ᵥ c))
    (hhi : ∀ c : I → ℝ, dotProduct c (A *ᵥ c) ≤ hi * dotProduct c c) :
    A.l2CondNumber ≤ hi / lo := by
  rw [hA.l2CondNumber_eq_spectralCond]
  exact hA.spectralCond_le_of_rayleigh_bounds hlo_pos hlo hhi

/-- Spectral condition number bound for `c₁ • M + c₂ • K`, where `M` is symmetric positive
definite with Rayleigh bounds `[μ₁, μ₂]` (`0 < μ₁`), `K` is positive semidefinite with upper
Rayleigh bound `κ_K`, `0 < c₁`, and `0 ≤ c₂`:
`κ₂(c₁ • M + c₂ • K) ≤ μ₂ / μ₁ + (c₂ * κ_K) / (c₁ * μ₁)`. -/
theorem PosDef.spectralCond_add_posSemidef_le [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {c₁ c₂ μ₁ μ₂ κ_K : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hμ₁ : 0 < μ₁)
    (hM_lo : ∀ x : I → ℝ, μ₁ * dotProduct x x ≤ dotProduct x (M *ᵥ x))
    (hM_hi : ∀ x : I → ℝ, dotProduct x (M *ᵥ x) ≤ μ₂ * dotProduct x x)
    (hK_hi : ∀ x : I → ℝ, dotProduct x (K *ᵥ x) ≤ κ_K * dotProduct x x) :
    (hM.smul hc₁ |>.add_posSemidef (hK.smul hc₂)).spectralCond ≤
      μ₂ / μ₁ + (c₂ * κ_K) / (c₁ * μ₁) := by
  have hlo : ∀ x : I → ℝ,
      (c₁ * μ₁) * dotProduct x x ≤ dotProduct x ((c₁ • M + c₂ • K) *ᵥ x) := fun x ↦ by
    have hK_nn : 0 ≤ dotProduct x (K *ᵥ x) := by
      simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg x
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have hM_scaled : c₁ * μ₁ * dotProduct x x ≤ c₁ * dotProduct x (M *ᵥ x) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hM_lo x) hc₁.le
    linarith [mul_nonneg hc₂ hK_nn]
  have hhi : ∀ x : I → ℝ,
      dotProduct x ((c₁ • M + c₂ • K) *ᵥ x) ≤ (c₁ * μ₂ + c₂ * κ_K) * dotProduct x x :=
    fun x ↦ by
      rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have hM_scaled : c₁ * dotProduct x (M *ᵥ x) ≤ c₁ * (μ₂ * dotProduct x x) :=
        mul_le_mul_of_nonneg_left (hM_hi x) hc₁.le
      have hK_scaled : c₂ * dotProduct x (K *ᵥ x) ≤ c₂ * (κ_K * dotProduct x x) :=
        mul_le_mul_of_nonneg_left (hK_hi x) hc₂
      linarith
  have hbound := (hM.smul hc₁ |>.add_posSemidef (hK.smul hc₂)).spectralCond_le_of_rayleigh_bounds
    (mul_pos hc₁ hμ₁) hlo hhi
  have halg : (c₁ * μ₂ + c₂ * κ_K) / (c₁ * μ₁) = μ₂ / μ₁ + (c₂ * κ_K) / (c₁ * μ₁) := by
    rw [add_div, mul_div_mul_left _ _ hc₁.ne']
  exact hbound.trans_eq halg

/-- General three-term spectral condition number enclosure for `c₁ • M + c₂ • T + c₃ • K`, where
`M` is symmetric positive definite with Rayleigh bounds `[μ₁, μ₂]` (`0 < μ₁`), `T` is positive
semidefinite with Rayleigh bounds `[τ₁, τ₂]` (`0 ≤ τ₁`), `K` is positive semidefinite with upper
Rayleigh bound `κ_K`, `0 < c₁`, `0 ≤ c₂`, and `0 ≤ c₃`:
`κ₂(c₁ • M + c₂ • T + c₃ • K) ≤ (c₁ * μ₂ + c₂ * τ₂ + c₃ * κ_K) / (c₁ * μ₁ + c₂ * τ₁)`. -/
theorem PosDef.spectralCond_posSemidef_enclosure_le [Nonempty I] {M T K : Matrix I I ℝ}
    (hM : M.PosDef) (hT : T.PosSemidef) (hK : K.PosSemidef)
    {c₁ c₂ c₃ μ₁ μ₂ τ₁ τ₂ κ_K : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hμ₁ : 0 < μ₁) (hτ₁ : 0 ≤ τ₁)
    (hM_lo : ∀ x : I → ℝ, μ₁ * dotProduct x x ≤ dotProduct x (M *ᵥ x))
    (hM_hi : ∀ x : I → ℝ, dotProduct x (M *ᵥ x) ≤ μ₂ * dotProduct x x)
    (hT_lo : ∀ x : I → ℝ, τ₁ * dotProduct x x ≤ dotProduct x (T *ᵥ x))
    (hT_hi : ∀ x : I → ℝ, dotProduct x (T *ᵥ x) ≤ τ₂ * dotProduct x x)
    (hK_hi : ∀ x : I → ℝ, dotProduct x (K *ᵥ x) ≤ κ_K * dotProduct x x) :
    ((hM.smul hc₁ |>.add_posSemidef (hT.smul hc₂)).add_posSemidef (hK.smul hc₃)).spectralCond ≤
      (c₁ * μ₂ + c₂ * τ₂ + c₃ * κ_K) / (c₁ * μ₁ + c₂ * τ₁) := by
  have hlo_pos : 0 < c₁ * μ₁ + c₂ * τ₁ :=
    add_pos_of_pos_of_nonneg (mul_pos hc₁ hμ₁) (mul_nonneg hc₂ hτ₁)
  have hlo : ∀ x : I → ℝ,
      (c₁ * μ₁ + c₂ * τ₁) * dotProduct x x ≤
        dotProduct x ((c₁ • M + c₂ • T + c₃ • K) *ᵥ x) := fun x ↦ by
    have hK_nn : 0 ≤ dotProduct x (K *ᵥ x) := by
      simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg x
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hM_lo x) hc₁.le,
      mul_le_mul_of_nonneg_left (hT_lo x) hc₂, mul_nonneg hc₃ hK_nn]
  have hhi : ∀ x : I → ℝ,
      dotProduct x ((c₁ • M + c₂ • T + c₃ • K) *ᵥ x) ≤
        (c₁ * μ₂ + c₂ * τ₂ + c₃ * κ_K) * dotProduct x x := fun x ↦ by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hM_hi x) hc₁.le,
      mul_le_mul_of_nonneg_left (hT_hi x) hc₂,
      mul_le_mul_of_nonneg_left (hK_hi x) hc₃]
  exact PosDef.spectralCond_le_of_rayleigh_bounds
    ((hM.smul hc₁ |>.add_posSemidef (hT.smul hc₂)).add_posSemidef (hK.smul hc₃))
    hlo_pos hlo hhi

/-- Weighted three-term spectral condition number bound for `c₁ • M + c₂ • T + c₃ • K`, where `M`
is symmetric positive definite with Rayleigh bounds `[μ₁, μ₂]` (`0 < μ₁`), `T` is positive
semidefinite with Rayleigh bounds `[t₁ * μ₁, t₂ * μ₂]` (`0 ≤ t₁`), `K` is positive semidefinite
with upper Rayleigh bound `κ_K`, `0 < c₁`, `0 ≤ c₂`, and `0 ≤ c₃`:
`κ₂(c₁ • M + c₂ • T + c₃ • K) ≤
  (μ₂ / μ₁) * ((c₁ + c₂ * t₂) / (c₁ + c₂ * t₁)) + (c₃ * κ_K) / ((c₁ + c₂ * t₁) * μ₁)`. -/
theorem PosDef.spectralCond_weighted_add_posSemidef_le [Nonempty I] {M T K : Matrix I I ℝ}
    (hM : M.PosDef) (hT : T.PosSemidef) (hK : K.PosSemidef)
    {c₁ c₂ c₃ μ₁ μ₂ t₁ t₂ κ_K : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hμ₁ : 0 < μ₁) (ht₁ : 0 ≤ t₁)
    (hM_lo : ∀ x : I → ℝ, μ₁ * dotProduct x x ≤ dotProduct x (M *ᵥ x))
    (hM_hi : ∀ x : I → ℝ, dotProduct x (M *ᵥ x) ≤ μ₂ * dotProduct x x)
    (hT_lo : ∀ x : I → ℝ, t₁ * μ₁ * dotProduct x x ≤ dotProduct x (T *ᵥ x))
    (hT_hi : ∀ x : I → ℝ, dotProduct x (T *ᵥ x) ≤ t₂ * μ₂ * dotProduct x x)
    (hK_hi : ∀ x : I → ℝ, dotProduct x (K *ᵥ x) ≤ κ_K * dotProduct x x) :
    ((hM.smul hc₁ |>.add_posSemidef (hT.smul hc₂)).add_posSemidef (hK.smul hc₃)).spectralCond ≤
      (μ₂ / μ₁) * ((c₁ + c₂ * t₂) / (c₁ + c₂ * t₁)) + (c₃ * κ_K) / ((c₁ + c₂ * t₁) * μ₁) := by
  have hc12_pos : 0 < c₁ + c₂ * t₁ := add_pos_of_pos_of_nonneg hc₁ (mul_nonneg hc₂ ht₁)
  have hbound := hM.spectralCond_posSemidef_enclosure_le hT hK hc₁ hc₂ hc₃ hμ₁
    (mul_nonneg ht₁ hμ₁.le) hM_lo hM_hi hT_lo hT_hi hK_hi
  have halg : (c₁ * μ₂ + c₂ * (t₂ * μ₂) + c₃ * κ_K) / (c₁ * μ₁ + c₂ * (t₁ * μ₁)) =
      (μ₂ / μ₁) * ((c₁ + c₂ * t₂) / (c₁ + c₂ * t₁)) +
        (c₃ * κ_K) / ((c₁ + c₂ * t₁) * μ₁) := by
    field_simp [hc12_pos.ne', hμ₁.ne']
  exact hbound.trans_eq halg

end SpectralConditioning

section Witnesses

private lemma minEigenvalue_diagonal_fin_two {a b : ℝ} (hab : a ≤ b)
    (hS : (Matrix.diagonal ![a, b]).IsSymm) : hS.minEigenvalue = a := by
  refine le_antisymm ?_ ?_
  · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      norm_num at h00
    have heig : Matrix.diagonal ![a, b] *ᵥ ![1, 0] = a • ![1, 0] := by
      ext i
      fin_cases i <;> simp [mulVec_diagonal]
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  · refine hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (c 1)]

private lemma maxEigenvalue_diagonal_fin_two {a b : ℝ} (hab : a ≤ b)
    (hS : (Matrix.diagonal ![a, b]).IsSymm) : hS.maxEigenvalue = b := by
  refine le_antisymm ?_ ?_
  · refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (c 0)]
  · have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have h01 := congrFun h0 1
      norm_num at h01
    have heig : Matrix.diagonal ![a, b] *ᵥ ![0, 1] = b • ![0, 1] := by
      ext i
      fin_cases i <;> simp [mulVec_diagonal]
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2

private lemma spectralCond_diagonal_fin_two {a b : ℝ} (hab : a ≤ b)
    (hD : (Matrix.diagonal ![a, b]).PosDef) : hD.spectralCond = b / a := by
  rw [PosDef.spectralCond_def, minEigenvalue_diagonal_fin_two hab hD.isHermitian.isSymm,
    maxEigenvalue_diagonal_fin_two hab hD.isHermitian.isSymm]

private lemma dotProduct_mulVec_diagonal_fin_two (a b : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x (Matrix.diagonal ![a, b] *ᵥ x) = a * x 0 ^ 2 + b * x 1 ^ 2 := by
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Concrete `Fin 2` non-vacuity and strict separation witness: `M = diagonal ![1, 5]` has
`M.l2CondNumber = hM.spectralCond = 5`, and for `K = diagonal ![2, 0]`, `c₁ = 2`, `c₂ = 1`, the
sum `c₁ • M + c₂ • K = diagonal ![4, 10]` satisfies
`κ₂(c₁ • M + c₂ • K) = 5 / 2 < 6 = 5 / 1 + (c₂ * 2) / (c₁ * 1)` as well as the bound from
`PosDef.spectralCond_add_posSemidef_le`. -/
theorem exists_posDef_add_posSemidef_cond_witness :
    ∃ (M K : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.PosDef) (hK : K.PosSemidef)
      (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂),
      M = Matrix.diagonal ![1, 5] ∧
      K = Matrix.diagonal ![2, 0] ∧
      c₁ = 2 ∧
      c₂ = 1 ∧
      M.l2CondNumber = hM.spectralCond ∧
      hM.spectralCond = 5 ∧
      c₁ • M + c₂ • K = Matrix.diagonal ![4, 10] ∧
      (c₁ • M + c₂ • K).l2CondNumber =
        (hM.smul hc₁ |>.add_posSemidef (hK.smul hc₂)).spectralCond ∧
      (hM.smul hc₁ |>.add_posSemidef (hK.smul hc₂)).spectralCond = 5 / 2 ∧
      (hM.smul hc₁ |>.add_posSemidef (hK.smul hc₂)).spectralCond <
        5 / 1 + (c₂ * 2) / (c₁ * 1) ∧
      (hM.smul hc₁ |>.add_posSemidef (hK.smul hc₂)).spectralCond ≤
        5 / 1 + (c₂ * 2) / (c₁ * 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 5]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  let c₁ : ℝ := 2
  let c₂ : ℝ := 1
  have hM : M.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hK : K.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hc₁ : 0 < c₁ := by norm_num [c₁]
  have hc₂ : 0 ≤ c₂ := by norm_num [c₂]
  have hM_spec : hM.spectralCond = 5 := by
    rw [spectralCond_diagonal_fin_two (by norm_num) hM]
    norm_num
  have hMK_eq : c₁ • M + c₂ • K = Matrix.diagonal ![4, 10] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, K, c₁, c₂] <;> norm_num
  have hMK_pd : (c₁ • M + c₂ • K).PosDef := hM.smul hc₁ |>.add_posSemidef (hK.smul hc₂)
  have hMK_spec : hMK_pd.spectralCond = 5 / 2 := by
    have hD : (Matrix.diagonal ![(4 : ℝ), 10]).PosDef :=
      PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hcongr : hMK_pd.spectralCond = hD.spectralCond := by
      congr 1
    rw [hcongr, spectralCond_diagonal_fin_two (by norm_num) hD]
    norm_num
  have hM_lo : ∀ x : Fin 2 → ℝ, (1 : ℝ) * dotProduct x x ≤ dotProduct x (M *ᵥ x) := fun x ↦ by
    rw [dotProduct_mulVec_diagonal_fin_two]
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 1)]
  have hM_hi : ∀ x : Fin 2 → ℝ, dotProduct x (M *ᵥ x) ≤ (5 : ℝ) * dotProduct x x := fun x ↦ by
    rw [dotProduct_mulVec_diagonal_fin_two]
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0)]
  have hK_hi : ∀ x : Fin 2 → ℝ, dotProduct x (K *ᵥ x) ≤ (2 : ℝ) * dotProduct x x := fun x ↦ by
    rw [dotProduct_mulVec_diagonal_fin_two]
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 1)]
  have hbound : hMK_pd.spectralCond ≤ 5 / 1 + (c₂ * 2) / (c₁ * 1) :=
    hM.spectralCond_add_posSemidef_le hK hc₁ hc₂ one_pos hM_lo hM_hi hK_hi
  refine ⟨M, K, hM, hK, c₁, c₂, hc₁, hc₂, rfl, rfl, rfl, rfl,
    hM.l2CondNumber_eq_spectralCond, hM_spec, hMK_eq, hMK_pd.l2CondNumber_eq_spectralCond,
    hMK_spec, ?_, hbound⟩
  rw [hMK_spec]
  norm_num [c₁, c₂]

end Witnesses

end Matrix
