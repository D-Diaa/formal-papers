module

public import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Defs

import PaperLib.Geometry.SymplecticFloer.ConleyZehnder.Basic

/-!
# Orthogonal-Symplectic Souriau Evaluation, Fixed-Point Criteria, and Half-Turn Witnesses

This module evaluates `graphGramSqrt`, `graphUnitaryFrame`, and `graphSouriau` on realified unitary
matrices `ofUnitary U` (yielding the block-swap involution `fromBlocks 0 1 1 0` at `1`), equates
symplectic fixed vectors `A *ᵥ x = x` with Souriau conjugation at `1`, nontrivial diagonal
Lagrangian intersection `graphSubspace A ⊓ graphSubspace 1 ≠ ⊥`, and `det (1 - A) = 0`, computes
the Conley–Zehnder index of the non-closed half-turn path `halfTurnPath n`, and provides
`[Nontrivial]` separating witnesses on `ℝ^{Fin 2 ⊕ Fin 2}`.

## Main declarations

- `Matrix.spectralAngleSum_fromBlocks_zero_smul_one`: spectral angle sum of an off-diagonal scalar
  involution `fromBlocks 0 (c • 1) (c • 1) 0`.
- `TauCeti.GLSymplectic.graphGramSqrt_ofUnitary`, `TauCeti.GLSymplectic.graphGramSqrt_one`,
  `TauCeti.GLSymplectic.coe_graphUnitaryFrame_ofUnitary`,
  `TauCeti.GLSymplectic.coe_graphUnitaryFrame_one`,
  `TauCeti.GLSymplectic.coe_graphSouriau_ofUnitary`,
  `TauCeti.GLSymplectic.coe_graphSouriau_one`: explicit evaluation on `ofUnitary U` and `1`.
- `TauCeti.GLSymplectic.graphSouriau_one_mulVec_star_graphFrame_iff`,
  `TauCeti.GLSymplectic.toLp_graphFrame_mulVec_mem_graphSubspace_one_iff`,
  `TauCeti.GLSymplectic.exists_ne_zero_mulVec_eq_self_iff_graphSubspace_inf_ne_bot`,
  `TauCeti.GLSymplectic.exists_ne_zero_mulVec_eq_self_iff_det_one_sub_eq_zero`,
  `TauCeti.GLSymplectic.graphSubspace_inf_one_ne_bot_iff_det_one_sub_eq_zero`: Souriau, diagonal
  Lagrangian intersection, and determinant characterizations of symplectic fixed points.
- `TauCeti.GLSymplectic.negScalarUnitary`, `TauCeti.GLSymplectic.negScalar`,
  `TauCeti.GLSymplectic.unitaryHalfTurnPath`, `TauCeti.GLSymplectic.halfTurnPath`,
  `TauCeti.GLSymplectic.conleyZehnderIndex_halfTurnPath`: half-turn symplectic path of index
  `Fintype.card n`.
- `TauCeti.GLSymplectic.exists_nontrivial_conleyZehnderIndex_witnesses`,
  `TauCeti.GLSymplectic.exists_fixedPoint_and_fixedPointFree_symplectic_witnesses`: `[Nontrivial]`
  separating witnesses.
-/

public section

open Matrix Matrix.GeneralLinearGroup Matrix.UnitaryGroup Complex
open scoped MatrixOrder ComplexOrder unitInterval ComplexConjugate

namespace Matrix

section OffDiagonalSpectralAngleSum

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- For an off-diagonal scalar involution `fromBlocks 0 (c • 1) (c • 1) 0` on `p ⊕ p`, the spectral
angle sum splits into `Fintype.card p` copies of the eigenvalue pair `{c, -c}`. -/
theorem spectralAngleSum_fromBlocks_zero_smul_one (c : ℂ) :
    spectralAngleSum
        (fromBlocks (0 : Matrix p p ℂ) (c • (1 : Matrix p p ℂ)) (c • (1 : Matrix p p ℂ)) 0) =
      Fintype.card p * ((if c = 1 then 0 else arg (-c) / (2 * Real.pi)) +
        (if -c = 1 then 0 else arg c / (2 * Real.pi))) := by
  let H : Matrix (p ⊕ p) (p ⊕ p) ℂ := fromBlocks (1 : Matrix p p ℂ) 1 1 (-1)
  let Q : Matrix (p ⊕ p) (p ⊕ p) ℂ := ((2 : ℂ)⁻¹) • H
  have hHH : H * H = (2 : ℂ) • (1 : Matrix (p ⊕ p) (p ⊕ p) ℂ) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · simp [H, fromBlocks_multiply, hij]; norm_num
      · simp [H, fromBlocks_multiply, hij]
    · simp [H, fromBlocks_multiply]
    · simp [H, fromBlocks_multiply]
    · by_cases hij : i = j
      · simp [H, fromBlocks_multiply, hij]; norm_num
      · simp [H, fromBlocks_multiply, hij]
  have hHQ : H * Q = 1 := by
    rw [show Q = ((2 : ℂ)⁻¹) • H from rfl, mul_smul_comm, hHH, smul_smul]; norm_num
  have hQH : Q * H = 1 := by
    rw [show Q = ((2 : ℂ)⁻¹) • H from rfl, smul_mul_assoc, hHH, smul_smul]; norm_num
  have hconj :
      H * fromBlocks (0 : Matrix p p ℂ) (c • (1 : Matrix p p ℂ)) (c • (1 : Matrix p p ℂ)) 0 * Q =
        diagonal (Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c)) := by
    rw [show Q = ((2 : ℂ)⁻¹) • H from rfl, mul_smul_comm]
    simp only [H, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add, add_neg_cancel, neg_add_cancel]
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
    · simp
    · simp
    · by_cases hij : i = j
      · simp [hij]; ring
      · simp [hij]
  rw [← spectralAngleSum_conj hHQ hQH, hconj, spectralAngleSum_diagonal, Fintype.sum_sum_type]
  have hs1 : (∑ i : p,
      if Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inl i) = 1 then 0
      else arg (-Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inl i)) / (2 * Real.pi)) =
        Fintype.card p * (if c = 1 then 0 else arg (-c) / (2 * Real.pi)) := by
    have hc1 : (∑ i : p,
        if Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inl i) = 1 then 0
        else arg (-Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inl i)) / (2 * Real.pi)) =
        ∑ _ : p, (if c = 1 then (0 : ℝ) else arg (-c) / (2 * Real.pi)) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs2 : (∑ i : p,
      if Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inr i) = 1 then 0
      else arg (-Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inr i)) / (2 * Real.pi)) =
        Fintype.card p * (if -c = 1 then 0 else arg c / (2 * Real.pi)) := by
    have hc2 : (∑ i : p,
        if Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inr i) = 1 then 0
        else arg (-Sum.elim (fun _ : p ↦ c) (fun _ : p ↦ -c) (Sum.inr i)) / (2 * Real.pi)) =
        ∑ _ : p, (if -c = 1 then (0 : ℝ) else arg c / (2 * Real.pi)) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hc2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hs1, hs2, ← mul_add]

end OffDiagonalSpectralAngleSum

end Matrix

namespace TauCeti.GLSymplectic

/-! ### Orthogonal-symplectic evaluation, diagonal Souriau involution, and fixed points -/

section SouriauFixedPoints

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every complex unitary matrix `U ∈ unitaryGroup n ℂ`, its realified symplectic matrix
`ofUnitary U` is orthogonal, so `graphGramSqrt (ofUnitary U) = Real.sqrt 2 • 1`. -/
@[simp]
theorem graphGramSqrt_ofUnitary (U : unitaryGroup n ℂ) :
    graphGramSqrt (ofUnitary U) = Real.sqrt 2 • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  have horth : (((ofUnitary U : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ *
      ((ofUnitary U : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
    have hmem := (Subgroup.mem_inf.1 (unitaryGroupEquivSymplecticInfOrthogonal U).2).2
    have hunit : (((unitaryGroupEquivSymplecticInfOrthogonal U :
        ↥(GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ))) : GL (n ⊕ n) ℝ) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
      rwa [mem_unitarySubgroup_iff, Units.unitary_eq] at hmem
    have hmul := Unitary.star_mul_self_of_mem hunit
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hmul
    simpa [ofUnitary_apply, Subgroup.coe_inclusion] using hmul
  rw [graphGramSqrt_def, horth, ← two_smul ℝ]
  refine CFC.sqrt_unique ?_ (smul_nonneg (Real.sqrt_nonneg 2) zero_le_one)
  rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt (by norm_num)]

/-- At `1 : GLSymplectic n ℝ`, the positive-definite Gram square root is `Real.sqrt 2 • 1`. -/
@[simp]
theorem graphGramSqrt_one :
    graphGramSqrt (1 : GLSymplectic n ℝ) = Real.sqrt 2 • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  simpa using graphGramSqrt_ofUnitary (1 : unitaryGroup n ℂ)

/-- For every unitary matrix `U ∈ unitaryGroup n ℂ`, the graph unitary frame of `ofUnitary U` is
`(Real.sqrt 2)⁻¹ • graphFrame U.realify`. -/
theorem coe_graphUnitaryFrame_ofUnitary (U : unitaryGroup n ℂ) :
    (graphUnitaryFrame (ofUnitary U) : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.graphFrame (U : Matrix n n ℂ).realify := by
  have h := graphFrame_eq_graphUnitaryFrame_mul (ofUnitary U)
  rw [coe_ofUnitary, graphGramSqrt_ofUnitary] at h
  have hmap : (Real.sqrt 2 • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).map ((↑) : ℝ → ℂ) =
      (Real.sqrt 2 : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    ext p q; by_cases hpq : p = q <;> simp [hpq]
  rw [hmap, mul_smul_comm, Matrix.mul_one] at h
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  rw [h, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- At the identity `1 : GLSymplectic n ℝ`, the polar unitary graph frame equals
`((Real.sqrt 2)⁻¹ : ℂ) • graphFrame 1`. -/
theorem coe_graphUnitaryFrame_one :
    (graphUnitaryFrame (1 : GLSymplectic n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.graphFrame (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  simpa using coe_graphUnitaryFrame_ofUnitary (1 : unitaryGroup n ℂ)

/-- For every unitary matrix `U ∈ unitaryGroup n ℂ`, the graph Souriau matrix of `ofUnitary U` is
the off-diagonal block matrix `fromBlocks 0 Uᵀ U 0`. -/
@[simp]
theorem coe_graphSouriau_ofUnitary (U : unitaryGroup n ℂ) :
    (graphSouriau (ofUnitary U) : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      Matrix.fromBlocks 0 (U : Matrix n n ℂ)ᵀ (U : Matrix n n ℂ) 0 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) = (2 : ℂ)⁻¹ := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 :=
      mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, hs]
  have hII : Complex.I * Complex.I = -1 := by simpa only [sq] using Complex.I_sq
  rw [coe_graphSouriau, coe_graphUnitaryFrame_ofUnitary, graphFrame_realify_conley_zehnder,
    transpose_smul, smul_mul_smul_comm, h2, fromBlocks_transpose, transpose_one, transpose_neg,
    transpose_smul, transpose_one, transpose_smul, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, smul_mul_assoc,
    mul_smul_comm, smul_neg, neg_smul, smul_smul, hII, neg_neg, one_smul, add_neg_cancel,
    ← two_smul ℂ]
  rw [fromBlocks_smul, smul_zero, smul_smul, smul_smul]
  norm_num

/-- At the identity `1 : GLSymplectic n ℝ`, the graph Souriau matrix is the block-swap involution
`fromBlocks 0 1 1 0`. -/
@[simp]
theorem coe_graphSouriau_one :
    (graphSouriau (1 : GLSymplectic n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      Matrix.fromBlocks 0 1 1 0 := by
  simpa using coe_graphSouriau_ofUnitary (1 : unitaryGroup n ℂ)

/-- **Souriau fixed-point characterization.** For every `A : GLSymplectic n ℝ` and every real vector
`x : n ⊕ n → ℝ`, the complex graph vector `z_x = graphFrame A *ᵥ (x_ℂ)` satisfies
`graphSouriau 1 *ᵥ star z_x = z_x` if and only if `A *ᵥ x = x`. -/
theorem graphSouriau_one_mulVec_star_graphFrame_iff (A : GLSymplectic n ℝ) (x : n ⊕ n → ℝ) :
    (graphSouriau (1 : GLSymplectic n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) *ᵥ
        star (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ
          fun k ↦ (x k : ℂ)) =
      Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ
        (fun k ↦ (x k : ℂ)) ↔
      ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ x = x := by
  set M := ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)
  rw [coe_graphSouriau_one, graphFrame_mulVec]
  have hstar :
      star (Sum.elim (fun i ↦ conj ((x (Sum.inl i) : ℂ) + x (Sum.inr i) * Complex.I))
          (fun i ↦ ((M *ᵥ x) (Sum.inl i) : ℂ) + (M *ᵥ x) (Sum.inr i) * Complex.I)) =
        Sum.elim (fun i ↦ (x (Sum.inl i) : ℂ) + x (Sum.inr i) * Complex.I)
          (fun i ↦ conj (((M *ᵥ x) (Sum.inl i) : ℂ) + (M *ᵥ x) (Sum.inr i) * Complex.I)) := by
    ext (i | i) <;> simp
  rw [hstar, fromBlocks_mulVec, zero_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_add,
    add_zero]
  refine ⟨fun h ↦ ?_, fun hMx ↦ by rw [hMx]; ext (i | i) <;> rfl⟩
  ext (i | i)
  · simpa [eq_comm] using congrArg Complex.re (congrFun h (Sum.inr i))
  · simpa [eq_comm] using congrArg Complex.im (congrFun h (Sum.inr i))

/-- Membership of a graph vector `WithLp.toLp 2 (graphFrame A *ᵥ x_ℂ)` in the diagonal Lagrangian
subspace `Matrix.graphSubspace 1` is equivalent to `A *ᵥ x = x`. -/
theorem toLp_graphFrame_mulVec_mem_graphSubspace_one_iff
    (A : GLSymplectic n ℝ) (x : n ⊕ n → ℝ) :
    WithLp.toLp 2 (Matrix.graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ
        fun k ↦ (x k : ℂ)) ∈
      Matrix.graphSubspace (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) ↔
      ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ x = x := by
  set M := ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)
  rw [mem_graphSubspace_iff]
  refine ⟨?_, fun hMx ↦ ⟨x, by rw [one_mulVec, graphFrame_mulVec, hMx]⟩⟩
  rintro ⟨y, hy⟩
  have hy' := congrArg WithLp.ofLp hy
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, graphFrame_mulVec, one_mulVec] at hy'
  have hyx : y = x := by
    ext (i | i)
    · simpa using congrArg Complex.re (congrFun hy' (Sum.inl i))
    · simpa using congrArg Complex.im (congrFun hy' (Sum.inl i))
  subst hyx
  ext (i | i)
  · simpa using (congrArg Complex.re (congrFun hy' (Sum.inr i))).symm
  · simpa using (congrArg Complex.im (congrFun hy' (Sum.inr i))).symm

/-- **Diagonal Lagrangian intersection criterion.** A symplectic matrix `A : GLSymplectic n ℝ` fixes
a nonzero real vector `x ∈ ℝ^{n ⊕ n} \ {0}` if and only if its Lagrangian graph `graphSubspace A`
intersects the diagonal Lagrangian `graphSubspace 1` nontrivially. -/
theorem exists_ne_zero_mulVec_eq_self_iff_graphSubspace_inf_ne_bot (A : GLSymplectic n ℝ) :
    (∃ x : n ⊕ n → ℝ, x ≠ 0 ∧ ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ x = x) ↔
      Matrix.graphSubspace ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) ⊓
        Matrix.graphSubspace (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) ≠ ⊥ := by
  set M := ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hMx⟩
    refine ⟨WithLp.toLp 2 (Matrix.graphFrame M *ᵥ fun k ↦ (x k : ℂ)),
      ⟨mem_graphSubspace_iff.2 ⟨x, congrArg (WithLp.toLp 2) (graphFrame_mulVec M x).symm⟩,
        (toLp_graphFrame_mulVec_mem_graphSubspace_one_iff A x).2 hMx⟩, fun h0 ↦ hx ?_⟩
    have h0' := congrArg WithLp.ofLp h0
    rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, graphFrame_mulVec] at h0'
    ext (i | i)
    · simpa using congrArg Complex.re (congrFun h0' (Sum.inl i))
    · simpa using congrArg Complex.im (congrFun h0' (Sum.inl i))
  · rintro ⟨w, ⟨hwA, hw1⟩, hw0⟩
    obtain ⟨x, rfl⟩ := mem_graphSubspace_iff.1 hwA
    have hzw := congrArg (WithLp.toLp 2) (graphFrame_mulVec M x)
    refine ⟨x, fun hx0 ↦ hw0 (by subst hx0; ext (i | i) <;> simp),
      (toLp_graphFrame_mulVec_mem_graphSubspace_one_iff A x).1 (hzw.symm ▸ hw1)⟩

/-- A real symplectic matrix `A` fixes a nonzero real vector if and only if `det (1 - A) = 0`. -/
theorem exists_ne_zero_mulVec_eq_self_iff_det_one_sub_eq_zero (A : GLSymplectic n ℝ) :
    (∃ x : n ⊕ n → ℝ, x ≠ 0 ∧ ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *ᵥ x = x) ↔
      (1 - ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- Nontrivial intersection of `graphSubspace A` with the diagonal `graphSubspace 1` is equivalent
to `det (1 - A) = 0`. -/
theorem graphSubspace_inf_one_ne_bot_iff_det_one_sub_eq_zero (A : GLSymplectic n ℝ) :
    Matrix.graphSubspace ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) ⊓
        Matrix.graphSubspace (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) ≠ ⊥ ↔
      (1 - ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det = 0 :=
  (exists_ne_zero_mulVec_eq_self_iff_graphSubspace_inf_ne_bot A).symm.trans
    (exists_ne_zero_mulVec_eq_self_iff_det_one_sub_eq_zero A)

end SouriauFixedPoints

/-! ### Explicit half-turn symplectic path and `[Nontrivial]` witnesses -/

section Witnesses

/-- The central unitary scalar `-1` in `unitaryGroup n ℂ`. -/
noncomputable def negScalarUnitary (n : Type*) [Fintype n] [DecidableEq n] :
    unitaryGroup n ℂ :=
  ⟨(-1 : ℂ) • (1 : Matrix n n ℂ),
    Unitary.smul_mem_of_mem (Unitary.mem_iff_star_mul_self.2 (by simp)) (one_mem _)⟩

/-- Underlying complex matrix of `negScalarUnitary n`. -/
@[simp]
theorem coe_negScalarUnitary {n : Type*} [Fintype n] [DecidableEq n] :
    (negScalarUnitary n : Matrix n n ℂ) = (-1 : ℂ) • (1 : Matrix n n ℂ) := by
  simp [negScalarUnitary]

/-- The central involution `-I` in `GLSymplectic n ℝ`, given as `ofUnitary (negScalarUnitary n)`. -/
noncomputable def negScalar (n : Type*) [Fintype n] [DecidableEq n] : GLSymplectic n ℝ :=
  ofUnitary (negScalarUnitary n)

/-- Underlying real matrix of `negScalar n` is `-1`. -/
@[simp]
theorem coe_negScalar {n : Type*} [Fintype n] [DecidableEq n] :
    ((negScalar n : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = -1 := by
  rw [negScalar, coe_ofUnitary, coe_negScalarUnitary, neg_one_smul, Matrix.realify_neg,
    Matrix.realify_one]

/-- The unitary half-turn path `t ↦ e^{π i t} • 1` from `1` to `negScalarUnitary n` in
`unitaryGroup n ℂ`. -/
noncomputable def unitaryHalfTurnPath (n : Type*) [Fintype n] [DecidableEq n] :
    Path (1 : unitaryGroup n ℂ) (negScalarUnitary n) where
  toFun t := ⟨(Circle.exp (Real.pi * t) : ℂ) • (1 : Matrix n n ℂ),
    Unitary.smul_mem_of_mem (Circle.exp _).coe_mem_unitary (one_mem _)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [negScalarUnitary, Circle.coe_exp, Complex.exp_pi_mul_I])

/-- Underlying complex matrix of `unitaryHalfTurnPath n t`. -/
@[simp]
theorem coe_unitaryHalfTurnPath_apply {n : Type*} [Fintype n] [DecidableEq n] (t : I) :
    (unitaryHalfTurnPath n t : Matrix n n ℂ) = (Circle.exp (Real.pi * t) : ℂ) • 1 := by
  simp [unitaryHalfTurnPath]

/-- The symplectic half-turn path `t ↦ ofUnitary (e^{π i t} • 1)` from `1` to `negScalar n` in
`GLSymplectic n ℝ`. -/
noncomputable def halfTurnPath (n : Type*) [Fintype n] [DecidableEq n] :
    Path (1 : GLSymplectic n ℝ) (negScalar n) where
  toFun t := ofUnitary (unitaryHalfTurnPath n t)
  continuous_toFun := continuous_ofUnitary.comp (unitaryHalfTurnPath n).continuous
  source' := by simp
  target' := by simp [negScalar]

/-- Evaluation of `halfTurnPath n` at `t : I`. -/
@[simp]
theorem halfTurnPath_apply {n : Type*} [Fintype n] [DecidableEq n] (t : I) :
    halfTurnPath n t = ofUnitary (unitaryHalfTurnPath n t) := by
  rw [halfTurnPath]; rfl

/-- Along the non-closed symplectic half-turn path `halfTurnPath n` from `1` to `negScalar n`, the
Robbin–Salamon–Conley–Zehnder index equals `Fintype.card n`. -/
@[simp]
theorem conleyZehnderIndex_halfTurnPath {n : Type*} [Fintype n] [DecidableEq n] :
    conleyZehnderIndex (halfTurnPath n) = (Fintype.card n : ℝ) := by
  rw [conleyZehnderIndex_eq_angleChange_sub_spectralAngleSum]
  have hs0 : spectralAngleSum (graphSouriau (1 : GLSymplectic n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      0 := by
    rw [coe_graphSouriau_one]
    simpa using Matrix.spectralAngleSum_fromBlocks_zero_smul_one (p := n) (1 : ℂ)
  have hs1 : spectralAngleSum (graphSouriau (negScalar n) : Matrix (n ⊕ n) (n ⊕ n) ℂ) = 0 := by
    rw [negScalar, coe_graphSouriau_ofUnitary, coe_negScalarUnitary, transpose_smul, transpose_one]
    simpa using Matrix.spectralAngleSum_fromBlocks_zero_smul_one (p := n) (-1 : ℂ)
  let c : Circle := ⟨(-1 : ℂ) ^ Fintype.card n, mem_sphere_zero_iff_norm.2 (by simp)⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective c
  have hangle : Circle.angleChange
      ((halfTurnPath n).map (continuous_detCircle.comp continuous_graphSouriau)) =
        (Fintype.card n : ℝ) * (2 * Real.pi) := by
    rw [Circle.angleChange_eq_sub _
      (θ := fun t : I ↦ θ₀ + (Fintype.card n : ℝ) * (2 * Real.pi * (t : ℝ))) (by fun_prop)
      (fun t ↦ by
        refine Circle.ext ?_
        rw [Circle.exp_add, Circle.coe_mul, hθ₀, Circle.coe_exp]
        simp only [Path.map_coe, Function.comp_apply, halfTurnPath_apply, detCircle_graphSouriau,
          ofUnitary_apply, coe_graphPhase_inclusion, maslovPhase_inclusion,
          ContinuousMulEquiv.symm_apply_apply, coe_detCircle, coe_unitaryHalfTurnPath_apply,
          det_smul, det_one, mul_one, Circle.coe_exp]
        have hc : (c : ℂ) = (-1 : ℂ) ^ Fintype.card n := rfl
        rw [hc, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring)]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; ring
  rw [hs0, hs1, hangle, sub_self, sub_zero]
  exact mul_div_cancel_right₀ (Fintype.card n : ℝ) (by positivity : (2 * Real.pi : ℝ) ≠ 0)

/-- Non-vacuity witness on the 4-dimensional symplectic space `ℝ^{Fin 2 ⊕ Fin 2}`: there exist a
nontrivial symplectic loop of nonzero Conley–Zehnder index (`4`), a non-closed symplectic path of
nonzero Conley–Zehnder index (`2`), and a constant path of Conley–Zehnder index `0`. -/
theorem exists_nontrivial_conleyZehnderIndex_witnesses :
    (∃ Φ : Path (1 : GLSymplectic (Fin 2) ℝ) 1, conleyZehnderIndex Φ ≠ 0) ∧
    (∃ B : GLSymplectic (Fin 2) ℝ, B ≠ 1 ∧
      ∃ Ψ : Path (1 : GLSymplectic (Fin 2) ℝ) B, conleyZehnderIndex Ψ ≠ 0) ∧
    (∃ Φ₀ : Path (1 : GLSymplectic (Fin 2) ℝ) 1, conleyZehnderIndex Φ₀ = 0) := by
  let rotLoop : Path (1 : GLSymplectic (Fin 2) ℝ) 1 :=
    ((scalarRotationLoop (Fin 2)).map continuous_ofUnitary).cast
      (map_one ofUnitary).symm (map_one ofUnitary).symm
  refine ⟨⟨rotLoop, ?_⟩, ⟨negScalar (Fin 2), ?_, halfTurnPath (Fin 2), ?_⟩,
    ⟨Path.refl 1, conleyZehnderIndex_refl 1⟩⟩
  · dsimp [rotLoop]
    rw [conleyZehnderIndex_cast, conleyZehnderIndex_scalarRotationLoop]; norm_num
  · intro h
    have hmat := congrArg (fun g : GLSymplectic (Fin 2) ℝ ↦
      (((g : GL (Fin 2 ⊕ Fin 2) ℝ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (Sum.inl 0) (Sum.inl 0))) h
    simp [coe_negScalar] at hmat; norm_num at hmat
  · rw [conleyZehnderIndex_halfTurnPath]; norm_num

/-- Non-vacuity witness for symplectic fixed-point / diagonal Lagrangian intersection criteria on
the 4-dimensional symplectic space `ℝ^{Fin 2 ⊕ Fin 2}`: `1` has nontrivial diagonal intersection
while `negScalar (Fin 2)` (`-I_4`) is fixed-point-free. -/
theorem exists_fixedPoint_and_fixedPointFree_symplectic_witnesses :
    (∃ A : GLSymplectic (Fin 2) ℝ,
      Matrix.graphSubspace
        ((A : GL (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ⊓
        Matrix.graphSubspace 1 ≠ ⊥) ∧
    (∃ B : GLSymplectic (Fin 2) ℝ,
      Matrix.graphSubspace
        ((B : GL (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ⊓
        Matrix.graphSubspace 1 = ⊥) := by
  refine ⟨⟨1, ?_⟩, ⟨negScalar (Fin 2), ?_⟩⟩
  · rw [← exists_ne_zero_mulVec_eq_self_iff_graphSubspace_inf_ne_bot]
    refine ⟨Pi.single (Sum.inl 0) 1, fun h0 ↦ ?_,
      by rw [Subgroup.coe_one, Units.val_one, one_mulVec]⟩
    have := congrFun h0 (Sum.inl 0); simp at this
  · by_contra hne
    obtain ⟨x, hx0, hx⟩ :=
      (exists_ne_zero_mulVec_eq_self_iff_graphSubspace_inf_ne_bot (negScalar (Fin 2))).2 hne
    rw [coe_negScalar, neg_mulVec, one_mulVec] at hx
    apply hx0; ext k
    have hk := congrFun hx k
    simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢; linarith

end Witnesses

end TauCeti.GLSymplectic
