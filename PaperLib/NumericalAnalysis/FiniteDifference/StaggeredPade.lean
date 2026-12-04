/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Staggered Fourth-Order Padé Preconditioners and Block-Curl Estimates

This module develops reusable finite-difference matrix infrastructure on top of
`PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian` and
`PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian` (all results are proved
unconditionally under standard Lean axioms):

1. **Symmetric and periodic fourth-order staggered Padé operators**:
   `Matrix.staggeredPadeSymm` on `Fin m` and `Matrix.periodicStaggeredPade` on `ZMod N`, their
   unconditional positive definiteness, Rayleigh quotient coercivity `5 / 6 ≤ λ_min`, and uniform
   inverse operator-norm bound `‖A⁻¹‖ ≤ 6 / 5` (strict `< 6 / 5` for Dirichlet, exact `= 6 / 5`
   on `ZMod 2`).
2. **Staggered forward differences, Kronecker `ℓ²` norms, and block-curl operator norm**:
   `Matrix.staggeredForwardDiff` with `‖D₁‖ ≤ 2 / |h|`, rectangular Kronecker `ℓ²` norm bounds
   `‖A ⊗ₖ 1‖ ≤ ‖A‖` and `‖1 ⊗ₖ B‖ ≤ ‖B‖`, `Matrix.blockCurlMatrix`, the discrete Lagrange
   identity equating `‖curl u‖₂² + ‖div* u‖₂²` under commutation `X * Yᵀ = Yᵀ * X`, etc., and the
   universal bound `‖blockCurlMatrix X Y Z‖ ≤ √(‖X‖² + ‖Y‖² + ‖Z‖²)`.
3. **Sharpness and counterexample witnesses**:
   Nyquist attainment `‖(periodicStaggeredPade 2)⁻¹‖ = 6 / 5`, strict Dirichlet bound on `Fin 2`,
   and a `Fin 2` non-commuting block-curl counterexample showing the commutation hypothesis is
   essential.

## Main definitions

* `Matrix.staggeredPadeSymm`: symmetric tridiagonal fourth-order staggered Padé operator
  `(1 / 24) * tridiag(1, 22, 1)` on `Fin m`.
* `Matrix.periodicStaggeredPade`: periodic fourth-order staggered Padé operator
  `(1 / 24) • (24 • 1 - periodicLaplacian N)` on `ZMod N`.
* `Matrix.staggeredForwardDiff`: rectangular `(m - 1) × m` staggered forward finite-difference
  matrix `D₁`.
* `Matrix.blockCurlMatrix`: three-component discrete block curl matrix on `Fin 3 × ι`.

## Main results

* `Matrix.isSymm_staggeredPadeSymm`, `Matrix.staggeredPadeSymm_eq_dstOneMatrix_mul_diagonal`,
  `Matrix.posDef_staggeredPadeSymm`, `Matrix.l2_opNorm_staggeredPadeSymm_inv_le`,
  `Matrix.l2_opNorm_staggeredPadeSymm_inv_lt`: DST-I spectral diagonalization, positive
  definiteness, and uniform inverse spectral bound `< 6 / 5` for `Matrix.staggeredPadeSymm`.
* `Matrix.isSymm_periodicStaggeredPade`, `Matrix.rayleigh_bounds_periodicStaggeredPade`,
  `Matrix.posDef_periodicStaggeredPade`, `Matrix.l2_opNorm_periodicStaggeredPade_inv_le`:
  Rayleigh coercivity `5 / 6` and inverse spectral norm `≤ 6 / 5` for
  `Matrix.periodicStaggeredPade`.
* `Matrix.staggeredForwardDiff_mulVec`, `Matrix.l2_opNorm_staggeredForwardDiff_le`,
  `Matrix.l2_opNorm_kronecker_one_le`, `Matrix.l2_opNorm_one_kronecker_le`:
  staggered forward difference and rectangular Kronecker `ℓ²` operator norm bounds.
* `Matrix.blockCurlMatrix_mulVec`, `Matrix.dotProduct_blockCurlMatrix_add_div_eq`,
  `Matrix.l2_opNorm_blockCurlMatrix_le`, `Matrix.l2_opNorm_blockCurlMatrix_kronecker_le`:
  discrete curl–divergence Lagrange identity and block-curl spectral norm bounds.
* `Matrix.l2_opNorm_periodicStaggeredPade_inv_two`,
  `Matrix.l2_opNorm_staggeredPadeSymm_inv_two_lt`,
  `Matrix.not_l2_opNorm_blockCurlMatrix_le_of_noncomm`: sharpness and counterexample witnesses.

## References

* S. K. Lele, *Compact finite difference schemes with spectral-like resolution*, J. Comput. Phys.
  103 (1992), 16–42, `doi:10.1016/0021-9991(92)90324-R`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, Philadelphia, 2007, `ISBN 978-0-89871-629-0`.
-/

public section

open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Matrix

private lemma real_l2_norm_sq_toLp {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i : ι, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]

private lemma l2_opNorm_le_of_sum_sq_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u : n → ℝ, ∑ i : m, (A *ᵥ u) i ^ 2 ≤ C ^ 2 * ∑ j : n, u j ^ 2) :
    ‖A‖ ≤ C := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  have h1 : ‖((toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) A u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    calc ‖((toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
          LinearMap.toContinuousLinearMap) A u‖ ^ 2
        = ∑ i : m, (A *ᵥ u.ofLp) i ^ 2 := by
            change ‖(WithLp.toLp 2 (A *ᵥ u.ofLp) : EuclideanSpace ℝ m)‖ ^ 2 = _
            exact real_l2_norm_sq_toLp (A *ᵥ u.ofLp)
      _ ≤ C ^ 2 * ∑ j : n, u.ofLp j ^ 2 := hbound u.ofLp
      _ = (C * ‖u‖) ^ 2 := by
            rw [← real_l2_norm_sq_toLp u.ofLp, WithLp.toLp_ofLp]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u))).mp h1

private lemma sum_sq_mulVec_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (u : n → ℝ) :
    ∑ i : m, (A *ᵥ u) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j : n, u j ^ 2 := by
  have h_l : ‖(WithLp.toLp 2 (A *ᵥ u) : EuclideanSpace ℝ m)‖ ^ 2 = ∑ i : m, (A *ᵥ u) i ^ 2 :=
    real_l2_norm_sq_toLp (A *ᵥ u)
  have h_r : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ j : n, u j ^ 2 := real_l2_norm_sq_toLp u
  have h_lhs : ‖(WithLp.toLp 2 (A *ᵥ u) : EuclideanSpace ℝ m)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 u‖ :=
    A.l2_opNorm_mulVec (WithLp.toLp 2 u)
  have h_sq := pow_le_pow_left₀ (norm_nonneg _) h_lhs 2
  rw [h_l, mul_pow, h_r] at h_sq
  exact h_sq

private lemma one_eq_dstOneMatrix_mul_diagonal_mul (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) =
      dstOneMatrix m * diagonal (fun _ ↦ (1 : ℝ)) * dstOneMatrix m := by
  rw [diagonal_one, Matrix.mul_one, dstOneMatrix_mul_self]

private lemma poissonTridiagEig_lt_four (m : ℕ) (k : Fin m) :
    poissonTridiagEig m k < 4 := by
  rw [poissonTridiagEig_eq_two_sub_two_cos]
  have hcos : -1 < Real.cos (((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)) := by
    have hgt : 0 < ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) := by positivity
    have hlt : ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hk : (k.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
      nlinarith [Real.pi_pos]
    have hinj := Real.strictAntiOn_cos ⟨hgt.le, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
    simpa only [Real.cos_pi] using hinj
  linarith

/-! ### 1. Symmetric and Periodic Fourth-Order Staggered Padé Operators -/

section StaggeredPade

/-- Symmetric tridiagonal fourth-order staggered Padé matrix `(1 / 24) * tridiag(1, 22, 1)` on
`Fin m`. -/
@[expose] noncomputable def staggeredPadeSymm (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 24 : ℝ) • Matrix.of fun i j ↦
    if i.1 = j.1 then 22
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

/-- Definitional unfolding of `Matrix.staggeredPadeSymm`. -/
theorem staggeredPadeSymm_def (m : ℕ) :
    staggeredPadeSymm m =
      (1 / 24 : ℝ) • Matrix.of fun i j : Fin m ↦
        if i.1 = j.1 then 22
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
        else 0 :=
  rfl

/-- Entry formula for `Matrix.staggeredPadeSymm`. -/
@[simp, grind =]
theorem staggeredPadeSymm_apply (m : ℕ) (i j : Fin m) :
    staggeredPadeSymm m i j =
      (1 / 24 : ℝ) *
        (if i.1 = j.1 then 22 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0) :=
  rfl

/-- Algebraic relation `staggeredPadeSymm m = (1 / 24) • (24 • 1 - poissonTridiag m)`. -/
theorem staggeredPadeSymm_eq_sub_poissonTridiag (m : ℕ) :
    staggeredPadeSymm m = (1 / 24 : ℝ) • ((24 : ℝ) • 1 - poissonTridiag m) := by
  ext i j
  by_cases h1 : i.1 = j.1
  · have hij : i = j := Fin.ext h1
    simp [hij]; norm_num
  · have hij : i ≠ j := fun h ↦ h1 (congrArg Fin.val h)
    by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 <;> simp [h1, hij, h2]

/-- `Matrix.staggeredPadeSymm m` is symmetric. -/
theorem isSymm_staggeredPadeSymm (m : ℕ) : (staggeredPadeSymm m).IsSymm := by
  rw [staggeredPadeSymm_eq_sub_poissonTridiag]
  exact ((isSymm_one.smul _).sub (isSymm_poissonTridiag m)).smul _

/-- Exact DST-I spectral diagonalization of `Matrix.staggeredPadeSymm m`. -/
theorem staggeredPadeSymm_eq_dstOneMatrix_mul_diagonal (m : ℕ) :
    staggeredPadeSymm m =
      dstOneMatrix m * diagonal (fun k ↦ 1 - poissonTridiagEig m k / 24) * dstOneMatrix m := by
  have h24 : (24 : ℝ) • (dstOneMatrix m * diagonal (fun _ ↦ (1 : ℝ)) * dstOneMatrix m) =
      dstOneMatrix m * diagonal ((24 : ℝ) • fun _ ↦ (1 : ℝ)) * dstOneMatrix m := by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  rw [staggeredPadeSymm_eq_sub_poissonTridiag, poissonTridiag_eq_dstOneMatrix_mul_diagonal,
    one_eq_dstOneMatrix_mul_diagonal_mul m, h24]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub,
    ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  refine congrArg (fun d ↦ dstOneMatrix m * diagonal d * dstOneMatrix m) (funext fun k ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Unconditional symmetric positive definiteness of `Matrix.staggeredPadeSymm m`. -/
theorem posDef_staggeredPadeSymm (m : ℕ) : (staggeredPadeSymm m).PosDef := by
  have hpos : ∀ k : Fin m, 0 < 1 - poissonTridiagEig m k / 24 := fun k ↦ by
    linarith [poissonTridiagEig_lt_four m k]
  rw [staggeredPadeSymm_eq_dstOneMatrix_mul_diagonal]
  have hQ_inj : Function.Injective (dstOneMatrix m).mulVec := fun x y hxy ↦ by
    have hmul := congrArg ((dstOneMatrix m).mulVec) hxy
    simpa only [mulVec_mulVec, dstOneMatrix_mul_self, one_mulVec] using hmul
  have hgram := (PosDef.diagonal hpos).conjTranspose_mul_mul_same hQ_inj
  simpa only [conjTranspose_eq_transpose_of_trivial, (isSymm_dstOneMatrix m).eq] using hgram

private lemma l2_opNorm_dstOne_conj {m : ℕ} (d : Fin m → ℝ) :
    ‖dstOneMatrix m * diagonal d * dstOneMatrix m‖ = ‖d‖ := by
  let Q := dstOneMatrix m
  have hQmem : Q ∈ unitaryGroup (Fin m) ℝ := by
    rw [mem_unitaryGroup_iff]
    change Q * Qᴴ = 1
    rw [conjTranspose_eq_transpose_of_trivial, (isSymm_dstOneMatrix m).eq, dstOneMatrix_mul_self]
  let U : unitaryGroup (Fin m) ℝ := ⟨Q, hQmem⟩
  change ‖(U : Matrix _ _ ℝ) * diagonal d * (U : Matrix _ _ ℝ)‖ = ‖d‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

private lemma staggeredPadeSymm_inv_eq (m : ℕ) :
    (staggeredPadeSymm m)⁻¹ =
      dstOneMatrix m * diagonal (fun k ↦ (1 - poissonTridiagEig m k / 24)⁻¹) * dstOneMatrix m := by
  have hne : ∀ k : Fin m, 1 - poissonTridiagEig m k / 24 ≠ 0 := fun k ↦ by
    linarith [poissonTridiagEig_lt_four m k]
  rw [staggeredPadeSymm_eq_dstOneMatrix_mul_diagonal]
  refine Matrix.inv_eq_right_inv ?_
  calc (dstOneMatrix m * diagonal (fun k ↦ 1 - poissonTridiagEig m k / 24) * dstOneMatrix m) *
        (dstOneMatrix m * diagonal (fun k ↦ (1 - poissonTridiagEig m k / 24)⁻¹) *
          dstOneMatrix m)
      = dstOneMatrix m * (diagonal (fun k ↦ 1 - poissonTridiagEig m k / 24) *
          ((dstOneMatrix m * dstOneMatrix m) *
            (diagonal (fun k ↦ (1 - poissonTridiagEig m k / 24)⁻¹) *
              dstOneMatrix m))) := by
          simp only [Matrix.mul_assoc]
    _ = dstOneMatrix m * (diagonal (fun k ↦ 1 - poissonTridiagEig m k / 24) *
          (diagonal (fun k ↦ (1 - poissonTridiagEig m k / 24)⁻¹) * dstOneMatrix m)) := by
          rw [dstOneMatrix_mul_self, Matrix.one_mul]
    _ = dstOneMatrix m * diagonal (fun _ ↦ (1 : ℝ)) * dstOneMatrix m := by
          rw [← Matrix.mul_assoc (diagonal _) (diagonal _) (dstOneMatrix m),
            diagonal_mul_diagonal, ← Matrix.mul_assoc (dstOneMatrix m) _ (dstOneMatrix m)]
          exact congrArg (fun d ↦ dstOneMatrix m * diagonal d * dstOneMatrix m)
            (funext fun k ↦ mul_inv_cancel₀ (hne k))
    _ = 1 := (one_eq_dstOneMatrix_mul_diagonal_mul m).symm

/-- Uniform inverse spectral norm bound `‖(staggeredPadeSymm m)⁻¹‖ ≤ 6 / 5` for every `m : ℕ`. -/
theorem l2_opNorm_staggeredPadeSymm_inv_le (m : ℕ) :
    ‖(staggeredPadeSymm m)⁻¹‖ ≤ 6 / 5 := by
  rw [staggeredPadeSymm_inv_eq, l2_opNorm_dstOne_conj]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k ↦ ?_
  have hlo : 5 / 6 ≤ 1 - poissonTridiagEig m k / 24 := by linarith [poissonTridiagEig_lt_four m k]
  have hpos : 0 < 1 - poissonTridiagEig m k / 24 := by linarith
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (inv_le_iff_one_le_mul₀ hpos).2 (by linarith)

/-- Strict Dirichlet inverse spectral norm bound `‖(staggeredPadeSymm m)⁻¹‖ < 6 / 5` for every
`[NeZero m]`. -/
theorem l2_opNorm_staggeredPadeSymm_inv_lt (m : ℕ) [NeZero m] :
    ‖(staggeredPadeSymm m)⁻¹‖ < 6 / 5 := by
  rw [staggeredPadeSymm_inv_eq, l2_opNorm_dstOne_conj]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  obtain ⟨k, hk⟩ := Finite.exists_max (fun j : Fin m ↦ ‖(1 - poissonTridiagEig m j / 24)⁻¹‖)
  have hle : ‖fun j : Fin m ↦ (1 - poissonTridiagEig m j / 24)⁻¹‖ ≤
      ‖(1 - poissonTridiagEig m k / 24)⁻¹‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ hk j
  have hlt : ‖(1 - poissonTridiagEig m k / 24)⁻¹‖ < (6 / 5 : ℝ) := by
    have hgt : (5 / 6 : ℝ) < 1 - poissonTridiagEig m k / 24 := by
      linarith [poissonTridiagEig_lt_four m k]
    have hpos : 0 < 1 - poissonTridiagEig m k / 24 := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_lt_iff_one_lt_mul₀ hpos]
    linarith
  exact hle.trans_lt hlt

/-- Periodic fourth-order staggered Padé operator `(1 / 24) • (24 • 1 - periodicLaplacian N)` on
`ZMod N`. -/
@[expose] noncomputable def periodicStaggeredPade (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  (1 / 24 : ℝ) • ((24 : ℝ) • 1 - periodicLaplacian N)

/-- Definitional unfolding of `Matrix.periodicStaggeredPade`. -/
theorem periodicStaggeredPade_def (N : ℕ) [NeZero N] :
    periodicStaggeredPade N = (1 / 24 : ℝ) • ((24 : ℝ) • 1 - periodicLaplacian N) :=
  rfl

/-- Symmetry of `Matrix.periodicStaggeredPade N`. -/
theorem isSymm_periodicStaggeredPade (N : ℕ) [NeZero N] :
    (periodicStaggeredPade N).IsSymm := by
  rw [periodicStaggeredPade_def]
  exact ((isSymm_one.smul _).sub (isSymm_periodicLaplacian N)).smul _

private lemma dotProduct_periodicLaplacian_le_four_mul (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct x (periodicLaplacian N *ᵥ x) ≤ 4 * dotProduct x x := by
  rw [dotProduct_periodicLaplacian_mulVec]
  have hpt : ∀ i : ZMod N, (x (i + 1) - x i) ^ 2 ≤ 2 * x (i + 1) ^ 2 + 2 * x i ^ 2 := fun i ↦ by
    nlinarith [sq_nonneg (x (i + 1) + x i)]
  have hshift : ∑ i : ZMod N, x (i + 1) ^ 2 = ∑ i : ZMod N, x i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i ↦ x i ^ 2)
  calc ∑ i : ZMod N, (x (i + 1) - x i) ^ 2
      ≤ ∑ i : ZMod N, (2 * x (i + 1) ^ 2 + 2 * x i ^ 2) := Finset.sum_le_sum fun i _ ↦ hpt i
    _ = 2 * (∑ i : ZMod N, x (i + 1) ^ 2) + 2 * (∑ i : ZMod N, x i ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * dotProduct x x := by
        rw [hshift]
        simp only [dotProduct, sq]
        ring

/-- Two-sided Rayleigh quotient coercivity for `Matrix.periodicStaggeredPade N`:
`(5 / 6) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (periodicStaggeredPade N *ᵥ x) ≤ x ⬝ᵥ x`. -/
theorem rayleigh_bounds_periodicStaggeredPade (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    (5 / 6 : ℝ) * dotProduct x x ≤ dotProduct x (periodicStaggeredPade N *ᵥ x) ∧
      dotProduct x (periodicStaggeredPade N *ᵥ x) ≤ dotProduct x x := by
  rw [periodicStaggeredPade_def, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hlo : 0 ≤ dotProduct x (periodicLaplacian N *ᵥ x) := by
    simpa only [star_trivial] using (posSemidef_periodicLaplacian N).dotProduct_mulVec_nonneg x
  have hhi := dotProduct_periodicLaplacian_le_four_mul N x
  exact ⟨by linarith, by linarith⟩

/-- Unconditional symmetric positive definiteness of `Matrix.periodicStaggeredPade N`. -/
theorem posDef_periodicStaggeredPade (N : ℕ) [NeZero N] :
    (periodicStaggeredPade N).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_periodicStaggeredPade N)) fun x hx ↦ ?_
  rw [star_trivial]
  have hxx : 0 < dotProduct x x := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx
  exact lt_of_lt_of_le (by linarith) (rayleigh_bounds_periodicStaggeredPade N x).1

private lemma l2_opNorm_inv_le_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ y : ι → ℝ, c * dotProduct y y ≤ dotProduct y (A *ᵥ y)) :
    ‖A⁻¹‖ ≤ 1 / c := by
  refine l2_opNorm_le_of_sum_sq_mulVec_le (by positivity) fun u ↦ ?_
  let y : ι → ℝ := A⁻¹ *ᵥ u
  have hAy : A *ᵥ y = u := by
    dsimp [y]
    rw [mulVec_mulVec, mul_nonsing_inv A hA.det_pos.ne'.isUnit, one_mulVec]
  have hdot_y : ∑ i : ι, (A⁻¹ *ᵥ u) i ^ 2 = dotProduct y y := by
    simp only [y, dotProduct, sq]
  have hdot_u : ∑ j : ι, u j ^ 2 = dotProduct u u := by simp only [dotProduct, sq]
  rw [hdot_y, hdot_u]
  by_cases hy0 : y = 0
  · rw [hy0, dotProduct_zero]
    have hu_nn : 0 ≤ dotProduct u u := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg u
    positivity
  · have hy_pos : 0 < dotProduct y y := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := y)).mpr hy0
    have h1 : c * dotProduct y y ≤ dotProduct y u := by
      simpa only [hAy] using hcoer y
    have hcs : (dotProduct y u) ^ 2 ≤ dotProduct y y * dotProduct u u := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y u
    have hsq : (c * dotProduct y y) ^ 2 ≤ dotProduct y y * dotProduct u u :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans hcs
    have h2 : c ^ 2 * dotProduct y y ≤ dotProduct u u := by
      nlinarith
    have hc2 : 0 < c ^ 2 := by positivity
    rw [one_div, inv_pow]
    refine le_of_mul_le_mul_left ?_ hc2
    calc c ^ 2 * dotProduct y y ≤ dotProduct u u := h2
      _ = c ^ 2 * ((c ^ 2)⁻¹ * dotProduct u u) := by
          rw [mul_inv_cancel_left₀ hc2.ne']

/-- Uniform inverse spectral norm bound `‖(periodicStaggeredPade N)⁻¹‖ ≤ 6 / 5` for every
`[NeZero N]`. -/
theorem l2_opNorm_periodicStaggeredPade_inv_le (N : ℕ) [NeZero N] :
    ‖(periodicStaggeredPade N)⁻¹‖ ≤ 6 / 5 := by
  have h := l2_opNorm_inv_le_of_coercive (posDef_periodicStaggeredPade N)
    (by norm_num : (0 : ℝ) < 5 / 6) fun y ↦ (rayleigh_bounds_periodicStaggeredPade N y).1
  norm_num at h
  exact h

end StaggeredPade

/-! ### 2. Staggered Differences, Kronecker `ℓ²` Norms, and Block-Curl Operator Norm -/

section StaggeredDiffAndCurl

/-- Rectangular `(m - 1) × m` staggered forward finite-difference matrix `D₁` with row `i`
mapping `u ↦ (u_{i+1} - u_i) / h`. -/
@[expose] noncomputable def staggeredForwardDiff (m : ℕ) (h : ℝ) : Matrix (Fin (m - 1)) (Fin m) ℝ :=
  (1 / h) • Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then 1 else if j.1 = i.1 then -1 else 0

/-- Definitional unfolding of `Matrix.staggeredForwardDiff`. -/
theorem staggeredForwardDiff_def (m : ℕ) (h : ℝ) :
    staggeredForwardDiff m h =
      (1 / h) • Matrix.of fun i : Fin (m - 1) ↦ fun j : Fin m ↦
        if j.1 = i.1 + 1 then (1 : ℝ) else if j.1 = i.1 then -1 else 0 :=
  rfl

/-- Entry formula for `Matrix.staggeredForwardDiff`. -/
@[simp, grind =]
theorem staggeredForwardDiff_apply (m : ℕ) (h : ℝ) (i : Fin (m - 1)) (j : Fin m) :
    staggeredForwardDiff m h i j =
      (1 / h) * (if j.1 = i.1 + 1 then 1 else if j.1 = i.1 then -1 else 0) :=
  rfl

/-- Matrix-vector action of `Matrix.staggeredForwardDiff`. -/
theorem staggeredForwardDiff_mulVec (m : ℕ) (h : ℝ) (u : Fin m → ℝ) (i : Fin (m - 1)) :
    (staggeredForwardDiff m h *ᵥ u) i =
      (1 / h) * (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩) := by
  let j0 : Fin m := ⟨i.1, by omega⟩
  let j1 : Fin m := ⟨i.1 + 1, by omega⟩
  have hneq : j1 ≠ j0 := fun heq ↦ by
    have := congrArg Fin.val heq; simp only [j1, j0] at this; omega
  have hpt : ∀ j : Fin m,
      staggeredForwardDiff m h i j * u j =
        (if j = j1 then (1 / h) * u j else 0) - (if j = j0 then (1 / h) * u j else 0) := by
    intro j
    rw [staggeredForwardDiff_apply]
    by_cases h1 : j.1 = i.1 + 1
    · have hj1 : j = j1 := Fin.ext h1
      rw [hj1]; simp [j1, hneq]
    · by_cases h0 : j.1 = i.1
      · have hj0 : j = j0 := Fin.ext h0
        rw [hj0]; simp [j0, hneq.symm]
      · have hj1 : j ≠ j1 := fun heq ↦ h1 (congrArg Fin.val heq)
        have hj0 : j ≠ j0 := fun heq ↦ h0 (congrArg Fin.val heq)
        simp [h1, h0, hj0, hj1]
  simp only [mulVec, dotProduct, hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  dsimp [j0, j1]
  ring

/-- Uniform `ℓ²` operator-norm bound for `Matrix.staggeredForwardDiff`: `‖D₁‖ ≤ 2 / |h|`. -/
theorem l2_opNorm_staggeredForwardDiff_le (m : ℕ) (h : ℝ) :
    ‖staggeredForwardDiff m h‖ ≤ 2 / |h| := by
  refine l2_opNorm_le_of_sum_sq_mulVec_le (div_nonneg (by norm_num) (abs_nonneg h)) fun u ↦ ?_
  have hpt : ∀ i : Fin (m - 1),
      (staggeredForwardDiff m h *ᵥ u) i ^ 2 ≤
        (1 / h ^ 2) * (2 * u ⟨i.1 + 1, by omega⟩ ^ 2 + 2 * u ⟨i.1, by omega⟩ ^ 2) := fun i ↦ by
    rw [staggeredForwardDiff_mulVec, mul_pow, one_div, inv_pow, ← one_div]
    have h2 : (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩) ^ 2 ≤
        2 * u ⟨i.1 + 1, by omega⟩ ^ 2 + 2 * u ⟨i.1, by omega⟩ ^ 2 := by
      nlinarith [sq_nonneg (u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  let e1 : Fin (m - 1) ↪ Fin m :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; simp at this; omega)⟩
  let e0 : Fin (m - 1) ↪ Fin m :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; simp at this; omega)⟩
  have hs1 : ∑ i : Fin (m - 1), u (e1 i) ^ 2 ≤ ∑ j : Fin m, u j ^ 2 := by
    rw [← Finset.sum_map Finset.univ e1 (fun j ↦ u j ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j ↦ sq_nonneg (u j))
  have hs0 : ∑ i : Fin (m - 1), u (e0 i) ^ 2 ≤ ∑ j : Fin m, u j ^ 2 := by
    rw [← Finset.sum_map Finset.univ e0 (fun j ↦ u j ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j ↦ sq_nonneg (u j))
  calc ∑ i : Fin (m - 1), (staggeredForwardDiff m h *ᵥ u) i ^ 2
      ≤ ∑ i : Fin (m - 1),
          (1 / h ^ 2) * (2 * u (e1 i) ^ 2 + 2 * u (e0 i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (1 / h ^ 2) * (2 * ∑ i : Fin (m - 1), u (e1 i) ^ 2 +
          2 * ∑ i : Fin (m - 1), u (e0 i) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / h ^ 2) * (4 * ∑ j : Fin m, u j ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 / |h|) ^ 2 * ∑ j : Fin m, u j ^ 2 := by
        rw [div_pow, sq_abs]; ring

/-- Rectangular Kronecker `ℓ²` operator norm bound: `‖A ⊗ₖ (1 : Matrix n n ℝ)‖ ≤ ‖A‖`. -/
theorem l2_opNorm_kronecker_one_le {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype n] [DecidableEq n] (A : Matrix m₁ m₂ ℝ) :
    ‖A ⊗ₖ (1 : Matrix n n ℝ)‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_sum_sq_mulVec_le (norm_nonneg A) fun u ↦ ?_
  have hmul : ∀ i : m₁, ∀ j : n,
      ((A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ u) (i, j) = (A *ᵥ fun k ↦ u (k, j)) i := fun i j ↦ by
    simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [Fintype.sum_prod_type_right]
  calc ∑ j : n, ∑ i : m₁, ((A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ u) (i, j) ^ 2
      = ∑ j : n, ∑ i : m₁, (A *ᵥ fun k ↦ u (k, j)) i ^ 2 := by
          simp_rw [hmul]
    _ ≤ ∑ j : n, ‖A‖ ^ 2 * ∑ k : m₂, u (k, j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ sum_sq_mulVec_le_l2_opNorm A (fun k ↦ u (k, j))
    _ = ‖A‖ ^ 2 * ∑ p : m₂ × n, u p ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type_right]

/-- Rectangular Kronecker `ℓ²` operator norm bound: `‖(1 : Matrix m m ℝ) ⊗ₖ B‖ ≤ ‖B‖`. -/
theorem l2_opNorm_one_kronecker_le {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [Fintype n₂] [DecidableEq n₂] (B : Matrix n₁ n₂ ℝ) :
    ‖(1 : Matrix m m ℝ) ⊗ₖ B‖ ≤ ‖B‖ := by
  refine l2_opNorm_le_of_sum_sq_mulVec_le (norm_nonneg B) fun u ↦ ?_
  have hmul : ∀ i : m, ∀ j : n₁,
      (((1 : Matrix m m ℝ) ⊗ₖ B) *ᵥ u) (i, j) = (B *ᵥ fun r ↦ u (i, r)) j := fun i j ↦ by
    simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type_right,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [Fintype.sum_prod_type]
  calc ∑ i : m, ∑ j : n₁, (((1 : Matrix m m ℝ) ⊗ₖ B) *ᵥ u) (i, j) ^ 2
      = ∑ i : m, ∑ j : n₁, (B *ᵥ fun r ↦ u (i, r)) j ^ 2 := by
          simp_rw [hmul]
    _ ≤ ∑ i : m, ‖B‖ ^ 2 * ∑ r : n₂, u (i, r) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ sum_sq_mulVec_le_l2_opNorm B (fun r ↦ u (i, r))
    _ = ‖B‖ ^ 2 * ∑ p : m × n₂, u p ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]

/-- Three-component discrete block curl matrix `[[0, -Z, Y], [Z, 0, -X], [-Y, X, 0]]` on
`Fin 3 × ι`. -/
@[expose] def blockCurlMatrix {ι : Type*} (X Y Z : Matrix ι ι ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  Matrix.of fun ai bj ↦
    if ai.1 = 0 ∧ bj.1 = 1 then -Z ai.2 bj.2
    else if ai.1 = 0 ∧ bj.1 = 2 then Y ai.2 bj.2
    else if ai.1 = 1 ∧ bj.1 = 0 then Z ai.2 bj.2
    else if ai.1 = 1 ∧ bj.1 = 2 then -X ai.2 bj.2
    else if ai.1 = 2 ∧ bj.1 = 0 then -Y ai.2 bj.2
    else if ai.1 = 2 ∧ bj.1 = 1 then X ai.2 bj.2
    else 0

/-- Definitional unfolding of `Matrix.blockCurlMatrix`. -/
theorem blockCurlMatrix_def {ι : Type*} (X Y Z : Matrix ι ι ℝ) :
    blockCurlMatrix X Y Z =
      Matrix.of fun ai bj : Fin 3 × ι ↦
        if ai.1 = 0 ∧ bj.1 = 1 then -Z ai.2 bj.2
        else if ai.1 = 0 ∧ bj.1 = 2 then Y ai.2 bj.2
        else if ai.1 = 1 ∧ bj.1 = 0 then Z ai.2 bj.2
        else if ai.1 = 1 ∧ bj.1 = 2 then -X ai.2 bj.2
        else if ai.1 = 2 ∧ bj.1 = 0 then -Y ai.2 bj.2
        else if ai.1 = 2 ∧ bj.1 = 1 then X ai.2 bj.2
        else 0 :=
  rfl

/-- Entry formula for `Matrix.blockCurlMatrix`. -/
@[simp, grind =]
theorem blockCurlMatrix_apply {ι : Type*} (X Y Z : Matrix ι ι ℝ) (ai bj : Fin 3 × ι) :
    blockCurlMatrix X Y Z ai bj =
      if ai.1 = 0 ∧ bj.1 = 1 then -Z ai.2 bj.2
      else if ai.1 = 0 ∧ bj.1 = 2 then Y ai.2 bj.2
      else if ai.1 = 1 ∧ bj.1 = 0 then Z ai.2 bj.2
      else if ai.1 = 1 ∧ bj.1 = 2 then -X ai.2 bj.2
      else if ai.1 = 2 ∧ bj.1 = 0 then -Y ai.2 bj.2
      else if ai.1 = 2 ∧ bj.1 = 1 then X ai.2 bj.2
      else 0 :=
  rfl

/-- Componentwise action of `Matrix.blockCurlMatrix`. -/
theorem blockCurlMatrix_mulVec {ι : Type*} [Fintype ι] (X Y Z : Matrix ι ι ℝ)
    (u : Fin 3 × ι → ℝ) (i : ι) :
    (blockCurlMatrix X Y Z *ᵥ u) (0, i) = (Y *ᵥ (fun j ↦ u (2, j)) - Z *ᵥ (fun j ↦ u (1, j))) i ∧
      (blockCurlMatrix X Y Z *ᵥ u) (1, i) =
        (Z *ᵥ (fun j ↦ u (0, j)) - X *ᵥ (fun j ↦ u (2, j))) i ∧
      (blockCurlMatrix X Y Z *ᵥ u) (2, i) =
        (X *ᵥ (fun j ↦ u (1, j)) - Y *ᵥ (fun j ↦ u (0, j))) i := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      blockCurlMatrix_apply, Pi.sub_apply]
    simp [sub_eq_add_neg, add_comm]

private lemma dotProduct_transpose_mulVec_comm {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (hAB : A * Bᵀ = Bᵀ * A) (u v : ι → ℝ) :
    dotProduct (Aᵀ *ᵥ u) (Bᵀ *ᵥ v) = dotProduct (B *ᵥ u) (A *ᵥ v) := by
  calc dotProduct (Aᵀ *ᵥ u) (Bᵀ *ᵥ v)
      = dotProduct (u ᵥ* A) (Bᵀ *ᵥ v) := by rw [← vecMul_transpose, transpose_transpose]
    _ = dotProduct u (A *ᵥ (Bᵀ *ᵥ v)) := by rw [← dotProduct_mulVec]
    _ = dotProduct u ((Bᵀ * A) *ᵥ v) := by rw [mulVec_mulVec, hAB]
    _ = dotProduct u (Bᵀ *ᵥ (A *ᵥ v)) := by rw [← mulVec_mulVec]
    _ = dotProduct (u ᵥ* Bᵀ) (A *ᵥ v) := by rw [dotProduct_mulVec]
    _ = dotProduct (B *ᵥ u) (A *ᵥ v) := by rw [vecMul_transpose]

/-- **Discrete block-curl–divergence Lagrange identity**: whenever `X * Yᵀ = Yᵀ * X`,
`Y * Zᵀ = Zᵀ * Y`, and `Z * Xᵀ = Xᵀ * Z`, writing `u_a j = u (a, j)` and
`div = Xᵀ *ᵥ u₀ + Yᵀ *ᵥ u₁ + Zᵀ *ᵥ u₂`, the squared norm `‖curl u‖₂² + ‖div‖₂²` decomposes as
`(‖Xᵀ u₀‖₂² + ‖X u₁‖₂² + ‖X u₂‖₂²) + (‖Y u₀‖₂² + ‖Yᵀ u₁‖₂² + ‖Y u₂‖₂²) +`
`(‖Z u₀‖₂² + ‖Z u₁‖₂² + ‖Zᵀ u₂‖₂²)`. -/
theorem dotProduct_blockCurlMatrix_add_div_eq {ι : Type*} [Fintype ι]
    {X Y Z : Matrix ι ι ℝ} (hXY : X * Yᵀ = Yᵀ * X) (hYZ : Y * Zᵀ = Zᵀ * Y)
    (hZX : Z * Xᵀ = Xᵀ * Z) (u : Fin 3 × ι → ℝ) :
    let u0 : ι → ℝ := fun i ↦ u (0, i)
    let u1 : ι → ℝ := fun i ↦ u (1, i)
    let u2 : ι → ℝ := fun i ↦ u (2, i)
    let d : ι → ℝ := Xᵀ *ᵥ u0 + Yᵀ *ᵥ u1 + Zᵀ *ᵥ u2
    dotProduct (blockCurlMatrix X Y Z *ᵥ u) (blockCurlMatrix X Y Z *ᵥ u) + dotProduct d d =
      (dotProduct (Xᵀ *ᵥ u0) (Xᵀ *ᵥ u0) + dotProduct (X *ᵥ u1) (X *ᵥ u1) +
        dotProduct (X *ᵥ u2) (X *ᵥ u2)) +
      (dotProduct (Y *ᵥ u0) (Y *ᵥ u0) + dotProduct (Yᵀ *ᵥ u1) (Yᵀ *ᵥ u1) +
        dotProduct (Y *ᵥ u2) (Y *ᵥ u2)) +
      (dotProduct (Z *ᵥ u0) (Z *ᵥ u0) + dotProduct (Z *ᵥ u1) (Z *ᵥ u1) +
        dotProduct (Zᵀ *ᵥ u2) (Zᵀ *ᵥ u2)) := by
  intro u0 u1 u2 d
  have hc0 : (fun i ↦ (blockCurlMatrix X Y Z *ᵥ u) (0, i)) = Y *ᵥ u2 - Z *ᵥ u1 :=
    funext fun i ↦ (blockCurlMatrix_mulVec X Y Z u i).1
  have hc1 : (fun i ↦ (blockCurlMatrix X Y Z *ᵥ u) (1, i)) = Z *ᵥ u0 - X *ᵥ u2 :=
    funext fun i ↦ (blockCurlMatrix_mulVec X Y Z u i).2.1
  have hc2 : (fun i ↦ (blockCurlMatrix X Y Z *ᵥ u) (2, i)) = X *ᵥ u1 - Y *ᵥ u0 :=
    funext fun i ↦ (blockCurlMatrix_mulVec X Y Z u i).2.2
  have hcurl : dotProduct (blockCurlMatrix X Y Z *ᵥ u) (blockCurlMatrix X Y Z *ᵥ u) =
      dotProduct (Y *ᵥ u2 - Z *ᵥ u1) (Y *ᵥ u2 - Z *ᵥ u1) +
        dotProduct (Z *ᵥ u0 - X *ᵥ u2) (Z *ᵥ u0 - X *ᵥ u2) +
        dotProduct (X *ᵥ u1 - Y *ᵥ u0) (X *ᵥ u1 - Y *ᵥ u0) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    rw [← hc0, ← hc1, ← hc2]
  have hcross1 := (dotProduct_transpose_mulVec_comm X Y hXY u0 u1).trans (dotProduct_comm _ _)
  have hcross2 := (dotProduct_transpose_mulVec_comm Y Z hYZ u1 u2).trans (dotProduct_comm _ _)
  have hcross3 := (dotProduct_transpose_mulVec_comm Z X hZX u2 u0).trans (dotProduct_comm _ _)
  have hdot_sub : ∀ a b : ι → ℝ, dotProduct (a - b) (a - b) =
      dotProduct a a + dotProduct b b - 2 * dotProduct a b := fun a b ↦ by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm a b]; ring
  have hdot_add3 : ∀ a b c : ι → ℝ, dotProduct (a + b + c) (a + b + c) =
      dotProduct a a + dotProduct b b + dotProduct c c +
        2 * dotProduct a b + 2 * dotProduct b c + 2 * dotProduct c a := fun a b c ↦ by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm a b, dotProduct_comm a c,
      dotProduct_comm b c]
    ring
  rw [hcurl, hdot_sub, hdot_sub, hdot_sub]
  dsimp only [d]
  rw [hdot_add3, hcross1, hcross2, hcross3]
  ring

/-- Universal block-curl spectral norm bound: under `X * Yᵀ = Yᵀ * X`, `Y * Zᵀ = Zᵀ * Y`,
and `Z * Xᵀ = Xᵀ * Z`, `‖blockCurlMatrix X Y Z‖ ≤ √(‖X‖² + ‖Y‖² + ‖Z‖²)`. -/
theorem l2_opNorm_blockCurlMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℝ} (hXY : X * Yᵀ = Yᵀ * X) (hYZ : Y * Zᵀ = Zᵀ * Y)
    (hZX : Z * Xᵀ = Xᵀ * Z) :
    ‖blockCurlMatrix X Y Z‖ ≤ Real.sqrt (‖X‖ ^ 2 + ‖Y‖ ^ 2 + ‖Z‖ ^ 2) := by
  refine l2_opNorm_le_of_sum_sq_mulVec_le (Real.sqrt_nonneg _) fun u ↦ ?_
  rw [Real.sq_sqrt (by positivity)]
  let u0 : ι → ℝ := fun i ↦ u (0, i)
  let u1 : ι → ℝ := fun i ↦ u (1, i)
  let u2 : ι → ℝ := fun i ↦ u (2, i)
  let d : ι → ℝ := Xᵀ *ᵥ u0 + Yᵀ *ᵥ u1 + Zᵀ *ᵥ u2
  have hlag := dotProduct_blockCurlMatrix_add_div_eq hXY hYZ hZX u
  have hd_nn : 0 ≤ dotProduct d d := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg d
  have hdot_eq_sum : ∀ v : ι → ℝ, dotProduct v v = ∑ i : ι, v i ^ 2 := fun v ↦ by
    simp only [dotProduct, sq]
  have hXT : ‖Xᵀ‖ = ‖X‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose X
  have hYT : ‖Yᵀ‖ = ‖Y‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose Y
  have hZT : ‖Zᵀ‖ = ‖Z‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose Z
  have hb : ∀ (M : Matrix ι ι ℝ) (v : ι → ℝ), dotProduct (M *ᵥ v) (M *ᵥ v) ≤
      ‖M‖ ^ 2 * dotProduct v v := fun M v ↦ by
    rw [hdot_eq_sum, hdot_eq_sum]; exact sum_sq_mulVec_le_l2_opNorm M v
  have hX_sum : dotProduct (Xᵀ *ᵥ u0) (Xᵀ *ᵥ u0) + dotProduct (X *ᵥ u1) (X *ᵥ u1) +
      dotProduct (X *ᵥ u2) (X *ᵥ u2) ≤
      ‖X‖ ^ 2 * (dotProduct u0 u0 + dotProduct u1 u1 + dotProduct u2 u2) := by
    have h0 := hb Xᵀ u0; rw [hXT] at h0
    linarith [h0, hb X u1, hb X u2]
  have hY_sum : dotProduct (Y *ᵥ u0) (Y *ᵥ u0) + dotProduct (Yᵀ *ᵥ u1) (Yᵀ *ᵥ u1) +
      dotProduct (Y *ᵥ u2) (Y *ᵥ u2) ≤
      ‖Y‖ ^ 2 * (dotProduct u0 u0 + dotProduct u1 u1 + dotProduct u2 u2) := by
    have h1 := hb Yᵀ u1; rw [hYT] at h1
    linarith [hb Y u0, h1, hb Y u2]
  have hZ_sum : dotProduct (Z *ᵥ u0) (Z *ᵥ u0) + dotProduct (Z *ᵥ u1) (Z *ᵥ u1) +
      dotProduct (Zᵀ *ᵥ u2) (Zᵀ *ᵥ u2) ≤
      ‖Z‖ ^ 2 * (dotProduct u0 u0 + dotProduct u1 u1 + dotProduct u2 u2) := by
    have h2 := hb Zᵀ u2; rw [hZT] at h2
    linarith [hb Z u0, hb Z u1, h2]
  have hu_split : dotProduct u0 u0 + dotProduct u1 u1 + dotProduct u2 u2 =
      ∑ p : Fin 3 × ι, u p ^ 2 := by
    simp only [dotProduct, sq, Fintype.sum_prod_type, Fin.sum_univ_three]
    rfl
  have hcurl_sum : ∑ p : Fin 3 × ι, (blockCurlMatrix X Y Z *ᵥ u) p ^ 2 =
      dotProduct (blockCurlMatrix X Y Z *ᵥ u) (blockCurlMatrix X Y Z *ᵥ u) := by
    simp only [dotProduct, sq]
  rw [hcurl_sum, ← hu_split]
  linarith

/-- Block-curl spectral norm bound for tensor-product directional operators
`X = A ⊗ₖ 1 ⊗ₖ 1`, `Y = 1 ⊗ₖ B ⊗ₖ 1`, `Z = 1 ⊗ₖ 1 ⊗ₖ C`:
`‖blockCurlMatrix X Y Z‖ ≤ √(‖A‖² + ‖B‖² + ‖C‖²)`. -/
theorem l2_opNorm_blockCurlMatrix_kronecker_le {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (C : Matrix p p ℝ) :
    ‖blockCurlMatrix
      (A ⊗ₖ (1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix p p ℝ))
      ((1 : Matrix m m ℝ) ⊗ₖ B ⊗ₖ (1 : Matrix p p ℝ))
      ((1 : Matrix m m ℝ) ⊗ₖ (1 : Matrix n n ℝ) ⊗ₖ C)‖ ≤
      Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) := by
  let X := A ⊗ₖ (1 : Matrix n n ℝ) ⊗ₖ (1 : Matrix p p ℝ)
  let Y := (1 : Matrix m m ℝ) ⊗ₖ B ⊗ₖ (1 : Matrix p p ℝ)
  let Z := (1 : Matrix m m ℝ) ⊗ₖ (1 : Matrix n n ℝ) ⊗ₖ C
  have hXY : X * Yᵀ = Yᵀ * X := by
    dsimp [X, Y]
    simp only [transpose_kronecker, transpose_one, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hYZ : Y * Zᵀ = Zᵀ * Y := by
    dsimp [Y, Z]
    simp only [transpose_kronecker, transpose_one, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hZX : Z * Xᵀ = Xᵀ * Z := by
    dsimp [Z, X]
    simp only [transpose_kronecker, transpose_one, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hX : ‖X‖ ≤ ‖A‖ :=
    (l2_opNorm_kronecker_one_le (n := p) _).trans (l2_opNorm_kronecker_one_le (n := n) A)
  have hY : ‖Y‖ ≤ ‖B‖ :=
    (l2_opNorm_kronecker_one_le (n := p) _).trans (l2_opNorm_one_kronecker_le (m := m) B)
  have hZ : ‖Z‖ ≤ ‖C‖ := by
    dsimp [Z]; rw [one_kronecker_one]; exact l2_opNorm_one_kronecker_le (m := m × n) C
  refine (l2_opNorm_blockCurlMatrix_le hXY hYZ hZX).trans (Real.sqrt_le_sqrt ?_)
  have hsq : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := fun u v hu huv ↦
    pow_le_pow_left₀ hu huv 2
  exact add_le_add (add_le_add (hsq _ _ (norm_nonneg _) hX) (hsq _ _ (norm_nonneg _) hY))
    (hsq _ _ (norm_nonneg _) hZ)

end StaggeredDiffAndCurl

/-! ### 3. Sharpness and Counterexample Witnesses -/

section Witnesses

/-- Sharpness witness for `Matrix.periodicStaggeredPade 2`: at `N = 2`, the Nyquist mode attains
eigenvalue `5 / 6`, so `‖(periodicStaggeredPade 2)⁻¹‖ = 6 / 5`. -/
theorem l2_opNorm_periodicStaggeredPade_inv_two :
    ‖(periodicStaggeredPade 2)⁻¹‖ = 6 / 5 := by
  refine le_antisymm (l2_opNorm_periodicStaggeredPade_inv_le 2) ?_
  let A := periodicStaggeredPade 2
  have hpd := posDef_periodicStaggeredPade 2
  let w : ZMod 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hLw : periodicLaplacian 2 *ᵥ w = (4 : ℝ) • w := by
    ext i
    rw [periodicLaplacian_mulVec, Pi.smul_apply, smul_eq_mul]
    have h01 : (0 : ZMod 2) + 1 = 1 ∧ (0 : ZMod 2) - 1 = 1 ∧
        (1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 2) - 1 = 0 ∧ (1 : ZMod 2) ≠ 0 := by decide
    fin_cases i
    · change 2 * w 0 - w (0 + 1) - w (0 - 1) = 4 * w 0
      simp only [w, ite_true, h01.1, h01.2.1, h01.2.2.2.2, ite_false]; ring
    · change 2 * w 1 - w (1 + 1) - w (1 - 1) = 4 * w 1
      simp only [w, h01.2.2.2.2, ite_false, h01.2.2.1, h01.2.2.2.1, ite_true]; ring
  have hAw : A *ᵥ w = (5 / 6 : ℝ) • w := by
    dsimp [A]
    rw [periodicStaggeredPade_def, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hLw]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hAinv_w : A⁻¹ *ᵥ w = (6 / 5 : ℝ) • w := by
    have h1 : A⁻¹ *ᵥ (A *ᵥ w) = w := by
      rw [mulVec_mulVec, nonsing_inv_mul A hpd.det_pos.ne'.isUnit, one_mulVec]
    rw [hAw, mulVec_smul] at h1
    ext i
    have hi := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hw_sq : ∑ i : ZMod 2, w i ^ 2 = 2 := by
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num [w]
  have hsq_le : ∑ i : ZMod 2, (A⁻¹ *ᵥ w) i ^ 2 ≤ ‖A⁻¹‖ ^ 2 * ∑ j : ZMod 2, w j ^ 2 :=
    sum_sq_mulVec_le_l2_opNorm A⁻¹ w
  have hlhs : ∑ i : ZMod 2, (A⁻¹ *ᵥ w) i ^ 2 = (6 / 5) ^ 2 * 2 := by
    simp only [hAinv_w, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hw_sq]
  rw [hlhs, hw_sq] at hsq_le
  have hsq : (6 / 5 : ℝ) ^ 2 ≤ ‖A⁻¹‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq

/-- Strict Dirichlet Padé bound witness: on `Fin 2`, `‖(staggeredPadeSymm 2)⁻¹‖ < 6 / 5`. -/
theorem l2_opNorm_staggeredPadeSymm_inv_two_lt : ‖(staggeredPadeSymm 2)⁻¹‖ < 6 / 5 :=
  l2_opNorm_staggeredPadeSymm_inv_lt 2

private lemma l2_opNorm_eq_one_of_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hAA : Aᴴ * A = 1) : ‖A‖ = 1 := by
  have hone : ‖(1 : Matrix n n ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ norm_one.le) (by simp)
  have hsq : ‖A‖ ^ 2 = 1 := by
    rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, hAA, hone]
  nlinarith [norm_nonneg A]

/-- Sharpness counterexample showing the commutation hypothesis in `l2_opNorm_blockCurlMatrix_le`
is essential: for three `2 × 2` matrices of operator norm `1`,
`‖blockCurlMatrix X Y Z‖ > √(‖X‖² + ‖Y‖² + ‖Z‖²)`. -/
theorem not_l2_opNorm_blockCurlMatrix_le_of_noncomm :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let Z : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    ‖X‖ = 1 ∧ ‖Y‖ = 1 ∧ ‖Z‖ = 1 ∧
      Real.sqrt (‖X‖ ^ 2 + ‖Y‖ ^ 2 + ‖Z‖ ^ 2) < ‖blockCurlMatrix X Y Z‖ := by
  intro X Y Z
  have hX_norm : ‖X‖ = 1 := by
    have hX_diag : X = diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    rw [hX_diag, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      fin_cases i <;> norm_num) ?_
    simpa using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) 0
  have hY_norm : ‖Y‖ = 1 := l2_opNorm_eq_one_of_conjTranspose_mul_self (by
    ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [Y]))
  have hZ_norm : ‖Z‖ = 1 := l2_opNorm_eq_one_of_conjTranspose_mul_self (by
    ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [Z]))
  refine ⟨hX_norm, hY_norm, hZ_norm, ?_⟩
  rw [hX_norm, hY_norm, hZ_norm]
  let u : Fin 3 × Fin 2 → ℝ := fun p ↦
    if p = (0, 0) then -1
    else if p = (0, 1) then -1
    else if p = (1, 0) then 1
    else if p = (2, 0) then -1
    else 0
  have hu_norm_sq : ‖WithLp.toLp 2 u‖ ^ 2 = 4 := by
    rw [real_l2_norm_sq_toLp, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [u]
    norm_num
  have hCu_norm_sq : ‖WithLp.toLp 2 (blockCurlMatrix X Y Z *ᵥ u)‖ ^ 2 = 14 := by
    have hmul := blockCurlMatrix_mulVec X Y Z u
    rw [real_l2_norm_sq_toLp, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    rw [(hmul 0).1, (hmul 1).1, (hmul 0).2.1, (hmul 1).2.1, (hmul 0).2.2, (hmul 1).2.2]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, X, Y, Z, u]
    norm_num
  have hle : ‖WithLp.toLp 2 (blockCurlMatrix X Y Z *ᵥ u)‖ ≤
      ‖blockCurlMatrix X Y Z‖ * ‖WithLp.toLp 2 u‖ :=
    (blockCurlMatrix X Y Z).l2_opNorm_mulVec (WithLp.toLp 2 u)
  have hsq : 14 ≤ ‖blockCurlMatrix X Y Z‖ ^ 2 * 4 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hCu_norm_sq, mul_pow, hu_norm_sq] at h2
    exact h2
  have hnorm_sq : (Real.sqrt (1 ^ 2 + 1 ^ 2 + 1 ^ 2)) ^ 2 < ‖blockCurlMatrix X Y Z‖ ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    linarith
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp hnorm_sq

end Witnesses

end Matrix
