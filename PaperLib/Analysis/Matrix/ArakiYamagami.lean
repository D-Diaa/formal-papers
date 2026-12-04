module

public import PaperLib.Analysis.Matrix.SpectralFunction
public import TauCeti.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Araki–Yamagami Hilbert–Schmidt Perturbation, Square-Root Trace Monotonicity, and Trace AM–GM

For finite matrices over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), this module establishes:

1. **Hermitian Araki–Yamagami inequality**: `‖cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B‖ ≤ ‖A - B‖`
   in the Frobenius (Hilbert–Schmidt) norm for Hermitian matrices `A, B`.
2. **Rectangular Araki–Yamagami inequality**:
   `‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ^ 2 ≤ 2 * ‖X - Y‖ ^ 2` and
   `‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ≤ √2 * ‖X - Y‖` via the Jordan–Wielandt
   Hermitian block dilation.
3. **Two-fiber Stiefel increment bound**: for positive semidefinite `P, Q` and coisometries
   `W * Wᴴ = 1`, `V * Vᴴ = 1`, `‖Wᴴ * P * W - Vᴴ * Q * V‖ ^ 2 ≤ 2 * ‖P * W - Q * V‖ ^ 2`.
4. **Positive-semidefinite square-root trace monotonicity and nuclear norm bridge**:
   `A ≤ B → RCLike.re (cfc Real.sqrt A).trace ≤ RCLike.re (cfc Real.sqrt B).trace` (and real
   specialization), together with
   `RCLike.re (cfc Real.sqrt (Xᴴ * X)).trace = nuclear 𝕜 _ _ (toEuclideanLin X)`.
5. **Weighted trace AM–GM inequality and variational infimum**: for complex positive semidefinite
   `C, D` and positive definite `Z`,
   `2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace ≤
     Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace`,
   with equality upon taking the infimum over all `Z > 0`.
6. **Concrete `Fin 2` witnesses** on non-diagonal, non-commuting matrices.

## Main declarations

- `Matrix.PosSemidef.cfc_sqrt_eq_cfcSqrt`, `Matrix.PosSemidef.cfc_sqrt_sq_self`:
  interoperability between `cfc Real.sqrt` and `CFC.sqrt` on the positive semidefinite cone.
- `Matrix.IsHermitian.frobeniusNorm_cfc_abs_sub_le`: Hermitian Araki–Yamagami Frobenius bound.
- `Matrix.sq_frobeniusNorm_cfc_sqrt_sub_le`, `Matrix.frobeniusNorm_cfc_sqrt_sub_le`:
  rectangular Araki–Yamagami squared and linear Frobenius bounds.
- `Matrix.PosSemidef.sq_frobeniusNorm_mul_sub_mul_le`: two-fiber Stiefel increment bound.
- `Matrix.PosSemidef.re_trace_cfc_sqrt_mono`, `Matrix.PosSemidef.trace_cfc_sqrt_mono`,
  `Matrix.re_trace_cfc_sqrt_conjTranspose_mul_eq`: square-root trace monotonicity and nuclear norm
  identity.
- `Matrix.PosSemidef.two_mul_re_trace_cfc_sqrt_le_re_trace_add`,
  `Matrix.PosSemidef.re_trace_cfc_sqrt_eq_sInf`: weighted trace AM–GM inequality and variational
  infimum representation.
- `Matrix.exists_hermitian_arakiYamagami_witness_finTwo`,
  `Matrix.exists_rect_arakiYamagami_witness_finTwo`,
  `Matrix.exists_trace_cfc_sqrt_mono_witness_finTwo`,
  `Matrix.exists_weighted_trace_amgm_witness_finTwo`: concrete `Fin 2` non-vacuity witnesses.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### Private Helpers and Square-Root Functional Calculus Bridge -/

section Helpers

private lemma cfc_fromBlocks_diag {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    cfc g (fromBlocks A 0 0 B) = fromBlocks (cfc g A) 0 0 (cfc g B) := by
  have hAB : (fromBlocks A 0 0 B).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq, conjTranspose_zero]
  let P₁ : Matrix (m ⊕ n) m 𝕜 := Matrix.of fun p j ↦
    Sum.casesOn p (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0)
  let P₂ : Matrix (m ⊕ n) n 𝕜 := Matrix.of fun p j ↦
    Sum.casesOn p (fun _ ↦ 0) (fun i ↦ if i = j then 1 else 0)
  have hc1 := hAB.cfc_mul_eq_mul_cfc hA (show fromBlocks A 0 0 B * P₁ = P₁ * A by
    ext (i | i) j <;> simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type]) g
  have hc2 := hAB.cfc_mul_eq_mul_cfc hB (show fromBlocks A 0 0 B * P₂ = P₂ * B by
    ext (i | i) j <;> simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type]) g
  ext (i | i) (j | j)
  · simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc1 (Sum.inl i)) j
  · simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc2 (Sum.inl i)) j
  · simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc1 (Sum.inr i)) j
  · simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc2 (Sum.inr i)) j

private lemma frobenius_norm_sq_fromBlocks_diag {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    open scoped Matrix.Norms.Frobenius in
    ‖fromBlocks A 0 0 B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  simp_rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, Fintype.sum_sum_type]
  simp

private lemma frobenius_norm_sq_sub_of_isHermitian {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {X Y : Matrix n n 𝕜} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    open scoped Matrix.Norms.Frobenius in
    ‖X - Y‖ ^ 2 = RCLike.re (X * X).trace + RCLike.re (Y * Y).trace -
      2 * RCLike.re (X * Y).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul]
  have hsub : (X - Y)ᴴ * (X - Y) = X * X - X * Y - Y * X + Y * Y := by
    rw [conjTranspose_sub, hX.eq, hY.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hsub, trace_add, trace_sub, trace_sub, trace_mul_comm Y X, map_add, map_sub, map_sub]
  ring

private lemma cfc_abs_mul_self_of_isHermitian {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc (abs : ℝ → ℝ) A * cfc (abs : ℝ → ℝ) A = A * A := by
  have hcont : ContinuousOn (abs : ℝ → ℝ) (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn _
  rw [← _root_.cfc_mul (abs : ℝ → ℝ) (abs : ℝ → ℝ) A hcont hcont,
    cfc_congr (f := fun x : ℝ ↦ |x| * |x|) (g := fun x : ℝ ↦ x ^ 2)
      (fun x _ ↦ (abs_mul_abs_self x).trans (sq x).symm),
    cfc_pow_id A 2 hA.isSelfAdjoint, sq]

private lemma posSemidef_cfc_sqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : (cfc Real.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    (cfc_nonneg (R := ℝ) (f := Real.sqrt) (a := A) fun x _ ↦ Real.sqrt_nonneg x)

private lemma cfc_sqrt_mul_cfc_sqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  rw [← _root_.cfc_mul Real.sqrt Real.sqrt A hcont hcont]
  have hcongr : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) A = cfc (id : ℝ → ℝ) A := by
    refine cfc_congr fun x hx ↦ Real.mul_self_sqrt ?_
    exact (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isHermitian.isSelfAdjoint).1
      hA.nonneg x hx
  rw [hcongr]
  exact cfc_id' ℝ A hA.isHermitian.isSelfAdjoint

private lemma posDef_cfc_sqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) : (cfc Real.sqrt A).PosDef := by
  have hpsd : (cfc Real.sqrt A).PosSemidef := posSemidef_cfc_sqrt A
  have hsq : cfc Real.sqrt A * cfc Real.sqrt A = A := cfc_sqrt_mul_cfc_sqrt hA.posSemidef
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_of_mul_isUnit_left (by rw [hsq]; exact hA.isUnit))

private lemma posDef_mul_inv {𝕜 n : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜} (hM : M.PosDef) : M * M⁻¹ = 1 := by
  let _ := hM.isUnit.invertible
  simp

private lemma posDef_inv_mul {𝕜 n : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜} (hM : M.PosDef) : M⁻¹ * M = 1 := by
  let _ := hM.isUnit.invertible
  simp

end Helpers

/-- On the positive semidefinite cone, `cfc Real.sqrt A` coincides with `CFC.sqrt A`. -/
theorem PosSemidef.cfc_sqrt_eq_cfcSqrt {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    cfc Real.sqrt A = CFC.sqrt A :=
  (CFC.sqrt_unique (cfc_sqrt_mul_cfc_sqrt hA) (posSemidef_cfc_sqrt A).nonneg).symm

/-- For any positive semidefinite matrix `A`, `cfc Real.sqrt (A * A) = A`. -/
theorem PosSemidef.cfc_sqrt_sq_self {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    cfc Real.sqrt (A * A) = A := by
  have hsq : (A * A).PosSemidef := by rw [← sq]; exact hA.pow 2
  rw [hsq.cfc_sqrt_eq_cfcSqrt]
  exact CFC.sqrt_mul_self A hA.nonneg

/-! ### Hermitian and Rectangular Araki–Yamagami Inequalities -/

section ArakiYamagamiFrobenius

open scoped Matrix.Norms.Frobenius

/-- **Hermitian Araki–Yamagami inequality**: the map `A ↦ cfc (abs : ℝ → ℝ) A` is a
1-Lipschitz contraction on Hermitian matrices in the Frobenius (Hilbert–Schmidt) norm. -/
theorem IsHermitian.frobeniusNorm_cfc_abs_sub_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B‖ ≤ ‖A - B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hAbsA : (cfc (abs : ℝ → ℝ) A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ A)
  have hAbsB : (cfc (abs : ℝ → ℝ) B).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ B)
  rw [frobenius_norm_sq_sub_of_isHermitian hAbsA hAbsB,
    frobenius_norm_sq_sub_of_isHermitian hA hB,
    cfc_abs_mul_self_of_isHermitian hA, cfc_abs_mul_self_of_isHermitian hB]
  have htr : RCLike.re (A * B).trace ≤
      RCLike.re (cfc (abs : ℝ → ℝ) A * cfc (abs : ℝ → ℝ) B).trace := by
    have hAB := hA.re_trace_cfc_mul_cfc hB id id
    rw [show cfc (fun x : ℝ ↦ id x) A = A from cfc_id' ℝ A hA.isSelfAdjoint,
      show cfc (fun x : ℝ ↦ id x) B = B from cfc_id' ℝ B hB.isSelfAdjoint] at hAB
    rw [hAB, hA.re_trace_cfc_mul_cfc hB abs abs]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [id_eq, abs_mul] using le_abs_self (hA.eigenvalues i * hB.eigenvalues j)
  linarith

/-- **Rectangular Araki–Yamagami inequality (squared form)**:
`‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ^ 2 ≤ 2 * ‖X - Y‖ ^ 2` in the Frobenius norm. -/
theorem sq_frobeniusNorm_cfc_sqrt_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (X Y : Matrix m n 𝕜) :
    ‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ^ 2 ≤ 2 * ‖X - Y‖ ^ 2 := by
  classical
  have habs_bd (M : Matrix m n 𝕜) : cfc (abs : ℝ → ℝ) (blockDilation M) =
      fromBlocks (cfc Real.sqrt (M * Mᴴ)) 0 0 (cfc Real.sqrt (Mᴴ * M)) := by
    rw [cfc_congr (f := (abs : ℝ → ℝ)) (g := fun x : ℝ ↦ Real.sqrt (x ^ 2))
        (fun x _ ↦ (Real.sqrt_sq_eq_abs x).symm),
      cfc_comp_pow Real.sqrt 2 (blockDilation M)
        (((blockDilation M).finite_real_spectrum.image _).continuousOn _)
        (isHermitian_blockDilation M).isSelfAdjoint,
      blockDilation_sq, cfc_fromBlocks_diag (isHermitian_mul_conjTranspose_self M)
        (isHermitian_conjTranspose_mul_self M) Real.sqrt]
  have hbd_sub : blockDilation X - blockDilation Y = blockDilation (X - Y) := by
    ext (i | i) (j | j) <;> simp
  have hfb_sub : ∀ (A₁ A₂ : Matrix m m 𝕜) (B₁ B₂ : Matrix n n 𝕜),
      fromBlocks A₁ 0 0 B₁ - fromBlocks A₂ 0 0 B₂ = fromBlocks (A₁ - A₂) 0 0 (B₁ - B₂) := by
    intro A₁ A₂ B₁ B₂
    ext (i | i) (j | j) <;> simp
  have hay := pow_le_pow_left₀ (norm_nonneg _)
    ((isHermitian_blockDilation X).frobeniusNorm_cfc_abs_sub_le (isHermitian_blockDilation Y)) 2
  rw [habs_bd X, habs_bd Y, hfb_sub, hbd_sub,
    frobenius_norm_sq_fromBlocks_diag, frobenius_norm_sq_blockDilation] at hay
  linarith [sq_nonneg ‖cfc Real.sqrt (X * Xᴴ) - cfc Real.sqrt (Y * Yᴴ)‖]

/-- **Rectangular Araki–Yamagami inequality (norm form)**:
`‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ≤ √2 * ‖X - Y‖` in the Frobenius norm. -/
theorem frobeniusNorm_cfc_sqrt_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (X Y : Matrix m n 𝕜) :
    ‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ≤ √2 * ‖X - Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  exact sq_frobeniusNorm_cfc_sqrt_sub_le X Y

/-- **Two-fiber Stiefel increment bound**: for positive semidefinite `P, Q` and coisometries
`W * Wᴴ = 1` and `V * Vᴴ = 1`, `‖Wᴴ * P * W - Vᴴ * Q * V‖ ^ 2 ≤ 2 * ‖P * W - Q * V‖ ^ 2`. -/
theorem PosSemidef.sq_frobeniusNorm_mul_sub_mul_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {P Q : Matrix n n 𝕜} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) {W V : Matrix n m 𝕜} (hW : W * Wᴴ = 1) (hV : V * Vᴴ = 1) :
    ‖Wᴴ * P * W - Vᴴ * Q * V‖ ^ 2 ≤ 2 * ‖P * W - Q * V‖ ^ 2 := by
  have hfiber {R : Matrix n n 𝕜} (hR : R.PosSemidef) {U : Matrix n m 𝕜} (hU : U * Uᴴ = 1) :
      cfc Real.sqrt ((R * U)ᴴ * (R * U)) = Uᴴ * R * U := by
    have hsq : (R * U)ᴴ * (R * U) = (Uᴴ * R * U) * (Uᴴ * R * U) := by
      calc (R * U)ᴴ * (R * U)
          = Uᴴ * Rᴴ * (R * U) := by rw [conjTranspose_mul]
        _ = Uᴴ * R * (1 * R * U) := by rw [hR.isHermitian.eq, one_mul, Matrix.mul_assoc]
        _ = Uᴴ * R * ((U * Uᴴ) * R * U) := by rw [hU]
        _ = (Uᴴ * R * U) * (Uᴴ * R * U) := by simp only [Matrix.mul_assoc]
    rw [hsq]
    exact PosSemidef.cfc_sqrt_sq_self (hR.conjTranspose_mul_mul_same U)
  simpa only [hfiber hP hW, hfiber hQ hV] using sq_frobeniusNorm_cfc_sqrt_sub_le (P * W) (Q * V)

end ArakiYamagamiFrobenius

/-! ### Positive-Semidefinite Square-Root Trace Monotonicity and Nuclear Norm Bridge -/

section TraceSqrtMono

/-- **Monotonicity of `X ↦ Re tr(cfc Real.sqrt X)` on the positive semidefinite cone**:
if `0 ≤ A ≤ B`, then `RCLike.re (cfc Real.sqrt A).trace ≤ RCLike.re (cfc Real.sqrt B).trace`. -/
theorem PosSemidef.re_trace_cfc_sqrt_mono {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    RCLike.re (cfc Real.sqrt A).trace ≤ RCLike.re (cfc Real.sqrt B).trace := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hquad : ∀ x : EuclideanSpace 𝕜 n,
      RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜 := by
    intro x
    have hinner : ⟪(B - A).toEuclideanLin x, x⟫_𝕜 = star x.ofLp ⬝ᵥ (B - A) *ᵥ x.ofLp := by
      simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply', mulVec,
        dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : (starRingEnd 𝕜) ((B - A) i j) = (B - A) j i := by
        simpa only [conjTranspose_apply, RCLike.star_def] using
          congrFun (congrFun hBA.isHermitian.eq j) i
      simp only [Pi.star_apply, RCLike.star_def, hij]
      ring
    have hnonneg : 0 ≤ RCLike.re ⟪(B - A).toEuclideanLin x, x⟫_𝕜 := by
      rw [hinner]
      exact (RCLike.nonneg_iff.mp (hBA.dotProduct_mulVec_nonneg x.ofLp)).1
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at hnonneg
    exact hnonneg
  rw [hA.isHermitian.trace_cfc Real.sqrt, hB.isHermitian.trace_cfc Real.sqrt, map_sum, map_sum]
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.sum_comp, ← e.sum_comp]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  dsimp only [e]
  simp only [RCLike.ofReal_re, IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact Real.sqrt_le_sqrt ((isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).eigenvalue_mono
    (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian) finrank_euclideanSpace hquad k)

/-- **Monotonicity of `X ↦ tr(cfc Real.sqrt X)` on the real positive semidefinite cone**. -/
theorem PosSemidef.trace_cfc_sqrt_mono {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B) :
    (cfc Real.sqrt A).trace ≤ (cfc Real.sqrt B).trace := by
  simpa only [RCLike.re_to_real] using hA.re_trace_cfc_sqrt_mono hB hAB

/-- **Nuclear norm trace formula**: for any rectangular matrix `X`,
`RCLike.re (cfc Real.sqrt (Xᴴ * X)).trace` equals the nuclear norm of `toEuclideanLin X`. -/
theorem re_trace_cfc_sqrt_conjTranspose_mul_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (X : Matrix m n 𝕜) :
    RCLike.re (cfc Real.sqrt (Xᴴ * X)).trace =
      TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)
        (toEuclideanLin X) := by
  classical
  have hG := isHermitian_conjTranspose_mul_self X
  have hsum := (toEuclideanLin X).sum_fin_singularValues id rfl
  simp only [id_eq] at hsum
  rw [hG.trace_cfc Real.sqrt, map_sum,
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← hsum]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hgram : (Xᴴ * X).toEuclideanLin = (toEuclideanLin X).adjoint ∘ₗ toEuclideanLin X := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; ext x; simp [toEuclideanLin]
  rw [← e.sum_comp]
  refine (Fintype.sum_equiv (finCongr hfin) _ _ fun i ↦ ?_).symm
  simp only [RCLike.ofReal_re, finCongr_apply]
  have heig : hG.eigenvalues (e (Fin.cast hfin i)) =
      (toEuclideanLin X).singularValues i.1 ^ 2 := by
    change hG.eigenvalues₀ (e.symm (e (Fin.cast hfin i))) = _
    rw [Equiv.symm_apply_apply,
      (toEuclideanLin X).sq_singularValues_of_lt hfin (i.isLt.trans_eq hfin)]
    have hS1 := isSymmetric_toEuclideanLin_iff.mpr hG
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hgram hS1 (hgram ▸ hS1) hfin)
      ⟨i.1, i.2.trans_eq hfin⟩
  rw [heig, Real.sqrt_sq ((toEuclideanLin X).singularValues_nonneg i.1)]

end TraceSqrtMono

/-! ### Weighted Trace AM–GM Inequality and Variational Infimum -/

section WeightedTraceAMGM

private lemma two_mul_re_trace_cfc_sqrt_le_of_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {E Y : Matrix n n 𝕜} (hE : E.PosSemidef) (hY : Y.PosDef) :
    2 * RCLike.re (cfc Real.sqrt E).trace ≤
      RCLike.re Y.trace + RCLike.re (E * Y⁻¹).trace := by
  open scoped Matrix.Norms.Frobenius in
  set S : Matrix n n 𝕜 := cfc Real.sqrt E
  set T : Matrix n n 𝕜 := cfc Real.sqrt Y
  have hS_herm : S.IsHermitian := (posSemidef_cfc_sqrt E).isHermitian
  have hS_sq : S * S = E := cfc_sqrt_mul_cfc_sqrt hE
  have hT_pos : T.PosDef := posDef_cfc_sqrt hY
  have hT_herm : T.IsHermitian := hT_pos.isHermitian
  have hT_sq : T * T = Y := cfc_sqrt_mul_cfc_sqrt hY.posSemidef
  have hT_inv_left : T⁻¹ * T = 1 := posDef_inv_mul hT_pos
  have hT_inv_right : T * T⁻¹ = 1 := posDef_mul_inv hT_pos
  have hT_inv_herm : (T⁻¹)ᴴ = T⁻¹ := by rw [conjTranspose_nonsing_inv, hT_herm.eq]
  have hT_inv_sq : T⁻¹ * T⁻¹ = Y⁻¹ := by rw [← mul_inv_rev, hT_sq]
  set M : Matrix n n 𝕜 := T - S * T⁻¹
  have hM_conj : Mᴴ = T - T⁻¹ * S := by
    rw [conjTranspose_sub, conjTranspose_mul, hT_herm.eq, hT_inv_herm, hS_herm.eq]
  have hMM : M * Mᴴ = Y - S - S + S * Y⁻¹ * S := by
    calc M * Mᴴ
        = (T - S * T⁻¹) * (T - T⁻¹ * S) := by rw [hM_conj]
      _ = T * T - T * (T⁻¹ * S) - S * T⁻¹ * T + S * T⁻¹ * (T⁻¹ * S) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
      _ = Y - (T * T⁻¹) * S - S * (T⁻¹ * T) + S * (T⁻¹ * T⁻¹) * S := by
          simp only [hT_sq, Matrix.mul_assoc]
      _ = Y - S - S + S * Y⁻¹ * S := by
          rw [hT_inv_right, hT_inv_left, hT_inv_sq, one_mul, Matrix.mul_one]
  have hnonneg : 0 ≤ RCLike.re (M * Mᴴ).trace := by
    have hnorm : RCLike.re (M * Mᴴ).trace = ‖Mᴴ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_conjTranspose]
    rw [hnorm]
    exact sq_nonneg _
  have htr : (M * Mᴴ).trace = Y.trace - S.trace - S.trace + (E * Y⁻¹).trace := by
    rw [hMM, trace_add, trace_sub, trace_sub, trace_mul_cycle, hS_sq]
  rw [htr, map_add, map_sub, map_sub] at hnonneg
  linarith

private lemma tendsto_cfc_sqrt_sandwich {n : Type*} [Fintype n] [DecidableEq n]
    {C D : Matrix n n ℂ} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    Tendsto (fun η : ℝ ↦ 2 * Complex.re
        (cfc Real.sqrt (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)) * D *
          cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)))).trace)
      (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace)) := by
  have hC_shift : ∀ {η : ℝ}, 0 ≤ η → (C + η • (1 : Matrix n n ℂ)).PosSemidef := by
    intro η hη
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simpa using hC
    · exact (PosDef.posSemidef_add hC
        ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hη_pos)).posSemidef
  have hpath1 : Tendsto (fun η : ℝ ↦ C + η • (1 : Matrix n n ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    have hcont : Continuous (fun η : ℝ ↦ C + η • (1 : Matrix n n ℂ)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hR : Tendsto (fun η : ℝ ↦ cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (cfc Real.sqrt C)) := by
    refine ((TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := ℂ) Real.continuous_sqrt)
      C hC.isHermitian).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hpath1 (by filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) using
          (hC_shift hη.le).isHermitian))
  have hE : Tendsto (fun η : ℝ ↦ cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)) * D *
      cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (cfc Real.sqrt C * D * cfc Real.sqrt C)) :=
    (hR.mul tendsto_const_nhds).mul hR
  have hE_herm0 : (cfc Real.sqrt C * D * cfc Real.sqrt C).IsHermitian := by
    simpa only [(posSemidef_cfc_sqrt C).isHermitian.eq] using
      (hD.conjTranspose_mul_mul_same (cfc Real.sqrt C)).isHermitian
  have hE_herm : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)) * D *
        cfc Real.sqrt (C + η • (1 : Matrix n n ℂ))).IsHermitian := by
    filter_upwards [self_mem_nhdsWithin] with η _
    have hRη_herm : (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ))).IsHermitian :=
      (posSemidef_cfc_sqrt _).isHermitian
    simpa only [hRη_herm.eq] using
      (hD.conjTranspose_mul_mul_same (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)))).isHermitian
  have hS : Tendsto (fun η : ℝ ↦
      cfc Real.sqrt (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)) * D *
        cfc Real.sqrt (C + η • (1 : Matrix n n ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C))) :=
    ((TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := ℂ) Real.continuous_sqrt)
      _ hE_herm0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hE hE_herm)
  have houter : Continuous (fun M : Matrix n n ℂ ↦ 2 * Complex.re M.trace) := by
    unfold Matrix.trace
    fun_prop
  exact (houter.tendsto _).comp hS

private lemma re_trace_cfc_sqrt_mul_inv_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ} (hE : E.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    Complex.re (E * (cfc Real.sqrt E + δ • (1 : Matrix n n ℂ))⁻¹).trace ≤
      Complex.re (cfc Real.sqrt E).trace := by
  set S : Matrix n n ℂ := cfc Real.sqrt E
  set Y : Matrix n n ℂ := S + δ • (1 : Matrix n n ℂ)
  have hY_pos : Y.PosDef :=
    PosDef.posSemidef_add (posSemidef_cfc_sqrt E) ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hδ)
  have hYY : Y * Y⁻¹ = 1 := posDef_mul_inv hY_pos
  have hSY_alg : S * Y⁻¹ = 1 - δ • Y⁻¹ := by
    calc S * Y⁻¹
        = (Y - δ • (1 : Matrix n n ℂ)) * Y⁻¹ := by simp [Y]
      _ = Y * Y⁻¹ - (δ • (1 : Matrix n n ℂ)) * Y⁻¹ := Matrix.sub_mul ..
      _ = 1 - δ • Y⁻¹ := by rw [hYY, Matrix.smul_mul, one_mul]
  have hEY_alg : E * Y⁻¹ = S - δ • (S * Y⁻¹) := by
    calc E * Y⁻¹
        = (S * S) * Y⁻¹ := by rw [cfc_sqrt_mul_cfc_sqrt hE]
      _ = S * (S * Y⁻¹) := Matrix.mul_assoc S S Y⁻¹
      _ = S * (1 - δ • Y⁻¹) := by rw [hSY_alg]
      _ = S - δ • (S * Y⁻¹) := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hY_cfc : Y = cfc (fun x : ℝ ↦ Real.sqrt x + δ) E := by
    have hadd := cfc_add E Real.sqrt (fun _ : ℝ ↦ δ) (E.finite_real_spectrum.continuousOn _)
      (E.finite_real_spectrum.continuousOn _)
    have hconst : cfc (fun _ : ℝ ↦ δ) E = δ • (1 : Matrix n n ℂ) := by
      rw [cfc_const δ E hE.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    rw [hadd, hconst]
  have hY_inv_cfc : Y⁻¹ = cfc (fun x : ℝ ↦ (Real.sqrt x + δ)⁻¹) E := by
    rw [hY_cfc, Matrix.nonsing_inv_eq_ringInverse]
    refine (cfc_inv (fun x : ℝ ↦ Real.sqrt x + δ) E (fun x hx ↦ ?_)
      (E.finite_real_spectrum.continuousOn _) hE.isHermitian.isSelfAdjoint).symm
    have hx0 : 0 ≤ x :=
      (StarOrderedRing.nonneg_iff_spectrum_nonneg E hE.isHermitian.isSelfAdjoint).1 hE.nonneg x hx
    linarith [Real.sqrt_nonneg x]
  have hSY_cfc : S * Y⁻¹ = cfc (fun x : ℝ ↦ Real.sqrt x * (Real.sqrt x + δ)⁻¹) E := by
    rw [hY_inv_cfc]
    exact (_root_.cfc_mul Real.sqrt (fun x : ℝ ↦ (Real.sqrt x + δ)⁻¹) E
      (E.finite_real_spectrum.continuousOn _) (E.finite_real_spectrum.continuousOn _)).symm
  have hSY_nonneg : 0 ≤ Complex.re (S * Y⁻¹).trace := by
    change 0 ≤ RCLike.re (S * Y⁻¹).trace
    rw [hSY_cfc, hE.isHermitian.trace_cfc, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [RCLike.ofReal_re]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (inv_nonneg.mpr (by linarith [Real.sqrt_nonneg (hE.isHermitian.eigenvalues i)]))
  rw [hEY_alg, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [mul_nonneg hδ.le hSY_nonneg]

/-- **Weighted trace AM–GM inequality**: for complex positive semidefinite matrices `C, D` and
positive definite `Z`,
`2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace ≤
  Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace`. -/
theorem PosSemidef.two_mul_re_trace_cfc_sqrt_le_re_trace_add {n : Type*} [Fintype n] [DecidableEq n]
    {C D Z : Matrix n n ℂ} (hC : C.PosSemidef) (hD : D.PosSemidef) (hZ : Z.PosDef) :
    2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace ≤
      Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace := by
  have hstep : ∀ {η : ℝ}, 0 < η →
      2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)) * D *
        cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)))).trace ≤
      Complex.re ((C + η • (1 : Matrix n n ℂ)) * Z).trace + Complex.re (D * Z⁻¹).trace := by
    intro η hη
    set Cη : Matrix n n ℂ := C + η • (1 : Matrix n n ℂ)
    have hCη : Cη.PosDef :=
      PosDef.posSemidef_add hC ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hη)
    set Rη : Matrix n n ℂ := cfc Real.sqrt Cη
    have hRη_pos : Rη.PosDef := posDef_cfc_sqrt hCη
    have hRη_herm : Rη.IsHermitian := hRη_pos.isHermitian
    have hRη_sq : Rη * Rη = Cη := cfc_sqrt_mul_cfc_sqrt hCη.posSemidef
    have hRη_inv_l : Rη⁻¹ * Rη = 1 := posDef_inv_mul hRη_pos
    have hRη_inv_r : Rη * Rη⁻¹ = 1 := posDef_mul_inv hRη_pos
    set Eη : Matrix n n ℂ := Rη * D * Rη
    set Yη : Matrix n n ℂ := Rη * Z * Rη
    have hEη : Eη.PosSemidef := by
      simpa only [Eη, hRη_herm.eq] using hD.conjTranspose_mul_mul_same Rη
    have hYη : Yη.PosDef := by
      simpa only [Yη, hRη_herm.eq] using
        hZ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hRη_pos.isUnit)
    have hineq : 2 * Complex.re (cfc Real.sqrt Eη).trace ≤
        Complex.re Yη.trace + Complex.re (Eη * Yη⁻¹).trace :=
      two_mul_re_trace_cfc_sqrt_le_of_posDef hEη hYη
    have hYη_tr : Yη.trace = (Cη * Z).trace := by
      calc (Rη * Z * Rη).trace
          = (Rη * (Rη * Z)).trace := trace_mul_comm (Rη * Z) Rη
        _ = (Cη * Z).trace := by rw [← Matrix.mul_assoc, hRη_sq]
    have hYη_inv : Yη⁻¹ = Rη⁻¹ * Z⁻¹ * Rη⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (Rη * Z * Rη) * (Rη⁻¹ * Z⁻¹ * Rη⁻¹)
          = Rη * Z * (Rη * Rη⁻¹) * Z⁻¹ * Rη⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Rη * (Z * Z⁻¹) * Rη⁻¹ := by
            rw [hRη_inv_r, Matrix.mul_one, Matrix.mul_assoc Rη Z Z⁻¹]
        _ = 1 := by rw [posDef_mul_inv hZ, Matrix.mul_one, hRη_inv_r]
    have hEYη_tr : (Eη * Yη⁻¹).trace = (D * Z⁻¹).trace := by
      calc (Eη * Yη⁻¹).trace
          = (Rη * D * Rη * (Rη⁻¹ * Z⁻¹ * Rη⁻¹)).trace := by rw [hYη_inv]
        _ = (Rη * (D * (Rη * Rη⁻¹) * Z⁻¹) * Rη⁻¹).trace := by simp only [Matrix.mul_assoc]
        _ = (Rη * (D * Z⁻¹) * Rη⁻¹).trace := by rw [hRη_inv_r, Matrix.mul_one]
        _ = (Rη⁻¹ * Rη * (D * Z⁻¹)).trace := by rw [trace_mul_cycle, Matrix.mul_assoc]
        _ = (D * Z⁻¹).trace := by rw [hRη_inv_l, one_mul]
    simpa only [hYη_tr, hEYη_tr] using hineq
  have hrhs : Tendsto (fun η : ℝ ↦
      Complex.re ((C + η • (1 : Matrix n n ℂ)) * Z).trace + Complex.re (D * Z⁻¹).trace)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace)) := by
    have hcont : Continuous (fun η : ℝ ↦
        Complex.re ((C + η • (1 : Matrix n n ℂ)) * Z).trace + Complex.re (D * Z⁻¹).trace) := by
      unfold Matrix.trace
      fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine le_of_tendsto_of_tendsto (tendsto_cfc_sqrt_sandwich hC hD) hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact hstep hη

/-- **Variational trace-infimum characterization**: for complex positive semidefinite `C, D`,
`2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace =
  sInf {x : ℝ | ∃ Z : Matrix n n ℂ, Z.PosDef ∧
    x = Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace}`. -/
theorem PosSemidef.re_trace_cfc_sqrt_eq_sInf {n : Type*} [Fintype n] [DecidableEq n]
    {C D : Matrix n n ℂ} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace =
      sInf {x : ℝ | ∃ Z : Matrix n n ℂ, Z.PosDef ∧
        x = Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace} := by
  set L : ℝ := 2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace
  set S : Set ℝ := {x : ℝ | ∃ Z : Matrix n n ℂ, Z.PosDef ∧
    x = Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace}
  have hS_ne : S.Nonempty := ⟨_, ⟨1, Matrix.PosDef.one, rfl⟩⟩
  have hLB : ∀ x ∈ S, L ≤ x := by
    rintro x ⟨Z, hZ, rfl⟩
    exact hC.two_mul_re_trace_cfc_sqrt_le_re_trace_add hD hZ
  refine le_antisymm (le_csInf hS_ne hLB) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have htend : Tendsto (fun η : ℝ ↦
      2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)) * D *
        cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)))).trace +
      η * (Fintype.card n : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (L + 0)) :=
    (tendsto_cfc_sqrt_sandwich hC hD).add
      ((continuous_id.mul continuous_const).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.trans_eq (by simp))
  rw [add_zero] at htend
  have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)) * D *
        cfc Real.sqrt (C + η • (1 : Matrix n n ℂ)))).trace +
      η * (Fintype.card n : ℝ) < L + ε :=
    htend.eventually (Iio_mem_nhds (lt_add_of_pos_right L hε))
  obtain ⟨η, hη_lt, hη_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη_mem
  set Cη : Matrix n n ℂ := C + η • (1 : Matrix n n ℂ)
  have hCη : Cη.PosDef := PosDef.posSemidef_add hC ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hη)
  set Rη : Matrix n n ℂ := cfc Real.sqrt Cη
  have hRη_pos : Rη.PosDef := posDef_cfc_sqrt hCη
  have hRη_herm : Rη.IsHermitian := hRη_pos.isHermitian
  have hRη_sq : Rη * Rη = Cη := cfc_sqrt_mul_cfc_sqrt hCη.posSemidef
  have hRη_inv_l : Rη⁻¹ * Rη = 1 := posDef_inv_mul hRη_pos
  have hRη_inv_r : Rη * Rη⁻¹ = 1 := posDef_mul_inv hRη_pos
  have hRη_inv_herm : (Rη⁻¹)ᴴ = Rη⁻¹ := by rw [conjTranspose_nonsing_inv, hRη_herm.eq]
  set Eη : Matrix n n ℂ := Rη * D * Rη
  have hEη : Eη.PosSemidef := by
    simpa only [Eη, hRη_herm.eq] using hD.conjTranspose_mul_mul_same Rη
  set Sη : Matrix n n ℂ := cfc Real.sqrt Eη
  set Yη : Matrix n n ℂ := Sη + η • (1 : Matrix n n ℂ)
  have hYη_pos : Yη.PosDef :=
    PosDef.posSemidef_add (posSemidef_cfc_sqrt Eη) ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hη)
  set Z : Matrix n n ℂ := Rη⁻¹ * Yη * Rη⁻¹
  have hZ_pos : Z.PosDef := by
    simpa only [Z, hRη_inv_herm] using
      hYη_pos.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hRη_pos.inv.isUnit)
  have hCZ_le : Complex.re (C * Z).trace ≤ Complex.re Sη.trace + η * (Fintype.card n : ℝ) := by
    have hCηZ : (Cη * Z).trace = Sη.trace + η • (Fintype.card n : ℂ) := by
      calc (Cη * (Rη⁻¹ * Yη * Rη⁻¹)).trace
          = (Rη * (Rη * Rη⁻¹) * Yη * Rη⁻¹).trace := by
              rw [← hRη_sq]; simp only [Matrix.mul_assoc]
        _ = (Rη⁻¹ * Rη * Yη).trace := by
            rw [hRη_inv_r, Matrix.mul_one, trace_mul_cycle, Matrix.mul_assoc]
        _ = Yη.trace := by rw [hRη_inv_l, one_mul]
        _ = Sη.trace + η • (Fintype.card n : ℂ) := by
            simp [Yη, trace_add, trace_smul]
    have hCZ_eq : (C * Z).trace = (Cη * Z).trace - η • Z.trace := by
      have hC_sub : C = Cη - η • (1 : Matrix n n ℂ) := by simp [Cη]
      rw [hC_sub, Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul]
    have hZ_tr_nonneg : 0 ≤ Complex.re Z.trace :=
      (Complex.nonneg_iff.mp hZ_pos.posSemidef.trace_nonneg).1
    rw [hCZ_eq, hCηZ]
    simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re]
    linarith [mul_nonneg hη.le hZ_tr_nonneg]
  have hDZ_le : Complex.re (D * Z⁻¹).trace ≤ Complex.re Sη.trace := by
    have hZ_inv : Z⁻¹ = Rη * Yη⁻¹ * Rη := by
      refine Matrix.inv_eq_right_inv ?_
      calc (Rη⁻¹ * Yη * Rη⁻¹) * (Rη * Yη⁻¹ * Rη)
          = Rη⁻¹ * Yη * (Rη⁻¹ * Rη) * Yη⁻¹ * Rη := by simp only [Matrix.mul_assoc]
        _ = Rη⁻¹ * (Yη * Yη⁻¹) * Rη := by
            rw [hRη_inv_l, Matrix.mul_one, Matrix.mul_assoc Rη⁻¹ Yη Yη⁻¹]
        _ = 1 := by rw [posDef_mul_inv hYη_pos, Matrix.mul_one, hRη_inv_l]
    have hDZ_eq : (D * Z⁻¹).trace = (Eη * Yη⁻¹).trace := by
      calc (D * Z⁻¹).trace
          = (D * (Rη * Yη⁻¹ * Rη)).trace := by rw [hZ_inv]
        _ = ((D * Rη * Yη⁻¹) * Rη).trace := by simp only [Matrix.mul_assoc]
        _ = (Rη * (D * Rη * Yη⁻¹)).trace := trace_mul_comm ..
        _ = (Eη * Yη⁻¹).trace := by simp only [Eη, Matrix.mul_assoc]
    rw [hDZ_eq]
    exact re_trace_cfc_sqrt_mul_inv_add_le hEη hη
  refine (csInf_le ⟨L, hLB⟩ ⟨Z, hZ_pos, rfl⟩).trans_lt ?_
  linarith

end WeightedTraceAMGM

/-! ### Concrete `Fin 2` Non-Vacuity and Attainment Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma cfc_abs_eq_of_posSemidef_sq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A S : Matrix n n 𝕜} (hA : A.IsHermitian) (hS : S.PosSemidef) (hsq : S * S = A * A) :
    cfc (abs : ℝ → ℝ) A = S := by
  have habs : cfc (abs : ℝ → ℝ) A = cfc Real.sqrt (A * A) := by
    rw [cfc_congr (f := (abs : ℝ → ℝ)) (g := fun x : ℝ ↦ Real.sqrt (x ^ 2))
        (fun x _ ↦ (Real.sqrt_sq_eq_abs x).symm),
      cfc_comp_pow Real.sqrt 2 A ((A.finite_real_spectrum.image _).continuousOn _)
        hA.isSelfAdjoint, sq]
  rw [habs, ← hsq]
  exact Matrix.PosSemidef.cfc_sqrt_sq_self hS

/-- **Concrete `Fin 2` witness for the Hermitian Araki–Yamagami inequality**: exhibits
non-diagonal, non-commuting symmetric matrices `A, B : Matrix (Fin 2) (Fin 2) ℝ` with exact
spectral absolute values `|A| = diag(1, 4)` and `|B| = (1/5) [[36, -12], [-12, 29]]`,
satisfying the strict inequality `‖|A| - |B|‖ ^ 2 = 266 / 5 < 586 / 5 = ‖A - B‖ ^ 2`. -/
theorem exists_hermitian_arakiYamagami_witness_finTwo :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHermitian ∧ B.IsHermitian ∧ A * B ≠ B * A ∧ B 0 1 ≠ 0 ∧
      cfc (abs : ℝ → ℝ) A = Matrix.diagonal ![1, 4] ∧
      cfc (abs : ℝ → ℝ) B =
        Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 36 / 5 else -12 / 5)
          else (if j = 0 then -12 / 5 else 29 / 5)) ∧
      ‖cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B‖ ≤ ‖A - B‖ ∧
      ‖cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B‖ ^ 2 < ‖A - B‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 (-4)
  let B : Matrix (Fin 2) (Fin 2) ℝ := mat2 (-108 / 25) (156 / 25) (156 / 25) (-17 / 25)
  let SA : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 4
  let SB : Matrix (Fin 2) (Fin 2) ℝ := mat2 (36 / 5) (-12 / 5) (-12 / 5) (29 / 5)
  let MA : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 2
  let MB : Matrix (Fin 2) (Fin 2) ℝ := mat2 (6 / 5) (8 / 5) (12 / 5) (-9 / 5)
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, mat2]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, mat2]
  have hSA_eq : SA = MAᴴ * MA := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [SA, MA, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hSB_eq : SB = MBᴴ * MB := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [SB, MB, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hSA_psd : SA.PosSemidef := hSA_eq ▸ posSemidef_conjTranspose_mul_self MA
  have hSB_psd : SB.PosSemidef := hSB_eq ▸ posSemidef_conjTranspose_mul_self MB
  have hSA_sq : SA * SA = A * A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [SA, A, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hSB_sq : SB * SB = B * B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [SB, B, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hcfcA : cfc (abs : ℝ → ℝ) A = SA := cfc_abs_eq_of_posSemidef_sq hA hSA_psd hSA_sq
  have hcfcB : cfc (abs : ℝ → ℝ) B = SB := cfc_abs_eq_of_posSemidef_sq hB hSB_psd hSB_sq
  have hSA_diag : SA = Matrix.diagonal ![1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SA, mat2]
  have hcomm : A * B ≠ B * A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A, B, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hB01 : B 0 1 ≠ 0 := by norm_num [B, mat2]
  have hle : ‖cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B‖ ≤ ‖A - B‖ :=
    hA.frobeniusNorm_cfc_abs_sub_le hB
  have hlt : ‖cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B‖ ^ 2 < ‖A - B‖ ^ 2 := by
    rw [hcfcA, hcfcB]
    simp_rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]
    norm_num [SA, SB, A, B, mat2, Fin.sum_univ_two]
  exact ⟨A, B, hA, hB, hcomm, hB01, hcfcA.trans hSA_diag, hcfcB, hle, hlt⟩

/-- **Concrete `Fin 2` witness for the rectangular Araki–Yamagami inequality and nuclear norm
identity**: exhibits non-diagonal, non-commuting `2 × 2` real matrices `X, Y` (`Y` non-symmetric)
with exact Gram square roots, `nuclear ℝ _ _ (toEuclideanLin Y) = 13`, and strict bound
`‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ^ 2 = 322 / 5 < 1188 / 5 = 2 * ‖X - Y‖ ^ 2`. -/
theorem exists_rect_arakiYamagami_witness_finTwo :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      X * Y ≠ Y * X ∧ Y 0 1 ≠ Y 1 0 ∧
      cfc Real.sqrt (Xᴴ * X) = Matrix.diagonal ![1, 2] ∧
      cfc Real.sqrt (Yᴴ * Y) =
        Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 36 / 5 else -12 / 5)
          else (if j = 0 then -12 / 5 else 29 / 5)) ∧
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (toEuclideanLin Y) = 13 ∧
      ‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ^ 2 ≤ 2 * ‖X - Y‖ ^ 2 ∧
      ‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ^ 2 < 2 * ‖X - Y‖ ^ 2 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 2
  let Y : Matrix (Fin 2) (Fin 2) ℝ := mat2 (12 / 5) (16 / 5) (36 / 5) (-27 / 5)
  let SX : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 2
  let SY : Matrix (Fin 2) (Fin 2) ℝ := mat2 (36 / 5) (-12 / 5) (-12 / 5) (29 / 5)
  let MB : Matrix (Fin 2) (Fin 2) ℝ := mat2 (6 / 5) (8 / 5) (12 / 5) (-9 / 5)
  have hSX_psd : SX.PosSemidef := by
    let R1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
    let R2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 0 1
    rw [show SX = R1ᴴ * R1 + R2ᴴ * R2 + R2ᴴ * R2 by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [SX, R1, R2, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]]
    exact ((posSemidef_conjTranspose_mul_self R1).add (posSemidef_conjTranspose_mul_self R2)).add
      (posSemidef_conjTranspose_mul_self R2)
  have hSY_eq : SY = MBᴴ * MB := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [SY, MB, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hSY_psd : SY.PosSemidef := hSY_eq ▸ posSemidef_conjTranspose_mul_self MB
  have hSX_sq : Xᴴ * X = SX * SX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [SX, X, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hSY_sq : Yᴴ * Y = SY * SY := by
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [SY, Y, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hcfcX : cfc Real.sqrt (Xᴴ * X) = SX := by
    rw [hSX_sq]; exact Matrix.PosSemidef.cfc_sqrt_sq_self hSX_psd
  have hcfcY : cfc Real.sqrt (Yᴴ * Y) = SY := by
    rw [hSY_sq]; exact Matrix.PosSemidef.cfc_sqrt_sq_self hSY_psd
  have hSX_diag : SX = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SX, mat2]
  have hnuc : TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (toEuclideanLin Y) = 13 := by
    rw [← re_trace_cfc_sqrt_conjTranspose_mul_eq Y, hcfcY, RCLike.re_to_real]
    norm_num [SY, mat2, Matrix.trace, Fin.sum_univ_two]
  have hcomm : X * Y ≠ Y * X := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [X, Y, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hnsym : Y 0 1 ≠ Y 1 0 := by norm_num [Y, mat2]
  have hlt : ‖cfc Real.sqrt (Xᴴ * X) - cfc Real.sqrt (Yᴴ * Y)‖ ^ 2 < 2 * ‖X - Y‖ ^ 2 := by
    rw [hcfcX, hcfcY]
    simp_rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]
    norm_num [SX, SY, X, Y, mat2, Fin.sum_univ_two]
  exact ⟨X, Y, hcomm, hnsym, hcfcX.trans hSX_diag, hcfcY, hnuc,
    sq_frobeniusNorm_cfc_sqrt_sub_le X Y, hlt⟩

/-- **Concrete `Fin 2` witness for `PosSemidef.trace_cfc_sqrt_mono`**: exhibits non-diagonal,
non-commuting positive semidefinite matrices `A ≤ B` with `(cfc Real.sqrt A).trace = 3` and
`(cfc Real.sqrt B).trace = 6`. -/
theorem exists_trace_cfc_sqrt_mono_witness_finTwo :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧ B.PosSemidef ∧ A ≤ B ∧ A * B ≠ B * A ∧ B 0 1 ≠ 0 ∧
      (cfc Real.sqrt A).trace = 3 ∧ (cfc Real.sqrt B).trace = 6 ∧
      (cfc Real.sqrt A).trace ≤ (cfc Real.sqrt B).trace := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 4
  let B : Matrix (Fin 2) (Fin 2) ℝ := mat2 10 6 6 10
  let SA : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 2
  let SB : Matrix (Fin 2) (Fin 2) ℝ := mat2 3 1 1 3
  let M1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 3 2 0 1
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 0 1
  have hA_eq : A = SAᴴ * SA := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, SA, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA : A.PosSemidef := hA_eq ▸ posSemidef_conjTranspose_mul_self SA
  have hSA_psd : SA.PosSemidef := by
    let R1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
    let R2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 0 1
    rw [show SA = R1ᴴ * R1 + R2ᴴ * R2 + R2ᴴ * R2 by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [SA, R1, R2, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]]
    exact ((posSemidef_conjTranspose_mul_self R1).add (posSemidef_conjTranspose_mul_self R2)).add
      (posSemidef_conjTranspose_mul_self R2)
  have hSB_psd : SB.PosSemidef := by
    let R1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 1 0 0
    let R2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 1
    rw [show SB = R1ᴴ * R1 + R2ᴴ * R2 + R2ᴴ * R2 by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [SB, R1, R2, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]]
    exact ((posSemidef_conjTranspose_mul_self R1).add (posSemidef_conjTranspose_mul_self R2)).add
      (posSemidef_conjTranspose_mul_self R2)
  have hB_eq : B = SBᴴ * SB := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [B, SB, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hB : B.PosSemidef := hB_eq ▸ posSemidef_conjTranspose_mul_self SB
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    rw [show B - A = M1ᴴ * M1 + M2ᴴ * M2 by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, B, M1, M2, mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]]
    exact (posSemidef_conjTranspose_mul_self M1).add (posSemidef_conjTranspose_mul_self M2)
  have hcfcA : cfc Real.sqrt A = SA := by
    rw [show A = SA * SA by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, SA, mat2, Matrix.mul_apply, Fin.sum_univ_two]]
    exact Matrix.PosSemidef.cfc_sqrt_sq_self hSA_psd
  have hcfcB : cfc Real.sqrt B = SB := by
    rw [show B = SB * SB by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, SB, mat2, Matrix.mul_apply, Fin.sum_univ_two]]
    exact Matrix.PosSemidef.cfc_sqrt_sq_self hSB_psd
  have hcomm : A * B ≠ B * A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [A, B, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hB01 : B 0 1 ≠ 0 := by norm_num [B, mat2]
  have htrA : (cfc Real.sqrt A).trace = 3 := by
    rw [hcfcA]; norm_num [SA, mat2, Matrix.trace, Fin.sum_univ_two]
  have htrB : (cfc Real.sqrt B).trace = 6 := by
    rw [hcfcB]; norm_num [SB, mat2, Matrix.trace, Fin.sum_univ_two]
  exact ⟨A, B, hA, hB, hAB, hcomm, hB01, htrA, htrB, hA.trace_cfc_sqrt_mono hB hAB⟩

/-- **Concrete `Fin 2` witness for the weighted trace AM–GM inequality and variational infimum**:
exhibits non-diagonal, non-commuting complex PSD matrices `C, D` with
`2 * Re tr(cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)) = 16`, attained at
`Z₀ = [[2, 1], [1, 3 / 2]] > 0`, while `Z₁ = 1` gives strict inequality `16 < 23`. -/
theorem exists_weighted_trace_amgm_witness_finTwo :
    ∃ C D Z₀ Z₁ : Matrix (Fin 2) (Fin 2) ℂ,
      C.PosSemidef ∧ D.PosSemidef ∧ Z₀.PosDef ∧ Z₁.PosDef ∧
      C * D ≠ D * C ∧ D 0 1 ≠ 0 ∧
      2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace = 16 ∧
      Complex.re (C * Z₀).trace + Complex.re (D * Z₀⁻¹).trace = 16 ∧
      Complex.re (C * Z₁).trace + Complex.re (D * Z₁⁻¹).trace = 23 ∧
      sInf {x : ℝ | ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Z.PosDef ∧
        x = Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace} = 16 := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 4
  let D : Matrix (Fin 2) (Fin 2) ℂ := mat2 8 8 8 10
  let RC : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 2
  let S : Matrix (Fin 2) (Fin 2) ℂ := mat2 2 2 2 6
  let Z₀ : Matrix (Fin 2) (Fin 2) ℂ := mat2 2 1 1 (3 / 2)
  let Z₀_inv : Matrix (Fin 2) (Fin 2) ℂ := mat2 (3 / 4) (-1 / 2) (-1 / 2) 1
  have hRC_psd : RC.PosSemidef := by
    let R1 : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 0
    let R2 : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 0 0 1
    rw [show RC = R1ᴴ * R1 + R2ᴴ * R2 + R2ᴴ * R2 by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [RC, R1, R2, mat2, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num]
    exact ((posSemidef_conjTranspose_mul_self R1).add (posSemidef_conjTranspose_mul_self R2)).add
      (posSemidef_conjTranspose_mul_self R2)
  have hC : C.PosSemidef := by
    rw [show C = RCᴴ * RC by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [C, RC, mat2, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num]
    exact posSemidef_conjTranspose_mul_self RC
  have hD : D.PosSemidef := by
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := mat2 2 2 0 0
    let M2 : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 0 0 1
    rw [show D = M1ᴴ * M1 + M1ᴴ * M1 + M2ᴴ * M2 + M2ᴴ * M2 by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [D, M1, M2, mat2, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals norm_num]
    exact (((posSemidef_conjTranspose_mul_self M1).add (posSemidef_conjTranspose_mul_self M1)).add
      (posSemidef_conjTranspose_mul_self M2)).add (posSemidef_conjTranspose_mul_self M2)
  have hS_psd : S.PosSemidef := by
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 2 0 0
    let M2 : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 1
    let M3 : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 0 0 1
    rw [show S = M1ᴴ * M1 + M2ᴴ * M2 + M3ᴴ * M3 by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [S, M1, M2, M3, mat2, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals norm_num]
    exact ((posSemidef_conjTranspose_mul_self M1).add (posSemidef_conjTranspose_mul_self M2)).add
      (posSemidef_conjTranspose_mul_self M3)
  have hZ₀ : Z₀.PosDef := by
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 1 0 0
    let M2 : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 0
    rw [show Z₀ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (M1ᴴ * M1 + (1 / 2 : ℝ) • (M2ᴴ * M2)) by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [Z₀, M1, M2, mat2, Complex.ext_iff, Complex.real_smul, Matrix.mul_apply]
      all_goals norm_num]
    exact PosDef.add_posSemidef ((Matrix.PosDef.one (n := Fin 2) (R := ℂ)).smul (by norm_num))
      ((posSemidef_conjTranspose_mul_self M1).add
        ((posSemidef_conjTranspose_mul_self M2).smul (by norm_num)))
  have hcfcC : cfc Real.sqrt C = RC := by
    rw [show C = RC * RC by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [C, RC, mat2, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num]
    exact Matrix.PosSemidef.cfc_sqrt_sq_self hRC_psd
  have hcfc_sand : cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C) = S := by
    rw [hcfcC, show RC * D * RC = S * S by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [RC, D, S, mat2, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals norm_num]
    exact Matrix.PosSemidef.cfc_sqrt_sq_self hS_psd
  have hL : 2 * Complex.re (cfc Real.sqrt (cfc Real.sqrt C * D * cfc Real.sqrt C)).trace = 16 := by
    rw [hcfc_sand]
    simp [S, mat2, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hZ₀_inv : Z₀⁻¹ = Z₀_inv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [Z₀, Z₀_inv, mat2, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hatt : Complex.re (C * Z₀).trace + Complex.re (D * Z₀⁻¹).trace = 16 := by
    rw [hZ₀_inv]
    simp [C, D, Z₀, Z₀_inv, mat2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hstrict : Complex.re (C * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace +
      Complex.re (D * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹).trace = 23 := by
    simp [C, D, mat2, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hcomm : C * D ≠ D * C := by
    intro h
    have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
    simp [C, D, mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hD01 : D 0 1 ≠ 0 := by simp [D, mat2]
  have hsInf : sInf {x : ℝ | ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Z.PosDef ∧
      x = Complex.re (C * Z).trace + Complex.re (D * Z⁻¹).trace} = 16 := by
    rw [← hC.re_trace_cfc_sqrt_eq_sInf hD, hL]
  exact ⟨C, D, Z₀, 1, hC, hD, hZ₀, Matrix.PosDef.one, hcomm, hD01, hL, hatt, hstrict, hsInf⟩

end Witnesses

end Matrix
