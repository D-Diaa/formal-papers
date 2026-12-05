module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Biholomorphic Cayley Transform and Siegel Automorphy on Hermitian Tube Domains
This module formalizes A. Koranyi and J. A. Wolf's generalized Cayley transform
`c(Z) = i (I_r + Z) (I_r - Z)⁻¹` mapping the bounded matrix ball
`D_r = {Z ∈ M_r(ℂ) : I_r - Zᴴ Z > 0}` onto the Hermitian tube domain
`T_r = {W ∈ M_r(ℂ) : (2i)⁻¹ (W - Wᴴ) > 0}` for `U(r, r)` at genus `r ≥ 2`, together with
G. Shimura's fractional-linear action and Siegel automorphy cocycle `j(g, W) = det(C_g W + D_g)`.
## References
* A. Koranyi and J. A. Wolf, *Realization of Hermitian symmetric spaces as generalized
  half-planes*, Ann. of Math. (2) **81** (1965), 265-288, Theorem 4.6 and Section 6.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs, vol. 82, American Mathematical Society, 2000, Chapter I, Sections 3-4.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace RepresentationTheory.RealReductive.HermitianCayleyTube

/-! ### 1. Hermitian Cartesian Splitting, Matrix Ball, and Hermitian Tube Domain -/
/-- Polymorphic characteristic-zero decomposition of a square matrix over a star-field `K` into
its Hermitian part `2⁻¹ • (M + Mᴴ)` and skew-Hermitian part `2⁻¹ • (M - Mᴴ)`. -/
theorem hermitian_skewHermitian_decomp {r : ℕ} {K : Type*} [Field K] [StarRing K] [CharZero K]
    [TrivialStar K] (M : Matrix (Fin r) (Fin r) K) : ((2 : K)⁻¹ • (M + Mᴴ)).IsHermitian ∧ ((2 :
    K)⁻¹ • (M - Mᴴ))ᴴ = -((2 : K)⁻¹ • (M - Mᴴ)) ∧ (2 : K)⁻¹ • (M + Mᴴ) + (2 : K)⁻¹ • (M - Mᴴ) = M
    := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
  · rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, ← smul_neg, neg_sub]
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      (2 : K)⁻¹ * (M i j + Mᴴ i j) + (2 : K)⁻¹ * (M i j - Mᴴ i j)
        = ((2 : K) * (2 : K)⁻¹) * M i j := by ring
      _ = M i j := by rw [mul_inv_cancel₀ htwo, one_mul]

/-- The Hermitian real part `(1 / 2) (W + Wᴴ)` of an `r × r` complex matrix `W`. -/
noncomputable def hermRealPart {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (2 : ℂ)⁻¹ • (W + Wᴴ)

/-- The Hermitian imaginary part `(2i)⁻¹ (W - Wᴴ)` of an `r × r` complex matrix `W`. -/
noncomputable def hermImagPart {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (2 * Complex.I)⁻¹ • (W - Wᴴ)

/-- The two-point Hermitian tube kernel `(2i)⁻¹ (W₁ - W₂ᴴ)` on `M_r(ℂ)`. -/
noncomputable def twoPointKernel {r : ℕ} (W₁ W₂ : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin
    r) ℂ := (2 * Complex.I)⁻¹ • (W₁ - W₂ᴴ)

/-- The canonical basepoint `i I_r` of the Hermitian tube domain `T_r`. -/
noncomputable def tubeBasepoint (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)

/-- The Hermitian defect matrix `I_r - Zᴴ Z` measuring strict contractivity on `M_r(ℂ)`. -/
def ballDefect {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ := 1 - Zᴴ * Z

/-- Membership predicate `I_r - Zᴴ Z > 0` for the Koranyi-Wolf bounded matrix ball `D_r`. -/
def IsBallMatrix {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : Prop := (ballDefect Z).PosDef

/-- The bounded matrix ball `D_r = {Z ∈ M_r(ℂ) : I_r - Zᴴ Z > 0}` as a subset of `M_r(ℂ)`. -/
def ballMatrixSet (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℂ) := {Z | IsBallMatrix Z}

/-- Membership predicate `(2i)⁻¹ (W - Wᴴ) > 0` for the Hermitian tube domain `T_r`. -/
def IsTubeMatrix {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) : Prop := (hermImagPart W).PosDef

/-- The Hermitian tube domain `T_r = {W ∈ M_r(ℂ) : Im_Herm(W) > 0}` as a subset of `M_r(ℂ)`. -/
def tubeMatrixSet (r : ℕ) : Set (Matrix (Fin r) (Fin r) ℂ) := {W | IsTubeMatrix W}

/-- Conjugate-transpose symmetry `(twoPointKernel W₁ W₂)ᴴ = twoPointKernel W₂ W₁`. -/
theorem conjTranspose_twoPointKernel {r : ℕ} (W₁ W₂ : Matrix (Fin r) (Fin r) ℂ) : (twoPointKernel
    W₁ W₂)ᴴ = twoPointKernel W₂ W₁ ∧ twoPointKernel W₁ W₁ = hermImagPart W₁ := by
  have hstar : star ((2 * Complex.I : ℂ)⁻¹) = -(2 * Complex.I)⁻¹ := by
    simp only [Complex.star_def, map_inv₀, map_mul, RCLike.conj_ofNat, Complex.conj_I, mul_neg,
      inv_neg]
  refine ⟨?_, rfl⟩
  rw [twoPointKernel, twoPointKernel, Matrix.conjTranspose_smul, hstar, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]

/-- Hermitian symmetry of `hermRealPart W`, `hermImagPart W`, and `ballDefect Z`. -/
theorem isHermitian_parts_and_defect {r : ℕ} (W Z : Matrix (Fin r) (Fin r) ℂ) : (hermRealPart
    W).IsHermitian ∧ (hermImagPart W).IsHermitian ∧ (ballDefect Z).IsHermitian := by
  have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  refine ⟨?_, ?_, Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self Z)⟩
  · rw [hermRealPart, Matrix.IsHermitian, Matrix.conjTranspose_smul, hstar2,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · rw [Matrix.IsHermitian, ← (conjTranspose_twoPointKernel W W).2]
    exact (conjTranspose_twoPointKernel W W).1

/-- Exact Cartesian decomposition `W = Re_Herm(W) + i Im_Herm(W)` and component uniqueness. -/
theorem cartesian_splitting_unique {r : ℕ} (W X Y : Matrix (Fin r) (Fin r) ℂ) : hermRealPart W +
    Complex.I • hermImagPart W = W ∧ (X.IsHermitian → Y.IsHermitian → X + Complex.I • Y = W → X =
    hermRealPart W ∧ Y = hermImagPart W) := by
  have hI2 : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by field_simp
  have h2I : (2 * Complex.I : ℂ)⁻¹ * (2 * Complex.I) = 1 := by field_simp
  refine ⟨?_, fun hX hY hXY ↦ ?_⟩
  · ext i j
    simp only [hermRealPart, hermImagPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, ← mul_assoc, hI2]
    ring
  · have hWstar : Wᴴ = X - Complex.I • Y := by
      rw [← hXY, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX.eq, hY.eq,
        Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · ext i j
      rw [hermRealPart, hWstar, ← hXY]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · ext i j
      rw [hermImagPart, hWstar, ← hXY]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        Y i j = ((2 * Complex.I)⁻¹ * (2 * Complex.I)) * Y i j := by rw [h2I, one_mul]
        _ = (2 * Complex.I)⁻¹ * (X i j + Complex.I * Y i j - (X i j - Complex.I * Y i j)) := by
          ring

/-- The Hermitian imaginary part of `tubeBasepoint r = i I_r` is `I_r`. -/
@[scoped simp]
theorem hermImagPart_tubeBasepoint (r : ℕ) : hermImagPart (tubeBasepoint r) = 1 := by
  have hdiff : tubeBasepoint r - (tubeBasepoint r)ᴴ = (2 * Complex.I) • (1 : Matrix (Fin r) (Fin r)
      ℂ) := by
    rw [tubeBasepoint, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_I, neg_smul, sub_neg_eq_add, ← two_smul ℂ _, smul_smul]
  rw [hermImagPart, hdiff, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    one_smul]

/-- Basepoint properties for `0 ∈ D_r` and `i I_r ∈ T_r`. -/
theorem origin_and_basepoint_mem (r : ℕ) : (0 : Matrix (Fin r) (Fin r) ℂ) ∈ ballMatrixSet r ∧
    tubeBasepoint r ∈ tubeMatrixSet r ∧ ballDefect (0 : Matrix (Fin r) (Fin r) ℂ) = 1 ∧
    hermRealPart (tubeBasepoint r) = 0 := by
  have h0 : ballDefect (0 : Matrix (Fin r) (Fin r) ℂ) = 1 := by simp [ballDefect]
  have hre : hermRealPart (tubeBasepoint r) = 0 := by
    rw [hermRealPart, tubeBasepoint, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_I, neg_smul, add_neg_cancel, smul_zero]
  have h1 : (1 : Matrix (Fin r) (Fin r) ℂ).PosDef := Matrix.PosDef.one
  exact ⟨by simpa [ballMatrixSet, IsBallMatrix, h0] using h1,
    by simpa [tubeMatrixSet, IsTubeMatrix] using h1, h0, hre⟩

/-- Every `Z ∈ D_r` acts as a strict Euclidean `ℓ²`-contraction `‖Z v‖₂ < ‖v‖₂` on nonzero `v`. -/
theorem norm_mulVec_lt_of_isBallMatrix {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ} (hZ : IsBallMatrix Z)
    {v : EuclideanSpace ℂ (Fin r)} (hv : v ≠ 0) : ‖WithLp.toLp 2 (Z *ᵥ v.ofLp)‖ < ‖v‖ := by
  have hpos := hZ.re_dotProduct_pos (fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))
  have hexpand : star v.ofLp ⬝ᵥ (ballDefect Z *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ v.ofLp - star (Z *ᵥ
      v.ofLp) ⬝ᵥ (Z *ᵥ v.ofLp) := by
    rw [ballDefect, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have hnorm_eq : ∀ u : Fin r → ℂ, RCLike.re (star u ⬝ᵥ u) = ‖WithLp.toLp 2 u‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, RCLike.re_eq_complex_re, map_sum, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hexpand, map_sub, sub_pos, hnorm_eq, hnorm_eq] at hpos
  have hsq : ‖WithLp.toLp 2 (Z *ᵥ v.ofLp)‖ ^ 2 < ‖v‖ ^ 2 := by simpa [WithLp.toLp_ofLp] using hpos
  nlinarith [norm_nonneg (WithLp.toLp 2 (Z *ᵥ v.ofLp)), norm_nonneg v]

/-- For every `Z ∈ D_r`, `I_r ± Z` are nonsingular and `det(I_r - Zᴴ Z) > 0`. -/
theorem isUnit_det_one_sub_of_isBallMatrix {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ} (hZ :
    IsBallMatrix Z) : (∀ v : Fin r → ℂ, (1 - Z) *ᵥ v = 0 → v = 0) ∧ IsUnit (1 - Z).det ∧ IsUnit (1
    + Z).det ∧ 0 < (ballDefect Z).det := by
  have hno_fix : ∀ {M : Matrix (Fin r) (Fin r) ℂ}, IsBallMatrix M → ∀ v : Fin r → ℂ, (1 - M) *ᵥ v =
      0 → v = 0 := fun hM v hv ↦ by
    by_contra hne
    have hMv : _ *ᵥ v = v :=
      (sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using hv)).symm
    have hlt := norm_mulVec_lt_of_isBallMatrix hM (v := WithLp.toLp 2 v)
      (fun h0 ↦ hne (congrArg WithLp.ofLp h0))
    rw [WithLp.ofLp_toLp, hMv] at hlt
    exact lt_irrefl _ hlt
  have hnegZ : IsBallMatrix (-Z) := by
    simpa only [IsBallMatrix, ballDefect, Matrix.conjTranspose_neg, neg_mul_neg] using hZ
  have hinj_sub : Function.Injective (1 - Z).mulVec := fun u v huv ↦
    sub_eq_zero.mp (hno_fix hZ (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  have hinj_add : Function.Injective (1 + Z).mulVec := fun u v huv ↦ sub_eq_zero.mp
    (hno_fix hnegZ (u - v) (by rw [sub_neg_eq_add, Matrix.mulVec_sub, huv, sub_self]))
  exact ⟨hno_fix hZ,
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj_sub),
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj_add),
    hZ.det_pos⟩

/-- For every `W ∈ T_r`, `W + i I_r` is nonsingular and `det(Im_Herm(W)) > 0`. -/
theorem isUnit_det_add_of_isTubeMatrix {r : ℕ} {W : Matrix (Fin r) (Fin r) ℂ} (hW :
    IsTubeMatrix W) : (∀ v : Fin r → ℂ, (W + tubeBasepoint r) *ᵥ v = 0 → v = 0) ∧ IsUnit (W +
    tubeBasepoint r).det ∧ 0 < (hermImagPart W).det := by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hker : ∀ v : Fin r → ℂ, (W + tubeBasepoint r) *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    by_contra hne
    have hWv : W *ᵥ v = (-Complex.I) • v := by
      have hadd : W *ᵥ v + Complex.I • v = 0 := by
        simpa only [tubeBasepoint, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
          using hv
      exact (eq_neg_of_add_eq_zero_left hadd).trans (neg_smul Complex.I v).symm
    have hpos : 0 < RCLike.re (star v ⬝ᵥ (hermImagPart W *ᵥ v)) := hW.re_dotProduct_pos hne
    have hWstar : star v ⬝ᵥ (Wᴴ *ᵥ v) = Complex.I * (star v ⬝ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hWv, star_smul, Complex.star_def, map_neg,
        Complex.conj_I, neg_neg, smul_dotProduct, smul_eq_mul]
    have hcalc : star v ⬝ᵥ (hermImagPart W *ᵥ v) = -(star v ⬝ᵥ v) := by
      rw [hermImagPart, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, hWv,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, hWstar]
      calc
        (2 * Complex.I)⁻¹ * (-Complex.I * (star v ⬝ᵥ v) - Complex.I * (star v ⬝ᵥ v))
          = -(((2 * Complex.I)⁻¹ * (2 * Complex.I)) * (star v ⬝ᵥ v)) := by ring
        _ = -(star v ⬝ᵥ v) := by rw [inv_mul_cancel₀ hI, one_mul]
    have hnonneg : 0 ≤ RCLike.re (star v ⬝ᵥ v) := by
      simp only [dotProduct, Pi.star_apply, RCLike.re_eq_complex_re, map_sum, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖v i‖
    rw [hcalc, map_neg] at hpos
    linarith
  have hinj : Function.Injective (W + tubeBasepoint r).mulVec := fun u v huv ↦
    sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  exact ⟨hker,
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj), hW.det_pos⟩

/-! ### 2. Koranyi-Wolf Cayley Transform, Inverse Cayley Transform, and Kernel Identities -/
/-- The Koranyi-Wolf generalized Cayley transform `c(Z) = i (I_r + Z) (I_r - Z)⁻¹`. -/
noncomputable def cayleyMap {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Complex.I • ((1 + Z) * (1 - Z)⁻¹)

/-- The inverse Cayley transform `c⁻¹(W) = (W - i I_r) (W + i I_r)⁻¹`. -/
noncomputable def invCayleyMap {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (W - tubeBasepoint r) * (W + tubeBasepoint r)⁻¹

/-- Basepoint correspondence `c(0) = i I_r`, `c⁻¹(i I_r) = 0` and Cayley factor commutation. -/
theorem cayley_basepoint_and_comm {r : ℕ} (Z W : Matrix (Fin r) (Fin r) ℂ) : cayleyMap (0 : Matrix
    (Fin r) (Fin r) ℂ) = tubeBasepoint r ∧ invCayleyMap (tubeBasepoint r) = 0 ∧ (IsUnit (1 - Z).det
    → (1 + Z) * (1 - Z)⁻¹ = (1 - Z)⁻¹ * (1 + Z)) ∧ (IsUnit (W + tubeBasepoint r).det → (W -
    tubeBasepoint r) * (W + tubeBasepoint r)⁻¹ = (W + tubeBasepoint r)⁻¹ * (W - tubeBasepoint r))
    := by
  refine ⟨by simp [cayleyMap, tubeBasepoint], by simp [invCayleyMap], fun hZ ↦ ?_, fun hW ↦ ?_⟩
  · have hcomm : (1 - Z) * (1 + Z) = (1 + Z) * (1 - Z) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one]
      abel
    calc
      (1 + Z) * (1 - Z)⁻¹ = (1 - Z)⁻¹ * ((1 - Z) * (1 + Z)) * (1 - Z)⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hZ]
      _ = (1 - Z)⁻¹ * (1 + Z) := by
        rw [hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hZ]
  · have hcomm : (W + tubeBasepoint r) * (W - tubeBasepoint r) =
        (W - tubeBasepoint r) * (W + tubeBasepoint r) := by
      have hwb : W * tubeBasepoint r = tubeBasepoint r * W := by simp [tubeBasepoint]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, hwb]
      abel
    calc
      (W - tubeBasepoint r) * (W + tubeBasepoint r)⁻¹ =
          (W + tubeBasepoint r)⁻¹ * ((W + tubeBasepoint r) * (W - tubeBasepoint r)) *
            (W + tubeBasepoint r)⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hW]
      _ = (W + tubeBasepoint r)⁻¹ * (W - tubeBasepoint r) := by
        rw [hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hW]

/-- Two-point Koranyi-Wolf kernel identity
`twoPointKernel (cayleyMap Z₁) (cayleyMap Z₂) = ((1 - Z₂)⁻¹)ᴴ * (1 - Z₂ᴴ * Z₁) * (1 - Z₁)⁻¹`. -/
theorem twoPointKernel_cayleyMap {r : ℕ} {Z₁ Z₂ : Matrix (Fin r) (Fin r) ℂ} (hZ₁ : IsUnit (1 -
    Z₁).det) (hZ₂ : IsUnit (1 - Z₂).det) : twoPointKernel (cayleyMap Z₁) (cayleyMap Z₂) = ((1 -
    Z₂)⁻¹)ᴴ * (1 - Z₂ᴴ * Z₁) * (1 - Z₁)⁻¹ := by
  have hZ₂H : IsUnit (1 - Z₂ᴴ).det := by
    have hconj : (1 - Z₂ᴴ).det = star (1 - Z₂).det := by
      rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    exact hconj ▸ hZ₂.star
  have hinvH : ((1 - Z₂)⁻¹)ᴴ = (1 - Z₂ᴴ)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  have hmid : (1 - Z₂ᴴ) * (1 + Z₁) + (1 + Z₂ᴴ) * (1 - Z₁) = (2 : ℂ) • (1 - Z₂ᴴ * Z₁) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, two_smul]
    abel
  have hsum : (1 + Z₁) * (1 - Z₁)⁻¹ + (1 - Z₂ᴴ)⁻¹ * (1 + Z₂ᴴ) = (1 - Z₂ᴴ)⁻¹ * ((2 : ℂ) • (1 - Z₂ᴴ *
      Z₁)) * (1 - Z₁)⁻¹ := by
    calc
      (1 + Z₁) * (1 - Z₁)⁻¹ + (1 - Z₂ᴴ)⁻¹ * (1 + Z₂ᴴ)
        = (1 - Z₂ᴴ)⁻¹ * ((1 - Z₂ᴴ) * (1 + Z₁)) * (1 - Z₁)⁻¹ +
            (1 - Z₂ᴴ)⁻¹ * ((1 + Z₂ᴴ) * (1 - Z₁)) * (1 - Z₁)⁻¹ := by
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hZ₂H, Matrix.mul_assoc (1 - Z₂ᴴ)⁻¹,
            Matrix.mul_nonsing_inv_cancel_right _ _ hZ₁]
      _ = (1 - Z₂ᴴ)⁻¹ * ((2 : ℂ) • (1 - Z₂ᴴ * Z₁)) * (1 - Z₁)⁻¹ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, hmid]
  have hconjC : (cayleyMap Z₂)ᴴ = (-Complex.I) • ((1 - Z₂ᴴ)⁻¹ * (1 + Z₂ᴴ)) := by
    rw [cayleyMap, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_mul, hinvH, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
  have hscalar : (2 * Complex.I)⁻¹ * Complex.I * 2 = (1 : ℂ) := by field_simp
  rw [twoPointKernel, hconjC, cayleyMap, neg_smul, sub_neg_eq_add, ← smul_add, hsum,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, hinvH, hscalar, one_smul]

/-- Exact Koranyi-Wolf Hermitian kernel identity:
`hermImagPart (cayleyMap Z) = ((1 - Z)⁻¹)ᴴ * ballDefect Z * (1 - Z)⁻¹`. -/
theorem hermImagPart_cayleyMap {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ} (hZ : IsUnit (1 - Z).det) :
    hermImagPart (cayleyMap Z) = ((1 - Z)⁻¹)ᴴ * ballDefect Z * (1 - Z)⁻¹ := by
  rw [← (conjTranspose_twoPointKernel (cayleyMap Z) (cayleyMap Z)).2,
    twoPointKernel_cayleyMap hZ hZ, ballDefect]

/-- Dual inverse Cayley kernel identity:
`ballDefect (invCayleyMap W) = 4 • (((W + i I_r)⁻¹)ᴴ * hermImagPart W * (W + i I_r)⁻¹)`. -/
theorem ballDefect_invCayleyMap {r : ℕ} {W : Matrix (Fin r) (Fin r) ℂ} (hW : IsUnit (W +
    tubeBasepoint r).det) : ballDefect (invCayleyMap W) = (4 : ℂ) • (((W + tubeBasepoint r)⁻¹)ᴴ *
    hermImagPart W * (W + tubeBasepoint r)⁻¹) := by
  let P := W + tubeBasepoint r
  let M := W - tubeBasepoint r
  have hPH : IsUnit Pᴴ.det := Matrix.det_conjTranspose P ▸ hW.star
  have hinvH : (P⁻¹)ᴴ = Pᴴ⁻¹ := Matrix.conjTranspose_nonsing_inv P
  have hone : (1 : Matrix (Fin r) (Fin r) ℂ) = Pᴴ⁻¹ * (Pᴴ * P) * P⁻¹ := by
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hPH, Matrix.mul_nonsing_inv _ hW]
  have hprod : (invCayleyMap W)ᴴ * invCayleyMap W = Pᴴ⁻¹ * (Mᴴ * M) * P⁻¹ := by
    change (M * P⁻¹)ᴴ * (M * P⁻¹) = Pᴴ⁻¹ * (Mᴴ * M) * P⁻¹
    rw [Matrix.conjTranspose_mul, hinvH]
    simp only [Matrix.mul_assoc]
  have hmid : Pᴴ * P - Mᴴ * M = (-2 * Complex.I) • (W - Wᴴ) := by
    have hPH_eq : Pᴴ = Wᴴ - tubeBasepoint r := by
      simp [P, tubeBasepoint, Complex.conj_I, sub_eq_add_neg]
    have hMH_eq : Mᴴ = Wᴴ + tubeBasepoint r := by
      simp [M, tubeBasepoint, Complex.conj_I, sub_eq_add_neg]
    rw [hPH_eq, hMH_eq]
    dsimp only [P, M, tubeBasepoint]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hscalar : (4 : ℂ) * (2 * Complex.I)⁻¹ = -2 * Complex.I := by
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    apply mul_right_cancel₀ hI
    rw [mul_assoc, inv_mul_cancel₀ hI, mul_one]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [ballDefect, hprod, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, hmid, hermImagPart,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hinvH, hscalar]

/-- Resolvent identities for `cayleyMap Z ± i I_r` and `1 ± invCayleyMap W`. -/
theorem cayley_shift_identities {r : ℕ} (Z W : Matrix (Fin r) (Fin r) ℂ) : (IsUnit (1 - Z).det →
    cayleyMap Z + tubeBasepoint r = (2 * Complex.I) • (1 - Z)⁻¹ ∧ cayleyMap Z - tubeBasepoint r =
    (2 * Complex.I) • (Z * (1 - Z)⁻¹) ∧ IsUnit (cayleyMap Z + tubeBasepoint r).det) ∧ (IsUnit (W +
    tubeBasepoint r).det → 1 - invCayleyMap W = (2 * Complex.I) • (W + tubeBasepoint r)⁻¹ ∧ 1 +
    invCayleyMap W = (2 : ℂ) • (W * (W + tubeBasepoint r)⁻¹) ∧ IsUnit (1 - invCayleyMap W).det) :=
    by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨fun hZ ↦ ?_, fun hW ↦ ?_⟩
  · have htb : tubeBasepoint r = Complex.I • ((1 - Z) * (1 - Z)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hZ, tubeBasepoint]
    have hadd : cayleyMap Z + tubeBasepoint r = (2 * Complex.I) • (1 - Z)⁻¹ := by
      have hsum : (1 : Matrix (Fin r) (Fin r) ℂ) + Z + (1 - Z) = (2 : ℂ) • 1 := by
        rw [two_smul]
        abel
      rw [cayleyMap, htb, ← smul_add, ← Matrix.add_mul, hsum, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, mul_comm]
    have hsub : cayleyMap Z - tubeBasepoint r = (2 * Complex.I) • (Z * (1 - Z)⁻¹) := by
      have hdiff : (1 : Matrix (Fin r) (Fin r) ℂ) + Z - (1 - Z) = (2 : ℂ) • Z := by
        rw [two_smul]
        abel
      rw [cayleyMap, htb, ← smul_sub, ← Matrix.sub_mul, hdiff, Matrix.smul_mul, smul_smul, mul_comm]
    have hunit : IsUnit (cayleyMap Z + tubeBasepoint r).det := by
      rw [hadd, Matrix.det_smul, Fintype.card_fin]
      exact ((IsUnit.mk0 (2 * Complex.I) hI).pow r).mul (Matrix.isUnit_nonsing_inv_det _ hZ)
    exact ⟨hadd, hsub, hunit⟩
  · have hone : (1 : Matrix (Fin r) (Fin r) ℂ) =
        (W + tubeBasepoint r) * (W + tubeBasepoint r)⁻¹ := (Matrix.mul_nonsing_inv _ hW).symm
    have hsub : 1 - invCayleyMap W = (2 * Complex.I) • (W + tubeBasepoint r)⁻¹ := by
      rw [invCayleyMap]
      nth_rw 1 [hone]
      have hdiff : W + tubeBasepoint r - (W - tubeBasepoint r) = (2 * Complex.I) • (1 : Matrix (Fin
          r) (Fin r) ℂ) := by
        ext i j
        simp only [tubeBasepoint, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
      rw [← Matrix.sub_mul, hdiff, Matrix.smul_mul, Matrix.one_mul]
    have hadd : 1 + invCayleyMap W = (2 : ℂ) • (W * (W + tubeBasepoint r)⁻¹) := by
      rw [invCayleyMap]
      nth_rw 1 [hone]
      rw [← Matrix.add_mul, add_add_sub_cancel, ← two_smul ℂ W, Matrix.smul_mul]
    have hunit : IsUnit (1 - invCayleyMap W).det := by
      rw [hsub, Matrix.det_smul, Fintype.card_fin]
      exact ((IsUnit.mk0 (2 * Complex.I) hI).pow r).mul (Matrix.isUnit_nonsing_inv_det _ hW)
    exact ⟨hsub, hadd, hunit⟩

/-- Two-sided algebraic inversion `c⁻¹(c(Z)) = Z` and `c(c⁻¹(W)) = W`. -/
theorem cayley_left_right_inverse {r : ℕ} (Z W : Matrix (Fin r) (Fin r) ℂ) : (IsUnit (1 - Z).det →
    invCayleyMap (cayleyMap Z) = Z) ∧ (IsUnit (W + tubeBasepoint r).det → cayleyMap (invCayleyMap
    W) = W) := by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨fun hZ ↦ ?_, fun hW ↦ ?_⟩
  · obtain ⟨hadd, hsub, -⟩ := (cayley_shift_identities Z 0).1 hZ
    have hsmul_inv : ((2 * Complex.I) • (1 - Z)⁻¹)⁻¹ = (2 * Complex.I)⁻¹ • (1 - Z) :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hI, one_smul,
          Matrix.nonsing_inv_mul _ hZ])
    rw [invCayleyMap, hsub, hadd, hsmul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hI, one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZ, Matrix.mul_one]
  · obtain ⟨hsub, hadd, -⟩ := (cayley_shift_identities 0 W).2 hW
    have hsmul_inv : ((2 * Complex.I) • (W + tubeBasepoint r)⁻¹)⁻¹ =
        (2 * Complex.I)⁻¹ • (W + tubeBasepoint r) :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hI, one_smul,
          Matrix.nonsing_inv_mul _ hW])
    have hscalar : Complex.I * 2 * (2 * Complex.I)⁻¹ = (1 : ℂ) := by field_simp
    rw [cayleyMap, hadd, hsub, hsmul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW, Matrix.mul_one, hscalar, one_smul]

/-- Positivity equivalence `Z ∈ D_r ↔ IsUnit (1 - Z).det ∧ c(Z) ∈ T_r`, dual equivalence for `c⁻¹`,
and exact set bijection `Set.BijOn cayleyMap D_r T_r`. -/
theorem cayley_bijOn_ball_tube (r : ℕ) : (∀ Z : Matrix (Fin r) (Fin r) ℂ, IsBallMatrix Z ↔ IsUnit
    (1 - Z).det ∧ IsTubeMatrix (cayleyMap Z)) ∧ (∀ W : Matrix (Fin r) (Fin r) ℂ, IsTubeMatrix W →
    IsBallMatrix (invCayleyMap W)) ∧ Set.BijOn (cayleyMap (r := r)) (ballMatrixSet r)
    (tubeMatrixSet r) := by
  have hiff : ∀ Z : Matrix (Fin r) (Fin r) ℂ, IsBallMatrix Z ↔ IsUnit (1 - Z).det ∧ IsTubeMatrix
      (cayleyMap Z) := fun Z ↦ by
    refine ⟨fun hZ ↦ ?_, fun ⟨hunit, htube⟩ ↦ ?_⟩
    · have hunit : IsUnit (1 - Z).det := (isUnit_det_one_sub_of_isBallMatrix hZ).2.1
      have hinv_u : IsUnit ((1 - Z)⁻¹) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det _ hunit)
      rw [IsTubeMatrix, hermImagPart_cayleyMap hunit, ← Matrix.star_eq_conjTranspose]
      exact ⟨hunit, hinv_u.posDef_star_left_conjugate_iff.mpr hZ⟩
    · have hinv_u : IsUnit ((1 - Z)⁻¹) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det _ hunit)
      rw [IsTubeMatrix, hermImagPart_cayleyMap hunit, ← Matrix.star_eq_conjTranspose] at htube
      exact hinv_u.posDef_star_left_conjugate_iff.mp htube
  have hinv_mem : ∀ W : Matrix (Fin r) (Fin r) ℂ, IsTubeMatrix W → IsBallMatrix (invCayleyMap W) :=
      fun W hW ↦ by
    have hunit : IsUnit (W + tubeBasepoint r).det :=
      (isUnit_det_add_of_isTubeMatrix hW).2.1
    have hinv_u : IsUnit ((W + tubeBasepoint r)⁻¹) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det _ hunit)
    rw [IsBallMatrix, ballDefect_invCayleyMap hunit]
    have hconj : (((W + tubeBasepoint r)⁻¹)ᴴ * hermImagPart W * (W + tubeBasepoint r)⁻¹).PosDef :=
        by
      rw [← Matrix.star_eq_conjTranspose]
      exact hinv_u.posDef_star_left_conjugate_iff.mpr hW
    exact hconj.smul (a := (4 : ℂ)) (by norm_num)
  refine ⟨hiff, hinv_mem, fun Z hZ ↦ ((hiff Z).mp hZ).2, ?_, ?_⟩
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [← (cayley_left_right_inverse Z₁ 0).1 (((hiff Z₁).mp hZ₁).1), heq,
      (cayley_left_right_inverse Z₂ 0).1 (((hiff Z₂).mp hZ₂).1)]
  · exact fun W hW ↦ ⟨invCayleyMap W, hinv_mem W hW,
      (cayley_left_right_inverse 0 W).2 (isUnit_det_add_of_isTubeMatrix hW).2.1⟩

/-- Jacobian identity: `det(Im_Herm(c(Z))) = (normSq(det(I_r - Z)))⁻¹ * det(I_r - Zᴴ Z)`. -/
theorem det_hermImagPart_cayleyMap {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ} (hZ : IsUnit (1 - Z).det)
    : (hermImagPart (cayleyMap Z)).det = ((Complex.normSq (1 - Z).det : ℂ))⁻¹ * (ballDefect Z).det
    := by
  rw [hermImagPart_cayleyMap hZ, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Complex.star_def, map_inv₀, mul_right_comm,
    ← mul_inv, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### 3. Cayley Conjugation of `U(r, r)` and the Siegel Automorphy Cocycle -/
/-- The `2r × 2r` diagonal signature-(r, r) Hermitian form `J_ball = diag(I_r, -I_r)`. -/
def ballGramForm (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := Matrix.fromBlocks 1 0 0 (-1)

/-- The `2r × 2r` Hermitian symplectic tube form `J_tube = [0, -i I_r; i I_r, 0]`. -/
noncomputable def tubeGramForm (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  Matrix.fromBlocks 0 ((-Complex.I) • 1) (Complex.I • 1) 0

/-- The algebraic `2r × 2r` Cayley conjugation block matrix `C_r = [i I_r, i I_r; -I_r, I_r]`. -/
noncomputable def cayleyConjBlock (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  Matrix.fromBlocks (Complex.I • 1) (Complex.I • 1) (-1) 1

/-- The exact two-sided inverse `C_r⁻¹ = (1 / 2) C_rᴴ` of `cayleyConjBlock r`. -/
noncomputable def invConjBlock (r : ℕ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
  (2 : ℂ)⁻¹ • (cayleyConjBlock r)ᴴ

/-- Defining predicate `hᴴ * J_ball * h = J_ball` for the ball realization `U(r, r)_ball`. -/
def IsBallGroup {r : ℕ} (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Prop :=
  hᴴ * ballGramForm r * h = ballGramForm r

/-- Defining predicate `gᴴ * J_tube * g = J_tube` for the tube realization `U(r, r)_tube`. -/
def IsTubeGroup {r : ℕ} (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Prop :=
  gᴴ * tubeGramForm r * g = tubeGramForm r

/-- Both `ballGramForm r` and `tubeGramForm r` are Hermitian involutions (`Jᴴ = J` and `J² = 1`). -/
theorem gramForm_hermitian_involutive (r : ℕ) : (ballGramForm r).IsHermitian ∧ ballGramForm r *
    ballGramForm r = 1 ∧ (tubeGramForm r).IsHermitian ∧ tubeGramForm r * tubeGramForm r = 1 :=
  ⟨by simp [ballGramForm, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose],
   by simp [ballGramForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one],
   by simp [tubeGramForm, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Complex.conj_I],
   by simp [tubeGramForm, Matrix.fromBlocks_multiply, smul_smul, Matrix.fromBlocks_one]⟩

/-- Exact inversion `C_r * C_r⁻¹ = I_{2r} = C_r⁻¹ * C_r` and Gram-form intertwining. -/
theorem cayleyConjBlock_intertwine (r : ℕ) : cayleyConjBlock r * invConjBlock r = 1 ∧ invConjBlock
    r * cayleyConjBlock r = 1 ∧ cayleyConjBlock r * ballGramForm r * (cayleyConjBlock r)ᴴ = (2 : ℂ)
    • tubeGramForm r ∧ (cayleyConjBlock r)ᴴ * tubeGramForm r * cayleyConjBlock r = (2 : ℂ) •
    ballGramForm r := by
  have hCCstar : cayleyConjBlock r * (cayleyConjBlock r)ᴴ = (2 : ℂ) • 1 := by
    rw [cayleyConjBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp [smul_smul, two_smul]
  have hCstarC : (cayleyConjBlock r)ᴴ * cayleyConjBlock r = (2 : ℂ) • 1 := by
    rw [cayleyConjBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp [smul_smul, two_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [invConjBlock, Matrix.mul_smul, hCCstar, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [invConjBlock, Matrix.smul_mul, hCstarC, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [cayleyConjBlock, ballGramForm, tubeGramForm, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_inj]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
      Complex.star_def, Complex.conj_I, neg_smul, smul_neg, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, neg_neg, smul_smul, smul_zero,
      Complex.I_mul_I]
    refine ⟨by abel, ?_, ?_, by abel⟩
    · rw [← neg_smul, ← add_smul, ← neg_smul]
      congr 1
      ring
    · rw [← add_smul]
      congr 1
      ring
  · rw [cayleyConjBlock, ballGramForm, tubeGramForm, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_inj]
    simp [smul_smul, two_smul]

/-- Forward Cayley group conjugation `h ↦ C_r * h * C_r⁻¹` on `M_{2r}(ℂ)`. -/
noncomputable def cayleyGroupConj {r : ℕ} (h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Matrix
    (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := cayleyConjBlock r * h * invConjBlock r

/-- Inverse Cayley group conjugation `g ↦ C_r⁻¹ * g * C_r` on `M_{2r}(ℂ)`. -/
noncomputable def invGroupConj {r : ℕ} (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Matrix (Fin
    r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := invConjBlock r * g * cayleyConjBlock r

/-- Multiplicative submonoid `U(r, r)_ball` of `2r × 2r` matrices preserving `J_ball`. -/
def ballGroupSubmonoid (r : ℕ) : Submonoid (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) where
  carrier := {h | IsBallGroup h}
  one_mem' := by simp [IsBallGroup]
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    change (h₁ * h₂)ᴴ * ballGramForm r * (h₁ * h₂) = ballGramForm r
    have ha : (h₁ * h₂)ᴴ * ballGramForm r * (h₁ * h₂) = h₂ᴴ * (h₁ᴴ * ballGramForm r * h₁) * h₂ :=
        by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [ha, hh₁, hh₂]

/-- Multiplicative submonoid `U(r, r)_tube` of `2r × 2r` matrices preserving `J_tube`. -/
noncomputable def tubeGroupSubmonoid (r : ℕ) : Submonoid (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)
    where
  carrier := {g | IsTubeGroup g}
  one_mem' := by simp [IsTubeGroup]
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change (g₁ * g₂)ᴴ * tubeGramForm r * (g₁ * g₂) = tubeGramForm r
    have ha : (g₁ * g₂)ᴴ * tubeGramForm r * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * tubeGramForm r * g₁) * g₂ :=
        by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [ha, hg₁, hg₂]

/-- Cayley conjugation preserves `U(r, r)` membership and inverts `invGroupConj`. -/
theorem isTubeGroup_cayleyGroupConj_iff {r : ℕ} (h g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) :
    invGroupConj (cayleyGroupConj h) = h ∧ cayleyGroupConj (invGroupConj g) = g ∧ (IsTubeGroup
    (cayleyGroupConj h) ↔ IsBallGroup h) ∧ (IsBallGroup (invGroupConj g) ↔ IsTubeGroup g) := by
  obtain ⟨hCI, hIC, hJbt, hJtb⟩ := cayleyConjBlock_intertwine r
  have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  have hfour : (2 : ℂ)⁻¹ * 2⁻¹ * 2 * 2 = 1 := by norm_num
  have hleft : ∀ x : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ, invGroupConj (cayleyGroupConj x) = x
      := fun x ↦ by
    dsimp only [invGroupConj, cayleyGroupConj]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hIC, Matrix.one_mul, Matrix.mul_assoc, hIC,
      Matrix.mul_one]
  have hright : ∀ y : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ, cayleyGroupConj (invGroupConj y) =
      y := fun y ↦ by
    dsimp only [invGroupConj, cayleyGroupConj]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCI, Matrix.one_mul, Matrix.mul_assoc, hCI,
      Matrix.mul_one]
  have hfwd : ∀ x : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ, IsBallGroup x → IsTubeGroup
      (cayleyGroupConj x) := fun x hx ↦ by
    change (cayleyConjBlock r * x * ((2 : ℂ)⁻¹ • (cayleyConjBlock r)ᴴ))ᴴ * tubeGramForm r *
        (cayleyConjBlock r * x * ((2 : ℂ)⁻¹ • (cayleyConjBlock r)ᴴ)) = tubeGramForm r
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hstar2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have ha : cayleyConjBlock r * (xᴴ * (cayleyConjBlock r)ᴴ) * tubeGramForm r *
        (cayleyConjBlock r * x * (cayleyConjBlock r)ᴴ) =
        cayleyConjBlock r * (xᴴ * ((cayleyConjBlock r)ᴴ * tubeGramForm r * cayleyConjBlock r) * x) *
          (cayleyConjBlock r)ᴴ := by simp only [Matrix.mul_assoc]
    rw [ha, hJtb, Matrix.mul_smul, Matrix.smul_mul, hx, Matrix.mul_smul, Matrix.smul_mul, hJbt,
      smul_smul, smul_smul, hfour, one_smul]
  have hbwd : ∀ y : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ, IsTubeGroup y → IsBallGroup
      (invGroupConj y) := fun y hy ↦ by
    change (((2 : ℂ)⁻¹ • (cayleyConjBlock r)ᴴ) * y * cayleyConjBlock r)ᴴ * ballGramForm r *
        (((2 : ℂ)⁻¹ • (cayleyConjBlock r)ᴴ) * y * cayleyConjBlock r) = ballGramForm r
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hstar2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have ha : (cayleyConjBlock r)ᴴ * (yᴴ * cayleyConjBlock r) * ballGramForm r *
        ((cayleyConjBlock r)ᴴ * y * cayleyConjBlock r) =
        (cayleyConjBlock r)ᴴ *
          (yᴴ * (cayleyConjBlock r * ballGramForm r * (cayleyConjBlock r)ᴴ) * y) *
          cayleyConjBlock r := by simp only [Matrix.mul_assoc]
    rw [ha, hJbt, Matrix.mul_smul, Matrix.smul_mul, hy, Matrix.mul_smul, Matrix.smul_mul, hJtb,
      smul_smul, smul_smul, hfour, one_smul]
  exact ⟨hleft h, hright g, ⟨fun ht ↦ hleft h ▸ hbwd _ ht, hfwd h⟩,
    ⟨fun hb ↦ hright g ▸ hfwd _ hb, hbwd g⟩⟩

/-- Multiplicative isomorphism `U(r, r)_ball ≃* U(r, r)_tube` induced by Cayley conjugation. -/
noncomputable def cayleyGroupEquiv (r : ℕ) : ballGroupSubmonoid r ≃* tubeGroupSubmonoid r where
  toFun h := ⟨cayleyGroupConj h.1, ((isTubeGroup_cayleyGroupConj_iff h.1 0).2.2.1).mpr h.2⟩
  invFun g := ⟨invGroupConj g.1, ((isTubeGroup_cayleyGroupConj_iff 0 g.1).2.2.2).mpr g.2⟩
  left_inv h := Subtype.ext (isTubeGroup_cayleyGroupConj_iff h.1 0).1
  right_inv g := Subtype.ext (isTubeGroup_cayleyGroupConj_iff 0 g.1).2.1
  map_mul' h₁ h₂ := Subtype.ext <| by
    obtain ⟨-, hIC, -, -⟩ := cayleyConjBlock_intertwine r
    simp only [Submonoid.coe_mul, cayleyGroupConj]
    have ha : (cayleyConjBlock r * h₁.1 * invConjBlock r) *
        (cayleyConjBlock r * h₂.1 * invConjBlock r) =
        cayleyConjBlock r * h₁.1 * (invConjBlock r * cayleyConjBlock r) * h₂.1 * invConjBlock r :=
      by simp only [Matrix.mul_assoc]
    rw [ha, hIC, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

/-- Determinant preservation of `cayleyGroupEquiv r` and its inverse. -/
theorem cayleyGroupEquiv_det {r : ℕ} (h : ballGroupSubmonoid r) (g : tubeGroupSubmonoid r) :
    (cayleyGroupEquiv r h : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ).det = h.1.det ∧
    ((cayleyGroupEquiv r).symm g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ).det = g.1.det := by
  obtain ⟨hCI, hIC, -, -⟩ := cayleyConjBlock_intertwine r
  refine ⟨?_, ?_⟩
  · change (cayleyConjBlock r * h.1 * invConjBlock r).det = h.1.det
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hCI, Matrix.det_one,
      one_mul]
  · change (invConjBlock r * g.1 * cayleyConjBlock r).det = g.1.det
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hIC, Matrix.det_one,
      one_mul]

/-- Shimura symplectic block relations for `U(r, r)_tube` and group inversion. -/
theorem isTubeGroup_blocks_and_inv {r : ℕ} (A B C D : Matrix (Fin r) (Fin r) ℂ) (g : Matrix (Fin r
    ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : (IsTubeGroup (Matrix.fromBlocks A B C D) ↔ Aᴴ * C = Cᴴ * A ∧ Bᴴ *
    D = Dᴴ * B ∧ Aᴴ * D - Cᴴ * B = 1) ∧ (IsTubeGroup g → (tubeGramForm r * gᴴ * tubeGramForm r) * g
    = 1 ∧ g * (tubeGramForm r * gᴴ * tubeGramForm r) = 1 ∧ IsTubeGroup (tubeGramForm r * gᴴ *
    tubeGramForm r)) := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rw [IsTubeGroup, tubeGramForm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_smul]
    refine ⟨fun ⟨h11, h12, _, h22⟩ ↦ ?_, fun ⟨hAC, hBD, hAD⟩ ↦ ?_⟩
    · have hc11 : Cᴴ * A - Aᴴ * C = 0 := smul_right_injective _ Complex.I_ne_zero
        (by simpa only [smul_zero, smul_sub, sub_eq_add_neg, smul_add, smul_neg] using h11)
      have hc22 : Dᴴ * B - Bᴴ * D = 0 := smul_right_injective _ Complex.I_ne_zero
        (by simpa only [smul_zero, smul_sub, sub_eq_add_neg, smul_add, smul_neg] using h22)
      have hc12 : Aᴴ * D - Cᴴ * B = 1 := by
        apply smul_right_injective _ Complex.I_ne_zero
        dsimp only
        rw [smul_sub, ← neg_inj]
        convert h12 using 1
        abel
      exact ⟨(sub_eq_zero.mp hc11).symm, (sub_eq_zero.mp hc22).symm, hc12⟩
    · have hAD_H : Dᴴ * A - Bᴴ * C = 1 := by
        simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] using
          congrArg Matrix.conjTranspose hAD
      exact ⟨by rw [hAC, add_neg_cancel], by rw [← hAD, smul_sub, neg_sub, sub_eq_add_neg],
        by rw [← hAD_H, smul_sub, sub_eq_add_neg], by rw [hBD, add_neg_cancel]⟩
  · obtain ⟨-, -, hJH, hJ2⟩ := gramForm_hermitian_involutive r
    have hL : (tubeGramForm r * gᴴ * tubeGramForm r) * g = 1 := by
      have ha : (tubeGramForm r * gᴴ * tubeGramForm r) * g =
          tubeGramForm r * (gᴴ * tubeGramForm r * g) := by simp only [Matrix.mul_assoc]
      rw [ha, hg, hJ2]
    have hR : g * (tubeGramForm r * gᴴ * tubeGramForm r) = 1 := by
      rw [← Matrix.inv_eq_left_inv hL]
      exact Matrix.mul_nonsing_inv g (Matrix.isUnit_det_of_left_inverse hL)
    have hgJgH : g * tubeGramForm r * gᴴ = tubeGramForm r := by
      calc
        g * tubeGramForm r * gᴴ = (g * (tubeGramForm r * gᴴ * tubeGramForm r)) * tubeGramForm r :=
          by simp only [Matrix.mul_assoc, hJ2, Matrix.mul_one]
        _ = tubeGramForm r := by rw [hR, Matrix.one_mul]
    refine ⟨hL, hR, ?_⟩
    change (tubeGramForm r * gᴴ * tubeGramForm r)ᴴ * tubeGramForm r *
        (tubeGramForm r * gᴴ * tubeGramForm r) = tubeGramForm r
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hJH.eq]
    have ha : tubeGramForm r * (g * tubeGramForm r) * tubeGramForm r *
        (tubeGramForm r * gᴴ * tubeGramForm r) =
        tubeGramForm r * (g * (tubeGramForm r * (tubeGramForm r * tubeGramForm r)) * gᴴ) *
          tubeGramForm r := by simp only [Matrix.mul_assoc]
    rw [ha, hJ2, Matrix.mul_one, hgJgH, hJ2, Matrix.one_mul]

/-- Canonical matrix automorphy factor `M(g, W) = C_g W + D_g` on `M_r(ℂ)`. -/
def siegelFactor {r : ℕ} (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) (W : Matrix (Fin r) (Fin r)
    ℂ) : Matrix (Fin r) (Fin r) ℂ := g.toBlocks₂₁ * W + g.toBlocks₂₂

/-- Canonical scalar Siegel automorphy factor `j(g, W) = det(C_g W + D_g)` on `M_r(ℂ)`. -/
noncomputable def siegelCocycle {r : ℕ} (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) (W : Matrix
    (Fin r) (Fin r) ℂ) : ℂ := (siegelFactor g W).det

/-- Fractional-linear Siegel action `g · W = (A_g W + B_g) (C_g W + D_g)⁻¹` on `T_r`. -/
noncomputable def siegelAction {r : ℕ} (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) (W : Matrix
    (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ := (g.toBlocks₁₁ * W + g.toBlocks₁₂) *
    (siegelFactor g W)⁻¹

/-- Identity evaluation `1 · W = W` for the fractional-linear tube action. -/
@[scoped simp]
theorem siegelAction_one {r : ℕ} (W : Matrix (Fin r) (Fin r) ℂ) : siegelAction 1 W = W := by
  have hf : siegelFactor 1 W = 1 := by simp [siegelFactor, ← Matrix.fromBlocks_one]
  rw [siegelAction, hf, inv_one, Matrix.mul_one]
  simp [← Matrix.fromBlocks_one]

/-- Automorphy invertibility, two-point kernel transformation, and `T_r`-invariance. -/
theorem siegelAction_kernel_and_mem {r : ℕ} {g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} (hg :
    IsTubeGroup g) : (∀ W : Matrix (Fin r) (Fin r) ℂ, IsTubeMatrix W → IsUnit (siegelFactor g
    W).det ∧ siegelCocycle g W ≠ 0) ∧ (∀ W₁ W₂ : Matrix (Fin r) (Fin r) ℂ, IsTubeMatrix W₁ →
    IsTubeMatrix W₂ → twoPointKernel (siegelAction g W₁) (siegelAction g W₂) = ((siegelFactor g
    W₂)⁻¹)ᴴ * twoPointKernel W₁ W₂ * (siegelFactor g W₁)⁻¹) ∧ (∀ W : Matrix (Fin r) (Fin r) ℂ,
    IsTubeMatrix W → IsTubeMatrix (siegelAction g W)) := by
  have hraw : ∀ W₁ W₂ : Matrix (Fin r) (Fin r) ℂ, twoPointKernel W₁ W₂ = (2 * Complex.I)⁻¹ •
      ((siegelFactor g W₂)ᴴ * (g.toBlocks₁₁ * W₁ + g.toBlocks₁₂) - (g.toBlocks₁₁ * W₂ +
      g.toBlocks₁₂)ᴴ * siegelFactor g W₁) := fun W₁ W₂ ↦ by
    let F₁ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := Matrix.fromBlocks W₁ 0 1 0
    let F₂ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := Matrix.fromBlocks W₂ 0 1 0
    have hgF : ∀ U : Matrix (Fin r) (Fin r) ℂ, g * Matrix.fromBlocks U 0 1 0 = Matrix.fromBlocks
        (g.toBlocks₁₁ * U + g.toBlocks₁₂) 0 (siegelFactor g U) 0 := fun U ↦ by
      nth_rw 1 [← Matrix.fromBlocks_toBlocks g]
      simp [siegelFactor, Matrix.fromBlocks_multiply]
    have heq : ((g * F₂)ᴴ * tubeGramForm r * (g * F₁)).toBlocks₁₁ = (F₂ᴴ * tubeGramForm r *
        F₁).toBlocks₁₁ := by
      have hmid : (g * F₂)ᴴ * tubeGramForm r * (g * F₁) = F₂ᴴ * (gᴴ * tubeGramForm r * g) * F₁ :=
          by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hmid, hg]
    simp only [F₁, F₂, hgF, tubeGramForm, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, neg_smul,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.conjTranspose_one, Matrix.one_mul] at heq
    have hsub : (siegelFactor g W₂)ᴴ * (g.toBlocks₁₁ * W₁ + g.toBlocks₁₂) -
        (g.toBlocks₁₁ * W₂ + g.toBlocks₁₂)ᴴ * siegelFactor g W₁ = W₁ - W₂ᴴ :=
      smul_right_injective _ Complex.I_ne_zero
        (by simpa only [smul_sub, sub_eq_add_neg, smul_add, smul_neg] using heq)
    rw [hsub, twoPointKernel]
  have hunit : ∀ W : Matrix (Fin r) (Fin r) ℂ, IsTubeMatrix W → IsUnit (siegelFactor g W).det ∧
      siegelCocycle g W ≠ 0 := fun W hW ↦ by
    have hker : ∀ v : Fin r → ℂ, siegelFactor g W *ᵥ v = 0 → v = 0 := fun v hv ↦ by
      by_contra hne
      have hpos : 0 < RCLike.re (star v ⬝ᵥ (hermImagPart W *ᵥ v)) := hW.re_dotProduct_pos hne
      have hzero : star v ⬝ᵥ (hermImagPart W *ᵥ v) = 0 := by
        rw [← (conjTranspose_twoPointKernel W W).2, hraw W W, Matrix.smul_mulVec, Matrix.sub_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero,
          dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv, star_zero,
          zero_dotProduct, smul_zero]
      rw [hzero, map_zero] at hpos
      exact lt_irrefl _ hpos
    have hinj : Function.Injective (siegelFactor g W).mulVec := fun u v huv ↦
      sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
    have hu : IsUnit (siegelFactor g W).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    exact ⟨hu, hu.ne_zero⟩
  have htrans : ∀ W₁ W₂ : Matrix (Fin r) (Fin r) ℂ, IsTubeMatrix W₁ → IsTubeMatrix W₂ →
      twoPointKernel (siegelAction g W₁) (siegelAction g W₂) = ((siegelFactor g W₂)⁻¹)ᴴ *
      twoPointKernel W₁ W₂ * (siegelFactor g W₁)⁻¹ := by
    intro W₁ W₂ hW₁ hW₂
    have hu₁ : IsUnit (siegelFactor g W₁).det := (hunit W₁ hW₁).1
    have hu₂H : IsUnit (siegelFactor g W₂)ᴴ.det :=
      Matrix.det_conjTranspose (siegelFactor g W₂) ▸ ((hunit W₂ hW₂).1).star
    rw [hraw W₁ W₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_nonsing_inv,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul_cancel_left _ _ hu₂H, ← siegelAction]
    have ht₂ : (siegelFactor g W₂)ᴴ⁻¹ * ((g.toBlocks₁₁ * W₂ + g.toBlocks₁₂)ᴴ * siegelFactor g W₁) *
        (siegelFactor g W₁)⁻¹ = (siegelAction g W₂)ᴴ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu₁, siegelAction,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
    rw [ht₂, twoPointKernel]
  refine ⟨hunit, htrans, fun W hW ↦ ?_⟩
  have hinv_u : IsUnit ((siegelFactor g W)⁻¹) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det _ (hunit W hW).1)
  rw [IsTubeMatrix, ← (conjTranspose_twoPointKernel (siegelAction g W) (siegelAction g W)).2,
    htrans W W hW hW, (conjTranspose_twoPointKernel W W).2, ← Matrix.star_eq_conjTranspose]
  exact hinv_u.posDef_star_left_conjugate_iff.mpr hW

/-- Matrix and scalar Siegel 1-cocycle laws and group action associativity on `T_r`. -/
theorem siegelCocycle_and_action_mul {r : ℕ} {g₁ g₂ : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ} {W
    : Matrix (Fin r) (Fin r) ℂ} (hg₁ : IsTubeGroup g₁) (hg₂ : IsTubeGroup g₂) (hW : IsTubeMatrix W)
    : siegelCocycle 1 W = 1 ∧ siegelFactor (g₁ * g₂) W = siegelFactor g₁ (siegelAction g₂ W) *
    siegelFactor g₂ W ∧ siegelCocycle (g₁ * g₂) W = siegelCocycle g₁ (siegelAction g₂ W) *
    siegelCocycle g₂ W ∧ siegelAction (g₁ * g₂) W = siegelAction g₁ (siegelAction g₂ W) := by
  let Z0 : Matrix (Fin r) (Fin r) ℂ := 0
  have hf1 : siegelFactor 1 W = 1 := by simp [siegelFactor, ← Matrix.fromBlocks_one]
  have hg₁₂ : IsTubeGroup (g₁ * g₂) := (tubeGroupSubmonoid r).mul_mem hg₁ hg₂
  have hW₂ : IsTubeMatrix (siegelAction g₂ W) := (siegelAction_kernel_and_mem hg₂).2.2 W hW
  have hu₂ : IsUnit (siegelFactor g₂ W).det := ((siegelAction_kernel_and_mem hg₂).1 W hW).1
  have hu₁ : IsUnit (siegelFactor g₁ (siegelAction g₂ W)).det :=
    ((siegelAction_kernel_and_mem hg₁).1 _ hW₂).1
  have hu₁₂ : IsUnit (siegelFactor (g₁ * g₂) W).det :=
    ((siegelAction_kernel_and_mem hg₁₂).1 W hW).1
  have hlift : ∀ (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) (U : Matrix (Fin r) (Fin r) ℂ),
      IsUnit (siegelFactor g U).det → g * Matrix.fromBlocks U Z0 1 Z0 = Matrix.fromBlocks
      (siegelAction g U) Z0 1 Z0 * Matrix.fromBlocks (siegelFactor g U) Z0 Z0 Z0 := fun g U hu ↦ by
    have htop : g.toBlocks₁₁ * U + g.toBlocks₁₂ = siegelAction g U * siegelFactor g U := by
      rw [siegelAction, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g]
    simp only [Z0, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_one,
      Matrix.one_mul, htop]
    rfl
  have hprod : Matrix.fromBlocks (siegelAction (g₁ * g₂) W) Z0 1 Z0 * Matrix.fromBlocks
      (siegelFactor (g₁ * g₂) W) Z0 Z0 Z0 = Matrix.fromBlocks (siegelAction g₁ (siegelAction g₂ W))
      Z0 1 Z0 * Matrix.fromBlocks (siegelFactor g₁ (siegelAction g₂ W) * siegelFactor g₂ W) Z0 Z0
      Z0 := by
    rw [← hlift (g₁ * g₂) W hu₁₂, Matrix.mul_assoc, hlift g₂ W hu₂, ← Matrix.mul_assoc g₁,
      hlift g₁ (siegelAction g₂ W) hu₁, Matrix.mul_assoc]
    simp [Z0, Matrix.fromBlocks_multiply]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hprod
  simp only [Z0, Matrix.mul_zero, add_zero, Matrix.one_mul] at hprod
  have hM := hprod.2.2.1
  have htop := hprod.1
  rw [← hM] at htop
  refine ⟨by simp [siegelCocycle, hf1], hM, by simp only [siegelCocycle, hM, Matrix.det_mul], ?_⟩
  calc
    siegelAction (g₁ * g₂) W =
        siegelAction (g₁ * g₂) W * siegelFactor (g₁ * g₂) W * (siegelFactor (g₁ * g₂) W)⁻¹ := by
      rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu₁₂]
    _ = siegelAction g₁ (siegelAction g₂ W) := by
      rw [htop, Matrix.mul_nonsing_inv_cancel_right _ _ hu₁₂]

/-- Predicate `g ∈ U(r, r)_tube ∧ g · (i I_r) = i I_r` for the stabilizer of `i I_r`. -/
def IsCompactStab {r : ℕ} (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) : Prop :=
  IsTubeGroup g ∧ siegelAction g (tubeBasepoint r) = tubeBasepoint r

/-- Embedding `(K₁, K₂) ↦ C_r * diag(K₁, K₂) * C_r⁻¹` of `M_r(ℂ) × M_r(ℂ)` into `M_{2r}(ℂ)`. -/
noncomputable def compactBlockEmbed {r : ℕ} (K₁ K₂ : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r ⊕
    Fin r) (Fin r ⊕ Fin r) ℂ := cayleyGroupConj (Matrix.fromBlocks K₁ 0 0 K₂)

/-- Submonoid `Stab_{U(r, r)_tube}(i I_r)` of elements in `U(r, r)_tube` fixing `i I_r`. -/
noncomputable def tubeStabSubmonoid (r : ℕ) : Submonoid (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)
    where
  carrier := {g | IsCompactStab g}
  one_mem' := ⟨(tubeGroupSubmonoid r).one_mem, siegelAction_one (tubeBasepoint r)⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ :=
    ⟨(tubeGroupSubmonoid r).mul_mem hg₁.1 hg₂.1, by
      rw [(siegelCocycle_and_action_mul hg₁.1 hg₂.1 (origin_and_basepoint_mem r).2.1).2.2.2,
        hg₂.2, hg₁.2]⟩

/-- Block formula and factor recovery for `compactBlockEmbed K₁ K₂`. -/
theorem compactBlockEmbed_eq_fromBlocks {r : ℕ} (K₁ K₂ : Matrix (Fin r) (Fin r) ℂ) :
    compactBlockEmbed K₁ K₂ = Matrix.fromBlocks ((2 : ℂ)⁻¹ • (K₁ + K₂)) ((-(Complex.I / 2)) • (K₁ -
    K₂)) ((Complex.I / 2) • (K₁ - K₂)) ((2 : ℂ)⁻¹ • (K₁ + K₂)) ∧ (compactBlockEmbed K₁
    K₂).toBlocks₁₁ - Complex.I • (compactBlockEmbed K₁ K₂).toBlocks₂₁ = K₁ ∧ (compactBlockEmbed K₁
    K₂).toBlocks₂₂ + Complex.I • (compactBlockEmbed K₁ K₂).toBlocks₂₁ = K₂ := by
  have hblk : compactBlockEmbed K₁ K₂ = Matrix.fromBlocks ((2 : ℂ)⁻¹ • (K₁ + K₂)) ((-(Complex.I /
      2)) • (K₁ - K₂)) ((Complex.I / 2) • (K₁ - K₂)) ((2 : ℂ)⁻¹ • (K₁ + K₂)) := by
    rw [compactBlockEmbed, cayleyGroupConj, invConjBlock, cayleyConjBlock,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
      Complex.star_def, Complex.conj_I, neg_smul, smul_neg, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  refine ⟨hblk, ?_, ?_⟩
  · rw [hblk, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₁, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [hblk, Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₂₁, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Maximal compact characterization `Stab(i I_r) = U(r, r)_tube ∩ U(2r)` and block recovery. -/
theorem isCompactStab_iff_unitary_and_blocks {r : ℕ} (g : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)
    (K₁ K₂ : Matrix (Fin r) (Fin r) ℂ) : (IsCompactStab g ↔ IsTubeGroup g ∧ g ∈ Matrix.unitaryGroup
    (Fin r ⊕ Fin r) ℂ) ∧ (IsCompactStab g → g.toBlocks₁₁ - Complex.I • g.toBlocks₂₁ ∈
    Matrix.unitaryGroup (Fin r) ℂ ∧ g.toBlocks₂₂ + Complex.I • g.toBlocks₂₁ ∈ Matrix.unitaryGroup
    (Fin r) ℂ ∧ compactBlockEmbed (g.toBlocks₁₁ - Complex.I • g.toBlocks₂₁) (g.toBlocks₂₂ +
    Complex.I • g.toBlocks₂₁) = g) ∧ siegelFactor (compactBlockEmbed K₁ K₂) (tubeBasepoint r) = K₂
    := by
  have hfac_embed : ∀ U₁ U₂ : Matrix (Fin r) (Fin r) ℂ, siegelFactor (compactBlockEmbed U₁ U₂)
      (tubeBasepoint r) = U₂ := fun U₁ U₂ ↦ by
    rw [siegelFactor, (compactBlockEmbed_eq_fromBlocks U₁ U₂).1, Matrix.toBlocks_fromBlocks₂₁,
      Matrix.toBlocks_fromBlocks₂₂, tubeBasepoint, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hstab_decomp : ∀ x : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ, IsCompactStab x →
      x.toBlocks₁₁ - Complex.I • x.toBlocks₂₁ ∈ Matrix.unitaryGroup (Fin r) ℂ ∧ x.toBlocks₂₂ +
      Complex.I • x.toBlocks₂₁ ∈ Matrix.unitaryGroup (Fin r) ℂ ∧ compactBlockEmbed (x.toBlocks₁₁ -
      Complex.I • x.toBlocks₂₁) (x.toBlocks₂₂ + Complex.I • x.toBlocks₂₁) = x ∧ x ∈
      Matrix.unitaryGroup (Fin r ⊕ Fin r) ℂ := fun x ⟨hxG, hxS⟩ ↦ by
    have huM : IsUnit (siegelFactor x (tubeBasepoint r)).det :=
      ((siegelAction_kernel_and_mem hxG).1 _ (origin_and_basepoint_mem r).2.1).1
    have hAB : x.toBlocks₁₁ * tubeBasepoint r + x.toBlocks₁₂ = tubeBasepoint r * siegelFactor x
        (tubeBasepoint r) := by
      nth_rw 2 [← hxS]
      rw [siegelAction, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM, Matrix.mul_one]
    let h := invGroupConj x
    have hhG : IsBallGroup h := ((isTubeGroup_cayleyGroupConj_iff 0 x).2.2.2).mpr hxG
    have hh12 : h.toBlocks₁₂ = 0 := by
      have hx_eq : x = Matrix.fromBlocks x.toBlocks₁₁ x.toBlocks₁₂ x.toBlocks₂₁ x.toBlocks₂₂ :=
        (Matrix.fromBlocks_toBlocks x).symm
      change (invConjBlock r * x * cayleyConjBlock r).toBlocks₁₂ = 0
      rw [hx_eq, invConjBlock, cayleyConjBlock, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        Matrix.toBlocks_fromBlocks₁₂]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
        Complex.star_def, Complex.conj_I, neg_smul, smul_neg, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, smul_smul]
      simp only [tubeBasepoint, siegelFactor, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul] at hAB
      ext i j
      have hij := congrFun (congrFun hAB i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hij ⊢
      rw [eq_sub_of_add_eq' hij]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hh_blk : h = Matrix.fromBlocks h.toBlocks₁₁ 0 h.toBlocks₂₁ h.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks h]
      rw [hh12]
    have hh_g : (Matrix.fromBlocks h.toBlocks₁₁ 0 h.toBlocks₂₁ h.toBlocks₂₂)ᴴ * ballGramForm r *
        Matrix.fromBlocks h.toBlocks₁₁ 0 h.toBlocks₂₁ h.toBlocks₂₂ = ballGramForm r := by
      rw [← hh_blk]
      exact hhG
    rw [ballGramForm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hh_g
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul] at hh_g
    have hh22 : h.toBlocks₂₂ᴴ * h.toBlocks₂₂ = 1 := neg_inj.mp hh_g.2.2.2
    have hu2 : h.toBlocks₂₂ ∈ Matrix.unitaryGroup (Fin r) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hh22
    have hDD' : h.toBlocks₂₂ * h.toBlocks₂₂ᴴ = 1 :=
      Matrix.star_eq_conjTranspose h.toBlocks₂₂ ▸ Matrix.mem_unitaryGroup_iff.mp hu2
    have h21_zero : h.toBlocks₂₁ = 0 := by
      rw [← Matrix.one_mul h.toBlocks₂₁, ← hDD', Matrix.mul_assoc, neg_eq_zero.mp hh_g.2.2.1,
        Matrix.mul_zero]
    have hh11 : h.toBlocks₁₁ᴴ * h.toBlocks₁₁ = 1 := by
      simpa only [h21_zero, Matrix.conjTranspose_zero, Matrix.zero_mul, neg_zero, add_zero]
        using hh_g.1
    have hu1 : h.toBlocks₁₁ ∈ Matrix.unitaryGroup (Fin r) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hh11
    have hx_emb : compactBlockEmbed h.toBlocks₁₁ h.toBlocks₂₂ = x := by
      have hh_diag : h = Matrix.fromBlocks h.toBlocks₁₁ 0 0 h.toBlocks₂₂ := by
        nth_rw 1 [hh_blk]
        rw [h21_zero]
      rw [compactBlockEmbed, ← hh_diag]
      exact (isTubeGroup_cayleyGroupConj_iff 0 x).2.1
    have hx_unit : x ∈ Matrix.unitaryGroup (Fin r ⊕ Fin r) ℂ := by
      rw [← hx_emb, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, compactBlockEmbed,
        cayleyGroupConj, invConjBlock]
      have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      have hCC : cayleyConjBlock r * (cayleyConjBlock r)ᴴ = (2 : ℂ) • 1 := by
        simpa [invConjBlock, Matrix.mul_smul, inv_smul_eq_iff₀ (two_ne_zero (α := ℂ))]
          using (cayleyConjBlock_intertwine r).1
      have hCstarC : (cayleyConjBlock r)ᴴ * cayleyConjBlock r = (2 : ℂ) • 1 := by
        simpa [invConjBlock, Matrix.smul_mul, inv_smul_eq_iff₀ (two_ne_zero (α := ℂ))]
          using (cayleyConjBlock_intertwine r).2.1
      have hdiag_u : (Matrix.fromBlocks h.toBlocks₁₁ 0 0 h.toBlocks₂₂)ᴴ * Matrix.fromBlocks
          h.toBlocks₁₁ 0 0 h.toBlocks₂₂ = 1 := by
        rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
          Matrix.fromBlocks_inj]
        simp [hh11, hh22]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, hstar2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have ha : cayleyConjBlock r * ((Matrix.fromBlocks h.toBlocks₁₁ 0 0 h.toBlocks₂₂)ᴴ *
          (cayleyConjBlock r)ᴴ) * (cayleyConjBlock r * Matrix.fromBlocks h.toBlocks₁₁ 0 0
          h.toBlocks₂₂ * (cayleyConjBlock r)ᴴ) = cayleyConjBlock r * ((Matrix.fromBlocks
          h.toBlocks₁₁ 0 0 h.toBlocks₂₂)ᴴ * ((cayleyConjBlock r)ᴴ * cayleyConjBlock r) *
          Matrix.fromBlocks h.toBlocks₁₁ 0 0 h.toBlocks₂₂) * (cayleyConjBlock r)ᴴ := by
        simp only [Matrix.mul_assoc]
      have hfour : (2 : ℂ)⁻¹ * 2⁻¹ * 2 * 2 = 1 := by norm_num
      rw [ha, hCstarC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hdiag_u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hCC, smul_smul, smul_smul, hfour, one_smul]
    obtain ⟨-, hrec1, hrec2⟩ := compactBlockEmbed_eq_fromBlocks h.toBlocks₁₁ h.toBlocks₂₂
    rw [hx_emb] at hrec1 hrec2
    exact ⟨hrec1.symm ▸ hu1, hrec2.symm ▸ hu2, by rw [hrec1, hrec2, hx_emb], hx_unit⟩
  refine ⟨⟨fun hs ↦ ⟨hs.1, (hstab_decomp g hs).2.2.2⟩, fun ⟨hgT, hgU⟩ ↦ ⟨hgT, ?_⟩⟩,
    fun hs ↦ ⟨(hstab_decomp g hs).1, (hstab_decomp g hs).2.1, (hstab_decomp g hs).2.2.1⟩,
    hfac_embed K₁ K₂⟩
  have hcommJ : g * tubeGramForm r = tubeGramForm r * g := by
    calc
      g * tubeGramForm r = g * (gᴴ * tubeGramForm r * g) := by nth_rw 1 [← hgT]
      _ = (g * star g) * tubeGramForm r * g := by
        simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = tubeGramForm r * g := by rw [Matrix.mem_unitaryGroup_iff.mp hgU, Matrix.one_mul]
  conv_lhs at hcommJ => rw [← Matrix.fromBlocks_toBlocks g]
  conv_rhs at hcommJ => rw [← Matrix.fromBlocks_toBlocks g]
  rw [tubeGramForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at hcommJ
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, neg_smul] at hcommJ
  have hAD : g.toBlocks₁₁ = g.toBlocks₂₂ :=
    smul_right_injective _ Complex.I_ne_zero hcommJ.2.2.1.symm
  have hBC : g.toBlocks₁₂ = -g.toBlocks₂₁ :=
    smul_right_injective _ Complex.I_ne_zero (by simpa only [smul_neg] using hcommJ.1)
  have huM : IsUnit (siegelFactor g (tubeBasepoint r)).det :=
    ((siegelAction_kernel_and_mem hgT).1 _ (origin_and_basepoint_mem r).2.1).1
  have hnum : g.toBlocks₁₁ * tubeBasepoint r + g.toBlocks₁₂ = Complex.I • siegelFactor g
      (tubeBasepoint r) := by
    simp only [hAD, hBC, siegelFactor, tubeBasepoint, Matrix.mul_smul, Matrix.mul_one, smul_add,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  rw [siegelAction, hnum, Matrix.smul_mul, Matrix.mul_nonsing_inv _ huM, tubeBasepoint]

/-- Multiplicative isomorphism `U(r) × U(r) ≃* Stab_{U(r, r)_tube}(i I_r)`. -/
noncomputable def compactStabEquiv (r : ℕ) : Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup
    (Fin r) ℂ ≃* tubeStabSubmonoid r where
  toFun p := ⟨compactBlockEmbed p.1.1 p.2.1, by
    have hball : IsBallGroup (Matrix.fromBlocks p.1.1 0 0 p.2.1) := by
      have h1u := Matrix.mem_unitaryGroup_iff'.mp p.1.2
      have h2u := Matrix.mem_unitaryGroup_iff'.mp p.2.2
      rw [Matrix.star_eq_conjTranspose] at h1u h2u
      rw [IsBallGroup, ballGramForm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
      simp [h1u, h2u]
    refine ⟨((isTubeGroup_cayleyGroupConj_iff _ 0).2.2.1).mpr hball, ?_⟩
    have hfac := (isCompactStab_iff_unitary_and_blocks 0 p.1.1 p.2.1).2.2
    have hnum : (compactBlockEmbed p.1.1 p.2.1).toBlocks₁₁ * tubeBasepoint r + (compactBlockEmbed
        p.1.1 p.2.1).toBlocks₁₂ = Complex.I • p.2.1 := by
      rw [(compactBlockEmbed_eq_fromBlocks p.1.1 p.2.1).1, Matrix.toBlocks_fromBlocks₁₁,
        Matrix.toBlocks_fromBlocks₁₂, tubeBasepoint, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [siegelAction, hfac, hnum, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ (Matrix.UnitaryGroup.det_isUnit p.2), tubeBasepoint]⟩
  invFun g :=
    (⟨g.1.toBlocks₁₁ - Complex.I • g.1.toBlocks₂₁,
        ((isCompactStab_iff_unitary_and_blocks g.1 0 0).2.1 g.2).1⟩,
     ⟨g.1.toBlocks₂₂ + Complex.I • g.1.toBlocks₂₁,
        ((isCompactStab_iff_unitary_and_blocks g.1 0 0).2.1 g.2).2.1⟩)
  left_inv p := Prod.ext (Subtype.ext (compactBlockEmbed_eq_fromBlocks p.1.1 p.2.1).2.1)
    (Subtype.ext (compactBlockEmbed_eq_fromBlocks p.1.1 p.2.1).2.2)
  right_inv g := Subtype.ext (((isCompactStab_iff_unitary_and_blocks g.1 0 0).2.1 g.2).2.2)
  map_mul' p q := Subtype.ext <| by
    obtain ⟨_, hIC, _, -⟩ := cayleyConjBlock_intertwine r
    simp only [Submonoid.coe_mul, Prod.fst_mul, Prod.snd_mul, compactBlockEmbed, cayleyGroupConj]
    have hblk : Matrix.fromBlocks (p.1.1 * q.1.1) 0 0 (p.2.1 * q.2.1) = Matrix.fromBlocks p.1.1 0 0
        p.2.1 * Matrix.fromBlocks q.1.1 0 0 q.2.1 := by
      simp [Matrix.fromBlocks_multiply]
    have ha : (cayleyConjBlock r * Matrix.fromBlocks p.1.1 0 0 p.2.1 * invConjBlock r) *
        (cayleyConjBlock r * Matrix.fromBlocks q.1.1 0 0 q.2.1 * invConjBlock r) =
        cayleyConjBlock r * Matrix.fromBlocks p.1.1 0 0 p.2.1 *
          (invConjBlock r * cayleyConjBlock r) *
          Matrix.fromBlocks q.1.1 0 0 q.2.1 * invConjBlock r := by simp only [Matrix.mul_assoc]
    rw [hblk, ha, hIC, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

/-- Basepoint Siegel cocycle and full determinant for `compactStabEquiv r`. -/
theorem compactStabEquiv_cocycle {r : ℕ} (K₁ K₂ : Matrix.unitaryGroup (Fin r) ℂ) :
    ((compactStabEquiv r (K₁, K₂) : tubeStabSubmonoid r) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r)
    ℂ) ∈ Matrix.unitaryGroup (Fin r ⊕ Fin r) ℂ ∧ siegelCocycle ((compactStabEquiv r (K₁, K₂) :
    tubeStabSubmonoid r) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) (tubeBasepoint r) = K₂.1.det ∧
    ((compactStabEquiv r (K₁, K₂) : tubeStabSubmonoid r) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r)
    ℂ).det = K₁.1.det * K₂.1.det := by
  have hstab := (compactStabEquiv r (K₁, K₂)).2
  obtain ⟨hCI, -, -, -⟩ := cayleyConjBlock_intertwine r
  have hcoc : siegelCocycle ((compactStabEquiv r (K₁, K₂) : tubeStabSubmonoid r) : Matrix (Fin r ⊕
      Fin r) (Fin r ⊕ Fin r) ℂ) (tubeBasepoint r) = K₂.1.det := by
    change siegelCocycle (compactBlockEmbed K₁.1 K₂.1) (tubeBasepoint r) = K₂.1.det
    rw [siegelCocycle, (isCompactStab_iff_unitary_and_blocks 0 K₁.1 K₂.1).2.2]
  refine ⟨((isCompactStab_iff_unitary_and_blocks _ 0 0).1.mp hstab).2, hcoc, ?_⟩
  change (cayleyConjBlock r * Matrix.fromBlocks K₁.1 0 0 K₂.1 * invConjBlock r).det =
    K₁.1.det * K₂.1.det
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hCI, Matrix.det_one,
    one_mul, Matrix.det_fromBlocks_zero₂₁]

/-! ### 4. Paired Realizations (`r = 2, 3, 4`) and Boundary Pole Sharpness -/
/-- Paired matrix-ball and Hermitian-tube realization with a nonzero contraction probe vector. -/
structure CayleyTubePair where
  /-- Matrix genus `r` of the bounded matrix ball and Hermitian tube domain. -/
  genus : ℕ
  /-- Point `Z` in the `genus × genus` complex matrix ring representing a ball element. -/
  ballMat : Matrix (Fin genus) (Fin genus) ℂ
  /-- Point `W` in the `genus × genus` complex matrix ring representing its Cayley image. -/
  tubeMat : Matrix (Fin genus) (Fin genus) ℂ
  /-- Nonzero probe vector in `ℂ^genus` exhibiting strict Euclidean contraction. -/
  probeVec : Fin genus → ℂ

/-- Validity predicate for `CayleyTubePair` at genus `r ≥ 2`. -/
def IsCayleyPair (P : CayleyTubePair) : Prop :=
  2 ≤ P.genus ∧ IsBallMatrix P.ballMat ∧ P.tubeMat = cayleyMap P.ballMat ∧ P.probeVec ≠ 0

/-- Explicit `U(r, r)_tube` orbit realization with Siegel automorphy value. -/
structure SiegelTubeOrbit where
  /-- Matrix genus `r` of the Hermitian tube domain. -/
  genus : ℕ
  /-- Block `2r × 2r` matrix representing an element `g ∈ U(r, r)_tube`. -/
  groupMat : Matrix (Fin genus ⊕ Fin genus) (Fin genus ⊕ Fin genus) ℂ
  /-- Source matrix `W` in the Hermitian tube domain `T_r`. -/
  sourceTube : Matrix (Fin genus) (Fin genus) ℂ
  /-- Transformed matrix `g · W` in the Hermitian tube domain `T_r`. -/
  targetTube : Matrix (Fin genus) (Fin genus) ℂ
  /-- Scalar Siegel automorphy value `j(g, W) = det(C_g W + D_g)`. -/
  cocycleVal : ℂ

/-- Validity predicate for `SiegelTubeOrbit`. -/
def IsSiegelOrbit (S : SiegelTubeOrbit) : Prop :=
  IsTubeGroup S.groupMat ∧ IsTubeMatrix S.sourceTube ∧
    S.targetTube = siegelAction S.groupMat S.sourceTube ∧
    S.cocycleVal = siegelCocycle S.groupMat S.sourceTube

/-- Inverse Cayley recovery, `ℓ²`-contraction, target membership, and nonzero cocycle. -/
theorem pair_and_orbit_consequences (P : CayleyTubePair) (S : SiegelTubeOrbit) : (IsCayleyPair P →
    IsTubeMatrix P.tubeMat ∧ invCayleyMap P.tubeMat = P.ballMat ∧ ‖WithLp.toLp 2 (P.ballMat *ᵥ
    P.probeVec)‖ < ‖WithLp.toLp 2 P.probeVec‖) ∧ (IsSiegelOrbit S → IsTubeMatrix S.targetTube ∧
    S.cocycleVal ≠ 0 ∧ IsUnit (siegelFactor S.groupMat S.sourceTube).det) := by
  refine ⟨fun ⟨_, hball, htube_eq, hvec⟩ ↦ ?_, fun ⟨hg, hsrc, htgt, hcoc⟩ ↦ ?_⟩
  · have hunit : IsUnit (1 - P.ballMat).det := (isUnit_det_one_sub_of_isBallMatrix hball).2.1
    have hlt := norm_mulVec_lt_of_isBallMatrix hball (v := WithLp.toLp 2 P.probeVec)
      (fun h0 ↦ hvec (congrArg WithLp.ofLp h0))
    exact ⟨htube_eq ▸ ((cayley_bijOn_ball_tube P.genus).1 P.ballMat).mp hball |>.2,
      htube_eq ▸ (cayley_left_right_inverse P.ballMat 0).1 hunit,
      by simpa only [WithLp.ofLp_toLp] using hlt⟩
  · have hker := siegelAction_kernel_and_mem hg
    exact ⟨htgt ▸ hker.2.2 S.sourceTube hsrc, hcoc ▸ (hker.1 S.sourceTube hsrc).2,
      (hker.1 S.sourceTube hsrc).1⟩

/-- Non-scalar off-diagonal ball matrix `[1/2, 1/4; 0, 1/3] ∈ D_2` with distinct eigenvalues. -/
noncomputable def ballMatTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), 1 / 4], ![0, 1 / 3]]

/-- Non-scalar tube matrix `[3i, (3/2)i; 0, 2i] = c(ballMatTwo) ∈ T_2`. -/
noncomputable def tubeMatTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![3 * Complex.I, (3 / 2 : ℂ) * Complex.I], ![0, 2 * Complex.I]]

/-- Non-scalar off-diagonal ball matrix at genus `r = 3` with distinct eigenvalues. -/
noncomputable def ballMatThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), 1 / 4, 0], ![0, 1 / 3, 0], ![0, 0, -1 / 2]]

/-- Non-scalar tube matrix `c(ballMatThree) ∈ T_3` at genus `r = 3`. -/
noncomputable def tubeMatThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![3 * Complex.I, (3 / 2 : ℂ) * Complex.I, 0], ![0, 2 * Complex.I, 0],
    ![0, 0, (1 / 3 : ℂ) * Complex.I]]

/-- Non-scalar off-diagonal ball matrix at genus `r = 4` with distinct nonzero eigenvalues. -/
noncomputable def ballMatFour : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), 1 / 4, 0, 0], ![0, 1 / 3, 0, 0], ![0, 0, -1 / 2, 1 / 4],
    ![0, 0, 0, -1 / 4]]

/-- Non-scalar tube matrix `c(ballMatFour) ∈ T_4` at genus `r = 4`. -/
noncomputable def tubeMatFour : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![3 * Complex.I, (3 / 2 : ℂ) * Complex.I, 0, 0], ![0, 2 * Complex.I, 0, 0],
    ![0, 0, (1 / 3 : ℂ) * Complex.I, (4 / 15 : ℂ) * Complex.I],
    ![0, 0, 0, (3 / 5 : ℂ) * Complex.I]]

/-- Genus-`2` ground producer of `CayleyTubePair`. -/
noncomputable def pairRankTwo : CayleyTubePair :=
  ⟨2, ballMatTwo, tubeMatTwo, ![(1 : ℂ), 2 * Complex.I]⟩

/-- Genus-`3` ground producer of `CayleyTubePair`. -/
noncomputable def pairRankThree : CayleyTubePair :=
  ⟨3, ballMatThree, tubeMatThree, ![(1 : ℂ), 2 * Complex.I, -1 + Complex.I]⟩

/-- Genus-`4` ground producer of `CayleyTubePair`. -/
noncomputable def pairRankFour : CayleyTubePair :=
  ⟨4, ballMatFour, tubeMatFour, ![(1 : ℂ), 2 * Complex.I, -1 + Complex.I, 3]⟩

/-- Non-diagonal genus-`2` element `[S_2, -I_2; I_2, 0] ∈ U(2, 2)_tube` with Hermitian `S_2`. -/
noncomputable def tubeGroupTwo : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (Matrix.of ![![(1 : ℂ), Complex.I], ![-Complex.I, 2]]) (-1) 1 0

/-- Non-diagonal genus-`2` element `C_2⁻¹ * tubeGroupTwo * C_2 ∈ U(2, 2)_ball`. -/
noncomputable def ballGroupTwo : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  invGroupConj tubeGroupTwo

/-- Non-scalar genus-`2` compact stabilizer element in `Stab_{U(2, 2)_tube}(i I_2)`. -/
noncomputable def compactStabTwo : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  compactBlockEmbed (Matrix.of ![![(0 : ℂ), 1], ![1, 0]])
    (Matrix.of ![![Complex.I, 0], ![0, -1]])

/-- Genus-`2` ground producer of `SiegelTubeOrbit` with `cocycleVal = -6`. -/
noncomputable def orbitRankTwo : SiegelTubeOrbit :=
  ⟨2, tubeGroupTwo, tubeMatTwo,
    Matrix.of ![![1 + (1 / 3 : ℂ) * Complex.I, (3 / 4 : ℂ) * Complex.I],
      ![-Complex.I, 2 + (1 / 2 : ℂ) * Complex.I]], -6⟩

/-- Genus-`3` ground producer of `SiegelTubeOrbit` with `cocycleVal = -2i`. -/
noncomputable def orbitRankThree : SiegelTubeOrbit :=
  ⟨3, Matrix.fromBlocks (Matrix.of ![![(1 : ℂ), Complex.I, 0], ![-Complex.I, 2, 1], ![0, 1, 3]])
      (-1) 1 0, tubeMatThree,
    Matrix.of ![![1 + (1 / 3 : ℂ) * Complex.I, (3 / 4 : ℂ) * Complex.I, 0],
      ![-Complex.I, 2 + (1 / 2 : ℂ) * Complex.I, 1], ![0, 1, 3 + 3 * Complex.I]],
    -(2 * Complex.I)⟩

/-- Genus-`4` ground producer of `SiegelTubeOrbit` with `cocycleVal = 6 / 5`. -/
noncomputable def orbitRankFour : SiegelTubeOrbit :=
  ⟨4, Matrix.fromBlocks (Matrix.of ![![(1 : ℂ), Complex.I, 0, 0], ![-Complex.I, 2, 1, 0],
      ![0, 1, 3, -Complex.I], ![0, 0, Complex.I, 4]]) (-1) 1 0, tubeMatFour,
    Matrix.of ![![1 + (1 / 3 : ℂ) * Complex.I, (3 / 4 : ℂ) * Complex.I, 0, 0],
      ![-Complex.I, 2 + (1 / 2 : ℂ) * Complex.I, 1, 0],
      ![0, 1, 3 + 3 * Complex.I, -(7 / 3 : ℂ) * Complex.I],
      ![0, 0, Complex.I, 4 + (5 / 3 : ℂ) * Complex.I]], 6 / 5⟩

/-- Genus-`2` boundary pole matrix `diag(1, 0) ∈ cl(D_2) \ D_2`. -/
def poleMatTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![0, 0]]

/-- Ground verification of `ballMatTwo`, `tubeMatTwo`, and `pairRankTwo` at genus `r = 2`. -/
theorem pairRankTwo_valid : IsBallMatrix ballMatTwo ∧ IsTubeMatrix tubeMatTwo ∧ IsCayleyPair
    pairRankTwo ∧ ‖WithLp.toLp 2 (pairRankTwo.ballMat *ᵥ pairRankTwo.probeVec)‖ <
    ‖WithLp.toLp 2 pairRankTwo.probeVec‖ := by
  have hD : (Matrix.diagonal ![(2 : ℂ), 23 / 16]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ match i with | 0 => by norm_num | 1 => by norm_num
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![3 / 4, 0]]
  have hIm : hermImagPart tubeMatTwo = Matrix.diagonal ![(2 : ℂ), 23 / 16] + L * Lᴴ := by
    rw [← Matrix.ext_iff]
    simp only [hermImagPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_succ]
    simp [tubeMatTwo, L, Complex.ext_iff]
    norm_num
  have htube : IsTubeMatrix tubeMatTwo := by
    rw [IsTubeMatrix, hIm]
    exact hD.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose L)
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), 3 / 4], ![0, 3 / 2]]
  have hmul : (1 - ballMatTwo) * R = 1 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.forall_fin_succ]
    simp [ballMatTwo, R]
    norm_num
  have hcayley : cayleyMap ballMatTwo = tubeMatTwo := by
    rw [cayleyMap, Matrix.inv_eq_right_inv hmul, ← Matrix.ext_iff]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.forall_fin_succ]
    simp [ballMatTwo, tubeMatTwo, R, Complex.ext_iff]
    norm_num
  have hball : IsBallMatrix ballMatTwo :=
    ((cayley_bijOn_ball_tube 2).1 ballMatTwo).mpr
      ⟨Matrix.isUnit_det_of_right_inverse hmul, hcayley ▸ htube⟩
  have hv_ne : pairRankTwo.probeVec ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by decide⟩)
  have hpair : IsCayleyPair pairRankTwo := ⟨le_rfl, hball, hcayley.symm, hv_ne⟩
  exact ⟨hball, htube, hpair,
    ((pair_and_orbit_consequences pairRankTwo orbitRankTwo).1 hpair).2.2⟩

/-- Ground verification of `ballMatThree`, `tubeMatThree`, and `pairRankThree` at genus `r = 3`. -/
theorem pairRankThree_valid : IsBallMatrix ballMatThree ∧ IsTubeMatrix tubeMatThree ∧ IsCayleyPair
    pairRankThree ∧ ‖WithLp.toLp 2 (pairRankThree.ballMat *ᵥ pairRankThree.probeVec)‖ <
    ‖WithLp.toLp 2 pairRankThree.probeVec‖ := by
  have hD : (Matrix.diagonal ![(2 : ℂ), 23 / 16, 1 / 3]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦
      match i with | 0 => by norm_num | 1 => by norm_num | 2 => by norm_num
  let L : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(1 : ℂ), 0, 0], ![3 / 4, 0, 0], ![0, 0, 0]]
  have hIm : hermImagPart tubeMatThree = Matrix.diagonal ![(2 : ℂ), 23 / 16, 1 / 3] + L * Lᴴ := by
    rw [← Matrix.ext_iff]
    simp only [hermImagPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.forall_fin_succ]
    simp [tubeMatThree, L, Complex.ext_iff]
    norm_num
  have htube : IsTubeMatrix tubeMatThree := by
    rw [IsTubeMatrix, hIm]
    exact hD.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose L)
  let R : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![(2 : ℂ), 3 / 4, 0], ![0, 3 / 2, 0], ![0, 0, 2 / 3]]
  have hmul : (1 - ballMatThree) * R = 1 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three,
      Fin.forall_fin_succ]
    simp [ballMatThree, R]
    norm_num
  have hcayley : cayleyMap ballMatThree = tubeMatThree := by
    rw [cayleyMap, Matrix.inv_eq_right_inv hmul, ← Matrix.ext_iff]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      Fin.sum_univ_three, Fin.forall_fin_succ]
    simp [ballMatThree, tubeMatThree, R, Complex.ext_iff]
    norm_num
  have hball : IsBallMatrix ballMatThree :=
    ((cayley_bijOn_ball_tube 3).1 ballMatThree).mpr
      ⟨Matrix.isUnit_det_of_right_inverse hmul, hcayley ▸ htube⟩
  have hv_ne : pairRankThree.probeVec ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by decide⟩)
  have hpair : IsCayleyPair pairRankThree := ⟨by decide, hball, hcayley.symm, hv_ne⟩
  exact ⟨hball, htube, hpair,
    ((pair_and_orbit_consequences pairRankThree orbitRankThree).1 hpair).2.2⟩

/-- Ground verification of `ballMatFour`, `tubeMatFour`, and `pairRankFour` at genus `r = 4`. -/
theorem pairRankFour_valid : IsBallMatrix ballMatFour ∧ IsTubeMatrix tubeMatFour ∧ IsCayleyPair
    pairRankFour ∧ ‖WithLp.toLp 2 (pairRankFour.ballMat *ᵥ pairRankFour.probeVec)‖ <
    ‖WithLp.toLp 2 pairRankFour.probeVec‖ := by
  have hD : (Matrix.diagonal ![(2 : ℂ), 23 / 16, 1 / 12, 119 / 225]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦
      match i with | 0 => by norm_num | 1 => by norm_num | 2 => by norm_num | 3 => by norm_num
  let L : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![(1 : ℂ), 0, 0, 0], ![3 / 4, 0, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 4 / 15, 0]]
  have hIm : hermImagPart tubeMatFour = Matrix.diagonal ![(2 : ℂ), 23 / 16, 1 / 12, 119 / 225] + L
      * Lᴴ := by
    rw [← Matrix.ext_iff]
    simp only [hermImagPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.forall_fin_succ]
    simp [tubeMatFour, L, Complex.ext_iff]
    norm_num
  have htube : IsTubeMatrix tubeMatFour := by
    rw [IsTubeMatrix, hIm]
    exact hD.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose L)
  let R : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![(2 : ℂ), 3 / 4, 0, 0], ![0, 3 / 2, 0, 0], ![0, 0, 2 / 3, 2 / 15],
      ![0, 0, 0, 4 / 5]]
  have hmul : (1 - ballMatFour) * R = 1 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_four,
      Fin.forall_fin_succ]
    simp [ballMatFour, R]
    norm_num
  have hcayley : cayleyMap ballMatFour = tubeMatFour := by
    rw [cayleyMap, Matrix.inv_eq_right_inv hmul, ← Matrix.ext_iff]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.forall_fin_succ]
    simp [ballMatFour, tubeMatFour, R, Complex.ext_iff]
    norm_num
  have hball : IsBallMatrix ballMatFour :=
    ((cayley_bijOn_ball_tube 4).1 ballMatFour).mpr
      ⟨Matrix.isUnit_det_of_right_inverse hmul, hcayley ▸ htube⟩
  have hv_ne : pairRankFour.probeVec ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by decide⟩)
  have hpair : IsCayleyPair pairRankFour := ⟨by decide, hball, hcayley.symm, hv_ne⟩
  exact ⟨hball, htube, hpair,
    ((pair_and_orbit_consequences pairRankFour orbitRankFour).1 hpair).2.2⟩

/-- Ground verification for `tubeGroupTwo`, `ballGroupTwo`, and `compactStabTwo`. -/
theorem groupRankTwo_valid : IsTubeGroup tubeGroupTwo ∧ IsBallGroup ballGroupTwo ∧ IsCompactStab
    compactStabTwo ∧ siegelCocycle compactStabTwo (tubeBasepoint 2) = -Complex.I := by
  have htg : IsTubeGroup tubeGroupTwo := by
    rw [tubeGroupTwo, (isTubeGroup_blocks_and_inv _ _ _ _ 0).1]
    refine ⟨?_, by simp, by simp⟩
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Complex.ext_iff]
  let K₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, 0], ![0, -1]]
  have hK₁ : K₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.forall_fin_succ]
    simp [K₁]
  have hK₂ : K₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.forall_fin_succ]
    simp [K₂]
  have hcoc : siegelCocycle compactStabTwo (tubeBasepoint 2) = -Complex.I := by
    have hc := (compactStabEquiv_cocycle ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩).2.1
    change siegelCocycle compactStabTwo (tubeBasepoint 2) = K₂.det at hc
    rw [hc]
    simp [K₂, Matrix.det_fin_two_of]
  exact ⟨htg, ((isTubeGroup_cayleyGroupConj_iff 0 tubeGroupTwo).2.2.2).mpr htg,
    (compactStabEquiv 2 (⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩)).2, hcoc⟩

/-- Ground verification for `orbitRankTwo` (`r = 2`, `cocycleVal = -6`). -/
theorem orbitRankTwo_valid : IsSiegelOrbit orbitRankTwo ∧ orbitRankTwo.cocycleVal = -6 ∧
    siegelAction orbitRankTwo.groupMat orbitRankTwo.sourceTube = orbitRankTwo.targetTube ∧
    orbitRankTwo.sourceTube ≠ orbitRankTwo.targetTube := by
  let Winv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![-(1 / 3 : ℂ) * Complex.I, (1 / 4 : ℂ) * Complex.I],
      ![0, -(1 / 2 : ℂ) * Complex.I]]
  have hWmul : tubeMatTwo * Winv = 1 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.forall_fin_succ]
    simp [tubeMatTwo, Winv, Complex.ext_iff]
    norm_num
  have htgt : orbitRankTwo.targetTube = siegelAction orbitRankTwo.groupMat orbitRankTwo.sourceTube
      := by
    dsimp [orbitRankTwo, tubeGroupTwo, siegelAction, siegelFactor]
    rw [Matrix.one_mul, add_zero, Matrix.inv_eq_right_inv hWmul, ← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.forall_fin_succ]
    simp [tubeMatTwo, Winv, Complex.ext_iff]
    norm_num
  have hcoc : orbitRankTwo.cocycleVal = siegelCocycle orbitRankTwo.groupMat orbitRankTwo.sourceTube
      := by
    dsimp [orbitRankTwo, tubeGroupTwo, siegelCocycle, siegelFactor]
    rw [Matrix.one_mul, add_zero]
    simp [tubeMatTwo, Matrix.det_fin_two_of, Complex.ext_iff]
    norm_num
  have hne : orbitRankTwo.sourceTube ≠ orbitRankTwo.targetTube := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) heq
    simp [orbitRankTwo, tubeMatTwo] at h00
  exact ⟨⟨groupRankTwo_valid.1, pairRankTwo_valid.2.1, htgt, hcoc⟩, rfl, htgt.symm, hne⟩

/-- Ground verification for `orbitRankThree` (`r = 3`, `cocycleVal = -2i`). -/
theorem orbitRankThree_valid : IsSiegelOrbit orbitRankThree ∧
    orbitRankThree.cocycleVal = -(2 * Complex.I) ∧ siegelAction orbitRankThree.groupMat
    orbitRankThree.sourceTube = orbitRankThree.targetTube ∧ orbitRankThree.sourceTube ≠
    orbitRankThree.targetTube := by
  have htg : IsTubeGroup orbitRankThree.groupMat := by
    dsimp [orbitRankThree]
    rw [(isTubeGroup_blocks_and_inv _ _ _ _ 0).1]
    refine ⟨?_, by simp, by simp⟩
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Complex.ext_iff]
  let Winv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![-(1 / 3 : ℂ) * Complex.I, (1 / 4 : ℂ) * Complex.I, 0],
      ![0, -(1 / 2 : ℂ) * Complex.I, 0], ![0, 0, -3 * Complex.I]]
  have hWmul : tubeMatThree * Winv = 1 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.forall_fin_succ]
    simp [tubeMatThree, Winv, Complex.ext_iff]
    norm_num
  have htgt : orbitRankThree.targetTube = siegelAction orbitRankThree.groupMat
      orbitRankThree.sourceTube := by
    dsimp [orbitRankThree, siegelAction, siegelFactor]
    rw [Matrix.one_mul, add_zero, Matrix.inv_eq_right_inv hWmul, ← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
      Fin.sum_univ_three, Fin.forall_fin_succ]
    simp [tubeMatThree, Winv, Complex.ext_iff]
    norm_num
  have hcoc : orbitRankThree.cocycleVal = siegelCocycle orbitRankThree.groupMat
      orbitRankThree.sourceTube := by
    dsimp [orbitRankThree, siegelCocycle, siegelFactor]
    rw [Matrix.one_mul, add_zero]
    simp [tubeMatThree, Matrix.det_fin_three, Complex.ext_iff]
    norm_num
  have hne : orbitRankThree.sourceTube ≠ orbitRankThree.targetTube := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 0 0).re) heq
    simp [orbitRankThree, tubeMatThree] at h00
  exact ⟨⟨htg, pairRankThree_valid.2.1, htgt, hcoc⟩, rfl, htgt.symm, hne⟩

/-- Ground verification for `orbitRankFour` (`r = 4`, `cocycleVal = 6 / 5`). -/
theorem orbitRankFour_valid : IsSiegelOrbit orbitRankFour ∧ orbitRankFour.cocycleVal = 6 / 5 ∧
    siegelAction orbitRankFour.groupMat orbitRankFour.sourceTube = orbitRankFour.targetTube ∧
    orbitRankFour.sourceTube ≠ orbitRankFour.targetTube := by
  have htg : IsTubeGroup orbitRankFour.groupMat := by
    dsimp [orbitRankFour]
    rw [(isTubeGroup_blocks_and_inv _ _ _ _ 0).1]
    refine ⟨?_, by simp, by simp⟩
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, ← Matrix.ext_iff]
    simp [Fin.forall_fin_succ, Complex.ext_iff]
  let Winv : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![-(1 / 3 : ℂ) * Complex.I, (1 / 4 : ℂ) * Complex.I, 0, 0],
      ![0, -(1 / 2 : ℂ) * Complex.I, 0, 0], ![0, 0, -3 * Complex.I, (4 / 3 : ℂ) * Complex.I],
      ![0, 0, 0, -(5 / 3 : ℂ) * Complex.I]]
  have hWmul : tubeMatFour * Winv = 1 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, Fin.forall_fin_succ]
    simp [tubeMatFour, Winv, Complex.ext_iff]
    norm_num
  have htgt : orbitRankFour.targetTube = siegelAction orbitRankFour.groupMat
      orbitRankFour.sourceTube := by
    dsimp [orbitRankFour, siegelAction, siegelFactor]
    rw [Matrix.one_mul, add_zero, Matrix.inv_eq_right_inv hWmul, ← Matrix.ext_iff]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.forall_fin_succ]
    simp [tubeMatFour, Winv, Complex.ext_iff]
    norm_num
  have hcoc : orbitRankFour.cocycleVal = siegelCocycle orbitRankFour.groupMat
      orbitRankFour.sourceTube := by
    dsimp [orbitRankFour, siegelCocycle, siegelFactor]
    rw [Matrix.one_mul, add_zero, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [tubeMatFour, Matrix.det_fin_three, Complex.ext_iff]
    norm_num
  have hne : orbitRankFour.sourceTube ≠ orbitRankFour.targetTube := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ (M 0 0).re) heq
    simp [orbitRankFour, tubeMatFour] at h00
  exact ⟨⟨htg, pairRankFour_valid.2.1, htgt, hcoc⟩, rfl, htgt.symm, hne⟩

/-- Boundary pole sharpness for `poleMatTwo = diag(1, 0) ∈ cl(D_2) \ D_2`. -/
theorem poleMatTwo_boundary_sharpness : (ballDefect poleMatTwo).PosSemidef ∧ ¬ IsBallMatrix
    poleMatTwo ∧ (1 - poleMatTwo).det = 0 ∧ ∀ W : Matrix (Fin 2) (Fin 2) ℂ, invCayleyMap W ≠
    poleMatTwo := by
  have hdef : ballDefect poleMatTwo = Matrix.diagonal ![(0 : ℂ), 1] := by
    rw [← Matrix.ext_iff]
    simp [ballDefect, poleMatTwo, Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_succ]
  have hpsd : (ballDefect poleMatTwo).PosSemidef := by
    rw [hdef]
    exact Matrix.PosSemidef.diagonal fun i ↦ match i with | 0 => by norm_num | 1 => by norm_num
  have hdet0 : (1 - poleMatTwo).det = 0 := by simp [poleMatTwo, Matrix.det_fin_two]
  have hnot_ball : ¬ IsBallMatrix poleMatTwo := fun hball ↦
    not_isUnit_zero (hdet0 ▸ (isUnit_det_one_sub_of_isBallMatrix hball).2.1)
  refine ⟨hpsd, hnot_ball, hdet0, fun W heq ↦ ?_⟩
  by_cases hW : IsUnit (W + tubeBasepoint 2).det
  · have hu := ((cayley_shift_identities 0 W).2 hW).2.2
    rw [heq, hdet0] at hu
    exact not_isUnit_zero hu
  · have hinv0 : (W + tubeBasepoint 2)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hW
    rw [invCayleyMap, hinv0, Matrix.mul_zero] at heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp [poleMatTwo] at h00

end RepresentationTheory.RealReductive.HermitianCayleyTube
