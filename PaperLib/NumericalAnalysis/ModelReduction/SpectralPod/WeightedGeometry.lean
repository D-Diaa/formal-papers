module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

/-!
# Weighted Hermitian Geometry, Subspace Projectors, and Complex DEIM

Weighted Hermitian inner products $\langle x, y \rangle_W = y^* W x$, induced weighted norms,
$W$-orthonormal frames, $W$-orthogonal projectors, weighted Moore--Penrose pseudoinverses and
subspace projectors, and complex / `RCLike` Discrete Empirical Interpolation Method (DEIM)
selection matrices and oblique projectors over `RCLike` fields.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.wInner`: weighted Hermitian pairing $\langle x, y \rangle_W = y^* W x$.
- `PaperLib.Matrix.wNormSq`: weighted quadratic form $\mathrm{Re}\,\langle x, x \rangle_W$.
- `PaperLib.Matrix.wNorm`: weighted Hermitian norm
  $\|x\|_W = \sqrt{\mathrm{Re}\,\langle x, x \rangle_W}$.
- `PaperLib.Matrix.IsWOrthonormal`: predicate $V^* W V = I_r$ for $W$-orthonormal columns.
- `PaperLib.Matrix.wOrthProj`: $W$-orthogonal projector $\Pi_{V, W} = V V^* W$.
- `PaperLib.Matrix.wPinv`: weighted Moore--Penrose left pseudoinverse $(G^* W G)^{-1} G^* W$.
- `PaperLib.Matrix.wProj`: weighted subspace projector $G (G^* W G)^{-1} G^* W$.
- `PaperLib.Matrix.complexDeimSelection`: canonical DEIM coordinate selection matrix $E_p$.
- `PaperLib.Matrix.complexDeimProj`: complex DEIM oblique projector $U (E^* U)^{-1} E^*$.

## Main results

- **Weighted Hermitian inner product & norm**: `PaperLib.Matrix.wInner_conj_symm`,
  `PaperLib.Matrix.wNormSq_cast_eq_wInner`, `PaperLib.Matrix.wNormSq_add`,
  `PaperLib.Matrix.wNormSq_sub`, `PaperLib.Matrix.wInner_eq_dotProduct_cfcSqrt`,
  `PaperLib.Matrix.wNormSq_eq_sum_cfcSqrt`, `PaperLib.Matrix.wNormSq_nonneg`,
  `PaperLib.Matrix.wNormSq_pos`, `PaperLib.Matrix.wNormSq_eq_zero_iff`,
  `PaperLib.Matrix.wNorm_sq`, `PaperLib.Matrix.wNorm_eq_zero_iff`, `PaperLib.Matrix.wNorm_pos`,
  `PaperLib.Matrix.norm_wInner_le_wNorm_mul_wNorm`, `PaperLib.Matrix.wNorm_add_le`,
  `PaperLib.Matrix.wNorm_sub_le`.
- **$W$-orthonormal frames & $W$-orthogonal projection**:
  `PaperLib.Matrix.IsWOrthonormal.isBiorthogonalPair_mul_left`,
  `PaperLib.Matrix.IsWOrthonormal.wInner_mulVec`, `PaperLib.Matrix.IsWOrthonormal.wNormSq_mulVec`,
  `PaperLib.Matrix.IsWOrthonormal.mulVec_injective`,
  `PaperLib.Matrix.isWOrthonormal_iff_isUnitaryCols_cfcSqrt`,
  `PaperLib.Matrix.isWOrthonormal_inv_cfcSqrt_mul_iff`,
  `PaperLib.Matrix.IsWOrthonormal.wOrthProj_mul_self`,
  `PaperLib.Matrix.wOrthProj_conjTranspose_mul`,
  `PaperLib.Matrix.IsWOrthonormal.wOrthProj_mul_left`,
  `PaperLib.Matrix.IsWOrthonormal.wOrthProj_mulVec_of_mem_range`,
  `PaperLib.Matrix.IsWOrthonormal.wInner_wOrthProj_sub`,
  `PaperLib.Matrix.IsWOrthonormal.wNormSq_pythagorean`,
  `PaperLib.Matrix.IsWOrthonormal.wNorm_sub_wOrthProj_le`,
  `PaperLib.Matrix.IsWOrthonormal.sum_norm_wInner_sq_le`,
  `PaperLib.Matrix.IsWOrthonormal.wNorm_wOrthProj_le`,
  `PaperLib.Matrix.IsWOrthonormal.wOrthProj_eq_one_of_card_eq`.
- **Weighted Moore--Penrose pseudoinverse & subspace projector**:
  `PaperLib.Matrix.isUnit_conjTranspose_mul_mul_of_injective`,
  `PaperLib.Matrix.wPinv_mul_self`, `PaperLib.Matrix.wProj_mul_self`,
  `PaperLib.Matrix.wProj_mul_left`, `PaperLib.Matrix.wProj_mulVec_of_mem_range`,
  `PaperLib.Matrix.wProj_conjTranspose_mul`, `PaperLib.Matrix.wInner_wProj_sub`,
  `PaperLib.Matrix.wProj_best_approx`, `PaperLib.Matrix.mul_wPinv_eq_mul_wProj_of_eq_mul`,
  `PaperLib.Matrix.mul_wPinv_mul_eq_of_eq_mul`, `PaperLib.Matrix.mul_wPinv_mulVec_of_eq_mul`.
- **Complex / `RCLike` DEIM selection & oblique projector**:
  `PaperLib.Matrix.conjTranspose_complexDeimSelection_mulVec`,
  `PaperLib.Matrix.conjTranspose_complexDeimSelection_mul`,
  `PaperLib.Matrix.complexDeimSelection_conjTranspose_mul_self`,
  `PaperLib.Matrix.isBiorthogonalPair_complexDeimProj`,
  `PaperLib.Matrix.complexDeimProj_mul_self`, `PaperLib.Matrix.complexDeimProj_mul_left`,
  `PaperLib.Matrix.conjTranspose_mul_complexDeimProj`,
  `PaperLib.Matrix.complexDeimProj_mulVec_of_mem_range`,
  `PaperLib.Matrix.complexDeimProj_interp_eq`,
  `PaperLib.Matrix.one_sub_complexDeimProj_mul_one_sub_wOrthProj`.

## References

- S. Chaturantabut and D. C. Sorensen, *Nonlinear Model Reduction via Discrete Empirical
  Interpolation*, SIAM J. Sci. Comput. 32 (2010), 2737--2764, `doi:10.1137/090766498`.
- T. N. E. Greville, *Solutions of the Matrix Equation $XAX = X$, and Relations between Oblique
  and Orthogonal Projectors*, SIAM J. Appl. Math. 26 (1974), 828--832, `doi:10.1137/0126074`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University
  Press, 2013, `doi:10.56021/9781421407944`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.

## Tags

weighted inner product, Hermitian geometry, orthogonal projector, oblique projector,
Moore--Penrose pseudoinverse, DEIM, spectral POD, model reduction
-/

public section

open _root_.Matrix
open scoped ComplexOrder Matrix MatrixOrder

namespace PaperLib.Matrix

/-! ### 1. Weighted Hermitian Inner Product and Norm -/

section WeightedHermitianInner

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Weighted Hermitian pairing $\langle x, y \rangle_W = y^* W x$ on `n → 𝕜`, linear in `x`
and conjugate-linear in `y`. -/
def wInner (W : Matrix n n 𝕜) (x y : n → 𝕜) : 𝕜 := dotProduct (star ∘ y) (W *ᵥ x)

/-- Definitional unfolding of `PaperLib.Matrix.wInner`. -/
theorem wInner_def (W : Matrix n n 𝕜) (x y : n → 𝕜) :
    wInner W x y = dotProduct (star ∘ y) (W *ᵥ x) := by rfl

@[simp, grind =] theorem wInner_one [DecidableEq n] (x y : n → 𝕜) :
    wInner (1 : Matrix n n 𝕜) x y = dotProduct (star ∘ y) x := by rw [wInner_def, one_mulVec]

@[simp, grind =] theorem wInner_zero_left (W : Matrix n n 𝕜) (y : n → 𝕜) : wInner W 0 y = 0 := by
  rw [wInner_def, mulVec_zero, dotProduct_zero]

@[simp, grind =] theorem wInner_zero_right (W : Matrix n n 𝕜) (x : n → 𝕜) : wInner W x 0 = 0 := by
  rw [wInner_def, show star ∘ (0 : n → 𝕜) = 0 from funext fun _ ↦ star_zero _, zero_dotProduct]

@[simp, grind =] theorem wInner_zero_matrix (x y : n → 𝕜) :
    wInner (0 : Matrix n n 𝕜) x y = 0 := by rw [wInner_def, zero_mulVec, dotProduct_zero]

@[simp, grind =] theorem wInner_neg_left (W : Matrix n n 𝕜) (x y : n → 𝕜) :
    wInner W (-x) y = -wInner W x y := by rw [wInner_def, wInner_def, mulVec_neg, dotProduct_neg]

@[simp, grind =] theorem wInner_neg_right (W : Matrix n n 𝕜) (x y : n → 𝕜) :
    wInner W x (-y) = -wInner W x y := by
  rw [wInner_def, wInner_def, show star ∘ (-y) = -(star ∘ y) from funext fun _ ↦ star_neg _,
    neg_dotProduct]

/-- Additivity of `PaperLib.Matrix.wInner` in the first vector argument. -/
theorem wInner_add_left (W : Matrix n n 𝕜) (x y z : n → 𝕜) :
    wInner W (x + y) z = wInner W x z + wInner W y z := by
  rw [wInner_def, wInner_def, wInner_def, mulVec_add, dotProduct_add]

/-- Additivity of `PaperLib.Matrix.wInner` in the second vector argument. -/
theorem wInner_add_right (W : Matrix n n 𝕜) (x y z : n → 𝕜) :
    wInner W x (y + z) = wInner W x y + wInner W x z := by
  rw [wInner_def, wInner_def, wInner_def,
    show star ∘ (y + z) = star ∘ y + star ∘ z from funext fun _ ↦ star_add _ _, add_dotProduct]

/-- Subtraction in the first vector argument of `PaperLib.Matrix.wInner`. -/
theorem wInner_sub_left (W : Matrix n n 𝕜) (x y z : n → 𝕜) :
    wInner W (x - y) z = wInner W x z - wInner W y z := by
  rw [wInner_def, wInner_def, wInner_def, mulVec_sub, dotProduct_sub]

/-- Subtraction in the second vector argument of `PaperLib.Matrix.wInner`. -/
theorem wInner_sub_right (W : Matrix n n 𝕜) (x y z : n → 𝕜) :
    wInner W x (y - z) = wInner W x y - wInner W x z := by
  rw [wInner_def, wInner_def, wInner_def,
    show star ∘ (y - z) = star ∘ y - star ∘ z from funext fun _ ↦ star_sub _ _, sub_dotProduct]

/-- Left linearity of `PaperLib.Matrix.wInner` under scalar multiplication. -/
theorem wInner_smul_left (W : Matrix n n 𝕜) (c : 𝕜) (x y : n → 𝕜) :
    wInner W (c • x) y = c * wInner W x y := by
  rw [wInner_def, wInner_def, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Right conjugate-linearity of `PaperLib.Matrix.wInner` under scalar multiplication. -/
theorem wInner_smul_right (W : Matrix n n 𝕜) (c : 𝕜) (x y : n → 𝕜) :
    wInner W x (c • y) = star c * wInner W x y := by
  rw [wInner_def, wInner_def,
    show star ∘ (c • y) = star c • (star ∘ y) from funext fun i ↦ by simp,
    smul_dotProduct, smul_eq_mul]

/-- Conjugate symmetry of `PaperLib.Matrix.wInner` when `W` is Hermitian (`Wᴴ = W`). -/
theorem wInner_conj_symm {W : Matrix n n 𝕜} (hW : W.IsHermitian) (x y : n → 𝕜) :
    wInner W y x = star (wInner W x y) := (hW.star_dotProduct_mulVec_comm y x).symm

/-- Squared weighted Hermitian quadratic form $\mathrm{Re}\,\langle x, x \rangle_W$ on
`n → 𝕜`. -/
def wNormSq (W : Matrix n n 𝕜) (x : n → 𝕜) : ℝ := RCLike.re (wInner W x x)

/-- Definitional unfolding of `PaperLib.Matrix.wNormSq`. -/
theorem wNormSq_def (W : Matrix n n 𝕜) (x : n → 𝕜) :
    wNormSq W x = RCLike.re (wInner W x x) := by rfl

private lemma re_dotProduct_star_self (a : n → 𝕜) :
    RCLike.re (dotProduct (star ∘ a) a) = ∑ i : n, ‖a i‖ ^ 2 := by
  simp only [dotProduct, Function.comp_apply, map_sum, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

@[simp, grind =] theorem wNormSq_one [DecidableEq n] (x : n → 𝕜) :
    wNormSq (1 : Matrix n n 𝕜) x = ∑ i : n, ‖x i‖ ^ 2 := by
  rw [wNormSq_def, wInner_one, re_dotProduct_star_self]

@[simp, grind =] theorem wNormSq_zero (W : Matrix n n 𝕜) : wNormSq W 0 = 0 := by
  rw [wNormSq_def, wInner_zero_left, map_zero]

@[simp, grind =] theorem wNormSq_neg (W : Matrix n n 𝕜) (x : n → 𝕜) :
    wNormSq W (-x) = wNormSq W x := by
  rw [wNormSq_def, wInner_neg_left, wInner_neg_right, neg_neg, wNormSq_def]

@[simp, grind =] theorem wNormSq_smul (W : Matrix n n 𝕜) (c : 𝕜) (x : n → 𝕜) :
    wNormSq W (c • x) = ‖c‖ ^ 2 * wNormSq W x := by
  rw [wNormSq_def, wInner_smul_left, wInner_smul_right, ← mul_assoc, RCLike.star_def,
    RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, wNormSq_def]

/-- For a Hermitian matrix `W`, `wInner W x x` is real and equals the coerced `wNormSq W x`. -/
theorem wNormSq_cast_eq_wInner {W : Matrix n n 𝕜} (hW : W.IsHermitian) (x : n → 𝕜) :
    (wNormSq W x : 𝕜) = wInner W x x := by
  rw [wNormSq_def, ← RCLike.conj_eq_iff_re, ← RCLike.star_def, ← wInner_conj_symm hW x x]

/-- Polarization expansion of `wNormSq W (x + y)` for a Hermitian matrix `W`. -/
theorem wNormSq_add {W : Matrix n n 𝕜} (hW : W.IsHermitian) (x y : n → 𝕜) :
    wNormSq W (x + y) = wNormSq W x + 2 * RCLike.re (wInner W x y) + wNormSq W y := by
  rw [wNormSq_def, wInner_add_left, wInner_add_right, wInner_add_right, map_add, map_add, map_add,
    wInner_conj_symm hW x y, RCLike.star_def, RCLike.conj_re, ← wNormSq_def, ← wNormSq_def]; ring

/-- Polarization expansion of `wNormSq W (x - y)` for a Hermitian matrix `W`. -/
theorem wNormSq_sub {W : Matrix n n 𝕜} (hW : W.IsHermitian) (x y : n → 𝕜) :
    wNormSq W (x - y) = wNormSq W x - 2 * RCLike.re (wInner W x y) + wNormSq W y := by
  rw [wNormSq_def, wInner_sub_left, wInner_sub_right, wInner_sub_right, map_sub, map_sub, map_sub,
    wInner_conj_symm hW x y, RCLike.star_def, RCLike.conj_re, ← wNormSq_def, ← wNormSq_def]; ring

/-- Square-root isometry for positive-semidefinite `W`:
$\langle x, y \rangle_W = \langle W^{1/2} x, W^{1/2} y \rangle_2$. -/
theorem wInner_eq_dotProduct_cfcSqrt
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n 𝕜) IsSelfAdjoint]
    {W : Matrix n n 𝕜} (hW : W.PosSemidef) (x y : n → 𝕜) :
    wInner W x y = dotProduct (star ∘ (CFC.sqrt W *ᵥ y)) (CFC.sqrt W *ᵥ x) := by
  have hS : (CFC.sqrt W).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  have hsq : CFC.sqrt W * CFC.sqrt W = W := CFC.sqrt_mul_sqrt_self W (PosSemidef.nonneg hW)
  change star y ⬝ᵥ (W *ᵥ x) = star (CFC.sqrt W *ᵥ y) ⬝ᵥ (CFC.sqrt W *ᵥ x)
  rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, hS.eq, hsq]

/-- Squared weighted norm in terms of the matrix square root for positive-semidefinite `W`. -/
theorem wNormSq_eq_sum_cfcSqrt
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n 𝕜) IsSelfAdjoint]
    {W : Matrix n n 𝕜} (hW : W.PosSemidef) (x : n → 𝕜) :
    wNormSq W x = ∑ i : n, ‖(CFC.sqrt W *ᵥ x) i‖ ^ 2 := by
  rw [wNormSq_def, wInner_eq_dotProduct_cfcSqrt hW, re_dotProduct_star_self]

/-- Nonnegativity of `wNormSq W x` for every positive-semidefinite matrix `W`. -/
theorem wNormSq_nonneg {W : Matrix n n 𝕜} (hW : W.PosSemidef) (x : n → 𝕜) : 0 ≤ wNormSq W x :=
  hW.re_dotProduct_nonneg x

/-- Strict positivity of `wNormSq W x` for `W.PosDef` and nonzero `x`. -/
theorem wNormSq_pos {W : Matrix n n 𝕜} (hW : W.PosDef) {x : n → 𝕜} (hx : x ≠ 0) :
    0 < wNormSq W x := hW.re_dotProduct_pos hx

/-- Definiteness of `wNormSq W x` for `W.PosDef`: `wNormSq W x = 0 ↔ x = 0`. -/
theorem wNormSq_eq_zero_iff {W : Matrix n n 𝕜} (hW : W.PosDef) {x : n → 𝕜} :
    wNormSq W x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (wNormSq_pos hW hx).ne' h, fun h ↦ h ▸ wNormSq_zero W⟩

/-- Weighted Hermitian norm $\|x\|_W = \sqrt{\mathrm{Re}\,\langle x, x \rangle_W}$ on `n → 𝕜`. -/
noncomputable def wNorm (W : Matrix n n 𝕜) (x : n → 𝕜) : ℝ := Real.sqrt (wNormSq W x)

/-- Definitional unfolding of `PaperLib.Matrix.wNorm`. -/
theorem wNorm_def (W : Matrix n n 𝕜) (x : n → 𝕜) : wNorm W x = Real.sqrt (wNormSq W x) := by rfl

/-- Nonnegativity of `PaperLib.Matrix.wNorm`. -/
theorem wNorm_nonneg (W : Matrix n n 𝕜) (x : n → 𝕜) : 0 ≤ wNorm W x := Real.sqrt_nonneg _

@[simp, grind =] theorem wNorm_zero (W : Matrix n n 𝕜) : wNorm W 0 = 0 := by
  rw [wNorm_def, wNormSq_zero, Real.sqrt_zero]

@[simp, grind =] theorem wNorm_neg (W : Matrix n n 𝕜) (x : n → 𝕜) : wNorm W (-x) = wNorm W x := by
  rw [wNorm_def, wNormSq_neg, wNorm_def]

@[simp, grind =] theorem wNorm_smul (W : Matrix n n 𝕜) (c : 𝕜) (x : n → 𝕜) :
    wNorm W (c • x) = ‖c‖ * wNorm W x := by
  rw [wNorm_def, wNormSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c),
    wNorm_def]

@[simp, grind =] theorem wNorm_one [DecidableEq n] (x : n → 𝕜) :
    wNorm (1 : Matrix n n 𝕜) x = Real.sqrt (∑ i : n, ‖x i‖ ^ 2) := by rw [wNorm_def, wNormSq_one]

/-- Squared weighted norm identity `wNorm W x ^ 2 = wNormSq W x` for positive-semidefinite `W`. -/
theorem wNorm_sq {W : Matrix n n 𝕜} (hW : W.PosSemidef) (x : n → 𝕜) :
    wNorm W x ^ 2 = wNormSq W x := Real.sq_sqrt (wNormSq_nonneg hW x)

/-- Definiteness of `wNorm W x` for `W.PosDef`: `wNorm W x = 0 ↔ x = 0`. -/
theorem wNorm_eq_zero_iff {W : Matrix n n 𝕜} (hW : W.PosDef) {x : n → 𝕜} :
    wNorm W x = 0 ↔ x = 0 := by
  rw [wNorm_def, Real.sqrt_eq_zero (wNormSq_nonneg hW.posSemidef x), wNormSq_eq_zero_iff hW]

/-- Strict positivity of `wNorm W x` for `W.PosDef` and nonzero `x`. -/
theorem wNorm_pos {W : Matrix n n 𝕜} (hW : W.PosDef) {x : n → 𝕜} (hx : x ≠ 0) :
    0 < wNorm W x :=
  lt_of_le_of_ne (wNorm_nonneg W x) fun h ↦ hx ((wNorm_eq_zero_iff hW).mp h.symm)

/-- **Weighted Hermitian Cauchy--Schwarz inequality**:
$\|\langle x, y \rangle_W\| \le \|x\|_W \|y\|_W$ for every positive-semidefinite matrix `W`. -/
theorem norm_wInner_le_wNorm_mul_wNorm {W : Matrix n n 𝕜} (hW : W.PosSemidef) (x y : n → 𝕜) :
    ‖wInner W x y‖ ≤ wNorm W x * wNorm W y := by
  let a : 𝕜 := wInner W x y
  let b : ℝ := wNormSq W y
  have hb_nonneg : 0 ≤ b := wNormSq_nonneg hW y
  have hdisc : ‖a‖ ^ 2 ≤ wNormSq W x * b := by
    by_cases hb : b = 0
    · have h0 : ∀ t : ℝ, 0 ≤ wNormSq W x + 2 * t * ‖a‖ ^ 2 := fun t ↦ by
        let c : 𝕜 := (t : 𝕜) * a
        have hc := wNormSq_nonneg hW (x + c • y)
        rw [wNormSq_add hW.isHermitian, wInner_smul_right, wNormSq_smul] at hc
        have hre : RCLike.re (star c * a) = t * ‖a‖ ^ 2 := by
          simp only [c, star_mul', RCLike.star_def, RCLike.conj_ofReal, mul_assoc,
            RCLike.conj_mul, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
        have hcb : ‖c‖ ^ 2 * b = 0 := by rw [hb, mul_zero]
        rw [hre, hcb, add_zero, ← mul_assoc] at hc
        exact hc
      have ha0 : ‖a‖ = 0 := by
        by_contra hne
        have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_iff.mpr hne
        have hlt := h0 (-(wNormSq W x + 1) / (2 * ‖a‖ ^ 2))
        have hmul : 2 * (-(wNormSq W x + 1) / (2 * ‖a‖ ^ 2)) * ‖a‖ ^ 2 = -(wNormSq W x + 1) := by
          field_simp [ha_pos.ne']
        linarith
      rw [ha0, hb]; norm_num
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb)
      have hquad := wNormSq_nonneg hW ((b : 𝕜) • x - a • y)
      rw [wNormSq_sub hW.isHermitian, wInner_smul_left, wInner_smul_right, wNormSq_smul,
        wNormSq_smul] at hquad
      have h1 : ‖(b : 𝕜)‖ ^ 2 * wNormSq W x = b ^ 2 * wNormSq W x := by
        rw [RCLike.norm_ofReal, sq_abs]
      have h2 : RCLike.re ((b : 𝕜) * (star a * a)) = b * ‖a‖ ^ 2 := by
        rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul,
          RCLike.ofReal_re]
      rw [h1, h2] at hquad
      have hfac : 0 ≤ b * (b * wNormSq W x - ‖a‖ ^ 2) := by
        have hid : b * (b * wNormSq W x - ‖a‖ ^ 2) =
            b ^ 2 * wNormSq W x - 2 * (b * ‖a‖ ^ 2) + ‖a‖ ^ 2 * b := by ring
        linarith [hid, hquad]
      nlinarith [hfac, hb_pos]
  have hsq : ‖a‖ ^ 2 ≤ (wNorm W x * wNorm W y) ^ 2 := by
    rw [mul_pow, wNorm_sq hW, wNorm_sq hW]
    exact hdisc
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (wNorm_nonneg W x) (wNorm_nonneg W y))).mp hsq

/-- Triangle inequality $\|x + y\|_W \le \|x\|_W + \|y\|_W$ for positive-semidefinite `W`. -/
theorem wNorm_add_le {W : Matrix n n 𝕜} (hW : W.PosSemidef) (x y : n → 𝕜) :
    wNorm W (x + y) ≤ wNorm W x + wNorm W y := by
  have hcs : RCLike.re (wInner W x y) ≤ wNorm W x * wNorm W y :=
    (RCLike.re_le_norm (wInner W x y)).trans (norm_wInner_le_wNorm_mul_wNorm hW x y)
  refine (sq_le_sq₀ (wNorm_nonneg W _) (add_nonneg (wNorm_nonneg W x) (wNorm_nonneg W y))).mp ?_
  rw [wNorm_sq hW, wNormSq_add hW.isHermitian, add_sq, wNorm_sq hW, wNorm_sq hW]
  linarith

/-- Subtractive triangle inequality $\|x - y\|_W \le \|x\|_W + \|y\|_W$ for
positive-semidefinite `W`. -/
theorem wNorm_sub_le {W : Matrix n n 𝕜} (hW : W.PosSemidef) (x y : n → 𝕜) :
    wNorm W (x - y) ≤ wNorm W x + wNorm W y := by
  rw [sub_eq_add_neg, ← wNorm_neg W y]
  exact wNorm_add_le hW x (-y)

end WeightedHermitianInner

/-! ### 2. $W$-Orthonormal Columns and $W$-Orthogonal Projection -/

section WOrthonormal

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n]

/-- A matrix `V : Matrix n r 𝕜` has *$W$-orthonormal columns* if $V^* W V = I_r$. -/
def IsWOrthonormal [DecidableEq r] (W : Matrix n n 𝕜) (V : Matrix n r 𝕜) : Prop :=
  Vᴴ * W * V = 1

/-- Definitional unfolding of `PaperLib.Matrix.IsWOrthonormal`. -/
theorem isWOrthonormal_def [DecidableEq r] (W : Matrix n n 𝕜) (V : Matrix n r 𝕜) :
    IsWOrthonormal W V ↔ Vᴴ * W * V = 1 := by rfl

@[simp, grind =] theorem isWOrthonormal_iff [DecidableEq r] {W : Matrix n n 𝕜}
    {V : Matrix n r 𝕜} : IsWOrthonormal W V ↔ Vᴴ * W * V = 1 := by rfl

/-- When `W` is Hermitian and `V` is $W$-orthonormal, `(V, W * V)` is a biorthogonal pair. -/
theorem IsWOrthonormal.isBiorthogonalPair_mul_left [DecidableEq r] {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) :
    IsBiorthogonalPair V (W * V) := by
  rw [isBiorthogonalPair_iff, conjTranspose_mul, hW.eq]; exact isWOrthonormal_iff.mp hV

/-- $W$-orthonormal columns preserve the Hermitian pairing:
$\langle V a, V b \rangle_W = b^* a$. -/
theorem IsWOrthonormal.wInner_mulVec [Fintype r] [DecidableEq r] {W : Matrix n n 𝕜}
    {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (a b : r → 𝕜) :
    wInner W (V *ᵥ a) (V *ᵥ b) = dotProduct (star ∘ b) a := by
  rw [wInner_def]; change star (V *ᵥ b) ⬝ᵥ (W *ᵥ (V *ᵥ a)) = star b ⬝ᵥ a
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul,
    isWOrthonormal_iff.mp hV, vecMul_one]

/-- $W$-orthonormal columns preserve squared norms: $\|V a\|_W^2 = \sum_i \|a_i\|^2$. -/
theorem IsWOrthonormal.wNormSq_mulVec [Fintype r] [DecidableEq r] {W : Matrix n n 𝕜}
    {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (a : r → 𝕜) :
    wNormSq W (V *ᵥ a) = ∑ i : r, ‖a i‖ ^ 2 := by
  rw [wNormSq_def, hV.wInner_mulVec a a, re_dotProduct_star_self]

/-- $W$-orthonormal columns preserve norms: $\|V a\|_W = \sqrt{\sum_i \|a_i\|^2}$. -/
theorem IsWOrthonormal.wNorm_mulVec [Fintype r] [DecidableEq r] {W : Matrix n n 𝕜}
    {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (a : r → 𝕜) :
    wNorm W (V *ᵥ a) = Real.sqrt (∑ i : r, ‖a i‖ ^ 2) := by rw [wNorm_def, hV.wNormSq_mulVec]

/-- Left multiplication by a $W$-orthonormal matrix `V` is injective. -/
theorem IsWOrthonormal.mulVec_injective [Fintype r] [DecidableEq r] {W : Matrix n n 𝕜}
    {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) : Function.Injective V.mulVec := fun a b hab ↦ by
  have hmul : (Vᴴ * W * V) *ᵥ a = (Vᴴ * W * V) *ᵥ b := by simp only [← mulVec_mulVec, hab]
  simpa only [isWOrthonormal_iff.mp hV, one_mulVec] using hmul

/-- For positive-semidefinite `W`, `IsWOrthonormal W V` holds if and only if `CFC.sqrt W * V`
has unitary columns. -/
theorem isWOrthonormal_iff_isUnitaryCols_cfcSqrt
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n 𝕜) IsSelfAdjoint] [DecidableEq r]
    {W : Matrix n n 𝕜} (hW : W.PosSemidef) {V : Matrix n r 𝕜} :
    IsWOrthonormal W V ↔ (CFC.sqrt W * V).IsUnitaryCols := by
  have hS : (CFC.sqrt W).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian
  have hsq : CFC.sqrt W * CFC.sqrt W = W := CFC.sqrt_mul_sqrt_self W (PosSemidef.nonneg hW)
  rw [isWOrthonormal_iff, isUnitaryCols_iff, conjTranspose_mul, hS.eq]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt W) (CFC.sqrt W) V, hsq]

/-- For positive-definite `W` and any `U : Matrix n r 𝕜`, `(CFC.sqrt W)⁻¹ * U` is
$W$-orthonormal if and only if `U` has unitary columns. -/
theorem isWOrthonormal_inv_cfcSqrt_mul_iff [DecidableEq n] [DecidableEq r]
    {W : Matrix n n 𝕜} (hW : W.PosDef) {U : Matrix n r 𝕜} :
    IsWOrthonormal W ((CFC.sqrt W)⁻¹ * U) ↔ U.IsUnitaryCols := by
  have hunit : IsUnit (CFC.sqrt W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hW.isStrictlyPositive.isUnit_cfcSqrt W)
  rw [isWOrthonormal_iff_isUnitaryCols_cfcSqrt hW.posSemidef, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

/-- The $W$-orthogonal projector $\Pi_{V, W} = V V^* W$ onto the column space of `V`. -/
def wOrthProj [Fintype r] (W : Matrix n n 𝕜) (V : Matrix n r 𝕜) : Matrix n n 𝕜 := V * Vᴴ * W

/-- Definitional unfolding of `PaperLib.Matrix.wOrthProj`. -/
theorem wOrthProj_def [Fintype r] (W : Matrix n n 𝕜) (V : Matrix n r 𝕜) :
    wOrthProj W V = V * Vᴴ * W := by rfl

section WOrthProjProps

variable [Fintype r]

/-- Idempotence of `wOrthProj W V` when `IsWOrthonormal W V`. -/
theorem IsWOrthonormal.wOrthProj_mul_self [DecidableEq r] {W : Matrix n n 𝕜} {V : Matrix n r 𝕜}
    (hV : IsWOrthonormal W V) : wOrthProj W V * wOrthProj W V = wOrthProj W V := by
  rw [wOrthProj_def]
  calc V * Vᴴ * W * (V * Vᴴ * W)
      = V * (Vᴴ * W * V) * Vᴴ * W := by simp only [Matrix.mul_assoc]
    _ = V * Vᴴ * W := by rw [isWOrthonormal_iff.mp hV, Matrix.mul_one]

/-- $W$-self-adjointness of `wOrthProj W V` when `W` is Hermitian:
`(wOrthProj W V)ᴴ * W = W * wOrthProj W V`. -/
theorem wOrthProj_conjTranspose_mul {W : Matrix n n 𝕜} (hW : W.IsHermitian) (V : Matrix n r 𝕜) :
    (wOrthProj W V)ᴴ * W = W * wOrthProj W V := by
  rw [wOrthProj_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hW.eq]
  simp only [Matrix.mul_assoc]

/-- Left invariance of `wOrthProj W V` on `V`: `wOrthProj W V * V = V`. -/
theorem IsWOrthonormal.wOrthProj_mul_left [DecidableEq r] {W : Matrix n n 𝕜} {V : Matrix n r 𝕜}
    (hV : IsWOrthonormal W V) : wOrthProj W V * V = V := by
  calc wOrthProj W V * V = V * (Vᴴ * W * V) := by rw [wOrthProj_def]; simp only [Matrix.mul_assoc]
    _ = V := by rw [isWOrthonormal_iff.mp hV, Matrix.mul_one]

/-- Exactness of `wOrthProj W V` on vectors `V *ᵥ c` in the column space of `V`. -/
theorem IsWOrthonormal.wOrthProj_mulVec_of_mem_range [DecidableEq r] {W : Matrix n n 𝕜}
    {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (c : r → 𝕜) :
    wOrthProj W V *ᵥ (V *ᵥ c) = V *ᵥ c := by rw [mulVec_mulVec, hV.wOrthProj_mul_left]

/-- Exactness of `wOrthProj W V` on every vector in `LinearMap.range V.mulVecLin`. -/
theorem IsWOrthonormal.wOrthProj_mulVec_eq_self_of_mem_range [DecidableEq r] {W : Matrix n n 𝕜}
    {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) {x : n → 𝕜}
    (hx : x ∈ LinearMap.range V.mulVecLin) : wOrthProj W V *ᵥ x = x := by
  obtain ⟨c, rfl⟩ := hx; exact hV.wOrthProj_mulVec_of_mem_range c

/-- $W$-orthogonality of the projection residual $(I - \Pi_{V, W}) x$ against every $V a$. -/
theorem IsWOrthonormal.wInner_wOrthProj_sub [DecidableEq r] {W : Matrix n n 𝕜} {V : Matrix n r 𝕜}
    (hV : IsWOrthonormal W V) (x : n → 𝕜) (a : r → 𝕜) :
    wInner W (x - wOrthProj W V *ᵥ x) (V *ᵥ a) = 0 := by
  rw [wInner_sub_left, wInner_def, wInner_def]
  change star (V *ᵥ a) ⬝ᵥ (W *ᵥ x) - star (V *ᵥ a) ⬝ᵥ (W *ᵥ (wOrthProj W V *ᵥ x)) = 0
  have h1 : (Vᴴ * W) * wOrthProj W V = Vᴴ * W := by
    calc (Vᴴ * W) * wOrthProj W V
        = (Vᴴ * W * V) * (Vᴴ * W) := by rw [wOrthProj_def]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * W := by rw [isWOrthonormal_iff.mp hV, Matrix.one_mul]
  rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
    dotProduct_mulVec, vecMul_vecMul, h1, sub_self]

/-- Conjugate-flipped residual $W$-orthogonality when `W` is Hermitian:
$\langle V a, (I - \Pi_{V, W}) x \rangle_W = 0$. -/
theorem IsWOrthonormal.wInner_mulVec_wOrthProj_sub [DecidableEq r] {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (x : n → 𝕜) (a : r → 𝕜) :
    wInner W (V *ᵥ a) (x - wOrthProj W V *ᵥ x) = 0 := by
  rw [wInner_conj_symm hW, hV.wInner_wOrthProj_sub, star_zero]

/-- **Pythagorean decomposition** for a $W$-orthonormal frame `V` and Hermitian `W`:
$\|x - V a\|_W^2 = \|x - \Pi_{V, W} x\|_W^2 + \|\Pi_{V, W} x - V a\|_W^2$. -/
theorem IsWOrthonormal.wNormSq_pythagorean [DecidableEq r] {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (x : n → 𝕜) (a : r → 𝕜) :
    wNormSq W (x - V *ᵥ a) =
      wNormSq W (x - wOrthProj W V *ᵥ x) + wNormSq W (wOrthProj W V *ᵥ x - V *ᵥ a) := by
  have hdiff : x - V *ᵥ a = (x - wOrthProj W V *ᵥ x) + (wOrthProj W V *ᵥ x - V *ᵥ a) := by abel
  have hvec : wOrthProj W V *ᵥ x - V *ᵥ a = V *ᵥ ((Vᴴ * W) *ᵥ x - a) := by
    rw [wOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec, mulVec_sub]
  rw [hdiff, wNormSq_add hW, hvec, hV.wInner_wOrthProj_sub x _, map_zero, mul_zero, add_zero]

/-- Best-approximation optimality in `col(V)` for positive-semidefinite `W`:
`wNorm W (x - wOrthProj W V *ᵥ x) ≤ wNorm W (x - V *ᵥ a)`. -/
theorem IsWOrthonormal.wNorm_sub_wOrthProj_le [DecidableEq r] {W : Matrix n n 𝕜}
    (hW : W.PosSemidef) {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (x : n → 𝕜) (a : r → 𝕜) :
    wNorm W (x - wOrthProj W V *ᵥ x) ≤ wNorm W (x - V *ᵥ a) := by
  refine Real.sqrt_le_sqrt ?_; rw [hV.wNormSq_pythagorean hW.isHermitian x a]
  linarith [wNormSq_nonneg hW (wOrthProj W V *ᵥ x - V *ᵥ a)]

/-- Exact Fourier coefficient expansion of `wNormSq W (wOrthProj W V *ᵥ x)` along columns of
`V`. -/
theorem IsWOrthonormal.wNormSq_wOrthProj [DecidableEq r] {W : Matrix n n 𝕜} {V : Matrix n r 𝕜}
    (hV : IsWOrthonormal W V) (x : n → 𝕜) :
    wNormSq W (wOrthProj W V *ᵥ x) = ∑ j : r, ‖wInner W x (V.col j)‖ ^ 2 := by
  rw [wOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec, hV.wNormSq_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← mulVec_mulVec]
  have hj : (Vᴴ *ᵥ (W *ᵥ x)) j = wInner W x (V.col j) := by
    simp [wInner_def, dotProduct, mulVec, col_apply]
  rw [hj]

/-- **Bessel's inequality** for a $W$-orthonormal frame `V` and positive-semidefinite `W`:
$\sum_j \|\langle x, v_j \rangle_W\|^2 \le \|x\|_W^2$. -/
theorem IsWOrthonormal.sum_norm_wInner_sq_le [DecidableEq r] {W : Matrix n n 𝕜}
    (hW : W.PosSemidef) {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (x : n → 𝕜) :
    ∑ j : r, ‖wInner W x (V.col j)‖ ^ 2 ≤ wNormSq W x := by
  rw [← hV.wNormSq_wOrthProj x]
  have hpyth := hV.wNormSq_pythagorean hW.isHermitian x 0
  rw [mulVec_zero, sub_zero, sub_zero] at hpyth
  linarith [wNormSq_nonneg hW (x - wOrthProj W V *ᵥ x)]

/-- Contraction bound for a $W$-orthogonal projector:
$\|\Pi_{V, W} x\|_W \le \|x\|_W$ for positive-semidefinite `W`. -/
theorem IsWOrthonormal.wNorm_wOrthProj_le [DecidableEq r] {W : Matrix n n 𝕜} (hW : W.PosSemidef)
    {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V) (x : n → 𝕜) :
    wNorm W (wOrthProj W V *ᵥ x) ≤ wNorm W x := by
  refine Real.sqrt_le_sqrt ?_
  have hpyth := hV.wNormSq_pythagorean hW.isHermitian x 0
  rw [mulVec_zero, sub_zero, sub_zero] at hpyth
  linarith [wNormSq_nonneg hW (x - wOrthProj W V *ᵥ x)]

/-- **Full-dimension collapse**: if `IsWOrthonormal W V` and `Fintype.card r = Fintype.card n`,
then `wOrthProj W V = 1`. -/
theorem IsWOrthonormal.wOrthProj_eq_one_of_card_eq [DecidableEq n] [DecidableEq r]
    {W : Matrix n n 𝕜} {V : Matrix n r 𝕜} (hV : IsWOrthonormal W V)
    (hcard : Fintype.card r = Fintype.card n) : wOrthProj W V = 1 := by
  let e : r ≃ n := Fintype.equivOfCardEq hcard
  let V' : Matrix n n 𝕜 := V.submatrix id e.symm
  have hV'WV' : (V'ᴴ * W) * V' = 1 := by
    have hsub : (V'ᴴ * W) * V' = (Vᴴ * W * V).submatrix e.symm e.symm := by
      ext i j; simp only [V', Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    rw [hsub, isWOrthonormal_iff.mp hV]
    ext i j; simp only [submatrix_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]
  have hVV' : V * Vᴴ = V' * V'ᴴ := by
    ext i j; simp only [V', Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
    exact (e.symm.sum_comp fun l ↦ V i l * star (V j l)).symm
  rw [wOrthProj_def, hVV', Matrix.mul_assoc]; exact mul_eq_one_comm.mp hV'WV'

end WOrthProjProps

end WOrthonormal

/-! ### 3. Weighted Moore--Penrose Pseudoinverse and Subspace Projector -/

section WeightedPinvAndProj

variable {𝕜 m n d : Type*} [RCLike 𝕜] [Fintype n] [Fintype d] [DecidableEq d]

/-- Weighted Moore--Penrose left pseudoinverse $G^+_W = (G^* W G)^{-1} G^* W$ of `G` with
respect to weight `W`. -/
noncomputable def wPinv (W : Matrix n n 𝕜) (G : Matrix n d 𝕜) : Matrix d n 𝕜 :=
  (Gᴴ * W * G)⁻¹ * Gᴴ * W

/-- Definitional unfolding of `PaperLib.Matrix.wPinv`. -/
theorem wPinv_def (W : Matrix n n 𝕜) (G : Matrix n d 𝕜) :
    wPinv W G = (Gᴴ * W * G)⁻¹ * Gᴴ * W := by rfl

/-- Weighted subspace projector $P_{G, W} = G (G^* W G)^{-1} G^* W$ onto `col(G)`. -/
noncomputable def wProj (W : Matrix n n 𝕜) (G : Matrix n d 𝕜) : Matrix n n 𝕜 := G * wPinv W G

/-- Definitional unfolding of `PaperLib.Matrix.wProj`. -/
theorem wProj_def (W : Matrix n n 𝕜) (G : Matrix n d 𝕜) : wProj W G = G * wPinv W G := by rfl

/-- For positive-definite `W` and full-column-rank `G`, the weighted Gram matrix `Gᴴ * W * G`
is invertible. -/
theorem isUnit_conjTranspose_mul_mul_of_injective {W : Matrix n n 𝕜} (hW : W.PosDef)
    {G : Matrix n d 𝕜} (hG : Function.Injective G.mulVec) : IsUnit (Gᴴ * W * G) :=
  (hW.conjTranspose_mul_mul_same hG).isUnit

/-- Left-inverse property of `wPinv`: `wPinv W G * G = 1` whenever `Gᴴ * W * G` is invertible. -/
theorem wPinv_mul_self {W : Matrix n n 𝕜} {G : Matrix n d 𝕜} (hG : IsUnit (Gᴴ * W * G)) :
    wPinv W G * G = 1 := by
  calc wPinv W G * G
      = (Gᴴ * W * G)⁻¹ * (Gᴴ * W * G) := by simp only [wPinv_def, Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)

/-- Idempotence of `wProj W G` whenever `Gᴴ * W * G` is invertible. -/
theorem wProj_mul_self {W : Matrix n n 𝕜} {G : Matrix n d 𝕜} (hG : IsUnit (Gᴴ * W * G)) :
    wProj W G * wProj W G = wProj W G := by
  rw [wProj_def]
  calc G * wPinv W G * (G * wPinv W G)
      = G * (wPinv W G * G) * wPinv W G := by simp only [Matrix.mul_assoc]
    _ = G * wPinv W G := by rw [wPinv_mul_self hG, Matrix.mul_one]

/-- Exactness of `wProj W G` on the basis matrix `G`: `wProj W G * G = G`. -/
theorem wProj_mul_left {W : Matrix n n 𝕜} {G : Matrix n d 𝕜} (hG : IsUnit (Gᴴ * W * G)) :
    wProj W G * G = G := by rw [wProj_def, Matrix.mul_assoc, wPinv_mul_self hG, Matrix.mul_one]

/-- Exactness of `wProj W G` on vectors `G *ᵥ c` in `col(G)`. -/
theorem wProj_mulVec_of_mem_range {W : Matrix n n 𝕜} {G : Matrix n d 𝕜}
    (hG : IsUnit (Gᴴ * W * G)) (c : d → 𝕜) : wProj W G *ᵥ (G *ᵥ c) = G *ᵥ c := by
  rw [mulVec_mulVec, wProj_mul_left hG]

/-- Exactness of `wProj W G` on every vector in `LinearMap.range G.mulVecLin`. -/
theorem wProj_mulVec_eq_self_of_mem_range {W : Matrix n n 𝕜} {G : Matrix n d 𝕜}
    (hG : IsUnit (Gᴴ * W * G)) {x : n → 𝕜} (hx : x ∈ LinearMap.range G.mulVecLin) :
    wProj W G *ᵥ x = x := by obtain ⟨c, rfl⟩ := hx; exact wProj_mulVec_of_mem_range hG c

/-- $W$-self-adjointness of `wProj W G` when `W` is Hermitian:
`(wProj W G)ᴴ * W = W * wProj W G`. -/
theorem wProj_conjTranspose_mul {W : Matrix n n 𝕜} (hW : W.IsHermitian) (G : Matrix n d 𝕜) :
    (wProj W G)ᴴ * W = W * wProj W G := by
  have hGram : (Gᴴ * W * G)ᴴ = Gᴴ * W * G := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hW.eq, Matrix.mul_assoc]
  rw [wProj_def, wPinv_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hW.eq, hGram]
  simp only [Matrix.mul_assoc]

/-- $W$-orthogonality of the subspace-projection residual `(1 - wProj W G) *ᵥ x` against `G *ᵥ a`
when `Gᴴ * W * G` is invertible. -/
theorem wInner_wProj_sub {W : Matrix n n 𝕜} {G : Matrix n d 𝕜} (hG : IsUnit (Gᴴ * W * G))
    (x : n → 𝕜) (a : d → 𝕜) : wInner W (x - wProj W G *ᵥ x) (G *ᵥ a) = 0 := by
  have hleft : (Gᴴ * W) * wProj W G = Gᴴ * W := by
    calc (Gᴴ * W) * wProj W G
        = (Gᴴ * W * G) * wPinv W G := by rw [wProj_def]; simp only [Matrix.mul_assoc]
      _ = ((Gᴴ * W * G) * (Gᴴ * W * G)⁻¹) * (Gᴴ * W) := by
          rw [wPinv_def]; simp only [Matrix.mul_assoc]
      _ = Gᴴ * W := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mul]
  rw [wInner_sub_left, wInner_def, wInner_def]
  change star (G *ᵥ a) ⬝ᵥ (W *ᵥ x) - star (G *ᵥ a) ⬝ᵥ (W *ᵥ (wProj W G *ᵥ x)) = 0
  rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
    dotProduct_mulVec, vecMul_vecMul, hleft, sub_self]

/-- Conjugate-flipped residual $W$-orthogonality for `wProj W G` when `W` is Hermitian. -/
theorem wInner_mulVec_wProj_sub {W : Matrix n n 𝕜} (hW : W.IsHermitian) {G : Matrix n d 𝕜}
    (hG : IsUnit (Gᴴ * W * G)) (x : n → 𝕜) (a : d → 𝕜) :
    wInner W (G *ᵥ a) (x - wProj W G *ᵥ x) = 0 := by
  rw [wInner_conj_symm hW, wInner_wProj_sub hG, star_zero]

/-- **Pythagorean decomposition** for `wProj W G` when `W` is Hermitian and `Gᴴ * W * G` is
invertible. -/
theorem wNormSq_wProj_pythagorean {W : Matrix n n 𝕜} (hW : W.IsHermitian) {G : Matrix n d 𝕜}
    (hG : IsUnit (Gᴴ * W * G)) (x : n → 𝕜) (a : d → 𝕜) :
    wNormSq W (x - G *ᵥ a) =
      wNormSq W (x - wProj W G *ᵥ x) + wNormSq W (wProj W G *ᵥ x - G *ᵥ a) := by
  have hdiff : x - G *ᵥ a = (x - wProj W G *ᵥ x) + (wProj W G *ᵥ x - G *ᵥ a) := by abel
  have hvec : wProj W G *ᵥ x - G *ᵥ a = G *ᵥ (wPinv W G *ᵥ x - a) := by
    rw [wProj_def, ← mulVec_mulVec, mulVec_sub]
  rw [hdiff, wNormSq_add hW, hvec, wInner_wProj_sub hG x _, map_zero, mul_zero, add_zero]

/-- **Best-approximation optimality** of `wProj W G` over `col(G)` for positive-semidefinite `W`:
`wNorm W (x - wProj W G *ᵥ x) ≤ wNorm W (x - G *ᵥ a)`. -/
theorem wProj_best_approx {W : Matrix n n 𝕜} (hW : W.PosSemidef) {G : Matrix n d 𝕜}
    (hG : IsUnit (Gᴴ * W * G)) (x : n → 𝕜) (a : d → 𝕜) :
    wNorm W (x - wProj W G *ᵥ x) ≤ wNorm W (x - G *ᵥ a) := by
  refine Real.sqrt_le_sqrt ?_; rw [wNormSq_wProj_pythagorean hW.isHermitian hG x a]
  linarith [wNormSq_nonneg hW (wProj W G *ᵥ x - G *ᵥ a)]

/-- Contraction bound for `wProj W G`: `wNorm W (wProj W G *ᵥ x) ≤ wNorm W x` for
positive-semidefinite `W`. -/
theorem wNorm_wProj_le {W : Matrix n n 𝕜} (hW : W.PosSemidef) {G : Matrix n d 𝕜}
    (hG : IsUnit (Gᴴ * W * G)) (x : n → 𝕜) :
    wNorm W (wProj W G *ᵥ x) ≤ wNorm W x := by
  refine Real.sqrt_le_sqrt ?_
  have hpyth := wNormSq_wProj_pythagorean hW.isHermitian hG x 0
  rw [mulVec_zero, sub_zero, sub_zero] at hpyth
  linarith [wNormSq_nonneg hW (x - wProj W G *ᵥ x)]

/-- For a $W$-orthonormal frame `V`, `wPinv W V = Vᴴ * W`. -/
theorem IsWOrthonormal.wPinv_eq {W : Matrix n n 𝕜} {V : Matrix n d 𝕜}
    (hV : IsWOrthonormal W V) : wPinv W V = Vᴴ * W := by
  rw [wPinv_def, isWOrthonormal_iff.mp hV, inv_one, Matrix.one_mul]

/-- For a $W$-orthonormal frame `V`, the weighted subspace projector `wProj W V` coincides with
`wOrthProj W V`. -/
theorem IsWOrthonormal.wProj_eq_wOrthProj {W : Matrix n n 𝕜} {V : Matrix n d 𝕜}
    (hV : IsWOrthonormal W V) : wProj W V = wOrthProj W V := by
  rw [wProj_def, hV.wPinv_eq, wOrthProj_def, Matrix.mul_assoc]

/-- Operator-approximation identity for snapshot data `Qhat = R * G`:
`Qhat * wPinv W G = R * wProj W G`. -/
theorem mul_wPinv_eq_mul_wProj_of_eq_mul {Qhat : Matrix m d 𝕜} {R : Matrix m n 𝕜}
    {W : Matrix n n 𝕜} {G : Matrix n d 𝕜} (hQ : Qhat = R * G) :
    Qhat * wPinv W G = R * wProj W G := by rw [hQ, wProj_def, Matrix.mul_assoc]

/-- Matrix-level exactness of `Qhat * wPinv W G` on `G` when `Qhat = R * G` and
`IsUnit (Gᴴ * W * G)`: `(Qhat * wPinv W G) * G = Qhat`. -/
theorem mul_wPinv_mul_eq_of_eq_mul {Qhat : Matrix m d 𝕜} {R : Matrix m n 𝕜}
    {W : Matrix n n 𝕜} {G : Matrix n d 𝕜} (hG : IsUnit (Gᴴ * W * G)) (hQ : Qhat = R * G) :
    (Qhat * wPinv W G) * G = Qhat := by
  rw [mul_wPinv_eq_mul_wProj_of_eq_mul hQ, Matrix.mul_assoc, wProj_mul_left hG, ← hQ]

/-- Vector-level exactness of `Qhat * wPinv W G` on `col(G)` when `Qhat = R * G` and
`IsUnit (Gᴴ * W * G)`: `(Qhat * wPinv W G) *ᵥ (G *ᵥ c) = R *ᵥ (G *ᵥ c)`. -/
theorem mul_wPinv_mulVec_of_eq_mul {Qhat : Matrix m d 𝕜} {R : Matrix m n 𝕜}
    {W : Matrix n n 𝕜} {G : Matrix n d 𝕜} (hG : IsUnit (Gᴴ * W * G)) (hQ : Qhat = R * G)
    (c : d → 𝕜) : (Qhat * wPinv W G) *ᵥ (G *ᵥ c) = R *ᵥ (G *ᵥ c) := by
  rw [mul_wPinv_eq_mul_wProj_of_eq_mul hQ, ← mulVec_mulVec, wProj_mulVec_of_mem_range hG c]

end WeightedPinvAndProj

/-! ### 4. Complex / `RCLike` DEIM Selection and Oblique Projector -/

section ComplexDeim

variable {𝕜 m n r : Type*} [RCLike 𝕜]

/-- Canonical complex/real DEIM selection matrix $E_p \in M_{n \times m}(\mathbb{k})$ with columns
given by standard basis vectors $e_{p(j)}$. -/
def complexDeimSelection [DecidableEq n] (p : m → n) : Matrix n m 𝕜 :=
  Matrix.of fun i j ↦ if i = p j then 1 else 0

/-- Definitional unfolding of `PaperLib.Matrix.complexDeimSelection`. -/
theorem complexDeimSelection_def [DecidableEq n] (p : m → n) :
    (complexDeimSelection p : Matrix n m 𝕜) = Matrix.of fun i j ↦ if i = p j then 1 else 0 := by
  rfl

@[simp, grind =] theorem complexDeimSelection_apply [DecidableEq n] (p : m → n) (i : n) (j : m) :
    (complexDeimSelection p : Matrix n m 𝕜) i j = if i = p j then 1 else 0 := by rfl

/-- Applying `(complexDeimSelection p)ᴴ` extracts the coordinates indexed by `p`:
$E_p^* v = v \circ p$. -/
theorem conjTranspose_complexDeimSelection_mulVec [Fintype n] [DecidableEq n] (p : m → n)
    (v : n → 𝕜) : (complexDeimSelection p)ᴴ *ᵥ v = v ∘ p := by
  ext j; simp [mulVec, dotProduct, complexDeimSelection_apply]

/-- Left-multiplying by `(complexDeimSelection p)ᴴ` selects the rows indexed by `p`. -/
theorem conjTranspose_complexDeimSelection_mul [Fintype n] [DecidableEq n] (p : m → n)
    (A : Matrix n r 𝕜) : (complexDeimSelection p)ᴴ * A = A.submatrix p id := by
  ext j k; simp [Matrix.mul_apply, complexDeimSelection_apply]

/-- For injective `p : m → n`, `complexDeimSelection p` has unitary columns:
$E_p^* E_p = I_m$. -/
theorem complexDeimSelection_conjTranspose_mul_self [Fintype n] [DecidableEq n] [DecidableEq m]
    {p : m → n} (hp : Function.Injective p) :
    (complexDeimSelection (𝕜 := 𝕜) p)ᴴ * complexDeimSelection (𝕜 := 𝕜) p = 1 := by
  rw [conjTranspose_complexDeimSelection_mul]; ext j k
  simp only [submatrix_apply, id_eq, complexDeimSelection_apply, Matrix.one_apply, hp.eq_iff]

/-- Complex/real DEIM oblique projector $\mathbb{P}_{U, E} = U (E^* U)^{-1} E^*$ onto `col(U)`
along $\ker(E^*)$. -/
noncomputable def complexDeimProj [Fintype m] [Fintype n] [DecidableEq m]
    (U E : Matrix n m 𝕜) : Matrix n n 𝕜 := U * (Eᴴ * U)⁻¹ * Eᴴ

/-- Definitional unfolding of `PaperLib.Matrix.complexDeimProj`. -/
theorem complexDeimProj_def [Fintype m] [Fintype n] [DecidableEq m] (U E : Matrix n m 𝕜) :
    complexDeimProj U E = U * (Eᴴ * U)⁻¹ * Eᴴ := by rfl

section ComplexDeimProjProps

variable [Fintype m] [Fintype n] [DecidableEq m]

/-- When `Eᴴ * U` is invertible, `(U * (Eᴴ * U)⁻¹, E)` forms a biorthogonal pair. -/
theorem isBiorthogonalPair_complexDeimProj {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U)) :
    IsBiorthogonalPair (U * (Eᴴ * U)⁻¹) E := by
  rw [isBiorthogonalPair_iff, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (Eᴴ * U) ((Matrix.isUnit_iff_isUnit_det _).mp hInv)

/-- Idempotence of `complexDeimProj U E` whenever `Eᴴ * U` is invertible. -/
theorem complexDeimProj_mul_self {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U)) :
    complexDeimProj U E * complexDeimProj U E = complexDeimProj U E := by
  rw [complexDeimProj_def]
  calc U * (Eᴴ * U)⁻¹ * Eᴴ * (U * (Eᴴ * U)⁻¹ * Eᴴ)
      = U * ((Eᴴ * U)⁻¹ * (Eᴴ * U)) * (Eᴴ * U)⁻¹ * Eᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Eᴴ * U)⁻¹ * Eᴴ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.mul_one]

/-- Exactness of `complexDeimProj U E` on the basis matrix `U`: `complexDeimProj U E * U = U`. -/
theorem complexDeimProj_mul_left {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U)) :
    complexDeimProj U E * U = U := by
  calc complexDeimProj U E * U
      = U * ((Eᴴ * U)⁻¹ * (Eᴴ * U)) := by simp only [complexDeimProj_def, Matrix.mul_assoc]
    _ = U := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.mul_one]

/-- Left conjugate-transpose invariance on `E`: `Eᴴ * complexDeimProj U E = Eᴴ`. -/
theorem conjTranspose_mul_complexDeimProj {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U)) :
    Eᴴ * complexDeimProj U E = Eᴴ := by
  calc Eᴴ * complexDeimProj U E
      = ((Eᴴ * U) * (Eᴴ * U)⁻¹) * Eᴴ := by simp only [complexDeimProj_def, Matrix.mul_assoc]
    _ = Eᴴ := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mul]

/-- Exactness of `complexDeimProj U E` on vectors `U *ᵥ c` in `col(U)`. -/
theorem complexDeimProj_mulVec_of_mem_range {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U))
    (c : m → 𝕜) : complexDeimProj U E *ᵥ (U *ᵥ c) = U *ᵥ c := by
  rw [mulVec_mulVec, complexDeimProj_mul_left hInv]

/-- Exactness of `complexDeimProj U E` on every vector in `LinearMap.range U.mulVecLin`. -/
theorem complexDeimProj_mulVec_eq_self_of_mem_range {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U))
    {x : n → 𝕜} (hx : x ∈ LinearMap.range U.mulVecLin) : complexDeimProj U E *ᵥ x = x := by
  obtain ⟨c, rfl⟩ := hx; exact complexDeimProj_mulVec_of_mem_range hInv c

/-- Coordinate interpolation property: `Eᴴ *ᵥ (complexDeimProj U E *ᵥ f) = Eᴴ *ᵥ f`. -/
theorem complexDeimProj_interp_eq {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U)) (f : n → 𝕜) :
    Eᴴ *ᵥ (complexDeimProj U E *ᵥ f) = Eᴴ *ᵥ f := by
  rw [mulVec_mulVec, conjTranspose_mul_complexDeimProj hInv]

/-- Oblique-orthogonal residual factorization for complex DEIM:
$(I - \mathbb{P}_{U, E})(I - \Pi_{U, W}) = I - \mathbb{P}_{U, E}$ whenever `IsUnit (Eᴴ * U)`. -/
theorem one_sub_complexDeimProj_mul_one_sub_wOrthProj [DecidableEq n] (W : Matrix n n 𝕜)
    {U E : Matrix n m 𝕜} (hInv : IsUnit (Eᴴ * U)) :
    (1 - complexDeimProj U E) * (1 - wOrthProj W U) = 1 - complexDeimProj U E := by
  have hPU : complexDeimProj U E * wOrthProj W U = wOrthProj W U := by
    rw [wOrthProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, complexDeimProj_mul_left hInv]
  rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hPU, sub_self, sub_zero]

end ComplexDeimProjProps

end ComplexDeim

/-! ### 5. Nontrivial `Fin 2` Witnesses over `ℂ` -/

section Witnesses

private lemma complex_diag_one_four_ne_one :
    (Matrix.diagonal ![(1 : ℂ), 4]) ≠ 1 := fun h ↦ by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
  simp only [diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_apply_eq] at h11
  norm_num at h11

private lemma complex_diag_one_four_posDef :
    (Matrix.diagonal ![(1 : ℂ), 4]).PosDef := by
  rw [posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private lemma wNormSq_diag_one_four_complex (v : Fin 2 → ℂ) :
    wNormSq (Matrix.diagonal ![(1 : ℂ), 4]) v =
      (v 0).re ^ 2 + (v 0).im ^ 2 + 4 * ((v 1).re ^ 2 + (v 1).im ^ 2) := by
  simp only [wNormSq_def, wInner_def, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, RCLike.re_to_complex, Complex.add_re, Complex.mul_re]
  norm_num
  ring

/- Non-vacuity witness for `wInner`, `IsWOrthonormal`, and `wOrthProj` on `Fin 2` over `ℂ`. -/
example :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let V : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℂ) else (2 / 5 : ℂ) * Complex.I
    let x : Fin 2 → ℂ := ![1, Complex.I]
    let y : Fin 2 → ℂ := ![2, 1]
    let a : Fin 1 → ℂ := ![1]
    W ≠ 1 ∧ W.PosDef ∧ IsWOrthonormal W V ∧
      wOrthProj W V * wOrthProj W V = wOrthProj W V ∧
      (wOrthProj W V)ᴴ * W = W * wOrthProj W V ∧
      wInner W x y = 2 + 4 * Complex.I ∧ wInner W y x = 2 - 4 * Complex.I ∧
      wNormSq W (x - V *ᵥ a) = 8 / 5 ∧
      wNormSq W (x - wOrthProj W V *ᵥ x) = 4 / 25 ∧
      wNormSq W (wOrthProj W V *ᵥ x - V *ᵥ a) = 36 / 25 := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
  let V : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℂ) else (2 / 5 : ℂ) * Complex.I
  let x : Fin 2 → ℂ := ![1, Complex.I]
  let y : Fin 2 → ℂ := ![2, 1]
  let a : Fin 1 → ℂ := ![1]
  have hW : W.PosDef := complex_diag_one_four_posDef
  have hV : IsWOrthonormal W V := by
    rw [isWOrthonormal_iff]; ext i j; fin_cases i; fin_cases j
    apply Complex.ext <;> simp [W, V, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat];
      norm_num
  have hxy : wInner W x y = 2 + 4 * Complex.I := by
    apply Complex.ext <;> simp [wInner_def, dotProduct, mulVec_diagonal, x, y, W]
  have hyx : wInner W y x = 2 - 4 * Complex.I := by
    rw [wInner_conj_symm hW.isHermitian, hxy]
    apply Complex.ext <;> simp
  have hVa : x - V *ᵥ a = ![(2 / 5 : ℂ), (3 / 5 : ℂ) * Complex.I] := by
    ext i; fin_cases i <;> apply Complex.ext <;> simp [V, a, x] <;> norm_num
  have hPx : wOrthProj W V *ᵥ x = ![(33 / 25 : ℂ), (22 / 25 : ℂ) * Complex.I] := by
    ext i; fin_cases i <;> apply Complex.ext <;>
      simp [wOrthProj_def, W, V, x, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        map_div₀, map_ofNat] <;> norm_num
  have hxPx : x - wOrthProj W V *ᵥ x = ![(-8 / 25 : ℂ), (3 / 25 : ℂ) * Complex.I] := by
    rw [hPx]; ext i; fin_cases i <;> apply Complex.ext <;> simp [x] <;> norm_num
  have hPxVa : wOrthProj W V *ᵥ x - V *ᵥ a = ![(18 / 25 : ℂ), (12 / 25 : ℂ) * Complex.I] := by
    rw [hPx]; ext i; fin_cases i <;> apply Complex.ext <;> simp [V, a] <;> norm_num
  refine ⟨complex_diag_one_four_ne_one, hW, hV, hV.wOrthProj_mul_self,
    wOrthProj_conjTranspose_mul hW.isHermitian V, hxy, hyx, ?_, ?_, ?_⟩
  · rw [hVa, wNormSq_diag_one_four_complex]; norm_num
  · rw [hxPx, wNormSq_diag_one_four_complex]; norm_num
  · rw [hPxVa, wNormSq_diag_one_four_complex]; norm_num

/- Non-vacuity witness for `wPinv`, `wProj`, and `mul_wPinv_eq_mul_wProj_of_eq_mul` on `Fin 2`. -/
example :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else Complex.I
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, Complex.I]
    let Qhat : Matrix (Fin 2) (Fin 1) ℂ := R * G
    W ≠ 1 ∧ W.PosDef ∧ Function.Injective G.mulVec ∧ ¬ IsWOrthonormal W G ∧
      IsUnit (Gᴴ * W * G) ∧ wProj W G ≠ 1 ∧ wProj W G * wProj W G = wProj W G ∧
      Qhat * wPinv W G = R * wProj W G ∧ (Qhat * wPinv W G) * G = Qhat := by
  extract_lets W G R Qhat
  have hW : W.PosDef := complex_diag_one_four_posDef
  have hGinj : Function.Injective G.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i
    simpa [G, mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hxy 0
  have hGram : Gᴴ * W * G = Matrix.of fun _ _ ↦ (5 : ℂ) := by
    ext i j; fin_cases i; fin_cases j
    apply Complex.ext <;> simp [W, G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hnot : ¬ IsWOrthonormal W G := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) (isWOrthonormal_iff.mp h)
    rw [hGram] at h00; norm_num at h00
  have hGunit : IsUnit (Gᴴ * W * G) := isUnit_conjTranspose_mul_mul_of_injective hW hGinj
  have hPne1 : wProj W G ≠ 1 := fun h1 ↦ by
    have hGram_inv : (Gᴴ * W * G)⁻¹ = Matrix.of fun _ _ ↦ (1 / 5 : ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hGram]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h1
    simp [wProj_def, wPinv_def, hGram_inv, W, G, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨complex_diag_one_four_ne_one, hW, hGinj, hnot, hGunit, hPne1, wProj_mul_self hGunit,
    mul_wPinv_eq_mul_wProj_of_eq_mul rfl, mul_wPinv_mul_eq_of_eq_mul hGunit rfl⟩

/- Non-vacuity witness for complex DEIM on `Fin 2` over `ℂ`. -/
example :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let V : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℂ) else (2 / 5 : ℂ) * Complex.I
    let p : Fin 1 → Fin 2 := fun _ ↦ 1
    let E : Matrix (Fin 2) (Fin 1) ℂ := complexDeimSelection p
    Function.Injective p ∧ Eᴴ * E = 1 ∧ IsUnit (Eᴴ * V) ∧
      complexDeimProj V E * complexDeimProj V E = complexDeimProj V E ∧
      complexDeimProj V E * V = V ∧ Eᴴ * complexDeimProj V E = Eᴴ ∧
      complexDeimProj V E ≠ wOrthProj W V ∧
      (1 - complexDeimProj V E) * (1 - wOrthProj W V) = 1 - complexDeimProj V E := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
  let V : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℂ) else (2 / 5 : ℂ) * Complex.I
  let p : Fin 1 → Fin 2 := fun _ ↦ 1
  let E : Matrix (Fin 2) (Fin 1) ℂ := complexDeimSelection p
  have hp : Function.Injective p := fun a b _ ↦ Subsingleton.elim a b
  have hEV : Eᴴ * V = Matrix.of fun _ _ ↦ (2 / 5 : ℂ) * Complex.I := by
    ext i j; fin_cases i; fin_cases j; simp [E, V, p, conjTranspose_complexDeimSelection_mul]
  have hInv : IsUnit (Eᴴ * V) := by
    rw [Matrix.isUnit_iff_isUnit_det, hEV, det_unique]; simp [Complex.I_ne_zero]
  have hEV_inv : (Eᴴ * V)⁻¹ = Matrix.of fun _ _ ↦ -(5 / 2 : ℂ) * Complex.I := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hEV]; ext i j; fin_cases i; fin_cases j
    apply Complex.ext <;> simp [Matrix.mul_apply]
  have hne : complexDeimProj V E ≠ wOrthProj W V := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp [complexDeimProj_def, wOrthProj_def, hEV_inv, E, V, W, p, Matrix.mul_apply,
      Fin.sum_univ_two] at h00
  exact ⟨hp, complexDeimSelection_conjTranspose_mul_self hp, hInv, complexDeimProj_mul_self hInv,
    complexDeimProj_mul_left hInv, conjTranspose_mul_complexDeimProj hInv, hne,
    one_sub_complexDeimProj_mul_one_sub_wOrthProj W hInv⟩

/- Sharpness counterexamples on `Fin 2` over `ℂ`. -/
example :
    (∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ),
      ¬ M.IsHermitian ∧ wInner M y x ≠ star (wInner M x y)) ∧
    (∃ (U₀ : Matrix (Fin 2) (Fin 1) ℂ) (pBad : Fin 1 → Fin 2),
      U₀.IsUnitaryCols ∧ ¬ IsUnit ((complexDeimSelection pBad)ᴴ * U₀)) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then Complex.I else 0
  let x : Fin 2 → ℂ := ![0, 1]
  let y : Fin 2 → ℂ := ![1, 0]
  have hMnot : ¬ M.IsHermitian := fun h ↦ by
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) h.eq
    simp [M, Complex.I_ne_zero] at h10
  have hInnerNe : wInner M y x ≠ star (wInner M x y) := by
    have h1 : wInner M y x = 0 := by
      simp [wInner_def, M, x, y, dotProduct, mulVec, Fin.sum_univ_two]
    have h2 : wInner M x y = Complex.I := by
      simp [wInner_def, M, x, y, dotProduct, mulVec, Fin.sum_univ_two]
    rw [h1, h2]; simp [Complex.I_ne_zero]
  let U₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then Complex.I else 0
  let pBad : Fin 1 → Fin 2 := fun _ ↦ 0
  have hU₀ : U₀.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    apply Complex.ext <;> simp [U₀, Matrix.mul_apply]
  have hsing : ¬ IsUnit ((complexDeimSelection pBad)ᴴ * U₀) := by
    have hzero : (complexDeimSelection (𝕜 := ℂ) pBad)ᴴ * U₀ = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [U₀, pBad, conjTranspose_complexDeimSelection_mul]
    rw [hzero, Matrix.isUnit_iff_isUnit_det, det_zero]; exact not_isUnit_zero
  exact ⟨⟨M, x, y, hMnot, hInnerNe⟩, ⟨U₀, pBad, hU₀, hsing⟩⟩

end Witnesses

end PaperLib.Matrix
