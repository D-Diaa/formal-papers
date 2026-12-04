module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Rank-One Rayleigh Quotient and SINR Fractional Optimization

For a finite positive-definite Hermitian matrix `M : Matrix ι ι 𝕜` over `[RCLike 𝕜]` and a vector
`g : ι → 𝕜`, this module establishes the generalized Cauchy--Schwarz inequality, the sharp upper
bound and maximizer characterization for the rank-one generalized Rayleigh quotient
`‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a))`, the rank-one downdate positive-definiteness
criterion, and the fractional transformation inequality for signal-to-interference-plus-noise
ratios (SINR). All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.PosDef.norm_dotProduct_sq_le_quadForm_mul_inv`: generalized Cauchy--Schwarz bound
  `‖star a ⬝ᵥ g‖ ^ 2 ≤ RCLike.re (star a ⬝ᵥ (M *ᵥ a)) * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))`.
- `Matrix.PosDef.norm_dotProduct_sq_eq_quadForm_mul_inv_iff`: equality holds for `g ≠ 0` if and
  only if `a` is a scalar multiple of `M⁻¹ *ᵥ g`.
- `Matrix.PosDef.genRayleighQuotient_le`: upper bound
  `‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a)) ≤ RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))`.
- `Matrix.PosDef.genRayleighQuotient_inv_mulVec_eq`: attainment of the maximum at `M⁻¹ *ᵥ g` when
  `g ≠ 0`.
- `Matrix.norm_dotProduct_sq_div_re_quadForm_smul`: scale invariance of the rank-one quotient
  under nonzero scalar multiples.
- `Matrix.PosDef.genRayleighQuotient_smul_inv_mulVec_eq`: attainment at every nonzero scalar
  multiple `c • (M⁻¹ *ᵥ g)`.
- `Matrix.PosDef.genRayleighQuotient_eq_iff`: exact characterization of nonzero maximizers.
- `Matrix.PosDef.sub_smul_vecMulVec_posDef_iff`: `(M - (c : 𝕜) • vecMulVec g (star g)).PosDef`
  if and only if `c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) < 1`.
- `Matrix.PosDef.sinrQuotient_le_inv_mulVec`: SINR fractional upper bound under
  `c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) < 1`.
- `Matrix.PosDef.sinrQuotient_le_inv_mulVec_of_sub_posDef`: SINR fractional upper bound directly
  from `(M - (c : 𝕜) • vecMulVec g (star g)).PosDef`.
- `Matrix.PosDef.sinrQuotient_inv_mulVec_eq` and `Matrix.PosDef.sinrQuotient_smul_inv_mulVec_eq`:
  attainment of the optimal SINR value at `M⁻¹ *ᵥ g` and its nonzero scalar multiples.
- `Matrix.PosDef.exists_nonDiagonal_genRayleigh_witness`: concrete non-diagonal `2 × 2` complex
  Hermitian positive-definite witness demonstrating strict optimality and exact attained values.
-/

public section

namespace Matrix

open scoped ComplexOrder

section ScaleInvariance

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private theorem dotProduct_vecMulVec_mulVec_self_star (a g : ι → 𝕜) :
    star a ⬝ᵥ ((vecMulVec g (star g)) *ᵥ a) = ((‖star a ⬝ᵥ g‖ ^ 2 : ℝ) : 𝕜) := by
  have hmv : vecMulVec g (star g) *ᵥ a = (star g ⬝ᵥ a) • g := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmv, dotProduct_smul, smul_eq_mul]
  have hconj : star g ⬝ᵥ a = star (star a ⬝ᵥ g) := by
    rw [star_dotProduct, dotProduct_comm]
  rw [hconj, RCLike.star_def, RCLike.conj_mul]
  norm_cast

/-- **Scale invariance** of the rank-one generalized Rayleigh quotient under nonzero scalar
multiples of `a`. -/
theorem norm_dotProduct_sq_div_re_quadForm_smul
    (M : Matrix ι ι 𝕜) {c : 𝕜} (hc : c ≠ 0) (a g : ι → 𝕜) :
    ‖star (c • a) ⬝ᵥ g‖ ^ 2 / RCLike.re (star (c • a) ⬝ᵥ (M *ᵥ (c • a))) =
      ‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a)) := by
  have hnum : ‖star (c • a) ⬝ᵥ g‖ ^ 2 = ‖c‖ ^ 2 * ‖star a ⬝ᵥ g‖ ^ 2 := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, norm_mul, norm_star, mul_pow]
  have hden : RCLike.re (star (c • a) ⬝ᵥ (M *ᵥ (c • a))) =
      ‖c‖ ^ 2 * RCLike.re (star a ⬝ᵥ (M *ᵥ a)) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

end ScaleInvariance

section General

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private theorem PosDef.mulVec_inv_mulVec {M : Matrix ι ι 𝕜} (hM : M.PosDef) (g : ι → 𝕜) :
    M *ᵥ (M⁻¹ *ᵥ g) = g := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    one_mulVec]

private theorem PosDef.inv_mulVec_mulVec {M : Matrix ι ι 𝕜} (hM : M.PosDef) (g : ι → 𝕜) :
    M⁻¹ *ᵥ (M *ᵥ g) = g := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    one_mulVec]

private theorem PosDef.star_inv_mulVec_dotProduct {M : Matrix ι ι 𝕜} (hM : M.PosDef) (g : ι → 𝕜) :
    star (M⁻¹ *ᵥ g) ⬝ᵥ g = star g ⬝ᵥ (M⁻¹ *ᵥ g) := by
  rw [star_mulVec, ← dotProduct_mulVec, hM.inv.isHermitian.eq]

private theorem PosDef.star_inv_mulVec_dotProduct_mulVec
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (a g : ι → 𝕜) :
    star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ a) = star (star a ⬝ᵥ g) := by
  have h1 : star (M⁻¹ *ᵥ g) ᵥ* M = star g := by
    calc
      star (M⁻¹ *ᵥ g) ᵥ* M = star (M⁻¹ *ᵥ g) ᵥ* Mᴴ := by rw [hM.isHermitian.eq]
      _ = star (M *ᵥ (M⁻¹ *ᵥ g)) := (star_mulVec M (M⁻¹ *ᵥ g)).symm
      _ = star g := by rw [hM.mulVec_inv_mulVec]
  rw [dotProduct_mulVec, h1, star_dotProduct, dotProduct_comm]

private theorem PosDef.re_quadForm_sub_smul_inv_mulVec
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (a g : ι → 𝕜) (t : 𝕜) :
    RCLike.re (star (a - t • (M⁻¹ *ᵥ g)) ⬝ᵥ (M *ᵥ (a - t • (M⁻¹ *ᵥ g)))) =
      RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - 2 * RCLike.re (t * (star a ⬝ᵥ g)) +
        ‖t‖ ^ 2 * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
  have hMwg : M *ᵥ (M⁻¹ *ᵥ g) = g := hM.mulVec_inv_mulVec g
  have h1 : M *ᵥ (a - t • (M⁻¹ *ᵥ g)) = M *ᵥ a - t • g := by
    rw [mulVec_sub, mulVec_smul, hMwg]
  have h2 : star (a - t • (M⁻¹ *ᵥ g)) = star a - star t • star (M⁻¹ *ᵥ g) := by
    rw [star_sub, star_smul]
  rw [h1, h2, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hM.star_inv_mulVec_dotProduct_mulVec a g, hM.star_inv_mulVec_dotProduct g]
  have hst : star t * (t * (star g ⬝ᵥ (M⁻¹ *ᵥ g))) =
      ((‖t‖ ^ 2 : ℝ) : 𝕜) * (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
    rw [← mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
  have hre_conj : RCLike.re (star t * star (star a ⬝ᵥ g)) = RCLike.re (t * (star a ⬝ᵥ g)) := by
    rw [← star_mul', RCLike.star_def, RCLike.conj_re]
  rw [hst, map_sub, map_sub, map_sub, hre_conj, RCLike.re_ofReal_mul]
  ring

private theorem PosDef.re_quadForm_opt_residual
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (a : ι → 𝕜) {g : ι → 𝕜} (hg : g ≠ 0) :
    let β : ℝ := RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))
    let t : 𝕜 := ((β : 𝕜)⁻¹) * star (star a ⬝ᵥ g)
    RCLike.re (star (a - t • (M⁻¹ *ᵥ g)) ⬝ᵥ (M *ᵥ (a - t • (M⁻¹ *ᵥ g)))) =
      RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - ‖star a ⬝ᵥ g‖ ^ 2 / β := by
  intro β t
  have hβpos : 0 < β := hM.inv.re_dotProduct_pos hg
  have hβne : β ≠ 0 := ne_of_gt hβpos
  rw [hM.re_quadForm_sub_smul_inv_mulVec a g t]
  have htz : RCLike.re (t * (star a ⬝ᵥ g)) = ‖star a ⬝ᵥ g‖ ^ 2 / β := by
    change RCLike.re (((β : 𝕜)⁻¹ * star (star a ⬝ᵥ g)) * (star a ⬝ᵥ g)) = _
    rw [mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_inv,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
    ring
  have htnorm : ‖t‖ ^ 2 * β = ‖star a ⬝ᵥ g‖ ^ 2 / β := by
    change ‖((β : 𝕜)⁻¹) * star (star a ⬝ᵥ g)‖ ^ 2 * β = _
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, norm_star, abs_of_pos hβpos]
    field_simp
  rw [htz, htnorm]
  ring

/-- **Generalized Cauchy--Schwarz inequality** for a positive-definite Hermitian matrix `M`:
for any vectors `a` and `g`, `‖star a ⬝ᵥ g‖ ^ 2` is bounded above by the product of the quadratic
forms `RCLike.re (star a ⬝ᵥ (M *ᵥ a))` and `RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))`. -/
theorem PosDef.norm_dotProduct_sq_le_quadForm_mul_inv
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (a g : ι → 𝕜) :
    ‖star a ⬝ᵥ g‖ ^ 2 ≤
      RCLike.re (star a ⬝ᵥ (M *ᵥ a)) * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · have hβpos : 0 < RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := hM.inv.re_dotProduct_pos hg
    have hres := hM.re_quadForm_opt_residual a hg
    dsimp only at hres
    have hnn : 0 ≤ RCLike.re (star a ⬝ᵥ (M *ᵥ a)) -
        ‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
      rw [← hres]
      exact hM.posSemidef.re_dotProduct_nonneg _
    have hdiv : ‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) ≤
        RCLike.re (star a ⬝ᵥ (M *ᵥ a)) := sub_nonneg.mp hnn
    exact (div_le_iff₀ hβpos).mp hdiv

/-- **Equality characterization for generalized Cauchy--Schwarz**: when `g ≠ 0`, equality holds in
`PosDef.norm_dotProduct_sq_le_quadForm_mul_inv` if and only if `a` is a scalar multiple of
`M⁻¹ *ᵥ g`. -/
theorem PosDef.norm_dotProduct_sq_eq_quadForm_mul_inv_iff
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (a : ι → 𝕜) {g : ι → 𝕜} (hg : g ≠ 0) :
    ‖star a ⬝ᵥ g‖ ^ 2 =
        RCLike.re (star a ⬝ᵥ (M *ᵥ a)) * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) ↔
      ∃ c : 𝕜, a = c • (M⁻¹ *ᵥ g) := by
  have hβpos : 0 < RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := hM.inv.re_dotProduct_pos hg
  have hβne : RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) ≠ 0 := ne_of_gt hβpos
  constructor
  · intro heq
    set β : ℝ := RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))
    set t : 𝕜 := ((β : 𝕜)⁻¹) * star (star a ⬝ᵥ g)
    have hres : RCLike.re (star (a - t • (M⁻¹ *ᵥ g)) ⬝ᵥ (M *ᵥ (a - t • (M⁻¹ *ᵥ g)))) = 0 := by
      rw [hM.re_quadForm_opt_residual a hg, heq, mul_div_cancel_right₀ _ hβne, sub_self]
    have hv : a - t • (M⁻¹ *ᵥ g) = 0 := by
      by_contra hne
      exact (ne_of_gt (hM.re_dotProduct_pos hne)) hres
    exact ⟨t, sub_eq_zero.mp hv⟩
  · rintro ⟨c, rfl⟩
    have h1 : star (c • (M⁻¹ *ᵥ g)) ⬝ᵥ g = star c * (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
      rw [star_smul, smul_dotProduct, smul_eq_mul, hM.star_inv_mulVec_dotProduct]
    have hreal : star g ⬝ᵥ (M⁻¹ *ᵥ g) = (RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) : 𝕜) := by
      have him := (RCLike.pos_iff.mp (hM.inv.dotProduct_mulVec_pos hg)).2
      rw [← RCLike.re_add_im (star g ⬝ᵥ (M⁻¹ *ᵥ g)), him]
      simp
    have h2 : RCLike.re (star (c • (M⁻¹ *ᵥ g)) ⬝ᵥ (M *ᵥ (c • (M⁻¹ *ᵥ g)))) =
        ‖c‖ ^ 2 * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hM.mulVec_inv_mulVec, hM.star_inv_mulVec_dotProduct, ← mul_assoc, RCLike.star_def,
        RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
    rw [h1, h2, hreal, norm_mul, norm_star, RCLike.norm_ofReal, abs_of_pos hβpos,
      RCLike.ofReal_re]
    ring

/-- **Generalized rank-one Rayleigh quotient upper bound**: for any positive-definite Hermitian
matrix `M` and any vectors `a` and `g`, the quotient
`‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a))` is at most
`RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))`. -/
theorem PosDef.genRayleighQuotient_le
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (a g : ι → 𝕜) :
    ‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a)) ≤
      RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
  by_cases ha : a = 0
  · subst ha
    simpa using hM.inv.posSemidef.re_dotProduct_nonneg g
  · have hαpos : 0 < RCLike.re (star a ⬝ᵥ (M *ᵥ a)) := hM.re_dotProduct_pos ha
    rw [div_le_iff₀ hαpos, mul_comm]
    exact hM.norm_dotProduct_sq_le_quadForm_mul_inv a g

/-- **Attainment of the generalized Rayleigh quotient maximum**: when `g ≠ 0`, the vector
`M⁻¹ *ᵥ g` attains the upper bound `RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))`. -/
theorem PosDef.genRayleighQuotient_inv_mulVec_eq
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {g : ι → 𝕜} (hg : g ≠ 0) :
    ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2 /
        RCLike.re (star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ g))) =
      RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
  have hβpos : 0 < RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := hM.inv.re_dotProduct_pos hg
  have hreal : star g ⬝ᵥ (M⁻¹ *ᵥ g) = (RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) : 𝕜) := by
    have him := (RCLike.pos_iff.mp (hM.inv.dotProduct_mulVec_pos hg)).2
    rw [← RCLike.re_add_im (star g ⬝ᵥ (M⁻¹ *ᵥ g)), him]
    simp
  rw [hM.mulVec_inv_mulVec, hM.star_inv_mulVec_dotProduct, hreal, RCLike.norm_ofReal,
    abs_of_pos hβpos, RCLike.ofReal_re]
  field_simp

/-- **Scaled attainment**: for any `g ≠ 0` and any nonzero scalar `c`, the scaled vector
`c • (M⁻¹ *ᵥ g)` attains the generalized Rayleigh quotient maximum
`RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))`. -/
theorem PosDef.genRayleighQuotient_smul_inv_mulVec_eq
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {g : ι → 𝕜} (hg : g ≠ 0) {c : 𝕜} (hc : c ≠ 0) :
    ‖star (c • (M⁻¹ *ᵥ g)) ⬝ᵥ g‖ ^ 2 /
        RCLike.re (star (c • (M⁻¹ *ᵥ g)) ⬝ᵥ (M *ᵥ (c • (M⁻¹ *ᵥ g)))) =
      RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
  rw [norm_dotProduct_sq_div_re_quadForm_smul M hc, hM.genRayleighQuotient_inv_mulVec_eq hg]

/-- **Characterization of generalized Rayleigh quotient maximizers**: for `a ≠ 0` and `g ≠ 0`,
`a` attains the maximum `RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))` if and only if `a = c • (M⁻¹ *ᵥ g)`
for some nonzero scalar `c`. -/
theorem PosDef.genRayleighQuotient_eq_iff
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {a g : ι → 𝕜} (ha : a ≠ 0) (hg : g ≠ 0) :
    ‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a)) =
        RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) ↔
      ∃ c : 𝕜, c ≠ 0 ∧ a = c • (M⁻¹ *ᵥ g) := by
  have hαpos : 0 < RCLike.re (star a ⬝ᵥ (M *ᵥ a)) := hM.re_dotProduct_pos ha
  rw [div_eq_iff (ne_of_gt hαpos), mul_comm,
    hM.norm_dotProduct_sq_eq_quadForm_mul_inv_iff a hg]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    rintro rfl
    exact ha (zero_smul _ _)
  · rintro ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩

/-- **Rank-one Hermitian downdate criterion**: for a positive-definite matrix `M`, a real scalar
`c`, and a vector `g`, the rank-one downdate `M - (c : 𝕜) • vecMulVec g (star g)` is positive
definite if and only if `c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) < 1`. -/
theorem PosDef.sub_smul_vecMulVec_posDef_iff
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (c : ℝ) (g : ι → 𝕜) :
    (M - (c : 𝕜) • vecMulVec g (star g)).PosDef ↔
      c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) < 1 := by
  have hH_rank : (vecMulVec g (star g)).IsHermitian := by
    ext i j
    simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hH_sub : (M - (c : 𝕜) • vecMulVec g (star g)).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, hM.isHermitian.eq, hH_rank.eq,
      RCLike.star_def, RCLike.conj_ofReal]
  have hquad : ∀ a : ι → 𝕜,
      RCLike.re (star a ⬝ᵥ ((M - (c : 𝕜) • vecMulVec g (star g)) *ᵥ a)) =
        RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - c * ‖star a ⬝ᵥ g‖ ^ 2 := by
    intro a
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_vecMulVec_mulVec_self_star, map_sub, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  constructor
  · intro hsub
    by_cases hg : g = 0
    · subst hg
      simp
    · have hwne : M⁻¹ *ᵥ g ≠ 0 := by
        intro hw0
        have := congrArg (M *ᵥ ·) hw0
        rw [hM.mulVec_inv_mulVec, mulVec_zero] at this
        exact hg this
      have hpos := hsub.re_dotProduct_pos hwne
      rw [hquad] at hpos
      have hβpos : 0 < RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := hM.inv.re_dotProduct_pos hg
      have hreal : star g ⬝ᵥ (M⁻¹ *ᵥ g) = (RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) : 𝕜) := by
        have him := (RCLike.pos_iff.mp (hM.inv.dotProduct_mulVec_pos hg)).2
        rw [← RCLike.re_add_im (star g ⬝ᵥ (M⁻¹ *ᵥ g)), him]
        simp
      rw [hM.mulVec_inv_mulVec, hM.star_inv_mulVec_dotProduct, hreal, RCLike.norm_ofReal,
        abs_of_pos hβpos, RCLike.ofReal_re] at hpos
      nlinarith
  · intro hgap
    refine PosDef.of_dotProduct_mulVec_pos hH_sub fun a ha ↦ ?_
    rw [RCLike.pos_iff]
    refine ⟨?_, ?_⟩
    · rw [hquad]
      have hαpos : 0 < RCLike.re (star a ⬝ᵥ (M *ᵥ a)) := hM.re_dotProduct_pos ha
      by_cases hc : 0 ≤ c
      · have hcs := hM.norm_dotProduct_sq_le_quadForm_mul_inv a g
        have hmul : c * ‖star a ⬝ᵥ g‖ ^ 2 ≤
            c * (RCLike.re (star a ⬝ᵥ (M *ᵥ a)) * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) :=
          mul_le_mul_of_nonneg_left hcs hc
        nlinarith
      · push Not at hc
        have hsq : 0 ≤ ‖star a ⬝ᵥ g‖ ^ 2 := sq_nonneg _
        nlinarith
    · set A : Matrix ι ι 𝕜 := M - (c : 𝕜) • vecMulVec g (star g)
      have hself : star (star a ⬝ᵥ (A *ᵥ a)) = star a ⬝ᵥ (A *ᵥ a) := by
        calc
          star (star a ⬝ᵥ (A *ᵥ a)) = star (A *ᵥ a) ⬝ᵥ a := (star_dotProduct (A *ᵥ a) a).symm
          _ = (star a ᵥ* Aᴴ) ⬝ᵥ a := by rw [star_mulVec]
          _ = star a ⬝ᵥ (A *ᵥ a) := by rw [← dotProduct_mulVec, hH_sub.eq]
      have him : -(RCLike.im (star a ⬝ᵥ (A *ᵥ a))) = RCLike.im (star a ⬝ᵥ (A *ᵥ a)) := by
        simpa [RCLike.star_def] using congrArg RCLike.im hself
      linarith

/-- **SINR fractional upper bound**: for a positive-definite matrix `M`, a nonnegative real scalar
`c`, and a vector `g` satisfying `c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) < 1`, the fractional
SINR quotient is bounded above for every `a : ι → 𝕜` by the value attained at `M⁻¹ *ᵥ g`. -/
theorem PosDef.sinrQuotient_le_inv_mulVec
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {c : ℝ} (hc : 0 ≤ c) (a g : ι → 𝕜)
    (hgap : c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) < 1) :
    (c * ‖star a ⬝ᵥ g‖ ^ 2) /
        (RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - c * ‖star a ⬝ᵥ g‖ ^ 2) ≤
      (c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) /
        (1 - c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) := by
  have hβnn : 0 ≤ RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := hM.inv.posSemidef.re_dotProduct_nonneg g
  have hden_rhs : 0 < 1 - c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := sub_pos.mpr hgap
  by_cases ha : a = 0
  · subst ha
    simp only [star_zero, zero_dotProduct, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, mulVec_zero, map_zero, sub_self, div_zero]
    exact div_nonneg (mul_nonneg hc hβnn) hden_rhs.le
  · have hαpos : 0 < RCLike.re (star a ⬝ᵥ (M *ᵥ a)) := hM.re_dotProduct_pos ha
    have hcs := hM.norm_dotProduct_sq_le_quadForm_mul_inv a g
    have hmul : c * ‖star a ⬝ᵥ g‖ ^ 2 ≤
        c * (RCLike.re (star a ⬝ᵥ (M *ᵥ a)) * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) :=
      mul_le_mul_of_nonneg_left hcs hc
    have hden_lhs : 0 < RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - c * ‖star a ⬝ᵥ g‖ ^ 2 := by
      nlinarith
    rw [div_le_div_iff₀ hden_lhs hden_rhs]
    nlinarith

/-- **SINR fractional upper bound from rank-one downdate positive-definiteness**: if
`M - (c : 𝕜) • vecMulVec g (star g)` is positive definite and `0 ≤ c`, then the fractional SINR
quotient is bounded above by the value attained at `M⁻¹ *ᵥ g`. -/
theorem PosDef.sinrQuotient_le_inv_mulVec_of_sub_posDef
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) {c : ℝ} (hc : 0 ≤ c) (a g : ι → 𝕜)
    (hsub : (M - (c : 𝕜) • vecMulVec g (star g)).PosDef) :
    (c * ‖star a ⬝ᵥ g‖ ^ 2) /
        (RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - c * ‖star a ⬝ᵥ g‖ ^ 2) ≤
      (c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) /
        (1 - c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) :=
  hM.sinrQuotient_le_inv_mulVec hc a g ((hM.sub_smul_vecMulVec_posDef_iff c g).mp hsub)

/-- **Attainment of the SINR fractional maximum**: when `g ≠ 0`, the vector `M⁻¹ *ᵥ g` attains
the exact SINR quotient `(c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) /
(1 - c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)))`. -/
theorem PosDef.sinrQuotient_inv_mulVec_eq
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (c : ℝ) {g : ι → 𝕜} (hg : g ≠ 0) :
    (c * ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2) /
        (RCLike.re (star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ g))) -
          c * ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2) =
      (c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) /
        (1 - c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) := by
  have hβpos : 0 < RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := hM.inv.re_dotProduct_pos hg
  have hβne : RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) ≠ 0 := ne_of_gt hβpos
  have hreal : star g ⬝ᵥ (M⁻¹ *ᵥ g) = (RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) : 𝕜) := by
    have him := (RCLike.pos_iff.mp (hM.inv.dotProduct_mulVec_pos hg)).2
    rw [← RCLike.re_add_im (star g ⬝ᵥ (M⁻¹ *ᵥ g)), him]
    simp
  rw [hM.mulVec_inv_mulVec, hM.star_inv_mulVec_dotProduct, hreal, RCLike.norm_ofReal,
    abs_of_pos hβpos, RCLike.ofReal_re]
  set β : ℝ := RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))
  have hnum : c * β ^ 2 = β * (c * β) := by ring
  have hden : β - c * β ^ 2 = β * (1 - c * β) := by ring
  rw [hden, hnum, mul_div_mul_left _ _ hβne]

/-- **Scaled attainment of the SINR fractional maximum**: when `g ≠ 0` and `s ≠ 0`, the scaled
vector `s • (M⁻¹ *ᵥ g)` attains the same SINR quotient as `M⁻¹ *ᵥ g`. -/
theorem PosDef.sinrQuotient_smul_inv_mulVec_eq
    {M : Matrix ι ι 𝕜} (hM : M.PosDef) (c : ℝ) {g : ι → 𝕜} (hg : g ≠ 0) {s : 𝕜} (hs : s ≠ 0) :
    (c * ‖star (s • (M⁻¹ *ᵥ g)) ⬝ᵥ g‖ ^ 2) /
        (RCLike.re (star (s • (M⁻¹ *ᵥ g)) ⬝ᵥ (M *ᵥ (s • (M⁻¹ *ᵥ g)))) -
          c * ‖star (s • (M⁻¹ *ᵥ g)) ⬝ᵥ g‖ ^ 2) =
      (c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) /
        (1 - c * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g))) := by
  have hnum : c * ‖star (s • (M⁻¹ *ᵥ g)) ⬝ᵥ g‖ ^ 2 =
      ‖s‖ ^ 2 * (c * ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2) := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, norm_mul, norm_star, mul_pow]
    ring
  have hq : RCLike.re (star (s • (M⁻¹ *ᵥ g)) ⬝ᵥ (M *ᵥ (s • (M⁻¹ *ᵥ g)))) =
      ‖s‖ ^ 2 * RCLike.re (star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ g))) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
  rw [hnum, hq, ← mul_sub, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)),
    hM.sinrQuotient_inv_mulVec_eq c hg]

end General

section Witness

/-- **Non-vacuity witness**: the non-diagonal `2 × 2` complex Hermitian matrix
`M = !![2, I; -I, 2]` is positive definite with `M 0 1 ≠ 0`, and for `g = ![1, I]` its
generalized Rayleigh quotient attains the exact maximum `2` at `M⁻¹ *ᵥ g = g` while strictly
exceeding the value `1 / 2` at `a = ![1, 0]`; moreover, for `c = 1 / 4`, the rank-one downdate
`M - (1 / 4 : ℂ) • vecMulVec g (star g)` is positive definite and the SINR quotient attains
the exact maximum `1` at `M⁻¹ *ᵥ g`, strictly exceeding `1 / 7` at `a = ![1, 0]`. -/
theorem PosDef.exists_nonDiagonal_genRayleigh_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), Complex.I; -Complex.I, 2]
    let g : Fin 2 → ℂ := ![1, Complex.I]
    let a : Fin 2 → ℂ := ![1, 0]
    M.PosDef ∧ M 0 1 ≠ 0 ∧ g ≠ 0 ∧
      RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) = 2 ∧
      ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2 /
          RCLike.re (star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ g))) = 2 ∧
      ‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a)) <
        RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) ∧
      (M - ((1 / 4 : ℝ) : ℂ) • vecMulVec g (star g)).PosDef ∧
      ((1 / 4 : ℝ) * ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2) /
          (RCLike.re (star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ g))) -
            (1 / 4 : ℝ) * ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2) = 1 ∧
      ((1 / 4 : ℝ) * ‖star a ⬝ᵥ g‖ ^ 2) /
          (RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - (1 / 4 : ℝ) * ‖star a ⬝ᵥ g‖ ^ 2) < 1 := by
  intro M g a
  have hH : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    rw [RCLike.pos_iff]
    have hq : star x ⬝ᵥ (M *ᵥ x) =
        ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + Complex.I * x 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [M, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, of_apply,
        cons_val', empty_val', cons_val_fin_one, cons_val_zero, cons_val_one, Complex.star_def]
      have h0 : (starRingEnd ℂ) (x 0) * x 0 = (‖x 0‖ : ℂ) ^ 2 := by
        simpa [RCLike.star_def] using (RCLike.conj_mul (x 0))
      have h1 : (starRingEnd ℂ) (x 1) * x 1 = (‖x 1‖ : ℂ) ^ 2 := by
        simpa [RCLike.star_def] using (RCLike.conj_mul (x 1))
      have h01 : (starRingEnd ℂ) (x 0 + Complex.I * x 1) * (x 0 + Complex.I * x 1) =
          (‖x 0 + Complex.I * x 1‖ : ℂ) ^ 2 := by
        simpa [RCLike.star_def] using (RCLike.conj_mul (x 0 + Complex.I * x 1))
      push_cast
      rw [← h0, ← h1, ← h01]
      simp only [map_add, map_mul, Complex.conj_I]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hq]
    refine ⟨?_, by simp only [RCLike.im_to_complex, Complex.ofReal_im]⟩
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hpos : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rcases hne with h0 | h1
      · positivity
      · positivity
    have hnn : 0 ≤ ‖x 0 + Complex.I * x 1‖ ^ 2 := sq_nonneg _
    linarith
  have hM01 : M 0 1 ≠ 0 := by
    simp [M]
  have hg : g ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [g] at this
  have hMg : M *ᵥ g = g := by
    ext i
    fin_cases i <;> simp [M, g, mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf
  have hMinvg : M⁻¹ *ᵥ g = g := by
    calc
      M⁻¹ *ᵥ g = M⁻¹ *ᵥ (M *ᵥ g) := by rw [hMg]
      _ = g := hM.inv_mulVec_mulVec g
  have hβ : RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) = 2 := by
    rw [hMinvg]
    simp [g, dotProduct, Fin.sum_univ_two]
    norm_num
  have hopt : ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2 /
      RCLike.re (star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ g))) = 2 := by
    rw [hM.genRayleighQuotient_inv_mulVec_eq hg, hβ]
  have hag : star a ⬝ᵥ g = 1 := by
    simp [a, g, dotProduct, Fin.sum_univ_two]
  have haMa : RCLike.re (star a ⬝ᵥ (M *ᵥ a)) = 2 := by
    simp [a, M, mulVec, dotProduct, Fin.sum_univ_two]
  have hstrict : ‖star a ⬝ᵥ g‖ ^ 2 / RCLike.re (star a ⬝ᵥ (M *ᵥ a)) <
      RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) := by
    rw [hag, haMa, hβ]
    norm_num
  have hsub : (M - ((1 / 4 : ℝ) : ℂ) • vecMulVec g (star g)).PosDef := by
    have hgap : (1 / 4 : ℝ) * RCLike.re (star g ⬝ᵥ (M⁻¹ *ᵥ g)) < 1 := by
      rw [hβ]
      norm_num
    simpa [RCLike.ofReal_eq_complex_ofReal] using
      (hM.sub_smul_vecMulVec_posDef_iff (1 / 4 : ℝ) g).mpr hgap
  have hsinr_opt : ((1 / 4 : ℝ) * ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2) /
      (RCLike.re (star (M⁻¹ *ᵥ g) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ g))) -
        (1 / 4 : ℝ) * ‖star (M⁻¹ *ᵥ g) ⬝ᵥ g‖ ^ 2) = 1 := by
    rw [hM.sinrQuotient_inv_mulVec_eq (1 / 4 : ℝ) hg, hβ]
    norm_num
  have hsinr_strict : ((1 / 4 : ℝ) * ‖star a ⬝ᵥ g‖ ^ 2) /
      (RCLike.re (star a ⬝ᵥ (M *ᵥ a)) - (1 / 4 : ℝ) * ‖star a ⬝ᵥ g‖ ^ 2) < 1 := by
    rw [hag, haMa]
    norm_num
  exact ⟨hM, hM01, hg, hβ, hopt, hstrict, hsub, hsinr_opt, hsinr_strict⟩

end Witness

end Matrix

end
