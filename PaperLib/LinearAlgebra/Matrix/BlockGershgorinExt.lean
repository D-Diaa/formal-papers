/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Minimum Singular Values, Complexified Shifts, and Weighted Block Gershgorin Theory

This module develops Feingold--Varga block Gershgorin eigenvalue localization and weighted
block-dominance Hurwitz stability criteria for continuous linear operators on orthogonal direct
sums of finite-dimensional real inner product spaces:

1. **Minimum singular value (`ContinuousLinearMap.minSingularValue`)**:
   the lower-bound modulus $\sigma_{\min}(T) = \inf_{v \neq 0} \|T v\| / \|v\|$ on real seminormed
   and normed spaces, with nonnegativity, the unconditional lower bound
   $\sigma_{\min}(T) \|v\| \le \|T v\|$, scalar homogeneity $\sigma_{\min}(c \cdot T) =
   |c| \sigma_{\min}(T)$, unit-sphere representation, injectivity equivalence on nontrivial
   finite-dimensional spaces, and the inverse operator-norm identity
   $\sigma_{\min}(e) = \|e^{-1}\|^{-1}$ for continuous linear equivalences.
2. **Complexified shift operators (`ContinuousLinearMap.complexShift`)**:
   the operator $M_{\mathbb{C}} - s I$ realized on $H \oplus_{\ell^2} H$ (`WithLp 2 (H × H)`), its
   squared-norm and real inner-product formulas, dissipative and symmetric negative-definite
   resolvent lower bounds on the closed right half-plane $\mathrm{Re}(s) \ge 0$, the
   characteristic-polynomial root bridge
   (`aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero`), and automatic bijectivity of
   Hurwitz-stable operators (`IsHurwitzStable.bijective`).
3. **Orthogonal direct-sum blocks and weighted Feingold--Varga theory**:
   orthogonal direct-sum decompositions (`Submodule.IsOrthogonalDirectSum`), projector resolution
   and Pythagorean norm decomposition, restricted and ambient block operators
   (`ContinuousLinearMap.orthBlock`, `ContinuousLinearMap.orthBlockAmbient`), equality of restricted
   and ambient block norms, quotient-supremum characterization, the weighted Feingold--Varga block
   Gershgorin localization theorem (`exists_minSingularValue_complexShift_le_weighted_sum`), and
   weighted, unweighted, dissipative, and symmetric negative-definite block-Gershgorin Hurwitz and
   automorphism criteria (`isHurwitzStable_and_bijective_of_weighted_blockGershgorin`).
4. **Separation from scalar Gershgorin and sharpness witnesses**:
   explicit $4 \times 4$ operators on `EuclideanSpace ℝ (Fin 4)` partitioned into two $2 \times 2$
   orthogonal blocks with strong intra-block skew-symmetric coupling, separating block Gershgorin
   Hurwitz certification from scalar (and weighted scalar) Gershgorin failure, together with an
   unstable sharpness witness when off-diagonal coupling exceeds the block singular-value margin.

## Main declarations

- Minimum singular value: `ContinuousLinearMap.minSingularValue`,
  `ContinuousLinearMap.minSingularValue_def`, `ContinuousLinearMap.minSingularValue_nonneg`,
  `ContinuousLinearMap.minSingularValue_mul_norm_le`, `ContinuousLinearMap.minSingularValue_zero`,
  `ContinuousLinearMap.minSingularValue_neg`, `ContinuousLinearMap.minSingularValue_smul`,
  `ContinuousLinearMap.minSingularValue_eq_sInf_sphere`,
  `ContinuousLinearMap.injective_of_minSingularValue_pos`,
  `ContinuousLinearMap.minSingularValue_le_opNorm`, `ContinuousLinearMap.le_minSingularValue_iff`,
  `ContinuousLinearMap.minSingularValue_id`,
  `ContinuousLinearMap.minSingularValue_continuousLinearEquiv`,
  `ContinuousLinearMap.minSingularValue_continuousLinearEquiv_pos`,
  `ContinuousLinearMap.minSingularValue_pos_iff_injective`.
- Complexified shift operators: `ContinuousLinearMap.complexShift`,
  `ContinuousLinearMap.complexShift_def`, `ContinuousLinearMap.ofLp_complexShift_apply`,
  `ContinuousLinearMap.norm_complexShift_sq`,
  `ContinuousLinearMap.minSingularValue_complexShift_zero`,
  `ContinuousLinearMap.le_iInf_minSingularValue_complexShift`,
  `ContinuousLinearMap.iInf_minSingularValue_complexShift_le`,
  `ContinuousLinearMap.inner_complexShift_self`,
  `ContinuousLinearMap.norm_complexShift_sq_of_inner_eq`,
  `ContinuousLinearMap.add_re_le_minSingularValue_complexShift`,
  `ContinuousLinearMap.le_minSingularValue_complexShift_of_inner_le`,
  `ContinuousLinearMap.sqrt_add_sq_le_minSingularValue_complexShift_of_inner_eq`,
  `ContinuousLinearMap.le_minSingularValue_complexShift_of_inner_eq`,
  `ContinuousLinearMap.aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero`,
  `ContinuousLinearMap.IsHurwitzStable.bijective`,
  `ContinuousLinearMap.IsHurwitzStable.toContinuousLinearEquiv`,
  `ContinuousLinearMap.IsHurwitzStable.isUnit`.
- Orthogonal direct sums and block Gershgorin criteria:
  `Submodule.IsOrthogonalDirectSum`, `Submodule.isOrthogonalDirectSum_def`,
  `Submodule.isOrthogonalDirectSum_iff`,
  `Submodule.isOrthogonalDirectSum_iff_inner_eq_zero_and_sum_starProjection`,
  `Submodule.IsOrthogonalDirectSum.sum_starProjection`,
  `Submodule.IsOrthogonalDirectSum.norm_sq_eq_sum_norm_starProjection_sq`,
  `ContinuousLinearMap.orthBlock`, `ContinuousLinearMap.orthBlock_def`,
  `ContinuousLinearMap.orthBlock_apply`, `ContinuousLinearMap.coe_orthBlock_apply`,
  `ContinuousLinearMap.orthBlockAmbient`, `ContinuousLinearMap.orthBlockAmbient_def`,
  `ContinuousLinearMap.orthBlockAmbient_apply`,
  `ContinuousLinearMap.norm_orthBlock_eq_norm_orthBlockAmbient`,
  `ContinuousLinearMap.sum_orthBlockAmbient_apply`,
  `ContinuousLinearMap.norm_orthBlock_eq_sSup`,
  `ContinuousLinearMap.exists_minSingularValue_complexShift_le_weighted_sum_of_eq_zero`,
  `ContinuousLinearMap.exists_minSingularValue_complexShift_le_weighted_sum`,
  `ContinuousLinearMap.exists_minSingularValue_complexShift_le_sum`,
  `ContinuousLinearMap.isHurwitzStable_and_bijective_of_weighted_blockGershgorin`,
  `ContinuousLinearMap.equivOfWeightedBlockGershgorin`,
  `ContinuousLinearMap.isUnit_of_weighted_blockGershgorin`,
  `ContinuousLinearMap.isHurwitzStable_and_bijective_of_blockGershgorin`,
  `ContinuousLinearMap.isHurwitzStable_and_bijective_of_inner_le_weighted_blockGershgorin`,
  `ContinuousLinearMap.isHurwitzStable_and_bijective_of_inner_eq_weighted_blockGershgorin`.
- Four-dimensional separation and sharpness witnesses:
  `ContinuousLinearMap.blockGershgorinSubspace`,
  `ContinuousLinearMap.isOrthogonalDirectSum_blockGershgorinSubspace`,
  `ContinuousLinearMap.blockSkewCoupledMatrix`,
  `ContinuousLinearMap.blockSkewCoupledCLM`,
  `ContinuousLinearMap.scalar_gershgorin_fails_blockSkewCoupledMatrix`,
  `ContinuousLinearMap.weighted_scalar_gershgorin_fails_blockSkewCoupledMatrix`,
  `ContinuousLinearMap.isHurwitzStable_and_bijective_blockSkewCoupledCLM`,
  `ContinuousLinearMap.blockStrongCoupledCLM`,
  `ContinuousLinearMap.offDiag_gt_diag_margin_and_not_isHurwitzStable_blockStrongCoupledCLM`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace ContinuousLinearMap

/-! ### Minimum Singular Value of a Continuous Linear Operator -/

section SeminormedMinSingularValue

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The minimum singular value (lower-bound modulus) of a continuous linear map `T : X →L[ℝ] Y`,
defined as `sInf {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = ‖T v‖ / ‖v‖}`. -/
noncomputable def minSingularValue (T : X →L[ℝ] Y) : ℝ :=
  sInf {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = ‖T v‖ / ‖v‖}

/-- Definitional unfolding of `ContinuousLinearMap.minSingularValue`. -/
theorem minSingularValue_def (T : X →L[ℝ] Y) :
    T.minSingularValue = sInf {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = ‖T v‖ / ‖v‖} :=
  rfl

private lemma bddBelow_quotientSet (T : X →L[ℝ] Y) :
    BddBelow {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = ‖T v‖ / ‖v‖} :=
  ⟨0, by rintro _ ⟨v, _, rfl⟩; exact div_nonneg (norm_nonneg _) (norm_nonneg _)⟩

/-- The minimum singular value of any continuous linear map is nonnegative. -/
theorem minSingularValue_nonneg (T : X →L[ℝ] Y) : 0 ≤ T.minSingularValue :=
  Real.sInf_nonneg (by rintro _ ⟨v, _, rfl⟩; exact div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Unconditional lower bound `T.minSingularValue * ‖v‖ ≤ ‖T v‖` for every `v : X`, requiring no
nontriviality assumption on `X`. -/
theorem minSingularValue_mul_norm_le (T : X →L[ℝ] Y) (v : X) :
    T.minSingularValue * ‖v‖ ≤ ‖T v‖ := by
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · rw [← hv0, mul_zero]; exact norm_nonneg (T v)
  · have hvne : v ≠ 0 := by rintro rfl; simp at hvpos
    exact (le_div_iff₀ hvpos).mp (csInf_le (bddBelow_quotientSet T) ⟨v, hvne, rfl⟩)

/-- The minimum singular value of the zero operator is `0`. -/
@[simp]
theorem minSingularValue_zero : (0 : X →L[ℝ] Y).minSingularValue = 0 := by
  by_cases hne : ∃ v : X, v ≠ 0
  · obtain ⟨v, hv⟩ := hne
    refine le_antisymm ?_ (minSingularValue_nonneg _)
    have hle := csInf_le (bddBelow_quotientSet (0 : X →L[ℝ] Y)) ⟨v, hv, rfl⟩
    rw [minSingularValue_def]
    simpa using hle
  · have hemp : {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = ‖(0 : X →L[ℝ] Y) v‖ / ‖v‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨v, hv, _⟩ ↦ hne ⟨v, hv⟩
    rw [minSingularValue_def, hemp, Real.sInf_empty]

private lemma mul_minSingularValue_le_smul (c : ℝ) (T : X →L[ℝ] Y) :
    |c| * T.minSingularValue ≤ (c • T).minSingularValue := by
  by_cases hne : ∃ v : X, v ≠ 0
  · obtain ⟨v₀, hv₀⟩ := hne
    refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hle : T.minSingularValue ≤ ‖T v‖ / ‖v‖ := csInf_le (bddBelow_quotientSet T) ⟨v, hv, rfl⟩
    calc
      |c| * T.minSingularValue ≤ |c| * (‖T v‖ / ‖v‖) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg c)
      _ = ‖(c • T) v‖ / ‖v‖ := by simp [norm_smul, Real.norm_eq_abs, mul_div_assoc]
  · have hemp₁ : {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = ‖T v‖ / ‖v‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨v, hv, _⟩ ↦ hne ⟨v, hv⟩
    have hemp₂ : {r : ℝ | ∃ v : X, v ≠ 0 ∧ r = ‖(c • T) v‖ / ‖v‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨v, hv, _⟩ ↦ hne ⟨v, hv⟩
    rw [minSingularValue_def, minSingularValue_def, hemp₁, hemp₂, Real.sInf_empty, mul_zero]

/-- Scalar homogeneity: `(c • T).minSingularValue = |c| * T.minSingularValue`. -/
theorem minSingularValue_smul (c : ℝ) (T : X →L[ℝ] Y) :
    (c • T).minSingularValue = |c| * T.minSingularValue := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm ?_ (mul_minSingularValue_le_smul c T)
    have hinv := mul_minSingularValue_le_smul c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    have hpos : 0 < |c| := abs_pos.mpr hc
    have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
    rwa [mul_inv_cancel_left₀ hpos.ne'] at hmul

/-- Negating an operator preserves its minimum singular value. -/
@[simp]
theorem minSingularValue_neg (T : X →L[ℝ] Y) : (-T).minSingularValue = T.minSingularValue := by
  simpa using minSingularValue_smul (-1 : ℝ) T

end SeminormedMinSingularValue

section NormedMinSingularValue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- On a real normed space, `T.minSingularValue` coincides with the infimum of `‖T u‖` over the
unit sphere `Metric.sphere (0 : X) 1`. -/
theorem minSingularValue_eq_sInf_sphere (T : X →L[ℝ] Y) :
    T.minSingularValue = sInf ((fun u : X ↦ ‖T u‖) '' Metric.sphere (0 : X) 1) := by
  rw [minSingularValue_def]
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hvpos.ne'], ?_⟩
    dsimp only
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), div_eq_inv_mul]
  · rintro ⟨u, hu, rfl⟩
    have hunorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hune : u ≠ 0 := by rintro rfl; simp at hunorm
    exact ⟨u, hune, by rw [hunorm, div_one]⟩

/-- Any continuous linear map with strictly positive minimum singular value is injective. -/
theorem injective_of_minSingularValue_pos {T : X →L[ℝ] Y} (hpos : 0 < T.minSingularValue) :
    Function.Injective T := by
  intro x y hxy
  have hle := T.minSingularValue_mul_norm_le (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (norm_nonneg _)))

section NontrivialNormed

variable [Nontrivial X]

/-- On a nontrivial normed space, `T.minSingularValue` is at most the operator norm `‖T‖`. -/
theorem minSingularValue_le_opNorm (T : X →L[ℝ] Y) : T.minSingularValue ≤ ‖T‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc
    T.minSingularValue ≤ ‖T v‖ / ‖v‖ := csInf_le (bddBelow_quotientSet T) ⟨v, hv, rfl⟩
    _ ≤ (‖T‖ * ‖v‖) / ‖v‖ := div_le_div_of_nonneg_right (T.le_opNorm v) hvpos.le
    _ = ‖T‖ := mul_div_cancel_right₀ ‖T‖ hvpos.ne'

/-- Universal lower-bound characterization of `T.minSingularValue` on a nontrivial normed space:
`c ≤ T.minSingularValue` if and only if `c * ‖v‖ ≤ ‖T v‖` for all `v : X`. -/
theorem le_minSingularValue_iff {T : X →L[ℝ] Y} {c : ℝ} :
    c ≤ T.minSingularValue ↔ ∀ v : X, c * ‖v‖ ≤ ‖T v‖ := by
  refine ⟨fun h v ↦ (mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans
      (T.minSingularValue_mul_norm_le v), fun h ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  refine le_csInf ⟨‖T v₀‖ / ‖v₀‖, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr (h v)

/-- On a nontrivial real normed space, the identity operator has minimum singular value `1`. -/
@[simp]
theorem minSingularValue_id : (ContinuousLinearMap.id ℝ X).minSingularValue = 1 := by
  refine le_antisymm ?_ (le_minSingularValue_iff.mpr fun v ↦ by simp)
  simpa using minSingularValue_le_opNorm (ContinuousLinearMap.id ℝ X)

/-- For a continuous linear equivalence `e : X ≃L[ℝ] Y` on a nontrivial real normed space, the
minimum singular value equals the reciprocal operator norm `‖(e.symm : Y →L[ℝ] X)‖⁻¹`. -/
theorem minSingularValue_continuousLinearEquiv (e : X ≃L[ℝ] Y) :
    (e : X →L[ℝ] Y).minSingularValue = ‖(e.symm : Y →L[ℝ] X)‖⁻¹ := by
  have hsymm_ne : (e.symm : Y →L[ℝ] X) ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hx0 : (e.symm : Y →L[ℝ] X) (e x) = 0 := by simp [h0]
    exact hx (by simpa using hx0)
  have hsymm_pos : 0 < ‖(e.symm : Y →L[ℝ] X)‖ := norm_pos_iff.mpr hsymm_ne
  have hge : ‖(e.symm : Y →L[ℝ] X)‖⁻¹ ≤ (e : X →L[ℝ] Y).minSingularValue := by
    refine le_minSingularValue_iff.mpr fun v ↦ ?_
    have hv : ‖v‖ ≤ ‖(e.symm : Y →L[ℝ] X)‖ * ‖e v‖ := by
      simpa using (e.symm : Y →L[ℝ] X).le_opNorm (e v)
    exact (inv_mul_le_iff₀ hsymm_pos).mpr hv
  have hσ_pos : 0 < (e : X →L[ℝ] Y).minSingularValue :=
    lt_of_lt_of_le (inv_pos.mpr hsymm_pos) hge
  have hle : (e : X →L[ℝ] Y).minSingularValue ≤ ‖(e.symm : Y →L[ℝ] X)‖⁻¹ := by
    have hop : ‖(e.symm : Y →L[ℝ] X)‖ ≤ ((e : X →L[ℝ] Y).minSingularValue)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun y ↦ ?_
      have hbound := (e : X →L[ℝ] Y).minSingularValue_mul_norm_le (e.symm y)
      have hre : ‖(e : X →L[ℝ] Y) (e.symm y)‖ = ‖y‖ := by simp
      rw [hre] at hbound
      exact (le_inv_mul_iff₀ hσ_pos).mpr hbound
    exact (le_inv_comm₀ hσ_pos hsymm_pos).mpr hop
  exact le_antisymm hle hge

/-- Every continuous linear equivalence on a nontrivial real normed space has strictly positive
minimum singular value. -/
theorem minSingularValue_continuousLinearEquiv_pos (e : X ≃L[ℝ] Y) :
    0 < (e : X →L[ℝ] Y).minSingularValue := by
  rw [minSingularValue_continuousLinearEquiv]
  refine inv_pos.mpr (norm_pos_iff.mpr fun h0 ↦ ?_)
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx0 : (e.symm : Y →L[ℝ] X) (e x) = 0 := by simp [h0]
  exact hx (by simpa using hx0)

/-- On a nontrivial finite-dimensional real normed space, `0 < T.minSingularValue` if and only if
`T` is injective. -/
theorem minSingularValue_pos_iff_injective [FiniteDimensional ℝ X] {T : X →L[ℝ] Y} :
    0 < T.minSingularValue ↔ Function.Injective T := by
  refine ⟨injective_of_minSingularValue_pos, fun hinj ↦ ?_⟩
  have hsphere_ne : (Metric.sphere (0 : X) 1).Nonempty :=
    (NormedSpace.sphere_nonempty (E := X) (x := 0) (r := 1)).mpr zero_le_one
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn hsphere_ne
    (continuous_norm.comp T.continuous).continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀
  have hu₀_ne : u₀ ≠ 0 := by rintro rfl; simp at hu₀_norm
  have hpos : 0 < ‖T u₀‖ := norm_pos_iff.mpr fun h0 ↦ hu₀_ne (hinj (by rw [h0, map_zero]))
  refine lt_of_lt_of_le hpos ?_
  rw [minSingularValue_eq_sInf_sphere]
  refine le_csInf (hsphere_ne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hmin hu

end NontrivialNormed

end NormedMinSingularValue

/-! ### Complexified Shift Operators on Real Normed and Inner Product Spaces -/

section ComplexShiftNormed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The complexified shift operator `M_ℂ - s • I` realized on the `ℓ²`-product `WithLp 2 (H × H)`
(`H ⊕_{ℓ²} H ≃ H ⊗_ℝ ℂ`), mapping `w` with `(u, v) = WithLp.ofLp w` to
`WithLp.toLp 2 (M u - s.re • u + s.im • v, M v - s.re • v - s.im • u)`. -/
noncomputable def complexShift (M : H →L[ℝ] H) (s : ℂ) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm : H × H →L[ℝ] WithLp 2 (H × H)).comp
    (((M - s.re • ContinuousLinearMap.id ℝ H).comp (WithLp.fstL 2 ℝ H H) +
        (s.im • ContinuousLinearMap.id ℝ H).comp (WithLp.sndL 2 ℝ H H)).prod
      ((M - s.re • ContinuousLinearMap.id ℝ H).comp (WithLp.sndL 2 ℝ H H) -
        (s.im • ContinuousLinearMap.id ℝ H).comp (WithLp.fstL 2 ℝ H H)))

/-- Definitional unfolding of `ContinuousLinearMap.complexShift`. -/
theorem complexShift_def (M : H →L[ℝ] H) (s : ℂ) :
    M.complexShift s =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm : H × H →L[ℝ] WithLp 2 (H × H)).comp
        (((M - s.re • ContinuousLinearMap.id ℝ H).comp (WithLp.fstL 2 ℝ H H) +
            (s.im • ContinuousLinearMap.id ℝ H).comp (WithLp.sndL 2 ℝ H H)).prod
          ((M - s.re • ContinuousLinearMap.id ℝ H).comp (WithLp.sndL 2 ℝ H H) -
            (s.im • ContinuousLinearMap.id ℝ H).comp (WithLp.fstL 2 ℝ H H))) :=
  rfl

@[simp, grind =]
theorem ofLp_complexShift_apply (M : H →L[ℝ] H) (s : ℂ) (w : WithLp 2 (H × H)) :
    WithLp.ofLp (M.complexShift s w) =
      (M (WithLp.ofLp w).1 - s.re • (WithLp.ofLp w).1 + s.im • (WithLp.ofLp w).2,
        M (WithLp.ofLp w).2 - s.re • (WithLp.ofLp w).2 - s.im • (WithLp.ofLp w).1) :=
  rfl

/-- Exact `ℓ²`-squared-norm formula for `M.complexShift s w`. -/
theorem norm_complexShift_sq (M : H →L[ℝ] H) (s : ℂ) (w : WithLp 2 (H × H)) :
    ‖M.complexShift s w‖ ^ 2 =
      ‖M (WithLp.ofLp w).1 - s.re • (WithLp.ofLp w).1 + s.im • (WithLp.ofLp w).2‖ ^ 2 +
        ‖M (WithLp.ofLp w).2 - s.re • (WithLp.ofLp w).2 - s.im • (WithLp.ofLp w).1‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- At shift `s = 0` on a nontrivial space `H`, `(M.complexShift 0).minSingularValue` equals
`M.minSingularValue`. -/
@[simp]
theorem minSingularValue_complexShift_zero [Nontrivial H] (M : H →L[ℝ] H) :
    (M.complexShift 0).minSingularValue = M.minSingularValue := by
  have : Nontrivial (WithLp 2 (H × H)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact ⟨WithLp.toLp 2 (x, 0), 0, fun h ↦ hx (congrArg (fun z ↦ (WithLp.ofLp z).1) h)⟩
  refine le_antisymm (le_minSingularValue_iff.mpr fun u ↦ ?_)
    (le_minSingularValue_iff.mpr fun w ↦ ?_)
  · let w : WithLp 2 (H × H) := WithLp.toLp 2 (u, 0)
    have hw : ‖w‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg u)).mp (by simp [w])
    have hMw : ‖M.complexShift 0 w‖ = ‖M u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [w, norm_complexShift_sq])
    simpa [hw, hMw] using (M.complexShift 0).minSingularValue_mul_norm_le w
  · have h1 := pow_le_pow_left₀ (mul_nonneg M.minSingularValue_nonneg (norm_nonneg _))
      (M.minSingularValue_mul_norm_le (WithLp.ofLp w).1) 2
    have h2 := pow_le_pow_left₀ (mul_nonneg M.minSingularValue_nonneg (norm_nonneg _))
      (M.minSingularValue_mul_norm_le (WithLp.ofLp w).2) 2
    have hw_sq : ‖w‖ ^ 2 = ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 w
    have hsq : (M.minSingularValue * ‖w‖) ^ 2 ≤ ‖M.complexShift 0 w‖ ^ 2 := by
      calc
        (M.minSingularValue * ‖w‖) ^ 2
          = (M.minSingularValue * ‖(WithLp.ofLp w).1‖) ^ 2 +
              (M.minSingularValue * ‖(WithLp.ofLp w).2‖) ^ 2 := by
              rw [mul_pow, hw_sq]; ring
        _ ≤ ‖M (WithLp.ofLp w).1‖ ^ 2 + ‖M (WithLp.ofLp w).2‖ ^ 2 := add_le_add h1 h2
        _ = ‖M.complexShift 0 w‖ ^ 2 := by simp [norm_complexShift_sq]
    exact (sq_le_sq₀ (mul_nonneg M.minSingularValue_nonneg (norm_nonneg w))
      (norm_nonneg _)).mp hsq

/-- Lower bound for the closed right half-plane infimum
`⨅ s : {z : ℂ // 0 ≤ z.re}, (M.complexShift s.1).minSingularValue`. -/
theorem le_iInf_minSingularValue_complexShift (M : H →L[ℝ] H) {c : ℝ}
    (h : ∀ s : ℂ, 0 ≤ s.re → c ≤ (M.complexShift s).minSingularValue) :
    c ≤ ⨅ s : {z : ℂ // 0 ≤ z.re}, (M.complexShift s.1).minSingularValue := by
  have : Nonempty {z : ℂ // 0 ≤ z.re} := ⟨⟨0, by simp⟩⟩
  exact le_ciInf fun s ↦ h s.1 s.2

/-- Pointwise evaluation upper bound on the closed right half-plane infimum
`⨅ z : {z : ℂ // 0 ≤ z.re}, (M.complexShift z.1).minSingularValue`. -/
theorem iInf_minSingularValue_complexShift_le (M : H →L[ℝ] H) {s : ℂ} (hs : 0 ≤ s.re) :
    (⨅ z : {z : ℂ // 0 ≤ z.re}, (M.complexShift z.1).minSingularValue) ≤
      (M.complexShift s).minSingularValue :=
  ciInf_le (f := fun z : {z : ℂ // 0 ≤ z.re} ↦ (M.complexShift z.1).minSingularValue)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ minSingularValue_nonneg _⟩ ⟨s, hs⟩

end ComplexShiftNormed

section ComplexShiftInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real inner product of `M.complexShift s w` with `w`: the imaginary-part cross terms cancel
identically by symmetry of the real inner product. -/
theorem inner_complexShift_self (M : H →L[ℝ] H) (s : ℂ) (w : WithLp 2 (H × H)) :
    ⟪M.complexShift s w, w⟫_ℝ =
      ⟪M (WithLp.ofLp w).1, (WithLp.ofLp w).1⟫_ℝ +
        ⟪M (WithLp.ofLp w).2, (WithLp.ofLp w).2⟫_ℝ - s.re * ‖w‖ ^ 2 := by
  have hw_sq : ‖w‖ ^ 2 = ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 w
  rw [WithLp.prod_inner_apply, ofLp_complexShift_apply, hw_sq]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm (WithLp.ofLp w).2 (WithLp.ofLp w).1]
  ring

/-- For a symmetric operator `M` (`∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ`), the squared norm of
`M.complexShift s w` splits orthogonally into real-shift and imaginary-shift components. -/
theorem norm_complexShift_sq_of_inner_eq {M : H →L[ℝ] H}
    (hsym : ∀ x y : H, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) (s : ℂ) (w : WithLp 2 (H × H)) :
    ‖M.complexShift s w‖ ^ 2 =
      ‖M (WithLp.ofLp w).1 - s.re • (WithLp.ofLp w).1‖ ^ 2 +
        ‖M (WithLp.ofLp w).2 - s.re • (WithLp.ofLp w).2‖ ^ 2 + s.im ^ 2 * ‖w‖ ^ 2 := by
  let u := (WithLp.ofLp w).1
  let v := (WithLp.ofLp w).2
  have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
  have hLsym : ⟪M u - s.re • u, v⟫_ℝ = ⟪M v - s.re • v, u⟫_ℝ := by
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [hsym u v, real_inner_comm u (M v), real_inner_comm u v]
  calc
    ‖M.complexShift s w‖ ^ 2
      = ‖(M u - s.re • u) + s.im • v‖ ^ 2 + ‖(M v - s.re • v) - s.im • u‖ ^ 2 :=
        norm_complexShift_sq M s w
    _ = ‖M u - s.re • u‖ ^ 2 + ‖M v - s.re • v‖ ^ 2 + s.im ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        rw [norm_add_sq_real (M u - s.re • u) (s.im • v),
          norm_sub_sq_real (M v - s.re • v) (s.im • u),
          inner_smul_right, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [hLsym]
        ring
    _ = ‖M u - s.re • u‖ ^ 2 + ‖M v - s.re • v‖ ^ 2 + s.im ^ 2 * ‖w‖ ^ 2 := by
        rw [hw_sq]

section NontrivialInner

variable [Nontrivial H]

/-- Dissipative / numerical-range lower bound on `(M.complexShift s).minSingularValue`: if
`⟪M x, x⟫_ℝ ≤ -μ * ‖x‖ ^ 2` for all `x : H` (without requiring symmetry of `M`), then
`μ + s.re ≤ (M.complexShift s).minSingularValue` for every `s : ℂ`. -/
theorem add_re_le_minSingularValue_complexShift {M : H →L[ℝ] H} {μ : ℝ}
    (hneg : ∀ x : H, ⟪M x, x⟫_ℝ ≤ -μ * ‖x‖ ^ 2) (s : ℂ) :
    μ + s.re ≤ (M.complexShift s).minSingularValue := by
  have : Nontrivial (WithLp 2 (H × H)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact ⟨WithLp.toLp 2 (x, 0), 0, fun h ↦ hx (congrArg (fun z ↦ (WithLp.ofLp z).1) h)⟩
  refine le_minSingularValue_iff.mpr fun w ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
  · rw [← hw0, mul_zero]; exact norm_nonneg _
  · have h1 : ⟪M (WithLp.ofLp w).1, (WithLp.ofLp w).1⟫_ℝ ≤ -μ * ‖(WithLp.ofLp w).1‖ ^ 2 :=
      hneg (WithLp.ofLp w).1
    have h2 : ⟪M (WithLp.ofLp w).2, (WithLp.ofLp w).2⟫_ℝ ≤ -μ * ‖(WithLp.ofLp w).2‖ ^ 2 :=
      hneg (WithLp.ofLp w).2
    have hnorm : ‖w‖ ^ 2 = ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 w
    have hinner : ⟪M.complexShift s w, w⟫_ℝ ≤ -(μ + s.re) * ‖w‖ ^ 2 := by
      rw [inner_complexShift_self, show -(μ + s.re) * ‖w‖ ^ 2 =
        -μ * ‖(WithLp.ofLp w).1‖ ^ 2 + -μ * ‖(WithLp.ofLp w).2‖ ^ 2 - s.re * ‖w‖ ^ 2 by
          rw [hnorm]; ring]
      linarith
    have hcs : (μ + s.re) * ‖w‖ ^ 2 ≤ ‖M.complexShift s w‖ * ‖w‖ := by
      calc
        (μ + s.re) * ‖w‖ ^ 2 ≤ -⟪M.complexShift s w, w⟫_ℝ := by linarith
        _ = ⟪-(M.complexShift s w), w⟫_ℝ := (inner_neg_left _ _).symm
        _ ≤ ‖-(M.complexShift s w)‖ * ‖w‖ := real_inner_le_norm _ _
        _ = ‖M.complexShift s w‖ * ‖w‖ := by rw [norm_neg]
    nlinarith

/-- Uniform closed right half-plane lower bound `μ ≤ (M.complexShift s).minSingularValue` for any
dissipative operator satisfying `⟪M x, x⟫_ℝ ≤ -μ * ‖x‖ ^ 2` whenever `0 ≤ s.re`. -/
theorem le_minSingularValue_complexShift_of_inner_le {M : H →L[ℝ] H} {μ : ℝ}
    (hneg : ∀ x : H, ⟪M x, x⟫_ℝ ≤ -μ * ‖x‖ ^ 2) {s : ℂ} (hs : 0 ≤ s.re) :
    μ ≤ (M.complexShift s).minSingularValue :=
  (le_add_of_nonneg_right hs).trans (add_re_le_minSingularValue_complexShift hneg s)

/-- Sharp Euclidean complex-modulus lower bound
`Real.sqrt ((μ + s.re) ^ 2 + s.im ^ 2) ≤ (M.complexShift s).minSingularValue` for symmetric
negative-definite operators `M` (`0 < μ`, `0 ≤ s.re`). -/
theorem sqrt_add_sq_le_minSingularValue_complexShift_of_inner_eq {M : H →L[ℝ] H}
    (hsym : ∀ x y : H, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hneg : ∀ x : H, ⟪M x, x⟫_ℝ ≤ -μ * ‖x‖ ^ 2) {s : ℂ} (hs : 0 ≤ s.re) :
    Real.sqrt ((μ + s.re) ^ 2 + s.im ^ 2) ≤ (M.complexShift s).minSingularValue := by
  have : Nontrivial (WithLp 2 (H × H)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact ⟨WithLp.toLp 2 (x, 0), 0, fun h ↦ hx (congrArg (fun z ↦ (WithLp.ofLp z).1) h)⟩
  have hreal_bound : ∀ x : H, (μ + s.re) * ‖x‖ ≤ ‖M x - s.re • x‖ := by
    intro x
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · rw [← hx0, mul_zero]; exact norm_nonneg _
    · have hcs : (μ + s.re) * ‖x‖ ^ 2 ≤ ‖M x - s.re • x‖ * ‖x‖ := by
        have hxneg := hneg x
        have hinner : ⟪M x - s.re • x, x⟫_ℝ ≤ -(μ + s.re) * ‖x‖ ^ 2 := by
          simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
          linarith
        calc
          (μ + s.re) * ‖x‖ ^ 2 ≤ -⟪M x - s.re • x, x⟫_ℝ := by linarith
          _ = ⟪-(M x - s.re • x), x⟫_ℝ := (inner_neg_left _ _).symm
          _ ≤ ‖-(M x - s.re • x)‖ * ‖x‖ := real_inner_le_norm _ _
          _ = ‖M x - s.re • x‖ * ‖x‖ := by rw [norm_neg]
      nlinarith
  refine le_minSingularValue_iff.mpr fun w ↦ ?_
  have hpos_mu : 0 ≤ μ + s.re := by linarith
  have h1sq := pow_le_pow_left₀ (mul_nonneg hpos_mu (norm_nonneg _))
    (hreal_bound (WithLp.ofLp w).1) 2
  have h2sq := pow_le_pow_left₀ (mul_nonneg hpos_mu (norm_nonneg _))
    (hreal_bound (WithLp.ofLp w).2) 2
  have hsq : (Real.sqrt ((μ + s.re) ^ 2 + s.im ^ 2) * ‖w‖) ^ 2 ≤ ‖M.complexShift s w‖ ^ 2 := by
    have hnonneg : 0 ≤ (μ + s.re) ^ 2 + s.im ^ 2 := by positivity
    rw [mul_pow, Real.sq_sqrt hnonneg, norm_complexShift_sq_of_inner_eq hsym s w]
    have hw_sq : ‖w‖ ^ 2 = ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 w
    nlinarith
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)) (norm_nonneg _)).mp hsq

/-- Symmetric negative-definite lower bound: if `M` is symmetric, `0 < μ`, and
`∀ x, ⟪M x, x⟫_ℝ ≤ -μ * ‖x‖ ^ 2`, then `μ ≤ (M.complexShift s).minSingularValue` for every `s : ℂ`
with `0 ≤ s.re`. -/
theorem le_minSingularValue_complexShift_of_inner_eq {M : H →L[ℝ] H}
    (hsym : ∀ x y : H, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hneg : ∀ x : H, ⟪M x, x⟫_ℝ ≤ -μ * ‖x‖ ^ 2) {s : ℂ} (hs : 0 ≤ s.re) :
    μ ≤ (M.complexShift s).minSingularValue := by
  refine le_trans ?_ (sqrt_add_sq_le_minSingularValue_complexShift_of_inner_eq hsym hμ hneg hs)
  conv_lhs => rw [← Real.sqrt_sq hμ.le]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s.im])

end NontrivialInner

end ComplexShiftInner

/-! ### Eigenvalue Bridge and Automorphism Property of Hurwitz Operators -/

section EigenvalueBridge

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

private lemma complex_sub_shift_re (s : ℂ) (a b c d : ℝ) :
    (s * ((a : ℂ) + (b : ℂ) * Complex.I) - ((c : ℂ) + (d : ℂ) * Complex.I)).re =
      s.re * a - s.im * b - c := by
  simp

private lemma complex_sub_shift_im (s : ℂ) (a b c d : ℝ) :
    (s * ((a : ℂ) + (b : ℂ) * Complex.I) - ((c : ℂ) + (d : ℂ) * Complex.I)).im =
      s.re * b + s.im * a - d := by
  simp

/-- Characteristic-polynomial root and complexified-kernel bridge: `s : ℂ` is a root of
`LinearMap.charpoly M.toLinearMap` if and only if `M.complexShift s` has a nonzero kernel vector in
`WithLp 2 (H × H)`. -/
theorem aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero (M : H →L[ℝ] H) (s : ℂ) :
    Polynomial.aeval s (LinearMap.charpoly M.toLinearMap) = 0 ↔
      ∃ w : WithLp 2 (H × H), w ≠ 0 ∧ M.complexShift s w = 0 := by
  let b := Module.finBasis ℝ H
  let B : Matrix (Fin (Module.finrank ℝ H)) (Fin (Module.finrank ℝ H)) ℝ :=
    LinearMap.toMatrix b b M.toLinearMap
  let Bℂ : Matrix (Fin (Module.finrank ℝ H)) (Fin (Module.finrank ℝ H)) ℂ :=
    B.map (algebraMap ℝ ℂ)
  have hchar : Polynomial.aeval s (LinearMap.charpoly M.toLinearMap) =
      (Matrix.diagonal (fun _ ↦ s) - Bℂ).det := by
    rw [← LinearMap.charpoly_toMatrix M.toLinearMap b, Polynomial.aeval_def,
      ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    simp [B, Bℂ]
  rw [hchar, ← Matrix.exists_mulVec_eq_zero_iff]
  have hBℂ_apply : ∀ u v : H, ∀ k,
      (Bℂ *ᵥ fun j ↦ (b.repr u j : ℂ) + (b.repr v j : ℂ) * Complex.I) k =
        (b.repr (M u) k : ℂ) + (b.repr (M v) k : ℂ) * Complex.I := by
    intro u v k
    have hBu : (B *ᵥ b.repr u) k = b.repr (M u) k :=
      congrFun (LinearMap.toMatrix_mulVec_repr b b M.toLinearMap u) k
    have hBv : (B *ᵥ b.repr v) k = b.repr (M v) k :=
      congrFun (LinearMap.toMatrix_mulVec_repr b b M.toLinearMap v) k
    rw [← hBu, ← hBv]
    simp only [Bℂ, B, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · rintro ⟨z, hz_ne, hz_eq⟩
    let u : H := b.repr.symm (Finsupp.equivFunOnFinite.symm fun k ↦ (z k).re)
    let v : H := b.repr.symm (Finsupp.equivFunOnFinite.symm fun k ↦ (z k).im)
    let w : WithLp 2 (H × H) := WithLp.toLp 2 (u, v)
    have hrepr_u : ∀ k, b.repr u k = (z k).re := fun k ↦ by simp [u]
    have hrepr_v : ∀ k, b.repr v k = (z k).im := fun k ↦ by simp [v]
    have hzk : z = fun j ↦ (b.repr u j : ℂ) + (b.repr v j : ℂ) * Complex.I := by
      ext j; rw [hrepr_u j, hrepr_v j]; exact (Complex.re_add_im (z j)).symm
    refine ⟨w, fun hw0 ↦ hz_ne ?_, ?_⟩
    · ext k
      have hu0 : u = 0 := congrArg (fun p ↦ (WithLp.ofLp p).1) hw0
      have hv0 : v = 0 := congrArg (fun p ↦ (WithLp.ofLp p).2) hw0
      exact Complex.ext (by simp [← hrepr_u k, hu0]) (by simp [← hrepr_v k, hv0])
    · have hcomp : ∀ k, s * z k - (Bℂ *ᵥ z) k = 0 := fun k ↦ by
        simpa [Matrix.sub_mulVec, Matrix.mulVec_diagonal] using congrFun hz_eq k
      have hu_eq : M u - s.re • u + s.im • v = 0 := by
        apply b.repr.injective; ext k
        have hk := congrArg Complex.re (hcomp k)
        rw [hzk, hBℂ_apply u v k, complex_sub_shift_re, Complex.zero_re] at hk
        simp only [map_add, map_sub, map_smul, map_zero, Finsupp.coe_add, Finsupp.coe_sub,
          Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul]
        linarith
      have hv_eq : M v - s.re • v - s.im • u = 0 := by
        apply b.repr.injective; ext k
        have hk := congrArg Complex.im (hcomp k)
        rw [hzk, hBℂ_apply u v k, complex_sub_shift_im, Complex.zero_im] at hk
        simp only [map_sub, map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul,
          Finsupp.coe_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        linarith
      exact WithLp.ofLp_injective 2 (Prod.ext hu_eq hv_eq)
  · rintro ⟨w, hw_ne, hw_eq⟩
    let u : H := (WithLp.ofLp w).1
    let v : H := (WithLp.ofLp w).2
    let z : Fin (Module.finrank ℝ H) → ℂ := fun k ↦
      (b.repr u k : ℂ) + (b.repr v k : ℂ) * Complex.I
    refine ⟨z, fun hz0 ↦ hw_ne ?_, ?_⟩
    · have hu0 : u = 0 := b.repr.injective <| Finsupp.ext fun k ↦ by
        simpa [z] using congrArg Complex.re (congrFun hz0 k)
      have hv0 : v = 0 := b.repr.injective <| Finsupp.ext fun k ↦ by
        simpa [z] using congrArg Complex.im (congrFun hz0 k)
      exact WithLp.ofLp_injective 2 (Prod.ext hu0 hv0)
    · have hw_prod := congrArg WithLp.ofLp hw_eq
      rw [ofLp_complexShift_apply] at hw_prod
      have hu_eq : M u - s.re • u + s.im • v = 0 := congrArg Prod.fst hw_prod
      have hv_eq : M v - s.re • v - s.im • u = 0 := congrArg Prod.snd hw_prod
      ext k
      simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.zero_apply, z]
      rw [hBℂ_apply u v k]
      have hre_k : b.repr (M u) k - s.re * b.repr u k + s.im * b.repr v k = 0 := by
        simpa [smul_eq_mul] using congrArg (fun x ↦ b.repr x k) hu_eq
      have him_k : b.repr (M v) k - s.re * b.repr v k - s.im * b.repr u k = 0 := by
        simpa [smul_eq_mul] using congrArg (fun x ↦ b.repr x k) hv_eq
      exact Complex.ext (by rw [complex_sub_shift_re, Complex.zero_re]; linarith)
        (by rw [complex_sub_shift_im, Complex.zero_im]; linarith)

/-- Every Hurwitz-stable operator on a finite-dimensional real normed space is bijective. -/
theorem IsHurwitzStable.bijective {M : H →L[ℝ] H} (hM : M.IsHurwitzStable) :
    Function.Bijective M := by
  have hinj : Function.Injective M := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hMsub : M (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hw : M.complexShift 0 (WithLp.toLp 2 (x - y, 0)) = 0 :=
      WithLp.ofLp_injective 2 (by simp [ofLp_complexShift_apply, hMsub])
    have hw_ne : (WithLp.toLp 2 (x - y, (0 : H))) ≠ 0 := fun h0 ↦
      hsub (congrArg (fun z ↦ (WithLp.ofLp z).1) h0)
    have hroot : Polynomial.aeval (0 : ℂ) (LinearMap.charpoly M.toLinearMap) = 0 :=
      (M.aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero 0).mpr ⟨_, hw_ne, hw⟩
    have hlt := ContinuousLinearMap.isHurwitzStable_iff.mp hM 0 hroot
    simp at hlt
  exact ⟨hinj, M.toLinearMap.injective_iff_surjective.mp hinj⟩

/-- A Hurwitz-stable operator on a finite-dimensional real normed space upgrades canonically to a
continuous linear equivalence `H ≃L[ℝ] H`. -/
noncomputable def IsHurwitzStable.toContinuousLinearEquiv {M : H →L[ℝ] H}
    (hM : M.IsHurwitzStable) : H ≃L[ℝ] H :=
  (LinearEquiv.ofBijective M.toLinearMap hM.bijective).toContinuousLinearEquiv

@[simp]
theorem IsHurwitzStable.coe_toContinuousLinearEquiv {M : H →L[ℝ] H} (hM : M.IsHurwitzStable) :
    (hM.toContinuousLinearEquiv : H →L[ℝ] H) = M := by
  ext x; rfl

@[simp]
theorem IsHurwitzStable.toContinuousLinearEquiv_apply {M : H →L[ℝ] H} (hM : M.IsHurwitzStable)
    (x : H) : hM.toContinuousLinearEquiv x = M x :=
  rfl

/-- Every Hurwitz-stable operator on a finite-dimensional real normed space is a unit in the
endomorphism algebra `H →L[ℝ] H`. -/
theorem IsHurwitzStable.isUnit {M : H →L[ℝ] H} (hM : M.IsHurwitzStable) : IsUnit M :=
  ⟨{ val := M
     inv := (hM.toContinuousLinearEquiv.symm : H →L[ℝ] H)
     val_inv := by ext x; exact hM.toContinuousLinearEquiv.apply_symm_apply x
     inv_val := by ext x; exact hM.toContinuousLinearEquiv.symm_apply_apply x }, rfl⟩

end EigenvalueBridge

end ContinuousLinearMap

/-! ### Orthogonal Direct Sums of Finite-Dimensional Real Inner Product Spaces -/

namespace Submodule

section OrthogonalDirectSum

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A family `E : ι → Submodule ℝ V` is an **orthogonal direct sum** of `V` if its members are
pairwise orthogonal (`E i ⟂ E j` for `i ≠ j`) and span `V` (`(⨆ i, E i) = ⊤`). -/
def IsOrthogonalDirectSum (E : ι → Submodule ℝ V) : Prop :=
  Pairwise (fun i j ↦ E i ⟂ E j) ∧ (⨆ i, E i) = ⊤

/-- Definitional unfolding of `Submodule.IsOrthogonalDirectSum`. -/
theorem isOrthogonalDirectSum_def (E : ι → Submodule ℝ V) :
    IsOrthogonalDirectSum E = (Pairwise (fun i j ↦ E i ⟂ E j) ∧ (⨆ i, E i) = ⊤) :=
  rfl

/-- Characterization of `Submodule.IsOrthogonalDirectSum`. -/
@[grind =]
theorem isOrthogonalDirectSum_iff {E : ι → Submodule ℝ V} :
    IsOrthogonalDirectSum E ↔ Pairwise (fun i j ↦ E i ⟂ E j) ∧ (⨆ i, E i) = ⊤ :=
  Iff.rfl

/-- Underlying `OrthogonalFamily` induced by `Submodule.IsOrthogonalDirectSum`. -/
theorem IsOrthogonalDirectSum.orthogonalFamily {E : ι → Submodule ℝ V}
    (hE : IsOrthogonalDirectSum E) :
    OrthogonalFamily ℝ (fun i ↦ E i) (fun i ↦ (E i).subtypeₗᵢ) :=
  fun _ _ hij x y ↦ (hE.1 hij).inner_eq x.2 y.2

section FiniteDimensionalOrthogonalDirectSum

variable [FiniteDimensional ℝ V] [Fintype ι]

/-- Resolution of the identity `∑ i, (E i).starProjection v = v` for an orthogonal direct sum. -/
theorem IsOrthogonalDirectSum.sum_starProjection {E : ι → Submodule ℝ V}
    (hE : IsOrthogonalDirectSum E) (v : V) :
    ∑ i, (E i).starProjection v = v :=
  hE.orthogonalFamily.sum_projection_of_mem_iSup v (hE.2 ▸ Submodule.mem_top)

/-- Equivalence of `Submodule.IsOrthogonalDirectSum` with pairwise vanishing inner products and
projector resolution `∀ v, ∑ i, (E i).starProjection v = v`. -/
theorem isOrthogonalDirectSum_iff_inner_eq_zero_and_sum_starProjection
    {E : ι → Submodule ℝ V} :
    IsOrthogonalDirectSum E ↔
      (∀ i j, i ≠ j → ∀ u ∈ E i, ∀ v ∈ E j, ⟪u, v⟫_ℝ = 0) ∧
        ∀ v : V, ∑ i, (E i).starProjection v = v := by
  refine ⟨fun hE ↦ ⟨fun i j hij u hu v hv ↦ (hE.1 hij).inner_eq hu hv, hE.sum_starProjection⟩, ?_⟩
  rintro ⟨horth, hsum⟩
  refine ⟨fun i j hij ↦ isOrtho_iff_inner_eq.mpr (horth i j hij), eq_top_iff.mpr fun v _ ↦ ?_⟩
  rw [← hsum v]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ((E i).starProjection_apply_mem v)

/-- Pythagorean squared-norm identity `‖v‖ ^ 2 = ∑ i, ‖(E i).starProjection v‖ ^ 2` across an
orthogonal direct sum. -/
theorem IsOrthogonalDirectSum.norm_sq_eq_sum_norm_starProjection_sq {E : ι → Submodule ℝ V}
    (hE : IsOrthogonalDirectSum E) (v : V) :
    ‖v‖ ^ 2 = ∑ i, ‖(E i).starProjection v‖ ^ 2 := by
  conv_lhs => rw [← real_inner_self_eq_norm_sq, ← hE.sum_starProjection v]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · exact fun j _ hji ↦ (hE.1 hji.symm).inner_eq ((E i).starProjection_apply_mem v)
      ((E j).starProjection_apply_mem v)
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end FiniteDimensionalOrthogonalDirectSum

end OrthogonalDirectSum

end Submodule

/-! ### Block Operators and Weighted Feingold--Varga Block Gershgorin Localization -/

namespace ContinuousLinearMap

section BlockOperators

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The `(i, j)` restricted block `E j →L[ℝ] E i` of `A : V →L[ℝ] V` with respect to a subspace
family `E : ι → Submodule ℝ V`, defined as
`(E i).orthogonalProjectionOnto ∘L A ∘L (E j).subtypeL`. -/
noncomputable def orthBlock (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι) :
    E j →L[ℝ] E i :=
  (E i).orthogonalProjectionOnto.comp (A.comp (E j).subtypeL)

/-- Definitional unfolding of `ContinuousLinearMap.orthBlock`. -/
theorem orthBlock_def (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι) :
    A.orthBlock E i j = (E i).orthogonalProjectionOnto.comp (A.comp (E j).subtypeL) :=
  rfl

@[simp, grind =]
theorem orthBlock_apply (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι) (u : E j) :
    A.orthBlock E i j u = (E i).orthogonalProjectionOnto (A u) :=
  rfl

@[simp, grind =]
theorem coe_orthBlock_apply (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι) (u : E j) :
    (A.orthBlock E i j u : V) = (E i).starProjection (A u) :=
  rfl

/-- The `(i, j)` ambient block `V →L[ℝ] V` of `A : V →L[ℝ] V`, defined as
`(E i).starProjection ∘L A ∘L (E j).starProjection`. -/
noncomputable def orthBlockAmbient (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι) :
    V →L[ℝ] V :=
  (E i).starProjection.comp (A.comp (E j).starProjection)

/-- Definitional unfolding of `ContinuousLinearMap.orthBlockAmbient`. -/
theorem orthBlockAmbient_def (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι) :
    A.orthBlockAmbient E i j = (E i).starProjection.comp (A.comp (E j).starProjection) :=
  rfl

@[simp, grind =]
theorem orthBlockAmbient_apply (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι) (v : V) :
    A.orthBlockAmbient E i j v = (E i).starProjection (A ((E j).starProjection v)) :=
  rfl

/-- The operator norm of the restricted block `A.orthBlock E i j : E j →L[ℝ] E i` equals the
operator norm of the ambient block `A.orthBlockAmbient E i j : V →L[ℝ] V`. -/
theorem norm_orthBlock_eq_norm_orthBlockAmbient (E : ι → Submodule ℝ V) (A : V →L[ℝ] V)
    (i j : ι) : ‖A.orthBlock E i j‖ = ‖A.orthBlockAmbient E i j‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    have hu : (E j).starProjection (u : V) = (u : V) :=
      Submodule.starProjection_eq_self_iff.mpr u.2
    have heq : ‖A.orthBlock E i j u‖ = ‖A.orthBlockAmbient E i j (u : V)‖ := by
      change ‖(A.orthBlock E i j u : V)‖ = ‖A.orthBlockAmbient E i j (u : V)‖
      rw [coe_orthBlock_apply, orthBlockAmbient_apply, hu]
    rw [heq]
    exact (A.orthBlockAmbient E i j).le_opNorm (u : V)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let u : E j := (E j).orthogonalProjectionOnto v
    have hu_norm : ‖u‖ ≤ ‖v‖ := by
      have hpyth := (E j).norm_sq_eq_add_norm_sq_projection v
      have hsq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        linarith [sq_nonneg ‖(E j)ᗮ.orthogonalProjectionOnto v‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp hsq
    calc
      ‖A.orthBlockAmbient E i j v‖ = ‖A.orthBlock E i j u‖ := rfl
      _ ≤ ‖A.orthBlock E i j‖ * ‖u‖ := (A.orthBlock E i j).le_opNorm u
      _ ≤ ‖A.orthBlock E i j‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)

/-- Block reconstruction of `A v` across an orthogonal direct sum:
`∑ i, ∑ j, A.orthBlockAmbient E i j v = A v`. -/
theorem sum_orthBlockAmbient_apply [Fintype ι] {E : ι → Submodule ℝ V}
    (hE : Submodule.IsOrthogonalDirectSum E) (A : V →L[ℝ] V) (v : V) :
    ∑ i, ∑ j, A.orthBlockAmbient E i j v = A v := by
  simp_rw [orthBlockAmbient_apply, ← map_sum, hE.sum_starProjection]

/-- On a nontrivial source subspace `E j`, the operator norm `‖A.orthBlock E i j‖` equals the
supremum of quotients `‖(E i).starProjection (A v)‖ / ‖v‖` over nonzero `v ∈ E j`. -/
theorem norm_orthBlock_eq_sSup (E : ι → Submodule ℝ V) (A : V →L[ℝ] V) (i j : ι)
    [Nontrivial (E j)] :
    ‖A.orthBlock E i j‖ =
      sSup {r : ℝ | ∃ v ∈ E j, v ≠ 0 ∧ r = ‖(E i).starProjection (A v)‖ / ‖v‖} := by
  set S : Set ℝ := {r : ℝ | ∃ v ∈ E j, v ≠ 0 ∧ r = ‖(E i).starProjection (A v)‖ / ‖v‖}
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E j)
  have hu₀_val : (u₀ : V) ≠ 0 := Subtype.coe_ne_coe.mpr hu₀
  have hS_ne : S.Nonempty := ⟨_, (u₀ : V), u₀.2, hu₀_val, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖A.orthBlock E i j‖, by
    rintro _ ⟨v, hv, hv0, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hv0)).mpr ((A.orthBlock E i j).le_opNorm ⟨v, hv⟩)⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨v, hv, hv0, hr⟩ ↦
    hr ▸ (div_le_iff₀ (norm_pos_iff.mpr hv0)).mpr ((A.orthBlock E i j).le_opNorm ⟨v, hv⟩))
  have hsSup_nonneg : 0 ≤ sSup S :=
    le_trans (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_csSup hS_bdd ⟨(u₀ : V), u₀.2, hu₀_val, rfl⟩)
  refine ContinuousLinearMap.opNorm_le_bound _ hsSup_nonneg fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_val : (u : V) ≠ 0 := Subtype.coe_ne_coe.mpr hu
    exact (div_le_iff₀ (norm_pos_iff.mpr hu_val)).mp
      (le_csSup hS_bdd ⟨(u : V), u.2, hu_val, rfl⟩)

end BlockOperators

section FeingoldVarga

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [DecidableEq ι]

private lemma norm_toLp_pair_apply_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (w : WithLp 2 (X × X)) :
    ‖(WithLp.toLp 2 (T (WithLp.ofLp w).1, T (WithLp.ofLp w).2) : WithLp 2 (Y × Y))‖ ≤
      ‖T‖ * ‖w‖ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (WithLp.ofLp w).1) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (WithLp.ofLp w).2) 2
  have hsq :
      ‖(WithLp.toLp 2 (T (WithLp.ofLp w).1, T (WithLp.ofLp w).2) : WithLp 2 (Y × Y))‖ ^ 2 ≤
        (‖T‖ * ‖w‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖T (WithLp.ofLp w).1‖ ^ 2 + ‖T (WithLp.ofLp w).2‖ ^ 2 ≤
      ‖T‖ ^ 2 * (‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg w))).mp hsq

/-- **Weighted Feingold--Varga Block Gershgorin Theorem (kernel form)**: if `E` is an orthogonal
direct sum of `V`, `χ` is a positive weight family, and `A.complexShift s w = 0` for a nonzero
vector `w : WithLp 2 (V × V)`, then there exists a block index `i : ι` with `Nontrivial (E i)`
such that `((A.orthBlock E i i).complexShift s).minSingularValue` is at most
`∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i)`. -/
theorem exists_minSingularValue_complexShift_le_weighted_sum_of_eq_zero
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {χ : ι → ℝ}
    (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V} {s : ℂ} {w : WithLp 2 (V × V)}
    (hw_ne : w ≠ 0) (hw_eq : A.complexShift s w = 0) :
    ∃ i : ι, Nontrivial (E i) ∧
      ((A.orthBlock E i i).complexShift s).minSingularValue ≤
        ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) := by
  let u : V := (WithLp.ofLp w).1
  let v : V := (WithLp.ofLp w).2
  let wk : ∀ k : ι, WithLp 2 (E k × E k) := fun k ↦
    WithLp.toLp 2 ((E k).orthogonalProjectionOnto u, (E k).orthogonalProjectionOnto v)
  have hsum_sq : ‖w‖ ^ 2 = ∑ k, ‖wk k‖ ^ 2 := by
    have hwk_sq : ∀ k, ‖wk k‖ ^ 2 =
        ‖(E k).starProjection u‖ ^ 2 + ‖(E k).starProjection v‖ ^ 2 := fun k ↦
      WithLp.prod_norm_sq_eq_of_L2 (wk k)
    calc
      ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
      _ = (∑ k, ‖(E k).starProjection u‖ ^ 2) + ∑ k, ‖(E k).starProjection v‖ ^ 2 := by
            rw [hE.norm_sq_eq_sum_norm_starProjection_sq u,
              hE.norm_sq_eq_sum_norm_starProjection_sq v]
      _ = ∑ k, ‖wk k‖ ^ 2 := by rw [← Finset.sum_add_distrib]; simp_rw [hwk_sq]
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : ι, 0 < ‖wk k₀‖ := by
    by_contra! hall
    have h0 : ∑ k, ‖wk k‖ ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hk0 : ‖wk k‖ = 0 := le_antisymm (hall k) (norm_nonneg _)
      simp [hk0]
    linarith
  obtain ⟨i, -, hi_sup⟩ := Finset.exists_mem_eq_sup' ⟨k₀, Finset.mem_univ k₀⟩
    (fun k ↦ ‖wk k‖ / χ k)
  have hle_sup : ∀ j : ι, ‖wk j‖ / χ j ≤ ‖wk i‖ / χ i := fun j ↦
    hi_sup ▸ Finset.le_sup' (fun k ↦ ‖wk k‖ / χ k) (Finset.mem_univ j)
  have hwi_pos : 0 < ‖wk i‖ := by
    have := mul_pos (lt_of_lt_of_le (div_pos hk₀_pos (hχ k₀)) (hle_sup k₀)) (hχ i)
    rwa [div_mul_cancel₀ _ (hχ i).ne'] at this
  have hEi_nt : Nontrivial (E i) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact (norm_pos_iff.mp hwi_pos)
      (WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  have hwj_bound : ∀ j : ι, ‖wk j‖ ≤ ‖wk i‖ * (χ j / χ i) := fun j ↦ by
    have hmul := mul_le_mul_of_nonneg_right (hle_sup j) (hχ j).le
    rwa [div_mul_cancel₀ _ (hχ j).ne', div_mul_eq_mul_div, mul_div_assoc] at hmul
  have hw_prod := congrArg WithLp.ofLp hw_eq
  rw [ofLp_complexShift_apply] at hw_prod
  have hu_eq : A u - s.re • u + s.im • v = 0 := congrArg Prod.fst hw_prod
  have hv_eq : A v - s.re • v - s.im • u = 0 := congrArg Prod.snd hw_prod
  have hproj_Au : (E i).orthogonalProjectionOnto (A u) =
      ∑ j, A.orthBlock E i j ((E j).orthogonalProjectionOnto u) := by
    conv_lhs => rw [← hE.sum_starProjection u]
    simp [map_sum, orthBlock_apply]
  have hproj_Av : (E i).orthogonalProjectionOnto (A v) =
      ∑ j, A.orthBlock E i j ((E j).orthogonalProjectionOnto v) := by
    conv_lhs => rw [← hE.sum_starProjection v]
    simp [map_sum, orthBlock_apply]
  have hshift_wi :
      (A.orthBlock E i i).complexShift s (wk i) =
        -∑ j ∈ Finset.univ.erase i,
          (WithLp.toLp 2
            (A.orthBlock E i j (WithLp.ofLp (wk j)).1,
              A.orthBlock E i j (WithLp.ofLp (wk j)).2) : WithLp 2 (E i × E i)) := by
    have h1 : (E i).orthogonalProjectionOnto (A u - s.re • u + s.im • v) = 0 := by
      rw [hu_eq, map_zero]
    have h2 : (E i).orthogonalProjectionOnto (A v - s.re • v - s.im • u) = 0 := by
      rw [hv_eq, map_zero]
    simp only [map_add, map_sub, map_smul] at h1 h2
    rw [hproj_Au, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    rw [hproj_Av, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (WithLp.fstL 2 ℝ (E i) (E i)) ((A.orthBlock E i i).complexShift s (wk i)) =
        (WithLp.fstL 2 ℝ (E i) (E i)) (-∑ j ∈ Finset.univ.erase i,
          (WithLp.toLp 2 (A.orthBlock E i j ((E j).orthogonalProjectionOnto u),
            A.orthBlock E i j ((E j).orthogonalProjectionOnto v)) : WithLp 2 (E i × E i)))
      rw [map_neg, map_sum]
      simp only [WithLp.fstL_apply, WithLp.toLp_fst]
      change A.orthBlock E i i ((E i).orthogonalProjectionOnto u) -
          s.re • (E i).orthogonalProjectionOnto u + s.im • (E i).orthogonalProjectionOnto v =
        -∑ x ∈ Finset.univ.erase i, A.orthBlock E i x ((E x).orthogonalProjectionOnto u)
      exact eq_neg_iff_add_eq_zero.mpr (by rw [← h1]; abel)
    · change (WithLp.sndL 2 ℝ (E i) (E i)) ((A.orthBlock E i i).complexShift s (wk i)) =
        (WithLp.sndL 2 ℝ (E i) (E i)) (-∑ j ∈ Finset.univ.erase i,
          (WithLp.toLp 2 (A.orthBlock E i j ((E j).orthogonalProjectionOnto u),
            A.orthBlock E i j ((E j).orthogonalProjectionOnto v)) : WithLp 2 (E i × E i)))
      rw [map_neg, map_sum]
      simp only [WithLp.sndL_apply, WithLp.toLp_snd]
      change A.orthBlock E i i ((E i).orthogonalProjectionOnto v) -
          s.re • (E i).orthogonalProjectionOnto v - s.im • (E i).orthogonalProjectionOnto u =
        -∑ x ∈ Finset.univ.erase i, A.orthBlock E i x ((E x).orthogonalProjectionOnto v)
      exact eq_neg_iff_add_eq_zero.mpr (by rw [← h2]; abel)
  refine ⟨i, hEi_nt, le_of_mul_le_mul_right ?_ hwi_pos⟩
  calc
    ((A.orthBlock E i i).complexShift s).minSingularValue * ‖wk i‖
      ≤ ‖(A.orthBlock E i i).complexShift s (wk i)‖ :=
        ((A.orthBlock E i i).complexShift s).minSingularValue_mul_norm_le (wk i)
    _ = ‖∑ j ∈ Finset.univ.erase i,
          (WithLp.toLp 2
            (A.orthBlock E i j (WithLp.ofLp (wk j)).1,
              A.orthBlock E i j (WithLp.ofLp (wk j)).2) : WithLp 2 (E i × E i))‖ := by
        rw [hshift_wi, norm_neg]
    _ ≤ ∑ j ∈ Finset.univ.erase i,
          ‖(WithLp.toLp 2
            (A.orthBlock E i j (WithLp.ofLp (wk j)).1,
              A.orthBlock E i j (WithLp.ofLp (wk j)).2) : WithLp 2 (E i × E i))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * ‖wk j‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_toLp_pair_apply_le (A.orthBlock E i j) (wk j)
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (‖wk i‖ * (χ j / χ i)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hwj_bound j) (norm_nonneg _)
    _ = (∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i)) * ‖wk i‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Weighted Feingold--Varga Block Gershgorin Theorem**: for every complex root `s` of
`LinearMap.charpoly A.toLinearMap`, there exists a nontrivial block `E i` such that
`((A.orthBlock E i i).complexShift s).minSingularValue` is bounded above by
`∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i)`. -/
theorem exists_minSingularValue_complexShift_le_weighted_sum
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {χ : ι → ℝ}
    (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V} {s : ℂ}
    (hs : Polynomial.aeval s (LinearMap.charpoly A.toLinearMap) = 0) :
    ∃ i : ι, Nontrivial (E i) ∧
      ((A.orthBlock E i i).complexShift s).minSingularValue ≤
        ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) := by
  obtain ⟨w, hw_ne, hw_eq⟩ :=
    (A.aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero s).mp hs
  exact exists_minSingularValue_complexShift_le_weighted_sum_of_eq_zero hE hχ hw_ne hw_eq

/-- Unweighted Feingold--Varga block Gershgorin theorem (`χ = 1`). -/
theorem exists_minSingularValue_complexShift_le_sum
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {A : V →L[ℝ] V} {s : ℂ}
    (hs : Polynomial.aeval s (LinearMap.charpoly A.toLinearMap) = 0) :
    ∃ i : ι, Nontrivial (E i) ∧
      ((A.orthBlock E i i).complexShift s).minSingularValue ≤
        ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ := by
  obtain ⟨i, hnt, hle⟩ :=
    exists_minSingularValue_complexShift_le_weighted_sum hE (χ := fun _ ↦ 1) (fun _ ↦ one_pos) hs
  exact ⟨i, hnt, by simpa using hle⟩

/-- **Weighted Block-Gershgorin Hurwitz and Automorphism Criterion**: if `E` is an orthogonal
direct sum of `V`, `χ` is a positive weight family, and for every `i : ι` the weighted off-diagonal
block-norm sum is strictly dominated by the right half-plane infimum
`⨅ s : {z : ℂ // 0 ≤ z.re}, ((A.orthBlock E i i).complexShift s.1).minSingularValue`, then `A` is
Hurwitz stable and bijective. -/
theorem isHurwitzStable_and_bijective_of_weighted_blockGershgorin
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {χ : ι → ℝ}
    (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V}
    (hdom : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) <
        ⨅ s : {z : ℂ // 0 ≤ z.re}, ((A.orthBlock E i i).complexShift s.1).minSingularValue) :
    A.IsHurwitzStable ∧ Function.Bijective A := by
  have hHurwitz : A.IsHurwitzStable := by
    rw [ContinuousLinearMap.isHurwitzStable_iff]
    intro s hs
    by_contra! hs_re
    obtain ⟨i, -, hle⟩ := exists_minSingularValue_complexShift_le_weighted_sum hE hχ hs
    have hiInf_le := (A.orthBlock E i i).iInf_minSingularValue_complexShift_le hs_re
    exact lt_irrefl _ ((hdom i).trans_le (hiInf_le.trans hle))
  exact ⟨hHurwitz, hHurwitz.bijective⟩

/-- Canonical continuous linear equivalence `V ≃L[ℝ] V` induced by the weighted block-Gershgorin
Hurwitz dominance condition. -/
noncomputable def equivOfWeightedBlockGershgorin
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {χ : ι → ℝ}
    (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V}
    (hdom : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) <
        ⨅ s : {z : ℂ // 0 ≤ z.re}, ((A.orthBlock E i i).complexShift s.1).minSingularValue) :
    V ≃L[ℝ] V :=
  (isHurwitzStable_and_bijective_of_weighted_blockGershgorin hE hχ hdom).1.toContinuousLinearEquiv

@[simp]
theorem coe_equivOfWeightedBlockGershgorin
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {χ : ι → ℝ}
    (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V}
    (hdom : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) <
        ⨅ s : {z : ℂ // 0 ≤ z.re}, ((A.orthBlock E i i).complexShift s.1).minSingularValue) :
    (equivOfWeightedBlockGershgorin hE hχ hdom : V →L[ℝ] V) = A :=
  rfl

@[simp]
theorem equivOfWeightedBlockGershgorin_apply
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {χ : ι → ℝ}
    (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V}
    (hdom : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) <
        ⨅ s : {z : ℂ // 0 ≤ z.re}, ((A.orthBlock E i i).complexShift s.1).minSingularValue)
    (v : V) :
    equivOfWeightedBlockGershgorin hE hχ hdom v = A v :=
  rfl

/-- Invertibility (`IsUnit A`) under the weighted block-Gershgorin Hurwitz dominance condition. -/
theorem isUnit_of_weighted_blockGershgorin
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {χ : ι → ℝ}
    (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V}
    (hdom : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) <
        ⨅ s : {z : ℂ // 0 ≤ z.re}, ((A.orthBlock E i i).complexShift s.1).minSingularValue) :
    IsUnit A :=
  (isHurwitzStable_and_bijective_of_weighted_blockGershgorin hE hχ hdom).1.isUnit

/-- Unweighted (`χ = 1`) block-Gershgorin Hurwitz and automorphism criterion. -/
theorem isHurwitzStable_and_bijective_of_blockGershgorin
    {E : ι → Submodule ℝ V} (hE : Submodule.IsOrthogonalDirectSum E) {A : V →L[ℝ] V}
    (hdom : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ <
        ⨅ s : {z : ℂ // 0 ≤ z.re}, ((A.orthBlock E i i).complexShift s.1).minSingularValue) :
    A.IsHurwitzStable ∧ Function.Bijective A :=
  isHurwitzStable_and_bijective_of_weighted_blockGershgorin hE (χ := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun i ↦ by simpa using hdom i)

/-- Dissipative diagonal specialization of weighted block-Gershgorin Hurwitz stability: if each
nontrivial subspace `E i` has dissipative diagonal block
`⟪A.orthBlock E i i x, x⟫_ℝ ≤ -μ i * ‖x‖ ^ 2` dominating the weighted off-diagonal block norms,
then `A` is Hurwitz stable and bijective. -/
theorem isHurwitzStable_and_bijective_of_inner_le_weighted_blockGershgorin
    {E : ι → Submodule ℝ V} [∀ i, Nontrivial (E i)] (hE : Submodule.IsOrthogonalDirectSum E)
    {χ μ : ι → ℝ} (hχ : ∀ i, 0 < χ i) {A : V →L[ℝ] V}
    (hneg : ∀ i : ι, ∀ x : E i, ⟪A.orthBlock E i i x, x⟫_ℝ ≤ -μ i * ‖x‖ ^ 2)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) < μ i) :
    A.IsHurwitzStable ∧ Function.Bijective A :=
  isHurwitzStable_and_bijective_of_weighted_blockGershgorin hE hχ fun i ↦
    (hdom i).trans_le <| (A.orthBlock E i i).le_iInf_minSingularValue_complexShift fun _ hs ↦
      le_minSingularValue_complexShift_of_inner_le (hneg i) hs

/-- Symmetric negative-definite diagonal specialization of weighted block-Gershgorin Hurwitz
stability. -/
theorem isHurwitzStable_and_bijective_of_inner_eq_weighted_blockGershgorin
    {E : ι → Submodule ℝ V} [∀ i, Nontrivial (E i)] (hE : Submodule.IsOrthogonalDirectSum E)
    {χ μ : ι → ℝ} (hχ : ∀ i, 0 < χ i) (hμ : ∀ i, 0 < μ i) {A : V →L[ℝ] V}
    (hsym : ∀ i : ι, ∀ x y : E i, ⟪A.orthBlock E i i x, y⟫_ℝ = ⟪x, A.orthBlock E i i y⟫_ℝ)
    (hneg : ∀ i : ι, ∀ x : E i, ⟪A.orthBlock E i i x, x⟫_ℝ ≤ -μ i * ‖x‖ ^ 2)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖A.orthBlock E i j‖ * (χ j / χ i) < μ i) :
    A.IsHurwitzStable ∧ Function.Bijective A :=
  isHurwitzStable_and_bijective_of_weighted_blockGershgorin hE hχ fun i ↦
    (hdom i).trans_le <| (A.orthBlock E i i).le_iInf_minSingularValue_complexShift fun _ hs ↦
      le_minSingularValue_complexShift_of_inner_eq (hsym i) (hμ i) (hneg i) hs

end FeingoldVarga

/-! ### Four-Dimensional Separation from Scalar Gershgorin and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Two-block orthogonal decomposition of `EuclideanSpace ℝ (Fin 4)` into the first two coordinates
`E 0 = ℝ² × {0}` and the last two coordinates `E 1 = {0} × ℝ²`. -/
def blockGershgorinSubspace : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 4))
  | 0 =>
    { carrier := {x | x 2 = 0 ∧ x 3 = 0}
      add_mem' := by
        rintro x y ⟨hx2, hx3⟩ ⟨hy2, hy3⟩
        exact ⟨by simp [hx2, hy2], by simp [hx3, hy3]⟩
      zero_mem' := by simp
      smul_mem' := by rintro c x ⟨hx2, hx3⟩; exact ⟨by simp [hx2], by simp [hx3]⟩ }
  | 1 =>
    { carrier := {x | x 0 = 0 ∧ x 1 = 0}
      add_mem' := by
        rintro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
        exact ⟨by simp [hx0, hy0], by simp [hx1, hy1]⟩
      zero_mem' := by simp
      smul_mem' := by rintro c x ⟨hx0, hx1⟩; exact ⟨by simp [hx0], by simp [hx1]⟩ }

@[simp]
theorem mem_blockGershgorinSubspace_zero_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ blockGershgorinSubspace 0 ↔ x 2 = 0 ∧ x 3 = 0 :=
  Iff.rfl

@[simp]
theorem mem_blockGershgorinSubspace_one_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ blockGershgorinSubspace 1 ↔ x 0 = 0 ∧ x 1 = 0 :=
  Iff.rfl

/-- Both two-dimensional coordinate blocks `blockGershgorinSubspace i` are nontrivial. -/
instance instNontrivialBlockGershgorinSubspace (i : Fin 2) :
    Nontrivial (blockGershgorinSubspace i) := by
  match i with
  | 0 =>
    refine ⟨⟨WithLp.toLp 2 ![1, 0, 0, 0], by simp⟩, 0, fun h ↦ ?_⟩
    have h0 := congrArg (fun z : blockGershgorinSubspace 0 ↦ (z : EuclideanSpace ℝ (Fin 4)) 0) h
    norm_num at h0
  | 1 =>
    refine ⟨⟨WithLp.toLp 2 ![0, 0, 1, 0], by simp⟩, 0, fun h ↦ ?_⟩
    have h2 := congrArg (fun z : blockGershgorinSubspace 1 ↦ (z : EuclideanSpace ℝ (Fin 4)) 2) h
    norm_num at h2

private lemma starProjection_blockGershgorinSubspace_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (blockGershgorinSubspace 0).starProjection x = WithLp.toLp 2 ![x 0, x 1, 0, 0] := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (by simp) fun w ⟨hw2, hw3⟩ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [hw2, hw3]

private lemma starProjection_blockGershgorinSubspace_one (x : EuclideanSpace ℝ (Fin 4)) :
    (blockGershgorinSubspace 1).starProjection x = WithLp.toLp 2 ![0, 0, x 2, x 3] := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (by simp) fun w ⟨hw0, hw1⟩ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [hw0, hw1]

/-- `blockGershgorinSubspace` forms an orthogonal direct sum of `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOrthogonalDirectSum_blockGershgorinSubspace :
    Submodule.IsOrthogonalDirectSum blockGershgorinSubspace := by
  rw [Submodule.isOrthogonalDirectSum_iff_inner_eq_zero_and_sum_starProjection]
  refine ⟨fun i j hij u hu v hv ↦ ?_, fun v ↦ ?_⟩
  · match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 =>
      rcases hu with ⟨hu2, hu3⟩; rcases hv with ⟨hv0, hv1⟩
      rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [hu2, hu3, hv0, hv1]
    | 1, 0 =>
      rcases hu with ⟨hu0, hu1⟩; rcases hv with ⟨hv2, hv3⟩
      rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [hu0, hu1, hv2, hv3]
    | 1, 1 => exact absurd rfl hij
  · rw [Fin.sum_univ_two, starProjection_blockGershgorinSubspace_zero,
      starProjection_blockGershgorinSubspace_one]
    ext k; fin_cases k <;> simp

/-- Explicit $4 \times 4$ block matrix with diagonal $2 \times 2$ blocks
$\bigl(\begin{smallmatrix} -1 & -5 \\ 5 & -1 \end{smallmatrix}\bigr)$ and off-diagonal blocks
$\gamma I_2$. -/
def blockSkewCoupledMatrix (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-1, -5, γ, 0], ![5, -1, 0, γ], ![γ, 0, -1, -5], ![0, γ, 5, -1]]

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 4)` with weak off-diagonal coupling
`γ = 1 / 2` and strong intra-block skew-symmetric coupling `5`. -/
noncomputable def blockSkewCoupledCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix (1 / 2))

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 4)` with strong off-diagonal coupling
`γ = 2` exceeding the diagonal block singular-value margin `1`. -/
noncomputable def blockStrongCoupledCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix 2)

private lemma toEuclideanCLM_blockSkewCoupledMatrix_apply (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ) x =
      WithLp.toLp 2
        ![-x 0 - 5 * x 1 + γ * x 2,
           5 * x 0 - x 1 + γ * x 3,
           γ * x 0 - x 2 - 5 * x 3,
           γ * x 1 + 5 * x 2 - x 3] := by
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, blockSkewCoupledMatrix] <;>
    ring

private lemma inner_orthBlock_diag_blockSkewCoupledMatrix (γ : ℝ) (i : Fin 2)
    (u : blockGershgorinSubspace i) :
    ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ)).orthBlock
        blockGershgorinSubspace i i u, u⟫_ℝ = -1 * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪((Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ)).orthBlock
      blockGershgorinSubspace i i u : EuclideanSpace ℝ (Fin 4)),
      (u : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
    -1 * ⟪(u : EuclideanSpace ℝ (Fin 4)), (u : EuclideanSpace ℝ (Fin 4))⟫_ℝ
  rw [coe_orthBlock_apply, toEuclideanCLM_blockSkewCoupledMatrix_apply]
  match i with
  | 0 =>
    rcases u.2 with ⟨hu2, hu3⟩
    rw [starProjection_blockGershgorinSubspace_zero, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, RCLike.conj_to_real, hu2, hu3]
    ring
  | 1 =>
    rcases u.2 with ⟨hu0, hu1⟩
    rw [starProjection_blockGershgorinSubspace_one, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, RCLike.conj_to_real, hu0, hu1]
    ring

private lemma norm_orthBlock_offDiag_blockSkewCoupledMatrix {γ : ℝ} (hγ : 0 ≤ γ)
    {i j : Fin 2} (hij : i ≠ j) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ)).orthBlock
        blockGershgorinSubspace i j‖ = γ := by
  have hnorm_apply : ∀ u : blockGershgorinSubspace j,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ)).orthBlock
          blockGershgorinSubspace i j u‖ = γ * ‖u‖ := by
    intro u
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg u))).mp ?_
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪((Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ)).orthBlock
        blockGershgorinSubspace i j u : EuclideanSpace ℝ (Fin 4)),
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ)).orthBlock
        blockGershgorinSubspace i j u : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
      γ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin 4)), (u : EuclideanSpace ℝ (Fin 4))⟫_ℝ
    rw [coe_orthBlock_apply, toEuclideanCLM_blockSkewCoupledMatrix_apply]
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 =>
      rcases u.2 with ⟨hu0, hu1⟩
      rw [starProjection_blockGershgorinSubspace_zero, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        RCLike.inner_apply, RCLike.conj_to_real, hu0, hu1]
      ring
    | 1, 0 =>
      rcases u.2 with ⟨hu2, hu3⟩
      rw [starProjection_blockGershgorinSubspace_one, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        RCLike.inner_apply, RCLike.conj_to_real, hu2, hu3]
      ring
    | 1, 1 => exact absurd rfl hij
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ hγ fun u ↦ (hnorm_apply u).le) ?_
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : blockGershgorinSubspace j)
  have hle := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (blockSkewCoupledMatrix γ)).orthBlock
      blockGershgorinSubspace i j).le_opNorm u₀
  rw [hnorm_apply u₀] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hu₀)

/-- Classical unweighted row and column scalar Gershgorin bounds fail on every row and column of
`blockSkewCoupledMatrix (1 / 2)` (`-1 + 11 / 2 = 9 / 2 > 0`). -/
theorem scalar_gershgorin_fails_blockSkewCoupledMatrix :
    (∀ k : Fin 4,
      0 < blockSkewCoupledMatrix (1 / 2) k k +
        ∑ l ∈ Finset.univ.erase k, |blockSkewCoupledMatrix (1 / 2) k l|) ∧
    (∀ k : Fin 4,
      0 < blockSkewCoupledMatrix (1 / 2) k k +
        ∑ l ∈ Finset.univ.erase k, |blockSkewCoupledMatrix (1 / 2) l k|) := by
  constructor <;> intro k <;> fin_cases k <;>
    simp [blockSkewCoupledMatrix, Fin.sum_univ_four] <;> norm_num

/-- Even weighted scalar Gershgorin fails on `blockSkewCoupledMatrix (1 / 2)` for every positive
scalar weight vector `w : Fin 4 → ℝ`. -/
theorem weighted_scalar_gershgorin_fails_blockSkewCoupledMatrix {w : Fin 4 → ℝ}
    (hw : ∀ k, 0 < w k) :
    ∃ k : Fin 4,
      0 < blockSkewCoupledMatrix (1 / 2) k k +
        ∑ l ∈ Finset.univ.erase k, |blockSkewCoupledMatrix (1 / 2) k l| * (w l / w k) := by
  by_contra! hle
  have hw0 := hw 0
  have hw1 := hw 1
  have hw2 := hw 2
  have hw3 := hw 3
  have herase0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have h0 : 5 * (w 1 / w 0) + (1 / 2 : ℝ) * (w 2 / w 0) ≤ 1 := by
    have h := hle 0
    rw [herase0] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, blockSkewCoupledMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    norm_num at h
    linarith
  have h1 : 5 * (w 0 / w 1) + (1 / 2 : ℝ) * (w 3 / w 1) ≤ 1 := by
    have h := hle 1
    rw [herase1] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, blockSkewCoupledMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    norm_num at h
    linarith
  have hb0 : 5 * (w 1 / w 0) ≤ 1 := by linarith [show 0 ≤ (1 / 2 : ℝ) * (w 2 / w 0) by positivity]
  have hb1 : 5 * (w 0 / w 1) ≤ 1 := by linarith [show 0 ≤ (1 / 2 : ℝ) * (w 3 / w 1) by positivity]
  have hprod : (5 * (w 1 / w 0)) * (5 * (w 0 / w 1)) ≤ 1 * 1 :=
    mul_le_mul hb0 hb1 (by positivity) zero_le_one
  have heq : (5 * (w 1 / w 0)) * (5 * (w 0 / w 1)) = 25 := by
    field_simp [hw0.ne', hw1.ne']; norm_num
  linarith

/-- Despite the failure of unweighted and weighted scalar Gershgorin bounds, unweighted block
Gershgorin certifies that `blockSkewCoupledCLM` is both Hurwitz stable and bijective. -/
theorem isHurwitzStable_and_bijective_blockSkewCoupledCLM :
    blockSkewCoupledCLM.IsHurwitzStable ∧ Function.Bijective blockSkewCoupledCLM := by
  refine isHurwitzStable_and_bijective_of_inner_le_weighted_blockGershgorin
    isOrthogonalDirectSum_blockGershgorinSubspace
    (χ := fun _ ↦ 1) (μ := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun i u ↦ (inner_orthBlock_diag_blockSkewCoupledMatrix (1 / 2) i u).le) ?_
  intro i
  match i with
  | 0 =>
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, blockSkewCoupledCLM,
      norm_orthBlock_offDiag_blockSkewCoupledMatrix (by norm_num) (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  | 1 =>
    have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [herase, Finset.sum_singleton, blockSkewCoupledCLM,
      norm_orthBlock_offDiag_blockSkewCoupledMatrix (by norm_num) (by decide : (1 : Fin 2) ≠ 0)]
    norm_num

/-- Negative sharpness witness: when the off-diagonal block norm `2` exceeds the diagonal block
right half-plane margin `1`, `blockStrongCoupledCLM` ceases to be Hurwitz stable (having unstable
complex eigenvalue `1 + 5 * Complex.I`). -/
theorem offDiag_gt_diag_margin_and_not_isHurwitzStable_blockStrongCoupledCLM :
    (∀ i : Fin 2,
      1 ≤ ⨅ s : {z : ℂ // 0 ≤ z.re},
        ((blockStrongCoupledCLM.orthBlock blockGershgorinSubspace i i).complexShift
          s.1).minSingularValue) ∧
    ‖blockStrongCoupledCLM.orthBlock blockGershgorinSubspace 0 1‖ = 2 ∧
    ‖blockStrongCoupledCLM.orthBlock blockGershgorinSubspace 1 0‖ = 2 ∧
    ¬ blockStrongCoupledCLM.IsHurwitzStable := by
  refine ⟨fun i ↦ ?_,
    norm_orthBlock_offDiag_blockSkewCoupledMatrix (by norm_num) (by decide : (0 : Fin 2) ≠ 1),
    norm_orthBlock_offDiag_blockSkewCoupledMatrix (by norm_num) (by decide : (1 : Fin 2) ≠ 0),
    ?_⟩
  · exact (blockStrongCoupledCLM.orthBlock blockGershgorinSubspace i i
      ).le_iInf_minSingularValue_complexShift fun _ hs ↦
      le_minSingularValue_complexShift_of_inner_le
        (fun u ↦ (inner_orthBlock_diag_blockSkewCoupledMatrix 2 i u).le) hs
  · intro hHurwitz
    let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 1, 0]
    let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, -1, 0, -1]
    let w : WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      WithLp.toLp 2 (u, v)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hu0 : u 0 = 0 := congrArg (fun p ↦ (WithLp.ofLp p).1 0) hw0
      simp [u] at hu0
    have hw_eq : blockStrongCoupledCLM.complexShift (1 + 5 * Complex.I) w = 0 := by
      have hre : (1 + 5 * Complex.I : ℂ).re = 1 := by simp
      have him : (1 + 5 * Complex.I : ℂ).im = 5 := by simp
      apply WithLp.ofLp_injective 2
      rw [ofLp_complexShift_apply, hre, him]
      apply Prod.ext
      · change blockStrongCoupledCLM u - (1 : ℝ) • u + (5 : ℝ) • v = 0
        rw [blockStrongCoupledCLM, toEuclideanCLM_blockSkewCoupledMatrix_apply]
        ext k; fin_cases k <;> simp [u, v] <;> norm_num
      · change blockStrongCoupledCLM v - (1 : ℝ) • v - (5 : ℝ) • u = 0
        rw [blockStrongCoupledCLM, toEuclideanCLM_blockSkewCoupledMatrix_apply]
        ext k; fin_cases k <;> simp [u, v] <;> norm_num
    have hroot : Polynomial.aeval (1 + 5 * Complex.I)
        (LinearMap.charpoly blockStrongCoupledCLM.toLinearMap) = 0 :=
      (blockStrongCoupledCLM.aeval_charpoly_eq_zero_iff_exists_complexShift_eq_zero _).mpr
        ⟨w, hw_ne, hw_eq⟩
    have hlt := ContinuousLinearMap.isHurwitzStable_iff.mp hHurwitz (1 + 5 * Complex.I) hroot
    simp at hlt
    linarith

end ConcreteWitnesses

end ContinuousLinearMap
