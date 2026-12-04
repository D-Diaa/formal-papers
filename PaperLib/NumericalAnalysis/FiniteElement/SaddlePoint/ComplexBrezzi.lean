module

public import PaperLib.NumericalAnalysis.FiniteElement.ComplexBabuska

import TauCeti.Analysis.InnerProductSpace.WeakSolution

/-!
# Complex Sesquilinear Brezzi Splitting and Combined Saddle-Point Inf--Sup Theory

This module develops `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`) saddle-point splitting, global test-pair
inf--sup stability, and perturbed quasi-optimal Galerkin bounds for physics/PDE-order bounded
sesquilinear forms `a : V →L[𝕜] V →L⋆[𝕜] 𝕜` and `b : V →L[𝕜] Q →L⋆[𝕜] 𝕜` (linear in the first
slot, conjugate-linear in the second):

1. **Conjugate-flipped coupling and sesquilinear LBB condition**: `bConjFlip`, `SatisfiesSesqLBB`,
   right-inverse criterion `satisfiesSesqLBB_of_exists_rightInverse`, and the bounded right inverse
   `exists_sesqConstraint_rightInverse` landing in `(b.ker)ᗮ` with operator norm at most `β⁻¹`.
2. **Complex / `RCLike` Brezzi saddle-point splitting**: unique solvability
   `existsUnique_sesqSaddlePoint`, solution projections `sesqBrezziSolution`, `sesqBrezziPrimal`,
   `sesqBrezziMultiplier`, sharp Ern--Guermond stability bounds `norm_sesqBrezziPrimal_le` and
   `norm_sesqBrezziMultiplier_le`, `𝕜`-linearity, and bounded solution operators
   `sesqBrezziPrimalL` and `sesqBrezziMultiplierL`.
3. **Combined saddle-point form, global test-pair inf--sup, and perturbed Céa bounds**:
   `sesqSaddleForm` on `WithLp 2 (V × Q)`, explicit test-pair constant `sesqSaddleTestConst`,
   global test-pair theorem `exists_sesqSaddleForm_test_pair` and
   `satisfiesSesqInfSupWith_sesqSaddleForm`, perturbed form `perturbedSesqSaddleForm`, product
   subspace `saddleSubmodule`, perturbed inf--sup `perturbedSesqSaddleForm_satisfiesSesqInfSupWith`,
   uniqueness `eq_of_perturbedSesqSaddleForm_eq`, and quasi-optimal Céa bounds
   `perturbedSesqSaddleForm_cea_bound` and `perturbedSesqSaddleForm_cea_bound_of_lbb`.
4. **Nontrivial complex separation and sharpness witnesses**: `sesqBrezziPrimalWitness` and
   `sesqBrezziConstraintWitness` on `EuclideanSpace ℂ (Fin 2) × ℂ` (where `a` vanishes on
   `(b.ker)ᗮ` so fails global coercivity yet satisfies both Brezzi splitting and global test-pair
   hypotheses), plus `sesqBrezziZeroCoupling_sharpness` refuting stability when `b = 0`.

## Main declarations

* `ContinuousLinearMap.bConjFlip`, `ContinuousLinearMap.SatisfiesSesqLBB`,
  `ContinuousLinearMap.satisfiesSesqLBB_of_exists_rightInverse`,
  `ContinuousLinearMap.exists_sesqConstraint_rightInverse`.
* `ContinuousLinearMap.existsUnique_sesqSaddlePoint`, `ContinuousLinearMap.sesqBrezziSolution`,
  `ContinuousLinearMap.sesqBrezziPrimal`, `ContinuousLinearMap.sesqBrezziMultiplier`,
  `ContinuousLinearMap.norm_sesqBrezziPrimal_le`,
  `ContinuousLinearMap.norm_sesqBrezziMultiplier_le`,
  `ContinuousLinearMap.sesqBrezziPrimalL`, `ContinuousLinearMap.sesqBrezziMultiplierL`.
* `ContinuousLinearMap.sesqSaddleForm`, `ContinuousLinearMap.sesqSaddleTestConst`,
  `ContinuousLinearMap.exists_sesqSaddleForm_test_pair`,
  `ContinuousLinearMap.satisfiesSesqInfSupWith_sesqSaddleForm`,
  `ContinuousLinearMap.perturbedSesqSaddleForm`, `ContinuousLinearMap.saddleSubmodule`,
  `ContinuousLinearMap.perturbedSesqSaddleForm_satisfiesSesqInfSupWith`,
  `ContinuousLinearMap.eq_of_perturbedSesqSaddleForm_eq`,
  `ContinuousLinearMap.perturbedSesqSaddleForm_cea_bound`,
  `ContinuousLinearMap.perturbedSesqSaddleForm_cea_bound_of_lbb`.
* `ContinuousLinearMap.sesqBrezziPrimalWitness`, `ContinuousLinearMap.sesqBrezziConstraintWitness`,
  `ContinuousLinearMap.sesqBrezziWitness_hypotheses`,
  `ContinuousLinearMap.sesqBrezziZeroCoupling_sharpness`.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### 1. Conjugate-Flipped Coupling Form and Sesquilinear LBB Condition -/

section SesqLBBBasic

variable {𝕜 V Q : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- Conjugate-flipped coupling form `bConjFlip b : Q →L[𝕜] V →L⋆[𝕜] 𝕜` associated to a bounded
physics/PDE-order sesquilinear form `b : V →L[𝕜] Q →L⋆[𝕜] 𝕜`, defined by
`b.bConjFlip q v = starRingEnd 𝕜 (b v q)`. -/
def bConjFlip (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) : Q →L[𝕜] V →L⋆[𝕜] 𝕜 :=
  (compSL V 𝕜 𝕜 (RingHom.id 𝕜) (starRingEnd 𝕜)
    (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap).comp b.flip

lemma bConjFlip_def (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) :
    b.bConjFlip =
      (compSL V 𝕜 𝕜 (RingHom.id 𝕜) (starRingEnd 𝕜)
        (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap).comp b.flip := by rfl

@[simp, grind =]
lemma bConjFlip_apply (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) (q : Q) (v : V) :
    b.bConjFlip q v = starRingEnd 𝕜 (b v q) := by rfl

/-- Applying `bConjFlip` twice recovers the original sesquilinear form `b`. -/
@[simp, grind =]
theorem bConjFlip_bConjFlip (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) : b.bConjFlip.bConjFlip = b := by
  ext v q; simp

private lemma norm_bConjFlip_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (b : E →L[𝕜] F →L⋆[𝕜] 𝕜) :
    ‖b.bConjFlip‖ ≤ ‖b‖ := by
  refine opNorm_le_bound _ (norm_nonneg b) fun q ↦
    opNorm_le_bound _ (mul_nonneg (norm_nonneg b) (norm_nonneg q)) fun v ↦ ?_
  rw [bConjFlip_apply, RingHomIsometric.norm_map]
  exact (b.le_opNorm₂ v q).trans_eq (by ring)

/-- `bConjFlip` preserves the operator norm: `‖b.bConjFlip‖ = ‖b‖`. -/
@[simp]
theorem norm_bConjFlip_eq (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) : ‖b.bConjFlip‖ = ‖b‖ :=
  le_antisymm (norm_bConjFlip_le b)
    ((by rw [bConjFlip_bConjFlip] : ‖b‖ = ‖b.bConjFlip.bConjFlip‖).trans_le
      (norm_bConjFlip_le b.bConjFlip))

/-- Sesquilinear Ladyzhenskaya--Babuška--Brezzi (LBB) inf--sup condition on
`b : V →L[𝕜] Q →L⋆[𝕜] 𝕜` with constant `β`: `0 < β` and `β * ‖q‖ ≤ ‖b.bConjFlip q‖` (`∀ q : Q`). -/
def SatisfiesSesqLBB (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) (β : ℝ) : Prop :=
  0 < β ∧ ∀ q : Q, β * ‖q‖ ≤ ‖b.bConjFlip q‖

lemma satisfiesSesqLBB_def (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) (β : ℝ) :
    b.SatisfiesSesqLBB β = (0 < β ∧ ∀ q : Q, β * ‖q‖ ≤ ‖b.bConjFlip q‖) := by rfl

@[simp, grind =]
lemma satisfiesSesqLBB_iff {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {β : ℝ} :
    b.SatisfiesSesqLBB β ↔ 0 < β ∧ ∀ q : Q, β * ‖q‖ ≤ ‖b.bConjFlip q‖ := by rfl

lemma SatisfiesSesqLBB.pos {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {β : ℝ} (hb : b.SatisfiesSesqLBB β) :
    0 < β := hb.1

lemma SatisfiesSesqLBB.mul_norm_le {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {β : ℝ}
    (hb : b.SatisfiesSesqLBB β) (q : Q) : β * ‖q‖ ≤ ‖b.bConjFlip q‖ := hb.2 q

/-- Monotonicity of `SatisfiesSesqLBB` with respect to smaller positive constants. -/
lemma SatisfiesSesqLBB.mono {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {β₁ β₂ : ℝ}
    (hb : b.SatisfiesSesqLBB β₂) (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) : b.SatisfiesSesqLBB β₁ :=
  ⟨hβ₁, fun q ↦ (mul_le_mul_of_nonneg_right hle (norm_nonneg q)).trans (hb.2 q)⟩

end SesqLBBBasic

section SesqLBBNormed

variable {𝕜 V Q : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- When `Q` is a normed space, `b.SatisfiesSesqLBB β` implies `b.bConjFlip.ker = ⊥`. -/
lemma SatisfiesSesqLBB.ker_eq_bot [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {β : ℝ} (hb : b.SatisfiesSesqLBB β) :
    b.bConjFlip.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro q hq
  have h0 : β * ‖q‖ ≤ 0 := by have hbq : b.bConjFlip q = 0 := hq; simpa [hbq] using hb.mul_norm_le q
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hb.pos) (norm_nonneg q))

/-- Right-inverse criterion for `SatisfiesSesqLBB`: if `b u q = ⟪q, D u⟫_𝕜` and every `q : Q`
admits `u : V` with `D u = q` and `β * ‖u‖ ≤ ‖q‖` (`0 < β`), then `b.SatisfiesSesqLBB β`. -/
theorem satisfiesSesqLBB_of_exists_rightInverse [SeminormedAddCommGroup Q] [InnerProductSpace 𝕜 Q]
    {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {D : V → Q} {β : ℝ} (hβ : 0 < β)
    (hbD : ∀ (u : V) (q : Q), b u q = ⟪q, D u⟫_𝕜)
    (hrinv : ∀ q : Q, ∃ u : V, D u = q ∧ β * ‖u‖ ≤ ‖q‖) : b.SatisfiesSesqLBB β := by
  refine ⟨hβ, fun q ↦ ?_⟩
  by_cases hq0 : ‖q‖ = 0
  · rw [hq0, mul_zero]; exact norm_nonneg _
  · have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
    obtain ⟨u, hDu, hu_le⟩ := hrinv q
    have hsq : ‖q‖ ^ 2 ≤ ‖b.bConjFlip q‖ * ‖u‖ := by
      calc ‖q‖ ^ 2 = ‖((‖q‖ : 𝕜) ^ 2)‖ := by
            rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg q)]
        _ = ‖⟪q, q⟫_𝕜‖ := by rw [inner_self_eq_norm_sq_to_K]
        _ = ‖b.bConjFlip q u‖ := by rw [bConjFlip_apply, RingHomIsometric.norm_map, hbD u q, hDu]
        _ ≤ ‖b.bConjFlip q‖ * ‖u‖ := (b.bConjFlip q).le_opNorm u
    have hmul : β * ‖q‖ * ‖q‖ ≤ ‖b.bConjFlip q‖ * ‖q‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hsq hβ.le,
        mul_le_mul_of_nonneg_left hu_le (norm_nonneg (b.bConjFlip q))]
    exact le_of_mul_le_mul_right hmul hqpos

end SesqLBBNormed

/-! ### 2. Complex / `RCLike` Brezzi Saddle-Point Splitting Theorem -/

section ComplexBrezzi

variable {𝕜 V Q : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup Q] [InnerProductSpace 𝕜 Q]

section AdjointHelper

variable [CompleteSpace V]

private def sesqConstraintAdjointOp (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) : Q →L[𝕜] V :=
  (conjDualRepEquiv 𝕜 V).toContinuousLinearEquiv.toContinuousLinearMap.comp b.bConjFlip

private lemma inner_sesqConstraintAdjointOp_right (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) (q : Q) (v : V) :
    ⟪v, sesqConstraintAdjointOp b q⟫_𝕜 = starRingEnd 𝕜 (b v q) :=
  inner_conjDualRep (b.bConjFlip q) v

private lemma inner_sesqConstraintAdjointOp_left (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) (q : Q) (v : V) :
    ⟪sesqConstraintAdjointOp b q, v⟫_𝕜 = b v q := by
  rw [← inner_conj_symm, inner_sesqConstraintAdjointOp_right, starRingEnd_self_apply]

private lemma norm_sesqConstraintAdjointOp (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) (q : Q) :
    ‖sesqConstraintAdjointOp b q‖ = ‖b.bConjFlip q‖ :=
  (conjDualRepEquiv 𝕜 V).norm_map (b.bConjFlip q)

end AdjointHelper

private lemma sesqSaddlePoint_unique {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜}
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v))
    (hb : b.SatisfiesSesqLBB β) {f : V →L⋆[𝕜] 𝕜} {g : Q →L⋆[𝕜] 𝕜} {up₁ up₂ : V × Q}
    (h₁ : (∀ v : V, a up₁.1 v + starRingEnd 𝕜 (b v up₁.2) = f v) ∧ (∀ q : Q, b up₁.1 q = g q))
    (h₂ : (∀ v : V, a up₂.1 v + starRingEnd 𝕜 (b v up₂.2) = f v) ∧ (∀ q : Q, b up₂.1 q = g q)) :
    up₁ = up₂ := by
  let du : V := up₁.1 - up₂.1
  let dp : Q := up₁.2 - up₂.2
  have hdu_ker : du ∈ b.ker := by rw [LinearMap.mem_ker]; ext q; simp [du, h₁.2 q, h₂.2 q]
  have h_eq1 (v : V) : a du v + starRingEnd 𝕜 (b v dp) = 0 := by
    simpa only [du, dp, map_sub, sub_apply, add_sub_add_comm] using
      sub_eq_zero.mpr ((h₁.1 v).trans (h₂.1 v).symm)
  have hb_dudp : b du dp = 0 := by have hker : b du = 0 := hdu_ker; simp [hker]
  have ha_du : a du du = 0 := by simpa [hb_dudp] using h_eq1 du
  have hdu_zero : du = 0 := by
    have hle := ha du hdu_ker; rw [ha_du, map_zero] at hle
    exact norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hα) (sq_nonneg _)))
  have hdp_ker : dp ∈ b.bConjFlip.ker := by
    rw [LinearMap.mem_ker]; ext v; simpa [hdu_zero] using h_eq1 v
  exact Prod.ext (sub_eq_zero.mp hdu_zero)
    (sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hb.ker_eq_bot dp hdp_ker))

variable [CompleteSpace V] [CompleteSpace Q]

/-- **Bounded Sesquilinear Constraint Right Inverse.** Under `b.SatisfiesSesqLBB β`, there exists a
continuous `𝕜`-linear operator `R : (Q →L⋆[𝕜] 𝕜) →L[𝕜] V` with `‖R‖ ≤ β⁻¹`, landing orthogonal to
`b.ker` and satisfying `b (R g) q = g q` for all `g : Q →L⋆[𝕜] 𝕜` and `q : Q`. -/
theorem exists_sesqConstraint_rightInverse (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) {β : ℝ}
    (hb : b.SatisfiesSesqLBB β) :
    ∃ R : (Q →L⋆[𝕜] 𝕜) →L[𝕜] V, ‖R‖ ≤ β⁻¹ ∧
      (∀ (g : Q →L⋆[𝕜] 𝕜) (v₀ : V), v₀ ∈ b.ker → ⟪R g, v₀⟫_𝕜 = 0) ∧
      (∀ (g : Q →L⋆[𝕜] 𝕜) (q : Q), b (R g) q = g q) := by
  let S : Q →L[𝕜] V := sesqConstraintAdjointOp b
  have hS_bound (q : Q) : β * ‖(LinearMap.id : Q →ₗ[𝕜] Q) q‖ ≤ ‖S.toLinearMap q‖ := by
    simpa [S, norm_sesqConstraintAdjointOp] using hb.mul_norm_le q
  obtain ⟨R₀, hR₀_norm, hR₀_mem, hR₀_eq⟩ :=
    LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
      S.toLinearMap (LinearMap.id : Q →ₗ[𝕜] Q) hb.pos hS_bound
  let R : (Q →L⋆[𝕜] 𝕜) →L[𝕜] V :=
    R₀.comp (conjDualRepEquiv 𝕜 Q).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨R, R.opNorm_le_bound (inv_nonneg.mpr hb.pos.le) fun g ↦ ?_, fun g v₀ hv₀ ↦ ?_,
    fun g q ↦ ?_⟩
  · calc ‖R g‖ ≤ ‖R₀‖ * ‖conjDualRepEquiv 𝕜 Q g‖ := R₀.le_opNorm _
      _ = ‖R₀‖ * ‖g‖ := by rw [(conjDualRepEquiv 𝕜 Q).norm_map]
      _ ≤ β⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_right hR₀_norm (norm_nonneg g)
  · have hv₀orth : v₀ ∈ S.toLinearMap.rangeᗮ := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨q, rfl⟩
      have hbq : b v₀ q = 0 := by have hker : b v₀ = 0 := hv₀; simp [hker]
      rw [show S.toLinearMap q = S q from rfl, inner_sesqConstraintAdjointOp_left, hbq]
    have h0 : ⟪v₀, R g⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).mp (hR₀_mem _) v₀ hv₀orth
    rw [← inner_conj_symm, h0, map_zero]
  · have h1 : ⟪R g, S q⟫_𝕜 = ⟪conjDualRepEquiv 𝕜 Q g, q⟫_𝕜 := hR₀_eq (conjDualRepEquiv 𝕜 Q g) q
    rw [inner_sesqConstraintAdjointOp_right, ← inner_conj_symm, conjDualRepEquiv_apply,
      inner_conjDualRep] at h1
    simpa only [starRingEnd_self_apply] using congrArg (starRingEnd 𝕜) h1

private lemma exists_sesqSaddlePoint_with_bounds {a : V →L[𝕜] V →L⋆[𝕜] 𝕜}
    {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {α β : ℝ} (hα : 0 < α)
    (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v))
    (hb : b.SatisfiesSesqLBB β) (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    ∃ up : V × Q,
      ((∀ v : V, a up.1 v + starRingEnd 𝕜 (b v up.2) = f v) ∧ (∀ q : Q, b up.1 q = g q)) ∧
      ‖up.1‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖up.2‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨R, hR_norm, -, hR_eq⟩ := exists_sesqConstraint_rightInverse b hb
  let u_g : V := R g
  have hu_g_norm : ‖u_g‖ ≤ β⁻¹ * ‖g‖ :=
    (R.le_opNorm g).trans (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg g))
  let K : Submodule 𝕜 V := b.ker
  have : CompleteSpace K := b.isClosed_ker.completeSpace_coe
  let a_K : K →L[𝕜] K →L⋆[𝕜] 𝕜 := sesqRestrict K a
  have haK_inf : a_K.SatisfiesSesqInfSupWith α := by
    refine ⟨hα, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ = 0
    · rw [hz, mul_zero]; exact norm_nonneg _
    · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
      have h1 : α * ‖z‖ ^ 2 ≤ RCLike.re (a_K z z) := ha z.1 z.2
      have hre : α * ‖z‖ ^ 2 ≤ ‖a_K z‖ * ‖z‖ :=
        h1.trans <| (le_abs_self _).trans <|
          (RCLike.abs_re_le_norm (a_K z z)).trans ((a_K z).le_opNorm z)
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hre) hzpos
  have haK_nd : a_K.IsSesqAdjointNondegenerate := fun w hw ↦ by
    have hle := ha w.1 w.2; have h0 : a w.1 w.1 = 0 := hw w; rw [h0, map_zero] at hle
    ext; exact norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hα) (sq_nonneg _)))
  let ℓK : K →L⋆[𝕜] 𝕜 := conjDualRestrict K (f - a u_g)
  obtain ⟨u_0, hu_0_eq, -⟩ := existsUnique_forall_sesq_eq_of_infSup haK_inf haK_nd ℓK
  have hu_0_norm : ‖u_0.1‖ ≤ α⁻¹ * (‖f‖ + ‖a‖ * ‖u_g‖) := (le_inv_mul_iff₀ hα).mpr <| by
    calc α * ‖u_0.1‖ ≤ ‖ℓK‖ := mul_norm_le_norm_of_forall_sesq_eq haK_inf hu_0_eq
      _ ≤ ‖f - a u_g‖ := norm_conjDualRestrict_apply_le K (f - a u_g)
      _ ≤ ‖f‖ + ‖a u_g‖ := norm_sub_le f (a u_g)
      _ ≤ ‖f‖ + ‖a‖ * ‖u_g‖ := by gcongr; exact a.le_opNorm u_g
  let u : V := u_0.1 + u_g
  have hu_b (q : Q) : b u q = g q := by have hb0 : b u_0.1 = 0 := u_0.2; simp [u, hb0, u_g, hR_eq]
  have hu_bound : ‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hcoef : 0 ≤ 1 + α⁻¹ * ‖a‖ := by positivity
    calc ‖u‖ ≤ ‖u_0.1‖ + ‖u_g‖ := norm_add_le _ _
      _ ≤ α⁻¹ * (‖f‖ + ‖a‖ * ‖u_g‖) + ‖u_g‖ := by gcongr
      _ = α⁻¹ * ‖f‖ + (1 + α⁻¹ * ‖a‖) * ‖u_g‖ := by ring
      _ ≤ α⁻¹ * ‖f‖ + (1 + α⁻¹ * ‖a‖) * (β⁻¹ * ‖g‖) := by gcongr
      _ = (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by simp only [div_eq_mul_inv]; ring
  let ρ : V →L⋆[𝕜] 𝕜 := f - a u
  have hρ_ker (v₀ : V) (hv₀ : v₀ ∈ b.ker) : ρ v₀ = 0 := by
    have hz : a u_0.1 v₀ = f v₀ - a u_g v₀ := hu_0_eq ⟨v₀, hv₀⟩
    simp only [ρ, u, map_add, sub_apply, add_apply, hz]; abel
  let S : Q →L[𝕜] V := sesqConstraintAdjointOp b
  have hanti : AntilipschitzWith β⁻¹.toNNReal S := S.antilipschitz_of_bound fun q ↦ by
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hb.pos.le),
      le_inv_mul_iff₀ hb.pos, norm_sesqConstraintAdjointOp]
    exact hb.mul_norm_le q
  have : CompleteSpace S.range := (hanti.isClosed_range S.uniformContinuous).completeSpace_coe
  let rρ : V := conjDualRep ρ
  have hr_mem : rρ ∈ S.range := by
    rw [← S.range.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro v hv
    have hv_ker : v ∈ b.ker := by
      rw [LinearMap.mem_ker]; ext q
      simpa [S, inner_sesqConstraintAdjointOp_left] using
        (Submodule.mem_orthogonal S.range v).mp hv (S q) ⟨q, rfl⟩
    rw [inner_conjDualRep]; exact hρ_ker v hv_ker
  obtain ⟨p, hp⟩ := hr_mem
  have hp' : S p = rρ := hp
  have hp_eq (v : V) : a u v + starRingEnd 𝕜 (b v p) = f v := by
    have hbp : starRingEnd 𝕜 (b v p) = f v - a u v := by
      rw [← inner_sesqConstraintAdjointOp_right, hp', inner_conjDualRep]; rfl
    rw [hbp]; abel
  have hp_bound :
      ‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
    have hp1 : ‖p‖ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ‖u‖) := (le_inv_mul_iff₀ hb.pos).mpr <| by
      calc β * ‖p‖ ≤ ‖b.bConjFlip p‖ := hb.mul_norm_le p
        _ = ‖ρ‖ := by rw [← norm_sesqConstraintAdjointOp, hp', norm_conjDualRep]
        _ ≤ ‖f‖ + ‖a u‖ := norm_sub_le f (a u)
        _ ≤ ‖f‖ + ‖a‖ * ‖u‖ := by gcongr; exact a.le_opNorm u
    have hβinv : 0 ≤ β⁻¹ := inv_nonneg.mpr hb.pos.le
    calc ‖p‖ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ‖u‖) := hp1
      _ ≤ β⁻¹ * (‖f‖ + ‖a‖ * ((1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖)) := by gcongr
      _ = (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
          simp only [div_eq_mul_inv, sq]; ring
  exact ⟨(u, p), ⟨hp_eq, hu_b⟩, hu_bound, hp_bound⟩

/-- **Complex / `RCLike` Brezzi Saddle-Point Splitting Theorem.** Let `V` and `Q` be `[RCLike 𝕜]`
Hilbert spaces and let `a : V →L[𝕜] V →L⋆[𝕜] 𝕜` and `b : V →L[𝕜] Q →L⋆[𝕜] 𝕜` be bounded
physics/PDE-order sesquilinear forms. If `RCLike.re (a v v) ≥ α * ‖v‖ ^ 2` (`0 < α`) for all
`v ∈ b.ker` and `b.SatisfiesSesqLBB β`, then for every `f : V →L⋆[𝕜] 𝕜` and `g : Q →L⋆[𝕜] 𝕜`
there exists a unique `(u, p) : V × Q` solving `a u v + starRingEnd 𝕜 (b v p) = f v` (`∀ v : V`)
and `b u q = g q` (`∀ q : Q`). -/
theorem existsUnique_sesqSaddlePoint {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜}
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v))
    (hb : b.SatisfiesSesqLBB β) (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    ∃! up : V × Q,
      (∀ v : V, a up.1 v + starRingEnd 𝕜 (b v up.2) = f v) ∧ (∀ q : Q, b up.1 q = g q) := by
  obtain ⟨up, hup, -, -⟩ := exists_sesqSaddlePoint_with_bounds hα ha hb f g
  exact ⟨up, hup, fun _ h' ↦ sesqSaddlePoint_unique hα ha hb h' hup⟩

section BrezziSolutionAPI

variable (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) {α β : ℝ}
  (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v)) (hb : b.SatisfiesSesqLBB β)

/-- **Complex Brezzi Saddle-Point Solution Pair.** Unique solution `(u, p) : V × Q` of the
sesquilinear saddle-point system for `(a, b)` and forcing `(f, g)`. -/
def sesqBrezziSolution (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) : V × Q :=
  (existsUnique_sesqSaddlePoint hα ha hb f g).choose

lemma sesqBrezziSolution_def (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziSolution a b hα ha hb f g =
      (existsUnique_sesqSaddlePoint hα ha hb f g).choose := by rfl

/-- Primal component `u : V` of `sesqBrezziSolution`. -/
def sesqBrezziPrimal (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) : V :=
  (sesqBrezziSolution a b hα ha hb f g).1

lemma sesqBrezziPrimal_def (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziPrimal a b hα ha hb f g = (sesqBrezziSolution a b hα ha hb f g).1 := by rfl

/-- Multiplier component `p : Q` of `sesqBrezziSolution`. -/
def sesqBrezziMultiplier (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) : Q :=
  (sesqBrezziSolution a b hα ha hb f g).2

lemma sesqBrezziMultiplier_def (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziMultiplier a b hα ha hb f g = (sesqBrezziSolution a b hα ha hb f g).2 := by rfl

@[simp, grind =]
lemma sesqBrezziSolution_fst (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    (sesqBrezziSolution a b hα ha hb f g).1 = sesqBrezziPrimal a b hα ha hb f g := by rfl

@[simp, grind =]
lemma sesqBrezziSolution_snd (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    (sesqBrezziSolution a b hα ha hb f g).2 = sesqBrezziMultiplier a b hα ha hb f g := by rfl

/-- First sesquilinear Brezzi variational equation:
`a u v + starRingEnd 𝕜 (b v p) = f v` for all `v : V`. -/
@[simp, grind =]
theorem sesqBrezziPrimal_eq (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) (v : V) :
    a (sesqBrezziPrimal a b hα ha hb f g) v +
      starRingEnd 𝕜 (b v (sesqBrezziMultiplier a b hα ha hb f g)) = f v :=
  (existsUnique_sesqSaddlePoint hα ha hb f g).choose_spec.1.1 v

/-- Second sesquilinear Brezzi variational equation: `b u q = g q` for all `q : Q`. -/
@[simp, grind =]
theorem sesqBrezziConstraint_eq (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) (q : Q) :
    b (sesqBrezziPrimal a b hα ha hb f g) q = g q :=
  (existsUnique_sesqSaddlePoint hα ha hb f g).choose_spec.1.2 q

end BrezziSolutionAPI

/-- Uniqueness characterization of `sesqBrezziSolution`. -/
theorem eq_sesqBrezziSolution {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜}
    {α β : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v))
    (hb : b.SatisfiesSesqLBB β) {f : V →L⋆[𝕜] 𝕜} {g : Q →L⋆[𝕜] 𝕜} {up : V × Q}
    (h1 : ∀ v : V, a up.1 v + starRingEnd 𝕜 (b v up.2) = f v)
    (h2 : ∀ q : Q, b up.1 q = g q) :
    up = sesqBrezziSolution a b hα ha hb f g :=
  (existsUnique_sesqSaddlePoint hα ha hb f g).choose_spec.2 up ⟨h1, h2⟩

section BrezziStabilityAndLinearity

variable (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) {α β : ℝ}
  (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ RCLike.re (a v v)) (hb : b.SatisfiesSesqLBB β)

/-- **Sharp Sesquilinear Brezzi Primal Stability Estimate:**
`‖u‖ ≤ (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖`. -/
theorem norm_sesqBrezziPrimal_le (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    ‖sesqBrezziPrimal a b hα ha hb f g‖ ≤
      (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨up, hup, hu_le, -⟩ := exists_sesqSaddlePoint_with_bounds hα ha hb f g
  rw [sesqBrezziPrimal_def, ← eq_sesqBrezziSolution hα ha hb hup.1 hup.2]
  exact hu_le

/-- **Sharp Sesquilinear Brezzi Multiplier Stability Estimate:**
`‖p‖ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖`. -/
theorem norm_sesqBrezziMultiplier_le (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    ‖sesqBrezziMultiplier a b hα ha hb f g‖ ≤
      (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  obtain ⟨up, hup, -, hp_le⟩ := exists_sesqSaddlePoint_with_bounds hα ha hb f g
  rw [sesqBrezziMultiplier_def, ← eq_sesqBrezziSolution hα ha hb hup.1 hup.2]
  exact hp_le

private lemma sesqBrezziSolution_add (f₁ f₂ : V →L⋆[𝕜] 𝕜) (g₁ g₂ : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziSolution a b hα ha hb (f₁ + f₂) (g₁ + g₂) =
      sesqBrezziSolution a b hα ha hb f₁ g₁ + sesqBrezziSolution a b hα ha hb f₂ g₂ := by
  symm
  refine eq_sesqBrezziSolution hα ha hb (fun v ↦ ?_) (fun q ↦ by simp [sesqBrezziConstraint_eq])
  simp only [Prod.fst_add, Prod.snd_add, sesqBrezziSolution_fst, sesqBrezziSolution_snd,
    map_add, add_apply]
  rw [← sesqBrezziPrimal_eq a b hα ha hb f₁ g₁ v, ← sesqBrezziPrimal_eq a b hα ha hb f₂ g₂ v]
  ring

private lemma sesqBrezziSolution_smul (c : 𝕜) (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziSolution a b hα ha hb (c • f) (c • g) =
      c • sesqBrezziSolution a b hα ha hb f g := by
  symm
  refine eq_sesqBrezziSolution hα ha hb (fun v ↦ ?_) (fun q ↦ by simp [sesqBrezziConstraint_eq])
  simp only [Prod.smul_fst, Prod.smul_snd, sesqBrezziSolution_fst, sesqBrezziSolution_snd,
    map_smul, map_smulₛₗ, smul_apply, smul_eq_mul, map_mul, starRingEnd_self_apply]
  rw [← mul_add, sesqBrezziPrimal_eq]

/-- Additivity of `sesqBrezziPrimal` in `(f, g)`. -/
theorem sesqBrezziPrimal_add (f₁ f₂ : V →L⋆[𝕜] 𝕜) (g₁ g₂ : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziPrimal a b hα ha hb (f₁ + f₂) (g₁ + g₂) =
      sesqBrezziPrimal a b hα ha hb f₁ g₁ + sesqBrezziPrimal a b hα ha hb f₂ g₂ :=
  congrArg Prod.fst (sesqBrezziSolution_add a b hα ha hb f₁ f₂ g₁ g₂)

/-- `𝕜`-homogeneity of `sesqBrezziPrimal` in `(f, g)`. -/
theorem sesqBrezziPrimal_smul (c : 𝕜) (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziPrimal a b hα ha hb (c • f) (c • g) = c • sesqBrezziPrimal a b hα ha hb f g :=
  congrArg Prod.fst (sesqBrezziSolution_smul a b hα ha hb c f g)

/-- Additivity of `sesqBrezziMultiplier` in `(f, g)`. -/
theorem sesqBrezziMultiplier_add (f₁ f₂ : V →L⋆[𝕜] 𝕜) (g₁ g₂ : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziMultiplier a b hα ha hb (f₁ + f₂) (g₁ + g₂) =
      sesqBrezziMultiplier a b hα ha hb f₁ g₁ + sesqBrezziMultiplier a b hα ha hb f₂ g₂ :=
  congrArg Prod.snd (sesqBrezziSolution_add a b hα ha hb f₁ f₂ g₁ g₂)

/-- `𝕜`-homogeneity of `sesqBrezziMultiplier` in `(f, g)`. -/
theorem sesqBrezziMultiplier_smul (c : 𝕜) (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) :
    sesqBrezziMultiplier a b hα ha hb (c • f) (c • g) =
      c • sesqBrezziMultiplier a b hα ha hb f g :=
  congrArg Prod.snd (sesqBrezziSolution_smul a b hα ha hb c f g)

/-- Bundled continuous `𝕜`-linear primal solution operator
`((V →L⋆[𝕜] 𝕜) × (Q →L⋆[𝕜] 𝕜)) →L[𝕜] V` sending `(f, g)` to `sesqBrezziPrimal a b hα ha hb f g`. -/
def sesqBrezziPrimalL : ((V →L⋆[𝕜] 𝕜) × (Q →L⋆[𝕜] 𝕜)) →L[𝕜] V :=
  LinearMap.mkContinuous
    { toFun := fun fg ↦ sesqBrezziPrimal a b hα ha hb fg.1 fg.2
      map_add' := fun fg₁ fg₂ ↦ sesqBrezziPrimal_add a b hα ha hb fg₁.1 fg₂.1 fg₁.2 fg₂.2
      map_smul' := fun c fg ↦ sesqBrezziPrimal_smul a b hα ha hb c fg.1 fg.2 }
    (1 / α + (1 / β) * (1 + ‖a‖ / α)) fun fg ↦ by
      have hpos := hb.pos; have hf := norm_fst_le fg; have hg := norm_snd_le fg
      calc ‖sesqBrezziPrimal a b hα ha hb fg.1 fg.2‖
          ≤ (1 / α) * ‖fg.1‖ + (1 / β) * (1 + ‖a‖ / α) * ‖fg.2‖ :=
            norm_sesqBrezziPrimal_le a b hα ha hb fg.1 fg.2
        _ ≤ (1 / α) * ‖fg‖ + (1 / β) * (1 + ‖a‖ / α) * ‖fg‖ := by gcongr
        _ = (1 / α + (1 / β) * (1 + ‖a‖ / α)) * ‖fg‖ := by ring

@[simp, grind =]
lemma sesqBrezziPrimalL_apply (fg : (V →L⋆[𝕜] 𝕜) × (Q →L⋆[𝕜] 𝕜)) :
    sesqBrezziPrimalL a b hα ha hb fg = sesqBrezziPrimal a b hα ha hb fg.1 fg.2 := by rfl

/-- Operator-norm bound on `sesqBrezziPrimalL`. -/
theorem norm_sesqBrezziPrimalL_le :
    ‖sesqBrezziPrimalL a b hα ha hb‖ ≤ 1 / α + (1 / β) * (1 + ‖a‖ / α) :=
  have hpos := hb.pos
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Bundled continuous `𝕜`-linear multiplier solution operator
`((V →L⋆[𝕜] 𝕜) × (Q →L⋆[𝕜] 𝕜)) →L[𝕜] Q` sending `(f, g)` to
`sesqBrezziMultiplier a b hα ha hb f g`. -/
def sesqBrezziMultiplierL : ((V →L⋆[𝕜] 𝕜) × (Q →L⋆[𝕜] 𝕜)) →L[𝕜] Q :=
  LinearMap.mkContinuous
    { toFun := fun fg ↦ sesqBrezziMultiplier a b hα ha hb fg.1 fg.2
      map_add' := fun fg₁ fg₂ ↦ sesqBrezziMultiplier_add a b hα ha hb fg₁.1 fg₂.1 fg₁.2 fg₂.2
      map_smul' := fun c fg ↦ sesqBrezziMultiplier_smul a b hα ha hb c fg.1 fg.2 }
    ((1 / β) * (1 + ‖a‖ / α) + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α)) fun fg ↦ by
      have hpos := hb.pos; have hf := norm_fst_le fg; have hg := norm_snd_le fg
      calc ‖sesqBrezziMultiplier a b hα ha hb fg.1 fg.2‖
          ≤ (1 / β) * (1 + ‖a‖ / α) * ‖fg.1‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖fg.2‖ :=
            norm_sesqBrezziMultiplier_le a b hα ha hb fg.1 fg.2
        _ ≤ (1 / β) * (1 + ‖a‖ / α) * ‖fg‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖fg‖ := by gcongr
        _ = ((1 / β) * (1 + ‖a‖ / α) + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α)) * ‖fg‖ := by ring

@[simp, grind =]
lemma sesqBrezziMultiplierL_apply (fg : (V →L⋆[𝕜] 𝕜) × (Q →L⋆[𝕜] 𝕜)) :
    sesqBrezziMultiplierL a b hα ha hb fg = sesqBrezziMultiplier a b hα ha hb fg.1 fg.2 := by rfl

/-- Operator-norm bound on `sesqBrezziMultiplierL`. -/
theorem norm_sesqBrezziMultiplierL_le :
    ‖sesqBrezziMultiplierL a b hα ha hb‖ ≤
      (1 / β) * (1 + ‖a‖ / α) + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) :=
  have hpos := hb.pos
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end BrezziStabilityAndLinearity

end ComplexBrezzi

/-! ### 3. Combined Sesquilinear Saddle-Point Form, Global Test-Pair Inf--Sup, and Perturbed Céa -/

section CombinedSaddleForm

variable {𝕜 V Q : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- Combined physics/PDE-order sesquilinear saddle-point form on `WithLp 2 (V × Q)`:
`sesqSaddleForm a b up vq = a up.fst vq.fst + starRingEnd 𝕜 (b vq.fst up.snd) + b up.fst vq.snd`. -/
def sesqSaddleForm (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) :
    WithLp 2 (V × Q) →L[𝕜] WithLp 2 (V × Q) →L⋆[𝕜] 𝕜 :=
  a.bilinearComp (WithLp.fstL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q) +
    b.bConjFlip.bilinearComp (WithLp.sndL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q) +
    b.bilinearComp (WithLp.fstL 2 𝕜 V Q) (WithLp.sndL 2 𝕜 V Q)

lemma sesqSaddleForm_def (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) :
    sesqSaddleForm a b =
      a.bilinearComp (WithLp.fstL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q) +
        b.bConjFlip.bilinearComp (WithLp.sndL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q) +
        b.bilinearComp (WithLp.fstL 2 𝕜 V Q) (WithLp.sndL 2 𝕜 V Q) := by rfl

@[simp, grind =]
lemma sesqSaddleForm_apply (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜)
    (up vq : WithLp 2 (V × Q)) :
    sesqSaddleForm a b up vq =
      a up.fst vq.fst + starRingEnd 𝕜 (b vq.fst up.snd) + b up.fst vq.snd := by
  simp [sesqSaddleForm_def]

/-- Equivalence between the combined variational equation for `sesqSaddleForm a b` and the split
sesquilinear Brezzi saddle-point system. -/
theorem forall_sesqSaddleForm_eq_iff (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜)
    (f : V →L⋆[𝕜] 𝕜) (g : Q →L⋆[𝕜] 𝕜) (up : WithLp 2 (V × Q)) :
    (∀ vq : WithLp 2 (V × Q), sesqSaddleForm a b up vq = f vq.fst + g vq.snd) ↔
      (∀ v : V, a up.fst v + starRingEnd 𝕜 (b v up.snd) = f v) ∧
        (∀ q : Q, b up.fst q = g q) := by
  refine ⟨fun h ↦ ⟨fun v ↦ by simpa using h (WithLp.toLp 2 (v, (0 : Q))),
    fun q ↦ by simpa using h (WithLp.toLp 2 ((0 : V), q))⟩, fun ⟨h₁, h₂⟩ vq ↦ ?_⟩
  rw [sesqSaddleForm_apply, h₁ vq.fst, h₂ vq.snd]

/-- Componentwise norm bound on `sesqSaddleForm a b up vq`:
`‖sesqSaddleForm a b up vq‖ ≤ ‖a‖ * ‖up.fst‖ * ‖vq.fst‖ + ‖b‖ * ‖vq.fst‖ * ‖up.snd‖ +
  ‖b‖ * ‖up.fst‖ * ‖vq.snd‖`. -/
theorem norm_sesqSaddleForm_apply_le (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜)
    (up vq : WithLp 2 (V × Q)) :
    ‖sesqSaddleForm a b up vq‖ ≤
      ‖a‖ * ‖up.fst‖ * ‖vq.fst‖ + ‖b‖ * ‖vq.fst‖ * ‖up.snd‖ + ‖b‖ * ‖up.fst‖ * ‖vq.snd‖ := by
  rw [sesqSaddleForm_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ (b.le_opNorm₂ up.fst vq.snd))
  refine (norm_add_le _ _).trans (add_le_add (a.le_opNorm₂ up.fst vq.fst) ?_)
  rw [RingHomIsometric.norm_map]; exact b.le_opNorm₂ vq.fst up.snd

/-- Operator-norm bound `‖sesqSaddleForm a b‖ ≤ ‖a‖ + 2 * ‖b‖` on `WithLp 2 (V × Q)`. -/
theorem norm_sesqSaddleForm_le (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜) :
    ‖sesqSaddleForm a b‖ ≤ ‖a‖ + 2 * ‖b‖ := by
  refine opNorm_le_bound _ (by positivity) fun up ↦ opNorm_le_bound _ (by positivity) fun vq ↦ ?_
  have hu1 := WithLp.norm_fst_le (x := up); have hu2 := WithLp.norm_snd_le (x := up)
  have hv1 := WithLp.norm_fst_le (x := vq); have hv2 := WithLp.norm_snd_le (x := vq)
  calc ‖sesqSaddleForm a b up vq‖
      ≤ ‖a‖ * ‖up.fst‖ * ‖vq.fst‖ + ‖b‖ * ‖vq.fst‖ * ‖up.snd‖ + ‖b‖ * ‖up.fst‖ * ‖vq.snd‖ :=
        norm_sesqSaddleForm_apply_le a b up vq
    _ ≤ ‖a‖ * ‖up‖ * ‖vq‖ + ‖b‖ * ‖vq‖ * ‖up‖ + ‖b‖ * ‖up‖ * ‖vq‖ := by gcongr
    _ = (‖a‖ + 2 * ‖b‖) * ‖up‖ * ‖vq‖ := by ring

/-- Any sesquilinear form admitting a unit-scaled real-part test witness with constant `C_J > 0`
satisfies `SatisfiesSesqInfSupWith C_J⁻¹`. -/
theorem satisfiesSesqInfSupWith_of_re_test_pair {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : E →L[𝕜] E →L⋆[𝕜] 𝕜} {C_J : ℝ} (hCJ : 0 < C_J)
    (htest : ∀ u : E, ∃ v : E, ‖v‖ ≤ ‖u‖ ∧ ‖u‖ ^ 2 ≤ C_J * RCLike.re (A u v)) :
    A.SatisfiesSesqInfSupWith C_J⁻¹ := by
  refine ⟨inv_pos.mpr hCJ, fun u ↦ ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0, mul_zero]; exact norm_nonneg _
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    obtain ⟨v, hv_norm, hv_re⟩ := htest u
    have hupper : RCLike.re (A u v) ≤ ‖A u‖ * ‖u‖ :=
      (le_abs_self _).trans <| (RCLike.abs_re_le_norm _).trans <|
        ((A u).le_opNorm v).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
    exact (inv_mul_le_iff₀ hCJ).mpr <| le_of_mul_le_mul_right
      (by nlinarith [mul_le_mul_of_nonneg_left hupper hCJ.le]) hupos

/-- Explicit positive constant `C_J` in the global test-pair inf--sup estimate for
`sesqSaddleForm a b` when `b u q = ⟪q, D u⟫_𝕜` and `α * ‖u‖ ^ 2 ≤ Re (a u u) + η * ‖D u‖ ^ 2`. -/
def sesqSaddleTestConst (D : V →L[𝕜] Q) (α η M_a γ : ℝ) : ℝ :=
  let δ : ℝ := α * γ ^ 2 / M_a ^ 2
  (2 + η * ‖D‖ + δ / γ) / min (α / 2) (δ / 2)

lemma sesqSaddleTestConst_def (D : V →L[𝕜] Q) (α η M_a γ : ℝ) :
    sesqSaddleTestConst D α η M_a γ =
      let δ : ℝ := α * γ ^ 2 / M_a ^ 2
      (2 + η * ‖D‖ + δ / γ) / min (α / 2) (δ / 2) := by rfl

/-- Positivity of `sesqSaddleTestConst` for positive parameters `α, η, M_a, γ > 0`. -/
theorem sesqSaddleTestConst_pos (D : V →L[𝕜] Q) {α η M_a γ : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hMa : 0 < M_a) (hγ : 0 < γ) :
    0 < sesqSaddleTestConst D α η M_a γ := by
  rw [sesqSaddleTestConst_def]
  set δ : ℝ := α * γ ^ 2 / M_a ^ 2
  have hδ : 0 < δ := by positivity
  exact div_pos (by positivity) (lt_min (half_pos hα) (half_pos hδ))

end CombinedSaddleForm

section GlobalTestPair

variable {𝕜 V Q : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace 𝕜 Q] [CompleteSpace Q]

/-- **Global Test-Pair Inf--Sup Bound (Explicit Constant Form).** When `D : V →L[𝕜] Q` represents
`b` via `b u q = ⟪q, D u⟫_𝕜`, `‖a‖ ≤ M_a` (`0 < M_a`), `α * ‖u‖ ^ 2 ≤ Re (a u u) + η * ‖D u‖ ^ 2`
(`0 < α`, `0 < η`), and `b.SatisfiesSesqLBB γ`, every `up : WithLp 2 (V × Q)` admits
`vq : WithLp 2 (V × Q)` with `‖vq‖ ≤ ‖up‖` and
`‖up‖ ^ 2 ≤ sesqSaddleTestConst D α η M_a γ * RCLike.re (sesqSaddleForm a b up vq)`. -/
theorem exists_sesqSaddleForm_test_pair_with_const
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} (D : V →L[𝕜] Q) {α η M_a γ : ℝ}
    (hbD : ∀ (u : V) (q : Q), b u q = ⟪q, D u⟫_𝕜)
    (hα : 0 < α) (hη : 0 < η) (hMa : 0 < M_a) (ha_norm : ‖a‖ ≤ M_a)
    (ha_dev : ∀ u : V, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + η * ‖D u‖ ^ 2)
    (hb : b.SatisfiesSesqLBB γ) (up : WithLp 2 (V × Q)) :
    ∃ vq : WithLp 2 (V × Q), ‖vq‖ ≤ ‖up‖ ∧
      ‖up‖ ^ 2 ≤ sesqSaddleTestConst D α η M_a γ * RCLike.re (sesqSaddleForm a b up vq) := by
  have hγ : 0 < γ := hb.pos
  obtain ⟨R, hR_norm, -, hR_eq⟩ := exists_sesqConstraint_rightInverse b hb
  set u : V := up.fst; set p : Q := up.snd
  set δ : ℝ := α * γ ^ 2 / M_a ^ 2
  have hδ : 0 < δ := by positivity
  set α_B : ℝ := min (α / 2) (δ / 2)
  have hαB : 0 < α_B := lt_min (half_pos hα) (half_pos hδ)
  set C_norm : ℝ := 2 + η * ‖D‖ + δ / γ
  have hCnorm : 0 < C_norm := by positivity
  let gp : Q →L⋆[𝕜] 𝕜 := (conjDualRepEquiv 𝕜 Q).symm p
  let w : V := R gp
  have hw_norm : ‖w‖ ≤ γ⁻¹ * ‖p‖ := by
    calc ‖w‖ ≤ ‖R‖ * ‖gp‖ := R.le_opNorm gp
      _ = ‖R‖ * ‖p‖ := by rw [(conjDualRepEquiv 𝕜 Q).symm.norm_map]
      _ ≤ γ⁻¹ * ‖p‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg p)
  have hbw_p : b w p = ((‖p‖ : 𝕜) ^ 2) := by
    rw [hR_eq gp p, conjDualRepEquiv_symm_apply, inner_self_eq_norm_sq_to_K]
  let v₀ : V := u + (δ : 𝕜) • w
  let q₀ : Q := -p + (η : 𝕜) • D u
  let vq₀ : WithLp 2 (V × Q) := WithLp.toLp 2 (v₀, q₀)
  have hvq₀_re : α_B * ‖up‖ ^ 2 ≤ RCLike.re (sesqSaddleForm a b up vq₀) := by
    have hexpand : RCLike.re (sesqSaddleForm a b up vq₀) =
        (RCLike.re (a u u) + η * ‖D u‖ ^ 2) + δ * RCLike.re (a u w) + δ * ‖p‖ ^ 2 := by
      have hbDu : b u (D u) = ((‖D u‖ : 𝕜) ^ 2) := by
        rw [hbD u (D u), inner_self_eq_norm_sq_to_K]
      change RCLike.re (a u (u + (δ : 𝕜) • w) + starRingEnd 𝕜 (b (u + (δ : 𝕜) • w) p) +
        b u (-p + (η : 𝕜) • D u)) = _
      rw [map_add (a u), map_smulₛₗ (a u), map_add b, add_apply, map_smul b, smul_apply,
        map_add (b u), map_neg (b u), map_smulₛₗ (b u), RCLike.conj_ofReal, RCLike.conj_ofReal,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hbw_p, hbDu]
      simp only [map_add, map_neg, map_mul, RCLike.conj_ofReal, RCLike.conj_re,
        RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      ring
    have hauw : -((M_a / γ) * ‖u‖ * ‖p‖) ≤ RCLike.re (a u w) := neg_le_of_abs_le <| by
      calc |RCLike.re (a u w)| ≤ ‖a u w‖ := RCLike.abs_re_le_norm (a u w)
        _ ≤ ‖a‖ * ‖u‖ * ‖w‖ := a.le_opNorm₂ u w
        _ ≤ M_a * ‖u‖ * (γ⁻¹ * ‖p‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha_norm (norm_nonneg u)) hw_norm
              (norm_nonneg w) (mul_nonneg hMa.le (norm_nonneg u))
        _ = (M_a / γ) * ‖u‖ * ‖p‖ := by rw [div_eq_mul_inv]; ring
    have hyoung : δ * ((M_a / γ) * ‖u‖ * ‖p‖) ≤ (α / 2) * ‖u‖ ^ 2 + (δ / 2) * ‖p‖ ^ 2 := by
      have hsq : 0 ≤ (δ / 2) * ((M_a / γ) * ‖u‖ - ‖p‖) ^ 2 := by positivity
      have hδeq : (δ / 2) * (M_a / γ) ^ 2 = α / 2 := by simp only [δ]; field_simp
      nlinarith
    have hmin_le : α_B * ‖up‖ ^ 2 ≤ (α / 2) * ‖u‖ ^ 2 + (δ / 2) * ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2 up, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖u‖))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ‖p‖))
    rw [hexpand]; nlinarith [ha_dev u, mul_le_mul_of_nonneg_left hauw hδ.le, hyoung, hmin_le]
  have hvq₀_norm : ‖vq₀‖ ≤ C_norm * ‖up‖ := by
    have hv₀ : ‖v₀‖ ≤ ‖u‖ + (δ / γ) * ‖p‖ := by
      calc ‖v₀‖ ≤ ‖u‖ + ‖(δ : 𝕜) • w‖ := norm_add_le _ _
        _ = ‖u‖ + δ * ‖w‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hδ]
        _ ≤ ‖u‖ + δ * (γ⁻¹ * ‖p‖) := by gcongr
        _ = ‖u‖ + (δ / γ) * ‖p‖ := by rw [div_eq_mul_inv]; ring
    have hq₀ : ‖q₀‖ ≤ ‖p‖ + η * ‖D‖ * ‖u‖ := by
      calc ‖q₀‖ ≤ ‖-p‖ + ‖(η : 𝕜) • D u‖ := norm_add_le _ _
        _ = ‖p‖ + η * ‖D u‖ := by rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hη]
        _ ≤ ‖p‖ + η * (‖D‖ * ‖u‖) := by gcongr; exact D.le_opNorm u
        _ = ‖p‖ + η * ‖D‖ * ‖u‖ := by ring
    have hu_le : ‖u‖ ≤ ‖up‖ := WithLp.norm_fst_le (x := up)
    have hp_le : ‖p‖ ≤ ‖up‖ := WithLp.norm_snd_le (x := up)
    calc ‖vq₀‖ ≤ ‖v₀‖ + ‖q₀‖ := WithLp.prod_norm_le_norm_fst_add_norm_snd vq₀
      _ ≤ (‖u‖ + (δ / γ) * ‖p‖) + (‖p‖ + η * ‖D‖ * ‖u‖) := add_le_add hv₀ hq₀
      _ = (1 + η * ‖D‖) * ‖u‖ + (1 + δ / γ) * ‖p‖ := by ring
      _ ≤ (1 + η * ‖D‖) * ‖up‖ + (1 + δ / γ) * ‖up‖ := by gcongr
      _ = C_norm * ‖up‖ := by simp only [C_norm]; ring
  let vq : WithLp 2 (V × Q) := ((C_norm⁻¹ : ℝ) : 𝕜) • vq₀
  refine ⟨vq, ?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hCnorm)]
    exact (inv_mul_le_iff₀ hCnorm).mpr hvq₀_norm
  · rw [sesqSaddleTestConst_def]
    change ‖up‖ ^ 2 ≤ (C_norm / α_B) * RCLike.re (sesqSaddleForm a b up vq)
    rw [map_smulₛₗ (sesqSaddleForm a b up), RCLike.conj_ofReal, smul_eq_mul, RCLike.re_ofReal_mul]
    exact ((le_inv_mul_iff₀ hαB).mpr hvq₀_re).trans_eq (by field_simp [hCnorm.ne', hαB.ne'])

/-- **Global Test-Pair Inf--Sup Theorem.** Under operator-represented coupling `b u q = ⟪q, D u⟫_𝕜`,
boundedness `‖a‖ ≤ M_a` (`0 < M_a`), operator-augmented coercivity
`α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + η * ‖D u‖ ^ 2` (`0 < α`, `0 < η`), and `b.SatisfiesSesqLBB γ`,
there exists a constant `C_J > 0` independent of `up` such that every `up : WithLp 2 (V × Q)`
admits `vq : WithLp 2 (V × Q)` with `‖vq‖ ≤ ‖up‖` and
`‖up‖ ^ 2 ≤ C_J * RCLike.re (sesqSaddleForm a b up vq)`. -/
theorem exists_sesqSaddleForm_test_pair
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} (D : V →L[𝕜] Q) {α η M_a γ : ℝ}
    (hbD : ∀ (u : V) (q : Q), b u q = ⟪q, D u⟫_𝕜)
    (hα : 0 < α) (hη : 0 < η) (hMa : 0 < M_a) (ha_norm : ‖a‖ ≤ M_a)
    (ha_dev : ∀ u : V, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + η * ‖D u‖ ^ 2)
    (hb : b.SatisfiesSesqLBB γ) :
    ∃ C_J : ℝ, 0 < C_J ∧ ∀ up : WithLp 2 (V × Q), ∃ vq : WithLp 2 (V × Q),
      ‖vq‖ ≤ ‖up‖ ∧ ‖up‖ ^ 2 ≤ C_J * RCLike.re (sesqSaddleForm a b up vq) :=
  ⟨sesqSaddleTestConst D α η M_a γ, sesqSaddleTestConst_pos D hα hη hMa hb.pos,
    exists_sesqSaddleForm_test_pair_with_const D hbD hα hη hMa ha_norm ha_dev hb⟩

/-- **Combined Saddle-Point Trial Inf--Sup Corollary.** Under the hypotheses of
`exists_sesqSaddleForm_test_pair`, `sesqSaddleForm a b` satisfies `SatisfiesSesqInfSupWith C_J⁻¹`
with `C_J = sesqSaddleTestConst D α η M_a γ`. -/
theorem satisfiesSesqInfSupWith_sesqSaddleForm
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} (D : V →L[𝕜] Q) {α η M_a γ : ℝ}
    (hbD : ∀ (u : V) (q : Q), b u q = ⟪q, D u⟫_𝕜)
    (hα : 0 < α) (hη : 0 < η) (hMa : 0 < M_a) (ha_norm : ‖a‖ ≤ M_a)
    (ha_dev : ∀ u : V, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + η * ‖D u‖ ^ 2)
    (hb : b.SatisfiesSesqLBB γ) :
    (sesqSaddleForm a b).SatisfiesSesqInfSupWith (sesqSaddleTestConst D α η M_a γ)⁻¹ :=
  satisfiesSesqInfSupWith_of_re_test_pair (sesqSaddleTestConst_pos D hα hη hMa hb.pos)
    (exists_sesqSaddleForm_test_pair_with_const D hbD hα hη hMa ha_norm ha_dev hb)

end GlobalTestPair

section PerturbedSaddleFormAndCea

section SubmoduleDef

variable {𝕜 V Q : Type*} [Semiring 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup Q] [Module 𝕜 Q]

/-- Product submodule `V_h × Q_h` inside the `L^2` product space `WithLp 2 (V × Q)`. -/
def saddleSubmodule (V_h : Submodule 𝕜 V) (Q_h : Submodule 𝕜 Q) :
    Submodule 𝕜 (WithLp 2 (V × Q)) :=
  V_h.comap (WithLp.fstₗ 2 𝕜 V Q) ⊓ Q_h.comap (WithLp.sndₗ 2 𝕜 V Q)

lemma saddleSubmodule_def (V_h : Submodule 𝕜 V) (Q_h : Submodule 𝕜 Q) :
    saddleSubmodule V_h Q_h =
      V_h.comap (WithLp.fstₗ 2 𝕜 V Q) ⊓ Q_h.comap (WithLp.sndₗ 2 𝕜 V Q) := by rfl

@[simp, grind =]
theorem mem_saddleSubmodule (V_h : Submodule 𝕜 V) (Q_h : Submodule 𝕜 Q)
    (up : WithLp 2 (V × Q)) :
    up ∈ saddleSubmodule V_h Q_h ↔ up.fst ∈ V_h ∧ up.snd ∈ Q_h := by rfl

end SubmoduleDef

section SubmoduleComplete

variable {𝕜 V Q : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup Q] [NormedSpace 𝕜 Q]

private def saddleSubmoduleEquiv (V_h : Submodule 𝕜 V) (Q_h : Submodule 𝕜 Q) :
    WithLp 2 (V_h × Q_h) ≃ₗᵢ[𝕜] saddleSubmodule V_h Q_h where
  toFun x := ⟨WithLp.toLp 2 (x.fst.1, x.snd.1), ⟨x.fst.2, x.snd.2⟩⟩
  invFun y := WithLp.toLp 2 (⟨y.1.fst, y.2.1⟩, ⟨y.1.snd, y.2.2⟩)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖WithLp.toLp 2 ((x.fst : V), (x.snd : Q))‖ ^ 2 = ‖x‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Completeness of `saddleSubmodule V_h Q_h` whenever `V_h` and `Q_h` are complete. -/
instance instCompleteSpaceSaddleSubmodule (V_h : Submodule 𝕜 V) (Q_h : Submodule 𝕜 Q)
    [CompleteSpace V_h] [CompleteSpace Q_h] : CompleteSpace (saddleSubmodule V_h Q_h) :=
  (saddleSubmoduleEquiv V_h Q_h).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- Perturbed combined sesquilinear saddle-point form on `WithLp 2 (V × Q)`:
`perturbedSesqSaddleForm a b c up vq = sesqSaddleForm a b up vq + c up.snd vq.fst`. -/
def perturbedSesqSaddleForm (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜)
    (c : Q →L[𝕜] V →L⋆[𝕜] 𝕜) : WithLp 2 (V × Q) →L[𝕜] WithLp 2 (V × Q) →L⋆[𝕜] 𝕜 :=
  sesqSaddleForm a b + c.bilinearComp (WithLp.sndL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q)

lemma perturbedSesqSaddleForm_def (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜)
    (c : Q →L[𝕜] V →L⋆[𝕜] 𝕜) :
    perturbedSesqSaddleForm a b c =
      sesqSaddleForm a b + c.bilinearComp (WithLp.sndL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q) := by rfl

@[simp, grind =]
lemma perturbedSesqSaddleForm_apply (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜)
    (c : Q →L[𝕜] V →L⋆[𝕜] 𝕜) (up vq : WithLp 2 (V × Q)) :
    perturbedSesqSaddleForm a b c up vq = sesqSaddleForm a b up vq + c up.snd vq.fst := by rfl

private lemma norm_saddlePerturbation_apply_le (c : Q →L[𝕜] V →L⋆[𝕜] 𝕜)
    (up vq : WithLp 2 (V × Q)) : ‖c up.snd vq.fst‖ ≤ ‖c‖ * ‖up‖ * ‖vq‖ :=
  (c.le_opNorm₂ up.snd vq.fst).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (x := up)) (norm_nonneg c))
      (WithLp.norm_fst_le (x := vq)) (norm_nonneg vq.fst) (by positivity)

/-- Operator-norm bound `‖perturbedSesqSaddleForm a b c‖ ≤ ‖a‖ + 2 * ‖b‖ + ‖c‖`. -/
theorem norm_perturbedSesqSaddleForm_le (a : V →L[𝕜] V →L⋆[𝕜] 𝕜) (b : V →L[𝕜] Q →L⋆[𝕜] 𝕜)
    (c : Q →L[𝕜] V →L⋆[𝕜] 𝕜) :
    ‖perturbedSesqSaddleForm a b c‖ ≤ ‖a‖ + 2 * ‖b‖ + ‖c‖ :=
  (norm_add_le _ _).trans <| add_le_add (norm_sesqSaddleForm_le a b) <|
    opNorm_le_bound _ (norm_nonneg c) fun up ↦
      opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg up))
        (norm_saddlePerturbation_apply_le c up)

/-- **Perturbed Combined Saddle-Point Trial Inf--Sup Stability.** If `sesqSaddleForm a b` satisfies
`SatisfiesSesqInfSupWith C_J⁻¹` and `C_J * ‖c‖ < 1`, then `perturbedSesqSaddleForm a b c` satisfies
`SatisfiesSesqInfSupWith (C_J⁻¹ - ‖c‖)`. -/
theorem perturbedSesqSaddleForm_satisfiesSesqInfSupWith
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {c : Q →L[𝕜] V →L⋆[𝕜] 𝕜} {C_J : ℝ}
    (hinf : (sesqSaddleForm a b).SatisfiesSesqInfSupWith C_J⁻¹) (hc : C_J * ‖c‖ < 1) :
    (perturbedSesqSaddleForm a b c).SatisfiesSesqInfSupWith (C_J⁻¹ - ‖c‖) := by
  have hCJ : 0 < C_J := inv_pos.mp hinf.pos
  have hlt : ‖c‖ < C_J⁻¹ :=
    lt_of_mul_lt_mul_left (hc.trans_eq (mul_inv_cancel₀ hCJ.ne').symm) hCJ.le
  refine ⟨sub_pos.mpr hlt, fun up ↦ ?_⟩
  let P := c.bilinearComp (WithLp.sndL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q)
  have hP : ‖P up‖ ≤ ‖c‖ * ‖up‖ := opNorm_le_bound _
    (mul_nonneg (norm_nonneg c) (norm_nonneg up)) (norm_saddlePerturbation_apply_le c up)
  have heq : sesqSaddleForm a b up = perturbedSesqSaddleForm a b c up - P up := by
    ext vq; simp [perturbedSesqSaddleForm_def, P]
  linarith [hinf.mul_norm_le up, hP, heq ▸ norm_sub_le (perturbedSesqSaddleForm a b c up) (P up)]

/-- **Subspace Perturbed Saddle-Point Inf--Sup Stability.** On any submodule
`W ≤ WithLp 2 (V × Q)`, if `sesqRestrict W (sesqSaddleForm a b)` satisfies
`SatisfiesSesqInfSupWith C_J⁻¹` and `C_J * ‖c‖ < 1`, then
`sesqRestrict W (perturbedSesqSaddleForm a b c)` satisfies
`SatisfiesSesqInfSupWith (C_J⁻¹ - ‖c‖)`. -/
theorem sesqRestrict_perturbedSesqSaddleForm_satisfiesSesqInfSupWith
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {c : Q →L[𝕜] V →L⋆[𝕜] 𝕜}
    (W : Submodule 𝕜 (WithLp 2 (V × Q))) {C_J : ℝ}
    (hinf : (sesqRestrict W (sesqSaddleForm a b)).SatisfiesSesqInfSupWith C_J⁻¹)
    (hc : C_J * ‖c‖ < 1) :
    (sesqRestrict W (perturbedSesqSaddleForm a b c)).SatisfiesSesqInfSupWith (C_J⁻¹ - ‖c‖) := by
  have hCJ : 0 < C_J := inv_pos.mp hinf.pos
  have hlt : ‖c‖ < C_J⁻¹ :=
    lt_of_mul_lt_mul_left (hc.trans_eq (mul_inv_cancel₀ hCJ.ne').symm) hCJ.le
  refine ⟨sub_pos.mpr hlt, fun up ↦ ?_⟩
  let PW := sesqRestrict W (c.bilinearComp (WithLp.sndL 2 𝕜 V Q) (WithLp.fstL 2 𝕜 V Q))
  have hPW : ‖PW up‖ ≤ ‖c‖ * ‖up‖ := opNorm_le_bound _
    (mul_nonneg (norm_nonneg c) (norm_nonneg up)) fun vq ↦ norm_saddlePerturbation_apply_le c up vq
  have heq : sesqRestrict W (sesqSaddleForm a b) up =
      sesqRestrict W (perturbedSesqSaddleForm a b c) up - PW up := by
    ext vq; simp [perturbedSesqSaddleForm_apply, PW]
  linarith [hinf.mul_norm_le up, hPW,
    heq ▸ norm_sub_le (sesqRestrict W (perturbedSesqSaddleForm a b c) up) (PW up)]

/-- **Perturbed Saddle-Point Quasi-Optimal Céa Error Bound** on a product subspace
`saddleSubmodule V_h Q_h`: under discrete inf--sup stability of `sesqSaddleForm a b` with constant
`C_J⁻¹` and `C_J * ‖c‖ < 1`, any Galerkin-orthogonal approximation `up_h ∈ saddleSubmodule V_h Q_h`
satisfies `‖up - up_h‖ ≤ (1 + ‖perturbedSesqSaddleForm a b c‖ / (C_J⁻¹ - ‖c‖)) * ‖up - wq_h‖`
for all `wq_h ∈ saddleSubmodule V_h Q_h`. -/
theorem perturbedSesqSaddleForm_cea_bound
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {c : Q →L[𝕜] V →L⋆[𝕜] 𝕜}
    {V_h : Submodule 𝕜 V} {Q_h : Submodule 𝕜 Q} {C_J : ℝ}
    (hinf : (sesqRestrict (saddleSubmodule V_h Q_h)
      (sesqSaddleForm a b)).SatisfiesSesqInfSupWith C_J⁻¹)
    (hc : C_J * ‖c‖ < 1) {up up_h : WithLp 2 (V × Q)}
    (hup_h : up_h ∈ saddleSubmodule V_h Q_h)
    (hgal : ∀ vq_h ∈ saddleSubmodule V_h Q_h, perturbedSesqSaddleForm a b c (up - up_h) vq_h = 0)
    {wq_h : WithLp 2 (V × Q)} (hwq_h : wq_h ∈ saddleSubmodule V_h Q_h) :
    ‖up - up_h‖ ≤ (1 + ‖perturbedSesqSaddleForm a b c‖ / (C_J⁻¹ - ‖c‖)) * ‖up - wq_h‖ :=
  norm_sub_le_one_add_div_mul_norm_sub
    (sesqRestrict_perturbedSesqSaddleForm_satisfiesSesqInfSupWith
      (saddleSubmodule V_h Q_h) hinf hc)
    hup_h hgal hwq_h

end SubmoduleComplete

section PerturbedUniqueness

variable {𝕜 V Q : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- **Uniqueness of Perturbed Combined Saddle-Point Solutions.** Under
`(sesqSaddleForm a b).SatisfiesSesqInfSupWith C_J⁻¹` and `C_J * ‖c‖ < 1`, any two pairs in
`WithLp 2 (V × Q)` agreeing under `perturbedSesqSaddleForm a b c` against all test pairs are
equal. -/
theorem eq_of_perturbedSesqSaddleForm_eq
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {c : Q →L[𝕜] V →L⋆[𝕜] 𝕜} {C_J : ℝ}
    (hinf : (sesqSaddleForm a b).SatisfiesSesqInfSupWith C_J⁻¹) (hc : C_J * ‖c‖ < 1)
    {up₁ up₂ : WithLp 2 (V × Q)}
    (heq : ∀ vq : WithLp 2 (V × Q),
      perturbedSesqSaddleForm a b c up₁ vq = perturbedSesqSaddleForm a b c up₂ vq) :
    up₁ = up₂ := by
  refine (perturbedSesqSaddleForm_satisfiesSesqInfSupWith hinf hc).injective ?_
  ext vq; exact heq vq

/-- **Subspace Uniqueness of Perturbed Combined Saddle-Point Solutions** on
`saddleSubmodule V_h Q_h` under discrete inf--sup stability with constant `C_J⁻¹` and
`C_J * ‖c‖ < 1`. -/
theorem eq_of_perturbedSesqSaddleForm_subspace_eq
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {c : Q →L[𝕜] V →L⋆[𝕜] 𝕜}
    {V_h : Submodule 𝕜 V} {Q_h : Submodule 𝕜 Q} {C_J : ℝ}
    (hinf : (sesqRestrict (saddleSubmodule V_h Q_h)
      (sesqSaddleForm a b)).SatisfiesSesqInfSupWith C_J⁻¹)
    (hc : C_J * ‖c‖ < 1) {up₁ up₂ : WithLp 2 (V × Q)}
    (h₁ : up₁ ∈ saddleSubmodule V_h Q_h) (h₂ : up₂ ∈ saddleSubmodule V_h Q_h)
    (heq : ∀ vq_h ∈ saddleSubmodule V_h Q_h,
      perturbedSesqSaddleForm a b c up₁ vq_h = perturbedSesqSaddleForm a b c up₂ vq_h) :
    up₁ = up₂ := by
  let W := saddleSubmodule V_h Q_h
  let u₁ : W := ⟨up₁, h₁⟩
  let u₂ : W := ⟨up₂, h₂⟩
  have hfg : sesqRestrict W (perturbedSesqSaddleForm a b c) u₁ =
      sesqRestrict W (perturbedSesqSaddleForm a b c) u₂ := by ext vq; exact heq vq.1 vq.2
  exact congrArg Subtype.val
    ((sesqRestrict_perturbedSesqSaddleForm_satisfiesSesqInfSupWith W hinf hc).injective hfg)

end PerturbedUniqueness

section DiscreteClosedSubspaces

variable {𝕜 V Q : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup Q] [InnerProductSpace 𝕜 Q]

/-- **Discrete Combined Saddle-Point Inf--Sup on Closed Subspaces `V_h × Q_h`.** If `V_h ≤ V` and
`Q_h ≤ Q` are complete subspaces with `D(V_h) ⊆ Q_h` and discrete LBB constant `γ_h > 0`, then
`sesqRestrict (saddleSubmodule V_h Q_h) (sesqSaddleForm a b)` satisfies
`SatisfiesSesqInfSupWith (sesqSaddleTestConst D α η M_a γ_h)⁻¹`. -/
theorem sesqRestrict_sesqSaddleForm_satisfiesSesqInfSupWith
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} (D : V →L[𝕜] Q)
    (V_h : Submodule 𝕜 V) [CompleteSpace V_h] (Q_h : Submodule 𝕜 Q) [CompleteSpace Q_h]
    {α η M_a γ_h : ℝ} (hbD : ∀ (u : V) (q : Q), b u q = ⟪q, D u⟫_𝕜)
    (hDV : ∀ u_h ∈ V_h, D u_h ∈ Q_h)
    (hα : 0 < α) (hη : 0 < η) (hMa : 0 < M_a) (ha_norm : ‖a‖ ≤ M_a)
    (ha_dev : ∀ u : V, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + η * ‖D u‖ ^ 2)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).SatisfiesSesqLBB γ_h) :
    (sesqRestrict (saddleSubmodule V_h Q_h) (sesqSaddleForm a b)).SatisfiesSesqInfSupWith
      (sesqSaddleTestConst D α η M_a γ_h)⁻¹ := by
  have hγh : 0 < γ_h := hb_h.pos
  let D_h : V_h →L[𝕜] Q_h := (D.comp V_h.subtypeL).codRestrict Q_h fun u_h ↦ hDV u_h.1 u_h.2
  have hDh_norm : ‖D_h‖ ≤ ‖D‖ := opNorm_le_bound _ (norm_nonneg D) fun u_h ↦ D.le_opNorm u_h.1
  let a_h : V_h →L[𝕜] V_h →L⋆[𝕜] 𝕜 := sesqRestrict V_h a
  let b_h : V_h →L[𝕜] Q_h →L⋆[𝕜] 𝕜 := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  have hbD_h (u_h : V_h) (q_h : Q_h) : b_h u_h q_h = ⟪q_h, D_h u_h⟫_𝕜 := hbD u_h.1 q_h.1
  have ha_h_norm : ‖a_h‖ ≤ M_a := (norm_sesqRestrict_le V_h a).trans ha_norm
  have ha_h_dev (u_h : V_h) : α * ‖u_h‖ ^ 2 ≤ RCLike.re (a_h u_h u_h) + η * ‖D_h u_h‖ ^ 2 :=
    ha_dev u_h.1
  have hconst_pos := sesqSaddleTestConst_pos D hα hη hMa hγh
  have hconst_le : sesqSaddleTestConst D_h α η M_a γ_h ≤ sesqSaddleTestConst D α η M_a γ_h := by
    rw [sesqSaddleTestConst_def, sesqSaddleTestConst_def]
    set δ : ℝ := α * γ_h ^ 2 / M_a ^ 2
    have hδ : 0 < δ := by positivity
    exact div_le_div_of_nonneg_right (by nlinarith [hDh_norm])
      (lt_min (half_pos hα) (half_pos hδ)).le
  refine satisfiesSesqInfSupWith_of_re_test_pair hconst_pos fun up_sub ↦ ?_
  let e := saddleSubmoduleEquiv V_h Q_h
  obtain ⟨vq_pair, hvq_norm, hvq_re⟩ := exists_sesqSaddleForm_test_pair_with_const
    D_h hbD_h hα hη hMa ha_h_norm ha_h_dev hb_h (e.symm up_sub)
  refine ⟨e vq_pair, (e.norm_map vq_pair).trans_le (hvq_norm.trans_eq (e.symm.norm_map up_sub)), ?_⟩
  have hform : sesqRestrict (saddleSubmodule V_h Q_h) (sesqSaddleForm a b) up_sub (e vq_pair) =
      sesqSaddleForm a_h b_h (e.symm up_sub) vq_pair := rfl
  have hre_nn : 0 ≤ RCLike.re (sesqSaddleForm a_h b_h (e.symm up_sub) vq_pair) :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hvq_re)
      (sesqSaddleTestConst_pos D_h hα hη hMa hγh)
  rw [← e.symm.norm_map up_sub, hform]
  exact hvq_re.trans (mul_le_mul_of_nonneg_right hconst_le hre_nn)

/-- **Perturbed Saddle-Point Céa Error Bound on Closed Subspaces `V_h × Q_h`** directly from
`D(V_h) ⊆ Q_h`, discrete LBB stability, and `sesqSaddleTestConst D α η M_a γ_h * ‖c‖ < 1`. -/
theorem perturbedSesqSaddleForm_cea_bound_of_lbb
    {a : V →L[𝕜] V →L⋆[𝕜] 𝕜} {b : V →L[𝕜] Q →L⋆[𝕜] 𝕜} {c : Q →L[𝕜] V →L⋆[𝕜] 𝕜}
    (D : V →L[𝕜] Q) (V_h : Submodule 𝕜 V) [CompleteSpace V_h]
    (Q_h : Submodule 𝕜 Q) [CompleteSpace Q_h]
    {α η M_a γ_h : ℝ} (hbD : ∀ (u : V) (q : Q), b u q = ⟪q, D u⟫_𝕜)
    (hDV : ∀ u_h ∈ V_h, D u_h ∈ Q_h)
    (hα : 0 < α) (hη : 0 < η) (hMa : 0 < M_a) (ha_norm : ‖a‖ ≤ M_a)
    (ha_dev : ∀ u : V, α * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + η * ‖D u‖ ^ 2)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).SatisfiesSesqLBB γ_h)
    (hc : sesqSaddleTestConst D α η M_a γ_h * ‖c‖ < 1)
    {up up_h : WithLp 2 (V × Q)} (hup_h : up_h ∈ saddleSubmodule V_h Q_h)
    (hgal : ∀ vq_h ∈ saddleSubmodule V_h Q_h, perturbedSesqSaddleForm a b c (up - up_h) vq_h = 0)
    {wq_h : WithLp 2 (V × Q)} (hwq_h : wq_h ∈ saddleSubmodule V_h Q_h) :
    ‖up - up_h‖ ≤
      (1 + ‖perturbedSesqSaddleForm a b c‖ /
        ((sesqSaddleTestConst D α η M_a γ_h)⁻¹ - ‖c‖)) * ‖up - wq_h‖ :=
  perturbedSesqSaddleForm_cea_bound
    (sesqRestrict_sesqSaddleForm_satisfiesSesqInfSupWith
      D V_h Q_h hbD hDV hα hη hMa ha_norm ha_dev hb_h)
    hc hup_h hgal hwq_h

end DiscreteClosedSubspaces

end PerturbedSaddleFormAndCea

/-! ### 4. Nontrivial Complex Separation and Sharpness Witnesses -/

section ComplexWitnesses

private lemma norm_sq_fin2_complex (u : EuclideanSpace ℂ (Fin 2)) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_single_fin2_complex (i : Fin 2) (z : ℂ) :
    ‖(EuclideanSpace.single i z : EuclideanSpace ℂ (Fin 2))‖ = ‖z‖ := by
  have hsq : ‖(EuclideanSpace.single i z : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_fin2_complex]; fin_cases i <;> simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Non-Hermitian complex primal sesquilinear form `(u, v) ↦ (1 + I) * u 0 * star (v 0)` on
`EuclideanSpace ℂ (Fin 2)`, vanishing identically on `{u | u 0 = 0} = (ker b)ᗮ`. -/
def sesqBrezziPrimalWitness :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] ℂ :=
  (1 + Complex.I) • degenerateComplexSesqWitness

lemma sesqBrezziPrimalWitness_def :
    sesqBrezziPrimalWitness = (1 + Complex.I) • degenerateComplexSesqWitness := by rfl

@[simp, grind =]
lemma sesqBrezziPrimalWitness_apply (u v : EuclideanSpace ℂ (Fin 2)) :
    sesqBrezziPrimalWitness u v = (1 + Complex.I) * (u 0 * star (v 0)) := by
  simp [sesqBrezziPrimalWitness_def]

/-- Complex coupling sesquilinear form `(u, q) ↦ u 1 * star q = ⟪q, u 1⟫_ℂ` on
`EuclideanSpace ℂ (Fin 2) × ℂ`, with kernel `{u | u 1 = 0}`. -/
def sesqBrezziConstraintWitness :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ →L⋆[ℂ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
    (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap

lemma sesqBrezziConstraintWitness_def :
    sesqBrezziConstraintWitness =
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
        (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap := by rfl

@[simp, grind =]
lemma sesqBrezziConstraintWitness_apply (u : EuclideanSpace ℂ (Fin 2)) (q : ℂ) :
    sesqBrezziConstraintWitness u q = u 1 * star q := by
  simp [sesqBrezziConstraintWitness_def]

/-- **Active Non-Vacuity and Separation Witness on `EuclideanSpace ℂ (Fin 2) × ℂ`.**
`sesqBrezziPrimalWitness` vanishes on `(sesqBrezziConstraintWitness.ker)ᗮ` and is NOT globally
coercive, yet `(sesqBrezziPrimalWitness, sesqBrezziConstraintWitness)` satisfies all hypotheses and
conclusions of both `existsUnique_sesqSaddlePoint` and `exists_sesqSaddleForm_test_pair`. -/
theorem sesqBrezziWitness_hypotheses :
    let a := sesqBrezziPrimalWitness
    let b := sesqBrezziConstraintWitness
    let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)
    (∀ u ∈ b.kerᗮ, ∀ v, a u v = 0) ∧
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (a u u)) ∧
    (∀ v ∈ b.ker, 1 * ‖v‖ ^ 2 ≤ RCLike.re (a v v)) ∧
    (∀ u, 1 * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + 1 * ‖D u‖ ^ 2) ∧
    b.SatisfiesSesqLBB 1 ∧
    (∀ (f : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] ℂ) (g : ℂ →L⋆[ℂ] ℂ),
      ∃! up : EuclideanSpace ℂ (Fin 2) × ℂ,
        (∀ v, a up.1 v + starRingEnd ℂ (b v up.2) = f v) ∧ (∀ q, b up.1 q = g q)) ∧
    (∃ C_J : ℝ, 0 < C_J ∧ ∀ up : WithLp 2 (EuclideanSpace ℂ (Fin 2) × ℂ),
      ∃ vq : WithLp 2 (EuclideanSpace ℂ (Fin 2) × ℂ),
        ‖vq‖ ≤ ‖up‖ ∧ ‖up‖ ^ 2 ≤ C_J * RCLike.re (sesqSaddleForm a b up vq)) := by
  intro a b D
  have hbD (u : EuclideanSpace ℂ (Fin 2)) (q : ℂ) : b u q = ⟪q, D u⟫_ℂ := by
    simp [b, D, RCLike.inner_apply]
  have ha_re (u : EuclideanSpace ℂ (Fin 2)) : RCLike.re (a u u) = ‖u 0‖ ^ 2 := by
    have h0 : u 0 * star (u 0) = ((‖u 0‖ : ℂ) ^ 2) := by
      simpa [mul_comm] using (RCLike.conj_mul (u 0))
    change RCLike.re (sesqBrezziPrimalWitness u u) = ‖u 0‖ ^ 2
    rw [sesqBrezziPrimalWitness_apply, h0]; simp [← Complex.ofReal_pow]
  have hvanish : ∀ u ∈ b.kerᗮ, ∀ v, a u v = 0 := fun u hu v ↦ by
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_ker : e₀ ∈ b.ker := by rw [LinearMap.mem_ker]; ext q; simp [b, e₀]
    have h0 : ⟪e₀, u⟫_ℂ = 0 := (Submodule.mem_orthogonal b.ker u).mp hu e₀ he₀_ker
    have hu0 : u 0 = 0 := by
      simpa [e₀, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two] using h0
    simp [a, hu0]
  have hnot_coer : ¬ ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (a u u) := by
    rintro ⟨c, hc, hle⟩
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have h1 := hle e₁
    rw [norm_single_fin2_complex, norm_one, ha_re] at h1; simp [e₁] at h1; linarith
  have ha_ker : ∀ v ∈ b.ker, 1 * ‖v‖ ^ 2 ≤ RCLike.re (a v v) := fun v hv ↦ by
    have hv1 : v 1 = 0 := by have hk : b v = 0 := hv; simpa [b] using congr($hk 1)
    rw [one_mul, norm_sq_fin2_complex, ha_re, hv1, norm_zero]; linarith
  have ha_dev : ∀ u, 1 * ‖u‖ ^ 2 ≤ RCLike.re (a u u) + 1 * ‖D u‖ ^ 2 := fun u ↦ by
    rw [one_mul, one_mul, norm_sq_fin2_complex, ha_re]; rfl
  have hb_lbb : b.SatisfiesSesqLBB 1 :=
    satisfiesSesqLBB_of_exists_rightInverse zero_lt_one hbD fun q ↦
      ⟨EuclideanSpace.single 1 q, by simp [D], by rw [one_mul, norm_single_fin2_complex]⟩
  have ha_norm : ‖a‖ ≤ 2 := by
    refine opNorm_le_bound _ (by norm_num) fun u ↦
      opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg u)) fun v ↦ ?_
    have h1I : ‖(1 + Complex.I : ℂ)‖ ≤ 2 :=
      (norm_add_le (1 : ℂ) Complex.I).trans (by simp [Complex.norm_I]; norm_num)
    rw [sesqBrezziPrimalWitness_apply, norm_mul, norm_mul, norm_star]
    exact (mul_le_mul h1I
      (mul_le_mul (PiLp.norm_apply_le u 0) (PiLp.norm_apply_le v 0) (norm_nonneg _) (norm_nonneg _))
      (by positivity) (by norm_num)).trans_eq (mul_assoc _ _ _).symm
  exact ⟨hvanish, hnot_coer, ha_ker, ha_dev, hb_lbb,
    existsUnique_sesqSaddlePoint zero_lt_one ha_ker hb_lbb,
    exists_sesqSaddleForm_test_pair D hbD zero_lt_one zero_lt_one (by norm_num) ha_norm
      ha_dev hb_lbb⟩

/-- **Zero-Coupling Sharpness Witness on `EuclideanSpace ℂ (Fin 2) × ℂ`.** When `b = 0`, the
sesquilinear LBB condition fails for every `β : ℝ`, the homogeneous saddle-point system for
`sesqBrezziPrimalWitness` has nonzero solutions (violating uniqueness), and the combined form
`sesqSaddleForm sesqBrezziPrimalWitness 0` fails `SatisfiesSesqInfSupWith γ` for every `γ : ℝ`. -/
theorem sesqBrezziZeroCoupling_sharpness :
    let a := sesqBrezziPrimalWitness
    let b₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ →L⋆[ℂ] ℂ := 0
    (∀ β : ℝ, ¬ b₀.SatisfiesSesqLBB β) ∧
    (∃ up : EuclideanSpace ℂ (Fin 2) × ℂ, up ≠ 0 ∧
      (∀ v, a up.1 v + starRingEnd ℂ (b₀ v up.2) = 0) ∧ (∀ q, b₀ up.1 q = 0)) ∧
    (∀ γ : ℝ, ¬ (sesqSaddleForm a b₀).SatisfiesSesqInfSupWith γ) := by
  intro a b₀
  refine ⟨fun β ⟨hβ, hle⟩ ↦ ?_, ?_, fun γ ⟨hγ, hle⟩ ↦ ?_⟩
  · have h0 := hle (1 : ℂ)
    have hb0 : b₀.bConjFlip (1 : ℂ) = 0 := by ext v; simp [b₀]
    rw [norm_one, mul_one, hb0, norm_zero] at h0; linarith
  · let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    refine ⟨(e₁, (1 : ℂ)), fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg Prod.snd h),
      fun v ↦ by simp [a, b₀, e₁], fun q ↦ by simp [b₀]⟩
  · let up : WithLp 2 (EuclideanSpace ℂ (Fin 2) × ℂ) := WithLp.toLp 2 (0, (1 : ℂ))
    have hup_norm : ‖up‖ = 1 := by
      rw [WithLp.norm_toLp_snd 2 (EuclideanSpace ℂ (Fin 2)) ℂ (1 : ℂ), norm_one]
    have hBup : sesqSaddleForm a b₀ up = 0 := by ext vq; simp [a, b₀, up]
    have h0 := hle up
    rw [hup_norm, mul_one, hBup, norm_zero] at h0; linarith

end ComplexWitnesses

end ContinuousLinearMap

end
