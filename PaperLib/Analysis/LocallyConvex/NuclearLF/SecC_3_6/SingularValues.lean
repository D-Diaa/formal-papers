/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.Schatten
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.Schmidt
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Compact Operator Ideal, Gram Singular Values, Schatten Scale Maps, and `ℓ²` Witnesses

This module develops structural complements for compact and Schatten–von Neumann operators on
Hilbert spaces over $\mathbb{R}$ or $\mathbb{C}$:

1. **Compact operator submodule and ideal properties:**
   `ContinuousLinearMap.compactOperatorsSubmodule` packages `{T : E →L[𝕜] F | IsCompactOperator T}`
   as a `Submodule 𝕜 (E →L[𝕜] F)`, proved to be norm-closed for complete codomains, stable under
   left and right composition with bounded operators, and containing every finite-exponent Schatten
   ideal (`TauCeti.OperatorIdealFamily.finiteSubmodule_schatten_le_compactOperatorsSubmodule`).
2. **Schmidt coefficient uniqueness, exact Gram singular values, and the Schatten $2p$ square law:**
   any two pointwise Schmidt representations of the same operator share the same singular-value
   sequence (`ContinuousLinearMap.eq_of_two_tendsto_pointwise_rankOne`); for every bounded operator
   $T : E \to_L F$ between complete Hilbert spaces,
   $a_n(T^\dagger T) = a_n(T T^\dagger) = a_n(T)^2$
   (`ContinuousLinearMap.singularValue_adjoint_comp_self`,
   `ContinuousLinearMap.singularValue_comp_self_adjoint`), yielding the general Schatten square law
   $\|T^\dagger T\|_{\mathcal{S}_p} = \|T T^\dagger\|_{\mathcal{S}_p} = \|T\|_{\mathcal{S}_{2p}}^2$
   and corresponding ideal-membership equivalences.
3. **Schatten scale inclusion, Schatten–Hölder bilinear composition, and Hilbert–Schmidt
   Pythagorean decompositions:** the contractive linear inclusion
   `TauCeti.OperatorIdealFamily.schattenInclusionCLM` for $1 \le p \le q$, the contractive bilinear
   composition map `TauCeti.OperatorIdealFamily.schattenCompCLM` for $1/r = 1/p + 1/q$, and
   unconditional Pythagorean decompositions of Hilbert–Schmidt energy and squared Hilbert–Schmidt
   norm along pairwise orthogonal star projections summing strongly to the identity.
4. **Concrete infinite-dimensional witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$:** non-vacuity of
   $\mathcal{S}_1 \cap \mathcal{S}_2$, strict inclusions
   $\mathcal{S}_1 \subsetneq \mathcal{S}_2 \subsetneq \mathcal{K}$, and sharpness of the adjoint
   strong-convergence hypothesis for right multiplication in $\mathcal{S}_p$ via unilateral left
   shifts (`TauCeti.OperatorIdealFamily.exists_strongly_null_right_not_tendsto_schatten`).

## Main declarations

- `ContinuousLinearMap.compactOperatorsSubmodule`,
  `ContinuousLinearMap.compactOperatorsSubmodule_def`,
  `ContinuousLinearMap.mem_compactOperatorsSubmodule_iff`,
  `ContinuousLinearMap.isClosed_compactOperatorsSubmodule`,
  `ContinuousLinearMap.comp_left_mem_compactOperatorsSubmodule`,
  `ContinuousLinearMap.comp_right_mem_compactOperatorsSubmodule`,
  `TauCeti.OperatorIdealFamily.finiteSubmodule_schatten_le_compactOperatorsSubmodule`
- `ContinuousLinearMap.eq_of_two_tendsto_pointwise_rankOne`,
  `ContinuousLinearMap.singularValue_adjoint_comp_self`,
  `ContinuousLinearMap.singularValue_comp_self_adjoint`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_adjoint_comp_self`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_comp_self_adjoint`,
  `TauCeti.OperatorIdealFamily.adjoint_comp_self_mem_schatten_iff`,
  `TauCeti.OperatorIdealFamily.comp_self_adjoint_mem_schatten_iff`
- `TauCeti.OperatorIdealFamily.schattenInclusionCLM`,
  `TauCeti.OperatorIdealFamily.schattenCompCLM`,
  `ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_comp_left_of_isStarProjection`,
  `ContinuousLinearMap.hasSum_hilbertSchmidtNorm_sq_comp_left_of_isStarProjection`,
  `ContinuousLinearMap.hasSum_hilbertSchmidtNorm_sq_comp_right_of_isStarProjection`
- `TauCeti.OperatorIdealFamily.exists_mem_schatten_one_and_two_on_l2`,
  `TauCeti.OperatorIdealFamily.exists_mem_schatten_two_notMem_one_on_l2`,
  `TauCeti.OperatorIdealFamily.exists_compact_notMem_schatten_two_on_l2`,
  `TauCeti.OperatorIdealFamily.exists_strongly_null_right_not_tendsto_schatten`
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProduct InnerProductSpace lp

/-! ### Closed subspace and two-sided ideal structure of compact operators -/

namespace ContinuousLinearMap

section CompactSubmodule

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The `𝕜`-submodule of compact bounded linear operators `E →L[𝕜] F`. -/
def compactOperatorsSubmodule : Submodule 𝕜 (E →L[𝕜] F) :=
  compactOperator (RingHom.id 𝕜) E F

/-- Definitional characterization of `compactOperatorsSubmodule`. -/
theorem compactOperatorsSubmodule_def :
    compactOperatorsSubmodule 𝕜 E F = compactOperator (RingHom.id 𝕜) E F := (rfl)

variable {𝕜 E F}

/-- Membership in `compactOperatorsSubmodule 𝕜 E F` is equivalent to `IsCompactOperator T`. -/
@[simp, grind =]
theorem mem_compactOperatorsSubmodule_iff {T : E →L[𝕜] F} :
    T ∈ compactOperatorsSubmodule 𝕜 E F ↔ IsCompactOperator T := Iff.rfl

/-- For a complete codomain `F`, the compact operators form a closed subspace of `E →L[𝕜] F`. -/
theorem isClosed_compactOperatorsSubmodule [CompleteSpace F] :
    IsClosed (compactOperatorsSubmodule 𝕜 E F : Set (E →L[𝕜] F)) :=
  isClosed_setOfPred_isCompactOperator (σ₁₂ := RingHom.id 𝕜) (M₁ := E) (M₂ := F)

/-- Left composition with a bounded operator preserves `compactOperatorsSubmodule`. -/
theorem comp_left_mem_compactOperatorsSubmodule {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] (L : F →L[𝕜] G) {T : E →L[𝕜] F}
    (hT : T ∈ compactOperatorsSubmodule 𝕜 E F) :
    L ∘L T ∈ compactOperatorsSubmodule 𝕜 E G :=
  hT.clm_comp L

/-- Right composition with a bounded operator preserves `compactOperatorsSubmodule`. -/
theorem comp_right_mem_compactOperatorsSubmodule {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace 𝕜 D] {T : E →L[𝕜] F}
    (hT : T ∈ compactOperatorsSubmodule 𝕜 E F) (R : D →L[𝕜] E) :
    T ∘L R ∈ compactOperatorsSubmodule 𝕜 D F :=
  hT.comp_clm R

end CompactSubmodule

/-! ### Schmidt coefficient uniqueness and exact Gram singular values -/

section SchmidtUniqueness

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Uniqueness of Schmidt singular-value sequences.** Any two pointwise Schmidt series
converging to the same bounded operator `T : E →L[𝕜] F` have identical antitone nonnegative
weight sequences. -/
theorem eq_of_two_tendsto_pointwise_rankOne {T : E →L[𝕜] F}
    {s₁ s₂ : ℕ → ℝ} {e₁ e₂ : ℕ → E} {f₁ f₂ : ℕ → F}
    (hs₁_anti : Antitone s₁) (hs₁_nonneg : ∀ k, 0 ≤ s₁ k)
    (he₁_orth : Pairwise fun i j ↦ ⟪e₁ i, e₁ j⟫_𝕜 = 0) (he₁_norm : ∀ k, ‖e₁ k‖ ≤ 1)
    (he₁_unit : ∀ k, 0 < s₁ k → ‖e₁ k‖ = 1)
    (hf₁_orth : Pairwise fun i j ↦ ⟪f₁ i, f₁ j⟫_𝕜 = 0) (hf₁_norm : ∀ k, ‖f₁ k‖ ≤ 1)
    (hf₁_unit : ∀ k, 0 < s₁ k → ‖f₁ k‖ = 1)
    (hpoint₁ : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s₁ k : 𝕜) • rankOne 𝕜 (f₁ k) (e₁ k)) x) atTop (𝓝 (T x)))
    (hs₂_anti : Antitone s₂) (hs₂_nonneg : ∀ k, 0 ≤ s₂ k)
    (he₂_orth : Pairwise fun i j ↦ ⟪e₂ i, e₂ j⟫_𝕜 = 0) (he₂_norm : ∀ k, ‖e₂ k‖ ≤ 1)
    (he₂_unit : ∀ k, 0 < s₂ k → ‖e₂ k‖ = 1)
    (hf₂_orth : Pairwise fun i j ↦ ⟪f₂ i, f₂ j⟫_𝕜 = 0) (hf₂_norm : ∀ k, ‖f₂ k‖ ≤ 1)
    (hf₂_unit : ∀ k, 0 < s₂ k → ‖f₂ k‖ = 1)
    (hpoint₂ : ∀ x : E, Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, ((s₂ k : 𝕜) • rankOne 𝕜 (f₂ k) (e₂ k)) x) atTop (𝓝 (T x))) :
    s₁ = s₂ := by
  funext n
  have h₁ := singularValue_eq_of_tendsto_pointwise_rankOne hs₁_anti hs₁_nonneg he₁_orth he₁_norm
    he₁_unit hf₁_orth hf₁_norm hf₁_unit hpoint₁ n
  have h₂ := singularValue_eq_of_tendsto_pointwise_rankOne hs₂_anti hs₂_nonneg he₂_orth he₂_norm
    he₂_unit hf₂_orth hf₂_norm hf₂_unit hpoint₂ n
  exact h₁.symm.trans h₂

end SchmidtUniqueness

section GramSingularValues

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem sq_singularValue_le_adjoint_comp_self (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n ^ 2 ≤ (ContinuousLinearMap.adjoint T ∘L T).singularValue n := by
  rw [← NNReal.coe_le_coe, NNReal.coe_pow]
  refine le_of_forall_lt_imp_le_of_dense fun u hu ↦ ?_
  rcases le_or_gt u 0 with hu0 | hu_pos
  · exact hu0.trans (NNReal.coe_nonneg _)
  let r : ℝ := Real.sqrt u
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
  have hr_sq : r ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hr_lt : r < (T.singularValue n : ℝ) := by
    have hsq : r ^ 2 < (T.singularValue n : ℝ) ^ 2 := by simpa only [hr_sq] using hu
    nlinarith [hr_pos, (T.singularValue n).coe_nonneg]
  obtain ⟨s, hrs, v, hv, hvs⟩ :=
    (TauCeti.hasMinMaxLowerBound_iff.mp (TauCeti.HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜)
      (E := E) (F := F))) T n hr_pos.le hr_lt
  have hcoerc : ∀ x ∈ Submodule.span 𝕜 (Set.range v),
      r ^ 2 * ‖x‖ ≤ ‖(ContinuousLinearMap.adjoint T ∘L T) x‖ := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hrx : r * ‖x‖ ≤ ‖T x‖ :=
      (mul_le_mul_of_nonneg_right hrs.le (norm_nonneg x)).trans (hvs x hx)
    have hsq1 : r ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hr_pos.le (norm_nonneg x)) hrx 2
      simpa [mul_pow] using this
    have hsq2 : ‖T x‖ ^ 2 ≤ ‖x‖ * ‖(ContinuousLinearMap.adjoint T ∘L T) x‖ := by
      calc
        ‖T x‖ ^ 2 = RCLike.re ⟪x, (ContinuousLinearMap.adjoint T ∘L T) x⟫_𝕜 := by
          rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), comp_apply, adjoint_inner_right]
        _ ≤ ‖⟪x, (ContinuousLinearMap.adjoint T ∘L T) x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖(ContinuousLinearMap.adjoint T ∘L T) x‖ := norm_inner_le_norm _ _
    have hmul : r ^ 2 * ‖x‖ * ‖x‖ ≤ ‖(ContinuousLinearMap.adjoint T ∘L T) x‖ * ‖x‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hx_pos
  rw [← hr_sq]
  exact (ContinuousLinearMap.adjoint T ∘L T).le_singularValue_of_linearIndependent hv hcoerc

section CFCGram

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

private theorem adjoint_comp_self_singularValue_le_sq (T : E →L[𝕜] F) (n : ℕ) :
    (ContinuousLinearMap.adjoint T ∘L T).singularValue n ≤ T.singularValue n ^ 2 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_pow]
  refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
  have hu_pos : 0 < u := lt_of_le_of_lt (sq_nonneg _) hu
  let c : ℝ := Real.sqrt u
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hu_pos
  have hc_sq : c ^ 2 = u := Real.sq_sqrt hu_pos.le
  set A : E →L[𝕜] E := T.modulus
  have hA_nonneg : 0 ≤ A := T.modulus_nonneg
  have hA_sa : IsSelfAdjoint A := T.isSelfAdjoint_modulus
  have hAc : (A.singularValue n : ℝ) < c := by
    rw [T.singularValue_modulus n]
    have hsq : (T.singularValue n : ℝ) ^ 2 < c ^ 2 := by simpa only [hc_sq] using hu
    nlinarith [(T.singularValue n).coe_nonneg, hc_pos]
  let g : ℝ → ℝ := fun t ↦ max (t - c) 0
  let h : ℝ → ℝ := fun t ↦ min t c
  have hg_cont : Continuous g := (continuous_id.sub continuous_const).max continuous_const
  have hh_cont : Continuous h := continuous_id.min continuous_const
  set G : E →L[𝕜] E := cfc g A
  set H : E →L[𝕜] E := cfc h A
  have hG_sa : IsSelfAdjoint G := (cfc_nonneg (a := A) fun _ _ ↦ le_max_right _ _).isSelfAdjoint
  have hH_nonneg : 0 ≤ H :=
    cfc_nonneg fun t ht ↦ le_min (spectrum_nonneg_of_nonneg hA_nonneg ht) hc_pos.le
  have hH_le_c : H ≤ (c : ℝ) • (1 : E →L[𝕜] E) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const c A hA_sa]
    exact (cfc_le_iff h (fun _ ↦ c) A hh_cont.continuousOn continuous_const.continuousOn hA_sa).mpr
      fun t _ ↦ min_le_right t c
  have hrsmul (r : ℝ) (B : E →L[𝕜] E) (y : E) :
      (r • B) y = (r : 𝕜) • B y := by
    rw [← smul_one_smul 𝕜 r B, smul_apply, Algebra.smul_def, mul_one, RCLike.algebraMap_eq_ofReal]
  have hH_norm : ‖H‖ ≤ c := by
    refine opNorm_le_of_re_inner_le hc_pos.le fun x y hx hy ↦ ?_
    have hH_pos : H.IsPositive := nonneg_iff_isPositive.mp hH_nonneg
    have hdiff_pos : ((c : ℝ) • (1 : E →L[𝕜] E) - H).IsPositive :=
      nonneg_iff_isPositive.mp (sub_nonneg.mpr hH_le_c)
    have hquad (z : E) : RCLike.re ⟪H z, z⟫_𝕜 ≤ c * ‖z‖ ^ 2 := by
      have hz := hdiff_pos.re_inner_nonneg_left z
      rw [sub_apply, hrsmul, inner_sub_left, map_sub, sub_nonneg, inner_smul_left,
        RCLike.conj_ofReal, RCLike.re_ofReal_mul] at hz
      simpa [inner_self_eq_norm_sq] using hz
    have hH_re_nonneg (z : E) : 0 ≤ RCLike.re ⟪H z, z⟫_𝕜 := hH_pos.re_inner_nonneg_left z
    have hsymm : RCLike.re ⟪H x, y⟫_𝕜 = RCLike.re ⟪H y, x⟫_𝕜 := by
      rw [← adjoint_inner_right H x y, hH_pos.isSelfAdjoint.adjoint_eq, inner_re_symm]
    have hpol : 4 * RCLike.re ⟪H x, y⟫_𝕜 =
        RCLike.re ⟪H (x + y), x + y⟫_𝕜 - RCLike.re ⟪H (x - y), x - y⟫_𝕜 := by
      have hadd : RCLike.re ⟪H (x + y), x + y⟫_𝕜 =
          RCLike.re ⟪H x, x⟫_𝕜 + RCLike.re ⟪H x, y⟫_𝕜 +
          RCLike.re ⟪H y, x⟫_𝕜 + RCLike.re ⟪H y, y⟫_𝕜 := by
        simp only [map_add, inner_add_left, inner_add_right]
        ring
      have hsub : RCLike.re ⟪H (x - y), x - y⟫_𝕜 =
          RCLike.re ⟪H x, x⟫_𝕜 - RCLike.re ⟪H x, y⟫_𝕜 -
          RCLike.re ⟪H y, x⟫_𝕜 + RCLike.re ⟪H y, y⟫_𝕜 := by
        simp only [map_sub, inner_sub_left, inner_sub_right]
        ring
      linarith
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have := parallelogram_law_with_norm (𝕜 := 𝕜) x y
      linarith
    have hxy_le : ‖x + y‖ ^ 2 ≤ 4 := by
      have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      have h2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      nlinarith [sq_nonneg ‖x - y‖]
    have h4 : 4 * RCLike.re ⟪H x, y⟫_𝕜 ≤ 4 * c := by
      have := hquad (x + y)
      have := hH_re_nonneg (x - y)
      nlinarith
    linarith
  have hcomp_id : A ∘L A - (G + (2 * c : ℝ) • (1 : E →L[𝕜] E)) ∘L G = H ∘L H := by
    have hA_eq : A = cfc (fun t : ℝ ↦ t) A := (cfc_id' ℝ A hA_sa).symm
    have hAA : A ∘L A = cfc (fun t : ℝ ↦ t ^ 2) A := by
      change A * A = _
      conv_lhs => rw [hA_eq]
      rw [← cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) A continuous_id.continuousOn
        continuous_id.continuousOn]
      exact cfc_congr fun t _ ↦ (sq t).symm
    have hHH : H ∘L H = cfc (fun t : ℝ ↦ h t ^ 2) A := by
      change H * H = _
      rw [← cfc_mul h h A hh_cont.continuousOn hh_cont.continuousOn]
      exact cfc_congr fun t _ ↦ (sq (h t)).symm
    have hG2c : G + (2 * c : ℝ) • (1 : E →L[𝕜] E) = cfc (fun t : ℝ ↦ g t + 2 * c) A := by
      rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const (2 * c) A hA_sa,
        ← cfc_add (f := g) (g := fun _ : ℝ ↦ 2 * c) (a := A)
          hg_cont.continuousOn continuous_const.continuousOn]
    have hGG : (G + (2 * c : ℝ) • (1 : E →L[𝕜] E)) ∘L G =
        cfc (fun t : ℝ ↦ (g t + 2 * c) * g t) A := by
      change (G + (2 * c : ℝ) • (1 : E →L[𝕜] E)) * G = _
      rw [hG2c, ← cfc_mul (fun t : ℝ ↦ g t + 2 * c) g A
        (hg_cont.add continuous_const).continuousOn hg_cont.continuousOn]
    rw [hAA, hGG, hHH,
      ← cfc_sub (f := fun t : ℝ ↦ t ^ 2) (g := fun t : ℝ ↦ (g t + 2 * c) * g t) (a := A)
        (continuous_pow 2).continuousOn
        ((hg_cont.add continuous_const).mul hg_cont).continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    dsimp only [g, h]
    rcases le_or_gt t c with htc | hct
    · rw [max_eq_right (sub_nonpos.mpr htc), min_eq_left htc]; ring
    · rw [max_eq_left (sub_nonneg.mpr hct.le), min_eq_right hct.le]; ring
  have hG_rank : G.rank ≤ n := by
    have hle_op : cfc (fun t : ℝ ↦ c * g t ^ 2) A ≤ cfc (fun t : ℝ ↦ t * g t ^ 2) A := by
      refine (cfc_le_iff (fun t : ℝ ↦ c * g t ^ 2) (fun t : ℝ ↦ t * g t ^ 2) A
        (continuous_const.mul (hg_cont.pow 2)).continuousOn
        (continuous_id.mul (hg_cont.pow 2)).continuousOn hA_sa).mpr fun t _ ↦ ?_
      dsimp only [g]
      rcases le_or_gt t c with htc | hct
      · rw [max_eq_right (sub_nonpos.mpr htc)]; simp
      · rw [max_eq_left (sub_nonneg.mpr hct.le)]
        exact mul_le_mul_of_nonneg_right hct.le (sq_nonneg _)
    have hG_sq : cfc (fun t : ℝ ↦ c * g t ^ 2) A = (c : ℝ) • (G ∘L G) := by
      change _ = (c : ℝ) • (G * G)
      rw [← cfc_mul g g A hg_cont.continuousOn hg_cont.continuousOn,
        ← cfc_const_mul c (fun t : ℝ ↦ g t * g t) A (hg_cont.mul hg_cont).continuousOn]
      exact cfc_congr fun t _ ↦ by ring
    have hGAG : cfc (fun t : ℝ ↦ t * g t ^ 2) A = G ∘L A ∘L G := by
      change _ = G * (A * G)
      have hA_eq : A = cfc (fun t : ℝ ↦ t) A := (cfc_id' ℝ A hA_sa).symm
      have hAG : A * G = cfc (fun t : ℝ ↦ t * g t) A := by
        conv_lhs => rw [hA_eq]
        exact (cfc_mul (fun t : ℝ ↦ t) g A continuous_id.continuousOn hg_cont.continuousOn).symm
      rw [hAG, ← cfc_mul g (fun t : ℝ ↦ t * g t) A hg_cont.continuousOn
        (continuous_id.mul hg_cont).continuousOn]
      exact cfc_congr fun t _ ↦ by ring
    have hcoerc : ∀ y ∈ LinearMap.range (G : E →ₗ[𝕜] E), c * ‖y‖ ≤ ‖A y‖ := by
      rintro _ ⟨z, rfl⟩
      change c * ‖G z‖ ≤ ‖A (G z)‖
      rcases eq_or_ne (G z) 0 with h0 | hne
      · simp [h0]
      have hpos : 0 < ‖G z‖ := norm_pos_iff.mpr hne
      have hre := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle_op)).re_inner_nonneg_right z
      rw [sub_apply, inner_sub_right, map_sub, sub_nonneg, hG_sq, hGAG, hrsmul, inner_smul_right,
        RCLike.re_ofReal_mul] at hre
      have hGsymm (u v : E) : ⟪G u, v⟫_𝕜 = ⟪u, G v⟫_𝕜 :=
        isSelfAdjoint_iff_isSymmetric.mp hG_sa u v
      have hleft : RCLike.re ⟪z, (G ∘L G) z⟫_𝕜 = ‖G z‖ ^ 2 := by
        rw [comp_apply, ← hGsymm, inner_self_eq_norm_sq]
      have hright : RCLike.re ⟪z, (G ∘L A ∘L G) z⟫_𝕜 = RCLike.re ⟪G z, A (G z)⟫_𝕜 := by
        rw [comp_apply, comp_apply, ← hGsymm]
      rw [hleft, hright] at hre
      have hcs : RCLike.re ⟪G z, A (G z)⟫_𝕜 ≤ ‖G z‖ * ‖A (G z)‖ :=
        (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hmul : c * ‖G z‖ * ‖G z‖ ≤ ‖A (G z)‖ * ‖G z‖ := by nlinarith
      exact le_of_mul_le_mul_right hmul hpos
    by_contra hgt
    exact hAc.not_ge (A.le_singularValue_of_lt_rank (not_le.mp hgt) hcoerc)
  have hR_rank : ((G + (2 * c : ℝ) • (1 : E →L[𝕜] E)) ∘L G).rank ≤ n := by
    let L : E →L[𝕜] E := G + (2 * c : ℝ) • (1 : E →L[𝕜] E)
    exact (LinearMap.rank_comp_le_right (G : E →ₗ[𝕜] E) (L : E →ₗ[𝕜] E)).trans hG_rank
  have hsing : ((ContinuousLinearMap.adjoint T ∘L T).singularValue n : ℝ) ≤
      ‖A ∘L A - (G + (2 * c : ℝ) • (1 : E →L[𝕜] E)) ∘L G‖ := by
    rw [← T.modulus_comp_modulus]
    exact_mod_cast (A ∘L A).singularValue_le_nnnorm_sub hR_rank
  rw [hcomp_id] at hsing
  have hHH_norm : ‖H ∘L H‖ ≤ u := by
    rw [← hc_sq, sq]
    exact (opNorm_comp_le H H).trans (mul_le_mul hH_norm hH_norm (norm_nonneg H) hc_pos.le)
  exact hsing.trans hHH_norm

end CFCGram

/-- **Exact singular values of the Gram operator `T† ∘L T`.** For every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces and every `n : ℕ`,
`(T† ∘L T).singularValue n = T.singularValue n ^ 2`. -/
@[simp]
theorem singularValue_adjoint_comp_self (T : E →L[𝕜] F) (n : ℕ) :
    (ContinuousLinearMap.adjoint T ∘L T).singularValue n = T.singularValue n ^ 2 :=
  (adjoint_comp_self_singularValue_le_sq T n).antisymm (sq_singularValue_le_adjoint_comp_self T n)

/-- **Exact singular values of the co-Gram operator `T ∘L T†`.** For every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces and every `n : ℕ`,
`(T ∘L T†).singularValue n = T.singularValue n ^ 2`. -/
@[simp]
theorem singularValue_comp_self_adjoint (T : E →L[𝕜] F) (n : ℕ) :
    (T ∘L ContinuousLinearMap.adjoint T).singularValue n = T.singularValue n ^ 2 := by
  have h := singularValue_adjoint_comp_self (ContinuousLinearMap.adjoint T) n
  rwa [adjoint_adjoint, singularValue_adjoint] at h

end GramSingularValues

/-! ### Hilbert–Schmidt Pythagorean decompositions along orthogonal star projections -/

section HilbertSchmidtPythagoras

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem hasSum_norm_sq_of_isStarProjection_family {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {P : ι → H →L[𝕜] H}
    (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ y : H, HasSum (fun i ↦ P i y) y) (y : H) :
    HasSum (fun i ↦ ‖P i y‖ ^ 2) (‖y‖ ^ 2) := by
  have hv : Pairwise fun i j ↦ ⟪P i y, P j y⟫_𝕜 = 0 := by
    intro i j hij
    rw [← adjoint_inner_right (P i), (hP i).isSelfAdjoint.adjoint_eq, ← comp_apply, horth hij,
      zero_apply, inner_zero_right]
  exact TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hv (hsum y)

private theorem tsum_enorm_sq_of_isStarProjection_family {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {P : ι → H →L[𝕜] H}
    (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ y : H, HasSum (fun i ↦ P i y) y) (y : H) :
    ∑' i, ‖P i y‖ₑ ^ 2 = ‖y‖ₑ ^ 2 := by
  have h := hasSum_norm_sq_of_isStarProjection_family hP horth hsum y
  have htsum : ∑' i, ‖P i y‖ ^ 2 = ‖y‖ ^ 2 := h.tsum_eq
  calc
    ∑' i, ‖P i y‖ₑ ^ 2 = ∑' i, ENNReal.ofReal (‖P i y‖ ^ 2) := by
      refine tsum_congr fun i ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∑' i, ‖P i y‖ ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable).symm
    _ = ENNReal.ofReal (‖y‖ ^ 2) := by rw [htsum]
    _ = ‖y‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Pythagorean energy decomposition under left orthogonal projections.** If `P : ι → F →L[𝕜] F`
is a pairwise orthogonal family of star projections summing strongly to `id`, then for every
Hilbert basis `b` of `E` and every bounded `T : E →L[𝕜] F`,
`T.hilbertSchmidtEnergy b = ∑' i, (P i ∘L T).hilbertSchmidtEnergy b`. -/
theorem hilbertSchmidtEnergy_eq_tsum_comp_left_of_isStarProjection [CompleteSpace F]
    {P : ι → F →L[𝕜] F} (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ y : F, HasSum (fun i ↦ P i y) y)
    {β : Type*} (b : HilbertBasis β 𝕜 E) (T : E →L[𝕜] F) :
    T.hilbertSchmidtEnergy b = ∑' i, (P i ∘L T).hilbertSchmidtEnergy b :=
  (tsum_hilbertSchmidtEnergy_comp_left T b P
    (tsum_enorm_sq_of_isStarProjection_family hP horth hsum)).symm

/-- **Pythagorean Hilbert–Schmidt norm identity under left orthogonal projections.** If `T` is
Hilbert–Schmidt and `P : ι → F →L[𝕜] F` is a pairwise orthogonal family of star projections
summing strongly to `id`, then `∑_i ‖P i ∘L T‖_HS² = ‖T‖_HS²`. -/
theorem hasSum_hilbertSchmidtNorm_sq_comp_left_of_isStarProjection
    [CompleteSpace E] [CompleteSpace F]
    {P : ι → F →L[𝕜] F} (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise fun i j ↦ P i ∘L P j = 0)
    (hsum : ∀ y : F, HasSum (fun i ↦ P i y) y)
    {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) :
    HasSum (fun i ↦ (P i ∘L T).hilbertSchmidtNorm ^ 2) (T.hilbertSchmidtNorm ^ 2) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hfin : T.hilbertSchmidtEnergy b ≠ ∞ :=
    (isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T b).mp hT
  have heq : ∑' i, (P i ∘L T).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b :=
    (hilbertSchmidtEnergy_eq_tsum_comp_left_of_isStarProjection hP horth hsum b T).symm
  have hreal := ENNReal.hasSum_toReal (f := fun i ↦ (P i ∘L T).hilbertSchmidtEnergy b)
    (by rw [heq]; exact hfin)
  have hne_i (i : ι) : (P i ∘L T).hilbertSchmidtEnergy b ≠ ∞ := by
    intro htop
    have hle : (P i ∘L T).hilbertSchmidtEnergy b ≤ T.hilbertSchmidtEnergy b := by
      rw [← heq]
      exact _root_.le_tsum (fun j ↦ (P j ∘L T).hilbertSchmidtEnergy b) i
    exact hfin (top_unique (htop ▸ hle))
  rw [← ENNReal.tsum_toReal_eq hne_i, heq, ← T.sq_hilbertSchmidtNorm b] at hreal
  exact hreal.congr_fun fun i ↦ ((P i ∘L T).sq_hilbertSchmidtNorm b)

/-- **Pythagorean Hilbert–Schmidt norm identity under right orthogonal projections.** If `T` is
Hilbert–Schmidt and `Q : κ → E →L[𝕜] E` is a pairwise orthogonal family of star projections
summing strongly to `id`, then `∑_j ‖T ∘L Q j‖_HS² = ‖T‖_HS²`. -/
theorem hasSum_hilbertSchmidtNorm_sq_comp_right_of_isStarProjection
    [CompleteSpace E] [CompleteSpace F]
    {Q : κ → E →L[𝕜] E} (hQ : ∀ j, IsStarProjection (Q j))
    (horth : Pairwise fun i j ↦ Q i ∘L Q j = 0)
    (hsum : ∀ x : E, HasSum (fun j ↦ Q j x) x)
    {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) :
    HasSum (fun j ↦ (T ∘L Q j).hilbertSchmidtNorm ^ 2) (T.hilbertSchmidtNorm ^ 2) := by
  have hTadj : (ContinuousLinearMap.adjoint T).IsHilbertSchmidt := hT.adjoint
  have hleft := hasSum_hilbertSchmidtNorm_sq_comp_left_of_isStarProjection hQ horth hsum hTadj
  rw [hilbertSchmidtNorm_adjoint] at hleft
  refine hleft.congr_fun fun j ↦ ?_
  rw [← hilbertSchmidtNorm_adjoint (T ∘L Q j), adjoint_comp, (hQ j).isSelfAdjoint.adjoint_eq]

end HilbertSchmidtPythagoras

end ContinuousLinearMap

/-! ### General Schatten `2p` square law, scale inclusion CLM, and Schatten–Hölder bilinear CLM -/

namespace TauCeti

namespace OperatorIdealFamily

section CompactAndSquareLaw

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every finite-exponent Schatten ideal `S_p(E, F)` (`1 ≤ p`) is contained in the compact
operator submodule. -/
theorem finiteSubmodule_schatten_le_compactOperatorsSubmodule {p : ℝ} (hp : 1 ≤ p) :
    ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule ≤
      ContinuousLinearMap.compactOperatorsSubmodule 𝕜 E F :=
  fun _ hT ↦ isCompactOperator_of_mem_schatten hp hT

/-- **General Schatten `2p` square law (`T† ∘L T`).** For all `1 ≤ p` and every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces,
`‖T† ∘L T‖_{S_p} = ‖T‖_{S_{2p}}²` in `ℝ≥0∞`. -/
theorem gauge_schatten_adjoint_comp_self {p : ℝ} (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    (schatten.{u, v, v} 𝕜 p hp).gauge (ContinuousLinearMap.adjoint T ∘L T) =
      (schatten.{u, v, w} 𝕜 (2 * p) (by linarith)).gauge T ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  simp only [gauge_schatten, ContinuousLinearMap.singularValue_adjoint_comp_self]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show 1 / (2 * p) * ((2 : ℕ) : ℝ) = 1 / p by push_cast; field_simp [hp0.ne']]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_cast

/-- **General Schatten `2p` square law (`T ∘L T†`).** For all `1 ≤ p` and every bounded operator
`T : E →L[𝕜] F` between complete Hilbert spaces,
`‖T ∘L T†‖_{S_p} = ‖T‖_{S_{2p}}²` in `ℝ≥0∞`. -/
theorem gauge_schatten_comp_self_adjoint {p : ℝ} (hp : 1 ≤ p) (T : E →L[𝕜] F) :
    (schatten.{u, w, w} 𝕜 p hp).gauge (T ∘L ContinuousLinearMap.adjoint T) =
      (schatten.{u, v, w} 𝕜 (2 * p) (by linarith)).gauge T ^ 2 := by
  have h := gauge_schatten_adjoint_comp_self (E := F) (F := E) hp (ContinuousLinearMap.adjoint T)
  rw [ContinuousLinearMap.adjoint_adjoint, gauge_schatten_adjoint] at h
  exact h

/-- `T† ∘L T` belongs to the Schatten `p` ideal if and only if `T` belongs to `S_{2p}`. -/
theorem adjoint_comp_self_mem_schatten_iff {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F} :
    ContinuousLinearMap.adjoint T ∘L T ∈
        ((schatten.{u, v, v} 𝕜 p hp).operatorGauge E E).finiteSubmodule ↔
      T ∈ ((schatten.{u, v, w} 𝕜 (2 * p) (by linarith)).operatorGauge E F).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply, operatorGauge_apply, gauge_schatten_adjoint_comp_self hp T,
    lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, ENNReal.pow_eq_top_iff]
  simp

/-- `T ∘L T†` belongs to the Schatten `p` ideal if and only if `T` belongs to `S_{2p}`. -/
theorem comp_self_adjoint_mem_schatten_iff {p : ℝ} (hp : 1 ≤ p) {T : E →L[𝕜] F} :
    T ∘L ContinuousLinearMap.adjoint T ∈
        ((schatten.{u, w, w} 𝕜 p hp).operatorGauge F F).finiteSubmodule ↔
      T ∈ ((schatten.{u, v, w} 𝕜 (2 * p) (by linarith)).operatorGauge E F).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply, operatorGauge_apply, gauge_schatten_comp_self_adjoint hp T,
    lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, ENNReal.pow_eq_top_iff]
  simp

end CompactAndSquareLaw

section ScaleAndBilinearCLM

universe u v w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type z} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- **Contractive Schatten scale inclusion.** For `1 ≤ p ≤ q`, inclusion defines a contractive
bounded `𝕜`-linear map from the Schatten `p` Banach space into the Schatten `q` Banach space. -/
noncomputable def schattenInclusionCLM {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q) :
    ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier →L[𝕜]
      ((schatten.{u, v, w} 𝕜 q hq).operatorGauge E F).Carrier :=
  LinearMap.mkContinuous
    { toFun A := ⟨A.toContinuousLinearMap,
        finiteSubmodule_schatten_le_of_le E F hp hq hpq A.mem_finiteSubmodule⟩
      map_add' _ _ := OperatorGauge.Carrier.ext rfl
      map_smul' _ _ := OperatorGauge.Carrier.ext rfl }
    1 fun A ↦ by
      rw [one_mul, OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
        operatorGauge_apply, operatorGauge_apply]
      have hA_ne : (schatten.{u, v, w} 𝕜 p hp).gauge A.toContinuousLinearMap ≠ ∞ := by
        simpa only [operatorGauge_apply] using A.gauge_lt_top.ne
      exact ENNReal.toReal_mono hA_ne
        (gauge_schatten_le_of_le hp hq hpq A.toContinuousLinearMap)

/-- The underlying bounded operator of `schattenInclusionCLM hp hq hpq A` is `A`. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenInclusionCLM {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p ≤ q) (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    (schattenInclusionCLM hp hq hpq A).toContinuousLinearMap = A.toContinuousLinearMap := (rfl)

/-- Contractivity of `schattenInclusionCLM` on elements: `‖A‖_{S_q} ≤ ‖A‖_{S_p}`. -/
theorem norm_schattenInclusionCLM_apply_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (A : ((schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier) :
    ‖schattenInclusionCLM hp hq hpq A‖ ≤ ‖A‖ := by
  have h := ((schattenInclusionCLM (𝕜 := 𝕜) (E := E) (F := F) hp hq hpq).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg A))
  simpa only [one_mul] using h

/-- Operator norm bound `‖schattenInclusionCLM hp hq hpq‖ ≤ 1`. -/
theorem norm_schattenInclusionCLM_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q) :
    ‖schattenInclusionCLM (𝕜 := 𝕜) (E := E) (F := F) hp hq hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Contractive Schatten–Hölder bilinear composition.** For `1 ≤ p, q, r` with
`1 / r = 1 / p + 1 / q`, operator composition defines a contractive continuous bilinear map
`S_p(F, G) →L[𝕜] S_q(E, F) →L[𝕜] S_r(E, G)`. -/
noncomputable def schattenCompCLM {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q) :
    ((schatten.{u, w, z} 𝕜 p hp).operatorGauge F G).Carrier →L[𝕜]
      ((schatten.{u, v, w} 𝕜 q hq).operatorGauge E F).Carrier →L[𝕜]
        ((schatten.{u, v, z} 𝕜 r hr).operatorGauge E G).Carrier :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜
      (fun S T ↦ ⟨S.toContinuousLinearMap ∘L T.toContinuousLinearMap,
        comp_mem_finiteSubmodule_schatten hp hq hr hpqr
          S.mem_finiteSubmodule T.mem_finiteSubmodule⟩)
      (fun S₁ S₂ T ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.add_comp _ _ _))
      (fun c S T ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.smul_comp _ _ _))
      (fun S T₁ T₂ ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add _ _ _))
      (fun c S T ↦ OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_smul _ _ _)))
    1 fun S T ↦ by
      simpa only [one_mul, LinearMap.mk₂_apply] using
        norm_schatten_carrier_comp_le hp hq hr hpqr S T

/-- The underlying bounded operator of `schattenCompCLM hp hq hr hpqr S T` is `S ∘L T`. -/
@[simp, grind =]
theorem toContinuousLinearMap_schattenCompCLM {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q)
    (S : ((schatten.{u, w, z} 𝕜 p hp).operatorGauge F G).Carrier)
    (T : ((schatten.{u, v, w} 𝕜 q hq).operatorGauge E F).Carrier) :
    (schattenCompCLM hp hq hr hpqr S T).toContinuousLinearMap =
      S.toContinuousLinearMap ∘L T.toContinuousLinearMap := (rfl)

/-- Schatten–Hölder norm bound `‖schattenCompCLM hp hq hr hpqr S T‖ ≤ ‖S‖ * ‖T‖`. -/
theorem norm_schattenCompCLM_apply_le {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q)
    (S : ((schatten.{u, w, z} 𝕜 p hp).operatorGauge F G).Carrier)
    (T : ((schatten.{u, v, w} 𝕜 q hq).operatorGauge E F).Carrier) :
    ‖schattenCompCLM hp hq hr hpqr S T‖ ≤ ‖S‖ * ‖T‖ := by
  simpa only [schattenCompCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply] using
    norm_schatten_carrier_comp_le hp hq hr hpqr S T

/-- Bilinear operator norm bound `‖schattenCompCLM hp hq hr hpqr‖ ≤ 1`. -/
theorem norm_schattenCompCLM_le {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q) :
    ‖schattenCompCLM (𝕜 := 𝕜) (E := E) (F := F) (G := G) hp hq hr hpqr‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end ScaleAndBilinearCLM

/-! ### Concrete infinite-dimensional non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℂ)` -/

section L2Witnesses

private noncomputable def invPowerSeq (α : ℝ) : ℕ → ℝ≥0 :=
  fun n ↦ ⟨((n + 1 : ℝ) ^ α)⁻¹, inv_nonneg.mpr (Real.rpow_nonneg (by positivity) α)⟩

private theorem antitone_invPowerSeq {α : ℝ} (hα : 0 ≤ α) : Antitone (invPowerSeq α) := by
  intro m n hmn
  change ((n + 1 : ℝ) ^ α)⁻¹ ≤ ((m + 1 : ℝ) ^ α)⁻¹
  refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α) ?_
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) hα

private theorem tendsto_invPowerSeq_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n ↦ ‖lp.ofAntitone ℂ (antitone_invPowerSeq hα.le) n‖) atTop (𝓝 0) := by
  have hcoe : (fun n : ℕ ↦ ‖lp.ofAntitone ℂ (antitone_invPowerSeq hα.le) n‖) =
      fun n : ℕ ↦ ((n + 1 : ℝ) ^ α)⁻¹ := by
    ext n
    rw [lp.norm_ofAntitone_apply]
    rfl
  rw [hcoe]
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα).comp h1)

private theorem memℓp_shift (k : ℕ) (x : ℓ^2(ℕ, ℂ)) :
    Memℓp (fun n ↦ x (n + k)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  exact (summable_nat_add_iff k).mpr ((lp.memℓp x).summable h2)

private noncomputable def l2LeftShift (k : ℕ) : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n ↦ x (n + k), memℓp_shift k x⟩
      map_add' x y := by
        ext n
        rfl
      map_smul' c x := by
        ext n
        rfl }
    1 fun x ↦ by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hx_sum : Summable fun n ↦ ‖x n‖ ^ 2 := by
        simpa using (lp.memℓp x).summable h2
      let y : ℓ^2(ℕ, ℂ) := ⟨fun n ↦ x (n + k), memℓp_shift k x⟩
      change ‖y‖ ≤ ‖x‖
      have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have hl : ‖y‖ ^ 2 = ∑' n, ‖x (n + k)‖ ^ 2 := by
          simpa [y] using lp.norm_rpow_eq_tsum h2 y
        have hr : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
          simpa using lp.norm_rpow_eq_tsum h2 x
        rw [hl, hr]
        have hsplit := hx_sum.sum_add_tsum_nat_add k
        have hnonneg : 0 ≤ ∑ i ∈ Finset.range k, ‖x i‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg y) (norm_nonneg x) two_ne_zero).mp hsq

private theorem l2LeftShift_apply (k : ℕ) (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    l2LeftShift k x n = x (n + k) := rfl

private theorem norm_l2LeftShift_le_one (k : ℕ) : ‖l2LeftShift k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem tendsto_l2LeftShift_apply (x : ℓ^2(ℕ, ℂ)) :
    Tendsto (fun k ↦ l2LeftShift k x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htail : Tendsto (fun k ↦ ∑' n, ‖x (n + k)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_sum_nat_add fun n ↦ ‖x n‖ ^ 2
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (∑' n, ‖x (n + k)‖ ^ 2)) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp htail
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  refine hsqrt.congr fun k ↦ ?_
  have hsq : ‖l2LeftShift k x‖ ^ 2 = ∑' n, ‖x (n + k)‖ ^ 2 := by
    simpa [l2LeftShift_apply] using lp.norm_rpow_eq_tsum h2 (l2LeftShift k x)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem adjoint_l2LeftShift_single_zero (k : ℕ) :
    ContinuousLinearMap.adjoint (l2LeftShift k) (lp.single 2 0 (1 : ℂ)) =
      lp.single 2 k (1 : ℂ) := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, lp.inner_single_left,
    l2LeftShift_apply, zero_add]

private theorem summable_inv_nat_add_one_sq :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
  have h2 : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  exact ((summable_nat_add_iff 1).mpr h2).congr fun n ↦ by push_cast; rfl

/-- **Non-vacuity on `ℓ²(ℕ, ℂ)` (`S_1 ∩ S_2`).** There exists a nonzero operator `T` on
`ℓ²(ℕ, ℂ)` of norm `1` belonging to both `S_1` and `S_2`, with exact singular values
`aₙ(T) = ((n + 1)²)⁻¹`. -/
theorem exists_mem_schatten_one_and_two_on_l2 :
    ∃ T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      T ≠ 0 ∧ ‖T‖ = 1 ∧
      T ∈ ((schatten ℂ 1 le_rfl).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      T ∈ ((schatten ℂ 2 one_le_two).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      ∀ n, (T.singularValue n : ℝ) = ((n + 1 : ℝ) ^ 2)⁻¹ := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ (antitone_invPowerSeq (α := 2) (by norm_num))
  let T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  have hsing (n : ℕ) : (T.singularValue n : ℝ) = ((n + 1 : ℝ) ^ 2)⁻¹ := by
    have h := lp.singularValue_diagonalCLM_ofAntitone (p := 2) (𝕜 := ℂ)
      (antitone_invPowerSeq (α := 2) (by norm_num)) n
    rw [show T = lp.diagonalCLM (p := 2) d from rfl, h]
    change ((n + 1 : ℝ) ^ (2 : ℝ))⁻¹ = ((n + 1 : ℝ) ^ 2)⁻¹
    norm_cast
  have hnorm : ‖T‖ = 1 := by
    have h0 : (T.singularValue 0 : ℝ) = ‖T‖ := by simp [ContinuousLinearMap.singularValue_zero]
    rw [← h0, hsing 0]
    norm_num
  have hne : T ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmem1 :
      T ∈ ((schatten ℂ 1 le_rfl).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    rw [mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]
    refine summable_inv_nat_add_one_sq.congr fun n ↦ ?_
    rw [NNReal.coe_rpow, Real.rpow_one, hsing n]
  have hmem2 :
      T ∈ ((schatten ℂ 2 one_le_two).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule :=
    finiteSubmodule_schatten_le_of_le ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ) le_rfl one_le_two one_le_two hmem1
  exact ⟨T, hne, hnorm, hmem1, hmem2, hsing⟩

/-- **Strict inclusion `S_1 ⊊ S_2` on `ℓ²(ℕ, ℂ)`.** There exists a compact Hilbert–Schmidt
operator on `ℓ²(ℕ, ℂ)` (the diagonal operator `diag((n + 1)⁻¹)`) that is not trace class. -/
theorem exists_mem_schatten_two_notMem_one_on_l2 :
    ∃ T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      IsCompactOperator T ∧
      T ∈ ((schatten ℂ 2 one_le_two).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      T ∉ ((schatten ℂ 1 le_rfl).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ (antitone_invPowerSeq (α := 1) zero_le_one)
  let T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  have hsing (n : ℕ) : (T.singularValue n : ℝ) = ((n + 1 : ℝ))⁻¹ := by
    have h := lp.singularValue_diagonalCLM_ofAntitone (p := 2) (𝕜 := ℂ)
      (antitone_invPowerSeq (α := 1) zero_le_one) n
    rw [show T = lp.diagonalCLM (p := 2) d from rfl, h]
    change ((n + 1 : ℝ) ^ (1 : ℝ))⁻¹ = ((n + 1 : ℝ))⁻¹
    rw [Real.rpow_one]
  have hmem2 :
      T ∈ ((schatten ℂ 2 one_le_two).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    rw [mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]
    refine summable_inv_nat_add_one_sq.congr fun n ↦ ?_
    rw [NNReal.coe_rpow, Real.rpow_two, hsing n, inv_pow]
  have hnot1 :
      T ∉ ((schatten ℂ 1 le_rfl).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    rw [mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]
    intro hsum
    have hharm : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ := by
      rw [← summable_nat_add_iff 1]
      refine hsum.congr fun n ↦ ?_
      rw [NNReal.coe_rpow, Real.rpow_one, hsing n]
      norm_cast
    exact Real.not_summable_natCast_inv hharm
  exact ⟨T, isCompactOperator_of_mem_schatten one_le_two hmem2, hmem2, hnot1⟩

/-- **Strict inclusion `S_2 ⊊ K` on `ℓ²(ℕ, ℂ)`.** There exists a compact operator on `ℓ²(ℕ, ℂ)`
(the diagonal operator `diag((n + 1)^(-1/2))`) that is not Hilbert–Schmidt. -/
theorem exists_compact_notMem_schatten_two_on_l2 :
    ∃ T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      IsCompactOperator T ∧
      T ∉ ((schatten ℂ 2 one_le_two).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ (antitone_invPowerSeq (α := 1 / 2) (by norm_num))
  let T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  have hsing (n : ℕ) : (T.singularValue n : ℝ) = ((n + 1 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    have h := lp.singularValue_diagonalCLM_ofAntitone (p := 2) (𝕜 := ℂ)
      (antitone_invPowerSeq (α := 1 / 2) (by norm_num)) n
    rw [show T = lp.diagonalCLM (p := 2) d from rfl, h]
    rfl
  have hcomp : IsCompactOperator T :=
    lp.isCompactOperator_diagonalCLM d
      (Nat.cofinite_eq_atTop ▸ tendsto_invPowerSeq_zero (by norm_num))
  have hnot2 :
      T ∉ ((schatten ℂ 2 one_le_two).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    rw [mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]
    intro hsum
    have hharm : Summable fun n : ℕ ↦ ((n : ℝ))⁻¹ := by
      rw [← summable_nat_add_iff 1]
      refine hsum.congr fun n ↦ ?_
      rw [NNReal.coe_rpow, Real.rpow_two, hsing n, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1)]
      norm_num
    exact Real.not_summable_natCast_inv hharm
  exact ⟨T, hcomp, hnot2⟩

/-- **Sharpness of the adjoint strong-convergence hypothesis in `S_p`.** For every `1 ≤ p`, there
exist `A ∈ S_p(ℓ²(ℕ, ℂ))` and contractions `B : ℕ → ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` converging strongly
to `0` such that `‖A ∘L B k‖_{S_p} = 1` for all `k` (hence `A ∘L B k ↛ 0` in `S_p`). -/
theorem exists_strongly_null_right_not_tendsto_schatten {p : ℝ} (hp : 1 ≤ p) :
    ∃ (A : ((schatten ℂ p hp).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).Carrier)
      (B : ℕ → ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)),
      (∀ k, ‖B k‖ ≤ 1) ∧
      (∀ x, Tendsto (fun k ↦ B k x) atTop (𝓝 0)) ∧
      (∀ k, ‖schattenCompRightCLM p hp (B k) A‖ = 1) ∧
      ¬ Tendsto (fun k ↦ schattenCompRightCLM p hp (B k) A) atTop (𝓝 0) := by
  let e0 : ℓ^2(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  let A : ((schatten ℂ p hp).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).Carrier :=
    schattenRankOne ℂ p hp e0 e0
  let B : ℕ → ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := l2LeftShift
  have hnorm_eq (k : ℕ) : ‖schattenCompRightCLM p hp (B k) A‖ = 1 := by
    rw [show schattenCompRightCLM p hp (B k) A =
        schattenRankOne ℂ p hp e0 (ContinuousLinearMap.adjoint (B k) e0) from
      schattenCompRightCLM_rankOne p hp (B k) e0 e0]
    rw [norm_schattenRankOne, adjoint_l2LeftShift_single_zero k]
    simp [e0, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hnot : ¬ Tendsto (fun k ↦ schattenCompRightCLM p hp (B k) A) atTop (𝓝 0) := by
    intro hlim
    have hnorm0 : Tendsto (fun k ↦ ‖schattenCompRightCLM p hp (B k) A‖) atTop (𝓝 0) := by
      simpa using hlim.norm
    have hconst : Tendsto (fun k ↦ ‖schattenCompRightCLM p hp (B k) A‖) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr fun k ↦ (hnorm_eq k).symm
    exact one_ne_zero (tendsto_nhds_unique hconst hnorm0)
  exact ⟨A, B, norm_l2LeftShift_le_one, tendsto_l2LeftShift_apply, hnorm_eq, hnot⟩

end L2Witnesses

end OperatorIdealFamily

end TauCeti
