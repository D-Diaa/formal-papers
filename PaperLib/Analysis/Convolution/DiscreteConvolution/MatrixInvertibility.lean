/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convolution.DiscreteConvolution.MatrixOperator

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Invertibility of Matrix Discrete Convolution Operators on $\ell^2(\Lambda)^N$

This file establishes closed-range injectivity, Gram unit equivalence, and square/rectangular
invertibility characterizations for bounded matrix discrete convolution operators on
$\ell^2(\Lambda)^N$, together with concrete examples on `stdLattice2` / `sympRot2`.

## Main declarations

* `PaperLib.DiscreteConvolution.norm_matrixConvCLM_sq_ge`: lower frame bound in terms of
  `alphaBound`.
* `PaperLib.DiscreteConvolution.injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos`,
  `PaperLib.DiscreteConvolution.isUnit_adjoint_comp_matrixConvCLM_iff`,
  `PaperLib.DiscreteConvolution.injective_and_isClosed_range_matrixConvCLM_tfae`,
  `PaperLib.DiscreteConvolution.injective_and_isClosed_range_matrixConvCLM_iff`: closed-range
  injectivity, Gram unit, `alphaBound > 0`, and `detGramBound > 0` equivalences.
* `PaperLib.DiscreteConvolution.bijective_matrixConvCLM_iff`,
  `PaperLib.DiscreteConvolution.bijective_matrixConvCLM_fin_iff`: square and rectangular
  bijectivity characterizations via `absDetBound > 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator ComplexOrder
  Matrix

namespace PaperLib.DiscreteConvolution

section Invertibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)

/-- Lower frame bound `(alphaBound Λ J hJ A).toReal * ‖c‖² ≤ ‖matrixConvCLM Λ J hJ A hA c‖²`. -/
theorem norm_matrixConvCLM_sq_ge {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) (c : SeqProd n Λ) :
    (alphaBound Λ J hJ A).toReal * ‖c‖ ^ 2 ≤ ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2 := by
  have hα_lt : alphaBound Λ J hJ A < ⊤ := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
  have hmono : ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      (alphaBound Λ J hJ A).toReal *
        ‖WithLp.toLp 2 (fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2 ≤
      ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2 := by
    filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
    have hmin : (alphaBound Λ J hJ A).toReal ≤ minGramEig (transferMatrix Λ J hJ A ξ) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (minGramEig_nonneg _), ENNReal.ofReal_toReal hα_lt.ne]
      exact hξ
    exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans
      (norm_toEuclideanLin_sq_ge_minGramEig _ _)
  rw [norm_sq_seqProd_eq_integral Λ J hJ c, norm_matrixConvCLM_sq_eq_integral Λ J hJ A hA c,
    ← integral_const_mul]
  exact integral_mono_ae ((integrable_seqProd_sympFourier_norm_sq Λ J hJ c).const_mul _)
    (integrable_transferMatrix_mulVec_norm_sq Λ J hJ A hA c) hmono

private theorem injective_and_isClosed_range_of_lower_bound {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) {k : ℝ} (hk : 0 < k) (hlow : ∀ x : H₁, k * ‖x‖ ≤ ‖T x‖) :
    Function.Injective T ∧ IsClosed (Set.range T) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, IsSeqClosed.isClosed fun u y hu hy ↦ ?_⟩
  · have h0 : k * ‖x₁ - x₂‖ ≤ 0 := by simpa [map_sub, hx] using hlow (x₁ - x₂)
    have hle : ‖x₁ - x₂‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using h0) hk
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · choose x hx using hu
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε * k) (mul_pos hε hk)
      refine ⟨N, fun p hp q hq ↦ ?_⟩
      have hdiff : k * dist (x p) (x q) ≤ dist (u p) (u q) := by
        simpa only [dist_eq_norm, map_sub, hx] using hlow (x p - x q)
      have hlt := hdiff.trans_lt (hN p hp q hq)
      rwa [mul_comm, ← lt_div_iff₀ hk, mul_div_cancel_right₀ _ hk.ne'] at hlt
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTx : Tendsto u atTop (𝓝 (T x₀)) := by
      have hu_eq : u = ⇑T ∘ x := funext fun n ↦ (hx n).symm
      rw [hu_eq]
      exact (T.continuous.tendsto x₀).comp hx₀
    exact ⟨x₀, tendsto_nhds_unique hTx hy⟩

/-- Injectivity and closed range of `matrixConvCLM` is equivalent to `0 < alphaBound Λ J hJ A`. -/
theorem injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    (Function.Injective (matrixConvCLM Λ J hJ A hA) ∧
      IsClosed (Set.range (matrixConvCLM Λ J hJ A hA))) ↔ 0 < alphaBound Λ J hJ A := by
  let 𝒜 := matrixConvCLM Λ J hJ A hA
  constructor
  · rintro ⟨hinj, hclosed⟩
    let R : Submodule ℂ (SeqProd m Λ) := LinearMap.range 𝒜.toLinearMap
    have : CompleteSpace R := hclosed.completeSpace_coe
    let 𝒜₀ : SeqProd n Λ →L[ℂ] R := 𝒜.codRestrict R fun c ↦ ⟨c, rfl⟩
    have hker : LinearMap.ker 𝒜₀.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun c₁ c₂ hc ↦ hinj (congrArg Subtype.val hc)
    have hrange : LinearMap.range 𝒜₀.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩
    obtain ⟨e, he⟩ : ∃ e : SeqProd n Λ ≃L[ℂ] R,
        (e : SeqProd n Λ →L[ℂ] R) = 𝒜₀ :=
      ⟨ContinuousLinearEquiv.ofBijective 𝒜₀ hker hrange, rfl⟩
    let k : ℝ := (‖(e.symm : R →L[ℂ] SeqProd n Λ)‖ + 1)⁻¹
    have hlow_c : ∀ c : SeqProd n Λ, k ^ 2 * ‖c‖ ^ 2 ≤ ‖𝒜 c‖ ^ 2 := fun c ↦ by
      have hc_eq : c = e.symm (e c) := (e.symm_apply_apply c).symm
      have hle := (e.symm : R →L[ℂ] SeqProd n Λ).le_opNorm (e c)
      have hec : ‖e c‖ = ‖𝒜 c‖ := by
        have : e c = 𝒜₀ c := DFunLike.congr_fun he c
        rw [this]
        rfl
      have h1 : ‖c‖ ≤ (‖(e.symm : R →L[ℂ] SeqProd n Λ)‖ + 1) * ‖𝒜 c‖ :=
        calc ‖c‖ = ‖e.symm (e c)‖ := congrArg norm hc_eq
          _ ≤ ‖(e.symm : R →L[ℂ] SeqProd n Λ)‖ * ‖e c‖ := hle
          _ ≤ (‖(e.symm : R →L[ℂ] SeqProd n Λ)‖ + 1) * ‖𝒜 c‖ := by
              rw [hec]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h2 : k * ‖c‖ ≤ ‖𝒜 c‖ := by rwa [inv_mul_le_iff₀ (by positivity)]
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h2 2
    have hae := ae_toEuclideanLin_sq_bound_of_sphere Λ J hJ A hA (k ^ 2) (‖𝒜‖ ^ 2)
      fun Eset hEm hEpos u hu ↦ by
        obtain ⟨c, hc1, hceq⟩ := exists_unit_seq_setIntegral Λ J hJ A hA hEm hEpos u hu
        have hrpos : 0 < (dualTorusMeasure Λ J).real Eset :=
          ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ Eset)
        refine ⟨?_, ?_⟩
        · rw [mul_comm (k ^ 2), ← le_inv_mul_iff₀ hrpos, ← hceq]; simpa [hc1] using hlow_c c
        · rw [mul_comm (‖𝒜‖ ^ 2), ← inv_mul_le_iff₀ hrpos, ← hceq]
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hc1] using 𝒜.le_opNorm c) 2
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity : 0 < k)))
      (le_essInf_of_ae_le (ENNReal.ofReal (k ^ 2)) ?_)
    filter_upwards [hae] with ξ hξ
    obtain ⟨v, hv1, hv_eq⟩ := exists_unit_eigenvector_minGramEig (transferMatrix Λ J hJ A ξ)
    have hle := (hξ v).1
    rw [hv1, one_pow, mul_one, hv_eq] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · intro hα
    have hα_lt : alphaBound Λ J hJ A < ⊤ := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
    have hαpos : 0 < (alphaBound Λ J hJ A).toReal := ENNReal.toReal_pos hα.ne' hα_lt.ne
    exact injective_and_isClosed_range_of_lower_bound 𝒜 (Real.sqrt_pos.mpr hαpos) fun c ↦
      le_of_sq_le_sq (by
        rw [mul_pow, Real.sq_sqrt hαpos.le]; exact norm_matrixConvCLM_sq_ge Λ J hJ A hA c)
        (norm_nonneg _)

/-- **Item 3 (Gram unit equivalence)**: `IsUnit (𝒜.adjoint.comp 𝒜) ↔ 0 < alphaBound Λ J hJ A`. -/
theorem isUnit_adjoint_comp_matrixConvCLM_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    IsUnit ((matrixConvCLM Λ J hJ A hA).adjoint.comp (matrixConvCLM Λ J hJ A hA)) ↔
      0 < alphaBound Λ J hJ A := by
  let 𝒜 := matrixConvCLM Λ J hJ A hA
  constructor
  · rintro ⟨u, hu⟩
    let L : SeqProd m Λ →L[ℂ] SeqProd n Λ :=
      ((u⁻¹ : (SeqProd n Λ →L[ℂ] SeqProd n Λ)ˣ) : SeqProd n Λ →L[ℂ] SeqProd n Λ).comp 𝒜.adjoint
    have hL : L.comp 𝒜 = ContinuousLinearMap.id ℂ (SeqProd n Λ) := by
      change (↑u⁻¹ : SeqProd n Λ →L[ℂ] SeqProd n Λ).comp (𝒜.adjoint.comp 𝒜) =
        ContinuousLinearMap.id ℂ (SeqProd n Λ)
      rw [← hu]; exact u.inv_mul
    have hL_apply : ∀ c : SeqProd n Λ, L (𝒜 c) = c := fun c ↦
      DFunLike.congr_fun hL c
    refine (injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mp
      ⟨fun c₁ c₂ hc ↦ by rw [← hL_apply c₁, ← hL_apply c₂, hc], ?_⟩
    have hset : Set.range 𝒜 =
        (𝒜.comp L - ContinuousLinearMap.id ℂ (SeqProd m Λ)) ⁻¹' {0} := by
      ext y
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, rfl⟩
        change 𝒜 (L (𝒜 c)) - 𝒜 c = 0
        rw [hL_apply c, sub_self]
      · intro hy
        refine ⟨L y, ?_⟩
        change 𝒜 (L y) - y = 0 at hy
        exact sub_eq_zero.mp hy
    rw [hset]
    exact isClosed_singleton.preimage
      (𝒜.comp L - ContinuousLinearMap.id ℂ (SeqProd m Λ)).continuous
  · intro hα
    have hα_lt : alphaBound Λ J hJ A < ⊤ := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
    let α := (alphaBound Λ J hJ A).toReal
    have hαpos : 0 < α := ENNReal.toReal_pos hα.ne' hα_lt.ne
    let S : SeqProd n Λ →L[ℂ] SeqProd n Λ := 𝒜.adjoint.comp 𝒜
    have hS_low : ∀ c : SeqProd n Λ, α * ‖c‖ ≤ ‖S c‖ := fun c ↦ by
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hsq : α * ‖c‖ ^ 2 ≤ ‖c‖ * ‖S c‖ := by
          calc α * ‖c‖ ^ 2 ≤ ‖𝒜 c‖ ^ 2 := norm_matrixConvCLM_sq_ge Λ J hJ A hA c
            _ = RCLike.re ⟪𝒜 c, 𝒜 c⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) _
            _ = RCLike.re ⟪c, S c⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right]; rfl
            _ ≤ ‖⟪c, S c⟫_ℂ‖ := RCLike.re_le_norm _
            _ ≤ ‖c‖ * ‖S c‖ := norm_inner_le_norm _ _
        rw [sq, ← mul_assoc] at hsq
        exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc0)).mp (by linarith)
    obtain ⟨hS_inj, hS_closed⟩ := injective_and_isClosed_range_of_lower_bound S hαpos hS_low
    have hS_orth : (LinearMap.range S.toLinearMap)ᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      have h0 : ⟪S y, y⟫_ℂ = 0 := hy (S y) ⟨y, rfl⟩
      have h𝒜0 : ‖𝒜 y‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left]
        change RCLike.re ⟪S y, y⟫_ℂ = 0; rw [h0, map_zero]
      have hsq0 : α * ‖y‖ ^ 2 ≤ 0 := h𝒜0 ▸ norm_matrixConvCLM_sq_ge Λ J hJ A hA y
      have hy0 : ‖y‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa using hsq0) hαpos
      exact (Submodule.mem_bot ℂ).mpr
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy0 (sq_nonneg _))))
    have : CompleteSpace (LinearMap.range S.toLinearMap) := hS_closed.completeSpace_coe
    have hS_range : LinearMap.range S.toLinearMap = ⊤ := by
      rw [← (LinearMap.range S.toLinearMap).orthogonal_orthogonal, hS_orth,
        Submodule.bot_orthogonal_eq_top]
    obtain ⟨e, he⟩ : ∃ e : SeqProd n Λ ≃L[ℂ] SeqProd n Λ,
        (e : SeqProd n Λ →L[ℂ] SeqProd n Λ) = S :=
      ⟨ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hS_inj) hS_range, rfl⟩
    exact ⟨⟨(e : SeqProd n Λ →L[ℂ] SeqProd n Λ), (e.symm : SeqProd n Λ →L[ℂ] SeqProd n Λ),
      by ext x; simp, by ext x; simp⟩, he⟩

/-- **Item 3 (`TFAE` characterization)**: under `betaBound Λ J hJ A < ⊤` and `[Nonempty n]`,
injectivity with closed range, invertibility of `𝒜^* ∘ 𝒜`, positivity of `alphaBound`, and
positivity of `detGramBound` are all equivalent. -/
theorem injective_and_isClosed_range_matrixConvCLM_tfae
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    List.TFAE
      [Function.Injective (matrixConvCLM Λ J hJ A hA) ∧
        IsClosed (Set.range (matrixConvCLM Λ J hJ A hA)),
       IsUnit ((matrixConvCLM Λ J hJ A hA).adjoint.comp (matrixConvCLM Λ J hJ A hA)),
       0 < alphaBound Λ J hJ A,
       0 < detGramBound Λ J hJ A] := by
  tfae_have 1 ↔ 3 := injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA
  tfae_have 2 ↔ 3 := isUnit_adjoint_comp_matrixConvCLM_iff Λ J hJ A hA
  tfae_have 3 ↔ 4 := alphaBound_pos_iff_detGramBound_pos Λ J hJ hA
  tfae_finish

/-- **Item 3 (Injectivity and closed range)**:
`(Function.Injective 𝒜 ∧ IsClosed (Set.range 𝒜)) ↔ IsUnit (𝒜.adjoint.comp 𝒜)`. -/
theorem injective_and_isClosed_range_matrixConvCLM_iff
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    (Function.Injective (matrixConvCLM Λ J hJ A hA) ∧
      IsClosed (Set.range (matrixConvCLM Λ J hJ A hA))) ↔
      IsUnit ((matrixConvCLM Λ J hJ A hA).adjoint.comp (matrixConvCLM Λ J hJ A hA)) :=
  (injective_and_isClosed_range_matrixConvCLM_tfae Λ J hJ A hA).out 1 2

/-- **Item 4 (Square bijectivity)**: under `betaBound Λ J hJ A < ⊤` for a square kernel `A`
with `[Nonempty n]`, `matrixConvCLM Λ J hJ A hA` is bijective iff `0 < absDetBound Λ J hJ A`. -/
theorem bijective_matrixConvCLM_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    Function.Bijective (matrixConvCLM Λ J hJ A hA) ↔ 0 < absDetBound Λ J hJ A := by
  let 𝒜 := matrixConvCLM Λ J hJ A hA
  constructor
  · intro hbij
    have hclosed : IsClosed (Set.range 𝒜) := by rw [hbij.2.range_eq]; exact isClosed_univ
    have hα : 0 < alphaBound Λ J hJ A :=
      (injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mp
        ⟨hbij.1, hclosed⟩
    exact (detGramBound_pos_iff_absDetBound_pos Λ J hJ A).mp
      ((alphaBound_pos_iff_detGramBound_pos Λ J hJ hA).mp hα)
  · intro hdet
    have hα : 0 < alphaBound Λ J hJ A :=
      (alphaBound_pos_iff_detGramBound_pos Λ J hJ hA).mpr
        ((detGramBound_pos_iff_absDetBound_pos Λ J hJ A).mpr hdet)
    obtain ⟨hinj, hclosed⟩ :=
      (injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mpr hα
    have hdet_adj : 0 < detGramBound Λ J hJ (matrixAdjoint A) :=
      (detGramBound_pos_iff_absDetBound_pos Λ J hJ (matrixAdjoint A)).mpr
        (by rwa [absDetBound_matrixAdjoint])
    have hα_adj : 0 < alphaBound Λ J hJ (matrixAdjoint A) :=
      (alphaBound_pos_iff_detGramBound_pos Λ J hJ
        (betaBound_matrixAdjoint_lt_top Λ J hJ hA)).mpr hdet_adj
    have hinj_adj : Function.Injective 𝒜.adjoint := by
      change Function.Injective (matrixConvCLM Λ J hJ A hA).adjoint
      rw [adjoint_matrixConvCLM Λ J hJ A hA]
      exact ((injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ
        (matrixAdjoint A) (betaBound_matrixAdjoint_lt_top Λ J hJ hA)).mpr hα_adj).1
    have : CompleteSpace (LinearMap.range 𝒜.toLinearMap) := hclosed.completeSpace_coe
    have horth : (LinearMap.range 𝒜.toLinearMap)ᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      have hadj0 : 𝒜.adjoint y = 0 := ext_inner_left ℂ fun c ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        exact hy (𝒜 c) ⟨c, rfl⟩
      exact (Submodule.mem_bot ℂ).mpr (hinj_adj (hadj0.trans (map_zero _).symm))
    have hrange : LinearMap.range 𝒜.toLinearMap = ⊤ := by
      rw [← (LinearMap.range 𝒜.toLinearMap).orthogonal_orthogonal, horth,
        Submodule.bot_orthogonal_eq_top]
    exact ⟨hinj, fun y ↦ LinearMap.range_eq_top.mp hrange y⟩

private theorem ae_injective_transferMatrix_of_alphaBound_pos {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (hα : 0 < alphaBound Λ J hJ A) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      Function.Injective (transferMatrix Λ J hJ A ξ).toEuclideanLin := by
  have hα_lt := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
  filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
      (f := fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
  have hpos : 0 < minGramEig (transferMatrix Λ J hJ A ξ) := by
    have h1 : (alphaBound Λ J hJ A).toReal ≤ minGramEig (transferMatrix Λ J hJ A ξ) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (minGramEig_nonneg _), ENNReal.ofReal_toReal hα_lt.ne]
      exact hξ
    exact lt_of_lt_of_le (ENNReal.toReal_pos hα.ne' hα_lt.ne) h1
  intro x₁ x₂ hx
  have h0 : minGramEig (transferMatrix Λ J hJ A ξ) * ‖x₁ - x₂‖ ^ 2 ≤ 0 := by
    simpa [hx] using norm_toEuclideanLin_sq_ge_minGramEig (transferMatrix Λ J hJ A ξ) (x₁ - x₂)
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa using h0) hpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- **Item 4 (Rectangular `Fin M × Fin N` bijectivity)**: under `betaBound Λ J hJ A < ⊤` with
`0 < N`, `matrixConvCLM Λ J hJ A hA` is bijective iff `M = N` and the reindexed square kernel
has `0 < absDetBound`. -/
theorem bijective_matrixConvCLM_fin_iff {M N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin M) (Fin N) (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    Function.Bijective (matrixConvCLM Λ J hJ A hA) ↔
      ∃ hMN : M = N,
        0 < absDetBound Λ J hJ (Matrix.reindex (finCongr hMN) (Equiv.refl (Fin N)) A) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  constructor
  · intro hbij
    let 𝒜 := matrixConvCLM Λ J hJ A hA
    have hM : 0 < M := by
      classical
      let c₀ : SeqProd (Fin N) Λ := WithLp.toLp 2 (Pi.single ⟨0, hN⟩ (lp.single 2 (0 : Λ) 1))
      have hc₀ : c₀ ≠ 0 := fun h ↦ by
        have h1 : c₀ ⟨0, hN⟩ (0 : Λ) = (0 : SeqProd (Fin N) Λ) ⟨0, hN⟩ (0 : Λ) := by rw [h]
        simp [c₀] at h1
      have h𝒜c₀ : 𝒜 c₀ ≠ 0 := fun h ↦ hc₀ (hbij.1 (h.trans (map_zero 𝒜).symm))
      by_contra hM0
      have : IsEmpty (Fin M) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
      exact h𝒜c₀ (Subsingleton.elim _ _)
    let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have hclosed : IsClosed (Set.range 𝒜) := by
      rw [Function.Surjective.range_eq hbij.2]; exact isClosed_univ
    have hα : 0 < alphaBound Λ J hJ A :=
      (injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ A hA).mp
        ⟨hbij.1, hclosed⟩
    obtain ⟨e, he⟩ : ∃ e : SeqProd (Fin N) Λ ≃L[ℂ] SeqProd (Fin M) Λ,
        (e : SeqProd (Fin N) Λ →L[ℂ] SeqProd (Fin M) Λ) = 𝒜 :=
      ⟨ContinuousLinearEquiv.ofBijective 𝒜 (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
    have hbij_adj : Function.Bijective 𝒜.adjoint := by
      let L := (e.symm : SeqProd (Fin M) Λ →L[ℂ] SeqProd (Fin N) Λ).adjoint
      have hL1 : L.comp 𝒜.adjoint = ContinuousLinearMap.id ℂ (SeqProd (Fin M) Λ) := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have heq : 𝒜.comp (e.symm : SeqProd (Fin M) Λ →L[ℂ] SeqProd (Fin N) Λ) =
            ContinuousLinearMap.id ℂ _ := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          rw [ContinuousLinearMap.comp_apply, ← he]
          exact e.apply_symm_apply x
        rw [heq, ContinuousLinearMap.adjoint_id]
      have hL2 : 𝒜.adjoint.comp L = ContinuousLinearMap.id ℂ (SeqProd (Fin N) Λ) := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have heq : (e.symm : SeqProd (Fin M) Λ →L[ℂ] SeqProd (Fin N) Λ).comp 𝒜 =
            ContinuousLinearMap.id ℂ _ := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          rw [ContinuousLinearMap.comp_apply, ← he]
          exact e.symm_apply_apply x
        rw [heq, ContinuousLinearMap.adjoint_id]
      exact ⟨fun x₁ x₂ hx ↦ by
          have h1 := DFunLike.congr_fun hL1 x₁
          have h2 := DFunLike.congr_fun hL1 x₂
          have hL := congrArg L hx
          dsimp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
            ContinuousLinearMap.coe_id', id_eq] at h1 h2
          rw [← h1, ← h2, hL],
        fun y ↦ ⟨L y, DFunLike.congr_fun hL2 y⟩⟩
    have hbij_adj' : Function.Bijective
        (matrixConvCLM Λ J hJ (matrixAdjoint A) (betaBound_matrixAdjoint_lt_top Λ J hJ hA)) := by
      rwa [← adjoint_matrixConvCLM Λ J hJ A hA]
    have hclosed_adj : IsClosed (Set.range
        (matrixConvCLM Λ J hJ (matrixAdjoint A) (betaBound_matrixAdjoint_lt_top Λ J hJ hA))) := by
      rw [Function.Surjective.range_eq hbij_adj'.2]; exact isClosed_univ
    have hα_adj : 0 < alphaBound Λ J hJ (matrixAdjoint A) :=
      (injective_and_isClosed_range_matrixConvCLM_iff_alphaBound_pos Λ J hJ (matrixAdjoint A)
        (betaBound_matrixAdjoint_lt_top Λ J hJ hA)).mp ⟨hbij_adj'.1, hclosed_adj⟩
    obtain ⟨ξ, hξ1, hξ2⟩ :=
      ((ae_injective_transferMatrix_of_alphaBound_pos Λ J hJ A hA hα).and
        (ae_injective_transferMatrix_of_alphaBound_pos Λ J hJ (matrixAdjoint A)
          (betaBound_matrixAdjoint_lt_top Λ J hJ hA) hα_adj)).exists
    have hNM : N ≤ M := by
      have hfr := (transferMatrix Λ J hJ A ξ).toEuclideanLin.finrank_le_finrank_of_injective hξ1
      rwa [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hfr
    have hMN : M ≤ N := by
      have hfr :=
        (transferMatrix Λ J hJ (matrixAdjoint A) ξ).toEuclideanLin.finrank_le_finrank_of_injective
          hξ2
      rwa [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hfr
    have heq : M = N := le_antisymm hMN hNM
    refine ⟨heq, ?_⟩
    subst heq
    have hre : Matrix.reindex (finCongr rfl) (Equiv.refl (Fin M)) A = A := by ext i j; simp
    rw [hre]
    exact (bijective_matrixConvCLM_iff Λ J hJ A hA).mp hbij
  · rintro ⟨hMN, hdet⟩
    subst hMN
    have hre : Matrix.reindex (finCongr rfl) (Equiv.refl (Fin M)) A = A := by ext i j; simp
    rw [hre] at hdet
    exact (bijective_matrixConvCLM_iff Λ J hJ A hA).mpr hdet

end Invertibility

section Witness

private theorem ofReal_norm_eq_enorm {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

/-- First standard basis generator of `stdLattice2`. -/
@[expose] def stdE0 : stdLattice2 :=
  ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, Submodule.subset_span ⟨0, rfl⟩⟩

/-- Zeroth coordinate of `stdE0` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem stdE0_apply_zero : (stdE0 : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
  simp [stdE0, EuclideanSpace.basisFun_apply]

/-- First coordinate of `stdE0` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem stdE0_apply_one : (stdE0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
  simp [stdE0, EuclideanSpace.basisFun_apply]

private theorem coeFn_sympFourierSeries_single_std (v : stdLattice2) (a : ℂ) :
    (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew
        (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 v a) :
        LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[dualTorusMeasure stdLattice2 sympRot2]
      fun ξ ↦ a * latticeDualChar stdLattice2 sympRot2 sympRot2_skew v ξ := by
  classical
  rw [sympFourierSeries_single]
  filter_upwards [Lp.coeFn_smul a (latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew v),
    coeFn_latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew v] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private theorem coeFn_sympFourierSeries_zero_std :
    (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew
        (0 : lp (fun _ : stdLattice2 ↦ ℂ) 2) :
        LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[dualTorusMeasure stdLattice2 sympRot2]
      fun _ ↦ 0 := by
  rw [map_zero]
  exact (Lp.coeFn_zero ℂ 2 _).trans (ae_of_all _ fun _ ↦ rfl)

/-- Rectangular `3 × 2` convolution kernel over `stdLattice2`. -/
@[expose] def witnessRectKernel :
    Matrix (Fin 3) (Fin 2) (lp (fun _ : stdLattice2 ↦ ℂ) 2) :=
  let d0 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 0 1
  let d1 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 stdE0 1
  Matrix.of ![![d0, 0], ![0, d0], ![d1, 0]]

/-- Upper-triangular `2 × 2` invertible convolution kernel over `stdLattice2`. -/
@[expose] def witnessSquareIsoKernel :
    Matrix (Fin 2) (Fin 2) (lp (fun _ : stdLattice2 ↦ ℂ) 2) :=
  let d0 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 0 1
  let d1 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 stdE0 1
  Matrix.of ![![(2 : ℂ) • d1, d0], ![0, (3 : ℂ) • d0]]

/-- Singular `2 × 2` convolution kernel over `stdLattice2` with repeated rows. -/
@[expose] def witnessSingularKernel :
    Matrix (Fin 2) (Fin 2) (lp (fun _ : stdLattice2 ↦ ℂ) 2) :=
  let d0 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 0 1
  let d1 : lp (fun _ : stdLattice2 ↦ ℂ) 2 := lp.single 2 stdE0 1
  Matrix.of ![![d0, d1], ![d0, d1]]

/-- Concrete rectangular `3 × 2` witness on `stdLattice2` / `sympRot2`: bounded (`betaBound < ⊤`),
injective with closed range (`0 < alphaBound`, `IsUnit (𝒜.adjoint.comp 𝒜)`), and NOT
surjective. -/
private theorem witness_stdLattice2_rect :
    ∃ hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel < ⊤,
      0 < alphaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ∧
      Function.Injective (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA) ∧
      IsClosed (Set.range (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA)) ∧
      IsUnit ((matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA).adjoint.comp
        (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA)) ∧
      ¬ Function.Surjective
        (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA) := by
  have hae : ∀ᵐ ξ ∂(dualTorusMeasure stdLattice2 sympRot2),
      transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ =
        Matrix.of ![![1, 0], ![0, 1],
          ![latticeDualChar stdLattice2 sympRot2 sympRot2_skew stdE0 ξ, 0]] := by
    filter_upwards [coeFn_sympFourierSeries_single_std 0 1,
      coeFn_sympFourierSeries_single_std stdE0 1, coeFn_sympFourierSeries_zero_std]
      with ξ hξ0 hξ1 hξz
    ext i j
    fin_cases i <;> fin_cases j <;>
    · dsimp only [transferMatrix_apply, witnessRectKernel, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      first | exact hξz | exact (by simpa using hξ0) | exact (by simpa using hξ1)
  have hbound : ∀ᵐ ξ ∂(dualTorusMeasure stdLattice2 sympRot2),
      1 ≤ minGramEig (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ) ∧
      maxGramEig (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ) ≤ 2 := by
    filter_upwards [hae] with ξ hξ
    have hquad : ∀ x : EuclideanSpace ℂ (Fin 2),
        ‖x‖ ^ 2 ≤
          ‖(transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ).toEuclideanLin
            x‖ ^ 2 ∧
        ‖(transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ).toEuclideanLin
            x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := fun x ↦ by
      have hB :
          ‖(transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ).toEuclideanLin
            x‖ ^ 2 = 2 * ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
        rw [hξ, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero, zero_add, norm_mul,
          norm_latticeDualChar]
        ring
      have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      rw [hB, hx]
      exact ⟨by nlinarith [sq_nonneg ‖x 0‖], by nlinarith [sq_nonneg ‖x 1‖]⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv1, hveq⟩ := exists_unit_eigenvector_minGramEig
        (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ)
      have h1 := (hquad v).1
      rw [hv1, one_pow, hveq] at h1; exact h1
    · have hnorm :
          ‖transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ‖ ≤ √2 := by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
          le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact (hquad x).2)
            (by positivity)
      calc maxGramEig (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ξ)
          ≤ (√2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = 2 := Real.sq_sqrt (by norm_num)
  have hbeta_le : betaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel ≤ 2 :=
    essSup_le_of_ae_le _ (by
      filter_upwards [hbound] with ξ hξ
      simpa using ENNReal.ofReal_le_ofReal hξ.2)
  have hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel < ⊤ :=
    hbeta_le.trans_lt (by norm_num)
  have halpha_pos : 0 < alphaBound stdLattice2 sympRot2 sympRot2_skew witnessRectKernel :=
    lt_of_lt_of_le zero_lt_one (le_essInf_of_ae_le _
      (by filter_upwards [hbound] with ξ hξ; simpa using ENNReal.ofReal_le_ofReal hξ.1))
  obtain ⟨hinj, hclosed⟩ :=
    ((injective_and_isClosed_range_matrixConvCLM_tfae stdLattice2 sympRot2 sympRot2_skew
      witnessRectKernel hA).out 1 3).mpr halpha_pos
  have hisUnit := ((injective_and_isClosed_range_matrixConvCLM_tfae stdLattice2 sympRot2
    sympRot2_skew witnessRectKernel hA).out 2 3).mpr halpha_pos
  have hnsurj : ¬ Function.Surjective
      (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessRectKernel hA) := fun hsurj ↦ by
    obtain ⟨h32, _⟩ := (bijective_matrixConvCLM_fin_iff stdLattice2 sympRot2 sympRot2_skew
      (by norm_num) witnessRectKernel hA).mp ⟨hinj, hsurj⟩
    omega
  exact ⟨hA, halpha_pos, hinj, hclosed, hisUnit, hnsurj⟩

/-- Concrete square `2 × 2` isomorphism witness on `stdLattice2` / `sympRot2`. -/
private theorem witness_stdLattice2_square_iso :
    ∃ hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel < ⊤,
      0 < absDetBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel ∧
      Function.Bijective
        (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel hA) := by
  have hae : ∀ᵐ ξ ∂(dualTorusMeasure stdLattice2 sympRot2),
      transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel ξ =
        Matrix.of ![![2 * latticeDualChar stdLattice2 sympRot2 sympRot2_skew stdE0 ξ, 1],
          ![0, 3]] := by
    have h0 := coeFn_sympFourierSeries_single_std 0 1
    have h2 : (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew
        ((2 : ℂ) • lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 stdE0 1) :
        LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[dualTorusMeasure stdLattice2 sympRot2]
        fun ξ ↦ 2 * latticeDualChar stdLattice2 sympRot2 sympRot2_skew stdE0 ξ := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (2 : ℂ)
          (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew
            (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 stdE0 1)),
        coeFn_sympFourierSeries_single_std stdE0 1] with ξ hs he
      rw [hs, Pi.smul_apply, smul_eq_mul, he, one_mul]
    have h3 : (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew
        ((3 : ℂ) • lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 0 1) :
        LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[dualTorusMeasure stdLattice2 sympRot2]
        fun _ ↦ 3 := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (3 : ℂ)
          (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew
            (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 0 1)),
        h0] with ξ hs he
      rw [hs, Pi.smul_apply, smul_eq_mul, he, one_mul, latticeDualChar_zero]; simp
    filter_upwards [h0, h2, h3] with ξ hξ0 hξ2 hξ3
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [witnessSquareIsoKernel] using hξ2
    · simpa [witnessSquareIsoKernel] using hξ0
    · simp [witnessSquareIsoKernel]
    · simpa [witnessSquareIsoKernel] using hξ3
  have hbeta_le : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel ≤ 14 := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae] with ξ hξ
    have hsum :
        maxGramEig (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel ξ) ≤
          (14 : ℝ) := by
      refine (maxGramEig_le_sum_norm_sq _).trans ?_
      rw [hξ, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_mul, norm_latticeDualChar, mul_one]
      norm_num
    exact (ENNReal.ofReal_le_ofReal hsum).trans_eq (by norm_num)
  have hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel < ⊤ :=
    hbeta_le.trans_lt (by norm_num)
  have hdet_ge : 6 ≤ absDetBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel := by
    refine le_essInf_of_ae_le _ ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      sub_zero, ← ofReal_norm_eq_enorm, norm_mul, norm_latticeDualChar, mul_one]
    norm_num
  have hdet_pos : 0 < absDetBound stdLattice2 sympRot2 sympRot2_skew witnessSquareIsoKernel :=
    lt_of_lt_of_le (by norm_num) hdet_ge
  exact ⟨hA, hdet_pos, (bijective_matrixConvCLM_iff stdLattice2 sympRot2 sympRot2_skew
    witnessSquareIsoKernel hA).mpr hdet_pos⟩

/-- Concrete square `2 × 2` singular failure witness (`alphaBound = 0`) on `stdLattice2`. -/
private theorem witness_stdLattice2_singular :
    ∃ hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel < ⊤,
      alphaBound stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel = 0 ∧
      ¬ (Function.Injective
          (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel hA) ∧
        IsClosed (Set.range
          (matrixConvCLM stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel hA))) := by
  have hae : ∀ᵐ ξ ∂(dualTorusMeasure stdLattice2 sympRot2),
      transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel ξ =
        Matrix.of ![![1, latticeDualChar stdLattice2 sympRot2 sympRot2_skew stdE0 ξ],
          ![1, latticeDualChar stdLattice2 sympRot2 sympRot2_skew stdE0 ξ]] := by
    filter_upwards [coeFn_sympFourierSeries_single_std 0 1,
      coeFn_sympFourierSeries_single_std stdE0 1] with ξ hξ0 hξ1
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [witnessSingularKernel] using hξ0
    · simpa [witnessSingularKernel] using hξ1
    · simpa [witnessSingularKernel] using hξ0
    · simpa [witnessSingularKernel] using hξ1
  have hbeta_le : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel ≤ 4 := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [hae] with ξ hξ
    have hsum :
        maxGramEig (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel ξ) ≤
          (4 : ℝ) := by
      refine (maxGramEig_le_sum_norm_sq _).trans ?_
      rw [hξ, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_one, one_pow, norm_latticeDualChar]
      norm_num
    exact (ENNReal.ofReal_le_ofReal hsum).trans_eq (by norm_num)
  have hA : betaBound stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel < ⊤ :=
    hbeta_le.trans_lt (by norm_num)
  have halpha0 : alphaBound stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel = 0 := by
    refine alphaBound_eq_zero_of_ae stdLattice2 sympRot2 sympRot2_skew ?_
    filter_upwards [hae] with ξ hξ
    let v : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![-(latticeDualChar stdLattice2 sympRot2 sympRot2_skew stdE0 ξ), 1]
    have hv0 :
        (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel ξ).toEuclideanLin
          v = 0 := by
      ext i
      fin_cases i <;>
      · rw [hξ]; simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hv_norm : ‖v‖ ^ 2 = 2 := by
      dsimp only [v]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp; norm_num
    have hmin_le := norm_toEuclideanLin_sq_ge_minGramEig
      (transferMatrix stdLattice2 sympRot2 sympRot2_skew witnessSingularKernel ξ) v
    rw [hv_norm, hv0, norm_zero, zero_pow two_ne_zero] at hmin_le
    exact le_antisymm (by linarith) (minGramEig_nonneg _)
  refine ⟨hA, halpha0, fun h ↦ ?_⟩
  have hpos := ((injective_and_isClosed_range_matrixConvCLM_tfae stdLattice2 sympRot2
    sympRot2_skew witnessSingularKernel hA).out 1 3).mp h
  rw [halpha0] at hpos
  exact lt_irrefl 0 hpos

end Witness

end PaperLib.DiscreteConvolution
