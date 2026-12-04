/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.StoneApprox

/-!
# Non-Autonomous Unitary Propagators for Form-Bounded Families

This module constructs the two-parameter unitary propagator `LinearPMap.formTimeDepPropagator`
as the strong limit of `LinearPMap.piecewiseStone` and proves `thm:uo-form-tdprop`(1)–(2):
1. Unitarity, adjoint reversal `U(t, s)^* = U(s, t)`, and joint strong continuity on `ℝ × ℝ`.
2. Form-domain invariance `U(t, s)(Q) ⊆ Q` with the sharp exponential energy bound.
3. Chapman–Kolmogorov groupoid law `U(t, r) ∘ U(r, s) = U(t, s)`.

## Main declarations

* `LinearPMap.clampTime`, `LinearPMap.selfAdjoint_mem_domain_of_inner_le`,
  `LinearPMap.formTimeDepPropagator`, `LinearPMap.formTimeDepPropagator_apply`,
  `LinearPMap.tendsto_piecewiseStone_formTimeDepPropagator`,
  `LinearPMap.tendsto_piecewiseStone_formTimeDepPropagator_clamp`,
  `LinearPMap.formTimeDepPropagator_self`, `LinearPMap.norm_formTimeDepPropagator_apply`,
  `LinearPMap.norm_formTimeDepPropagator_le_one`, `LinearPMap.inner_formTimeDepPropagator`,
  `LinearPMap.formTimeDepPropagator_adjoint`,
  `LinearPMap.formTimeDepPropagator_adjoint_mul_self`,
  `LinearPMap.formTimeDepPropagator_mem_domain`,
  `LinearPMap.norm_refInvSqrt_formTimeDepPropagator_time_sub_le`,
  `LinearPMap.continuous_formTimeDepPropagator_apply`,
  `LinearPMap.formTimeDepPropagator_comp`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal Interval

namespace LinearPMap

section FormBoundedPropagator

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T₀ : H →ₗ.[ℂ] H} {hT₀ : IsSelfAdjoint T₀} {hT₀_nn : T₀.IsNonnegative}
  {H_fam : ℝ → H →ₗ.[ℂ] H} {T μ c₁ c₂ L : ℝ}

/-- Clamp a real time parameter `t` to `[-T, T]`. -/
def clampTime (T t : ℝ) : ℝ := max (-T) (min T t)

theorem clampTime_def (T t : ℝ) : clampTime T t = max (-T) (min T t) := rfl

theorem clampTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    clampTime T t ∈ Icc (-T) T :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

@[simp] theorem neg_le_clampTime {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : -T ≤ clampTime T t :=
  (clampTime_mem_Icc hT t).1

@[simp] theorem clampTime_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampTime T t ≤ T :=
  (clampTime_mem_Icc hT t).2

@[simp] theorem clampTime_eq_self {T t : ℝ} (ht : t ∈ Icc (-T) T) : clampTime T t = t := by
  rw [clampTime_def, min_eq_right ht.2, max_eq_right ht.1]

theorem abs_clampTime_sub_le (T t₁ t₂ : ℝ) :
    |clampTime T t₁ - clampTime T t₂| ≤ |t₁ - t₂| := by
  have h1 : |min T t₁ - min T t₂| ≤ |t₁ - t₂| := by
    rcases le_total t₁ T with ht1 | ht1 <;> rcases le_total t₂ T with ht2 | ht2
    · rw [min_eq_right ht1, min_eq_right ht2]
    · rw [min_eq_right ht1, min_eq_left ht2, abs_of_nonpos (sub_nonpos.2 ht1),
        abs_of_nonpos (sub_nonpos.2 (ht1.trans ht2))]; linarith
    · rw [min_eq_left ht1, min_eq_right ht2, abs_of_nonneg (sub_nonneg.2 ht2),
        abs_of_nonneg (sub_nonneg.2 (ht2.trans ht1))]; linarith
    · rw [min_eq_left ht1, min_eq_left ht2, sub_self, abs_zero]; exact abs_nonneg _
  rcases le_total (-T) (min T t₁) with hm1 | hm1 <;>
    rcases le_total (-T) (min T t₂) with hm2 | hm2
  · rw [clampTime_def, clampTime_def, max_eq_right hm1, max_eq_right hm2]; exact h1
  · rw [clampTime_def, clampTime_def, max_eq_right hm1, max_eq_left hm2]
    calc |min T t₁ - (-T)| = min T t₁ - (-T) := abs_of_nonneg (sub_nonneg.2 hm1)
      _ ≤ min T t₁ - min T t₂ := by linarith
      _ ≤ |min T t₁ - min T t₂| := le_abs_self _
      _ ≤ |t₁ - t₂| := h1
  · rw [clampTime_def, clampTime_def, max_eq_left hm1, max_eq_right hm2]
    calc |(-T) - min T t₂| = min T t₂ - (-T) := by
          rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.2 hm2)
      _ ≤ min T t₁ - min T t₂ + 2 * (min T t₂ - min T t₁) := by linarith [hm1]
      _ = min T t₂ - min T t₁ := by ring
      _ ≤ |min T t₁ - min T t₂| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |t₁ - t₂| := h1
  · rw [clampTime_def, clampTime_def, max_eq_left hm1, max_eq_left hm2, sub_self, abs_zero]
    exact abs_nonneg _

theorem continuous_clampTime (T : ℝ) : Continuous (clampTime T) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- General Riesz–adjoint domain criterion for any self-adjoint operator `S : H →ₗ.[ℂ] H`: if
`‖⟪S z, y⟫_ℂ‖ ≤ M * ‖z‖` on `S.domain`, then `y ∈ S.domain` and `‖S y‖ ≤ M`. -/
theorem selfAdjoint_mem_domain_of_inner_le {S : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S)
    {y : H} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z : S.domain, ‖⟪S z, y⟫_ℂ‖ ≤ M * ‖(z : H)‖) :
    ∃ hy : y ∈ S.domain, ‖S ⟨y, hy⟩‖ ≤ M := by
  have hcont : Continuous ((innerₛₗ ℂ y).comp S.toFun) :=
    AddMonoidHomClass.continuous_of_bound ((innerₛₗ ℂ y).comp S.toFun) M fun z ↦ by
      change ‖⟪y, S z⟫_ℂ‖ ≤ M * ‖(z : H)‖
      rw [← inner_conj_symm, Complex.norm_conj]; exact hbd z
  have hy_adj : y ∈ S†.domain := (S.mem_adjoint_domain_iff y).2 hcont
  have hy : y ∈ S.domain := by rwa [LinearPMap.isSelfAdjoint_def.1 hS] at hy_adj
  refine ⟨hy, ?_⟩
  by_cases hSy : S ⟨y, hy⟩ = 0
  · rw [hSy, norm_zero]; exact hM
  · set w : H := S ⟨y, hy⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hSy
    have hall_x : ∀ x : H, ‖⟪x, w⟫_ℂ‖ ≤ M * ‖x‖ := fun x ↦ by
      have hcl : _root_.IsClosed {u : H | ‖⟪u, w⟫_ℂ‖ ≤ M * ‖u‖} :=
        isClosed_le ((continuous_id.inner continuous_const).norm)
          (continuous_const.mul continuous_norm)
      refine hcl.closure_subset_iff.2 (fun u hu ↦ ?_) (hS.dense_domain x)
      have hf : ⟪S ⟨u, hu⟩, y⟫_ℂ = ⟪u, w⟫_ℂ :=
        hS.isFormalAdjoint ⟨u, hu⟩ ⟨y, hy⟩
      change ‖⟪u, w⟫_ℂ‖ ≤ M * ‖u‖; rw [← hf]; exact hbd ⟨u, hu⟩
    have hww : ‖w‖ ^ 2 ≤ M * ‖w‖ := by
      have h1 := hall_x w
      rwa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact le_of_mul_le_mul_right (by simpa [sq] using hww) hw_pos

private lemma tendsto_piecewiseStone_clamp_exists
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (t s : ℝ) (x : H) :
    ∃ y : H, Tendsto (fun N : ℕ ↦
      piecewiseStone H_fam (clampTime T t) (clampTime T s) N x) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete <| cauchySeq_piecewiseStone_apply hfam
    (clampTime_mem_Icc hfam.T_pos.le t) (clampTime_mem_Icc hfam.T_pos.le s) x

/-- The **non-autonomous unitary propagator** `U(t, s)` generated by a form-bounded Lipschitz
self-adjoint family `H_fam` on `[-T, T]` (clamped outside `[-T, T]`), defined as the strong
limit of the piecewise-constant Stone approximants `piecewiseStone H_fam (clampTime T t)
(clampTime T s) N`. -/
def formTimeDepPropagator (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    (t s : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ limUnder atTop (fun N : ℕ ↦
        piecewiseStone H_fam (clampTime T t) (clampTime T s) N x)
      map_add' := fun x y ↦ by
        have hx := tendsto_nhds_limUnder (tendsto_piecewiseStone_clamp_exists hfam t s x)
        have hy := tendsto_nhds_limUnder (tendsto_piecewiseStone_clamp_exists hfam t s y)
        have hxy := tendsto_nhds_limUnder (tendsto_piecewiseStone_clamp_exists hfam t s (x + y))
        have hadd : Tendsto (fun N : ℕ ↦
            piecewiseStone H_fam (clampTime T t) (clampTime T s) N (x + y)) atTop
            (𝓝 (limUnder atTop (fun N : ℕ ↦
                piecewiseStone H_fam (clampTime T t) (clampTime T s) N x) +
              limUnder atTop (fun N : ℕ ↦
                piecewiseStone H_fam (clampTime T t) (clampTime T s) N y))) := by
          simpa only [ContinuousLinearMap.map_add] using hx.add hy
        exact tendsto_nhds_unique hxy hadd
      map_smul' := fun c x ↦ by
        have hx := tendsto_nhds_limUnder (tendsto_piecewiseStone_clamp_exists hfam t s x)
        have hcx := tendsto_nhds_limUnder (tendsto_piecewiseStone_clamp_exists hfam t s (c • x))
        have hsmul : Tendsto (fun N : ℕ ↦
            piecewiseStone H_fam (clampTime T t) (clampTime T s) N (c • x)) atTop
            (𝓝 (c • limUnder atTop (fun N : ℕ ↦
              piecewiseStone H_fam (clampTime T t) (clampTime T s) N x))) := by
          simpa only [ContinuousLinearMap.map_smul] using hx.const_smul c
        exact tendsto_nhds_unique hcx hsmul }
    1
    fun x ↦ by
      have hx := tendsto_nhds_limUnder (tendsto_piecewiseStone_clamp_exists hfam t s x)
      have hn : Tendsto (fun N : ℕ ↦
          ‖piecewiseStone H_fam (clampTime T t) (clampTime T s) N x‖) atTop
          (𝓝 ‖limUnder atTop (fun N : ℕ ↦
            piecewiseStone H_fam (clampTime T t) (clampTime T s) N x)‖) := hx.norm
      have hc : Tendsto (fun _ : ℕ ↦ ‖x‖) atTop (𝓝 ‖x‖) := tendsto_const_nhds
      rw [one_mul]
      change ‖limUnder atTop (fun N : ℕ ↦
        piecewiseStone H_fam (clampTime T t) (clampTime T s) N x)‖ ≤ ‖x‖
      rw [tendsto_nhds_unique (hn.congr fun N ↦ norm_piecewiseStone_apply _ _ _ _ _) hc]

theorem formTimeDepPropagator_apply
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (t s : ℝ) (x : H) :
    formTimeDepPropagator hfam t s x = limUnder atTop (fun N : ℕ ↦
      piecewiseStone H_fam (clampTime T t) (clampTime T s) N x) := rfl

theorem tendsto_piecewiseStone_formTimeDepPropagator_clamp
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (t s : ℝ) (x : H) :
    Tendsto (fun N : ℕ ↦ piecewiseStone H_fam (clampTime T t) (clampTime T s) N x) atTop
      (𝓝 (formTimeDepPropagator hfam t s x)) :=
  tendsto_nhds_limUnder (tendsto_piecewiseStone_clamp_exists hfam t s x)

theorem tendsto_piecewiseStone_formTimeDepPropagator
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) (x : H) :
    Tendsto (fun N : ℕ ↦ piecewiseStone H_fam t s N x) atTop
      (𝓝 (formTimeDepPropagator hfam t s x)) := by
  simpa only [clampTime_eq_self ht, clampTime_eq_self hs] using
    tendsto_piecewiseStone_formTimeDepPropagator_clamp hfam t s x

@[simp] theorem formTimeDepPropagator_self
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (s : ℝ) :
    formTimeDepPropagator hfam s s = 1 := by
  ext x
  have h1 := tendsto_piecewiseStone_formTimeDepPropagator_clamp hfam s s x
  simp only [piecewiseStone_self, one_apply_eq_self] at h1 ⊢
  exact tendsto_nhds_unique h1 tendsto_const_nhds

@[simp] theorem norm_formTimeDepPropagator_apply
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (t s : ℝ) (x : H) :
    ‖formTimeDepPropagator hfam t s x‖ = ‖x‖ := by
  have h1 := (tendsto_piecewiseStone_formTimeDepPropagator_clamp hfam t s x).norm
  exact tendsto_nhds_unique (h1.congr fun N ↦ norm_piecewiseStone_apply _ _ _ _ _)
    tendsto_const_nhds

theorem norm_formTimeDepPropagator_le_one
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (t s : ℝ) :
    ‖formTimeDepPropagator hfam t s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_formTimeDepPropagator_apply]

@[simp] theorem inner_formTimeDepPropagator
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    (t s : ℝ) (x y : H) :
    ⟪formTimeDepPropagator hfam t s x, formTimeDepPropagator hfam t s y⟫_ℂ = ⟪x, y⟫_ℂ :=
  LinearIsometry.inner_map_map
    { toLinearMap := (formTimeDepPropagator hfam t s).toLinearMap
      norm_map' := norm_formTimeDepPropagator_apply hfam t s } x y

theorem formTimeDepPropagator_adjoint
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    (formTimeDepPropagator hfam t s).adjoint = formTimeDepPropagator hfam s t := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos
  have hL := hfam.L_nonneg; have hT := hfam.T_pos
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  have hQ (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
      (formTimeDepPropagator hfam t s).adjoint (u : H) =
        formTimeDepPropagator hfam s t (u : H) := by
    set w : H :=
      ((formTimeDepPropagator hfam t s).adjoint - formTimeDepPropagator hfam s t) (u : H)
    have hRA_zero : refInvSqrt T₀ hT₀ w = 0 := by
      refine ext_inner_left ℂ fun z ↦ ?_
      rw [inner_zero_right]
      have hLHS : Tendsto (fun N : ℕ ↦
          ⟪z, refInvSqrt T₀ hT₀ (((piecewiseStone H_fam t s N).adjoint -
            piecewiseStone H_fam s t N) (u : H))⟫_ℂ)
          atTop (𝓝 ⟪z, refInvSqrt T₀ hT₀ w⟫_ℂ) := by
        have hlim : Tendsto (fun N : ℕ ↦
            ⟪refInvSqrt T₀ hT₀ z, ((piecewiseStone H_fam t s N).adjoint -
              piecewiseStone H_fam s t N) (u : H)⟫_ℂ)
            atTop (𝓝 ⟪refInvSqrt T₀ hT₀ z, w⟫_ℂ) := by
          have h1 : Tendsto (fun N : ℕ ↦
              ⟪piecewiseStone H_fam t s N (refInvSqrt T₀ hT₀ z), (u : H)⟫_ℂ) atTop
              (𝓝 ⟪formTimeDepPropagator hfam t s (refInvSqrt T₀ hT₀ z), (u : H)⟫_ℂ) :=
            (tendsto_piecewiseStone_formTimeDepPropagator hfam ht hs _).inner tendsto_const_nhds
          have h2 : Tendsto (fun N : ℕ ↦
              ⟪refInvSqrt T₀ hT₀ z, piecewiseStone H_fam s t N (u : H)⟫_ℂ) atTop
              (𝓝 ⟪refInvSqrt T₀ hT₀ z, formTimeDepPropagator hfam s t (u : H)⟫_ℂ) :=
            tendsto_const_nhds.inner (tendsto_piecewiseStone_formTimeDepPropagator hfam hs ht _)
          have heq_lim :
              ⟪formTimeDepPropagator hfam t s (refInvSqrt T₀ hT₀ z), (u : H)⟫_ℂ -
                ⟪refInvSqrt T₀ hT₀ z, formTimeDepPropagator hfam s t (u : H)⟫_ℂ =
                ⟪refInvSqrt T₀ hT₀ z, w⟫_ℂ := by
            simp only [w, _root_.sub_apply, inner_sub_right,
              ContinuousLinearMap.adjoint_inner_right]
          rw [← heq_lim]
          refine (h1.sub h2).congr fun N ↦ ?_
          simp only [_root_.sub_apply, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
        have hs0 : ⟪refInvSqrt T₀ hT₀ z, w⟫_ℂ = ⟪z, refInvSqrt T₀ hT₀ w⟫_ℂ :=
          (isSelfAdjoint_refInvSqrt hT₀).isSymmetric z w
        rw [← hs0]
        exact hlim.congr fun N ↦ (isSelfAdjoint_refInvSqrt hT₀).isSymmetric z _
      have hnorm0 : Tendsto (fun N : ℕ ↦
          ‖⟪z, refInvSqrt T₀ hT₀ (((piecewiseStone H_fam t s N).adjoint -
            piecewiseStone H_fam s t N) (u : H))⟫_ℂ‖) atTop (𝓝 0) := by
        set C : ℝ := ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
          |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖
        have hinv0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hC0 : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hinv0
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC0
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.1 hN
        have hb := norm_refInvSqrt_piecewiseStone_adjoint_sub_le hfam ht hs hN0 u
        calc ‖⟪z, refInvSqrt T₀ hT₀ (((piecewiseStone H_fam t s N).adjoint -
                piecewiseStone H_fam s t N) (u : H))⟫_ℂ‖
            ≤ ‖z‖ * ‖refInvSqrt T₀ hT₀ (((piecewiseStone H_fam t s N).adjoint -
                piecewiseStone H_fam s t N) (u : H))‖ := norm_inner_le_norm _ _
          _ ≤ ‖z‖ * (((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
                (N : ℝ)⁻¹ * |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) :=
              mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = C * (N : ℝ)⁻¹ := by dsimp only [C]; ring
      exact norm_eq_zero.1 (tendsto_nhds_unique hLHS.norm hnorm0)
    have hw0 : w = 0 := by
      have h_eq := rpow_half_refInvSqrt_apply hT₀ hT₀_nn w
      have hz : (⟨refInvSqrt T₀ hT₀ w, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn w⟩ :
          (refFormHalf T₀ hT₀ hT₀_nn).domain) = 0 := Subtype.ext hRA_zero
      rw [hz, LinearPMap.map_zero] at h_eq
      exact h_eq.symm
    exact sub_eq_zero.1 hw0
  ext x
  have hcl : _root_.IsClosed {u : H |
      (formTimeDepPropagator hfam t s).adjoint u = formTimeDepPropagator hfam s t u} :=
    isClosed_eq (formTimeDepPropagator hfam t s).adjoint.continuous
      (formTimeDepPropagator hfam s t).continuous
  exact hcl.closure_subset_iff.2 (fun u hu ↦ hQ ⟨u, hu⟩) (hS.dense_domain x)

@[simp] theorem formTimeDepPropagator_adjoint_mul_self
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (t s : ℝ) :
    (formTimeDepPropagator hfam t s).adjoint ∘L formTimeDepPropagator hfam t s = 1 := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_formTimeDepPropagator, one_apply_eq_self]

/-- **Form-domain invariance and sharp exponential energy bound** (`thm:uo-form-tdprop(2)`). -/
theorem formTimeDepPropagator_mem_domain
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ∃ hmem : formTimeDepPropagator hfam t s (u : H) ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖refFormHalf T₀ hT₀ hT₀_nn ⟨formTimeDepPropagator hfam t s (u : H), hmem⟩‖ ≤
        Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * |t - s|) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  let S := refFormHalf T₀ hT₀ hT₀_nn
  have hS : IsSelfAdjoint S := by
    dsimp only [S]; rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  set M : ℝ := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * |t - s|) *
    ‖refFormHalf T₀ hT₀ hT₀_nn u‖
  refine mem_rpow_half_domain_of_inner_le hT₀ hT₀_nn (by positivity) fun z ↦ ?_
  have hlim : Tendsto (fun N : ℕ ↦ ⟪S z, piecewiseStone H_fam t s N (u : H)⟫_ℂ) atTop
      (𝓝 ⟪S z, formTimeDepPropagator hfam t s (u : H)⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_piecewiseStone_formTimeDepPropagator hfam ht hs (u : H))
  refine le_of_tendsto hlim.norm (Eventually.of_forall fun N ↦ ?_)
  obtain ⟨hmN, hEN⟩ := piecewiseStone_mem_form hfam ht hs N u
  have hfa : ⟪S z, piecewiseStone H_fam t s N (u : H)⟫_ℂ =
      ⟪(z : H), S ⟨piecewiseStone H_fam t s N (u : H), hmN⟩⟫_ℂ :=
    hS.isFormalAdjoint z ⟨piecewiseStone H_fam t s N (u : H), hmN⟩
  rw [hfa]
  calc ‖⟪(z : H), S ⟨piecewiseStone H_fam t s N (u : H), hmN⟩⟫_ℂ‖
      ≤ ‖(z : H)‖ * ‖S ⟨piecewiseStone H_fam t s N (u : H), hmN⟩‖ := norm_inner_le_norm _ _
    _ ≤ ‖(z : H)‖ * M := mul_le_mul_of_nonneg_left hEN (norm_nonneg _)
    _ = M * ‖(z : H)‖ := mul_comm _ _

/-- Uniform `R_A`-Lipschitz estimate for `formTimeDepPropagator hfam t s u` (`u ∈ Q`). -/
theorem norm_refInvSqrt_formTimeDepPropagator_time_sub_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    (t₁ t₂ s₁ s₂ : ℝ) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ ((formTimeDepPropagator hfam t₂ s₂ -
        formTimeDepPropagator hfam t₁ s₁) (u : H))‖ ≤
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * (L * (2 * T) + c₂ + μ)) *
        (|t₂ - t₁| + |s₂ - s₁|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hμ := hfam.μ_nonneg; have hT := hfam.T_pos
  have hlim : Tendsto (fun N : ℕ ↦ ‖refInvSqrt T₀ hT₀
      ((piecewiseStone H_fam (clampTime T t₂) (clampTime T s₂) N -
        piecewiseStone H_fam (clampTime T t₁) (clampTime T s₁) N) (u : H))‖) atTop
      (𝓝 ‖refInvSqrt T₀ hT₀ ((formTimeDepPropagator hfam t₂ s₂ -
        formTimeDepPropagator hfam t₁ s₁) (u : H))‖) :=
    ((refInvSqrt T₀ hT₀).continuous.tendsto _).comp
      ((tendsto_piecewiseStone_formTimeDepPropagator_clamp hfam t₂ s₂ (u : H)).sub
        (tendsto_piecewiseStone_formTimeDepPropagator_clamp hfam t₁ s₁ (u : H))) |>.norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hb := norm_refInvSqrt_piecewiseStone_time_sub_le hfam
    (clampTime_mem_Icc hT.le t₁) (clampTime_mem_Icc hT.le t₂)
    (clampTime_mem_Icc hT.le s₁) (clampTime_mem_Icc hT.le s₂) (Nat.pos_iff_ne_zero.1 hN) u
  refine hb.trans ?_
  have hct := abs_clampTime_sub_le T t₂ t₁
  have hcs := abs_clampTime_sub_le T s₂ s₁
  gcongr

/-- **Joint strong continuity** of `(t, s) ↦ formTimeDepPropagator hfam t s x` on `ℝ × ℝ`. -/
theorem continuous_formTimeDepPropagator_apply
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) (x : H) :
    Continuous (fun p : ℝ × ℝ ↦ formTimeDepPropagator hfam p.1 p.2 x) := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hμ := hfam.μ_nonneg; have hT := hfam.T_pos
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  have hQ (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
      Continuous (fun p : ℝ × ℝ ↦ formTimeDepPropagator hfam p.1 p.2 (u : H)) := by
    rw [Metric.continuous_iff]
    intro p₀ ε hε
    set M := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
    set K := (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * (L * (2 * T) + c₂ + μ)
    set B := 2 * M * K * (‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 + 1)
    have hB : 0 < B := by positivity
    refine ⟨ε ^ 2 / (2 * B), by positivity, fun p hp ↦ ?_⟩
    rw [dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
    have h1 := formTimeDepPropagator_mem_domain hfam
      (clampTime_mem_Icc hT.le p.1) (clampTime_mem_Icc hT.le p.2) u
    have h2 := formTimeDepPropagator_mem_domain hfam
      (clampTime_mem_Icc hT.le p₀.1) (clampTime_mem_Icc hT.le p₀.2) u
    have hp_eq (a b : ℝ) : formTimeDepPropagator hfam a b (u : H) =
        formTimeDepPropagator hfam (clampTime T a) (clampTime T b) (u : H) := by
      simp only [formTimeDepPropagator_apply, clampTime_eq_self (clampTime_mem_Icc hT.le _)]
    rw [← hp_eq p.1 p.2] at h1
    rw [← hp_eq p₀.1 p₀.2] at h2
    obtain ⟨hm1, hb1⟩ := h1
    obtain ⟨hm2, hb2⟩ := h2
    set w : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨(formTimeDepPropagator hfam p.1 p.2 - formTimeDepPropagator hfam p₀.1 p₀.2) (u : H),
        Submodule.sub_mem _ hm1 hm2⟩
    have hw_rpow : ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ≤ 2 * M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
      have hts1 : |clampTime T p.1 - clampTime T p.2| ≤ 2 * T := abs_le.2
        ⟨by linarith [(clampTime_mem_Icc hT.le p.1).1, (clampTime_mem_Icc hT.le p.2).2],
         by linarith [(clampTime_mem_Icc hT.le p.1).2, (clampTime_mem_Icc hT.le p.2).1]⟩
      have hts2 : |clampTime T p₀.1 - clampTime T p₀.2| ≤ 2 * T := abs_le.2
        ⟨by linarith [(clampTime_mem_Icc hT.le p₀.1).1, (clampTime_mem_Icc hT.le p₀.2).2],
         by linarith [(clampTime_mem_Icc hT.le p₀.1).2, (clampTime_mem_Icc hT.le p₀.2).1]⟩
      have hsub : refFormHalf T₀ hT₀ hT₀_nn w =
          refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm1⟩ - refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm2⟩ :=
        (refFormHalf T₀ hT₀ hT₀_nn).map_sub ⟨_, hm1⟩ ⟨_, hm2⟩
      have he1 : Real.exp ((L / (2 * c₁)) * |clampTime T p.1 - clampTime T p.2|) ≤
          Real.exp ((L / (2 * c₁)) * (2 * T)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts1 (by positivity))
      have he2 : Real.exp ((L / (2 * c₁)) * |clampTime T p₀.1 - clampTime T p₀.2|) ≤
          Real.exp ((L / (2 * c₁)) * (2 * T)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts2 (by positivity))
      rw [hsub]
      calc ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm1⟩ - refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm2⟩‖
          ≤ ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm1⟩‖ +
              ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm2⟩‖ := norm_sub_le _ _
        _ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ + M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
            dsimp only [M]
            exact add_le_add (hb1.trans (by gcongr)) (hb2.trans (by gcongr))
        _ = 2 * M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by ring
    have hinterp := norm_sq_le_norm_refInvSqrt_mul_rpow_half hT₀ hT₀_nn w
    have hRA := norm_refInvSqrt_formTimeDepPropagator_time_sub_le hfam p₀.1 p.1 p₀.2 p.2 u
    rw [Prod.dist_eq] at hp
    have hdist1 : |p.1 - p₀.1| < ε ^ 2 / (2 * B) := (le_max_left _ _).trans_lt hp
    have hdist2 : |p.2 - p₀.2| < ε ^ 2 / (2 * B) := (le_max_right _ _).trans_lt hp
    have hsum_d : |p.1 - p₀.1| + |p.2 - p₀.2| < ε ^ 2 / B := by
      calc |p.1 - p₀.1| + |p.2 - p₀.2|
          < ε ^ 2 / (2 * B) + ε ^ 2 / (2 * B) := add_lt_add hdist1 hdist2
        _ = ε ^ 2 / B := by field_simp; ring
    have hsq_le : ‖(w : H)‖ ^ 2 ≤ B * (|p.1 - p₀.1| + |p.2 - p₀.2|) := by
      refine hinterp.trans ((mul_le_mul hRA hw_rpow (norm_nonneg _) (by positivity)).trans ?_)
      have hsq_u : ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 ≤
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 + 1 := by linarith
      calc (K * (|p.1 - p₀.1| + |p.2 - p₀.2|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) *
            (2 * M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖)
          = 2 * M * K * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 *
              (|p.1 - p₀.1| + |p.2 - p₀.2|) := by ring
        _ ≤ B * (|p.1 - p₀.1| + |p.2 - p₀.2|) := by dsimp only [B]; gcongr
    exact hsq_le.trans_lt
      ((mul_lt_mul_of_pos_left hsum_d hB).trans_eq (mul_div_cancel₀ _ hB.ne'))
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  obtain ⟨u_val, hu_dom, hu_dist⟩ := Metric.mem_closure_iff.1 (hS.dense_domain x) (ε / 3)
    (by linarith)
  obtain ⟨δ, hδ, hQu⟩ :=
    Metric.continuous_iff.1 (hQ ⟨u_val, hu_dom⟩) p₀ (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  have h1 : ‖formTimeDepPropagator hfam p.1 p.2 x -
      formTimeDepPropagator hfam p.1 p.2 u_val‖ < ε / 3 := by
    rw [← ContinuousLinearMap.map_sub, norm_formTimeDepPropagator_apply, ← dist_eq_norm]
    exact hu_dist
  have h2 : ‖formTimeDepPropagator hfam p₀.1 p₀.2 x -
      formTimeDepPropagator hfam p₀.1 p₀.2 u_val‖ < ε / 3 := by
    rw [← ContinuousLinearMap.map_sub, norm_formTimeDepPropagator_apply, ← dist_eq_norm]
    exact hu_dist
  have h3 := hQu p hp
  rw [dist_eq_norm] at h3 ⊢
  calc ‖formTimeDepPropagator hfam p.1 p.2 x - formTimeDepPropagator hfam p₀.1 p₀.2 x‖
      = ‖(formTimeDepPropagator hfam p.1 p.2 x - formTimeDepPropagator hfam p.1 p.2 u_val) +
          (formTimeDepPropagator hfam p.1 p.2 u_val -
            formTimeDepPropagator hfam p₀.1 p₀.2 u_val) -
          (formTimeDepPropagator hfam p₀.1 p₀.2 x -
            formTimeDepPropagator hfam p₀.1 p₀.2 u_val)‖ := by congr 1; abel
    _ ≤ ‖formTimeDepPropagator hfam p.1 p.2 x - formTimeDepPropagator hfam p.1 p.2 u_val‖ +
          ‖formTimeDepPropagator hfam p.1 p.2 u_val -
            formTimeDepPropagator hfam p₀.1 p₀.2 u_val‖ +
          ‖formTimeDepPropagator hfam p₀.1 p₀.2 x -
            formTimeDepPropagator hfam p₀.1 p₀.2 u_val‖ := by
          linarith [norm_sub_le
            ((formTimeDepPropagator hfam p.1 p.2 x - formTimeDepPropagator hfam p.1 p.2 u_val) +
              (formTimeDepPropagator hfam p.1 p.2 u_val -
                formTimeDepPropagator hfam p₀.1 p₀.2 u_val))
            (formTimeDepPropagator hfam p₀.1 p₀.2 x - formTimeDepPropagator hfam p₀.1 p₀.2 u_val),
            norm_add_le
              (formTimeDepPropagator hfam p.1 p.2 x - formTimeDepPropagator hfam p.1 p.2 u_val)
              (formTimeDepPropagator hfam p.1 p.2 u_val -
                formTimeDepPropagator hfam p₀.1 p₀.2 u_val)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private noncomputable def movingErrorFactor (c₁ c₂ L T : ℝ) : ℝ :=
  2 * (Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))) *
    ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T))

private lemma movingErrorFactor_nonneg {c₁ c₂ L T : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L) (hT : 0 < T) :
    0 ≤ movingErrorFactor c₁ c₂ L T := by
  unfold movingErrorFactor; positivity

private lemma piecewiseStone_sub_formTimeDepPropagator_norm_sq_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {a b : ℝ} (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) (k : ℕ)
    (hk0_eq : k = 0 → a = b) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖piecewiseStone H_fam a b k (u : H) - formTimeDepPropagator hfam a b (u : H)‖ ^ 2 ≤
      movingErrorFactor c₁ c₂ L T * (if k = 0 then 0 else (k : ℝ)⁻¹ * |a - b|) *
        ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg; have hT := hfam.T_pos
  set M : ℝ := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T))
  set K : ℝ := (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)
  have hM_nn : 0 ≤ M := by positivity
  have hK_nn : 0 ≤ K := by positivity
  by_cases hk0 : k = 0
  · rw [hk0, piecewiseStone_zero, one_apply_eq_self, hk0_eq hk0,
      formTimeDepPropagator_self, one_apply_eq_self, sub_self, norm_zero, zero_pow two_ne_zero,
      ite_eq_left rfl, mul_zero, zero_mul]
  · simp only [ite_eq_right hk0]
    obtain ⟨hm1, hb1⟩ := piecewiseStone_mem_form hfam ha hb k u
    obtain ⟨hm2, hb2⟩ := formTimeDepPropagator_mem_domain hfam ha hb u
    set w : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨piecewiseStone H_fam a b k (u : H) - formTimeDepPropagator hfam a b (u : H),
        Submodule.sub_mem _ hm1 hm2⟩
    have habs : |a - b| ≤ 2 * T :=
      abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    have hexp : Real.exp ((L / (2 * c₁)) * |a - b|) ≤
        Real.exp ((L / (2 * c₁)) * (2 * T)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habs (by positivity))
    have hw_rpow : ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ≤
        2 * M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
      have hsub : refFormHalf T₀ hT₀ hT₀_nn w =
          refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm1⟩ - refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm2⟩ :=
        (refFormHalf T₀ hT₀ hT₀_nn).map_sub ⟨_, hm1⟩ ⟨_, hm2⟩
      rw [hsub]
      calc ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm1⟩ - refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm2⟩‖
          ≤ ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm1⟩‖ +
              ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm2⟩‖ := norm_sub_le _ _
        _ ≤ M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ + M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
            dsimp only [M]
            exact add_le_add (hb1.trans (by gcongr)) (hb2.trans (by gcongr))
        _ = 2 * M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by ring
    have hinv0 : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim_RA : Tendsto (fun m : ℕ ↦ ‖refInvSqrt T₀ hT₀
        ((piecewiseStone H_fam a b k - piecewiseStone H_fam a b m) (u : H))‖) atTop
        (𝓝 ‖refInvSqrt T₀ hT₀ (w : H)‖) :=
      ((refInvSqrt T₀ hT₀).continuous.tendsto _).comp
        (tendsto_const_nhds.sub
          (tendsto_piecewiseStone_formTimeDepPropagator hfam ha hb (u : H))) |>.norm
    have hlim_rhs : Tendsto (fun m : ℕ ↦
        K * ((k : ℝ)⁻¹ + (m : ℝ)⁻¹) * |a - b| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) atTop
        (𝓝 (K * ((k : ℝ)⁻¹ + 0) * |a - b| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖)) :=
      ((((tendsto_const_nhds (x := (k : ℝ)⁻¹)).add hinv0).const_mul K).mul_const
        |a - b|).mul_const ‖refFormHalf T₀ hT₀ hT₀_nn u‖
    have hRA : ‖refInvSqrt T₀ hT₀ (w : H)‖ ≤
        K * ((k : ℝ)⁻¹ * |a - b|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
      have hbd := le_of_tendsto_of_tendsto hlim_RA hlim_rhs (by
        filter_upwards [eventually_ge_atTop 1] with m hm1
        exact norm_refInvSqrt_piecewiseStone_sub_le hfam ha hb hk0
          (Nat.pos_iff_ne_zero.1 hm1) u)
      rw [add_zero] at hbd
      exact hbd.trans_eq (by ring)
    have hinterp := norm_sq_le_norm_refInvSqrt_mul_rpow_half hT₀ hT₀_nn w
    have hmul_le : ‖refInvSqrt T₀ hT₀ (w : H)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ≤
        (K * ((k : ℝ)⁻¹ * |a - b|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) *
          (2 * M * ‖refFormHalf T₀ hT₀ hT₀_nn u‖) :=
      mul_le_mul hRA hw_rpow (norm_nonneg _) (by positivity)
    exact hinterp.trans (hmul_le.trans_eq (by
      rw [movingErrorFactor]; dsimp only [M, K]; ring))

private lemma tendsto_piecewiseStone_sub_moving_zero
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {D : ℝ} (hD : 0 ≤ D) (a_seq b_seq : ℕ → ℝ) (k : ℕ → ℕ)
    (ha_mem : ∀ n ≥ 1, a_seq n ∈ Icc (-T) T) (hb_mem : ∀ n ≥ 1, b_seq n ∈ Icc (-T) T)
    (hk0_eq : ∀ n ≥ 1, k n = 0 → a_seq n = b_seq n)
    (hkm : ∀ n ≥ 1, k n ≠ 0 → (k n : ℝ)⁻¹ * |a_seq n - b_seq n| ≤ D / (n : ℝ))
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    Tendsto (fun n : ℕ ↦
      piecewiseStone H_fam (a_seq n) (b_seq n) (k n) (u : H) -
        formTimeDepPropagator hfam (a_seq n) (b_seq n) (u : H)) atTop (𝓝 0) := by
  have hC := movingErrorFactor_nonneg hfam.c₁_pos hfam.c₂_pos hfam.L_nonneg hfam.T_pos
  set A : ℝ := movingErrorFactor c₁ c₂ L T * D * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2
  have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsq0 : Tendsto (fun n : ℕ ↦ A * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := A)).mul hinv0
    rw [mul_zero] at hmul
    exact hmul
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      ‖piecewiseStone H_fam (a_seq n) (b_seq n) (k n) (u : H) -
        formTimeDepPropagator hfam (a_seq n) (b_seq n) (u : H)‖ ^ 2 ≤ A * (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hbd := piecewiseStone_sub_formTimeDepPropagator_norm_sq_le hfam (ha_mem n hn)
      (hb_mem n hn) (k n) (hk0_eq n hn) u
    have hstep : (if k n = 0 then (0 : ℝ) else (k n : ℝ)⁻¹ * |a_seq n - b_seq n|) ≤
        D * (n : ℝ)⁻¹ := by
      split_ifs with hk0
      · exact mul_nonneg hD (inv_nonneg.2 (Nat.cast_nonneg _))
      · exact (hkm n hn hk0).trans_eq (div_eq_mul_inv _ _)
    have h1 : movingErrorFactor c₁ c₂ L T *
          (if k n = 0 then (0 : ℝ) else (k n : ℝ)⁻¹ * |a_seq n - b_seq n|) ≤
        movingErrorFactor c₁ c₂ L T * (D * (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hstep hC
    have h2 : movingErrorFactor c₁ c₂ L T *
          (if k n = 0 then (0 : ℝ) else (k n : ℝ)⁻¹ * |a_seq n - b_seq n|) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 ≤
        movingErrorFactor c₁ c₂ L T * (D * (n : ℝ)⁻¹) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : movingErrorFactor c₁ c₂ L T * (D * (n : ℝ)⁻¹) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 = A * (n : ℝ)⁻¹ := by
      dsimp only [A]; ring
    exact hbd.trans (h2.trans_eq h3)
  have hsq_tend : Tendsto (fun n : ℕ ↦
      ‖piecewiseStone H_fam (a_seq n) (b_seq n) (k n) (u : H) -
        formTimeDepPropagator hfam (a_seq n) (b_seq n) (u : H)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hle_ev hsq0
  have hrt : Tendsto (fun n : ℕ ↦ Real.sqrt
      (‖piecewiseStone H_fam (a_seq n) (b_seq n) (k n) (u : H) -
        formTimeDepPropagator hfam (a_seq n) (b_seq n) (u : H)‖ ^ 2)) atTop (𝓝 0) := by
    have h0 := hsq_tend.sqrt
    rw [Real.sqrt_zero] at h0
    exact h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine hrt.congr fun n ↦ ?_
  rw [sub_zero, Real.sqrt_sq (norm_nonneg _)]

private lemma tendsto_piecewiseStone_moving_dom
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {a b D : ℝ} (hD : 0 ≤ D) (a_seq b_seq : ℕ → ℝ) (k : ℕ → ℕ)
    (ha_mem : ∀ n ≥ 1, a_seq n ∈ Icc (-T) T) (hb_mem : ∀ n ≥ 1, b_seq n ∈ Icc (-T) T)
    (ha_lim : Tendsto a_seq atTop (𝓝 a)) (hb_lim : Tendsto b_seq atTop (𝓝 b))
    (hk0_eq : ∀ n ≥ 1, k n = 0 → a_seq n = b_seq n)
    (hkm : ∀ n ≥ 1, k n ≠ 0 → (k n : ℝ)⁻¹ * |a_seq n - b_seq n| ≤ D / (n : ℝ))
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    Tendsto (fun n : ℕ ↦ piecewiseStone H_fam (a_seq n) (b_seq n) (k n) (u : H)) atTop
      (𝓝 (formTimeDepPropagator hfam a b (u : H))) := by
  have hdiff_lim := tendsto_piecewiseStone_sub_moving_zero hfam hD a_seq b_seq k
    ha_mem hb_mem hk0_eq hkm u
  rw [Metric.tendsto_atTop] at hdiff_lim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hdiff_lim (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1
    (continuous_formTimeDepPropagator_apply hfam (u : H)) (a, b) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 ha_lim δ hδ
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hb_lim δ hδ
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have h1 := hN₁ n hn1
  have hp_dist : dist (a_seq n, b_seq n) (a, b) < δ := by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨hN₂ n hn2, hN₃ n hn3⟩
  have h2 := hcont (a_seq n, b_seq n) hp_dist
  rw [dist_eq_norm, sub_zero] at h1
  rw [dist_eq_norm] at h2 ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (formTimeDepPropagator hfam (a_seq n) (b_seq n)
    (u : H)) _).trans_lt (add_lt_add h1 h2 |>.trans_eq (add_halves ε))

private lemma tendsto_piecewiseStone_moving
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {a b D : ℝ} (hD : 0 ≤ D) (a_seq b_seq : ℕ → ℝ) (k : ℕ → ℕ)
    (ha_mem : ∀ n ≥ 1, a_seq n ∈ Icc (-T) T) (hb_mem : ∀ n ≥ 1, b_seq n ∈ Icc (-T) T)
    (ha_lim : Tendsto a_seq atTop (𝓝 a)) (hb_lim : Tendsto b_seq atTop (𝓝 b))
    (hk0_eq : ∀ n ≥ 1, k n = 0 → a_seq n = b_seq n)
    (hkm : ∀ n ≥ 1, k n ≠ 0 → (k n : ℝ)⁻¹ * |a_seq n - b_seq n| ≤ D / (n : ℝ)) (x : H) :
    Tendsto (fun n : ℕ ↦ piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x) atTop
      (𝓝 (formTimeDepPropagator hfam a b x)) := by
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u_val, hu_dom, hu_dist⟩ := Metric.mem_closure_iff.1 (hS.dense_domain x) (ε / 3)
    (by linarith)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1
    (tendsto_piecewiseStone_moving_dom hfam hD a_seq b_seq k ha_mem hb_mem ha_lim hb_lim
      hk0_eq hkm ⟨u_val, hu_dom⟩) (ε / 3) (by linarith)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h1 : ‖piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x -
      piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val‖ < ε / 3 := by
    rw [← ContinuousLinearMap.map_sub, norm_piecewiseStone_apply, ← dist_eq_norm]; exact hu_dist
  have h2 :
      ‖formTimeDepPropagator hfam a b x - formTimeDepPropagator hfam a b u_val‖ < ε / 3 := by
    rw [← ContinuousLinearMap.map_sub, norm_formTimeDepPropagator_apply, ← dist_eq_norm]
    exact hu_dist
  have h3 := hN₀ n hn
  rw [dist_eq_norm] at h3 ⊢
  calc ‖piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x - formTimeDepPropagator hfam a b x‖
      ≤ ‖piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x -
            piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val‖ +
          ‖piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val -
            formTimeDepPropagator hfam a b u_val‖ +
          ‖formTimeDepPropagator hfam a b x - formTimeDepPropagator hfam a b u_val‖ := by
          rw [show piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x -
                formTimeDepPropagator hfam a b x =
              (piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x -
                piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val) +
              (piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val -
                formTimeDepPropagator hfam a b u_val) -
              (formTimeDepPropagator hfam a b x -
                formTimeDepPropagator hfam a b u_val) by abel]
          linarith [norm_sub_le
            ((piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x -
                piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val) +
              (piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val -
                formTimeDepPropagator hfam a b u_val))
            (formTimeDepPropagator hfam a b x - formTimeDepPropagator hfam a b u_val),
            norm_add_le
              (piecewiseStone H_fam (a_seq n) (b_seq n) (k n) x -
                piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val)
              (piecewiseStone H_fam (a_seq n) (b_seq n) (k n) u_val -
                formTimeDepPropagator hfam a b u_val)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma formTimeDepPropagator_comp_between
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t r s : ℝ} (ht : t ∈ Icc (-T) T) (_hr : r ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (hts : t ≠ s) (hr_bet : (r - s) / (t - s) ∈ Icc (0 : ℝ) 1) :
    formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r s =
      formTimeDepPropagator hfam t s := by
  set α : ℝ := (r - s) / (t - s)
  let kn : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * α)
  let rn : ℕ → ℝ := fun n ↦ s + ((kn n : ℝ) / (n : ℝ)) * (t - s)
  have hkn_le (n : ℕ) : kn n ≤ n := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hr_bet.1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg n) hr_bet.2)
  have hrn_mem (n : ℕ) (_ : 1 ≤ n) : rn n ∈ Icc (-T) T :=
    affine_mem_Icc ht hs (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast hkn_le n) (Nat.cast_nonneg n))
  have hrn_tendsto : Tendsto rn atTop (𝓝 r) := by
    have hdiff (n : ℕ) (hn : 1 ≤ n) : |rn n - r| ≤ |t - s| / (n : ℝ) := by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hr_eq : r = s + α * (t - s) := by dsimp only [α]; field_simp [sub_ne_zero.2 hts]; ring
      have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hr_bet.1)
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * α)
      have hα_bd : |((kn n : ℝ) / (n : ℝ)) - α| ≤ (n : ℝ)⁻¹ := by
        refine abs_le.2 ⟨?_, ?_⟩
        · rw [le_sub_iff_add_le]
          have h1 : α < (kn n : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ := by
            calc α = (n : ℝ)⁻¹ * ((n : ℝ) * α) := by field_simp [hn0.ne']
              _ < (n : ℝ)⁻¹ * ((kn n : ℝ) + 1) := mul_lt_mul_of_pos_left hlt (inv_pos.2 hn0)
              _ = (kn n : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
          linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hn0]
          nlinarith [inv_nonneg.2 hn0.le]
      have hsub_eq : rn n - r = (((kn n : ℝ) / (n : ℝ)) - α) * (t - s) := by
        dsimp only [rn]; rw [hr_eq]; ring
      rw [hsub_eq, abs_mul]
      exact (mul_le_mul_of_nonneg_right hα_bd (abs_nonneg _)).trans_eq (by ring)
    have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := |t - s|)).mul hinv0)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [Real.norm_eq_abs, div_eq_mul_inv] using hdiff n hn
  have hstep_split (n : ℕ) (hn : 1 ≤ n) :
      piecewiseStone H_fam t (rn n) (n - kn n) ∘L piecewiseStone H_fam (rn n) s (kn n) =
        piecewiseStone H_fam t s n := by
    have hn0 : n ≠ 0 := by omega
    by_cases hk0 : kn n = 0
    · have hr0 : rn n = s := by simp [rn, hk0]
      simp [hk0, hr0]; rfl
    · by_cases hkn : kn n = n
      · have hrn : rn n = t := by
          dsimp only [rn]; rw [hkn, div_self (Nat.cast_ne_zero.2 hn0), one_mul]; ring
        simp [hkn, hrn]; rfl
      · have hnk0 : n - kn n ≠ 0 := by have := hkn_le n; omega
        rw [piecewiseStone_of_ne_zero _ _ _ hnk0, piecewiseStone_of_ne_zero _ _ _ hk0,
          piecewiseStone_of_ne_zero _ _ _ hn0]
        have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
        have hk_pos : (kn n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
        have hnk_pos : ((n - kn n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hnk0
        have hnk_sub : (n : ℝ) - (kn n : ℝ) = ((n - kn n : ℕ) : ℝ) :=
          (Nat.cast_sub (hkn_le n)).symm
        have hsub_ne : (n : ℝ) - (kn n : ℝ) ≠ 0 := by rw [hnk_sub]; exact hnk_pos
        have hη1 : (rn n - s) / (kn n : ℝ) = (t - s) / (n : ℝ) := by
          dsimp only [rn]; field_simp [hn_pos, hk_pos]; ring
        have hη2 : (t - rn n) / ((n - kn n : ℕ) : ℝ) = (t - s) / (n : ℝ) := by
          dsimp only [rn]
          rw [← hnk_sub]; field_simp [hn_pos, hsub_ne]; ring
        rw [hη1, hη2]
        have hf1 : stoneStepChain H_fam (fun j ↦ rn n + ((j : ℝ) / ((n - kn n : ℕ) : ℝ)) *
              (t - rn n)) ((t - s) / (n : ℝ)) (n - kn n) =
            stoneStepChain H_fam (fun j ↦ s + (((kn n + j : ℕ) : ℝ) / (n : ℝ)) * (t - s))
              ((t - s) / (n : ℝ)) (n - kn n) := by
          refine stoneStepChain_congr H_fam _ fun j _ ↦ ?_
          dsimp only [rn]
          rw [← hnk_sub]; push_cast; field_simp [hn_pos, hsub_ne]; ring
        have hf2 : stoneStepChain H_fam (fun j ↦ s + ((j : ℝ) / (kn n : ℝ)) * (rn n - s))
              ((t - s) / (n : ℝ)) (kn n) =
            stoneStepChain H_fam (fun j ↦ s + ((j : ℝ) / (n : ℝ)) * (t - s))
              ((t - s) / (n : ℝ)) (kn n) := by
          refine stoneStepChain_congr H_fam _ fun j _ ↦ ?_
          dsimp only [rn]; field_simp [hn_pos, hk_pos]; ring
        rw [hf1, hf2, ← stoneStepChain_add H_fam
          (fun i ↦ s + ((i : ℝ) / (n : ℝ)) * (t - s)) ((t - s) / (n : ℝ)) (kn n) (n - kn n),
          Nat.add_sub_of_le (hkn_le n)]
  ext x
  have h1 : Tendsto (fun n : ℕ ↦ piecewiseStone H_fam (rn n) s (kn n) x) atTop
      (𝓝 (formTimeDepPropagator hfam r s x)) :=
    tendsto_piecewiseStone_moving hfam (D := |t - s|) (abs_nonneg _) rn (fun _ ↦ s) kn
      hrn_mem (fun _ _ ↦ hs) hrn_tendsto tendsto_const_nhds
      (fun n _ hk0 ↦ by simp [rn, hk0])
      (fun n hn hk0 ↦ by
        have hk_pos : (kn n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
        dsimp only [rn]
        rw [add_sub_cancel_left, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _)]
        have h_eq : (kn n : ℝ)⁻¹ * ((kn n : ℝ) / (n : ℝ) * |t - s|) = |t - s| / (n : ℝ) := by
          field_simp [hk_pos]
        exact h_eq.le)
      x
  have h2 : Tendsto (fun n : ℕ ↦
      piecewiseStone H_fam t (rn n) (n - kn n) (formTimeDepPropagator hfam r s x)) atTop
      (𝓝 (formTimeDepPropagator hfam t r (formTimeDepPropagator hfam r s x))) :=
    tendsto_piecewiseStone_moving hfam (D := |t - s|) (abs_nonneg _) (fun _ ↦ t) rn
      (fun n ↦ n - kn n) (fun _ _ ↦ ht) hrn_mem tendsto_const_nhds hrn_tendsto
      (fun n _ hnk0 ↦ by
        have hkn_eq : kn n = n := by have := hkn_le n; omega
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        dsimp only [rn]; rw [hkn_eq, div_self hn0, one_mul]; ring)
      (fun n hn hnk0 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hnk_pos : ((n - kn n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hnk0
        have hsub : t - rn n = (((n - kn n : ℕ) : ℝ) / (n : ℝ)) * (t - s) := by
          dsimp only [rn]; rw [Nat.cast_sub (hkn_le n)]; field_simp [hn0]; ring
        rw [hsub, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _)]
        have h_eq : ((n - kn n : ℕ) : ℝ)⁻¹ *
            (((n - kn n : ℕ) : ℝ) / (n : ℝ) * |t - s|) = |t - s| / (n : ℝ) := by
          field_simp [hnk_pos]
        exact h_eq.le)
      (formTimeDepPropagator hfam r s x)
  have hprod : Tendsto (fun n : ℕ ↦
      (piecewiseStone H_fam t (rn n) (n - kn n) ∘L piecewiseStone H_fam (rn n) s (kn n)) x)
      atTop (𝓝 (formTimeDepPropagator hfam t r (formTimeDepPropagator hfam r s x))) := by
    have hdiff0 : Tendsto (fun n : ℕ ↦
        piecewiseStone H_fam t (rn n) (n - kn n)
          (piecewiseStone H_fam (rn n) s (kn n) x - formTimeDepPropagator hfam r s x))
        atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [sub_zero, norm_piecewiseStone_apply])
        (tendsto_iff_norm_sub_tendsto_zero.1 h1)
    simpa only [zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_sub,
      sub_add_cancel] using hdiff0.add h2
  have hLHS : Tendsto (fun n : ℕ ↦ piecewiseStone H_fam t s n x) atTop
      (𝓝 (formTimeDepPropagator hfam t s x)) :=
    tendsto_piecewiseStone_formTimeDepPropagator hfam ht hs x
  exact tendsto_nhds_unique (hprod.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn; rw [hstep_split n hn])) hLHS

/-- **Chapman–Kolmogorov groupoid law** (`thm:uo-form-tdprop(1)`):
`U(t, r) ∘ U(r, s) = U(t, s)` for all `t, r, s ∈ [-T, T]`. -/
theorem formTimeDepPropagator_comp
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t r s : ℝ} (ht : t ∈ Icc (-T) T) (hr : r ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r s =
      formTimeDepPropagator hfam t s := by
  have hinv (a b : ℝ) (ha : a ∈ Icc (-T) T) (hb : b ∈ Icc (-T) T) :
      formTimeDepPropagator hfam a b ∘L formTimeDepPropagator hfam b a = 1 := by
    rw [← formTimeDepPropagator_adjoint hfam hb ha]
    exact formTimeDepPropagator_adjoint_mul_self hfam b a
  have hbet {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (ha : a ∈ Icc (-T) T)
      (hb : b ∈ Icc (-T) T) (hc : c ∈ Icc (-T) T) :
      formTimeDepPropagator hfam c b ∘L formTimeDepPropagator hfam b a =
        formTimeDepPropagator hfam c a := by
    rcases eq_or_ne c a with rfl | hca
    · have hba : b = c := le_antisymm hbc hab
      subst hba; simp; rfl
    · have hpos : 0 < c - a := sub_pos.2 (lt_of_le_of_ne (hab.trans hbc) hca.symm)
      exact formTimeDepPropagator_comp_between hfam hc hb ha hca
        ⟨div_nonneg (sub_nonneg.2 hab) hpos.le,
         (div_le_one hpos).2 (by linarith)⟩
  have hbet_rev {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (ha : a ∈ Icc (-T) T)
      (hb : b ∈ Icc (-T) T) (hc : c ∈ Icc (-T) T) :
      formTimeDepPropagator hfam a b ∘L formTimeDepPropagator hfam b c =
        formTimeDepPropagator hfam a c := by
    rw [← formTimeDepPropagator_adjoint hfam hb ha, ← formTimeDepPropagator_adjoint hfam hc hb,
      ← ContinuousLinearMap.adjoint_comp, hbet hab hbc ha hb hc,
      formTimeDepPropagator_adjoint hfam hc ha]
  rcases le_total s r with hsr | hrs <;> rcases le_total r t with hrt | htr <;>
    rcases le_total s t with hst | hts
  · exact hbet hsr hrt hs hr ht
  · have : s = t := le_antisymm (hsr.trans hrt) hts; subst this
    have : r = s := le_antisymm hrt hsr; subst this; simp; rfl
  · calc formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r s
        = formTimeDepPropagator hfam t r ∘L
            (formTimeDepPropagator hfam r t ∘L formTimeDepPropagator hfam t s) := by
          rw [hbet hst htr hs ht hr]
      _ = (formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r t) ∘L
            formTimeDepPropagator hfam t s := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = formTimeDepPropagator hfam t s := by rw [hinv t r ht hr]; rfl
  · calc formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r s
        = (formTimeDepPropagator hfam t s ∘L formTimeDepPropagator hfam s r) ∘L
            formTimeDepPropagator hfam r s := by rw [hbet_rev hts hsr ht hs hr]
      _ = formTimeDepPropagator hfam t s ∘L
            (formTimeDepPropagator hfam s r ∘L formTimeDepPropagator hfam r s) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = formTimeDepPropagator hfam t s := by rw [hinv s r hs hr]; rfl
  · calc formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r s
        = (formTimeDepPropagator hfam t s ∘L formTimeDepPropagator hfam s r) ∘L
            formTimeDepPropagator hfam r s := by rw [hbet hrs hst hr hs ht]
      _ = formTimeDepPropagator hfam t s ∘L
            (formTimeDepPropagator hfam s r ∘L formTimeDepPropagator hfam r s) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = formTimeDepPropagator hfam t s := by rw [hinv s r hs hr]; rfl
  · calc formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r s
        = formTimeDepPropagator hfam t r ∘L
            (formTimeDepPropagator hfam r t ∘L formTimeDepPropagator hfam t s) := by
          rw [hbet_rev hrt hts hr ht hs]
      _ = (formTimeDepPropagator hfam t r ∘L formTimeDepPropagator hfam r t) ∘L
            formTimeDepPropagator hfam t s := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = formTimeDepPropagator hfam t s := by rw [hinv t r ht hr]; rfl
  · have : s = t := le_antisymm hst (htr.trans hrs); subst this
    have : r = s := le_antisymm hrs htr; subst this; simp; rfl
  · exact hbet_rev htr hrs ht hr hs

end FormBoundedPropagator

end LinearPMap

end

