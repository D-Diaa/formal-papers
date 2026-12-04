module

public import PaperLib.Analysis.SingularSturmLiouville.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Singular Sturm–Liouville Wronskians, Time-Reversal Duality, and Dirichlet Spectral Theory

Carathéodory Lagrange identity, unit Wronskian, reality and simplicity of Dirichlet eigenvalues,
time-reversal duality, single-spectrum isospectral non-uniqueness, gauge non-uniqueness without mean
normalization, and exact unperturbed Dirichlet eigenvalues and norming constants for singular
Sturm–Liouville equations `-((y' - σ y))' - σ (y' - σ y) - σ² y = λ y` with `σ ∈ L²(0, l)`.

## Main declarations

- `SingularSturmLiouville.wronskian`, `SingularSturmLiouville.wronskian_sub_eq_mul_integral`,
  `SingularSturmLiouville.fund_wronskian_eq_one`: modified Wronskian
  `W(u, v)(x) = u(x) v^[1](x) - u^[1](x) v(x)`, Carathéodory Lagrange identity, and unit
  fundamental Wronskian `C_σ(x, λ) S_σ^[1](x, λ) - C_σ^[1](x, λ) S_σ(x, λ) = 1`.
- `SingularSturmLiouville.integral_fundS_norm_sq_pos`,
  `SingularSturmLiouville.im_eq_zero_of_fundS_eq_zero`: strict `L²(0, l)` positivity of `fundS`
  when `0 < l` and reality (`Im λ = 0`) of all complex zeros of `λ ↦ S_σ(l, λ)`.
- `SingularSturmLiouville.timeRevPotential`, `SingularSturmLiouville.memLp_timeRevPotential`,
  `SingularSturmLiouville.IsSturmLiouvilleSol.timeRev`,
  `SingularSturmLiouville.fundS_timeRevPotential_end`,
  `SingularSturmLiouville.fundC_eq_fundSQuasi_timeRevPotential`,
  `SingularSturmLiouville.fundC_timeRevPotential_eq_fundSQuasi`,
  `SingularSturmLiouville.IsDirichletEigenvalueSeq.timeRev`: time-reversed primitive potential
  `t ↦ -σ(l - t)`, reflection of Carathéodory solutions, and endpoint Wronskian duality.
- `SingularSturmLiouville.isospectral_step_not_ae_eq_add_const`,
  `SingularSturmLiouville.isospectral_step_counterexample`,
  `SingularSturmLiouville.isospectral_step_third_counterexample`,
  `SingularSturmLiouville.isospectral_step_midpoint_ae_eq_add_one`: Dirac step primitives on
  `(α, l]` with `α ∈ (0, l) \ {l / 2}` witnessing that a single Dirichlet spectrum does not
  determine `σ ∈ L²(0, l)` even modulo additive constants, contrasted with the symmetric midpoint
  `α = l / 2`.
- `SingularSturmLiouville.dirichletNormingConstant_pos`,
  `SingularSturmLiouville.deriv_fundS_mul_fundSQuasi_eq_integral_sq`,
  `SingularSturmLiouville.dirichletNormingConstant_coe_eq_deriv_mul_fundSQuasi`,
  `SingularSturmLiouville.dirichletNormingConstant_eq_re_deriv_mul_re_fundSQuasi`,
  `SingularSturmLiouville.deriv_fundS_ne_zero_of_eq_zero`,
  `SingularSturmLiouville.fundSQuasi_ne_zero_of_fundS_eq_zero`: strict positivity of Dirichlet
  norming constants, Wronskian–derivative identity, and simplicity of real Dirichlet eigenvalues.
- `SingularSturmLiouville.not_ae_eq_add_const_of_ne_zero`,
  `SingularSturmLiouville.gauge_shift_nonuniqueness`: gauge non-uniqueness of `(ν_n, β_n)` on
  `(0, l]` without mean normalization.
- `SingularSturmLiouville.isDirichletEigenvalueSeq_zero_potential`,
  `SingularSturmLiouville.not_isDirichletEigenvalueSeq_const_zero`,
  `SingularSturmLiouville.dirichletNormingConstant_zero_potential`: closed-form Dirichlet
  eigenvalues `((n + 1) π / l)²` and norming constants `l³ / (2 (n + 1)² π²)` for `σ = 0`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace SingularSturmLiouville

public section

/-! ### Modified Wronskian and Carathéodory Lagrange Identity -/

private lemma isFiniteMeasure_Ioc (l : ℝ) : IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {a b : ℝ}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma real_integral_mul_add_mul_eq_sub {l : ℝ} {f g f' g' : ℝ → ℝ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  let F (t : ℝ) : ℝ := f 0 + ∫ s in (0 : ℝ)..t, f' s
  let G (t : ℝ) : ℝ := g 0 + ∫ s in (0 : ℝ)..t, g' s
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 x :=
    ((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hf'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 x :=
    ((LipschitzWith.const (g 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hg'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hF_ac.integral_deriv_mul_eq_sub hG_ac
  have hF0 : F 0 = f 0 := by simp [F]
  have hG0 : G 0 = g 0 := by simp [G]
  rw [hF0, hG0] at hprod
  dsimp only [F, G] at hprod
  rw [(hf x hx).symm, (hg x hx).symm] at hprod
  rw [← hprod]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hf'.mono_set hsub).ae_hasDerivAt_integral,
    (hg'.mono_set hsub).ae_hasDerivAt_integral] with t hFt hGt ht
  have ht_u : t ∈ uIcc 0 x := uIoc_subset_uIcc ht
  have ht_I : t ∈ Icc 0 l := uIcc_of_le hl ▸ hsub ht_u
  rw [((hFt ht_u 0 left_mem_uIcc).const_add (f 0)).deriv,
    ((hGt ht_u 0 left_mem_uIcc).const_add (g 0)).deriv, (hf t ht_I).symm, (hg t ht_I).symm]

private lemma complex_integral_mul_add_mul_eq_sub {l : ℝ} {f g f' g' : ℝ → ℂ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hcont {u u' : ℝ → ℂ} (hu' : IntervalIntegrable u' volume 0 l)
      (hu : ∀ t ∈ Icc 0 l, u t = u 0 + ∫ s in (0 : ℝ)..t, u' s) : ContinuousOn u (uIcc 0 l) :=
    (continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' hu' left_mem_uIcc)).congr
      fun t ht ↦ hu t (uIcc_of_le hl ▸ ht)
  have hf_c := hcont hf' hf
  have hg_c := hcont hg' hg
  have hint := ((hf'.mul_continuousOn hg_c).add (hg'.continuousOn_mul hf_c)).mono_set hsub
  let P (L₁ L₂ : ℂ →L[ℝ] ℝ) (t : ℝ) : ℝ := L₁ (f' t) * L₂ (g t) + L₁ (f t) * L₂ (g' t)
  have hclm (L₁ L₂ : ℂ →L[ℝ] ℝ) :
      ∫ t in (0 : ℝ)..x, P L₁ L₂ t = L₁ (f x) * L₂ (g x) - L₁ (f 0) * L₂ (g 0) :=
    real_integral_mul_add_mul_eq_sub hl (intervalIntegrable_clm_comp L₁ hf')
      (intervalIntegrable_clm_comp L₂ hg')
      (fun t ht ↦ by
        rw [hf t ht, map_add, L₁.intervalIntegral_comp_comm
          (hf'.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)))])
      (fun t ht ↦ by
        rw [hg t ht, map_add, L₂.intervalIntegral_comp_comm
          (hg'.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ ht)))]) hx
  have hip (L₁ L₂ : ℂ →L[ℝ] ℝ) : IntervalIntegrable (P L₁ L₂) volume 0 x :=
    (((intervalIntegrable_clm_comp L₁ hf').mul_continuousOn
        (L₂.continuous.comp_continuousOn hg_c)).add
      ((intervalIntegrable_clm_comp L₂ hg').continuousOn_mul
        (L₁.continuous.comp_continuousOn hf_c))).mono_set hsub
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.reCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.reCLM t - P Complex.imCLM Complex.imCLM t by
          ext t; simp [P, Complex.mul_re]; ring,
      intervalIntegral.integral_sub (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_re]; ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint,
      show (fun t ↦ Complex.imCLM (f' t * g t + f t * g' t)) =
        fun t ↦ P Complex.reCLM Complex.imCLM t + P Complex.imCLM Complex.reCLM t by
          ext t; simp [P, Complex.mul_im]; ring,
      intervalIntegral.integral_add (hip _ _) (hip _ _), hclm, hclm]
    simp [Complex.mul_im]; ring

/-- Modified Wronskian `W(u, v)(x) = u(x) v^[1](x) - u^[1](x) v(x)` of two Sturm–Liouville
state-quasi-derivative pairs `(u, uQ)` and `(v, vQ)`. -/
def wronskian (u uQ v vQ : ℝ → ℂ) (x : ℝ) : ℂ :=
  u x * vQ x - uQ x * v x

theorem wronskian_def (u uQ v vQ : ℝ → ℂ) :
    wronskian u uQ v vQ = fun x ↦ u x * vQ x - uQ x * v x := by
  rfl

@[simp, grind =]
theorem wronskian_apply (u uQ v vQ : ℝ → ℂ) (x : ℝ) :
    wronskian u uQ v vQ x = u x * vQ x - uQ x * v x := by
  rfl

/-- Carathéodory Lagrange identity: for any two Carathéodory Sturm–Liouville solutions `(u, uQ)`
and `(v, vQ)` with potential `σ ∈ L²(0, l)` at spectral parameters `lam₁, lam₂ ∈ ℂ`, the modified
Wronskian increment on `[0, x]` (`x ∈ [0, l]`) equals `(lam₁ - lam₂) * ∫₀ˣ u(t) v(t) dt`. -/
theorem wronskian_sub_eq_mul_integral {l : ℝ} {σ : ℝ → ℝ} {lam₁ lam₂ : ℂ} {u uQ v vQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (hu : IsSturmLiouvilleSol l σ lam₁ u uQ) (hv : IsSturmLiouvilleSol l σ lam₂ v vQ)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    wronskian u uQ v vQ x - wronskian u uQ v vQ 0 =
      (lam₁ - lam₂) * ∫ t in (0 : ℝ)..x, u t * v t := by
  have hl := hu.nonneg_length
  have hu_c := hu.continuousOn
  have huQ_c := hu.continuousOn_quasi
  have hv_c := hv.continuousOn
  have hvQ_c := hv.continuousOn_quasi
  let fuQ (t : ℝ) : ℂ := -((σ t : ℂ) * uQ t + ((σ t : ℂ) ^ 2 + lam₁) * u t)
  let fvQ (t : ℝ) : ℂ := -((σ t : ℂ) * vQ t + ((σ t : ℂ) ^ 2 + lam₂) * v t)
  have hu' := hu.intervalIntegrable_drift hσ
  have hv' := hv.intervalIntegrable_drift hσ
  have huQ' : IntervalIntegrable fuQ volume 0 l := (hu.intervalIntegrable_quasiDrift hσ).neg
  have hvQ' : IntervalIntegrable fvQ volume 0 l := (hv.intervalIntegrable_quasiDrift hσ).neg
  have hp1 := complex_integral_mul_add_mul_eq_sub hl hu' hvQ' (fun t ht ↦ hu.eq_add_integral ht)
    (fun t ht ↦ by
      simp only [fvQ, intervalIntegral.integral_neg, ← sub_eq_add_neg]
      exact hv.quasi_eq_sub_integral ht) hx
  have hp2 := complex_integral_mul_add_mul_eq_sub hl huQ' hv'
    (fun t ht ↦ by
      simp only [fuQ, intervalIntegral.integral_neg, ← sub_eq_add_neg]
      exact hu.quasi_eq_sub_integral ht) (fun t ht ↦ hv.eq_add_integral ht) hx
  have hs := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  rw [show wronskian u uQ v vQ x - wronskian u uQ v vQ 0 =
      (u x * vQ x - u 0 * vQ 0) - (uQ x * v x - uQ 0 * v 0) by
        simp only [wronskian_apply]; ring,
    ← hp1, ← hp2, ← intervalIntegral.integral_sub
      (((hu'.mul_continuousOn (uIcc_of_le hl ▸ hvQ_c)).add
        (hvQ'.continuousOn_mul (uIcc_of_le hl ▸ hu_c))).mono_set hs)
      (((huQ'.mul_continuousOn (uIcc_of_le hl ▸ hv_c)).add
        (hv'.continuousOn_mul (uIcc_of_le hl ▸ huQ_c))).mono_set hs),
    show (fun t ↦ (((σ t : ℂ) * u t + uQ t) * vQ t + u t * fvQ t) -
        (fuQ t * v t + uQ t * ((σ t : ℂ) * v t + vQ t))) =
        fun t ↦ (lam₁ - lam₂) * (u t * v t) by
      ext t; simp only [fuQ, fvQ]; ring,
    intervalIntegral.integral_const_mul]

/-- The modified Wronskian of the canonical fundamental solutions `(fundC, fundCQuasi)` and
`(fundS, fundSQuasi)` is identically `1` on `[0, l]` for every `σ ∈ L²(0, l)` and `lam ∈ ℂ`. -/
theorem fund_wronskian_eq_one {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundC l σ x lam * fundSQuasi l σ x lam - fundCQuasi l σ x lam * fundS l σ x lam = 1 := by
  have h := wronskian_sub_eq_mul_integral hσ (isSturmLiouvilleSol_fundC hl hσ lam)
    (isSturmLiouvilleSol_fundS hl hσ lam) hx
  simp only [wronskian_apply, fundC_zero, fundSQuasi_zero, fundCQuasi_zero, fundS_zero,
    mul_one, mul_zero, sub_zero, sub_self, zero_mul] at h
  exact sub_eq_zero.mp h

/-! ### Strict `L²` Positivity and Reality of Complex Dirichlet Eigenvalues -/

/-- For `0 < l`, `σ ∈ L²(0, l)`, and every `lam ∈ ℂ`, the squared `L²` norm
`∫₀ˡ ‖fundS l σ t lam‖² dt` of the sine-type fundamental solution is strictly positive. -/
theorem integral_fundS_norm_sq_pos {l : ℝ} {σ : ℝ → ℝ} (hl : 0 < l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (lam : ℂ) :
    0 < ∫ t in (0 : ℝ)..l, ‖fundS l σ t lam‖ ^ 2 := by
  have hsol := isSturmLiouvilleSol_fundS hl.le hσ lam
  have hcS := hsol.continuousOn
  have hcSQ := hsol.continuousOn_quasi
  have hcont_sq : ContinuousOn (fun t ↦ ‖fundS l σ t lam‖ ^ 2) (Icc 0 l) :=
    (continuous_norm.comp_continuousOn hcS).pow 2
  refine intervalIntegral.integral_pos hl hcont_sq (fun _ _ ↦ sq_nonneg _) ?_
  by_contra hnone
  push Not at hnone
  have hS_zero : ∀ t ∈ Icc 0 l, fundS l σ t lam = 0 := fun t ht ↦
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm (hnone t ht) (sq_nonneg _)
  have hcSQ_re : ContinuousOn (fun t ↦ (fundSQuasi l σ t lam).re) (Icc 0 l) :=
    Complex.continuous_re.comp_continuousOn hcSQ
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (hcSQ_re 0 ⟨le_rfl, hl.le⟩).eventually
      (Ioi_mem_nhds (by simp : (0 : ℝ) < (fundSQuasi l σ 0 lam).re))
  let x : ℝ := min l (δ / 2)
  have hx_pos : 0 < x := lt_min hl (half_pos hδ)
  have hx_mem : x ∈ Icc 0 l := ⟨hx_pos.le, min_le_left _ _⟩
  have hSQ_zero : ∫ t in (0 : ℝ)..x, fundSQuasi l σ t lam = 0 := by
    have heq := hsol.eq_add_integral hx_mem
    rw [hS_zero x hx_mem, fundS_zero, zero_add] at heq
    have hcongr : ∫ t in (0 : ℝ)..x, ((σ t : ℂ) * fundS l σ t lam + fundSQuasi l σ t lam) =
        ∫ t in (0 : ℝ)..x, fundSQuasi l σ t lam :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have htI : t ∈ Icc 0 l :=
          ⟨(uIcc_of_le hx_pos.le ▸ ht).1, (uIcc_of_le hx_pos.le ▸ ht).2.trans hx_mem.2⟩
        rw [hS_zero t htI, mul_zero, zero_add]
    exact hcongr.symm.trans heq.symm
  have hre_zero : ∫ t in (0 : ℝ)..x, (fundSQuasi l σ t lam).re = 0 := by
    have hint_SQ : IntervalIntegrable (fun t ↦ fundSQuasi l σ t lam) volume 0 x :=
      (hcSQ.mono (uIcc_of_le hx_pos.le ▸ Icc_subset_Icc_right hx_mem.2)).intervalIntegrable
    have hre := congrArg Complex.re hSQ_zero
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_SQ] at hre
    simpa using hre
  have hre_pos : 0 < ∫ t in (0 : ℝ)..x, (fundSQuasi l σ t lam).re :=
    intervalIntegral.integral_pos hx_pos (hcSQ_re.mono (Icc_subset_Icc_right hx_mem.2))
      (fun t ht ↦ (hδ_prop (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
        exact ht.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)))
        ⟨ht.1.le, ht.2.trans hx_mem.2⟩).le) ⟨0, ⟨le_rfl, hx_pos.le⟩, by simp⟩
  linarith

/-- Every complex zero `lam` of `lam ↦ fundS l σ l lam` (`0 < l`, `σ ∈ L²(0, l)`) has zero
imaginary part (`lam.im = 0`). -/
theorem im_eq_zero_of_fundS_eq_zero {l : ℝ} {σ : ℝ → ℝ} (hl : 0 < l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {lam : ℂ}
    (hz : fundS l σ l lam = 0) : lam.im = 0 := by
  have hsol := isSturmLiouvilleSol_fundS hl.le hσ lam
  have hW := wronskian_sub_eq_mul_integral hσ hsol hsol.conj ⟨hl.le, le_rfl⟩
  simp only [wronskian_apply, fundS_zero, hz, map_zero, mul_zero, zero_mul, sub_self] at hW
  have hcont_sq : ContinuousOn (fun t ↦ ‖fundS l σ t lam‖ ^ 2) (Icc 0 l) :=
    (continuous_norm.comp_continuousOn hsol.continuousOn).pow 2
  rw [show (fun t ↦ fundS l σ t lam * starRingEnd ℂ (fundS l σ t lam)) =
      fun t ↦ ((‖fundS l σ t lam‖ ^ 2 : ℝ) : ℂ) by
        ext t
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq],
    show (∫ t in (0 : ℝ)..l, ((‖fundS l σ t lam‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ t in (0 : ℝ)..l, ‖fundS l σ t lam‖ ^ 2 : ℝ) : ℂ) by
        simpa using Complex.ofRealCLM.intervalIntegral_comp_comm
          (hcont_sq.intervalIntegrable_of_Icc hl.le)] at hW
  have him := congrArg Complex.im <|
    (mul_eq_zero.mp hW.symm).resolve_right
      (Complex.ofReal_ne_zero.mpr (integral_fundS_norm_sq_pos hl hσ lam).ne')
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
  linarith

/-! ### Time-Reversal Symmetry and Endpoint Wronskian Duality -/

/-- Time-reversed primitive potential `t ↦ -σ (l - t)` associated with `σ` on `[0, l]`,
reflecting the distributional potential `q = σ'` across `[0, l]`. -/
def timeRevPotential (l : ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -σ (l - t)

theorem timeRevPotential_def (l : ℝ) (σ : ℝ → ℝ) :
    timeRevPotential l σ = fun t ↦ -σ (l - t) := by
  rfl

@[simp, grind =]
theorem timeRevPotential_apply (l : ℝ) (σ : ℝ → ℝ) (t : ℝ) :
    timeRevPotential l σ t = -σ (l - t) := by
  rfl

/-- Time-reversal of potentials on `[0, l]` is an involution. -/
@[simp, grind =]
theorem timeRevPotential_timeRevPotential (l : ℝ) (σ : ℝ → ℝ) :
    timeRevPotential l (timeRevPotential l σ) = σ := by
  ext t; simp

/-- If `0 ≤ l` and `σ ∈ L²(0, l)`, then the time-reversed potential `timeRevPotential l σ` also
belongs to `L²(0, l)`. -/
theorem memLp_timeRevPotential {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    MemLp (timeRevPotential l σ) 2 (volume.restrict (Ioc 0 l)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ l - u) volume volume := by
    have h_neg : MeasurePreserving (fun u : ℝ ↦ -1 * u) volume volume :=
      ⟨measurable_const_mul (-1), by simpa using Real.map_volume_mul_left (a := -1) (by norm_num)⟩
    simpa [Function.comp_def, sub_eq_add_neg] using (measurePreserving_add_left volume l).comp h_neg
  have hσ_ind : MemLp ((Ioc 0 l).indicator σ) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hσ
  have hae : (fun t ↦ -(Ioc 0 l).indicator σ (l - t)) =ᵐ[volume.restrict (Ioc 0 l)]
      timeRevPotential l σ := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton l)] with t ht_ne ht
    have hne : t ≠ l := ht_ne
    have hmem : l - t ∈ Ioc 0 l := ⟨sub_pos.mpr (lt_of_le_of_ne ht.2 hne), sub_le_self l ht.1.le⟩
    simp only [timeRevPotential_apply, Set.indicator_of_mem hmem]
  have haesm : AEStronglyMeasurable (timeRevPotential l σ) (volume.restrict (Ioc 0 l)) :=
    ((hσ_ind.comp_measurePreserving hmp).restrict (Ioc 0 l)).neg.aestronglyMeasurable.congr hae
  have hsq_int : IntervalIntegrable (fun u ↦ (σ u) ^ 2) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr hσ.integrable_sq
  have hrev_int : IntervalIntegrable (fun t ↦ (timeRevPotential l σ t) ^ 2) volume 0 l := by
    simpa [timeRevPotential_apply, sub_self, sub_zero] using (hsq_int.comp_sub_left l).symm
  exact (memLp_two_iff_integrable_sq haesm).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp hrev_int)

private lemma integral_comp_sub_left_zero {l x : ℝ} {f : ℝ → ℂ} (hl : 0 ≤ l)
    (hf : IntervalIntegrable f volume 0 l) (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, f (l - t) =
      (∫ u in (0 : ℝ)..l, f u) - ∫ u in (0 : ℝ)..(l - x), f u := by
  have hx' : l - x ∈ uIcc 0 l := uIcc_of_le hl ▸ ⟨sub_nonneg.mpr hx.2, sub_le_self l hx.1⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc_left hx')) (hf.mono_set (uIcc_subset_uIcc_right hx'))
  rw [intervalIntegral.integral_comp_sub_left f l, sub_zero]
  linear_combination hsplit

/-- Time-reversal symmetry for Carathéodory Sturm–Liouville solutions: if `(y, yQ)` solves the
equation for `σ ∈ L²(0, l)` on `[0, l]`, then `(x ↦ y (l - x), x ↦ -yQ (l - x))` solves the
equation for `timeRevPotential l σ` at the same spectral parameter `lam`. -/
theorem IsSturmLiouvilleSol.timeRev {l : ℝ} {σ : ℝ → ℝ} {lam : ℂ} {y yQ : ℝ → ℂ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (h : IsSturmLiouvilleSol l σ lam y yQ) :
    IsSturmLiouvilleSol l (timeRevPotential l σ) lam
      (fun x ↦ y (l - x)) (fun x ↦ -yQ (l - x)) := by
  have hdrift := h.intervalIntegrable_drift hσ
  have hqdrift := h.intervalIntegrable_quasiDrift hσ
  obtain ⟨hl, hy, hyQ, heq, heqQ⟩ := isSturmLiouvilleSol_iff.mp h
  have hmaps : MapsTo (fun x ↦ l - x) (Icc 0 l) (Icc 0 l) :=
    fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self l hx.1⟩
  have hrev_cont : ContinuousOn (fun x : ℝ ↦ l - x) (Icc 0 l) :=
    (continuous_const.sub continuous_id).continuousOn
  refine isSturmLiouvilleSol_iff.mpr
    ⟨hl, hy.comp hrev_cont hmaps, (hyQ.comp hrev_cont hmaps).neg, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let f₁ (u : ℝ) : ℂ := (σ u : ℂ) * y u + yQ u
    have h1 := heq l ⟨hl, le_rfl⟩
    have h2 := heq (l - x) (hmaps hx)
    rw [show (fun t ↦ ((timeRevPotential l σ t : ℝ) : ℂ) * y (l - t) + -yQ (l - t)) =
        fun t ↦ -f₁ (l - t) by ext t; simp [f₁]; ring,
      intervalIntegral.integral_neg, integral_comp_sub_left_zero hl hdrift hx]
    simp only [sub_zero] at h1 h2 ⊢
    linear_combination h2 - h1
  · let f₂ (u : ℝ) : ℂ := (σ u : ℂ) * yQ u + ((σ u : ℂ) ^ 2 + lam) * y u
    have h1 := heqQ l ⟨hl, le_rfl⟩
    have h2 := heqQ (l - x) (hmaps hx)
    rw [show (fun t ↦ ((timeRevPotential l σ t : ℝ) : ℂ) * -yQ (l - t) +
          (((timeRevPotential l σ t : ℝ) : ℂ) ^ 2 + lam) * y (l - t)) =
        fun t ↦ f₂ (l - t) by ext t; simp [f₂],
      integral_comp_sub_left_zero hl hqdrift hx]
    simp only [sub_zero] at h1 h2 ⊢
    linear_combination h1 - h2

private lemma fundS_timeRevPotential_end_pair {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (lam : ℂ) :
    fundS l (timeRevPotential l σ) l lam = fundS l σ l lam ∧
      fundC l σ l lam = fundSQuasi l (timeRevPotential l σ) l lam := by
  have hσ_rev := memLp_timeRevPotential hl hσ
  have hsol_rev : IsSturmLiouvilleSol l σ lam
      (fun x ↦ fundS l (timeRevPotential l σ) (l - x) lam)
      (fun x ↦ -fundSQuasi l (timeRevPotential l σ) (l - x) lam) := by
    simpa using (isSturmLiouvilleSol_fundS hl hσ_rev lam).timeRev hσ_rev
  have hl_mem : l ∈ Icc 0 l := ⟨hl, le_rfl⟩
  have hlin₁ := eq_linear_comb_of_isSturmLiouvilleSol hσ hsol_rev hl_mem
  have hlin₂ := quasi_eq_linear_comb_of_isSturmLiouvilleSol hσ hsol_rev hl_mem
  simp only [sub_self, sub_zero, fundS_zero, fundSQuasi_zero] at hlin₁ hlin₂
  have hW := fund_wronskian_eq_one hl hσ hl_mem lam
  refine ⟨?_, ?_⟩
  · linear_combination
      -fundS l (timeRevPotential l σ) l lam * hW -
        fundSQuasi l σ l lam * hlin₁ + fundS l σ l lam * hlin₂
  · linear_combination
      fundSQuasi l (timeRevPotential l σ) l lam * hW +
        fundCQuasi l σ l lam * hlin₁ - fundC l σ l lam * hlin₂

/-- Endpoint symmetry of `fundS` under potential time-reversal: for `0 ≤ l` and `σ ∈ L²(0, l)`,
`fundS l (timeRevPotential l σ) l lam = fundS l σ l lam`. -/
theorem fundS_timeRevPotential_end {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (lam : ℂ) :
    fundS l (timeRevPotential l σ) l lam = fundS l σ l lam :=
  (fundS_timeRevPotential_end_pair hl hσ lam).1

/-- Endpoint Wronskian duality between `fundC` and `fundSQuasi` under potential time-reversal:
for `0 ≤ l` and `σ ∈ L²(0, l)`, `fundC l σ l lam = fundSQuasi l (timeRevPotential l σ) l lam`. -/
theorem fundC_eq_fundSQuasi_timeRevPotential {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (lam : ℂ) :
    fundC l σ l lam = fundSQuasi l (timeRevPotential l σ) l lam :=
  (fundS_timeRevPotential_end_pair hl hσ lam).2

/-- Dual endpoint identity `fundC l (timeRevPotential l σ) l lam = fundSQuasi l σ l lam` for
`0 ≤ l` and `σ ∈ L²(0, l)`. -/
theorem fundC_timeRevPotential_eq_fundSQuasi {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (lam : ℂ) :
    fundC l (timeRevPotential l σ) l lam = fundSQuasi l σ l lam := by
  simpa using fundC_eq_fundSQuasi_timeRevPotential hl (memLp_timeRevPotential hl hσ) lam

/-- Time-reversing `σ ∈ L²(0, l)` preserves the Dirichlet eigenvalue sequence on `(0, l)`. -/
theorem IsDirichletEigenvalueSeq.timeRev {l : ℝ} {σ : ℝ → ℝ} {ν : ℕ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (hν : IsDirichletEigenvalueSeq l σ ν) :
    IsDirichletEigenvalueSeq l (timeRevPotential l σ) ν := by
  rw [isDirichletEigenvalueSeq_iff] at hν ⊢
  exact ⟨hν.1, fun lam ↦ by rw [fundS_timeRevPotential_end hl hσ lam]; exact hν.2 lam⟩

/-! ### Isospectral Non-Uniqueness from a Single Dirichlet Spectrum -/

private lemma memLp_indicator_Ioc_one (l α : ℝ) :
    MemLp (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) 2 (volume.restrict (Ioc 0 l)) := by
  have hfin := isFiniteMeasure_Ioc l
  exact (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet

private lemma eq_of_ae_eq_on_Ioo {l : ℝ} (a b : ℝ) {v₁ v₂ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ l) {f g : ℝ → ℝ} (hae : f =ᵐ[volume.restrict (Ioc 0 l)] g)
    (hf : ∀ t ∈ Ioo a b, f t = v₁) (hg : ∀ t ∈ Ioo a b, g t = v₂) : v₁ = v₂ := by
  by_contra hne
  have hsub : Ioo a b ⊆ {t : ℝ | f t ≠ g t} := fun t ht ↦ by
    change f t ≠ g t
    rw [hf t ht, hg t ht]
    exact hne
  have hnull := measure_mono_null hsub (ae_iff.mp hae)
  have hinter : Ioo a b ∩ Ioc 0 l = Ioo a b :=
    inter_eq_left.mpr fun t ht ↦ ⟨ha.trans_lt ht.1, ht.2.le.trans hb⟩
  rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull

/-- For any `α ∈ (0, l)` with `α ≠ l / 2`, the step primitive `Set.indicator (Ioc α l) 1` and its
time-reversal `timeRevPotential l (Set.indicator (Ioc α l) 1)` do not differ by any additive real
constant almost everywhere on `(0, l]`. -/
theorem isospectral_step_not_ae_eq_add_const {l α : ℝ} (hα : α ∈ Ioo 0 l) (hne : α ≠ l / 2) :
    ¬ ∃ c : ℝ,
      Set.indicator (Ioc α l) (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 l)]
        fun t ↦ timeRevPotential l (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) t + c := by
  rintro ⟨c, hc⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc1 : (0 : ℝ) = -1 + c :=
      eq_of_ae_eq_on_Ioo 0 α le_rfl hα.1 hα.2.le hc
        (fun t ht ↦ Set.indicator_of_notMem (fun (hm : t ∈ Ioc α l) ↦ not_lt_of_ge hm.1.le ht.2) _)
        (fun t ht ↦ by
          have hm : l - t ∈ Ioc α l := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          simp [timeRevPotential_apply, Set.indicator_of_mem hm])
    have hc2 : (1 : ℝ) = -1 + c :=
      eq_of_ae_eq_on_Ioo α (l - α) hα.1.le (by linarith) (by linarith [hα.1]) hc
        (fun t ht ↦ Set.indicator_of_mem (s := Ioc α l) ⟨ht.1, by linarith [ht.2, hα.1]⟩ _)
        (fun t ht ↦ by
          have hm : l - t ∈ Ioc α l := ⟨by linarith [ht.2], by linarith [ht.1, hα.1]⟩
          simp [timeRevPotential_apply, Set.indicator_of_mem hm])
    linarith
  · have hc1 : (0 : ℝ) = -1 + c :=
      eq_of_ae_eq_on_Ioo 0 (l - α) le_rfl (sub_pos.mpr hα.2) (sub_le_self l hα.1.le) hc
        (fun t ht ↦ Set.indicator_of_notMem (fun (hm : t ∈ Ioc α l) ↦ by linarith [hm.1, ht.2]) _)
        (fun t ht ↦ by
          have hm : l - t ∈ Ioc α l := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          simp [timeRevPotential_apply, Set.indicator_of_mem hm])
    have hc0 : (0 : ℝ) = 0 + c :=
      eq_of_ae_eq_on_Ioo (l - α) α (sub_nonneg.mpr hα.2.le) (by linarith) hα.2.le hc
        (fun t ht ↦ Set.indicator_of_notMem (fun (hm : t ∈ Ioc α l) ↦ not_lt_of_ge hm.1.le ht.2) _)
        (fun t ht ↦ by
          have hnm : l - t ∉ Ioc α l := fun hm ↦ by linarith [hm.1, ht.1]
          simp [timeRevPotential_apply, Set.indicator_of_notMem hnm])
    linarith

/-- Isospectral non-uniqueness from a single Dirichlet spectrum: for `0 < l` and any asymmetric
cutpoint `α ∈ (0, l) \ {l / 2}`, the step primitive `σ_α = Set.indicator (Ioc α l) 1` and its
time-reversal both lie in `L²(0, l)` and share the identical Dirichlet characteristic function
`fundS l · l` and identical Dirichlet eigenvalue sequences on `(0, l)`, yet do not agree modulo any
additive real constant almost everywhere on `(0, l]`. -/
theorem isospectral_step_counterexample {l α : ℝ} (hl : 0 < l) (hα : α ∈ Ioo 0 l)
    (hne : α ≠ l / 2) :
    MemLp (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) 2 (volume.restrict (Ioc 0 l)) ∧
      MemLp (timeRevPotential l (Set.indicator (Ioc α l) (1 : ℝ → ℝ))) 2
        (volume.restrict (Ioc 0 l)) ∧
      (∀ lam : ℂ,
        fundS l (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) l lam =
          fundS l (timeRevPotential l (Set.indicator (Ioc α l) (1 : ℝ → ℝ))) l lam) ∧
      (∀ ν : ℕ → ℝ,
        IsDirichletEigenvalueSeq l (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) ν ↔
          IsDirichletEigenvalueSeq l
            (timeRevPotential l (Set.indicator (Ioc α l) (1 : ℝ → ℝ))) ν) ∧
      ¬ ∃ c : ℝ,
        Set.indicator (Ioc α l) (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 l)]
          fun t ↦ timeRevPotential l (Set.indicator (Ioc α l) (1 : ℝ → ℝ)) t + c := by
  have hσ := memLp_indicator_Ioc_one l α
  have hσ_rev := memLp_timeRevPotential hl.le hσ
  refine ⟨hσ, hσ_rev, fun lam ↦ (fundS_timeRevPotential_end hl.le hσ lam).symm,
    fun ν ↦ ⟨fun hν ↦ hν.timeRev hl.le hσ, fun hν ↦ ?_⟩,
    isospectral_step_not_ae_eq_add_const hα hne⟩
  simpa using hν.timeRev hl.le hσ_rev

/-- Concrete specialization of single-spectrum non-uniqueness at `α = l / 3` (`0 < l`),
corresponding to Dirac delta potentials at `l / 3` and `2 l / 3`. -/
theorem isospectral_step_third_counterexample {l : ℝ} (hl : 0 < l) :
    MemLp (Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ)) 2 (volume.restrict (Ioc 0 l)) ∧
      MemLp (timeRevPotential l (Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ))) 2
        (volume.restrict (Ioc 0 l)) ∧
      (∀ lam : ℂ,
        fundS l (Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ)) l lam =
          fundS l (timeRevPotential l (Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ))) l lam) ∧
      (∀ ν : ℕ → ℝ,
        IsDirichletEigenvalueSeq l (Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ)) ν ↔
          IsDirichletEigenvalueSeq l
            (timeRevPotential l (Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ))) ν) ∧
      ¬ ∃ c : ℝ,
        Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 l)]
          fun t ↦ timeRevPotential l (Set.indicator (Ioc (l / 3) l) (1 : ℝ → ℝ)) t + c :=
  isospectral_step_counterexample hl ⟨by linarith, by linarith⟩ (by linarith)

/-- Symmetric midpoint contrast at `α = l / 2`: the step primitive `Set.indicator (Ioc (l / 2) l) 1`
equals its time-reversal plus `1` almost everywhere on `(0, l]`, representing the same midpoint
Dirac mass `δ_{l / 2}`. -/
theorem isospectral_step_midpoint_ae_eq_add_one (l : ℝ) :
    Set.indicator (Ioc (l / 2) l) (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 l)]
      fun t ↦ timeRevPotential l (Set.indicator (Ioc (l / 2) l) (1 : ℝ → ℝ)) t + 1 := by
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (l / 2)),
    compl_mem_ae_iff.mpr (measure_singleton l)] with t hmid hne ht
  have ht_lt : t < l := lt_of_le_of_ne ht.2 hne
  rcases lt_or_gt_of_ne (show t ≠ l / 2 from hmid) with hlt | hgt
  · have hnm : t ∉ Ioc (l / 2) l := fun hm ↦ not_lt_of_ge hm.1.le hlt
    have hm : l - t ∈ Ioc (l / 2) l := ⟨by linarith, by linarith [ht.1]⟩
    simp [timeRevPotential_apply, Set.indicator_of_notMem hnm, Set.indicator_of_mem hm]
  · have hm : t ∈ Ioc (l / 2) l := ⟨hgt, ht.2⟩
    have hnm : l - t ∉ Ioc (l / 2) l := fun hm' ↦ by linarith [hm'.1]
    simp [timeRevPotential_apply, Set.indicator_of_mem hm, Set.indicator_of_notMem hnm]

/-! ### Dirichlet Norming Constants, Wronskian–Derivative Identity, and Simplicity -/

/-- For `0 < l`, `σ ∈ L²(0, l)`, and every real parameter `ν ∈ ℝ`, the Dirichlet norming constant
`dirichletNormingConstant l σ ν` is strictly positive. -/
theorem dirichletNormingConstant_pos {l : ℝ} {σ : ℝ → ℝ} (hl : 0 < l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (ν : ℝ) :
    0 < dirichletNormingConstant l σ ν := by
  rw [dirichletNormingConstant_def]
  have heq : (∫ x in (0 : ℝ)..l, ((fundS l σ x ν).re) ^ 2) =
      ∫ x in (0 : ℝ)..l, ‖fundS l σ x ν‖ ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      have him := fundS_im_eq_zero hl.le hσ (uIcc_of_le hl.le ▸ hx) ν
      have hz : fundS l σ x ν = ((fundS l σ x ν).re : ℂ) := Complex.ext rfl (by simp [him])
      nth_rw 2 [hz]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact integral_fundS_norm_sq_pos hl hσ ν

/-- Wronskian–derivative identity at a complex zero `μ` of `lam ↦ fundS l σ l lam`:
`deriv (fun lam ↦ fundS l σ l lam) μ * fundSQuasi l σ l μ = ∫₀ˡ (fundS l σ x μ)² dx`. -/
theorem deriv_fundS_mul_fundSQuasi_eq_integral_sq {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {μ : ℂ} (hμ : fundS l σ l μ = 0) :
    deriv (fun lam ↦ fundS l σ l lam) μ * fundSQuasi l σ l μ =
      ∫ x in (0 : ℝ)..l, fundS l σ x μ ^ 2 := by
  have hlhs : Tendsto (fun lam ↦ ((lam - μ)⁻¹ * (fundS l σ l lam - fundS l σ l μ)) *
      fundSQuasi l σ l μ) (𝓝[≠] μ)
      (𝓝 (deriv (fun lam ↦ fundS l σ l lam) μ * fundSQuasi l σ l μ)) := by
    simpa [slope, vsub_eq_sub, smul_eq_mul] using (hasDerivAt_iff_tendsto_slope.mp
      ((differentiable_fundS hl hσ ⟨hl, le_rfl⟩ μ).hasDerivAt)).mul_const (fundSQuasi l σ l μ)
  have hrhs : Tendsto (fun lam ↦ ∫ x in (0 : ℝ)..l, fundS l σ x lam * fundS l σ x μ) (𝓝[≠] μ)
      (𝓝 (∫ x in (0 : ℝ)..l, fundS l σ x μ ^ 2)) := by
    refine Tendsto.mono_left (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) nhdsWithin_le_nhds
    have hcμ := (isSturmLiouvilleSol_fundS hl hσ μ).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcμ
    let M' : ℝ := max M 0
    let δ : ℝ := ε / (M' * l + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_fundS hl hσ μ) δ hδ] with
      lam hlam
    have hclam := (isSturmLiouvilleSol_fundS hl hσ lam).continuousOn
    have hi1 : IntervalIntegrable (fun x ↦ fundS l σ x lam * fundS l σ x μ) volume 0 l :=
      (hclam.mul hcμ).intervalIntegrable_of_Icc hl
    have hi2 : IntervalIntegrable (fun x ↦ fundS l σ x μ ^ 2) volume 0 l :=
      (hcμ.pow 2).intervalIntegrable_of_Icc hl
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi2,
      show (fun x ↦ fundS l σ x lam * fundS l σ x μ - fundS l σ x μ ^ 2) =
        fun x ↦ (fundS l σ x lam - fundS l σ x μ) * fundS l σ x μ by ext x; ring]
    calc ‖∫ x in (0 : ℝ)..l, (fundS l σ x lam - fundS l σ x μ) * fundS l σ x μ‖
        ≤ ∫ x in (0 : ℝ)..l, ‖(fundS l σ x lam - fundS l σ x μ) * fundS l σ x μ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hl
      _ ≤ ∫ _ in (0 : ℝ)..l, δ * M' :=
          intervalIntegral.integral_mono_on hl
            (((hclam.sub hcμ).mul hcμ).norm.intervalIntegrable_of_Icc hl) intervalIntegrable_const
            fun x hx ↦ by
              rw [norm_mul]
              have h1 := hlam x hx
              rw [dist_comm, dist_eq_norm] at h1
              exact mul_le_mul h1.le ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _) hδ.le
      _ = δ * (M' * l) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      _ < ε := by dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  refine tendsto_nhds_unique (hlhs.congr' ?_) hrhs
  filter_upwards [self_mem_nhdsWithin] with lam hne
  have hW := wronskian_sub_eq_mul_integral hσ (isSturmLiouvilleSol_fundS hl hσ lam)
    (isSturmLiouvilleSol_fundS hl hσ μ) ⟨hl, le_rfl⟩
  simp only [wronskian_apply, fundS_zero, fundSQuasi_zero, mul_zero, zero_mul, sub_zero, hμ] at hW
  rw [hμ, sub_zero, mul_assoc, hW, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_mul]

/-- Complex-valued derivative formula for `dirichletNormingConstant` at a real zero `ν` of
`lam ↦ fundS l σ l lam`:
`(dirichletNormingConstant l σ ν : ℂ) = deriv (fun lam ↦ fundS l σ l lam) ν * fundSQuasi l σ l ν`.
-/
theorem dirichletNormingConstant_coe_eq_deriv_mul_fundSQuasi {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ν : ℝ} (hν : fundS l σ l ν = 0) :
    (dirichletNormingConstant l σ ν : ℂ) =
      deriv (fun lam ↦ fundS l σ l lam) ν * fundSQuasi l σ l ν := by
  rw [deriv_fundS_mul_fundSQuasi_eq_integral_sq hl hσ hν, dirichletNormingConstant_def]
  have hcS := (isSturmLiouvilleSol_fundS hl hσ ν).continuousOn
  have hint : IntervalIntegrable (fun x ↦ ((fundS l σ x ν).re) ^ 2) volume 0 l :=
    ((Complex.continuous_re.comp_continuousOn hcS).pow 2).intervalIntegrable_of_Icc hl
  have hcomm : ((∫ x in (0 : ℝ)..l, ((fundS l σ x ν).re) ^ 2 : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..l, (((fundS l σ x ν).re) ^ 2 : ℂ) := by
    simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm hint).symm
  rw [hcomm]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have him := fundS_im_eq_zero hl hσ (uIcc_of_le hl ▸ hx) ν
  apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im, him]

/-- Real-part derivative formula for `dirichletNormingConstant` at a real zero `ν` of
`lam ↦ fundS l σ l lam`:
`dirichletNormingConstant l σ ν = Re(deriv (fundS l σ l) ν) * Re(fundSQuasi l σ l ν)`. -/
theorem dirichletNormingConstant_eq_re_deriv_mul_re_fundSQuasi {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ν : ℝ} (hν : fundS l σ l ν = 0) :
    dirichletNormingConstant l σ ν =
      (deriv (fun lam ↦ fundS l σ l lam) ν).re * (fundSQuasi l σ l ν).re := by
  have hre := congrArg Complex.re (dirichletNormingConstant_coe_eq_deriv_mul_fundSQuasi hl hσ hν)
  simpa [Complex.mul_re, fundSQuasi_im_eq_zero hl hσ ⟨hl, le_rfl⟩ ν] using hre

/-- Every real zero `ν` of `lam ↦ fundS l σ l lam` (`0 < l`, `σ ∈ L²(0, l)`) is a simple zero. -/
theorem deriv_fundS_ne_zero_of_eq_zero {l : ℝ} {σ : ℝ → ℝ} (hl : 0 < l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ν : ℝ} (hν : fundS l σ l ν = 0) :
    deriv (fun lam ↦ fundS l σ l lam) ν ≠ 0 := by
  intro hd
  have hpos := dirichletNormingConstant_pos hl hσ ν
  rw [dirichletNormingConstant_eq_re_deriv_mul_re_fundSQuasi hl.le hσ hν, hd, Complex.zero_re,
    zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- At every real zero `ν` of `lam ↦ fundS l σ l lam` (`0 < l`, `σ ∈ L²(0, l)`), the endpoint
quasi-derivative `fundSQuasi l σ l ν` is nonzero. -/
theorem fundSQuasi_ne_zero_of_fundS_eq_zero {l : ℝ} {σ : ℝ → ℝ} (hl : 0 < l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ν : ℝ} (hν : fundS l σ l ν = 0) :
    fundSQuasi l σ l ν ≠ 0 := by
  intro hsq
  have hpos := dirichletNormingConstant_pos hl hσ ν
  rw [dirichletNormingConstant_eq_re_deriv_mul_re_fundSQuasi hl.le hσ hν, hsq, Complex.zero_re,
    mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Gauge Non-Uniqueness Without Mean Normalization -/

/-- For `0 < l` and any nonzero constant `c ≠ 0`, `σ` and `σ + c` are not equal almost everywhere
on `(0, l]`. -/
theorem not_ae_eq_add_const_of_ne_zero {l : ℝ} (hl : 0 < l) (σ : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ¬ (σ =ᵐ[volume.restrict (Ioc 0 l)] fun t ↦ σ t + c) := by
  intro hae
  have hnull := ae_iff.mp hae
  have huniv : {t : ℝ | σ t ≠ σ t + c} = univ := by ext t; simp [hc]
  rw [huniv, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hl).ne' hnull

/-- Gauge non-uniqueness without mean normalization: for `0 < l`, `σ ∈ L²(0, l)`, and `c ≠ 0`,
`σ + c` also belongs to `L²(0, l)` and shares the identical Dirichlet characteristic function
`fundS l · l`, Dirichlet eigenvalue sequences, and Dirichlet norming constants with `σ`, yet `σ`
and `σ + c` are not equal almost everywhere on `(0, l]`. -/
theorem gauge_shift_nonuniqueness {l : ℝ} {σ : ℝ → ℝ} (hl : 0 < l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun t ↦ σ t + c) 2 (volume.restrict (Ioc 0 l)) ∧
      (∀ lam : ℂ, fundS l (fun t ↦ σ t + c) l lam = fundS l σ l lam) ∧
      (∀ ν : ℕ → ℝ,
        IsDirichletEigenvalueSeq l (fun t ↦ σ t + c) ν ↔ IsDirichletEigenvalueSeq l σ ν) ∧
      (∀ ν : ℝ, dirichletNormingConstant l (fun t ↦ σ t + c) ν = dirichletNormingConstant l σ ν) ∧
      ¬ (σ =ᵐ[volume.restrict (Ioc 0 l)] fun t ↦ σ t + c) := by
  have hfin := isFiniteMeasure_Ioc l
  have hσc : MemLp (fun t ↦ σ t + c) 2 (volume.restrict (Ioc 0 l)) := hσ.add (memLp_const c)
  refine ⟨hσc, fun lam ↦ fundS_add_const hl.le hσ c ⟨hl.le, le_rfl⟩ lam,
    fun ν ↦ ⟨fun hν ↦ ?_, fun hν ↦ hν.add_const hl.le hσ c⟩,
    fun ν ↦ dirichletNormingConstant_add_const hl.le hσ c ν,
    not_ae_eq_add_const_of_ne_zero hl σ hc⟩
  simpa using hν.add_const hl.le hσc (-c)

/-! ### Exact Unperturbed Dirichlet Spectrum and Norming Constants -/

private lemma exists_complex_sq (lam : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = lam := by
  by_cases h : lam = 0
  · exact ⟨0, by simp [h]⟩
  · exact ⟨Complex.exp (Complex.log lam / 2), by
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log h]⟩

/-- For `0 < l` and zero potential `σ = 0`, the strictly increasing sequence
`n ↦ (((n + 1) * π / l) ^ 2)` is the exact Dirichlet eigenvalue sequence on `(0, l)` over all of
`ℂ`. -/
theorem isDirichletEigenvalueSeq_zero_potential {l : ℝ} (hl : 0 < l) :
    IsDirichletEigenvalueSeq l 0 (fun n ↦ (((n + 1 : ℕ) : ℝ) * Real.pi / l) ^ 2) := by
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [isDirichletEigenvalueSeq_iff]
  refine ⟨fun a b hab ↦ ?_, fun lam ↦ ⟨?_, ?_⟩⟩
  · have hlt : ((a + 1 : ℕ) : ℝ) * Real.pi / l < ((b + 1 : ℕ) : ℝ) * Real.pi / l :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hab) Real.pi_pos) hl
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mpr hlt
  · intro h0
    have hlam_ne : lam ≠ 0 := by
      rintro rfl
      rw [fundS_zero_potential_zero hl.le ⟨hl.le, le_rfl⟩] at h0
      exact hl_ne h0
    obtain ⟨ρ, rfl⟩ := exists_complex_sq lam
    have hρ_ne : ρ ≠ 0 := fun h ↦ hlam_ne (by simp [h])
    rw [fundS_zero_potential hl.le ⟨hl.le, le_rfl⟩ hρ_ne, div_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp (h0.resolve_right hρ_ne)
    have hk_ne : k ≠ 0 := fun h ↦ mul_ne_zero hρ_ne hl_ne (by simp [hk, h])
    refine ⟨k.natAbs - 1, ?_⟩
    have hsub : k.natAbs - 1 + 1 = k.natAbs := Nat.sub_add_cancel (Int.natAbs_pos.mpr hk_ne)
    have hksq : ((k.natAbs : ℂ) ^ 2) = (k : ℂ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    have hρ_eq : ρ = (k : ℂ) * (Real.pi : ℂ) / (l : ℂ) := eq_div_of_mul_eq hl_ne hk
    rw [hsub]
    push_cast
    rw [hρ_eq, div_pow, div_pow, mul_pow, mul_pow, hksq]
  · rintro ⟨n, rfl⟩
    let ρ : ℂ := ((n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (l : ℂ)
    have hρ_ne : ρ ≠ 0 :=
      div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hl_ne
    have hsq : (((((n + 1 : ℕ) : ℝ) * Real.pi / l) ^ 2 : ℝ) : ℂ) = ρ ^ 2 := by
      dsimp [ρ]; push_cast; rfl
    have hmul : ρ * (l : ℂ) = ((n + 1 : ℕ) : ℂ) * (Real.pi : ℂ) := div_mul_cancel₀ _ hl_ne
    rw [hsq, fundS_zero_potential hl.le ⟨hl.le, le_rfl⟩ hρ_ne, hmul, Complex.sin_nat_mul_pi,
      zero_div]

/-- Non-tautology witness: for `0 < l`, the constant zero sequence `fun _ ↦ 0` is not a Dirichlet
eigenvalue sequence for `σ = 0` on `(0, l)`. -/
theorem not_isDirichletEigenvalueSeq_const_zero {l : ℝ} (hl : 0 < l) :
    ¬ IsDirichletEigenvalueSeq l 0 (fun _ ↦ 0) := by
  intro h
  have h0 := h.apply_eq_zero 0
  rw [Complex.ofReal_zero, fundS_zero_potential_zero hl.le ⟨hl.le, le_rfl⟩] at h0
  exact hl.ne' (Complex.ofReal_eq_zero.mp h0)

/-- Closed-form Dirichlet norming constants for `σ = 0` on `(0, l)` (`0 < l`): at the `n`-th
unperturbed eigenvalue `ν_n = (((n + 1) * π / l) ^ 2)`,
`dirichletNormingConstant l 0 ν_n = l ^ 3 / (2 * (n + 1) ^ 2 * π ^ 2)`. -/
theorem dirichletNormingConstant_zero_potential {l : ℝ} (hl : 0 < l) (n : ℕ) :
    dirichletNormingConstant l 0 ((((n + 1 : ℕ) : ℝ) * Real.pi / l) ^ 2) =
      l ^ 3 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := by
  let ρ : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / l
  have hρ_pos : 0 < ρ := by positivity
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  rw [dirichletNormingConstant_def]
  have hcongr : (∫ x in (0 : ℝ)..l, ((fundS l 0 x ((ρ ^ 2 : ℝ) : ℂ)).re) ^ 2) =
      ∫ x in (0 : ℝ)..l, (Real.sin (ρ * x) / ρ) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      have hxI : x ∈ Icc 0 l := uIcc_of_le hl.le ▸ hx
      rw [Complex.ofReal_pow, fundS_zero_potential hl.le hxI hρ_ne,
        show (ρ : ℂ) * (x : ℂ) = ((ρ * x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hcongr]
  let F (x : ℝ) : ℝ := (x - Real.sin (2 * ρ * x) / (2 * ρ)) / (2 * ρ ^ 2)
  have hdF : ∀ x : ℝ, HasDerivAt F ((Real.sin (ρ * x) / ρ) ^ 2) x := fun x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ρ * s) (2 * ρ) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * ρ)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ρ * s) / (2 * ρ))
        (Real.cos (2 * ρ * x)) x := by
      have hcomp : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ρ * s))
          (Real.cos (2 * ρ * x) * (2 * ρ)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * ρ * x)).comp x hlin
      have h2ρ : 2 * ρ ≠ 0 := by positivity
      simpa [mul_div_cancel_right₀ _ h2ρ] using hcomp.div_const (2 * ρ)
    have hsub_d : HasDerivAt F ((1 - Real.cos (2 * ρ * x)) / (2 * ρ ^ 2)) x :=
      ((hasDerivAt_id' x).fun_sub hsin).div_const (2 * ρ ^ 2)
    have hval : (1 - Real.cos (2 * ρ * x)) / (2 * ρ ^ 2) = (Real.sin (ρ * x) / ρ) ^ 2 := by
      have hcos : Real.cos (2 * ρ * x) = 1 - 2 * Real.sin (ρ * x) ^ 2 := by
        linear_combination 2 * Real.sin_sq_eq_half_sub (ρ * x) +
          congrArg Real.cos (show 2 * ρ * x = 2 * (ρ * x) by ring)
      rw [hcos, div_pow]
      ring
    exact hval ▸ hsub_d
  have hint : IntervalIntegrable (fun x ↦ (Real.sin (ρ * x) / ρ) ^ 2) volume 0 l :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const ρ).pow
      2).intervalIntegrable 0 l
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdF x) hint]
  have h2ρl : 2 * ρ * l = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
    dsimp [ρ]
    push_cast
    field_simp [hl.ne']
  have hsin_end : Real.sin (2 * ρ * l) = 0 := by rw [h2ρl, Real.sin_nat_mul_pi]
  dsimp [F]
  rw [hsin_end, mul_zero, Real.sin_zero]
  dsimp [ρ]
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hl.ne', hn_ne, hpi_ne]
  ring

end

end SingularSturmLiouville
