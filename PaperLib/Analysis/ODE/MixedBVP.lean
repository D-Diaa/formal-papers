/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Mixed Dirichlet–Neumann Semilinear Boundary Value Problems and Half-Line Exhaustion

Calculus and functional-analytic theory for second-order mixed Dirichlet–Neumann boundary value
problems on `[0, B]` (`u(0) = u_b`, `u'(B) = 0`) and their exhausting-interval `C¹([0, ∞))` limits
as `B_k → +∞`.

## Main declarations

* Mixed Green's operator: `ODE.mixedGreenOp`, `ODE.mixedGreenOpDeriv`, boundary evaluations
  `ODE.mixedGreenOp_zero`, `ODE.mixedGreenOpDeriv_self`, linearity (`ODE.mixedGreenOp_add`,
  `ODE.mixedGreenOp_sub`, `ODE.mixedGreenOp_smul`, `ODE.mixedGreenOp_neg`,
  `ODE.mixedGreenOp_zero_fun`), sharp `C⁰`/`C¹` norm bounds
  (`ODE.norm_mixedGreenOpDeriv_le_sub_mul`, `ODE.norm_mixedGreenOpDeriv_le`,
  `ODE.norm_mixedGreenOp_le_quad_mul`, `ODE.norm_mixedGreenOp_le`), scalar monotonicity
  (`ODE.mixedGreenOpDeriv_mono`, `ODE.mixedGreenOp_mono`), `C²` regularity
  (`ODE.contDiffOn_two_mixedGreenOp`, `ODE.derivWithin_mixedGreenOp`, `ODE.deriv_mixedGreenOp`,
  `ODE.derivWithin_derivWithin_mixedGreenOp`, `ODE.deriv_deriv_mixedGreenOp`), and exact BVP
  equivalences (`ODE.eqOn_add_mixedGreenOp_iff`, `ODE.eqOn_add_mixedGreenOp_iff_deriv_Ioo`).
* Neumann extremum tests & comparison principles:
  `ODE.derivWithin_eq_zero_and_derivWithin2_nonpos_of_isMaxOn_right`,
  `ODE.derivWithin_eq_zero_and_derivWithin2_nonneg_of_isMinOn_right`,
  `ODE.nonpos_of_mixedBVP_deriv2_nonneg_of_pos`, `ODE.le_of_nonautonMixedBVP_monotone`,
  `ODE.le_of_mixedBVP_monotone`, `ODE.le_of_mixedBVP_strictMono`,
  `ODE.nonpos_of_linearMixedBVP_subsolution`, `ODE.le_of_linearMixedBVP`,
  `ODE.eqOn_of_mixedBVP_monotone`.
* Existence, uniqueness & box enclosure:
  `ODE.existsUnique_contDiffOn_nonautonMixedBVP_of_monotone`,
  `ODE.existsUnique_contDiffOn_mixedBVP_of_monotone`, `ODE.mem_Icc_of_mixedBVP_box`,
  `ODE.existsUnique_contDiffOn_linearMixedBVP`.
* Half-line compactness & sharpness witnesses:
  `ODE.exists_contDiffOn_Ici_subseq_of_exhausting_C2`, `ODE.mixedGreenOpDeriv_const_one`,
  `ODE.mixedGreenOp_const_one`, `ODE.exists_mixedGreenOp_ne_zero`,
  `ODE.apply_one_lt_zero_of_mixedBVP_add_one`, `ODE.exists_mixedBVP_strictMono_neg_at_one`,
  `ODE.not_exists_contDiffOn_mixedBVP_jump`, `ODE.not_exists_contDiffOn_mixedBVP_discontinuous`.
-/

namespace ODE

open Filter Metric Set Topology

private lemma contDiffOn_two_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b x : ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt u (derivWithin u (Icc a b) x) (Icc a b) x :=
  (hu.differentiableOn (by decide) x hx).hasDerivWithinAt

private lemma contDiffOn_two_contDiffOn_one_derivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {a b : ℝ} (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)] at hu
  exact hu.2.2

private lemma contDiffOn_two_hasDerivWithinAt_derivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {a b x : ℝ} (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt (derivWithin u (Icc a b))
      (derivWithin (derivWithin u (Icc a b)) (Icc a b) x) (Icc a b) x :=
  ((contDiffOn_two_contDiffOn_one_derivWithin hab hu).differentiableOn one_ne_zero x
    hx).hasDerivWithinAt

private lemma contDiffOn_two_continuousOn_derivWithin2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {a b : ℝ} (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    ContinuousOn (derivWithin (derivWithin u (Icc a b)) (Icc a b)) (Icc a b) :=
  (contDiffOn_two_contDiffOn_one_derivWithin hab hu).continuousOn_derivWithin
    (uniqueDiffOn_Icc hab) le_rfl

private lemma derivWithin2_eq_deriv2_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {a b x : ℝ} (hx : x ∈ Ioo a b) :
    derivWithin (derivWithin u (Icc a b)) (Icc a b) x = deriv (deriv u) x := by
  have heq : derivWithin u (Icc a b) =ᶠ[𝓝 x] deriv u :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), heq.deriv_eq]

private lemma contDiffOn_two_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {a b x : ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt u (deriv u x) x :=
  ((hu.differentiableOn (by decide)).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt

private lemma contDiffOn_two_deriv_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {a b x : ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hx : x ∈ Ioo a b) : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
  ((((hu.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt

private lemma eq_on_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) : f x = f x₀ := by
  have hcl : Icc a b ⊆ closure (Ioo a b) := (closure_Ioo hab.ne).symm.subset
  have hsub : closure (Ioo a b) ⊆ Icc a b ∩ f ⁻¹' {f ((a + b) / 2)} :=
    closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs,
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hf_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hf_deriv y hy).deriv) hs ⟨by linarith, by linarith⟩⟩)
      (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  exact (hsub (hcl hx)).2.trans (hsub (hcl hx₀)).2.symm

end ODE

public section

namespace ODE

open Filter Metric Set Topology

/-! ### 1. Mixed Dirichlet–Neumann Green's Operator on `[0, B]` -/

section MixedGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixed Dirichlet–Neumann Green's operator `∫ t in 0..x, ∫ s in t..B, h s` on `[0, B]`. -/
@[expose] noncomputable def mixedGreenOp (B : ℝ) (h : ℝ → E) (x : ℝ) : E :=
  ∫ t in (0 : ℝ)..x, ∫ s in t..B, h s

/-- Definitional formula for `ODE.mixedGreenOp`. -/
lemma mixedGreenOp_def (B : ℝ) (h : ℝ → E) (x : ℝ) :
    mixedGreenOp B h x = ∫ t in (0 : ℝ)..x, ∫ s in t..B, h s := rfl

/-- First-derivative integral operator `∫ s in x..B, h s` associated with `ODE.mixedGreenOp`. -/
@[expose] noncomputable def mixedGreenOpDeriv (B : ℝ) (h : ℝ → E) (x : ℝ) : E :=
  ∫ s in x..B, h s

/-- Definitional formula for `ODE.mixedGreenOpDeriv`. -/
lemma mixedGreenOpDeriv_def (B : ℝ) (h : ℝ → E) (x : ℝ) :
    mixedGreenOpDeriv B h x = ∫ s in x..B, h s := rfl

/-- `ODE.mixedGreenOp B h` vanishes unconditionally at the left Dirichlet endpoint `0`. -/
@[simp, grind =] lemma mixedGreenOp_zero (B : ℝ) (h : ℝ → E) :
    mixedGreenOp B h 0 = 0 := by simp [mixedGreenOp_def]

/-- `ODE.mixedGreenOpDeriv B h` vanishes unconditionally at the right Neumann endpoint `B`. -/
@[simp, grind =] lemma mixedGreenOpDeriv_self (B : ℝ) (h : ℝ → E) :
    mixedGreenOpDeriv B h B = 0 := by simp [mixedGreenOpDeriv_def]

/-- `ODE.mixedGreenOp` maps the zero function to zero. -/
@[simp, grind =] lemma mixedGreenOp_zero_fun (B x : ℝ) :
    mixedGreenOp B (0 : ℝ → E) x = 0 := by simp [mixedGreenOp_def]

/-- `ODE.mixedGreenOpDeriv` maps the zero function to zero. -/
@[simp, grind =] lemma mixedGreenOpDeriv_zero_fun (B x : ℝ) :
    mixedGreenOpDeriv B (0 : ℝ → E) x = 0 := by simp [mixedGreenOpDeriv_def]

/-- Scalar homogeneity of `ODE.mixedGreenOpDeriv`. -/
@[simp] lemma mixedGreenOpDeriv_smul (B c : ℝ) (h : ℝ → E) (x : ℝ) :
    mixedGreenOpDeriv B (fun s ↦ c • h s) x = c • mixedGreenOpDeriv B h x :=
  intervalIntegral.integral_smul c h

/-- Scalar homogeneity of `ODE.mixedGreenOp`. -/
@[simp] lemma mixedGreenOp_smul (B c : ℝ) (h : ℝ → E) (x : ℝ) :
    mixedGreenOp B (fun s ↦ c • h s) x = c • mixedGreenOp B h x := by
  simp only [mixedGreenOp_def, intervalIntegral.integral_smul]

/-- Negation equivariance of `ODE.mixedGreenOpDeriv`. -/
@[simp] lemma mixedGreenOpDeriv_neg (B : ℝ) (h : ℝ → E) (x : ℝ) :
    mixedGreenOpDeriv B (fun s ↦ -h s) x = -mixedGreenOpDeriv B h x :=
  intervalIntegral.integral_neg

/-- Negation equivariance of `ODE.mixedGreenOp`. -/
@[simp] lemma mixedGreenOp_neg (B : ℝ) (h : ℝ → E) (x : ℝ) :
    mixedGreenOp B (fun s ↦ -h s) x = -mixedGreenOp B h x := by
  simp only [mixedGreenOp_def, intervalIntegral.integral_neg]

/-- Congruence of `ODE.mixedGreenOpDeriv` for functions agreeing on `[0, B]`. -/
lemma mixedGreenOpDeriv_congr {B : ℝ} {h₁ h₂ : ℝ → E} (hEq : EqOn h₁ h₂ (Icc 0 B))
    {x : ℝ} (hx : x ∈ Icc 0 B) : mixedGreenOpDeriv B h₁ x = mixedGreenOpDeriv B h₂ x :=
  intervalIntegral.integral_congr fun _ hs ↦
    hEq ((uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1) hs)

/-- Congruence of `ODE.mixedGreenOp` for functions agreeing on `[0, B]`. -/
lemma mixedGreenOp_congr {B : ℝ} {h₁ h₂ : ℝ → E} (hEq : EqOn h₁ h₂ (Icc 0 B))
    {x : ℝ} (hx : x ∈ Icc 0 B) : mixedGreenOp B h₁ x = mixedGreenOp B h₂ x :=
  intervalIntegral.integral_congr fun _ ht ↦
    mixedGreenOpDeriv_congr hEq ((uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2) ht)

/-- Continuity of `ODE.mixedGreenOpDeriv B h` on `[0, B]` when `h` is continuous on `[0, B]`. -/
theorem continuousOn_mixedGreenOpDeriv {B : ℝ} (hB : 0 ≤ B) {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) : ContinuousOn (mixedGreenOpDeriv B h) (Icc 0 B) := by
  have hint : MeasureTheory.IntegrableOn h (uIcc 0 B) MeasureTheory.volume := by
    rw [uIcc_of_le hB]; exact hh.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rwa [uIcc_of_le hB] at hprim

/-- Additivity of `ODE.mixedGreenOpDeriv` on continuous functions on `[0, B]`. -/
lemma mixedGreenOpDeriv_add {B : ℝ} {h₁ h₂ : ℝ → E}
    (hh₁ : ContinuousOn h₁ (Icc 0 B)) (hh₂ : ContinuousOn h₂ (Icc 0 B))
    {x : ℝ} (hx : x ∈ Icc 0 B) :
    mixedGreenOpDeriv B (fun s ↦ h₁ s + h₂ s) x =
      mixedGreenOpDeriv B h₁ x + mixedGreenOpDeriv B h₂ x :=
  intervalIntegral.integral_add
    ((hh₁.mono (uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable)
    ((hh₂.mono (uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable)

/-- Additivity of `ODE.mixedGreenOp` on continuous functions on `[0, B]`. -/
lemma mixedGreenOp_add {B : ℝ} {h₁ h₂ : ℝ → E}
    (hh₁ : ContinuousOn h₁ (Icc 0 B)) (hh₂ : ContinuousOn h₂ (Icc 0 B))
    {x : ℝ} (hx : x ∈ Icc 0 B) :
    mixedGreenOp B (fun s ↦ h₁ s + h₂ s) x =
      mixedGreenOp B h₁ x + mixedGreenOp B h₂ x := by
  have hB : 0 ≤ B := hx.1.trans hx.2
  have hsub : uIcc 0 x ⊆ Icc 0 B := uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2
  have hcongr : EqOn (mixedGreenOpDeriv B (fun s ↦ h₁ s + h₂ s))
      (fun t ↦ mixedGreenOpDeriv B h₁ t + mixedGreenOpDeriv B h₂ t) (uIcc 0 x) :=
    fun t ht ↦ mixedGreenOpDeriv_add hh₁ hh₂ (hsub ht)
  change ∫ t in (0 : ℝ)..x, mixedGreenOpDeriv B (fun s ↦ h₁ s + h₂ s) t =
    (∫ t in (0 : ℝ)..x, mixedGreenOpDeriv B h₁ t) + ∫ t in (0 : ℝ)..x, mixedGreenOpDeriv B h₂ t
  rw [intervalIntegral.integral_congr hcongr]
  exact intervalIntegral.integral_add
    (((continuousOn_mixedGreenOpDeriv hB hh₁).mono hsub).intervalIntegrable)
    (((continuousOn_mixedGreenOpDeriv hB hh₂).mono hsub).intervalIntegrable)

/-- Subtractivity of `ODE.mixedGreenOp` on continuous functions on `[0, B]`. -/
lemma mixedGreenOp_sub {B : ℝ} {h₁ h₂ : ℝ → E}
    (hh₁ : ContinuousOn h₁ (Icc 0 B)) (hh₂ : ContinuousOn h₂ (Icc 0 B))
    {x : ℝ} (hx : x ∈ Icc 0 B) :
    mixedGreenOp B (fun s ↦ h₁ s - h₂ s) x =
      mixedGreenOp B h₁ x - mixedGreenOp B h₂ x := by
  rw [show (fun s ↦ h₁ s - h₂ s) = fun s ↦ h₁ s + (-h₂) s from funext fun _ ↦ sub_eq_add_neg _ _,
    mixedGreenOp_add hh₁ hh₂.neg hx,
    show mixedGreenOp B (-h₂) x = -mixedGreenOp B h₂ x from mixedGreenOp_neg B h₂ x,
    sub_eq_add_neg]

/-- Pointwise sharp `C¹` norm estimate: `‖mixedGreenOpDeriv B h x‖ ≤ (B - x) * M` on `[0, B]`. -/
theorem norm_mixedGreenOpDeriv_le_sub_mul {B M : ℝ} {h : ℝ → E}
    (hM : ∀ s ∈ Icc 0 B, ‖h s‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 B) :
    ‖mixedGreenOpDeriv B h x‖ ≤ (B - x) * M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := B) (C := M)
    fun s hs ↦ hM s ((uIoc_of_le hx.2 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hx.1)) hs)
  rwa [abs_of_nonneg (sub_nonneg.mpr hx.2), mul_comm] at h

/-- Uniform sharp `C¹` norm estimate: `‖mixedGreenOpDeriv B h x‖ ≤ B * M` on `[0, B]`. -/
theorem norm_mixedGreenOpDeriv_le {B M : ℝ} {h : ℝ → E}
    (hM : ∀ s ∈ Icc 0 B, ‖h s‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 B) :
    ‖mixedGreenOpDeriv B h x‖ ≤ B * M := by
  have hM_nn : 0 ≤ M := (norm_nonneg (h x)).trans (hM x hx)
  exact (norm_mixedGreenOpDeriv_le_sub_mul hM hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [hx.1]) hM_nn)

/-- Pointwise sharp `C⁰` norm estimate:
`‖mixedGreenOp B h x‖ ≤ (B * x - x ^ 2 / 2) * M` on `[0, B]`. -/
theorem norm_mixedGreenOp_le_quad_mul {B M : ℝ} {h : ℝ → E}
    (hM : ∀ s ∈ Icc 0 B, ‖h s‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 B) :
    ‖mixedGreenOp B h x‖ ≤ (B * x - x ^ 2 / 2) * M := by
  have hquad : ∫ t in (0 : ℝ)..x, (B - t) * M = (B * x - x ^ 2 / 2) * M := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (f := fun t : ℝ ↦ (B * t - t ^ 2 / 2) * M) (f' := fun t : ℝ ↦ (B - t) * M)
      (fun t _ ↦ by
        simpa using (((hasDerivAt_id t).const_mul B).fun_sub
          ((hasDerivAt_pow 2 t).div_const 2)).mul_const M)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
    linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t ↦ (B - t) * M) hx.1 ?_
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)).trans_eq
    hquad
  filter_upwards with t ht
  exact norm_mixedGreenOpDeriv_le_sub_mul hM ⟨ht.1.le, ht.2.trans hx.2⟩

/-- Uniform sharp `C⁰` norm estimate: `‖mixedGreenOp B h x‖ ≤ (B ^ 2 / 2) * M` on `[0, B]`. -/
theorem norm_mixedGreenOp_le {B M : ℝ} {h : ℝ → E}
    (hM : ∀ s ∈ Icc 0 B, ‖h s‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 B) :
    ‖mixedGreenOp B h x‖ ≤ (B ^ 2 / 2) * M := by
  have hM_nn : 0 ≤ M := (norm_nonneg (h x)).trans (hM x hx)
  exact (norm_mixedGreenOp_le_quad_mul hM hx).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (B - x)]) hM_nn)

end MixedGreen

section ScalarMono

/-- Scalar monotonicity of `ODE.mixedGreenOpDeriv` on `[0, B]`. -/
theorem mixedGreenOpDeriv_mono {B : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc 0 B)) (hh₂ : ContinuousOn h₂ (Icc 0 B))
    (hle : ∀ s ∈ Icc 0 B, h₁ s ≤ h₂ s) {x : ℝ} (hx : x ∈ Icc 0 B) :
    mixedGreenOpDeriv B h₁ x ≤ mixedGreenOpDeriv B h₂ x :=
  intervalIntegral.integral_mono_on hx.2
    ((hh₁.mono (uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable)
    ((hh₂.mono (uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable)
    fun s hs ↦ hle s ⟨hx.1.trans hs.1, hs.2⟩

/-- Scalar monotonicity of `ODE.mixedGreenOp` on `[0, B]`. -/
theorem mixedGreenOp_mono {B : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc 0 B)) (hh₂ : ContinuousOn h₂ (Icc 0 B))
    (hle : ∀ s ∈ Icc 0 B, h₁ s ≤ h₂ s) {x : ℝ} (hx : x ∈ Icc 0 B) :
    mixedGreenOp B h₁ x ≤ mixedGreenOp B h₂ x := by
  have hB : 0 ≤ B := hx.1.trans hx.2
  have hsub : uIcc 0 x ⊆ Icc 0 B := uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2
  exact intervalIntegral.integral_mono_on hx.1
    (((continuousOn_mixedGreenOpDeriv hB hh₁).mono hsub).intervalIntegrable)
    (((continuousOn_mixedGreenOpDeriv hB hh₂).mono hsub).intervalIntegrable)
    fun t ht ↦ mixedGreenOpDeriv_mono hh₁ hh₂ hle ⟨ht.1, ht.2.trans hx.2⟩

/-- Scalar nonnegativity of `ODE.mixedGreenOpDeriv` for nonnegative continuous `h` on `[0, B]`. -/
theorem mixedGreenOpDeriv_nonneg {B : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 B))
    (h_nn : ∀ s ∈ Icc 0 B, 0 ≤ h s) {x : ℝ} (hx : x ∈ Icc 0 B) :
    0 ≤ mixedGreenOpDeriv B h x := by
  simpa using mixedGreenOpDeriv_mono (h₁ := 0) continuousOn_const hh h_nn hx

/-- Scalar nonnegativity of `ODE.mixedGreenOp` for nonnegative continuous `h` on `[0, B]`. -/
theorem mixedGreenOp_nonneg {B : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 B))
    (h_nn : ∀ s ∈ Icc 0 B, 0 ≤ h s) {x : ℝ} (hx : x ∈ Icc 0 B) :
    0 ≤ mixedGreenOp B h x := by
  simpa using mixedGreenOp_mono (h₁ := 0) continuousOn_const hh h_nn hx

end ScalarMono

section MixedGreenComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- First derivative within `[0, B]` of `ODE.mixedGreenOp B h` for continuous `h`. -/
theorem hasDerivWithinAt_mixedGreenOp {B : ℝ} {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {x : ℝ} (hx : x ∈ Icc 0 B) :
    HasDerivWithinAt (mixedGreenOp B h) (mixedGreenOpDeriv B h x) (Icc 0 B) x := by
  have : Fact (x ∈ Icc 0 B) := ⟨hx⟩
  have hgd : ContinuousOn (mixedGreenOpDeriv B h) (Icc 0 B) :=
    continuousOn_mixedGreenOpDeriv (hx.1.trans hx.2) hh
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hgd.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable)
    (hgd.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hgd x hx)

/-- Derivative within `[0, B]` of `ODE.mixedGreenOpDeriv B h` equals `-h x`. -/
theorem hasDerivWithinAt_mixedGreenOpDeriv {B : ℝ} {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {x : ℝ} (hx : x ∈ Icc 0 B) :
    HasDerivWithinAt (mixedGreenOpDeriv B h) (-h x) (Icc 0 B) x := by
  have : Fact (x ∈ Icc 0 B) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_left
    ((hh.mono (uIcc_of_le hx.2 ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable)
    (hh.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hh x hx)

/-- `ODE.mixedGreenOp B h` is `C²` on `[0, B]` for `0 < B` and continuous `h`. -/
theorem contDiffOn_two_mixedGreenOp {B : ℝ} (hB : 0 < B) {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) : ContDiffOn ℝ 2 (mixedGreenOp B h) (Icc 0 B) := by
  have hud := uniqueDiffOn_Icc hB
  have hcd1 : ContDiffOn ℝ 1 (mixedGreenOpDeriv B h) (Icc 0 B) :=
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun _ hx ↦ (hasDerivWithinAt_mixedGreenOpDeriv hh hx).differentiableWithinAt,
       hh.neg.congr fun _ hx ↦ (hasDerivWithinAt_mixedGreenOpDeriv hh hx).derivWithin (hud _ hx)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hasDerivWithinAt_mixedGreenOp hh hx).differentiableWithinAt,
    fun htop ↦ by simp at htop,
    hcd1.congr fun _ hx ↦ (hasDerivWithinAt_mixedGreenOp hh hx).derivWithin (hud _ hx)⟩

/-- First relative derivative `derivWithin (mixedGreenOp B h) (Icc 0 B) x = mixedGreenOpDeriv B h x`
on `[0, B]` for `0 < B`. -/
theorem derivWithin_mixedGreenOp {B : ℝ} (hB : 0 < B) {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {x : ℝ} (hx : x ∈ Icc 0 B) :
    derivWithin (mixedGreenOp B h) (Icc 0 B) x = mixedGreenOpDeriv B h x :=
  (hasDerivWithinAt_mixedGreenOp hh hx).derivWithin (uniqueDiffOn_Icc hB x hx)

/-- Ordinary first derivative `deriv (mixedGreenOp B h) x = mixedGreenOpDeriv B h x` on `(0, B)`. -/
theorem deriv_mixedGreenOp {B : ℝ} {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {x : ℝ} (hx : x ∈ Ioo 0 B) :
    deriv (mixedGreenOp B h) x = mixedGreenOpDeriv B h x := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  exact derivWithin_mixedGreenOp (hx.1.trans hx.2) hh (Ioo_subset_Icc_self hx)

/-- Second relative derivative on `[0, B]`:
`derivWithin (derivWithin (mixedGreenOp B h) (Icc 0 B)) (Icc 0 B) x = -h x` for `0 < B`. -/
theorem derivWithin_derivWithin_mixedGreenOp {B : ℝ} (hB : 0 < B) {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {x : ℝ} (hx : x ∈ Icc 0 B) :
    derivWithin (derivWithin (mixedGreenOp B h) (Icc 0 B)) (Icc 0 B) x = -h x := by
  have hd1 : EqOn (derivWithin (mixedGreenOp B h) (Icc 0 B)) (mixedGreenOpDeriv B h) (Icc 0 B) :=
    fun _ hs ↦ derivWithin_mixedGreenOp hB hh hs
  rw [derivWithin_congr hd1 (hd1 hx)]
  exact (hasDerivWithinAt_mixedGreenOpDeriv hh hx).derivWithin (uniqueDiffOn_Icc hB x hx)

/-- Ordinary second derivative `deriv (deriv (mixedGreenOp B h)) x = -h x` on `(0, B)`. -/
theorem deriv_deriv_mixedGreenOp {B : ℝ} {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {x : ℝ} (hx : x ∈ Ioo 0 B) :
    deriv (deriv (mixedGreenOp B h)) x = -h x := by
  rw [← derivWithin2_eq_deriv2_of_mem_Ioo hx]
  exact derivWithin_derivWithin_mixedGreenOp (hx.1.trans hx.2) hh (Ioo_subset_Icc_self hx)

/-- Uniqueness and Green representation for the mixed BVP with interior ODE `-u'' = h` on `(0, B)`:
any `C²` function `u` on `[0, B]` with `u 0 = u_b`, `derivWithin u (Icc 0 B) B = 0`, and
`-deriv (deriv u) x = h x` on `(0, B)` agrees with `x ↦ u_b + mixedGreenOp B h x` on `[0, B]`. -/
theorem eqOn_add_mixedGreenOp_of_deriv_Ioo {B : ℝ} (hB : 0 < B) {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {u_b : E} {u : ℝ → E}
    (hu : ContDiffOn ℝ 2 u (Icc 0 B)) (hu0 : u 0 = u_b)
    (huB : derivWithin u (Icc 0 B) B = 0)
    (hode : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x = h x) :
    EqOn u (fun x ↦ u_b + mixedGreenOp B h x) (Icc 0 B) := by
  have hud := uniqueDiffOn_Icc hB
  let g : ℝ → E := fun x ↦ u_b + mixedGreenOp B h x
  have hg : ContDiffOn ℝ 2 g (Icc 0 B) := contDiffOn_const.add (contDiffOn_two_mixedGreenOp hB hh)
  let w : ℝ → E := fun x ↦ u x - g x
  have hw : ContDiffOn ℝ 2 w (Icc 0 B) := hu.sub hg
  let w' : ℝ → E := derivWithin w (Icc 0 B)
  have hw'_cont : ContinuousOn w' (Icc 0 B) :=
    (contDiffOn_two_contDiffOn_one_derivWithin hB hw).continuousOn
  have hw'_deriv : ∀ x ∈ Ioo 0 B, HasDerivAt w' 0 x := fun x hx ↦ by
    have heq : w' =ᶠ[𝓝 x] deriv w := eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hdw : deriv w =ᶠ[𝓝 x] fun s ↦ deriv u s - deriv (mixedGreenOp B h) s :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs ↦ by
        have hdg : HasDerivAt g (deriv (mixedGreenOp B h) s) s := by
          simpa [g] using (contDiffOn_two_hasDerivAt_Ioo
            (contDiffOn_two_mixedGreenOp hB hh) hs).const_add u_b
        exact ((contDiffOn_two_hasDerivAt_Ioo hu hs).fun_sub hdg).deriv
    have hd2 : HasDerivAt (fun s ↦ deriv u s - deriv (mixedGreenOp B h) s) 0 x := by
      convert (contDiffOn_two_deriv_hasDerivAt_Ioo hu hx).fun_sub
        (contDiffOn_two_deriv_hasDerivAt_Ioo (contDiffOn_two_mixedGreenOp hB hh) hx) using 1
      rw [deriv_deriv_mixedGreenOp hh hx, ← hode x hx, sub_neg_eq_add, add_neg_cancel]
    exact hd2.congr_of_eventuallyEq (heq.trans hdw)
  have hB_mem : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  have hw'B : w' B = 0 := by
    have hdgB : HasDerivWithinAt g 0 (Icc 0 B) B := by
      simpa [g, mixedGreenOpDeriv_self] using
        (hasDerivWithinAt_mixedGreenOp hh hB_mem).const_add u_b
    rw [show w' B = derivWithin w (Icc 0 B) B from rfl,
      ((contDiffOn_two_hasDerivWithinAt hu hB_mem).fun_sub hdgB).derivWithin (hud B hB_mem),
      huB, sub_self]
  have hw_deriv : ∀ x ∈ Ioo 0 B, HasDerivAt w 0 x := fun x hx ↦ by
    have hd := contDiffOn_two_hasDerivAt_Ioo hw hx
    have hwx : deriv w x = 0 := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact (eq_on_Icc_of_hasDerivAt_zero hB hw'_cont hw'_deriv hB_mem
        (Ioo_subset_Icc_self hx)).trans hw'B
    rwa [hwx] at hd
  intro x hx
  have hw_eq := eq_on_Icc_of_hasDerivAt_zero hB hw.continuousOn hw_deriv ⟨le_rfl, hB.le⟩ hx
  rw [show w 0 = 0 by simp [w, g, hu0]] at hw_eq
  exact sub_eq_zero.mp hw_eq

/-- Exact mixed Dirichlet–Neumann BVP representation equivalence on `[0, B]` (`derivWithin` form):
for `0 < B` and continuous `h` on `[0, B]`, `u` is `C²` on `[0, B]` with `u 0 = u_b`,
`derivWithin u (Icc 0 B) B = 0`, and `-derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x = h x` on
`[0, B]` if and only if `u` agrees with `x ↦ u_b + mixedGreenOp B h x` on `[0, B]`. -/
theorem eqOn_add_mixedGreenOp_iff {B : ℝ} (hB : 0 < B) {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {u_b : E} {u : ℝ → E} :
    (ContDiffOn ℝ 2 u (Icc 0 B) ∧ u 0 = u_b ∧ derivWithin u (Icc 0 B) B = 0 ∧
      ∀ x ∈ Icc 0 B, -derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x = h x) ↔
      EqOn u (fun x ↦ u_b + mixedGreenOp B h x) (Icc 0 B) := by
  have hud := uniqueDiffOn_Icc hB
  let v : ℝ → E := fun x ↦ u_b + mixedGreenOp B h x
  have hv_cd : ContDiffOn ℝ 2 v (Icc 0 B) :=
    contDiffOn_const.add (contDiffOn_two_mixedGreenOp hB hh)
  have hv_d1 : EqOn (derivWithin v (Icc 0 B)) (mixedGreenOpDeriv B h) (Icc 0 B) := fun x hx ↦ by
    simpa [v] using ((hasDerivWithinAt_mixedGreenOp hh hx).const_add u_b).derivWithin (hud x hx)
  constructor
  · rintro ⟨hu, hu0, huB, hode⟩
    refine eqOn_add_mixedGreenOp_of_deriv_Ioo hB hh hu hu0 huB fun x hx ↦ ?_
    rw [← derivWithin2_eq_deriv2_of_mem_Ioo (a := 0) (b := B) hx]
    exact hode x (Ioo_subset_Icc_self hx)
  · intro hEq
    have hu_d1 : EqOn (derivWithin u (Icc 0 B)) (mixedGreenOpDeriv B h) (Icc 0 B) :=
      fun x hx ↦ (derivWithin_congr hEq (hEq hx)).trans (hv_d1 hx)
    refine ⟨hv_cd.congr hEq, (hEq ⟨le_rfl, hB.le⟩).trans (by dsimp [v]; simp),
      (hu_d1 ⟨hB.le, le_rfl⟩).trans (mixedGreenOpDeriv_self B h), fun x hx ↦ ?_⟩
    rw [derivWithin_congr hu_d1 (hu_d1 hx),
      (hasDerivWithinAt_mixedGreenOpDeriv hh hx).derivWithin (hud x hx), neg_neg]

/-- Exact mixed Dirichlet–Neumann BVP representation equivalence (`Ioo 0 B` ordinary-derivative
form): for `0 < B` and continuous `h` on `[0, B]`, `u` is `C²` on `[0, B]` with `u 0 = u_b`,
`derivWithin u (Icc 0 B) B = 0`, and `-deriv (deriv u) x = h x` on `(0, B)` if and only if `u`
agrees with `x ↦ u_b + mixedGreenOp B h x` on `[0, B]`. -/
theorem eqOn_add_mixedGreenOp_iff_deriv_Ioo {B : ℝ} (hB : 0 < B) {h : ℝ → E}
    (hh : ContinuousOn h (Icc 0 B)) {u_b : E} {u : ℝ → E} :
    (ContDiffOn ℝ 2 u (Icc 0 B) ∧ u 0 = u_b ∧ derivWithin u (Icc 0 B) B = 0 ∧
      ∀ x ∈ Ioo 0 B, -deriv (deriv u) x = h x) ↔
      EqOn u (fun x ↦ u_b + mixedGreenOp B h x) (Icc 0 B) := by
  constructor
  · rintro ⟨hu, hu0, huB, hode⟩
    exact eqOn_add_mixedGreenOp_of_deriv_Ioo hB hh hu hu0 huB hode
  · intro hEq
    obtain ⟨hu, hu0, huB, hode⟩ := (eqOn_add_mixedGreenOp_iff hB hh).mpr hEq
    refine ⟨hu, hu0, huB, fun x hx ↦ ?_⟩
    rw [← derivWithin2_eq_deriv2_of_mem_Ioo (a := 0) (b := B) hx]
    exact hode x (Ioo_subset_Icc_self hx)

end MixedGreenComplete

/-! ### 2. Maximum & Comparison Principles with Right Neumann Boundary (`u'(B) = 0`) -/

/-- Right-endpoint Neumann maximum test: if `0 < B`, `u` is `C²` on `[0, B]`,
`derivWithin u (Icc 0 B) B ≤ 0`, and `u` attains its maximum over `[0, B]` at `B`, then
`derivWithin u (Icc 0 B) B = 0` and `derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) B ≤ 0`. -/
theorem derivWithin_eq_zero_and_derivWithin2_nonpos_of_isMaxOn_right {B : ℝ} (hB : 0 < B)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 B))
    (hB' : derivWithin u (Icc 0 B) B ≤ 0) (hmax : IsMaxOn u (Icc 0 B) B) :
    derivWithin u (Icc 0 B) B = 0 ∧
      derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) B ≤ 0 := by
  have hB_mem : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  have hsdiff : Ioo 0 B ⊆ Icc 0 B \ {B} := fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.2.ne⟩
  have hne : (𝓝[Ioo 0 B] B).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hB.ne]; exact hB_mem)
  have hslope1 : Tendsto (slope u B) (𝓝[Ioo 0 B] B) (𝓝 (derivWithin u (Icc 0 B) B)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp
      (contDiffOn_two_hasDerivWithinAt hu hB_mem)).mono_left (nhdsWithin_mono B hsdiff)
  have hd1_nonneg : 0 ≤ derivWithin u (Icc 0 B) B :=
    ge_of_tendsto hslope1 (eventually_nhdsWithin_of_forall fun x hx ↦ by
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax (Ioo_subset_Icc_self hx)))
        (sub_nonpos.mpr hx.2.le))
  have hd1_zero : derivWithin u (Icc 0 B) B = 0 := le_antisymm hB' hd1_nonneg
  refine ⟨hd1_zero, ?_⟩
  by_contra hd2_pos; push Not at hd2_pos
  have hslope2 : Tendsto (slope (derivWithin u (Icc 0 B)) B) (𝓝[Ioo 0 B] B)
      (𝓝 (derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) B)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp
      (contDiffOn_two_hasDerivWithinAt_derivWithin hB hu hB_mem)).mono_left
      (nhdsWithin_mono B hsdiff)
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope2 _ hd2_pos
  let x₀ : ℝ := max (B / 2) (B - δ / 2)
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (half_pos hB) (le_max_left _ _)
  have hx₀_lt : x₀ < B := max_lt (half_lt_self hB) (by linarith)
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope u (deriv u) hx₀_lt
    (hu.continuousOn.mono (Icc_subset_Icc hx₀_pos.le le_rfl))
    fun s hs ↦ contDiffOn_two_hasDerivAt_Ioo hu ⟨hx₀_pos.trans hs.1, hs.2⟩
  have hc_Ioo : c ∈ Ioo 0 B := ⟨hx₀_pos.trans hc.1, hc.2⟩
  have hlt := hball hc_Ioo (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    linarith [hc.1, le_max_right (B / 2) (B - δ / 2)])
  rw [Real.dist_eq, slope_def_field, hd1_zero, sub_zero] at hlt
  have hslope_pos : 0 < derivWithin u (Icc 0 B) c / (c - B) := by linarith [(abs_lt.mp hlt).1]
  have huc_neg : deriv u c < 0 := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)]
    rcases div_pos_iff.mp hslope_pos with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith [hc.2]
  have huc_nonneg : 0 ≤ deriv u c := by
    rw [hmv]
    exact div_nonneg (sub_nonneg.mpr (hmax ⟨hx₀_pos.le, hx₀_lt.le⟩)) (sub_nonneg.mpr hx₀_lt.le)
  linarith

/-- Right-endpoint Neumann minimum test: if `0 < B`, `u` is `C²` on `[0, B]`,
`0 ≤ derivWithin u (Icc 0 B) B`, and `u` attains its minimum over `[0, B]` at `B`, then
`derivWithin u (Icc 0 B) B = 0` and `0 ≤ derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) B`. -/
theorem derivWithin_eq_zero_and_derivWithin2_nonneg_of_isMinOn_right {B : ℝ} (hB : 0 < B)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 B))
    (hB' : 0 ≤ derivWithin u (Icc 0 B) B) (hmin : IsMinOn u (Icc 0 B) B) :
    derivWithin u (Icc 0 B) B = 0 ∧
      0 ≤ derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) B := by
  have hud := uniqueDiffOn_Icc hB
  have hB_mem : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  have hd1_neg : EqOn (derivWithin (fun x ↦ -u x) (Icc 0 B))
      (fun x ↦ -derivWithin u (Icc 0 B) x) (Icc 0 B) :=
    fun x hx ↦ (contDiffOn_two_hasDerivWithinAt hu hx).neg.derivWithin (hud x hx)
  have hd2_neg : derivWithin (derivWithin (fun x ↦ -u x) (Icc 0 B)) (Icc 0 B) B =
      -derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) B := by
    rw [derivWithin_congr hd1_neg (hd1_neg hB_mem)]
    exact (contDiffOn_two_hasDerivWithinAt_derivWithin hB hu hB_mem).neg.derivWithin (hud B hB_mem)
  have h := derivWithin_eq_zero_and_derivWithin2_nonpos_of_isMaxOn_right hB hu.neg
    (by rw [hd1_neg hB_mem]; linarith) hmin.neg
  rw [hd1_neg hB_mem, hd2_neg] at h
  exact ⟨neg_eq_zero.mp h.1, neg_nonpos.mp h.2⟩

/-- Differential-inequality maximum principle with left Dirichlet (`w 0 ≤ 0`) and right Neumann
(`derivWithin w (Icc 0 B) B ≤ 0`) boundary inequalities: if `0 ≤ deriv (deriv w) x` whenever
`x ∈ Ioo 0 B` and `0 < w x`, then `w x ≤ 0` for all `x ∈ Icc 0 B`. -/
theorem nonpos_of_mixedBVP_deriv2_nonneg_of_pos {B : ℝ} (hB : 0 < B) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 B)) (hw0 : w 0 ≤ 0)
    (hwB : derivWithin w (Icc 0 B) B ≤ 0)
    (hpos : ∀ x ∈ Ioo 0 B, 0 < w x → 0 ≤ deriv (deriv w) x) :
    ∀ x ∈ Icc 0 B, w x ≤ 0 := by
  have hud := uniqueDiffOn_Icc hB
  intro x hx
  by_contra hwx; push Not at hwx
  let q : ℝ → ℝ := fun t ↦ 2 * B * t - t ^ 2
  have hq_d1 : ∀ t, HasDerivAt q (2 * B - 2 * t) t := fun t ↦ by
    simpa [q, mul_comm (2 : ℝ) t] using
      ((hasDerivAt_id t).const_mul (2 * B)).fun_sub (hasDerivAt_pow 2 t)
  have hq_d2 : ∀ t, HasDerivAt (fun s ↦ 2 * B - 2 * s) (-2) t := fun t ↦
    (((hasDerivAt_const t (2 * B)).fun_sub ((hasDerivAt_id t).const_mul 2))).congr_deriv (by ring)
  let ε : ℝ := w x / (2 * (B ^ 2 + 1))
  have hε : 0 < ε := div_pos hwx (by positivity)
  let z : ℝ → ℝ := fun t ↦ w t - ε * q t
  have hz_cd : ContDiffOn ℝ 2 z (Icc 0 B) :=
    hw.sub (contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).sub (contDiffOn_id.pow 2)))
  have hzx_pos : 0 < z x := by
    have hqx_le : q x ≤ B ^ 2 := by dsimp [q]; nlinarith [sq_nonneg (B - x)]
    have hεq : ε * q x < w x := by
      rw [show ε = w x / (2 * (B ^ 2 + 1)) from rfl, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith
    dsimp [z]; linarith
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hz_cd.continuousOn
  have hzx₀ : 0 < z x₀ := lt_of_lt_of_le hzx_pos (hmax hx)
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀.1 fun h0 ↦ by
    rw [← h0] at hzx₀; dsimp [z, q] at hzx₀; linarith
  have hwx₀_pos : 0 < w x₀ := by
    have hq_pos : 0 < q x₀ := by dsimp [q]; nlinarith [hx₀.2]
    dsimp [z] at hzx₀; nlinarith [mul_pos hε hq_pos]
  rcases lt_or_eq_of_le hx₀.2 with hx₀_lt | hx₀_eq
  · have hx₀_Ioo : x₀ ∈ Ioo 0 B := ⟨hx₀_pos, hx₀_lt⟩
    have hz_d1 : ∀ᶠ t in 𝓝 x₀, HasDerivAt z (deriv w t - ε * (2 * B - 2 * t)) t :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_Ioo) fun t ht ↦
        (contDiffOn_two_hasDerivAt_Ioo hw ht).fun_sub ((hq_d1 t).const_mul ε)
    have hz_d2 : HasDerivAt (fun t ↦ deriv w t - ε * (2 * B - 2 * t))
        (deriv (deriv w) x₀ + 2 * ε) x₀ :=
      ((contDiffOn_two_deriv_hasDerivAt_Ioo hw hx₀_Ioo).fun_sub
        ((hq_d2 x₀).const_mul ε)).congr_deriv (by ring)
    have hloc := deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
      (hmax.isLocalMax (Icc_mem_nhds hx₀_pos hx₀_lt)) hz_d1 hz_d2
    linarith [hpos x₀ hx₀_Ioo hwx₀_pos]
  · rw [hx₀_eq] at hmax hwx₀_pos
    have hB_mem : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
    have hz_d1 : EqOn (derivWithin z (Icc 0 B))
        (fun t ↦ derivWithin w (Icc 0 B) t - ε * (2 * B - 2 * t)) (Icc 0 B) := fun t ht ↦
      ((contDiffOn_two_hasDerivWithinAt hw ht).fun_sub
        ((hq_d1 t).hasDerivWithinAt.const_mul ε)).derivWithin (hud t ht)
    have hzB' : derivWithin z (Icc 0 B) B ≤ 0 := by rw [hz_d1 hB_mem]; linarith
    have hz_sign := derivWithin_eq_zero_and_derivWithin2_nonpos_of_isMaxOn_right hB hz_cd hzB' hmax
    have hzB2 : derivWithin (derivWithin z (Icc 0 B)) (Icc 0 B) B =
        derivWithin (derivWithin w (Icc 0 B)) (Icc 0 B) B + 2 * ε := by
      rw [derivWithin_congr hz_d1 (hz_d1 hB_mem)]
      exact (((contDiffOn_two_hasDerivWithinAt_derivWithin hB hw hB_mem).fun_sub
        ((hq_d2 B).hasDerivWithinAt.const_mul ε)).congr_deriv (by ring)).derivWithin (hud B hB_mem)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hw.continuousOn B hB_mem) (w B) hwx₀_pos
    let a : ℝ := max 0 (B - δ)
    have ha_lt : a < B := max_lt hB (by linarith)
    have hne : (𝓝[Ioo a B] B).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ha_lt.ne]; exact ⟨ha_lt.le, le_rfl⟩)
    have hw2_cont : Tendsto (derivWithin (derivWithin w (Icc 0 B)) (Icc 0 B)) (𝓝[Ioo a B] B)
        (𝓝 (derivWithin (derivWithin w (Icc 0 B)) (Icc 0 B) B)) :=
      ((contDiffOn_two_continuousOn_derivWithin2 hB hw) B hB_mem).mono
        fun t ht ↦ ⟨(le_max_left 0 (B - δ)).trans ht.1.le, ht.2.le⟩
    have hw2B_nonneg : 0 ≤ derivWithin (derivWithin w (Icc 0 B)) (Icc 0 B) B :=
      ge_of_tendsto hw2_cont (eventually_nhdsWithin_of_forall fun t ht ↦ by
        have ht_Ioo : t ∈ Ioo 0 B := ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
        have hwt_pos : 0 < w t := by
          have hlt := hball (Ioo_subset_Icc_self ht_Ioo) (by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
            linarith [ht.1, le_max_right 0 (B - δ)])
          rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
        rw [derivWithin2_eq_deriv2_of_mem_Ioo ht_Ioo]
        exact hpos t ht_Ioo hwt_pos)
    linarith [hz_sign.2]

/-- Non-autonomous monotone comparison principle for mixed Dirichlet–Neumann BVPs on `[0, B]`. -/
theorem le_of_nonautonMixedBVP_monotone {B : ℝ} (hB : 0 < B) {F : ℝ → ℝ → ℝ}
    (hF : ∀ x ∈ Ioo 0 B, Monotone (F x)) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 B)) (hv : ContDiffOn ℝ 2 v (Icc 0 B))
    (h0 : u 0 ≤ v 0) (hB' : derivWithin u (Icc 0 B) B ≤ derivWithin v (Icc 0 B) B)
    (hode : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + F x (u x) ≤ -deriv (deriv v) x + F x (v x)) :
    ∀ x ∈ Icc 0 B, u x ≤ v x := by
  have hB_mem : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  have hwB : derivWithin (fun x ↦ u x - v x) (Icc 0 B) B ≤ 0 := by
    rw [((contDiffOn_two_hasDerivWithinAt hu hB_mem).fun_sub
      (contDiffOn_two_hasDerivWithinAt hv hB_mem)).derivWithin (uniqueDiffOn_Icc hB B hB_mem)]
    linarith
  have hle := nonpos_of_mixedBVP_deriv2_nonneg_of_pos (w := fun t ↦ u t - v t) hB (hu.sub hv)
    (sub_nonpos.mpr h0) hwB fun x hx hpos ↦ by
      have hd1 : deriv (fun t ↦ u t - v t) =ᶠ[𝓝 x] fun t ↦ deriv u t - deriv v t :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
          ((contDiffOn_two_hasDerivAt_Ioo hu ht).fun_sub
            (contDiffOn_two_hasDerivAt_Ioo hv ht)).deriv
      rw [hd1.deriv_eq, ((contDiffOn_two_deriv_hasDerivAt_Ioo hu hx).fun_sub
        (contDiffOn_two_deriv_hasDerivAt_Ioo hv hx)).deriv]
      linarith [hode x hx, hF x hx (sub_pos.mp hpos).le]
  exact fun x hx ↦ sub_nonpos.mp (hle x hx)

/-- Nonlinear comparison principle (`Monotone φ`) for mixed Dirichlet–Neumann BVPs on `[0, B]`. -/
theorem le_of_mixedBVP_monotone {B : ℝ} (hB : 0 < B) {φ : ℝ → ℝ} (hφ : Monotone φ)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 B)) (hv : ContDiffOn ℝ 2 v (Icc 0 B))
    (h0 : u 0 ≤ v 0) (hB' : derivWithin u (Icc 0 B) B ≤ derivWithin v (Icc 0 B) B)
    (hode : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + φ (u x) ≤ -deriv (deriv v) x + φ (v x)) :
    ∀ x ∈ Icc 0 B, u x ≤ v x :=
  le_of_nonautonMixedBVP_monotone hB (fun _ _ ↦ hφ) hu hv h0 hB' hode

/-- Nonlinear comparison principle (`StrictMono φ`) for mixed Dirichlet–Neumann BVPs on `[0, B]`. -/
theorem le_of_mixedBVP_strictMono {B : ℝ} (hB : 0 < B) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {u v : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 B)) (hv : ContDiffOn ℝ 2 v (Icc 0 B))
    (h0 : u 0 ≤ v 0) (hB' : derivWithin u (Icc 0 B) B ≤ derivWithin v (Icc 0 B) B)
    (hode : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + φ (u x) ≤ -deriv (deriv v) x + φ (v x)) :
    ∀ x ∈ Icc 0 B, u x ≤ v x :=
  le_of_mixedBVP_monotone hB hφ.monotone hu hv h0 hB' hode

/-- Linear Schrödinger subsolution maximum principle with right Neumann boundary on `[0, B]`. -/
theorem nonpos_of_linearMixedBVP_subsolution {B : ℝ} (hB : 0 < B) {V w : ℝ → ℝ}
    (hV : ∀ x ∈ Ioo 0 B, 0 ≤ V x) (hw : ContDiffOn ℝ 2 w (Icc 0 B))
    (hw0 : w 0 ≤ 0) (hwB : derivWithin w (Icc 0 B) B ≤ 0)
    (hode : ∀ x ∈ Ioo 0 B, -deriv (deriv w) x + V x * w x ≤ 0) :
    ∀ x ∈ Icc 0 B, w x ≤ 0 :=
  nonpos_of_mixedBVP_deriv2_nonneg_of_pos hB hw hw0 hwB fun x hx hpos ↦ by
    nlinarith [hode x hx, mul_nonneg (hV x hx) hpos.le]

/-- Linear Schrödinger comparison principle for mixed Dirichlet–Neumann BVPs on `[0, B]`. -/
theorem le_of_linearMixedBVP {B : ℝ} (hB : 0 < B) {V u v : ℝ → ℝ}
    (hV : ∀ x ∈ Ioo 0 B, 0 ≤ V x) (hu : ContDiffOn ℝ 2 u (Icc 0 B))
    (hv : ContDiffOn ℝ 2 v (Icc 0 B)) (h0 : u 0 ≤ v 0)
    (hB' : derivWithin u (Icc 0 B) B ≤ derivWithin v (Icc 0 B) B)
    (hode : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + V x * u x ≤ -deriv (deriv v) x + V x * v x) :
    ∀ x ∈ Icc 0 B, u x ≤ v x :=
  le_of_nonautonMixedBVP_monotone (F := fun x y ↦ V x * y) hB
    (fun x hx _ _ hab ↦ mul_le_mul_of_nonneg_left hab (hV x hx)) hu hv h0 hB' hode

/-- Uniqueness on `[0, B]` for solutions of `-u'' + φ(u) = g` with identical mixed boundary data
under `Monotone φ`. -/
theorem eqOn_of_mixedBVP_monotone {B : ℝ} (hB : 0 < B) {φ g u v : ℝ → ℝ}
    (hφ : Monotone φ) (hu : ContDiffOn ℝ 2 u (Icc 0 B)) (hv : ContDiffOn ℝ 2 v (Icc 0 B))
    (h0 : u 0 = v 0) (hB' : derivWithin u (Icc 0 B) B = derivWithin v (Icc 0 B) B)
    (hu_ode : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + φ (u x) = g x)
    (hv_ode : ∀ x ∈ Ioo 0 B, -deriv (deriv v) x + φ (v x) = g x) :
    EqOn u v (Icc 0 B) := fun x hx ↦
  le_antisymm
    (le_of_mixedBVP_monotone hB hφ hu hv h0.le hB'.le
      (fun s hs ↦ (hu_ode s hs).trans_le (hv_ode s hs).ge) x hx)
    (le_of_mixedBVP_monotone hB hφ hv hu h0.ge hB'.ge
      (fun s hs ↦ (hv_ode s hs).trans_le (hu_ode s hs).ge) x hx)

/-! ### 3. Semilinear & Linear Existence, Uniqueness, and Box Enclosure on `[0, B]` -/

private lemma exists_bound_uncurry_Icc_zero_closedBall {F : ℝ → ℝ → ℝ} {B R : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 B ×ˢ univ)) :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 B, ∀ y ∈ closedBall (0 : ℝ) R, |F s y| ≤ M := by
  have hKc : IsCompact (Icc 0 B ×ˢ closedBall (0 : ℝ) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨M, hM⟩ := (hKc.image_of_continuousOn
    ((hF.mono (prod_mono Subset.rfl (subset_univ _))).norm)).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M 0, le_max_right M 0, fun s hs y hy ↦ ?_⟩
  have hm := hM ⟨(s, y), ⟨hs, hy⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at hm
  exact hm.trans (le_max_left M 0)

private lemma exists_delta_uncurry_Icc_zero_closedBall {F : ℝ → ℝ → ℝ} {B R ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 B ×ˢ univ)) :
    ∃ δ > 0, ∀ s ∈ Icc 0 B, ∀ x ∈ closedBall (0 : ℝ) R, ∀ y ∈ closedBall (0 : ℝ) R,
      dist x y < δ → dist (F s x) (F s y) < ε := by
  have hKc : IsCompact (Icc 0 B ×ˢ closedBall (0 : ℝ) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous (hF.mono (prod_mono Subset.rfl (subset_univ _)))) ε hε
  exact ⟨δ, hδ, fun s hs x hx y hy hxy ↦ hδs (s, x) ⟨hs, hx⟩ (s, y) ⟨hs, hy⟩
    (by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg])⟩

private lemma schaefer_apriori_nonautonMixedBVP {B u_b K θ : ℝ} (hB : 0 < B) (hK_nn : 0 ≤ K)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {F : ℝ → ℝ → ℝ} (hF_mono : ∀ x ∈ Ioo 0 B, Monotone (F x))
    (hF0 : ∀ x ∈ Icc 0 B, |F x 0| ≤ K) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 B))
    (hu0 : u 0 = θ * u_b) (huB : derivWithin u (Icc 0 B) B = 0)
    (hode : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + θ * F x (u x) = 0) :
    ∀ x ∈ Icc 0 B, |u x| ≤ |u_b| + K * (B ^ 2 / 2) := by
  have hud := uniqueDiffOn_Icc hB
  have hB_mem : B ∈ Icc 0 B := ⟨hB.le, le_rfl⟩
  let vp : ℝ → ℝ := fun x ↦ |u_b| + K * (B * x - x ^ 2 / 2)
  let vm : ℝ → ℝ := -vp
  have hvp_cd : ContDiffOn ℝ 2 vp (Icc 0 B) :=
    contDiffOn_const.add (contDiffOn_const.mul
      ((contDiffOn_const.mul contDiffOn_id).sub ((contDiffOn_id.pow 2).div_const 2)))
  have hvp_d1 : ∀ x, HasDerivAt vp (K * (B - x)) x := fun x ↦ by
    simpa [vp] using (((hasDerivAt_id x).const_mul B).fun_sub
      ((hasDerivAt_pow 2 x).div_const 2)).const_mul K |>.const_add |u_b|
  have hvp_d2 : ∀ x, HasDerivAt (fun s ↦ K * (B - s)) (-K) x := fun x ↦
    (((hasDerivAt_const x B).fun_sub (hasDerivAt_id x)).const_mul K).congr_deriv (by ring)
  have hvp_B : derivWithin vp (Icc 0 B) B = 0 := by
    rw [(hvp_d1 B).hasDerivWithinAt.derivWithin (hud B hB_mem)]; ring
  have hvm_B : derivWithin vm (Icc 0 B) B = 0 := by
    rw [(hvp_d1 B).neg.hasDerivWithinAt.derivWithin (hud B hB_mem)]; ring
  have hvp_nn : ∀ x ∈ Icc 0 B, 0 ≤ vp x := fun x hx ↦
    add_nonneg (abs_nonneg _) (mul_nonneg hK_nn (by nlinarith [hx.1, hx.2]))
  have hθ_mono : ∀ x ∈ Ioo 0 B, Monotone (fun y ↦ θ * F x y) :=
    fun x hx _ _ hab ↦ mul_le_mul_of_nonneg_left (hF_mono x hx hab) hθ0
  have hu_le_vp : ∀ x ∈ Icc 0 B, u x ≤ vp x :=
    le_of_nonautonMixedBVP_monotone hB hθ_mono hu hvp_cd
      (by dsimp [vp]; rw [hu0]; nlinarith [le_abs_self u_b, abs_nonneg u_b])
      (by rw [huB, hvp_B]) fun x hx ↦ by
        rw [hode x hx, show deriv vp = fun s ↦ K * (B - s) from funext fun s ↦ (hvp_d1 s).deriv,
          (hvp_d2 x).deriv, neg_neg]
        have hF0_ge : -K ≤ F x 0 := (abs_le.mp (hF0 x (Ioo_subset_Icc_self hx))).1
        have h2 : θ * (-K) ≤ θ * F x (vp x) :=
          mul_le_mul_of_nonneg_left
            (hF0_ge.trans (hF_mono x hx (hvp_nn x (Ioo_subset_Icc_self hx)))) hθ0
        nlinarith
  have hvm_le_u : ∀ x ∈ Icc 0 B, vm x ≤ u x :=
    le_of_nonautonMixedBVP_monotone hB hθ_mono hvp_cd.neg hu
      (by dsimp [vm, vp]; rw [hu0]; nlinarith [neg_abs_le u_b, abs_nonneg u_b])
      (by rw [huB, hvm_B]) fun x hx ↦ by
        have hvm_d2 : HasDerivAt (fun s ↦ -(K * (B - s))) K x :=
          (hvp_d2 x).neg.congr_deriv (by ring)
        rw [hode x hx, show deriv vm = fun s ↦ -(K * (B - s)) from
          funext fun s ↦ (hvp_d1 s).neg.deriv, hvm_d2.deriv]
        have hF0_le : F x 0 ≤ K := (abs_le.mp (hF0 x (Ioo_subset_Icc_self hx))).2
        have h1 : θ * F x (vm x) ≤ θ * K := mul_le_mul_of_nonneg_left
          ((hF_mono x hx (neg_nonpos.mpr (hvp_nn x (Ioo_subset_Icc_self hx)))).trans hF0_le) hθ0
        nlinarith
  intro x hx
  refine (abs_le.mpr ⟨hvm_le_u x hx, hu_le_vp x hx⟩).trans ?_
  dsimp [vp]; nlinarith [sq_nonneg (B - x)]

/-- **Non-autonomous monotone mixed Dirichlet–Neumann BVP existence and uniqueness**:
for `0 < B`, `u_b : ℝ`, and `F : ℝ → ℝ → ℝ` continuous on `[0, B] × ℝ` with `y ↦ F x y` monotone
for each `x ∈ (0, B)`, there exists a `C²` solution `u` on `[0, B]` (unique on `[0, B]`) of
`-u''(x) + F(x, u(x)) = 0` with `u(0) = u_b` and `u'(B) = 0`. -/
theorem existsUnique_contDiffOn_nonautonMixedBVP_of_monotone {B : ℝ} (hB : 0 < B) (u_b : ℝ)
    {F : ℝ → ℝ → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 B ×ˢ univ))
    (hF_mono : ∀ x ∈ Ioo 0 B, Monotone (F x)) :
    ∃ u : ℝ → ℝ,
      ContDiffOn ℝ 2 u (Icc 0 B) ∧ u 0 = u_b ∧ derivWithin u (Icc 0 B) B = 0 ∧
      (∀ x ∈ Icc 0 B, -derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x + F x (u x) = 0) ∧
      (∀ x ∈ Ioo 0 B, -deriv (deriv u) x + F x (u x) = 0) ∧
      ∀ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Icc 0 B) → v 0 = u_b → derivWithin v (Icc 0 B) B = 0 →
        (∀ x ∈ Ioo 0 B, -deriv (deriv v) x + F x (v x) = 0) → EqOn v u (Icc 0 B) := by
  obtain ⟨K, hK_nn, hK0⟩ := exists_bound_uncurry_Icc_zero_closedBall (R := 0) hF_cont
  have hF0 : ∀ x ∈ Icc 0 B, |F x 0| ≤ K := fun x hx ↦ hK0 x hx 0 (mem_closedBall_self le_rfl)
  let R : ℝ := |u_b| + K * (B ^ 2 / 2)
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  let clamp : ℝ → Icc 0 B := fun s ↦
    ⟨max 0 (min s B), le_max_left _ _, max_le hB.le (min_le_right _ _)⟩
  have hcl : ∀ {s : ℝ} (hs : s ∈ Icc 0 B), clamp s = ⟨s, hs⟩ := fun hs ↦ by
    ext; simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let rhs : C(Icc 0 B, ℝ) → ℝ → ℝ := fun v s ↦ -F s (v (clamp s))
  have hrhs : ∀ v : C(Icc 0 B, ℝ), ContinuousOn (rhs v) (Icc 0 B) := fun v ↦
    (hF_cont.comp (continuousOn_id.prodMk (v.continuous.comp
      ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)).continuousOn)
      fun _ hs ↦ ⟨hs, trivial⟩).neg
  let T : C(Icc 0 B, ℝ) → C(Icc 0 B, ℝ) := fun v ↦
    ⟨fun x ↦ u_b + mixedGreenOp B (rhs v) x.1,
      continuous_const.add (((contDiffOn_two_mixedGreenOp hB (hrhs v)).continuousOn).comp_continuous
        continuous_subtype_val fun x ↦ x.2)⟩
  have hS : SchaeferBounded T R := fun v θ hθ0 hθ1 hv ↦ by
    have hhθ : ContinuousOn (fun s ↦ θ • rhs v s) (Icc 0 B) :=
      (continuousOn_const (c := θ)).smul (hrhs v)
    let u : ℝ → ℝ := fun x ↦ θ * u_b + mixedGreenOp B (fun s ↦ θ • rhs v s) x
    have hu_eq : ∀ {x : ℝ} (hx : x ∈ Icc 0 B), u x = v ⟨x, hx⟩ := fun {x} hx ↦ by
      rw [congrArg (fun f : C(Icc 0 B, ℝ) ↦ f ⟨x, hx⟩) hv]
      change θ * u_b + mixedGreenOp B (fun s ↦ θ • rhs v s) x =
        θ * (u_b + mixedGreenOp B (rhs v) x)
      rw [mixedGreenOp_smul, smul_eq_mul, mul_add]
    obtain ⟨hu_cd, hu0, huB, hu_ode⟩ :=
      (eqOn_add_mixedGreenOp_iff_deriv_Ioo hB hhθ (u_b := θ * u_b) (u := u)).mpr fun _ _ ↦ rfl
    have hb := schaefer_apriori_nonautonMixedBVP hB hK_nn hθ0 hθ1 hF_mono hF0 hu_cd hu0 huB
      fun x hx ↦ by
        have heq := hu_ode x hx
        simp only [rhs, smul_eq_mul, mul_neg, hcl (Ioo_subset_Icc_self hx),
          ← hu_eq (Ioo_subset_Icc_self hx)] at heq
        linarith
    exact (ContinuousMap.norm_le _ hR_nn).mpr fun x ↦ by
      rw [Real.norm_eq_abs, ← hu_eq x.2]; exact hb x.1 x.2
  have hT_cont : Continuous T := by
    rw [Metric.continuous_iff]; intro v₀ ε hε
    let c : ℝ := B ^ 2 / 2 + 1; have hc_pos : 0 < c := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁s⟩ :=
      exists_delta_uncurry_Icc_zero_closedBall (R := ‖v₀‖ + 1) (ε := ε / c) (by positivity) hF_cont
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun v hv ↦ ?_⟩
    have hv₁ : dist v v₀ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv₂ : dist v v₀ < δ₁ := lt_of_lt_of_le hv (min_le_right _ _)
    have hdiff : ∀ s ∈ Icc 0 B, ‖rhs v s - rhs v₀ s‖ ≤ ε / c := fun s hs ↦ by
      have hd_pt : ‖v ⟨s, hs⟩ - v₀ ⟨s, hs⟩‖ ≤ dist v v₀ := by
        rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (v - v₀) ⟨s, hs⟩
      have hv_ball : v ⟨s, hs⟩ ∈ closedBall (0 : ℝ) (‖v₀‖ + 1) :=
        mem_closedBall_zero_iff.mpr <| by
          linarith [norm_le_insert' (v ⟨s, hs⟩) (v₀ ⟨s, hs⟩),
            ContinuousMap.norm_coe_le_norm v₀ ⟨s, hs⟩]
      have hv₀_ball : v₀ ⟨s, hs⟩ ∈ closedBall (0 : ℝ) (‖v₀‖ + 1) :=
        mem_closedBall_zero_iff.mpr
          ((ContinuousMap.norm_coe_le_norm v₀ ⟨s, hs⟩).trans (by linarith))
      have hlt := hδ₁s s hs (v₀ ⟨s, hs⟩) hv₀_ball (v ⟨s, hs⟩) hv_ball
        (by rw [dist_comm, dist_eq_norm]; exact hd_pt.trans_lt hv₂)
      rw [Real.dist_eq] at hlt
      simpa only [rhs, hcl hs, Real.norm_eq_abs, neg_sub_neg] using hlt.le
    rw [dist_eq_norm]
    have hnorm : ‖T v - T v₀‖ ≤ (B ^ 2 / 2) * (ε / c) :=
      (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
        have heq : (T v - T v₀) x = mixedGreenOp B (fun s ↦ rhs v s - rhs v₀ s) x.1 := by
          change (u_b + mixedGreenOp B (rhs v) x.1) - (u_b + mixedGreenOp B (rhs v₀) x.1) = _
          rw [add_sub_add_left_eq_sub, mixedGreenOp_sub (hrhs v) (hrhs v₀) x.2]
        rw [heq]; exact norm_mixedGreenOp_le hdiff x.2
    exact hnorm.trans_lt (by
      rw [← mul_div_assoc, mul_comm (B ^ 2 / 2) ε, mul_div_assoc]
      exact mul_lt_of_lt_one_right hε ((div_lt_one hc_pos).mpr (by dsimp [c]; linarith)))
  obtain ⟨M', hM'_nn, hM'⟩ := exists_bound_uncurry_Icc_zero_closedBall (R := R + 1) hF_cont
  let S : Set C(Icc 0 B, ℝ) := closedBall 0 (R + 1)
  have hF_M' : ∀ v ∈ S, ∀ s ∈ Icc 0 B, ‖rhs v s‖ ≤ M' := fun v hv s hs ↦ by
    simpa [rhs, hcl hs, Real.norm_eq_abs] using hM' s hs (v ⟨s, hs⟩) (mem_closedBall_zero_iff.mpr
      ((ContinuousMap.norm_coe_le_norm v ⟨s, hs⟩).trans (mem_closedBall_zero_iff.mp hv)))
  let Kl : NNReal := ⟨B * M', by positivity⟩
  have hLip : ∀ v : S, LipschitzWith Kl (T v.1) := fun v ↦
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
      change ‖(u_b + mixedGreenOp B (rhs v.1) x₁.1) - (u_b + mixedGreenOp B (rhs v.1) x₂.1)‖ ≤
        (B * M') * |x₁.1 - x₂.1|
      rw [add_sub_add_left_eq_sub]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := mixedGreenOp B (rhs v.1)) (f' := mixedGreenOpDeriv B (rhs v.1)) (C := B * M')
        (fun _ hs ↦ hasDerivWithinAt_mixedGreenOp (hrhs v.1) hs)
        (fun _ hs ↦ norm_mixedGreenOpDeriv_le (hF_M' v.1 v.2) hs)
        (convex_Icc 0 B) x₂.2 x₁.2
      rwa [Real.norm_eq_abs] at hmv
  have hK_comp : IsCompact (closure (range fun v : S ↦ T v.1)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (LipschitzWith.uniformEquicontinuous (fun v : S ↦ ⇑(T v.1)) Kl hLip).equicontinuous
      fun x ↦ ⟨closedBall 0 (|u_b| + (B ^ 2 / 2) * M'), isCompact_closedBall 0 _, fun v ↦
        mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
          (by rw [Real.norm_eq_abs]; linarith [norm_mixedGreenOp_le (hF_M' v.1 v.2) x.2]))⟩
  obtain ⟨v, -, hv_fp⟩ := exists_fixed_point_of_schaeferBounded hR_nn hS hT_cont hK_comp
    fun v hv ↦ subset_closure ⟨⟨v, hv⟩, rfl⟩
  let u : ℝ → ℝ := fun x ↦ u_b + mixedGreenOp B (rhs v) x
  have hu_eq : ∀ {x : ℝ} (hx : x ∈ Icc 0 B), u x = v ⟨x, hx⟩ := fun hx ↦
    congrArg (fun f : C(Icc 0 B, ℝ) ↦ f ⟨_, hx⟩) hv_fp
  obtain ⟨hu_cd, hu0, huB, hu_ode_Icc⟩ :=
    (eqOn_add_mixedGreenOp_iff hB (hrhs v) (u_b := u_b) (u := u)).mpr fun _ _ ↦ rfl
  have hu_Icc : ∀ x ∈ Icc 0 B,
      -derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x + F x (u x) = 0 := fun x hx ↦ by
    have heq := hu_ode_Icc x hx
    simp only [rhs, hcl hx, ← hu_eq hx] at heq
    linarith
  have hu_Ioo : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + F x (u x) = 0 := fun x hx ↦ by
    rw [← derivWithin2_eq_deriv2_of_mem_Ioo (a := 0) (b := B) hx]
    exact hu_Icc x (Ioo_subset_Icc_self hx)
  refine ⟨u, hu_cd, hu0, huB, hu_Icc, hu_Ioo, fun w hw hw0 hwB hw_ode x hx ↦ le_antisymm ?_ ?_⟩
  · exact le_of_nonautonMixedBVP_monotone hB hF_mono hw hu_cd (hw0.trans hu0.symm).le
      (hwB.trans huB.symm).le (fun s hs ↦ (hw_ode s hs).trans_le (hu_Ioo s hs).ge) x hx
  · exact le_of_nonautonMixedBVP_monotone hB hF_mono hu_cd hw (hu0.trans hw0.symm).le
      (huB.trans hwB.symm).le (fun s hs ↦ (hu_Ioo s hs).trans_le (hw_ode s hs).ge) x hx

/-- **Semilinear monotone mixed Dirichlet–Neumann BVP existence and uniqueness**:
for `0 < B`, `u_b : ℝ`, continuous monotone `φ : ℝ → ℝ`, and continuous `g` on `[0, B]`, there
exists a `C²` function `u` on `[0, B]` (unique on `[0, B]`) satisfying `u 0 = u_b`,
`derivWithin u (Icc 0 B) B = 0`, and
`-derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x + φ (u x) = g x` for all `x ∈ [0, B]`. -/
theorem existsUnique_contDiffOn_mixedBVP_of_monotone {B : ℝ} (hB : 0 < B) (u_b : ℝ)
    {φ g : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_mono : Monotone φ)
    (hg : ContinuousOn g (Icc 0 B)) :
    ∃ u : ℝ → ℝ,
      ContDiffOn ℝ 2 u (Icc 0 B) ∧ u 0 = u_b ∧ derivWithin u (Icc 0 B) B = 0 ∧
      (∀ x ∈ Icc 0 B, -derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x + φ (u x) = g x) ∧
      (∀ x ∈ Ioo 0 B, -deriv (deriv u) x + φ (u x) = g x) ∧
      ∀ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Icc 0 B) → v 0 = u_b → derivWithin v (Icc 0 B) B = 0 →
        (∀ x ∈ Ioo 0 B, -deriv (deriv v) x + φ (v x) = g x) → EqOn v u (Icc 0 B) := by
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2 - g p.1) (Icc 0 B ×ˢ univ) :=
    (hφ_cont.comp continuous_snd).continuousOn.sub
      (hg.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 B ×ˢ univ) ↦ hp.1)
  obtain ⟨u, hu_cd, hu0, huB, hu_Icc, hu_Ioo, huniq⟩ :=
    existsUnique_contDiffOn_nonautonMixedBVP_of_monotone (F := fun x y ↦ φ y - g x) hB u_b
      hF_cont (fun _ _ _ _ hab ↦ sub_le_sub_right (hφ_mono hab) _)
  exact ⟨u, hu_cd, hu0, huB, fun x hx ↦ by linarith [hu_Icc x hx],
    fun x hx ↦ by linarith [hu_Ioo x hx],
    fun v hv hv0 hvB hv_ode ↦ huniq v hv hv0 hvB fun x hx ↦ by linarith [hv_ode x hx]⟩

/-- **Box enclosure `[0, γ]` for monotone semilinear mixed BVPs**: if `0 ≤ u_b ≤ γ`, `φ 0 ≤ 0`,
and `0 ≤ g x ≤ φ γ` on `[0, B]`, then every `C²` solution `u` of `-u'' + φ(u) = g` with
`u 0 = u_b` and `derivWithin u (Icc 0 B) B = 0` satisfies `0 ≤ u x ≤ γ` for all `x ∈ [0, B]`. -/
theorem mem_Icc_of_mixedBVP_box {B u_b γ : ℝ} (hB : 0 < B) {φ g u : ℝ → ℝ}
    (hφ : Monotone φ) (hu : ContDiffOn ℝ 2 u (Icc 0 B))
    (hu0 : u 0 = u_b) (hub0 : 0 ≤ u_b) (hubγ : u_b ≤ γ)
    (huB : derivWithin u (Icc 0 B) B = 0)
    (hode : ∀ x ∈ Icc 0 B, -derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x + φ (u x) = g x)
    (hφ0 : φ 0 ≤ 0) (hg : ∀ x ∈ Icc 0 B, 0 ≤ g x ∧ g x ≤ φ γ) :
    ∀ x ∈ Icc 0 B, 0 ≤ u x ∧ u x ≤ γ := by
  have hu_Ioo : ∀ x ∈ Ioo 0 B, -deriv (deriv u) x + φ (u x) = g x := fun x hx ↦ by
    rw [← derivWithin2_eq_deriv2_of_mem_Ioo (a := 0) (b := B) hx]
    exact hode x (Ioo_subset_Icc_self hx)
  have h_lower : ∀ x ∈ Icc 0 B, 0 ≤ u x :=
    le_of_mixedBVP_monotone hB hφ (contDiffOn_const (c := (0 : ℝ))) hu
      (hu0 ▸ hub0) (by simp [huB]) fun x hx ↦ by
        rw [deriv_const', deriv_const, neg_zero, zero_add, hu_Ioo x hx]
        exact hφ0.trans (hg x (Ioo_subset_Icc_self hx)).1
  have h_upper : ∀ x ∈ Icc 0 B, u x ≤ γ :=
    le_of_mixedBVP_monotone hB hφ hu (contDiffOn_const (c := γ))
      (hu0 ▸ hubγ) (by simp [huB]) fun x hx ↦ by
        rw [deriv_const', deriv_const, neg_zero, zero_add, hu_Ioo x hx]
        exact (hg x (Ioo_subset_Icc_self hx)).2
  exact fun x hx ↦ ⟨h_lower x hx, h_upper x hx⟩

/-- **Linear Schrödinger mixed Dirichlet–Neumann BVP existence and uniqueness**:
given `0 < B`, `u_b : ℝ`, continuous `V ≥ 0` on `[0, B]`, and continuous `f` on `[0, B]`, there
exists a `C²` function `u` on `[0, B]` (unique on `[0, B]`) solving
`-u''(x) + V(x) u(x) = f(x)` on `[0, B]` with `u 0 = u_b` and `derivWithin u (Icc 0 B) B = 0`. -/
theorem existsUnique_contDiffOn_linearMixedBVP {B : ℝ} (hB : 0 < B) (u_b : ℝ)
    {V f : ℝ → ℝ} (hV_cont : ContinuousOn V (Icc 0 B)) (hV_nn : ∀ x ∈ Icc 0 B, 0 ≤ V x)
    (hf : ContinuousOn f (Icc 0 B)) :
    ∃ u : ℝ → ℝ,
      ContDiffOn ℝ 2 u (Icc 0 B) ∧ u 0 = u_b ∧ derivWithin u (Icc 0 B) B = 0 ∧
      (∀ x ∈ Icc 0 B, -derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x + V x * u x = f x) ∧
      (∀ x ∈ Ioo 0 B, -deriv (deriv u) x + V x * u x = f x) ∧
      ∀ v : ℝ → ℝ, ContDiffOn ℝ 2 v (Icc 0 B) → v 0 = u_b → derivWithin v (Icc 0 B) B = 0 →
        (∀ x ∈ Ioo 0 B, -deriv (deriv v) x + V x * v x = f x) → EqOn v u (Icc 0 B) := by
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 * p.2 - f p.1) (Icc 0 B ×ˢ univ) :=
    ((hV_cont.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 B ×ˢ univ) ↦ hp.1).mul
      continuousOn_snd).sub (hf.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 B ×ˢ univ) ↦ hp.1)
  obtain ⟨u, hu_cd, hu0, huB, hu_Icc, hu_Ioo, huniq⟩ :=
    existsUnique_contDiffOn_nonautonMixedBVP_of_monotone (F := fun x y ↦ V x * y - f x) hB u_b
      hF_cont (fun x hx _ _ hab ↦
        sub_le_sub_right (mul_le_mul_of_nonneg_left hab (hV_nn x (Ioo_subset_Icc_self hx))) _)
  exact ⟨u, hu_cd, hu0, huB, fun x hx ↦ by linarith [hu_Icc x hx],
    fun x hx ↦ by linarith [hu_Ioo x hx],
    fun v hv hv0 hvB hv_ode ↦ huniq v hv hv0 hvB fun x hx ↦ by linarith [hv_ode x hx]⟩

/-! ### 4. Exhausting-Interval Half-Line Compactness (`B_k → +∞`) -/

private lemma exhausting_C2_deriv_bounds {B R M₀ M₂ : ℝ} (hR : 0 < R)
    (hBR : R + 1 ≤ B) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc 0 B))
    (hM₀ : ∀ x ∈ Icc 0 (R + 1), |u x| ≤ M₀)
    (hM₂ : ∀ x ∈ Icc 0 (R + 1), |derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x| ≤ M₂) :
    ∀ x ∈ Icc 0 (R + 1),
      |derivWithin u (Icc 0 B) x| ≤ 2 * M₀ + M₂ / 2 ∧
        |derivWithin (derivWithin u (Icc 0 B)) (Icc 0 B) x| ≤ M₂ := by
  have hR1 : 0 < R + 1 := by linarith
  have hsub : Icc 0 (R + 1) ⊆ Icc 0 B := Icc_subset_Icc_right hBR
  have hu_sub : ContDiffOn ℝ 2 u (Icc 0 (R + 1)) := hu.mono hsub
  have hd_eq : EqOn (derivWithin u (Icc 0 (R + 1))) (derivWithin u (Icc 0 B)) (Icc 0 (R + 1)) :=
    fun x hx ↦ derivWithin_subset hsub (uniqueDiffOn_Icc hR1 x hx)
      (hu.differentiableOn (by decide) x (hsub hx))
  have hM₂_Ioo : ∀ s ∈ Ioo 0 (R + 1), ‖deriv (deriv u) s‖ ≤ M₂ := fun s hs ↦ by
    rw [Real.norm_eq_abs,
      ← derivWithin2_eq_deriv2_of_mem_Ioo (a := 0) (b := B) ⟨hs.1, hs.2.trans_le hBR⟩]
    exact hM₂ s (Ioo_subset_Icc_self hs)
  intro x hx
  have hd1 := norm_derivWithin_le_of_contDiffOn_two_Icc (a := 0) (b := R + 1) (h := 1)
    hR1 zero_lt_one (by linarith) hu_sub
    (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hM₀ s hs) hM₂_Ioo hx
  rw [Real.norm_eq_abs, hd_eq hx] at hd1
  exact ⟨by linarith, hM₂ x hx⟩

/-- **Exhausting-interval half-line `C¹([0, ∞))` compactness**: if `B k → +∞` and on each
`[0, R + 1]` (`R > 0`) the sequence `u k` is eventually `C²` on `[0, B k]` with uniform `C⁰` and
`C²` bounds on `[0, R + 1]`, then there exist a strictly increasing subsequence `φ` and `u_lim`
with `ContDiffOn ℝ 1 u_lim (Ici 0)` such that for every `R > 0`, `u (φ k) → u_lim` and
`derivWithin (u (φ k)) (Icc 0 (B (φ k))) → derivWithin u_lim (Ici 0)` uniformly on `[0, R]`. -/
theorem exists_contDiffOn_Ici_subseq_of_exhausting_C2 {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    {u : ℕ → ℝ → ℝ}
    (h_exh : ∀ R > 0, ∃ (K₀ : ℕ) (M₀ M₂ : ℝ), ∀ k ≥ K₀,
      R + 1 ≤ B k ∧ ContDiffOn ℝ 2 (u k) (Icc 0 (B k)) ∧
      (∀ x ∈ Icc 0 (R + 1), |u k x| ≤ M₀) ∧
      (∀ x ∈ Icc 0 (R + 1),
        |derivWithin (derivWithin (u k) (Icc 0 (B k))) (Icc 0 (B k)) x| ≤ M₂)) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ → ℝ), StrictMono φ ∧ ContDiffOn ℝ 1 u_lim (Ici 0) ∧
      ∀ R > 0,
        TendstoUniformlyOn (fun k ↦ u (φ k)) u_lim atTop (Icc 0 R) ∧
        TendstoUniformlyOn (fun k ↦ derivWithin (u (φ k)) (Icc 0 (B (φ k))))
          (derivWithin u_lim (Ici 0)) atTop (Icc 0 R) := by
  classical
  obtain ⟨K_top, hB_top⟩ := (hB.eventually_ge_atTop 2).exists_forall_of_atTop
  let P : ℕ → Prop := fun k ↦ 2 ≤ B k ∧ ContDiffOn ℝ 2 (u k) (Icc 0 (B k))
  let cl : ℕ → ℝ → ℝ := fun k x ↦ max (min x (B k - 1)) 0
  have hcl_lip : ∀ k, LipschitzWith 1 (cl k) := fun k ↦
    (LipschitzWith.id.min_const (B k - 1)).max_const 0
  have hcl_mem : ∀ {k : ℕ}, 2 ≤ B k → ∀ x, cl k x ∈ Icc 0 (B k - 1) := fun hk x ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  let w : ℕ → C(ℝ, ℝ × ℝ) := fun k ↦
    if hk : P k then
      ⟨fun x ↦ (u k (cl k x), derivWithin (u k) (Icc 0 (B k)) (cl k x)), by
        have hsub : ∀ x, cl k x ∈ Icc 0 (B k) := fun x ↦
          ⟨(hcl_mem hk.1 x).1, (hcl_mem hk.1 x).2.trans (by linarith)⟩
        have hd_cont : ContinuousOn (derivWithin (u k) (Icc 0 (B k))) (Icc 0 (B k)) :=
          (contDiffOn_two_contDiffOn_one_derivWithin (by linarith [hk.1]) hk.2).continuousOn
        exact (hk.2.continuousOn.comp_continuous (hcl_lip k).continuous hsub).prodMk
          (hd_cont.comp_continuous (hcl_lip k).continuous hsub)⟩
    else 0
  have hequi : Equicontinuous fun k ↦ ⇑(w k) := fun x₀ ↦ by
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    let R : ℝ := max 0 x₀ + 2
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨K₀, M₀, M₂, hK₀⟩ := h_exh R hR
    have hfin : ∀ᶠ x in 𝓝 x₀, ∀ k ∈ Finset.range (max K₀ K_top), dist (w k x₀) (w k x) < ε :=
      (Filter.eventually_all_finset _).mpr fun k _ ↦
        Metric.tendsto_nhds.mp ((w k).continuous.tendsto x₀) ε hε |>.mono fun x hx ↦ by
          rwa [dist_comm]
    obtain ⟨δ₀, hδ₀, hball_fin⟩ := Metric.eventually_nhds_iff.mp hfin
    let M₁ : ℝ := max 0 (2 * M₀ + M₂ / 2)
    let C : ℝ := max M₁ (max 0 M₂) + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨min δ₀ (min 1 (ε / C)), lt_min hδ₀ (lt_min zero_lt_one (div_pos hε hC_pos)),
      fun x hx k ↦ ?_⟩
    rcases lt_or_ge k (max K₀ K_top) with hk_lt | hk_ge
    · exact hball_fin (lt_of_lt_of_le hx (min_le_left _ _)) k (Finset.mem_range.mpr hk_lt)
    · obtain ⟨hBR, hu_cd, hu_M₀, hu_M₂⟩ := hK₀ k ((le_max_left _ _).trans hk_ge)
      have hkP : P k := ⟨hB_top k ((le_max_right _ _).trans hk_ge), hu_cd⟩
      have hx1 : |x - x₀| < 1 := by
        simpa [Real.dist_eq] using lt_of_lt_of_le (lt_of_lt_of_le hx (min_le_right _ _))
          (min_le_left _ _)
      have hxε : |x - x₀| < ε / C := by
        simpa [Real.dist_eq] using lt_of_lt_of_le (lt_of_lt_of_le hx (min_le_right _ _))
          (min_le_right _ _)
      have hcl_in : ∀ y : ℝ, |y - x₀| < 1 → cl k y ∈ Icc 0 (R + 1) := fun y hy ↦
        ⟨le_max_right _ _, max_le ((min_le_left _ _).trans
          (by dsimp [R]; linarith [(abs_lt.mp hy).2, le_max_right 0 x₀])) (by linarith)⟩
      have hB_pos : 0 < B k := by linarith [hkP.1]
      have hsub : Icc 0 (R + 1) ⊆ Icc 0 (B k) := Icc_subset_Icc_right hBR
      have hd_bds := exhausting_C2_deriv_bounds hR hBR hu_cd hu_M₀ hu_M₂
      have hmv1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := u k) (f' := derivWithin (u k) (Icc 0 (B k))) (C := M₁)
        (fun s hs ↦ (contDiffOn_two_hasDerivWithinAt hu_cd (hsub hs)).mono hsub)
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hd_bds s hs).1.trans (le_max_right _ _))
        (convex_Icc 0 (R + 1)) (hcl_in x hx1) (hcl_in x₀ (by simp))
      have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := derivWithin (u k) (Icc 0 (B k)))
        (f' := derivWithin (derivWithin (u k) (Icc 0 (B k))) (Icc 0 (B k))) (C := max 0 M₂)
        (fun s hs ↦ (contDiffOn_two_hasDerivWithinAt_derivWithin hB_pos hu_cd (hsub hs)).mono hsub)
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hd_bds s hs).2.trans (le_max_right _ _))
        (convex_Icc 0 (R + 1)) (hcl_in x hx1) (hcl_in x₀ (by simp))
      have hcl_dist : |cl k x₀ - cl k x| ≤ |x - x₀| := by
        rw [abs_sub_comm]; simpa [Real.dist_eq] using (hcl_lip k).dist_le_mul x x₀
      have hw_eq : ∀ y, w k y = (u k (cl k y), derivWithin (u k) (Icc 0 (B k)) (cl k y)) :=
        fun y ↦ by simp [w, hkP]
      rw [hw_eq x₀, hw_eq x, Prod.dist_eq]
      have hd_fst : dist (u k (cl k x₀)) (u k (cl k x)) ≤ C * |x - x₀| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv1
        rw [Real.dist_eq]
        exact (hmv1.trans (mul_le_mul_of_nonneg_left hcl_dist (le_max_left 0 _))).trans
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_left M₁ (max 0 M₂)])
            (abs_nonneg _))
      have hd_snd : dist (derivWithin (u k) (Icc 0 (B k)) (cl k x₀))
          (derivWithin (u k) (Icc 0 (B k)) (cl k x)) ≤ C * |x - x₀| := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv2
        rw [Real.dist_eq]
        exact (hmv2.trans (mul_le_mul_of_nonneg_left hcl_dist (le_max_left 0 M₂))).trans
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_max_right M₁ (max 0 M₂)])
            (abs_nonneg _))
      exact (max_le hd_fst hd_snd).trans_lt
        ((mul_lt_mul_of_pos_left hxε hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))
  have hpt : ∀ x : ℝ, ∃ Q : Set (ℝ × ℝ), IsCompact Q ∧ ∀ k : ℕ, w k x ∈ Q := fun x ↦ by
    let R : ℝ := max 0 x + 2
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨K₀, M₀, M₂, hK₀⟩ := h_exh R hR
    let M₁ : ℝ := 2 * M₀ + M₂ / 2
    let Q₁ : Set (ℝ × ℝ) := closedBall 0 M₀ ×ˢ closedBall 0 M₁
    let Q₂ : Set (ℝ × ℝ) := ↑((Finset.range K₀).image fun k ↦ w k x)
    refine ⟨Q₁ ∪ Q₂, ((isCompact_closedBall 0 M₀).prod (isCompact_closedBall 0 M₁)).union
      (Finset.finite_toSet _).isCompact, fun k ↦ ?_⟩
    rcases lt_or_ge k K₀ with hk_lt | hk_ge
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk_lt)))
    · obtain ⟨hBR, hu_cd, hu_M₀, hu_M₂⟩ := hK₀ k hk_ge
      have hkP : P k := ⟨by dsimp [R] at hBR; linarith [le_max_left 0 x], hu_cd⟩
      have hcl_in : cl k x ∈ Icc 0 (R + 1) :=
        ⟨le_max_right _ _, max_le ((min_le_left _ _).trans
          (by dsimp [R]; linarith [le_max_right 0 x])) (by linarith)⟩
      have hd_bds := exhausting_C2_deriv_bounds hR hBR hu_cd hu_M₀ hu_M₂ (cl k x) hcl_in
      simp only [w, hkP, ↓reduceDIte, ContinuousMap.coe_mk]
      exact Or.inl ⟨mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact hu_M₀ _ hcl_in),
        mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact hd_bds.1)⟩
  obtain ⟨g, -, φ, hφ_mono, hg_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt).tendsto_subseq
      fun k ↦ subset_closure (mem_range_self k)
  let u_lim : ℝ → ℝ := fun x ↦ (g x).1
  let v_lim : ℝ → ℝ := fun x ↦ (g x).2
  have hv_cont : Continuous v_lim := continuous_snd.comp g.continuous
  have hunif_raw : ∀ R > 0,
      TendstoUniformlyOn (fun k ↦ u (φ k)) u_lim atTop (Icc 0 R) ∧
      TendstoUniformlyOn (fun k ↦ derivWithin (u (φ k)) (Icc 0 (B (φ k))))
        v_lim atTop (Icc 0 R) := by
    intro R hR
    have hRu := (tendstoLocallyUniformly_iff_forall_isCompact.mp
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg_lim)) (Icc 0 R) isCompact_Icc
    obtain ⟨K₀, _, _, hK₀⟩ := h_exh (R + 1) (by positivity)
    have hev : ∀ᶠ k in atTop, K₀ ≤ φ k := hφ_mono.tendsto_atTop.eventually_ge_atTop K₀
    refine ⟨(uniformContinuous_fst.comp_tendstoUniformlyOn hRu).congr ?_,
      (uniformContinuous_snd.comp_tendstoUniformlyOn hRu).congr ?_⟩ <;>
    · filter_upwards [hev] with k hk x hx
      obtain ⟨hBR, hu_cd, -, -⟩ := hK₀ (φ k) hk
      have hkP : P (φ k) := ⟨by linarith, hu_cd⟩
      simp [w, hkP, cl, min_eq_left (by linarith [hx.2] : x ≤ B (φ k) - 1),
        max_eq_left hx.1]
  have hu_ftc : ∀ x ∈ Ici (0 : ℝ), u_lim x = u_lim 0 + ∫ t in (0 : ℝ)..x, v_lim t := fun x hx ↦ by
    let R : ℝ := x + 1
    have hR : 0 < R := by dsimp [R]; linarith [mem_Ici.mp hx]
    obtain ⟨hu_unif, hv_unif⟩ := hunif_raw R hR
    obtain ⟨K₀, _, _, hK₀⟩ := h_exh R hR
    have hx_R : x ∈ Icc 0 R := ⟨hx, by dsimp [R]; linarith⟩
    have hsub : uIcc 0 x ⊆ Icc 0 R := uIcc_of_le hx ▸ Icc_subset_Icc_right hx_R.2
    have h_int_lim : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..x,
        derivWithin (u (φ k)) (Icc 0 (B (φ k))) t) atTop (𝓝 (∫ t in (0 : ℝ)..x, v_lim t)) := by
      refine (hv_unif.mono hsub).tendsto_intervalIntegral_of_continuousOn ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop K₀] with k hk
      obtain ⟨hBR, hu_cd, -, -⟩ := hK₀ (φ k) hk
      exact (contDiffOn_two_contDiffOn_one_derivWithin (by linarith) hu_cd).continuousOn.mono
        (hsub.trans (Icc_subset_Icc_right (by dsimp [R] at hBR; linarith)))
    have h_ev_ftc : (fun k ↦ u (φ k) x) =ᶠ[atTop]
        fun k ↦ u (φ k) 0 + ∫ t in (0 : ℝ)..x, derivWithin (u (φ k)) (Icc 0 (B (φ k))) t := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually_ge_atTop K₀] with k hk
      obtain ⟨hBR, hu_cd, -, -⟩ := hK₀ (φ k) hk
      have hB_pos : 0 < B (φ k) := by linarith
      have hsubIcc : Icc 0 x ⊆ Icc 0 (B (φ k)) :=
        Icc_subset_Icc_right (by dsimp [R] at hBR; linarith [hx_R.2])
      have hsubB : uIcc 0 x ⊆ Icc 0 (B (φ k)) := uIcc_of_le hx ▸ hsubIcc
      have hd1_cont : ContinuousOn (derivWithin (u (φ k)) (Icc 0 (B (φ k)))) (Icc 0 (B (φ k))) :=
        (contDiffOn_two_contDiffOn_one_derivWithin hB_pos hu_cd).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
        (hu_cd.continuousOn.mono hsubIcc)
        (fun t ht ↦ by
          have htB : t ∈ Ioo 0 (B (φ k)) :=
            ⟨ht.1, ht.2.trans_le (by dsimp [R] at hBR; linarith [hx_R.2])⟩
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds htB.1 htB.2)]
          exact contDiffOn_two_hasDerivAt_Ioo hu_cd htB)
        ((hd1_cont.mono hsubB).intervalIntegrable)
      linarith
    exact tendsto_nhds_unique (hu_unif.tendsto_at hx_R)
      (((hu_unif.tendsto_at ⟨le_rfl, hR.le⟩).add h_int_lim).congr' h_ev_ftc.symm)
  have hu_hasDeriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt u_lim (v_lim x) (Ici 0) x := fun x hx ↦ by
    have hprim : HasDerivAt (fun y ↦ u_lim 0 + ∫ t in (0 : ℝ)..y, v_lim t) (v_lim x) x := by
      simpa using (intervalIntegral.integral_hasDerivAt_right
        (hv_cont.intervalIntegrable 0 x)
        (hv_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x))
        hv_cont.continuousAt).const_add (u_lim 0)
    exact hprim.hasDerivWithinAt.congr (fun y hy ↦ hu_ftc y hy) (hu_ftc x hx)
  have hdu_eq : EqOn (derivWithin u_lim (Ici 0)) v_lim (Ici 0) :=
    fun x hx ↦ (hu_hasDeriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hu_cd1 : ContDiffOn ℝ 1 u_lim (Ici 0) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mpr
      ⟨fun x hx ↦ (hu_hasDeriv x hx).differentiableWithinAt, hv_cont.continuousOn.congr hdu_eq⟩
  exact ⟨φ, u_lim, hφ_mono, hu_cd1, fun R hR ↦
    ⟨(hunif_raw R hR).1, (hunif_raw R hR).2.congr_right (hdu_eq.mono Icc_subset_Ici_self).symm⟩⟩

/-! ### 5. Concrete `[Nontrivial]` Witnesses & Sharpness Counterexamples -/

/-- Closed-form evaluation `mixedGreenOpDeriv B 1 x = B - x`. -/
theorem mixedGreenOpDeriv_const_one (B x : ℝ) :
    mixedGreenOpDeriv B (fun _ : ℝ ↦ (1 : ℝ)) x = B - x := by
  simp [mixedGreenOpDeriv_def]

/-- Closed-form evaluation `mixedGreenOp B 1 x = B * x - x ^ 2 / 2`, attaining the sharp `C⁰`
norm bound `(B ^ 2 / 2) * M` at `x = B`. -/
theorem mixedGreenOp_const_one (B x : ℝ) :
    mixedGreenOp B (fun _ : ℝ ↦ (1 : ℝ)) x = B * x - x ^ 2 / 2 := by
  have hcongr : ∀ t : ℝ, (∫ s in t..B, (1 : ℝ)) = B - t := fun t ↦ by simp
  simp only [mixedGreenOp_def, hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun t : ℝ ↦ B * t - t ^ 2 / 2) (f' := fun t : ℝ ↦ B - t)
    (fun t _ ↦ by
      simpa using ((hasDerivAt_id t).const_mul B).fun_sub ((hasDerivAt_pow 2 t).div_const 2))
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)
  linarith

/-- Non-vacuity `[Nontrivial]` witness on any complete real normed space `E`: for `0 < B`, there
exists a continuous source `h : ℝ → E` with `mixedGreenOp B h B ≠ 0`. -/
theorem exists_mixedGreenOp_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {B : ℝ} (hB : 0 < B) :
    ∃ h : ℝ → E, ContinuousOn h (Icc 0 B) ∧ mixedGreenOp B h B ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v₀, continuousOn_const, ?_⟩
  have heq : mixedGreenOp B (fun _ : ℝ ↦ v₀) B = (B ^ 2 / 2) • v₀ := by
    have h1 : (fun _ : ℝ ↦ v₀) = fun s : ℝ ↦ (1 : ℝ) • v₀ := funext fun _ ↦ (one_smul ℝ v₀).symm
    rw [h1, mixedGreenOp_def]
    simp only [intervalIntegral.integral_smul_const, ← mixedGreenOp_def, mixedGreenOp_const_one]
    congr 1; ring
  rw [heq]
  exact smul_ne_zero (by positivity) hv₀

/-- Sharpness of `φ 0 ≤ 0` for nonnegativity in `ODE.mem_Icc_of_mixedBVP_box`: for `B = 1`,
`φ y = y + 1` (`φ 0 = 1 > 0`), `u_b = 0`, and `g = 0`, every `C²` solution of
`-u'' + (u + 1) = 0`, `u 0 = 0`, `derivWithin u (Icc 0 1) 1 = 0` satisfies `u 1 < 0`. -/
theorem apply_one_lt_zero_of_mixedBVP_add_one {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 1)) (hu0 : u 0 = 0)
    (hu1 : derivWithin u (Icc 0 1) 1 = 0)
    (hode : ∀ x ∈ Icc 0 1, -derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) x + (u x + 1) = 0) :
    u 1 < 0 := by
  let v : ℝ → ℝ := fun x ↦ -(2 * x - x ^ 2) / 4
  have hv_cd : ContDiffOn ℝ 2 v (Icc 0 1) :=
    (((contDiffOn_const.mul contDiffOn_id).sub (contDiffOn_id.pow 2)).neg).div_const (4 : ℝ)
  have hv_d1 : ∀ x, HasDerivAt v (-(2 - 2 * x) / 4) x := fun x ↦ by
    simpa [v, mul_comm (2 : ℝ) x] using
      ((((hasDerivAt_id x).const_mul (2 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).neg).div_const (4 : ℝ)
  have hv_d2 : ∀ x, HasDerivAt (fun s : ℝ ↦ -(2 - 2 * s) / 4) (1 / 2 : ℝ) x := fun x ↦
    (((((hasDerivAt_const x (2 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul (2 : ℝ))).neg).div_const
      (4 : ℝ))).congr_deriv (by ring)
  have hv1 : derivWithin v (Icc 0 1) 1 = 0 := by
    rw [(hv_d1 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)]
    norm_num
  have hle := le_of_mixedBVP_monotone zero_lt_one (φ := fun y ↦ y + 1)
    (fun _ _ hab ↦ by dsimp; linarith) hu hv_cd (by simp [v, hu0]) (by rw [hu1, hv1])
    fun x hx ↦ by
      have hu_x := hode x (Ioo_subset_Icc_self hx)
      rw [derivWithin2_eq_deriv2_of_mem_Ioo hx] at hu_x
      rw [hu_x, show deriv v = fun s : ℝ ↦ -(2 - 2 * s) / 4 from funext fun s ↦ (hv_d1 s).deriv,
        (hv_d2 x).deriv]
      dsimp [v]; nlinarith [sq_nonneg (1 - x)]
  have hu1_le : u 1 ≤ v 1 := hle 1 ⟨zero_le_one, le_rfl⟩
  dsimp [v] at hu1_le; linarith

/-- Active sharpness witness for `ODE.mem_Icc_of_mixedBVP_box`: `φ y = y + 1` is strictly
increasing and continuous, and the unique solution of `-u'' + (u + 1) = 0`, `u 0 = 0`,
`derivWithin u (Icc 0 1) 1 = 0` on `[0, 1]` takes a strictly negative value at `1`. -/
theorem exists_mixedBVP_strictMono_neg_at_one :
    StrictMono (fun y : ℝ ↦ y + 1) ∧ Continuous (fun y : ℝ ↦ y + 1) ∧
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 1) ∧ u 0 = 0 ∧ derivWithin u (Icc 0 1) 1 = 0 ∧
      (∀ x ∈ Icc 0 1, -derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) x + (u x + 1) = 0) ∧
      u 1 < 0 := by
  have hstrict : StrictMono (fun y : ℝ ↦ y + 1) := fun _ _ hab ↦ by dsimp; linarith
  have hcont : Continuous (fun y : ℝ ↦ y + 1) := continuous_id.add continuous_const
  obtain ⟨u, hu_cd, hu0, hu1, hu_Icc, -, -⟩ :=
    existsUnique_contDiffOn_mixedBVP_of_monotone zero_lt_one 0 hcont hstrict.monotone
      (continuousOn_const (c := (0 : ℝ)))
  exact ⟨hstrict, hcont, u, hu_cd, hu0, hu1, hu_Icc,
    apply_one_lt_zero_of_mixedBVP_add_one hu_cd hu0 hu1 hu_Icc⟩

/-- Sharpness of `Continuous φ` in `ODE.existsUnique_contDiffOn_mixedBVP_of_monotone`: for the
discontinuous strictly increasing nonlinearity `φ y := if y < 0 then y - 1 else y + 1`, there is no
`C²` function `u` on `[0, 1]` solving `-u'' + φ(u) = 0` on `[0, 1]` with `u 0 = 0` and
`derivWithin u (Icc 0 1) 1 = 0`. -/
theorem not_exists_contDiffOn_mixedBVP_jump :
    ¬ ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 1) ∧ u 0 = 0 ∧ derivWithin u (Icc 0 1) 1 = 0 ∧
      ∀ x ∈ Icc 0 1, -derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) x +
        (if u x < 0 then u x - 1 else u x + 1) = 0 := by
  rintro ⟨u, hu_cd, hu0, hu1, hode⟩
  let φ : ℝ → ℝ := fun y ↦ if y < 0 then y - 1 else y + 1
  let u₂ : ℝ → ℝ := derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1)
  have hu₂_cont : ContinuousOn u₂ (Icc 0 1) :=
    contDiffOn_two_continuousOn_derivWithin2 zero_lt_one hu_cd
  have hu₂_eq : ∀ x ∈ Icc 0 1, u₂ x = φ (u x) := fun x hx ↦ by
    dsimp [u₂, φ]; linarith [hode x hx]
  have hφ_gap : ∀ y : ℝ, φ y ≠ 0 := fun y ↦ by dsimp [φ]; split_ifs with hy <;> linarith
  have hu₂0_pos : 0 < u₂ 0 := by
    rw [hu₂_eq 0 ⟨le_rfl, zero_le_one⟩, hu0]; dsimp [φ]; norm_num
  have hall_pos : ∀ x ∈ Icc 0 1, 0 < u₂ x := fun x hx ↦ by
    refine lt_of_le_of_ne ?_ (hu₂_eq x hx ▸ hφ_gap (u x)).symm
    by_contra hneg; push Not at hneg
    have hmem : (0 : ℝ) ∈ u₂ '' Icc 0 x := intermediate_value_Icc' hx.1
      (hu₂_cont.mono (Icc_subset_Icc_right hx.2)) ⟨hneg.le, hu₂0_pos.le⟩
    rcases hmem with ⟨c, hc, hc0⟩
    exact hφ_gap (u c) ((hu₂_eq c ⟨hc.1, hc.2.trans hx.2⟩).symm.trans hc0)
  have hu_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ u x := fun x hx ↦ by
    have h := hall_pos x hx; rw [hu₂_eq x hx] at h; dsimp [φ] at h; split_ifs at h <;> linarith
  have hu_nonpos : ∀ x ∈ Icc 0 1, u x ≤ 0 :=
    nonpos_of_mixedBVP_deriv2_nonneg_of_pos zero_lt_one hu_cd hu0.le hu1.le fun x hx _ ↦ by
      rw [← derivWithin2_eq_deriv2_of_mem_Ioo hx]
      exact (hall_pos x (Ioo_subset_Icc_self hx)).le
  have hhalf_Ioo : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hu_zero : u =ᶠ[𝓝 (1 / 2 : ℝ)] 0 :=
    eventually_of_mem (Icc_mem_nhds hhalf_Ioo.1 hhalf_Ioo.2) fun x hx ↦
      le_antisymm (hu_nonpos x hx) (hu_nonneg x hx)
  have hd2_zero : deriv (deriv u) (1 / 2) = 0 := by
    have hd1 : deriv u =ᶠ[𝓝 (1 / 2 : ℝ)] 0 := hu_zero.deriv.trans (by simp)
    exact hd1.deriv_eq.trans (by simp)
  have hd2_pos : 0 < deriv (deriv u) (1 / 2) := by
    rw [← derivWithin2_eq_deriv2_of_mem_Ioo hhalf_Ioo]
    exact hall_pos (1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

/-- Full sharpness package for `ODE.existsUnique_contDiffOn_mixedBVP_of_monotone`:
`φ y := if y < 0 then y - 1 else y + 1` is strictly increasing, fails continuity, and admits no
`C²` mixed BVP solution on `[0, 1]` for `u_b = 0`, `g = 0`. -/
theorem not_exists_contDiffOn_mixedBVP_discontinuous :
    StrictMono (fun y : ℝ ↦ if y < 0 then y - 1 else y + 1) ∧
    ¬ Continuous (fun y : ℝ ↦ if y < 0 then y - 1 else y + 1) ∧
    ¬ ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 1) ∧ u 0 = 0 ∧ derivWithin u (Icc 0 1) 1 = 0 ∧
      ∀ x ∈ Icc 0 1, -derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) x +
        (if u x < 0 then u x - 1 else u x + 1) = 0 := by
  refine ⟨fun a b hab ↦ ?_, fun hcont ↦ ?_, not_exists_contDiffOn_mixedBVP_jump⟩
  · dsimp only; split_ifs with ha hb hb <;> linarith
  · have hmem : (0 : ℝ) ∈ (fun y : ℝ ↦ if y < 0 then y - 1 else y + 1) '' Icc (-1) 0 :=
      intermediate_value_Icc (by norm_num) hcont.continuousOn (by norm_num)
    rcases hmem with ⟨y, -, hy⟩
    dsimp only at hy; split_ifs at hy <;> linarith

end ODE
