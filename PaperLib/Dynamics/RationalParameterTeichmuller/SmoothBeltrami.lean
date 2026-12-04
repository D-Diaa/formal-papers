/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.RationalParameterTeichmuller.BeurlingBeltrami
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Complex.Beltrami.Holder
import TauCeti.Analysis.Complex.Beltrami.Linear
import TauCeti.Analysis.Complex.ContinuousLog.ArgumentPrinciple
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Holder.Rescaling
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Topology.MetricSpace.Holder

/-!
# Smooth Beltrami Homeomorphisms and Uniform Inverse Morrey Bounds

For a smooth (`C^∞`), compactly supported Beltrami map `μ : ℂ → ℂ` with `‖μ z‖ ≤ k < 1` and
`k * ‖B_p‖ < 1` (`2 < p < ∞`), this file proves that `f := compactBeltramiMap ... μ` is a
global `C¹` orientation-preserving diffeomorphism of `ℂ`, that its inverse `g = f⁻¹` solves an
inverse Beltrami equation with coefficient `ν_g` supported in a disk `closedBall 0 R'` whose
radius depends ONLY on `p, k, R`, and therefore that `g - id` satisfies a uniform
`(1 - 2/p)`-Hölder Morrey estimate independent of `μ`.

## Strategy
1. **Local `C¹` isothermal charts** (`exists_local_isothermal_chart`): linearize via
   `TauCeti.Beltrami.linearEquiv (μ z₀)`, rescale/cut off via
   `TauCeti.exists_pos_cutoff_rescale_mem_supportedHolderSubmodule`, and solve in Hölder space
   via `TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv`.
2. **Local holomorphic factorization** (`exists_local_holomorphic_factorization`): pull back weak
   derivatives of `f` along the inverse chart via `HasWeakFDerivOn.comp_contDiffOn_diffeo` and
   apply Weyl's lemma (`HasWeakConjWirtingerDerivOn.differentiableOn`) to get `f = F ∘ φ`.
3. **Global bijectivity and positive Jacobian** (`smooth_compactBeltramiMap_bijective_and_det_pos`):
   phase-straighten `φ w - φ z` and apply `TauCeti.finsum_eq_of_tendsto_mul_inv_pow` to get
   `∑ m_z = 1`, hence bijectivity and `det Df > 0`.
4. **Inverse Beltrami equation and uniform Morrey bound**
   (`exists_uniform_smooth_compactBeltrami_homeo`): `g = f⁻¹` solves `∂̄g = ν_g ∂g` with
   `‖ν_g‖ ≤ k` and `supp ν_g ⊆ closedBall 0 R'`, hence `g = compactBeltramiMap ... ν_g`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology TauCeti
open scoped ComplexConjugate NNReal ENNReal ContDiff

namespace Dynamics

section SmoothBeltrami

/-! ### Part 1: Wirtinger Linear Algebra -/

theorem wirtingerCLM_smul (c a b : ℂ) :
    c • wirtingerCLM a b = wirtingerCLM (c * a) (c * b) := by
  ext v; simp only [smul_apply, wirtingerCLM_apply, smul_eq_mul]; ring

theorem wirtingerCLM_one_zero (a : ℂ) :
    wirtingerCLM a 0 = a • ContinuousLinearMap.id ℝ ℂ := by
  ext v; simp [wirtingerCLM_apply, smul_eq_mul]

theorem wirtingerCLM_comp (a₁ b₁ a₂ b₂ : ℂ) :
    (wirtingerCLM a₁ b₁).comp (wirtingerCLM a₂ b₂) =
      wirtingerCLM (a₁ * a₂ + b₁ * conj b₂) (a₁ * b₂ + b₁ * conj a₂) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, wirtingerCLM_apply, map_add, map_mul, conj_conj]
  ring

theorem wirtingerCLM_beltrami_comp (c m : ℂ) (hden : 1 - conj c * m ≠ 0) :
    (wirtingerCLM 1 ((m - c) / (1 - conj c * m))).comp (wirtingerCLM 1 c) =
      ((1 - c * conj c) / (1 - conj c * m)) • wirtingerCLM 1 m := by
  rw [wirtingerCLM_comp, wirtingerCLM_smul]
  congr 1
  · apply mul_right_cancel₀ hden
    simp only [one_mul, mul_one, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden]
    ring
  · apply mul_right_cancel₀ hden
    simp only [one_mul, map_one, mul_one, add_mul, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hden]
    ring

theorem wirtingerCLM_inv_beltrami {a μ a' b' : ℂ} (ha : a ≠ 0) (hμ : ‖μ‖ < 1)
    (h : (wirtingerCLM a (μ * a)).comp (wirtingerCLM a' b') = ContinuousLinearMap.id ℝ ℂ) :
    b' = -(μ * a / conj a) * a' := by
  rw [wirtingerCLM_comp, ← one_smul ℂ (ContinuousLinearMap.id ℝ ℂ),
    ← wirtingerCLM_one_zero] at h
  have h1 : a * a' + μ * a * conj b' = 1 := by
    simpa only [wirtingerCLM_hol_eq] using
      congrArg (fun L ↦ (2 : ℂ)⁻¹ • (L 1 - I • L I)) h
  have h2 : a * b' + μ * a * conj a' = 0 := by
    simpa only [wirtingerCLM_conj_eq] using
      congrArg (fun L ↦ (2 : ℂ)⁻¹ • (L 1 + I • L I)) h
  have hb' : b' = -μ * conj a' := by
    have h2' : a * (b' + μ * conj a') = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h2' with ha0 | hsum
    · exact absurd ha0 ha
    · linear_combination hsum
  have hden : (1 : ℂ) - μ * conj μ ≠ 0 := by
    rw [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero,
      ← Complex.sq_norm]
    nlinarith [norm_nonneg μ]
  have hprod : a * a' * (1 - μ * conj μ) = 1 := by
    have hcb : conj b' = -conj μ * a' := by rw [hb', map_mul, map_neg, conj_conj]
    linear_combination h1 - μ * a * hcb
  have hcprod : conj a * conj a' * (1 - μ * conj μ) = 1 := by
    have hc := congrArg conj hprod
    simp only [map_mul, map_sub, map_one, conj_conj] at hc
    simpa [mul_comm (conj μ) μ] using hc
  have ha_eq : conj a * conj a' = a * a' := by
    have hsub : (conj a * conj a' - a * a') * (1 - μ * conj μ) = 0 := by
      linear_combination hcprod - hprod
    rcases mul_eq_zero.mp hsub with h0 | hd0
    · linear_combination h0
    · exact absurd hd0 hden
  have hca : conj a ≠ 0 := by simpa using ha
  have hca' : conj a' = a / conj a * a' := by
    field_simp [hca]; linear_combination ha_eq
  rw [hb', hca']; ring

private theorem norm_mul_conj_lt_one {c m : ℂ} (hc : ‖c‖ < 1) (hm : ‖m‖ < 1) :
    1 - conj c * m ≠ 0 := by
  intro h
  have h1 : ‖conj c * m‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  linarith [mul_lt_mul'' hc hm (norm_nonneg _) (norm_nonneg _)]

private theorem one_sub_mul_conj_ne_zero {c : ℂ} (hc : ‖c‖ < 1) :
    (1 : ℂ) - c * conj c ≠ 0 := by
  rw [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero,
    ← Complex.sq_norm]
  nlinarith [norm_nonneg c]

/-! ### Part 2: Local `C¹` Isothermal Charts and Local Holomorphic Factorization -/

/-- At every `z₀`, a smooth Beltrami coefficient `μ` with `‖μ z‖ ≤ k < 1` admits a local `C¹`
isothermal chart `φ : V → W` (`W = ball (φ z₀) r₀`, `C¹` inverse `Ψ : W → V`) satisfying
`Dφ(z) = λ(z) • wirtingerCLM 1 (μ z)` with `λ(z) ≠ 0`. -/
theorem exists_local_isothermal_chart {μ : ℂ → ℂ} {k : ℝ} (hk1 : k < 1)
    (hμ_sm : ContDiff ℝ ∞ μ) (hμb : ∀ z, ‖μ z‖ ≤ k) (z₀ : ℂ) :
    ∃ (V W : Set ℂ) (r₀ : ℝ) (φ Ψ lam : ℂ → ℂ),
      IsOpen V ∧ z₀ ∈ V ∧ 0 < r₀ ∧ W = ball (φ z₀) r₀ ∧
      MapsTo φ V W ∧ MapsTo Ψ W V ∧
      LeftInvOn Ψ φ V ∧ RightInvOn Ψ φ W ∧
      ContDiffOn ℝ 1 φ V ∧ ContDiffOn ℝ 1 Ψ W ∧
      (∀ z ∈ V, lam z ≠ 0 ∧ fderiv ℝ φ z = lam z • wirtingerCLM 1 (μ z)) ∧
      (∀ w ∈ W, (fderiv ℝ Ψ w).det ≠ 0 ∧
        (wirtingerCLM 1 (μ (Ψ w))).comp (fderiv ℝ Ψ w) =
          (lam (Ψ w))⁻¹ • ContinuousLinearMap.id ℝ ℂ) := by
  set c : ℂ := μ z₀
  have hc_lt : ‖c‖ < 1 := (hμb z₀).trans_lt hk1
  have hc_nsq : Complex.normSq c ≠ 1 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg c]
  set A : ℂ ≃L[ℝ] ℂ := TauCeti.Beltrami.linearEquiv c hc_nsq
  set Φ₀ : ℂ → ℂ := fun ζ ↦ z₀ + A.symm ζ
  set ν : ℂ → ℂ := fun ζ ↦ (μ (Φ₀ ζ) - c) / (1 - conj c * μ (Φ₀ ζ))
  have hν0 : ν 0 = 0 := by simp [ν, Φ₀, c]
  have hden_ne : ∀ ζ, 1 - conj c * μ (Φ₀ ζ) ≠ 0 := fun ζ ↦
    norm_mul_conj_lt_one hc_lt ((hμb _).trans_lt hk1)
  have hν_sm : ContDiff ℝ 1 ν := by
    have hΦ₀ : ContDiff ℝ 1 Φ₀ := contDiff_const.add A.symm.contDiff
    have hμΦ : ContDiff ℝ 1 (fun ζ ↦ μ (Φ₀ ζ)) :=
      (hμ_sm.of_le (by simp)).comp hΦ₀
    have hnum : ContDiff ℝ 1 (fun ζ ↦ μ (Φ₀ ζ) - c) := hμΦ.sub contDiff_const
    have hden : ContDiff ℝ 1 (fun ζ ↦ (1 : ℂ) - conj c * μ (Φ₀ ζ)) :=
      contDiff_const.sub (contDiff_const.mul hμΦ)
    have hinv : ContDiff ℝ 1 (fun ζ ↦ ((1 : ℂ) - conj c * μ (Φ₀ ζ))⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun ζ ↦
        ((contDiffAt_inv ℂ (hden_ne ζ)).restrict_scalars ℝ).comp ζ hden.contDiffAt
    simpa only [ν, div_eq_mul_inv] using hnum.mul hinv
  -- `ν` is `1/2`-Hölder on `ball 0 1`.
  have hν_hol : ∃ C : ℝ≥0, HolderOnWith C (1 / 2 : ℝ≥0) ν (ball 0 1) := by
    have hcontD : Continuous (fderiv ℝ ν) := hν_sm.continuous_fderiv one_ne_zero
    obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hcontD.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hν_sm.continuous.continuousOn
    set Lnn : ℝ≥0 := Real.toNNReal (max L 0)
    set Mnn : ℝ≥0 := Real.toNNReal (max M 0)
    have hLip : LipschitzOnWith Lnn ν (ball 0 1) := by
      refine (convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ hν_sm.differentiable one_ne_zero x) fun x hx ↦ ?_
      change ‖fderiv ℝ ν x‖ ≤ (Lnn : ℝ)
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hL x (ball_subset_closedBall hx)).trans (le_max_left _ _)
    have hBnd : ∀ x ∈ ball (0 : ℂ) 1, ‖ν x‖ ≤ (Mnn : ℝ) := fun x hx ↦ by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)
    exact ⟨Lnn + 2 * Mnn, hLip.holderOnWith_of_norm_le hBnd (by norm_num)⟩
  obtain ⟨Cν, hCν⟩ := hν_hol
  have hα0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨δ, hδ0, Csol, hsol⟩ :=
    TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv (c := (0 : ℂ)) (r := 2)
      hα0 hα1 (by norm_num)
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨ε, hε0, νh, hνh_mem, hνh_eq, hνh_norm⟩ :=
    TauCeti.exists_pos_cutoff_rescale_mem_supportedHolderSubmodule
      (μ := ν) (χ := χ) hα0 hα1.le zero_lt_one hCν hν0
      χ.contDiff χ.hasCompactSupport (by rw [χ.tsupport_eq]) hδ0
  obtain ⟨hsrc, -, -, hψ₁_c1, -, hψ₁_belt, -, -, hψ₁_inv⟩ :=
    hsol νh hνh_mem hνh_norm
  set ψ₁ : ℂ → ℂ := fun w ↦ w + (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • hsrc z
  obtain ⟨L₀, hL₀⟩ := hψ₁_inv 0 (mem_closedBall_self (by norm_num))
  have hψ₁_at0 : ContDiffAt ℝ 1 ψ₁ 0 :=
    hψ₁_c1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  set e₀ := hψ₁_at0.toOpenPartialHomeomorph ψ₁ hL₀.hasFDerivAt one_ne_zero
  have hsymm_at : ContDiffAt ℝ 1 e₀.symm (ψ₁ 0) :=
    hψ₁_at0.to_localInverse hL₀.hasFDerivAt one_ne_zero
  obtain ⟨U_symm, hUs_sub, hUs_open, hUs_mem⟩ :=
    _root_.eventually_nhds_iff.mp (hsymm_at.eventually (by simp))
  have hW₀_open : IsOpen (e₀.target ∩ U_symm ∩ e₀.symm ⁻¹' ball (0 : ℂ) 1) := by
    rw [show e₀.target ∩ U_symm ∩ e₀.symm ⁻¹' ball (0 : ℂ) 1 =
      U_symm ∩ (e₀.target ∩ e₀.symm ⁻¹' ball (0 : ℂ) 1) by
      ext x; simp only [mem_inter_iff]; tauto]
    exact hUs_open.inter
      (e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target isOpen_ball)
  have h0_src : (0 : ℂ) ∈ e₀.source :=
    hψ₁_at0.mem_toOpenPartialHomeomorph_source hL₀.hasFDerivAt one_ne_zero
  have hψ₁0_tgt : ψ₁ 0 ∈ e₀.target :=
    hψ₁_at0.image_mem_toOpenPartialHomeomorph_target hL₀.hasFDerivAt one_ne_zero
  have hψ₁0_W₀ : ψ₁ 0 ∈ e₀.target ∩ U_symm ∩ e₀.symm ⁻¹' ball (0 : ℂ) 1 := by
    refine ⟨⟨hψ₁0_tgt, hUs_mem⟩, ?_⟩
    rw [mem_preimage, show e₀.symm (ψ₁ 0) = 0 from e₀.left_inv h0_src]
    exact mem_ball_self zero_lt_one
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp hW₀_open (ψ₁ 0) hψ₁0_W₀
  -- Affine rescaling `T z = ε⁻¹ • A (z - z₀)` and inverse `Tinv ζ = z₀ + A.symm (ε • ζ)`.
  set T : ℂ → ℂ := fun z ↦ ε⁻¹ • A (z - z₀)
  set Tinv : ℂ → ℂ := fun ζ ↦ z₀ + A.symm (ε • ζ)
  have hT_left : ∀ z, Tinv (T z) = z := fun z ↦ by
    simp only [Tinv, T, smul_smul, mul_inv_cancel₀ hε0.ne', one_smul,
      ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hT_right : ∀ ζ, T (Tinv ζ) = ζ := fun ζ ↦ by
    simp only [T, Tinv, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply,
      smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]
  have hT_cont : Continuous T := by unfold T; fun_prop
  have hT_c1 : ContDiff ℝ 1 T :=
    (A.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul ε⁻¹
  have hTinv_c1 : ContDiff ℝ 1 Tinv :=
    contDiff_const.add (A.symm.contDiff.comp (contDiff_id.const_smul ε))
  set φ : ℂ → ℂ := fun z ↦ ψ₁ (T z)
  set Ψ : ℂ → ℂ := fun w ↦ Tinv (e₀.symm w)
  set W : Set ℂ := ball (φ z₀) r₀
  have hφz₀ : φ z₀ = ψ₁ 0 := by simp [φ, T]
  have hW_eq : W = ball (ψ₁ 0) r₀ := by dsimp only [W]; rw [hφz₀]
  set V : Set ℂ := T ⁻¹' (e₀.source ∩ e₀ ⁻¹' W)
  have hV_open : IsOpen V :=
    (e₀.continuousOn.isOpen_inter_preimage e₀.open_source isOpen_ball).preimage hT_cont
  have hz₀_V : z₀ ∈ V := by
    simp only [V, mem_preimage, mem_inter_iff, T, sub_self, map_zero, smul_zero, h0_src,
      true_and]
    change ψ₁ 0 ∈ W
    rw [hW_eq]
    exact mem_ball_self hr₀
  have hW_tgt : W ⊆ e₀.target := fun w hw ↦ (hball_sub (hW_eq ▸ hw)).1.1
  have hW_Us : W ⊆ U_symm := fun w hw ↦ (hball_sub (hW_eq ▸ hw)).1.2
  have hW_b1 : ∀ w ∈ W, e₀.symm w ∈ ball (0 : ℂ) 1 := fun w hw ↦
    (hball_sub (hW_eq ▸ hw)).2
  have hV_b1 : ∀ z ∈ V, T z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hsrc : T z ∈ e₀.source := hz.1
    have hmem : e₀ (T z) ∈ W := hz.2
    have := hW_b1 (e₀ (T z)) hmem
    rwa [e₀.left_inv hsrc] at this
  have hmaps_φ : MapsTo φ V W := fun z hz ↦ hz.2
  have hmaps_Ψ : MapsTo Ψ W V := by
    intro w hw
    simp only [V, Ψ, mem_preimage, hT_right, mem_inter_iff]
    refine ⟨e₀.map_target (hW_tgt hw), ?_⟩
    simpa only [e₀.right_inv (hW_tgt hw)] using hw
  have hleft : LeftInvOn Ψ φ V := fun z hz ↦ by
    simp only [Ψ, φ]
    have : e₀.symm (ψ₁ (T z)) = T z := e₀.left_inv hz.1
    rw [this, hT_left]
  have hright : RightInvOn Ψ φ W := fun w hw ↦ by
    simp only [φ, Ψ, hT_right]
    exact e₀.right_inv (hW_tgt hw)
  have hφ_c1 : ContDiffOn ℝ 1 φ V := by
    refine hψ₁_c1.comp hT_c1.contDiffOn fun z hz ↦ ?_
    exact ball_subset_ball (by norm_num) (hV_b1 z hz)
  have hΨ_c1 : ContDiffOn ℝ 1 Ψ W :=
    hTinv_c1.contDiffOn.comp (fun w hw ↦ (hUs_sub w (hW_Us hw)).contDiffWithinAt)
      (mapsTo_univ _ _)
  -- Compute `fderiv ℝ T z` and `fderiv ℝ φ z` on `V`.
  have hT_fderiv : ∀ z, HasFDerivAt T (((ε⁻¹ : ℝ) : ℂ) • wirtingerCLM 1 c) z := by
    intro z
    have hsub : HasFDerivAt (fun w ↦ w - z₀) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).sub_const z₀
    have h1 : HasFDerivAt (fun w ↦ A (w - z₀)) (A : ℂ →L[ℝ] ℂ) z := by
      convert A.hasFDerivAt.comp z hsub using 1
      · rfl
      · rw [ContinuousLinearMap.comp_id]
    have h2 : HasFDerivAt T (ε⁻¹ • (A : ℂ →L[ℝ] ℂ)) z := h1.const_smul ε⁻¹
    convert h2 using 1
    ext v
    simp [wirtingerCLM_apply, A, Complex.real_smul]; ring
  set lam : ℂ → ℂ := fun z ↦
    wirtingerDeriv ψ₁ (T z) 1 * ((ε⁻¹ : ℝ) : ℂ) *
      ((1 - c * conj c) / (1 - conj c * μ z))
  have hφ_deriv : ∀ z ∈ V,
      lam z ≠ 0 ∧ fderiv ℝ φ z = lam z • wirtingerCLM 1 (μ z) := by
    intro z hz
    have hTz_b1 : T z ∈ ball (0 : ℂ) 1 := hV_b1 z hz
    have hTz_b3 : T z ∈ ball (0 : ℂ) (2 + 1) := ball_subset_ball (by norm_num) hTz_b1
    have hTz_cb2 : T z ∈ closedBall (0 : ℂ) 2 :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hTz_b1)
    have hχ1 : χ (T z) = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hTz_b1)
    have hνh_val : νh (T z) = (μ z - c) / (1 - conj c * μ z) := by
      rw [hνh_eq (T z), hχ1, one_smul]
      simp only [ν, Φ₀, T, smul_smul, mul_inv_cancel₀ hε0.ne', one_smul,
        ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
    have hψ₁_diff : DifferentiableAt ℝ ψ₁ (T z) :=
      (hψ₁_c1.contDiffAt (isOpen_ball.mem_nhds hTz_b3)).differentiableAt one_ne_zero
    have hψ₁_fd : fderiv ℝ ψ₁ (T z) =
        wirtingerDeriv ψ₁ (T z) 1 • wirtingerCLM 1 ((μ z - c) / (1 - conj c * μ z)) := by
      rw [← wirtingerCLM_fderiv, hψ₁_belt (T z) hTz_b3, hνh_val, wirtingerCLM_smul,
        mul_one, mul_comm]
    obtain ⟨Lz, hLz⟩ := hψ₁_inv (T z) hTz_cb2
    have hdet_ne : (fderiv ℝ ψ₁ (T z)).det ≠ 0 := by
      rw [hLz.hasFDerivAt.fderiv]
      exact Lz.toLinearEquiv.isUnit_det'.ne_zero
    have hwir_ne : wirtingerDeriv ψ₁ (T z) 1 ≠ 0 := by
      intro hw0; rw [hψ₁_fd, hw0, zero_smul] at hdet_ne
      have h0 : (0 : ℂ →L[ℝ] ℂ) = wirtingerCLM 0 0 := by ext v; simp [wirtingerCLM_apply]
      rw [h0] at hdet_ne
      change (wirtingerCLM 0 0).toLinearMap.det ≠ 0 at hdet_ne
      rw [det_wirtingerCLM] at hdet_ne; simp at hdet_ne
    have hdenz : 1 - conj c * μ z ≠ 0 := norm_mul_conj_lt_one hc_lt ((hμb z).trans_lt hk1)
    have hlam_ne : lam z ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hwir_ne ?_) ?_
      · exact_mod_cast inv_ne_zero hε0.ne'
      · exact div_ne_zero (one_sub_mul_conj_ne_zero hc_lt) hdenz
    have hfd : fderiv ℝ φ z = lam z • wirtingerCLM 1 (μ z) := by
      have hcomp := (hψ₁_diff.hasFDerivAt.comp z (hT_fderiv z)).fderiv
      rw [show (ψ₁ ∘ T) = φ from rfl] at hcomp
      rw [hcomp, hψ₁_fd]
      have hpull : (wirtingerDeriv ψ₁ (T z) 1 •
            wirtingerCLM 1 ((μ z - c) / (1 - conj c * μ z))).comp
          (((ε⁻¹ : ℝ) : ℂ) • wirtingerCLM 1 c) =
          (wirtingerDeriv ψ₁ (T z) 1 * ((ε⁻¹ : ℝ) : ℂ)) •
            ((wirtingerCLM 1 ((μ z - c) / (1 - conj c * μ z))).comp (wirtingerCLM 1 c)) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
        have hre : (wirtingerCLM 1 ((μ z - c) / (1 - conj c * μ z)))
            (((ε⁻¹ : ℝ) : ℂ) * (wirtingerCLM 1 c) v) =
            ((ε⁻¹ : ℝ) : ℂ) * (wirtingerCLM 1 ((μ z - c) / (1 - conj c * μ z)))
              ((wirtingerCLM 1 c) v) := by
          simpa only [Complex.real_smul] using
            (wirtingerCLM 1 ((μ z - c) / (1 - conj c * μ z))).map_smul ε⁻¹
              ((wirtingerCLM 1 c) v)
        rw [hre]; ring
      rw [hpull, wirtingerCLM_beltrami_comp c (μ z) hdenz, smul_smul]
    exact ⟨hlam_ne, hfd⟩
  have hΨ_deriv : ∀ w ∈ W, (fderiv ℝ Ψ w).det ≠ 0 ∧
      (wirtingerCLM 1 (μ (Ψ w))).comp (fderiv ℝ Ψ w) =
        (lam (Ψ w))⁻¹ • ContinuousLinearMap.id ℝ ℂ := by
    intro w hw
    have hΨw : Ψ w ∈ V := hmaps_Ψ hw
    have hφ_at : DifferentiableAt ℝ φ (Ψ w) :=
      (hφ_c1.contDiffAt (hV_open.mem_nhds hΨw)).differentiableAt one_ne_zero
    have hΨ_at : DifferentiableAt ℝ Ψ w :=
      (hΨ_c1.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
    have hcomp_eq : φ ∘ Ψ =ᶠ[𝓝 w] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, isOpen_ball.mem_nhds hw, hright⟩
    have hchain :
        (fderiv ℝ φ (Ψ w)).comp (fderiv ℝ Ψ w) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := (hφ_at.hasFDerivAt.comp w hΨ_at.hasFDerivAt).fderiv
      rw [hcomp_eq.fderiv_eq, fderiv_id] at h1; exact h1.symm
    have hdet_ne : (fderiv ℝ Ψ w).det ≠ 0 := by
      intro hd0
      have hdet1 : (fderiv ℝ φ (Ψ w)).toLinearMap.det * (fderiv ℝ Ψ w).toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp]
        change ((fderiv ℝ φ (Ψ w)).comp (fderiv ℝ Ψ w)).toLinearMap.det = 1
        rw [hchain]
        exact LinearMap.det_id
      have : (fderiv ℝ Ψ w).toLinearMap.det = 0 := hd0
      rw [this, mul_zero] at hdet1; exact zero_ne_one hdet1
    obtain ⟨hlam_ne, hfd_φ⟩ := hφ_deriv (Ψ w) hΨw
    have hid_eq : (wirtingerCLM 1 (μ (Ψ w))).comp (fderiv ℝ Ψ w) =
        (lam (Ψ w))⁻¹ • ContinuousLinearMap.id ℝ ℂ := by
      rw [hfd_φ] at hchain
      ext v
      have hv := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hchain
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul] at hv ⊢
      field_simp [hlam_ne]; linear_combination hv
    exact ⟨hdet_ne, hid_eq⟩
  exact ⟨V, W, r₀, φ, Ψ, lam, hV_open, hz₀_V, hr₀, rfl, hmaps_φ, hmaps_Ψ, hleft, hright,
    hφ_c1, hΨ_c1, hφ_deriv, hΨ_deriv⟩

/-- **Local holomorphic factorization**: for smooth compactly supported `μ`, near every `z₀`
`f = compactBeltramiMap ... μ` factors as `f = F ∘ φ` where `φ` is a local `C¹` chart and
`F` is holomorphic on `ball (φ z₀) s`. -/
theorem exists_local_holomorphic_factorization {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {μ : ℂ → ℂ}
    (hμ_sm : ContDiff ℝ ∞ μ) (hμb : ∀ z, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) (z₀ : ℂ) :
    let hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
    let f := compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0
      hμ_sm.continuous.aestronglyMeasurable (ae_of_all _ hμb) hsupp hcontr
    ∃ (V : Set ℂ) (s : ℝ) (φ Ψ F lam : ℂ → ℂ),
      IsOpen V ∧ z₀ ∈ V ∧ 0 < s ∧
      MapsTo φ V (ball (φ z₀) s) ∧ MapsTo Ψ (ball (φ z₀) s) V ∧
      LeftInvOn Ψ φ V ∧ RightInvOn Ψ φ (ball (φ z₀) s) ∧
      ContDiffOn ℝ 1 φ V ∧ ContDiffOn ℝ 1 Ψ (ball (φ z₀) s) ∧
      DifferentiableOn ℂ F (ball (φ z₀) s) ∧
      (∀ z ∈ V, f z = F (φ z)) ∧
      (∀ z ∈ V, lam z ≠ 0 ∧ fderiv ℝ φ z = lam z • wirtingerCLM 1 (μ z)) := by
  intro hp1 f
  have hμm : AEStronglyMeasurable μ volume := hμ_sm.continuous.aestronglyMeasurable
  have hμbae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k := ae_of_all _ hμb
  obtain ⟨V₀, W, r₀, φ, Ψ, lam, hV₀_open, hz₀_V₀, hr₀, hW_eq, hmaps_φ, hmaps_Ψ,
    hleft, hright, hφ_c1, hΨ_c1, hφ_deriv, hΨ_deriv⟩ :=
    exists_local_isothermal_chart hk1 hμ_sm hμb z₀
  set s : ℝ := r₀ / 2
  have hs0 : 0 < s := half_pos hr₀
  set B : Set ℂ := ball (φ z₀) s
  have hcb_sub : closedBall (φ z₀) s ⊆ W := by
    rw [hW_eq]; exact closedBall_subset_ball (by dsimp only [s]; linarith)
  have hB_sub : B ⊆ W := ball_subset_closedBall.trans hcb_sub
  set Bopen : TopologicalSpace.Opens ℂ := ⟨B, isOpen_ball⟩
  set V : Set ℂ := V₀ ∩ φ ⁻¹' B
  have hV_open : IsOpen V := hφ_c1.continuousOn.isOpen_inter_preimage hV₀_open isOpen_ball
  have hz₀_V : z₀ ∈ V := ⟨hz₀_V₀, mem_ball_self hs0⟩
  have hmaps_φ' : MapsTo φ V B := fun _ hz ↦ hz.2
  have hmaps_Ψ' : MapsTo Ψ B V := fun w hw ↦
    ⟨hmaps_Ψ (hB_sub hw), by simp only [mem_preimage, hright (hB_sub hw)]; exact hw⟩
  have hwk_f := hasWeakFDerivOn_compactBeltramiMap hp2 hk0 hμm hμbae hsupp hcontr
  have hΨ_inj : InjOn Ψ B := (hright.mono hB_sub).injOn
  have hwk_comp := hwk_f.comp_contDiffOn_diffeo (U := Bopen) (hΨ_c1.mono hB_sub)
    hΨ_inj (fun w hw ↦ (hΨ_deriv w (hB_sub hw)).1) (mapsTo_univ _ _)
  obtain ⟨c_det, _, hc_det, hdet_lb, _⟩ :=
    MeasureTheory.exists_det_bounds_of_isCompact (hW_eq ▸ isOpen_ball) hΨ_c1
      (isCompact_closedBall (φ z₀) s) hcb_sub fun w hw ↦ (hΨ_deriv w (hcb_sub hw)).1
  have hmap_le := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn
    (μ := volume) (s := B) (t := Set.univ) isOpen_ball
    ((hΨ_c1.mono hB_sub).differentiableOn one_ne_zero) hΨ_inj (mapsTo_univ _ _)
    hc_det (fun w hw ↦ hdet_lb w (ball_subset_closedBall hw))
  have hmap_ac : (volume.restrict B).map Ψ ≪ volume := by
    have h1 : (volume.restrict B).map Ψ ≪ volume.restrict Set.univ :=
      Measure.absolutelyContinuous_of_le_smul hmap_le
    rwa [Measure.restrict_univ] at h1
  set hLp :=
    thBeltramiSrcLp₁ (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμbae hsupp hcontr
  set hfun :=
    beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0 hμm hμbae hsupp hcontr
  have hbelt_ae : ∀ᵐ z ∂volume, hfun z =
      μ z * (1 + beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top hLp z) := by
    filter_upwards [beltramiSourceFun_ae_eq hp1 ENNReal.coe_ne_top hk0 hμm hμbae hsupp hcontr,
      beltramiSourceLp_ae_eq hp1 ENNReal.coe_ne_top hk0 hμm hμbae hsupp hcontr] with z h1 h2
    exact h1.trans h2
  have hbelt_pull : ∀ᵐ w ∂volume.restrict B, hfun (Ψ w) =
      μ (Ψ w) * (1 + beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top hLp (Ψ w)) :=
    MeasureTheory.ae_comp_of_map_absolutelyContinuous
      ((hΨ_c1.mono hB_sub).continuousOn.aemeasurable isOpen_ball.measurableSet) hmap_ac hbelt_ae
  have hzero : HasWeakConjWirtingerDerivOn volume Bopen (fun w ↦ f (Ψ w)) 0 := by
    refine hwk_comp.hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    filter_upwards [hbelt_pull, ae_restrict_mem isOpen_ball.measurableSet] with w hw hmem
    set Bp := beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top hLp (Ψ w)
    have hDf : wirtingerCLM (1 + Bp) (hfun (Ψ w)) =
        (1 + Bp) • wirtingerCLM 1 (μ (Ψ w)) := by
      rw [hw, wirtingerCLM_smul, mul_one, mul_comm]
    have hcomp_id : (wirtingerCLM (1 + Bp) (hfun (Ψ w))).comp (fderiv ℝ Ψ w) =
        ((1 + Bp) * (lam (Ψ w))⁻¹) • ContinuousLinearMap.id ℝ ℂ := by
      rw [hDf]
      ext v
      have hid := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) (hΨ_deriv w (hB_sub hmem)).2
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul] at hid ⊢
      rw [hid]; ring
    rw [hcomp_id, ← wirtingerCLM_one_zero, wirtingerCLM_conj_eq, Pi.zero_apply]
  have hF_hol : DifferentiableOn ℂ (fun w ↦ f (Ψ w)) B :=
    hzero.differentiableOn
      ((continuous_compactBeltramiMap hp2 hk0 hμm hμbae hsupp hcontr).comp_continuousOn
        (hΨ_c1.mono hB_sub).continuousOn)
  refine ⟨V, s, φ, Ψ, fun w ↦ f (Ψ w), lam, hV_open, hz₀_V, hs0, hmaps_φ', hmaps_Ψ',
    hleft.mono inter_subset_left, hright.mono hB_sub, hφ_c1.mono inter_subset_left,
    hΨ_c1.mono hB_sub, hF_hol, fun z hz ↦ ?_, fun z hz ↦ hφ_deriv z hz.1⟩
  dsimp only; rw [hleft hz.1]

/-- For smooth compactly supported `μ`, `compactBeltramiMap μ` is globally `C¹` and solves
`∂̄f(z) = μ(z) ∂f(z)` pointwise at every `z : ℂ`. -/
theorem smooth_compactBeltramiMap_contDiff_and_beltrami {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {μ : ℂ → ℂ} (hμ_sm : ContDiff ℝ ∞ μ) (hμb : ∀ z, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    let hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
    let f := compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0
      hμ_sm.continuous.aestronglyMeasurable (ae_of_all _ hμb) hsupp hcontr
    ContDiff ℝ 1 f ∧ ∀ z, conjWirtingerDeriv f z 1 = μ z * wirtingerDeriv f z 1 := by
  intro hp1 f
  have hpt : ∀ z₀, ContDiffAt ℝ 1 f z₀ ∧
      conjWirtingerDeriv f z₀ 1 = μ z₀ * wirtingerDeriv f z₀ 1 := by
    intro z₀
    obtain ⟨V, s, φ, Ψ, F, lam, hV_open, hz₀_V, hs0, hmaps_φ, -, -, -,
      hφ_c1, -, hF_hol, hf_eq, hφ_deriv⟩ :=
      exists_local_holomorphic_factorization hp2 hk0 hk1 hμ_sm hμb hsupp hcontr z₀
    have hF_c1 : ContDiffAt ℝ 1 F (φ z₀) :=
      (((hF_hol.analyticOnNhd isOpen_ball).contDiffOn_of_completeSpace.restrict_scalars
        ℝ).of_le le_top).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hs0))
    have hφ_at : ContDiffAt ℝ 1 φ z₀ := hφ_c1.contDiffAt (hV_open.mem_nhds hz₀_V)
    have hfeq_nhds : f =ᶠ[𝓝 z₀] F ∘ φ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hz₀_V, hf_eq⟩
    have hf_at : ContDiffAt ℝ 1 f z₀ := (hF_c1.comp z₀ hφ_at).congr_of_eventuallyEq hfeq_nhds
    have hF_diffC : DifferentiableAt ℂ F (φ z₀) :=
      hF_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hs0))
    have hF_fd : fderiv ℝ F (φ z₀) = deriv F (φ z₀) • ContinuousLinearMap.id ℝ ℂ := by
      ext v
      rw [HasFDerivAt.fderiv (hF_diffC.hasDerivAt.restrictScalars ℝ)]
      simp [smul_eq_mul, mul_comm]
    have hcomp_fd :
        fderiv ℝ f z₀ = (deriv F (φ z₀) * lam z₀) • wirtingerCLM 1 (μ z₀) := by
      rw [hfeq_nhds.fderiv_eq,
        ((hF_diffC.restrictScalars ℝ).hasFDerivAt.comp z₀
          (hφ_at.differentiableAt one_ne_zero).hasFDerivAt).fderiv,
        hF_fd, (hφ_deriv z₀ hz₀_V).2]
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, wirtingerCLM_apply, smul_eq_mul]
      ring
    refine ⟨hf_at, ?_⟩
    have h1 := congrArg (fun L ↦ (2 : ℂ)⁻¹ • (L 1 + I • L I)) hcomp_fd
    have h2 := congrArg (fun L ↦ (2 : ℂ)⁻¹ • (L 1 - I • L I)) hcomp_fd
    rw [← wirtingerCLM_fderiv, wirtingerCLM_conj_eq, wirtingerCLM_smul, mul_one,
      wirtingerCLM_conj_eq] at h1
    rw [← wirtingerCLM_fderiv, wirtingerCLM_hol_eq, wirtingerCLM_smul, mul_one,
      wirtingerCLM_hol_eq] at h2
    rw [h1, h2]; ring
  exact ⟨contDiff_iff_contDiffAt.mpr fun z ↦ (hpt z).1, fun z ↦ (hpt z).2⟩

/-! ### Part 3: Global Bijectivity and Positive Jacobian via the Argument Principle -/

/-- The `L^p` Beltrami solution `f` for smooth `μ` is nowhere locally constant. -/
private theorem not_locally_constant_smooth_compactBeltramiMap {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {μ : ℂ → ℂ} (hμ_sm : ContDiff ℝ ∞ μ) (hμb : ∀ z, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) (z₀ : ℂ) :
    let hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
    let f := compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0
      hμ_sm.continuous.aestronglyMeasurable (ae_of_all _ hμb) hsupp hcontr
    ¬ (∀ᶠ w in 𝓝 z₀, f w = f z₀) := by
  intro hp1 f
  have hμm : AEStronglyMeasurable μ volume := hμ_sm.continuous.aestronglyMeasurable
  have hμbae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k := ae_of_all _ hμb
  set S : Set ℂ := {z | ∀ᶠ w in 𝓝 z, f w = f z}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hUsub, hUopen, hzU⟩ := _root_.eventually_nhds_iff.mp hz
    exact ⟨U, fun x hx ↦ _root_.eventually_nhds_iff.mpr
      ⟨U, fun y hy ↦ (hUsub y hy).trans (hUsub x hx).symm, hUopen, hx⟩, hUopen, hzU⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    obtain ⟨V, s, φ, Ψ, F, _, hV_open, hz_V, hs0, hmaps_φ, hmaps_Ψ, hleft, hright,
      hφ_c1, hΨ_c1, hF_hol, hf_eq, _⟩ :=
      exists_local_holomorphic_factorization hp2 hk0 hk1 hμ_sm hμb hsupp hcontr z
    change ∀ w ∈ V, f w = F (φ w) at hf_eq
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp hV_open z hz_V
    obtain ⟨z₁, hz₁_S, hz₁_r⟩ := Metric.mem_closure_iff.mp hz r hr
    have hz₁_V : z₁ ∈ V := hrb (by simpa [dist_comm] using hz₁_r)
    have hF_an : AnalyticOnNhd ℂ (fun ζ ↦ F ζ - f z₁) (ball (φ z) s) :=
      (hF_hol.analyticOnNhd isOpen_ball).sub analyticOnNhd_const
    have horder_top_z₁ : analyticOrderAt (fun ζ ↦ F ζ - f z₁) (φ z₁) = ⊤ := by
      rw [analyticOrderAt_eq_top]
      have hΨ_cont : ContinuousAt Ψ (φ z₁) :=
        hΨ_c1.continuousOn.continuousAt (isOpen_ball.mem_nhds (hmaps_φ hz₁_V))
      have hΨ_t : Tendsto Ψ (𝓝 (φ z₁)) (𝓝 z₁) := by
        simpa only [hleft hz₁_V] using hΨ_cont.tendsto
      have h1 : ∀ᶠ ζ in 𝓝 (φ z₁), ζ ∈ ball (φ z) s :=
        isOpen_ball.mem_nhds (hmaps_φ hz₁_V)
      have h2 : ∀ᶠ ζ in 𝓝 (φ z₁), f (Ψ ζ) = f z₁ := hΨ_t.eventually hz₁_S
      filter_upwards [h1, h2] with ζ hζB hfΨ
      have hFζ : F ζ = f (Ψ ζ) := by rw [hf_eq (Ψ ζ) (hmaps_Ψ hζB), hright hζB]
      rw [hFζ, hfΨ, sub_self]
    have hball_conn : IsConnected (ball (φ z) s) :=
      (convex_ball (φ z) s).isConnected ⟨φ z, mem_ball_self hs0⟩
    have horder_top_z : analyticOrderAt (fun ζ ↦ F ζ - f z₁) (φ z) = ⊤ := by
      by_contra hne
      have hall := (hF_an.exists_analyticOrderAt_ne_top_iff_forall hball_conn).mp
        ⟨⟨φ z, mem_ball_self hs0⟩, hne⟩
      exact hall ⟨φ z₁, hmaps_φ hz₁_V⟩ horder_top_z₁
    rw [analyticOrderAt_eq_top] at horder_top_z
    have hφ_cont : ContinuousAt φ z := hφ_c1.continuousOn.continuousAt (hV_open.mem_nhds hz_V)
    have hev : ∀ᶠ w in 𝓝 z, f w = f z₁ := by
      filter_upwards [hV_open.mem_nhds hz_V, hφ_cont.tendsto.eventually horder_top_z] with
        w hw hFw
      rw [hf_eq w hw]; exact sub_eq_zero.mp hFw
    exact hev.mono fun w hw ↦ hw.trans hev.self_of_nhds.symm
  rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hEmpty | hUniv
  · intro hz₀
    change z₀ ∈ S at hz₀; rw [hEmpty] at hz₀; exact hz₀
  · exfalso
    have hlc : IsLocallyConstant f :=
      (IsLocallyConstant.iff_eventually_eq f).mpr fun z ↦
        show z ∈ S by rw [hUniv]; trivial
    have hconst : ∀ z, f z = f 0 := fun z ↦
      hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ z) (mem_univ 0)
    have hnorm : Tendsto (fun w : ℂ ↦ ‖f w - w‖) (cocompact ℂ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_compactBeltramiMap_sub_id_cocompact hp2 hk0 hμm hμbae hsupp hcontr)
    have hbig : Tendsto (fun w : ℂ ↦ ‖f w - w‖) (cocompact ℂ) atTop := by
      have h1 : Tendsto (fun w : ℂ ↦ ‖w‖ - ‖f 0‖) (cocompact ℂ) atTop :=
        tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono (fun w ↦ ?_) h1
      rw [hconst w, norm_sub_rev]; exact norm_sub_norm_le w (f 0)
    have hbad :
        ∀ᶠ w : ℂ in cocompact ℂ, (1 : ℝ) ≤ ‖f w - w‖ ∧ ‖f w - w‖ < 1 :=
      (hbig.eventually (eventually_ge_atTop 1)).and
        (hnorm.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨w, hw1, hw2⟩ := hbad.exists; linarith

/-- Continuous piecewise-linear cutoff equal to `1` on `closedBall z (r / 3)` and `0` outside
`ball z (2 * r / 3)`. -/
private def radialCutoff (z : ℂ) (r : ℝ) (w : ℂ) : ℝ :=
  max 0 (min 1 (2 - 3 * ‖w - z‖ / r))

private theorem continuous_radialCutoff (z : ℂ) (r : ℝ) : Continuous (radialCutoff z r) := by
  unfold radialCutoff; fun_prop

private theorem radialCutoff_eq_one {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : ‖w - z‖ ≤ r / 3) : radialCutoff z r w = 1 := by
  unfold radialCutoff
  have h1 : 1 ≤ 2 - 3 * ‖w - z‖ / r := by
    have : 3 * ‖w - z‖ / r ≤ 1 := by rw [div_le_one hr]; linarith
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private theorem radialCutoff_eq_zero {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : 2 * r / 3 ≤ ‖w - z‖) : radialCutoff z r w = 0 := by
  unfold radialCutoff
  have h1 : 2 - 3 * ‖w - z‖ / r ≤ 0 := by
    have : 2 ≤ 3 * ‖w - z‖ / r := by rw [le_div_iff₀ hr]; linarith
    linarith
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

/-- **Global bijectivity and strictly positive Jacobian** for smooth compactly supported Beltrami
solutions: for every `w₀ : ℂ` there is a unique `z : ℂ` with `f z = w₀`, and at that point
`det (fderiv ℝ f z) > 0`. -/
theorem smooth_compactBeltramiMap_bijective_and_det_pos {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {μ : ℂ → ℂ} (hμ_sm : ContDiff ℝ ∞ μ) (hμb : ∀ z, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    let hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
    let f := compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0
      hμ_sm.continuous.aestronglyMeasurable (ae_of_all _ hμb) hsupp hcontr
    Function.Bijective f ∧ ∀ z, 0 < (fderiv ℝ f z).det := by
  intro hp1 f
  have hμm : AEStronglyMeasurable μ volume := hμ_sm.continuous.aestronglyMeasurable
  have hμbae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k := ae_of_all _ hμb
  have hf_cont : Continuous f := continuous_compactBeltramiMap hp2 hk0 hμm hμbae hsupp hcontr
  have hf_inf : Tendsto (fun w ↦ f w - w) (cocompact ℂ) (𝓝 0) :=
    tendsto_compactBeltramiMap_sub_id_cocompact hp2 hk0 hμm hμbae hsupp hcontr
  have hfiber : ∀ w₀ : ℂ,
      ∃ z : ℂ, f z = w₀ ∧ 0 < (fderiv ℝ f z).det ∧ ∀ z', f z' = w₀ → z' = z := by
    intro w₀
    classical
    -- Step 1: Local power factorization of `f - w₀` at every `z : ℂ`.
    have hloc : ∀ z : ℂ, ∃ (m : ℕ) (r : ℝ) (φ G : ℂ → ℂ) (lam : ℂ),
        0 < r ∧ lam ≠ 0 ∧
        (f z = w₀ → 1 ≤ m) ∧ (f z ≠ w₀ → m = 0) ∧
        (m = 1 → 0 < (fderiv ℝ f z).det) ∧
        ContinuousOn (fun w ↦ G (φ w)) (ball z r) ∧ G (φ z) ≠ 0 ∧
        (∀ w ∈ ball z r, f w - w₀ = (φ w - φ z) ^ m * G (φ w)) ∧
        (∀ w ∈ ball z r \ {z}, ‖(φ w - φ z) / (lam * (w - z)) - 1‖ < 1) ∧
        (ContinuousOn φ (ball z r)) := by
      intro z
      obtain ⟨V, s, φ, Ψ, F, lam, hV_open, hz_V, hs0, hmaps_φ, -, -, -,
        hφ_c1, -, hF_hol, hf_eq, hφ_deriv⟩ :=
        exists_local_holomorphic_factorization hp2 hk0 hk1 hμ_sm hμb hsupp hcontr z
      change ∀ w ∈ V, f w = F (φ w) at hf_eq
      have hF_an : AnalyticAt ℂ (fun ζ ↦ F ζ - w₀) (φ z) :=
        ((hF_hol.analyticOnNhd isOpen_ball) (φ z) (mem_ball_self hs0)).sub analyticAt_const
      have hφ_cont : ContinuousAt φ z :=
        hφ_c1.continuousOn.continuousAt (hV_open.mem_nhds hz_V)
      have hord_ne_top : analyticOrderAt (fun ζ ↦ F ζ - w₀) (φ z) ≠ ⊤ := by
        intro htop
        rw [analyticOrderAt_eq_top] at htop
        have hev : ∀ᶠ w in 𝓝 z, f w = w₀ := by
          filter_upwards [hV_open.mem_nhds hz_V, hφ_cont.tendsto.eventually htop] with
            w hw hFw
          rw [hf_eq w hw]; exact sub_eq_zero.mp hFw
        exact not_locally_constant_smooth_compactBeltramiMap hp2 hk0 hk1 hμ_sm hμb hsupp
          hcontr z (hev.mono fun w hw ↦ hw.trans hev.self_of_nhds.symm)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
      obtain ⟨G, hG_an, hG_ne, hG_ev⟩ := hF_an.analyticOrderAt_eq_natCast.mp hm.symm
      obtain ⟨hlam_ne, hφ_fd⟩ := hφ_deriv z hz_V
      have hφ_at : HasFDerivAt φ (lam z • wirtingerCLM 1 (μ z)) z := by
        rw [← hφ_fd]
        exact ((hφ_c1.contDiffAt (hV_open.mem_nhds hz_V)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hphase_ev : ∀ᶠ w in 𝓝 z, w ≠ z →
          ‖(φ w - φ z) / (lam z * (w - z)) - 1‖ < 1 := by
        have hlittle := hφ_at.isLittleO.bound (c := (1 - k) / 2 * ‖lam z‖)
          (mul_pos (by linarith) (norm_pos_iff.mpr hlam_ne))
        filter_upwards [hlittle] with w hw hwne
        have hsub_ne : w - z ≠ 0 := sub_ne_zero.mpr hwne
        have hrew : (φ w - φ z) / (lam z * (w - z)) - 1 =
            (φ w - φ z - (lam z • wirtingerCLM 1 (μ z)) (w - z)) / (lam z * (w - z)) +
            μ z * (conj (w - z) / (w - z)) := by
          simp only [smul_apply, wirtingerCLM_apply, smul_eq_mul, one_mul]
          field_simp [hlam_ne, hsub_ne]; ring
        rw [hrew]
        have h1 : ‖(φ w - φ z - (lam z • wirtingerCLM 1 (μ z)) (w - z)) /
            (lam z * (w - z))‖ ≤ (1 - k) / 2 := by
          rw [norm_div, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.mpr hlam_ne)
            (norm_pos_iff.mpr hsub_ne))]
          calc ‖φ w - φ z - (lam z • wirtingerCLM 1 (μ z)) (w - z)‖
              ≤ (1 - k) / 2 * ‖lam z‖ * ‖w - z‖ := hw
            _ = (1 - k) / 2 * (‖lam z‖ * ‖w - z‖) := by ring
        have h2 : ‖μ z * (conj (w - z) / (w - z))‖ ≤ k := by
          rw [norm_mul, norm_div, Complex.norm_conj,
            div_self (norm_ne_zero_iff.mpr hsub_ne), mul_one]
          exact hμb z
        calc _ ≤ ‖(φ w - φ z - (lam z • wirtingerCLM 1 (μ z)) (w - z)) / (lam z * (w - z))‖ +
              ‖μ z * (conj (w - z) / (w - z))‖ := norm_add_le _ _
          _ ≤ (1 - k) / 2 + k := add_le_add h1 h2
          _ < 1 := by linarith
      have hG_cont_ev : ∀ᶠ ζ in 𝓝 (φ z), ContinuousAt G ζ :=
        hG_an.eventually_analyticAt.mono fun _ h ↦ h.continuousAt
      have hall_ev : ∀ᶠ w in 𝓝 z, w ∈ V ∧
          (f w - w₀ = (φ w - φ z) ^ m * G (φ w)) ∧ ContinuousAt G (φ w) ∧
          (w ≠ z → ‖(φ w - φ z) / (lam z * (w - z)) - 1‖ < 1) := by
        filter_upwards [hV_open.mem_nhds hz_V, hφ_cont.tendsto.eventually hG_ev,
          hφ_cont.tendsto.eventually hG_cont_ev, hphase_ev] with w hw hGw hGc hph
        refine ⟨hw, ?_, hGc, hph⟩
        simpa only [hf_eq w hw, smul_eq_mul] using hGw
      obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.mp hall_ev
      have hm_pos : f z = w₀ → 1 ≤ m := by
        intro hfz; by_contra h0
        have hm0 : m = 0 := by omega
        have := (hrb z (mem_ball_self hr)).2.1
        rw [hfz, sub_self, hm0, pow_zero, one_mul] at this; exact hG_ne this.symm
      have hm_zero : f z ≠ w₀ → m = 0 := by
        intro hfz; by_contra hne0
        have := (hrb z (mem_ball_self hr)).2.1
        rw [sub_self, zero_pow hne0, zero_mul] at this
        exact hfz (sub_eq_zero.mp this)
      have hm_det : m = 1 → 0 < (fderiv ℝ f z).det := by
        intro hm1
        have hF_diffC : DifferentiableAt ℂ F (φ z) :=
          hF_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hs0))
        have hF_deriv_eq : deriv F (φ z) = G (φ z) := by
          have hsub_ev : (fun ζ ↦ F ζ - w₀) =ᶠ[𝓝 (φ z)]
              fun ζ ↦ (ζ - φ z) * G ζ := by
            filter_upwards [hG_ev] with ζ hζ
            simpa only [hm1, pow_one, smul_eq_mul] using hζ
          have h1 : HasDerivAt (fun ζ ↦ (ζ - φ z) * G ζ) (G (φ z)) (φ z) := by
            convert ((hasDerivAt_id (φ z)).sub_const (φ z)).mul
              hG_an.differentiableAt.hasDerivAt using 1
            · rfl
            · simp
          exact (hF_diffC.hasDerivAt.sub_const w₀).unique (h1.congr_of_eventuallyEq hsub_ev)
        have hF_fd : fderiv ℝ F (φ z) = G (φ z) • ContinuousLinearMap.id ℝ ℂ := by
          ext v
          rw [HasFDerivAt.fderiv (hF_diffC.hasDerivAt.restrictScalars ℝ), hF_deriv_eq]
          simp [smul_eq_mul, mul_comm]
        have hfeq_nhds : f =ᶠ[𝓝 z] F ∘ φ :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hz_V, hf_eq⟩
        have hf_fd : fderiv ℝ f z = (G (φ z) * lam z) • wirtingerCLM 1 (μ z) := by
          rw [hfeq_nhds.fderiv_eq,
            ((hF_diffC.restrictScalars ℝ).hasFDerivAt.comp z hφ_at).fderiv, hF_fd]
          ext v
          simp only [ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply, wirtingerCLM_apply, smul_eq_mul]
          ring
        rw [hf_fd, wirtingerCLM_smul, mul_one]
        change 0 < (wirtingerCLM (G (φ z) * lam z) (G (φ z) * lam z * μ z)).toLinearMap.det
        rw [det_wirtingerCLM, norm_mul (G (φ z) * lam z) (μ z), mul_pow]
        have hpos1 : 0 < ‖G (φ z) * lam z‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hG_ne hlam_ne))
        have hpos2 : 0 < 1 - ‖μ z‖ ^ 2 := by
          have := (hμb z).trans_lt hk1; nlinarith [norm_nonneg (μ z)]
        nlinarith
      refine ⟨m, r, φ, G, lam z, hr, hlam_ne, hm_pos, hm_zero, hm_det,
        fun w hw ↦ ((hrb w hw).2.2.1.comp (hφ_c1.continuousOn.continuousAt
          (hV_open.mem_nhds (hrb w hw).1))).continuousWithinAt,
        hG_ne, fun w hw ↦ (hrb w hw).2.1, fun w hw ↦ (hrb w hw.1).2.2.2 hw.2,
        hφ_c1.continuousOn.mono (fun w hw ↦ (hrb w hw).1)⟩
    choose m r₀ φ G lam hr₀ hlam_ne hm_pos hm_zero hm_det hGφ_cont hG_ne hfac hphase hφ_cont
      using hloc
    -- Step 2: The zero set `Z = {z | f z = w₀}` is finite.
    have hZ_fin : {z | f z = w₀}.Finite := by
      have hdis : IsDiscrete {z | f z = w₀} := by
        refine isDiscrete_iff_nhdsNE.mpr fun z _ ↦ ?_
        rw [← disjoint_iff, Filter.disjoint_principal_right]
        have hGne_ev : ∀ᶠ w in 𝓝 z, G z (φ z w) ≠ 0 :=
          ((hGφ_cont z).continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self (hr₀ z)))).eventually_ne (hG_ne z)
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr₀ z))),
          nhdsWithin_le_nhds hGne_ev, self_mem_nhdsWithin] with w hwb hGw hwne hfz
        have hph := hphase z w ⟨hwb, hwne⟩
        have hφne : φ z w - φ z z ≠ 0 := by
          intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hph
          exact lt_irrefl 1 hph
        have hfeq := hfac z w hwb
        rw [hfz, sub_self] at hfeq
        exact mul_ne_zero (pow_ne_zero _ hφne) hGw hfeq.symm
      have htail : ∀ᶠ w in cocompact ℂ, f w ≠ w₀ := by
        have hbig : Tendsto (fun w : ℂ ↦ ‖f w - w₀‖) (cocompact ℂ) atTop := by
          have h1 : Tendsto (fun w : ℂ ↦ ‖w‖ - ‖w₀‖ - 1) (cocompact ℂ) atTop :=
            (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds).atTop_add
              tendsto_const_nhds
          refine tendsto_atTop_mono' _ ?_ h1
          filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hf_inf).eventually
            (Iio_mem_nhds zero_lt_one)] with w hw
          have htri : ‖w - w₀‖ ≤ ‖f w - w₀‖ + ‖f w - w‖ := by
            have : w - w₀ = (f w - w₀) - (f w - w) := by ring
            rw [this]; exact norm_sub_le _ _
          linarith [norm_sub_norm_le w w₀]
        filter_upwards [hbig.eventually (eventually_gt_atTop 0)] with w hw h0
        rw [h0, sub_self, norm_zero] at hw; exact lt_irrefl 0 hw
      obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact'.mp htail
      have hZ_sub : {z | f z = w₀} ⊆ K := fun z hz ↦ hsub (not_not.mpr hz)
      exact (hK.of_isClosed_subset (isClosed_eq hf_cont continuous_const) hZ_sub).finite hdis
    set s : Finset ℂ := hZ_fin.toFinset
    -- Step 3: Disjoint radii `ρ z > 0` for `z ∈ s`.
    have hex_ρ : ∀ z ∈ s, ∃ ρ > 0, ρ ≤ r₀ z ∧
        (∀ w ∈ ball z ρ, G z (φ z w) ≠ 0) ∧
        (∀ z' ∈ s, z' ≠ z → 2 * ρ < dist z z') := by
      intro z hz
      have hGne_ev : ∀ᶠ w in 𝓝 z, G z (φ z w) ≠ 0 :=
        ((hGφ_cont z).continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self (hr₀ z)))).eventually_ne (hG_ne z)
      obtain ⟨r₁, hr₁, hGne_b⟩ := Metric.eventually_nhds_iff_ball.mp hGne_ev
      have hsep_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z' ∈ s.erase z, 2 * ρ < dist z z' := by
        refine (Finset.eventually_all _).mpr fun z' hz' ↦ ?_
        have hd : 0 < dist z z' := dist_pos.mpr (Finset.ne_of_mem_erase hz').symm
        have hlim : Tendsto (fun ρ : ℝ ↦ 2 * ρ) (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_nhdsWithin_of_tendsto_nhds
            (Continuous.tendsto (by fun_prop : Continuous fun ρ : ℝ ↦ 2 * ρ) 0)
        exact hlim.eventually (gt_mem_nhds hd)
      obtain ⟨r₂, hr₂0, hsep⟩ := (eventually_mem_nhdsWithin.and hsep_ev).exists
      refine ⟨min (min (r₀ z) r₁) r₂, lt_min (lt_min (hr₀ z) hr₁) hr₂0,
        (min_le_left _ _).trans (min_le_left _ _),
        fun w hw ↦ hGne_b w (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw),
        fun z' hz' hne ↦ ?_⟩
      calc 2 * min (min (r₀ z) r₁) r₂ ≤ 2 * r₂ := by gcongr; exact min_le_right _ _
        _ < dist z z' := hsep z' (Finset.mem_erase.mpr ⟨hne, hz'⟩)
    choose! ρ hρ_pos hρ_le hρ_Gne hρ_sep using hex_ρ
    have hdisj : ∀ z₁ ∈ s, ∀ z₂ ∈ s, z₁ ≠ z₂ →
        Disjoint (ball z₁ (ρ z₁)) (ball z₂ (ρ z₂)) := by
      intro z₁ hz₁ z₂ hz₂ hne
      rw [Set.disjoint_left]; intro w hw1 hw2
      have h1 : 2 * ρ z₁ < dist z₁ z₂ := hρ_sep z₁ hz₁ z₂ hz₂ hne.symm
      have h2 : 2 * ρ z₂ < dist z₂ z₁ := hρ_sep z₂ hz₂ z₁ hz₁ hne
      rw [dist_comm] at h2; rw [mem_ball, dist_comm] at hw1; rw [mem_ball] at hw2
      linarith [dist_triangle z₁ w z₂]
    -- Step 4: Construct the phase-straightened function `H` and apply the argument principle.
    set q : ℂ → ℂ → ℂ := fun z w ↦ (φ z w - φ z z) / (lam z * (w - z))
    set E : ℂ → ℂ → ℂ := fun z w ↦
      if w ∈ ball z (ρ z) \ {z} then
        Complex.exp (-((radialCutoff z (ρ z) w : ℂ) * (m z : ℂ) * Complex.log (q z w)))
      else 1
    set denom : ℂ → ℂ := fun w ↦ (Real.sqrt (1 + ‖w‖ ^ 2) : ℂ)
    have hdenom_ne : ∀ w, denom w ≠ 0 := fun w ↦ by
      simp only [denom, Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdenom_cont : Continuous denom := by unfold denom; fun_prop
    set H : ℂ → ℂ := fun w ↦
      if h : ∃ z ∈ s, w ∈ ball z (ρ z / 3) then
        let z := Classical.choose h
        (w - z) ^ m z * (lam z ^ m z * G z (φ z w) / denom w)
      else
        (f w - w₀) / denom w * ∏ z ∈ s, E z w
    have hE_eq_one_outside : ∀ z ∈ s, ∀ w, 2 * ρ z / 3 ≤ ‖w - z‖ → E z w = 1 := by
      intro z hz w hw
      dsimp only [E]; split_ifs
      · simp only [radialCutoff_eq_zero (hρ_pos z hz) hw, Complex.ofReal_zero, zero_mul,
          neg_zero, Complex.exp_zero]
      · rfl
    have hE_cont_away : ∀ z ∈ s, ∀ w ≠ z, ContinuousAt (E z) w := by
      intro z hz w hwne
      by_cases hbig : ‖w - z‖ < ρ z
      · have hopen : IsOpen (ball z (ρ z) \ {z}) := isOpen_ball.sdiff isClosed_singleton
        have hwmem : w ∈ ball z (ρ z) \ {z} :=
          ⟨by simpa [mem_ball, dist_eq_norm] using hbig, hwne⟩
        have hq_slit : q z w ∈ Complex.slitPlane := by
          have hlt := hphase z w ⟨ball_subset_ball (hρ_le z hz) hwmem.1, hwne⟩
          rw [show q z w = 1 + (q z w - 1) by ring]
          exact Complex.mem_slitPlane_of_norm_lt_one hlt
        have hq_cont : ContinuousAt (q z) w := by
          have hφ_at : ContinuousAt (φ z) w := (hφ_cont z).continuousAt
            (isOpen_ball.mem_nhds (ball_subset_ball (hρ_le z hz) hwmem.1))
          exact (hφ_at.sub continuousAt_const).div
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
            (mul_ne_zero (hlam_ne z) (sub_ne_zero.mpr hwne))
        have hlog_cont : ContinuousAt (fun x ↦ Complex.log (q z x)) w :=
          hq_cont.clog hq_slit
        have hexp_cont : ContinuousAt
            (fun x ↦ Complex.exp (-((radialCutoff z (ρ z) x : ℂ) * (m z : ℂ) *
              Complex.log (q z x)))) w :=
          Complex.continuous_exp.continuousAt.comp
            ((((Complex.continuous_ofReal.comp
              (continuous_radialCutoff z (ρ z))).continuousAt.mul continuousAt_const).mul
              hlog_cont).neg)
        refine hexp_cont.congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball z (ρ z) \ {z}, hopen.mem_nhds hwmem, fun x hx ↦ ?_⟩)
        dsimp only [E]; split_ifs; rfl
      · have hgt : 2 * ρ z / 3 < ‖w - z‖ := by linarith [hρ_pos z hz]
        have hev : ∀ᶠ x in 𝓝 w, 2 * ρ z / 3 < ‖x - z‖ :=
          (continuous_id.sub continuous_const).norm.continuousAt.eventually (Ioi_mem_nhds hgt)
        exact continuousAt_const.congr (hev.mono fun x hx ↦
          (hE_eq_one_outside z hz x hx.le).symm)
    have hE_ne_zero : ∀ z w, E z w ≠ 0 := fun z w ↦ by
      dsimp only [E]; split_ifs
      · exact Complex.exp_ne_zero _
      · exact one_ne_zero
    have hH_on_ball : ∀ z ∈ s, ∀ w ∈ ball z (ρ z / 3),
        H w = (w - z) ^ m z * (lam z ^ m z * G z (φ z w) / denom w) := by
      intro z hz w hw
      have hex : ∃ z' ∈ s, w ∈ ball z' (ρ z' / 3) := ⟨z, hz, hw⟩
      simp only [H, hex, ↓reduceDIte]
      have hch_s : Classical.choose hex ∈ s := (Classical.choose_spec hex).1
      have hch_b : w ∈ ball (Classical.choose hex) (ρ (Classical.choose hex) / 3) :=
        (Classical.choose_spec hex).2
      have heq_z : Classical.choose hex = z := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj _ hch_s _ hz hne)
          (ball_subset_ball (by linarith [hρ_pos _ hch_s]) hch_b)
          (ball_subset_ball (by linarith [hρ_pos z hz]) hw)
      simp only [heq_z]
    have hH_on_punctured : ∀ z ∈ s, ∀ w ∈ ball z (ρ z / 3) \ {z},
        (f w - w₀) / denom w * ∏ z' ∈ s, E z' w =
          (w - z) ^ m z * (lam z ^ m z * G z (φ z w) / denom w) := by
      intro z hz w ⟨hwb, hwne⟩
      have hwb_full : w ∈ ball z (ρ z) := ball_subset_ball (by linarith [hρ_pos z hz]) hwb
      have hwb_r0 : w ∈ ball z (r₀ z) := ball_subset_ball (hρ_le z hz) hwb_full
      have hprod : ∏ z' ∈ s, E z' w = E z w := by
        refine Finset.prod_eq_single z (fun z' hz' hne ↦ ?_) (fun h ↦ absurd hz h)
        have hnot : w ∉ ball z' (ρ z') :=
          Set.disjoint_left.mp (hdisj z hz z' hz' hne.symm) hwb_full
        dsimp only [E]; split_ifs with h1
        · exact absurd h1.1 hnot
        · rfl
      rw [hprod]
      have hcut : radialCutoff z (ρ z) w = 1 :=
        radialCutoff_eq_one (hρ_pos z hz) (by rw [← dist_eq_norm]; exact (mem_ball.mp hwb).le)
      have hq_ne : q z w ≠ 0 := by
        have hlt := hphase z w ⟨hwb_r0, hwne⟩
        intro h0
        have hlt' : ‖q z w - 1‖ < 1 := hlt
        rw [h0, zero_sub, norm_neg, norm_one] at hlt'
        exact lt_irrefl 1 hlt'
      have hEz : E z w = ((q z w) ^ m z)⁻¹ := by
        dsimp only [E]; split_ifs with h1
        · simp only [hcut, Complex.ofReal_one, one_mul, Complex.exp_neg,
            Complex.exp_nat_mul, Complex.exp_log hq_ne]
        · exact absurd ⟨hwb_full, hwne⟩ h1
      rw [hEz, hfac z w hwb_r0]
      have hφne : φ z w - φ z z ≠ 0 := fun h0 ↦ hq_ne (by simp [q, h0])
      dsimp only [q]
      rw [div_pow, inv_div, mul_pow]
      have hsub_ne : w - z ≠ 0 := sub_ne_zero.mpr hwne
      field_simp [hdenom_ne w, pow_ne_zero (m z) hφne, pow_ne_zero (m z) (hlam_ne z),
        pow_ne_zero (m z) hsub_ne]
    have hH_outside_s : ∀ w ∉ s, H w = (f w - w₀) / denom w * ∏ z ∈ s, E z w := by
      intro w hws
      by_cases hex : ∃ z ∈ s, w ∈ ball z (ρ z / 3)
      · obtain ⟨z, hz, hwb⟩ := hex
        rw [hH_on_ball z hz w hwb, hH_on_punctured z hz w ⟨hwb, fun h ↦ hws (h ▸ hz)⟩]
      · dsimp only [H]; split_ifs; rfl
    set n : ℂ → ℕ := fun z ↦ if z ∈ s then m z else 0
    have hn_loc : ∀ z : ℂ, ∃ v : ℂ → ℂ, ContinuousAt v z ∧ v z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, H w = (w - z) ^ n z * v w := by
      intro z
      by_cases hzs : z ∈ s
      · refine ⟨fun w ↦ lam z ^ m z * G z (φ z w) / denom w, ?_, ?_, ?_⟩
        · have hG_at : ContinuousAt (fun w ↦ G z (φ z w)) z :=
            (hGφ_cont z).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hr₀ z)))
          exact (continuousAt_const.mul hG_at).div hdenom_cont.continuousAt (hdenom_ne z)
        · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (hlam_ne z)) (hG_ne z)) (hdenom_ne z)
        · filter_upwards [isOpen_ball.mem_nhds
            (mem_ball_self (div_pos (hρ_pos z hzs) (by norm_num : (0 : ℝ) < 3)))] with w hw
          have hnz : n z = m z := by dsimp only [n]; split_ifs; rfl
          rw [hnz, hH_on_ball z hzs w hw]
      · have hHz_ne : H z ≠ 0 := by
          rw [hH_outside_s z hzs]
          have hfz_ne : f z - w₀ ≠ 0 :=
            sub_ne_zero.mpr fun h ↦ hzs (hZ_fin.mem_toFinset.mpr h)
          exact mul_ne_zero (div_ne_zero hfz_ne (hdenom_ne z))
            (Finset.prod_ne_zero_iff.mpr fun z' _ ↦ hE_ne_zero z' z)
        have hH_cont : ContinuousAt H z := by
          have hopen : IsOpen ((s : Set ℂ)ᶜ) := s.finite_toSet.isClosed.isOpen_compl
          have hprod_cont : ContinuousAt (fun w ↦ ∏ z' ∈ s, E z' w) z := by
            suffices ∀ t : Finset ℂ, t ⊆ s → ContinuousAt (fun w ↦ ∏ z' ∈ t, E z' w) z from
              this s Finset.Subset.rfl
            intro t
            induction t using Finset.induction_on with
            | empty => intro _; simpa using continuousAt_const
            | insert a t hat ih =>
              intro hsub
              have ha_s : a ∈ s := hsub (Finset.mem_insert_self a t)
              have hEa : ContinuousAt (E a) z :=
                hE_cont_away a ha_s z (fun h ↦ hzs (h ▸ ha_s))
              exact (hEa.mul (ih ((Finset.subset_insert a t).trans hsub))).congr
                (Eventually.of_forall fun w ↦ by simp [Finset.prod_insert hat])
          have hmain_cont : ContinuousAt
              (fun w ↦ (f w - w₀) / denom w * ∏ z' ∈ s, E z' w) z :=
            ((hf_cont.continuousAt.sub continuousAt_const).div
              hdenom_cont.continuousAt (hdenom_ne z)).mul hprod_cont
          exact hmain_cont.congr (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(s : Set ℂ)ᶜ, hopen.mem_nhds hzs, fun w hw ↦ (hH_outside_s w hw).symm⟩)
        refine ⟨H, hH_cont, hHz_ne, Eventually.of_forall fun w ↦ ?_⟩
        have hnz : n z = 0 := by dsimp only [n]; split_ifs; rfl
        rw [hnz, pow_zero, one_mul]
    have hH_inf : Tendsto (fun w ↦ H w * ((w / (‖w‖ : ℂ)) ^ 1)⁻¹) (cocompact ℂ) (𝓝 1) := by
      have hK_ev : ∀ᶠ w in cocompact ℂ, H w = (f w - w₀) / denom w := by
        set B : ℝ := (∑ z ∈ s, (‖z‖ + ρ z + 1)) + 1
        have hB : ∀ z ∈ s, ∀ w, B < ‖w‖ → w ∉ ball z (ρ z) ∧ w ∉ s := by
          intro z hz w hw
          have hnn : ∀ x ∈ s, (0 : ℝ) ≤ ‖x‖ + ρ x + 1 := fun x hx ↦ by
            linarith [norm_nonneg x, hρ_pos x hx]
          have hle : ‖z‖ + ρ z + 1 ≤ ∑ x ∈ s, (‖x‖ + ρ x + 1) :=
            Finset.single_le_sum hnn hz
          refine ⟨fun hwb ↦ ?_, fun hws ↦ ?_⟩
          · rw [mem_ball, dist_eq_norm] at hwb
            linarith [norm_le_norm_sub_add w z]
          · have hle2 : ‖w‖ + ρ w + 1 ≤ ∑ x ∈ s, (‖x‖ + ρ x + 1) :=
              Finset.single_le_sum hnn hws
            linarith [hρ_pos w hws]
        filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop B)] with
          w hw
        have hnot_s : w ∉ s := by
          by_cases hs0 : s.Nonempty
          · obtain ⟨z, hz⟩ := hs0; exact (hB z hz w hw).2
          · rw [Finset.not_nonempty_iff_eq_empty.mp hs0]; simp
        rw [hH_outside_s w hnot_s]
        have hprod1 : ∏ z ∈ s, E z w = 1 := by
          refine Finset.prod_eq_one fun z hz ↦ ?_
          dsimp only [E]; split_ifs with h1
          · exact absurd h1.1 (hB z hz w hw).1
          · rfl
        rw [hprod1, mul_one]
      have hlim_ratio :
          Tendsto (fun w : ℂ ↦ (f w - w₀) / denom w * ((w / (‖w‖ : ℂ)) ^ 1)⁻¹)
            (cocompact ℂ) (𝓝 1) := by
        have h1 : Tendsto (fun w : ℂ ↦ 1 + (f w - w - w₀) / w) (cocompact ℂ) (𝓝 1) := by
          have hsub : Tendsto (fun w : ℂ ↦ (f w - w - w₀) / w) (cocompact ℂ) (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have hnum : Tendsto (fun w : ℂ ↦ ‖f w - w - w₀‖) (cocompact ℂ) (𝓝 ‖-w₀‖) := by
              simpa using (hf_inf.sub tendsto_const_nhds).norm
            have hinv : Tendsto (fun w : ℂ ↦ ‖w‖⁻¹) (cocompact ℂ) (𝓝 0) :=
              tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
            simpa [norm_div, div_eq_mul_inv] using hnum.mul hinv
          simpa using tendsto_const_nhds.add hsub
        have h2 : Tendsto (fun w : ℂ ↦ ((‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2) : ℝ) : ℂ))
            (cocompact ℂ) (𝓝 1) := by
          have hr : Tendsto (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) atTop (𝓝 1) := by
            have hev : (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) =ᶠ[atTop]
                fun t : ℝ ↦ (Real.sqrt (t⁻¹ ^ 2 + 1))⁻¹ := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
              have h1t : 1 + t ^ 2 = t ^ 2 * (t⁻¹ ^ 2 + 1) := by field_simp [ht.ne']
              rw [h1t, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
              field_simp [ht.ne']
            refine Tendsto.congr' hev.symm ?_
            have hsq : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
              (tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds
            simpa using ((Real.continuous_sqrt.tendsto 1).comp
              (by simpa using hsq)).inv₀ (by norm_num)
          simpa [Function.comp_def] using
            (Complex.continuous_ofReal.tendsto 1).comp (hr.comp tendsto_norm_cocompact_atTop)
        have h12 : Tendsto (fun w : ℂ ↦ (1 + (f w - w - w₀) / w) *
            ((‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2) : ℝ) : ℂ)) (cocompact ℂ) (𝓝 1) := by
          simpa using h1.mul h2
        refine h12.congr' ?_
        filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)] with
          w hw
        have hwne : w ≠ 0 := norm_pos_iff.mp hw
        have hwnne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
        simp only [denom, pow_one, inv_div, Complex.ofReal_div]
        field_simp [hwne, hwnne, hdenom_ne w]; ring
      exact hlim_ratio.congr' (hK_ev.mono fun w hw ↦ by rw [← hw])
    have hsum1 : ∑ᶠ z, n z = 1 :=
      TauCeti.finsum_eq_of_tendsto_mul_inv_pow hn_loc hH_inf
    have hsupp_n : Function.support n ⊆ (s : Set ℂ) := fun z hz ↦ by
      by_contra hnot
      exact hz (by
        dsimp only [n]; split_ifs with h1
        · exact absurd h1 hnot
        · rfl)
    rw [finsum_eq_sum_of_support_subset n hsupp_n] at hsum1
    have hsum_m : ∑ z ∈ s, m z = 1 := by
      have hcongr : ∑ z ∈ s, n z = ∑ z ∈ s, m z :=
        Finset.sum_congr rfl fun z hz ↦ by dsimp only [n]; split_ifs; rfl
      exact hcongr.symm.trans hsum1
    have hcard_le : s.card ≤ 1 := by
      calc s.card = ∑ _z ∈ s, 1 := by simp
        _ ≤ ∑ z ∈ s, m z := Finset.sum_le_sum fun z hz ↦ hm_pos z (hZ_fin.mem_toFinset.mp hz)
        _ = 1 := hsum_m
    have hs_nonempty : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_m
      exact zero_ne_one hsum_m
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le hs_nonempty.card_pos)
    have hzs : z ∈ s := hz_eq ▸ Finset.mem_singleton_self z
    have hfz : f z = w₀ := hZ_fin.mem_toFinset.mp hzs
    have hm1 : m z = 1 := by simpa [hz_eq] using hsum_m
    refine ⟨z, hfz, hm_det z hm1, fun z' hfz' ↦ ?_⟩
    have hz's : z' ∈ s := hZ_fin.mem_toFinset.mpr hfz'
    rw [hz_eq, Finset.mem_singleton] at hz's; exact hz's
  refine ⟨⟨fun z₁ z₂ h ↦ ?_, fun w₀ ↦ ?_⟩, fun z ↦ ?_⟩
  · obtain ⟨z, -, -, huniq⟩ := hfiber (f z₂)
    exact (huniq z₁ h).trans (huniq z₂ rfl).symm
  · obtain ⟨z, hfz, -, -⟩ := hfiber w₀; exact ⟨z, hfz⟩
  · obtain ⟨z', -, hdet, huniq⟩ := hfiber (f z); rwa [huniq z rfl]

/-! ### Part 4: Global `C¹` Inverse, Inverse Beltrami Equation, and Uniform Morrey Bound -/

/-- Uniform bound on `‖μ‖_p` for `‖μ z‖ ≤ k` supported in `closedBall 0 R`. -/
theorem eLpNorm_le_of_support_subset_closedBall {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {k R : ℝ} (hk0 : 0 ≤ k) {μ : ℂ → ℂ}
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R) :
    (eLpNorm μ p volume).toReal ≤
      k * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / p.toReal) := by
  have hle : eLpNorm μ p volume ≤
      eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ k)) p volume := by
    refine eLpNorm_mono_ae hμm ?_
    filter_upwards [hμb] with z hz
    by_cases hmem : z ∈ closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg hk0]; exact hz
    · rw [Set.indicator_of_notMem hmem, Function.notMem_support.mp fun h ↦ hmem (hsupp h),
        norm_zero]; exact norm_nonneg _
  rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet hp0 hptop] at hle
  have hfin : ‖k‖ₑ * volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top eNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
        (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne)
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    show ‖k‖ₑ.toReal = k by rw [Real.eNorm_eq_ofReal hk0, ENNReal.toReal_ofReal hk0]] at hreal
  exact hreal

/-- Uniqueness of the `L^p` Beltrami fixed point `u = ν * (1 + B_p u)`. -/
private theorem beltramiSourceLp_unique {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ⊤) {k R : ℝ} (hk0 : 0 ≤ k) {ν : ℂ → ℂ}
    (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ z ∂volume, ‖ν z‖ ≤ k)
    (hsupp : Function.support ν ⊆ closedBall (0 : ℂ) R)
    (hcontr : k * ‖beurlingLp (F := ℂ) p hp1 hptop‖ < 1) (u : Lp ℂ p volume)
    (hu : (u : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ ν z * (1 + beurlingLp (F := ℂ) p hp1 hptop u z)) :
    u = thBeltramiSrcLp₁ hp1 hptop hk0 hνm hνb hsupp hcontr := by
  set B := beurlingLp (F := ℂ) p hp1 hptop
  set h := thBeltramiSrcLp₁ hp1 hptop hk0 hνm hνb hsupp hcontr
  have hdiff : u - h = mulBeltramiLp hνm hνb (B (u - h)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub u h, hu,
      beltramiSourceLp_ae_eq hp1 hptop hk0 hνm hνb hsupp hcontr,
      coeFn_mulBeltramiLp hνm hνb (B (u - h)), Lp.coeFn_sub (B u) (B h)] with
      z h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, map_sub, h5, Pi.sub_apply]; ring
  have hnorm : ‖u - h‖ ≤ k * ‖B‖ * ‖u - h‖ := by
    calc ‖u - h‖ = ‖mulBeltramiLp hνm hνb (B (u - h))‖ := by conv_lhs => rw [hdiff]
      _ ≤ k * ‖B (u - h)‖ := norm_mulBeltramiLp_le hk0 hνm hνb _
      _ ≤ k * (‖B‖ * ‖u - h‖) := by gcongr; exact B.le_opNorm _
      _ = k * ‖B‖ * ‖u - h‖ := by ring
  have h0 : ‖u - h‖ = 0 := by nlinarith [norm_nonneg (u - h)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Uniform inverse Morrey Hölder estimate for smooth compactly supported Beltrami maps**:
for fixed `2 < p < ∞`, `0 ≤ k < 1`, `R : ℝ`, and `k * ‖B_p‖ < 1`, there exist constants
`M_inv ≥ 0` and `C_inv : ℝ≥0` (depending only on `p, k, R`) such that for every smooth `μ` with
`‖μ z‖ ≤ k` and `support μ ⊆ closedBall 0 R`, `f := compactBeltramiMap ... μ` is a global `C¹`
homeomorphism `e : ℂ ≃ₜ ℂ` whose inverse `g = e.symm` is `C¹` and satisfies
`∀ w, ‖g w - w‖ ≤ M_inv` and `HolderWith C_inv (1 - 2 / p) (fun w ↦ g w - w)`. -/
theorem exists_uniform_smooth_compactBeltrami_homeo {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : k * ‖beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (one_lt_two.trans hp2)) ENNReal.coe_ne_top‖ < 1) :
    let hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (one_lt_two.trans hp2)
    ∃ (M_inv : ℝ) (C_inv : ℝ≥0), 0 ≤ M_inv ∧
      ∀ {μ : ℂ → ℂ} (hμ_sm : ContDiff ℝ ∞ μ) (hμb : ∀ z, ‖μ z‖ ≤ k)
        (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R),
        ∃ (e : ℂ ≃ₜ ℂ),
          (∀ z, e z = compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 ENNReal.coe_ne_top hk0
            hμ_sm.continuous.aestronglyMeasurable (ae_of_all _ hμb) hsupp hcontr z) ∧
          ContDiff ℝ 1 e.symm ∧
          (∀ w, ‖e.symm w - w‖ ≤ M_inv) ∧
          HolderWith C_inv (1 - 2 / p) (fun w ↦ e.symm w - w) := by
  intro hp1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set B := beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 hptop
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_cauchyTransform_le_global hp2 (R := R)
  obtain ⟨Ch, hCh⟩ := exists_holderWith_cauchyTransform hp2
  set M_inv : ℝ := Cg * ((1 - k * ‖B‖)⁻¹ *
    (k * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / (p : ℝ≥0∞).toReal)))
  have hMinv0 : 0 ≤ M_inv := by
    have : 0 < 1 - k * ‖B‖ := sub_pos.mpr hcontr; positivity
  set R' : ℝ := max R 0 + M_inv
  set Lp_bound : ℝ := (1 - k * ‖B‖)⁻¹ *
    (k * (volume (closedBall (0 : ℂ) R')).toReal ^ (1 / (p : ℝ≥0∞).toReal))
  have hLp_bound0 : 0 ≤ Lp_bound := by
    have : 0 < 1 - k * ‖B‖ := sub_pos.mpr hcontr; positivity
  set C_inv : ℝ≥0 := Ch * Real.toNNReal Lp_bound
  refine ⟨M_inv, C_inv, hMinv0, fun {μ} hμ_sm hμb hsupp ↦ ?_⟩
  have hμm : AEStronglyMeasurable μ volume := hμ_sm.continuous.aestronglyMeasurable
  have hμbae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k := ae_of_all _ hμb
  set f := compactBeltramiMap (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμbae hsupp hcontr
  obtain ⟨hf_c1, hf_belt⟩ :=
    smooth_compactBeltramiMap_contDiff_and_beltrami hp2 hk0 hk1 hμ_sm hμb hsupp hcontr
  obtain ⟨hf_bij, hf_det⟩ :=
    smooth_compactBeltramiMap_bijective_and_det_pos hp2 hk0 hk1 hμ_sm hμb hsupp hcontr
  change ContDiff ℝ 1 f at hf_c1
  change ∀ z, conjWirtingerDeriv f z 1 = μ z * wirtingerDeriv f z 1 at hf_belt
  change ∀ z, 0 < (fderiv ℝ f z).det at hf_det
  set eqv : ℂ ≃ ℂ := Equiv.ofBijective f hf_bij
  set g : ℂ → ℂ := ⇑eqv.symm
  have hfg : ∀ w, f (g w) = w := eqv.apply_symm_apply
  -- Step 1: `g` is globally `C¹` by the inverse function theorem at every point.
  have hdf_ne : ∀ z, wirtingerDeriv f z 1 ≠ 0 := by
    intro z h0
    have hfd : fderiv ℝ f z = wirtingerCLM 0 0 := by
      rw [← wirtingerCLM_fderiv, hf_belt z, h0, mul_zero]
    have hd : 0 < (wirtingerCLM 0 0).toLinearMap.det := by simpa [hfd] using hf_det z
    rw [det_wirtingerCLM] at hd; simp at hd
  have hg_c1 : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro w
    set z := g w
    have hμz_nsq : Complex.normSq (μ z) ≠ 1 := by
      rw [← Complex.sq_norm]; have := (hμb z).trans_lt hk1; nlinarith [norm_nonneg (μ z)]
    set A : ℂ ≃L[ℝ] ℂ := TauCeti.Beltrami.linearEquiv (μ z) hμz_nsq
    set a : ℂ := wirtingerDeriv f z 1
    have ha : a ≠ 0 := hdf_ne z
    set Ma : ℂ ≃L[ℝ] ℂ :=
      ({ toFun := fun v ↦ a * v
         invFun := fun v ↦ a⁻¹ * v
         left_inv := fun v ↦ by simp [← mul_assoc, inv_mul_cancel₀ ha]
         right_inv := fun v ↦ by simp [← mul_assoc, mul_inv_cancel₀ ha]
         map_add' := fun x y ↦ mul_add a x y
         map_smul' := fun r x ↦ by
           simp [Complex.real_smul]; ring } : ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv
    set L : ℂ ≃L[ℝ] ℂ := A.trans Ma
    have hL_fd : HasFDerivAt f (L : ℂ →L[ℝ] ℂ) z := by
      have hfd_eq : fderiv ℝ f z = (L : ℂ →L[ℝ] ℂ) := by
        rw [← wirtingerCLM_fderiv, hf_belt z]
        ext v; simp [L, Ma, A, wirtingerCLM_apply]; ring
      rw [← hfd_eq]
      exact (hf_c1.differentiable one_ne_zero z).hasFDerivAt
    set eloc := (hf_c1.contDiffAt (x := z)).toOpenPartialHomeomorph f hL_fd one_ne_zero
    have hloc_at : ContDiffAt ℝ 1 eloc.symm w := by
      have h1 : ContDiffAt ℝ 1 eloc.symm (f z) :=
        (hf_c1.contDiffAt (x := z)).to_localInverse hL_fd one_ne_zero
      rwa [hfg w] at h1
    have hwtgt : w ∈ eloc.target := by
      rw [← hfg w]
      exact (hf_c1.contDiffAt (x := z)).image_mem_toOpenPartialHomeomorph_target hL_fd one_ne_zero
    have heq_ev : g =ᶠ[𝓝 w] eloc.symm := by
      filter_upwards [eloc.open_target.mem_nhds hwtgt] with y hy
      exact hf_bij.1 ((hfg y).trans (eloc.right_inv hy).symm)
    exact hloc_at.congr_of_eventuallyEq heq_ev
  -- Step 2: Uniform displacement bound `‖f z - z‖ ≤ M_inv` and `‖g w - w‖ ≤ M_inv`.
  have hf_disp : ∀ z, ‖f z - z‖ ≤ M_inv := by
    intro z
    set hLp := thBeltramiSrcLp₁ (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμbae hsupp hcontr
    set hfun := beltramiSourceFun (p := (p : ℝ≥0∞)) hp1 hptop hk0 hμm hμbae hsupp hcontr
    have hae : hfun =ᵐ[volume] (hLp : ℂ → ℂ) :=
      beltramiSourceFun_ae_eq hp1 hptop hk0 hμm hμbae hsupp hcontr
    have hh_mem : MemLp hfun (p : ℝ≥0∞) volume := (Lp.memLp hLp).ae_eq hae.symm
    rw [show f z - z = cauchyTransform hfun z from add_sub_cancel_left z (cauchyTransform hfun z)]
    have h1 := hCg hh_mem (support_beltramiSourceFun_subset _ _ _ _ _ _ _) z
    have h2 : (eLpNorm hfun (p : ℝ≥0∞) volume).toReal = ‖hLp‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
    set μLp := (memLp_of_support_subset_closedBall (p := (p : ℝ≥0∞)) hμm hμbae hsupp).toLp μ
    have h3 := norm_beltramiSourceLp_le hp1 hptop hk0 hμm hμbae hsupp hcontr
    have h4 : ‖μLp‖ ≤ k * (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / (p : ℝ≥0∞).toReal) := by
      rw [Lp.norm_toLp]
      exact eLpNorm_le_of_support_subset_closedBall hp0 hptop hk0 hμm hμbae hsupp
    calc ‖cauchyTransform hfun z‖
        ≤ Cg * (eLpNorm hfun (p : ℝ≥0∞) volume).toReal := h1
      _ = Cg * ‖hLp‖ := by rw [h2]
      _ ≤ Cg * ((1 - k * ‖B‖)⁻¹ * ‖μLp‖) := by gcongr
      _ ≤ M_inv := by
          have : 0 ≤ (1 - k * ‖B‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hcontr).le
          dsimp only [M_inv]; gcongr
  have hg_disp : ∀ w, ‖g w - w‖ ≤ M_inv := fun w ↦ by
    rw [show g w - w = -(f (g w) - g w) by rw [hfg w]; ring, norm_neg]; exact hf_disp (g w)
  -- Step 3: Inverse Beltrami equation `∂̄g = ν_g * ∂g`, `‖ν_g‖ ≤ k`, `supp ν_g ⊆ B(0, R')`.
  set ν_g : ℂ → ℂ := fun w ↦
    -(μ (g w) * wirtingerDeriv f (g w) 1 / conj (wirtingerDeriv f (g w) 1))
  have hνg_cont : Continuous ν_g := by
    have hdf_cont : Continuous (fun z ↦ wirtingerDeriv f z 1) := by
      have heq : (fun z ↦ wirtingerDeriv f z 1) =
          fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 - I • fderiv ℝ f z I) :=
        funext fun z ↦ by rw [← wirtingerCLM_fderiv, wirtingerCLM_hol_eq]
      rw [heq]
      have hfd := hf_c1.continuous_fderiv one_ne_zero
      exact ((hfd.clm_apply continuous_const).sub
        ((hfd.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹
    have hdfg_cont : Continuous (fun w ↦ wirtingerDeriv f (g w) 1) :=
      hdf_cont.comp hg_c1.continuous
    refine ((hμ_sm.continuous.comp hg_c1.continuous).mul hdfg_cont).div
      (Complex.continuous_conj.comp hdfg_cont) (fun w ↦ ?_) |>.neg
    simpa using hdf_ne (g w)
  have hνg_bound : ∀ w, ‖ν_g w‖ ≤ k := fun w ↦ by
    dsimp only [ν_g]
    rw [norm_neg, norm_div, norm_mul, Complex.norm_conj,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hdf_ne (g w)))]
    exact hμb (g w)
  have hνg_supp : Function.support ν_g ⊆ closedBall (0 : ℂ) R' := by
    intro w hw
    rw [Function.mem_support] at hw
    have hμ_ne : μ (g w) ≠ 0 := fun h0 ↦ hw (by simp [ν_g, h0])
    have hgw_R : ‖g w‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hsupp (Function.mem_support.mpr hμ_ne)
    rw [mem_closedBall, dist_zero_right]
    have htri : ‖w‖ ≤ ‖g w‖ + ‖g w - w‖ := by
      conv_lhs => rw [show w = g w - (g w - w) by ring]
      exact norm_sub_le _ _
    have hle1 : ‖g w‖ ≤ max R 0 := hgw_R.trans (le_max_left R 0)
    have hle2 : ‖g w - w‖ ≤ M_inv := hg_disp w
    dsimp only [R']; linarith
  have hg_belt : ∀ w, conjWirtingerDeriv g w 1 = ν_g w * wirtingerDeriv g w 1 := by
    intro w
    have hcomp : (fderiv ℝ f (g w)).comp (fderiv ℝ g w) = ContinuousLinearMap.id ℝ ℂ := by
      have h1 := ((hf_c1.differentiable one_ne_zero (g w)).hasFDerivAt.comp w
        (hg_c1.differentiable one_ne_zero w).hasFDerivAt).fderiv
      rw [show (f ∘ g) = id from funext hfg, fderiv_id] at h1; exact h1.symm
    rw [← wirtingerCLM_fderiv f (g w), ← wirtingerCLM_fderiv g w, hf_belt (g w)] at hcomp
    exact wirtingerCLM_inv_beltrami (hdf_ne (g w)) ((hμb (g w)).trans_lt hk1) hcomp
  -- Step 4: `g = compactBeltramiMap ... ν_g` via Weyl + Liouville + `L^p` uniqueness.
  set h_g : ℂ → ℂ := fun w ↦ conjWirtingerDeriv g w 1
  have hhg_cont : Continuous h_g := by
    have heq : h_g = fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ g w 1 + I • fderiv ℝ g w I) :=
      funext fun w ↦ by rw [← wirtingerCLM_fderiv, wirtingerCLM_conj_eq]
    rw [heq]
    have hfd := hg_c1.continuous_fderiv one_ne_zero
    exact ((hfd.clm_apply continuous_const).add
      ((hfd.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹
  have hhg_supp : Function.support h_g ⊆ closedBall (0 : ℂ) R' := by
    intro w hw
    rw [Function.mem_support] at hw
    dsimp only [h_g] at hw
    rw [hg_belt w] at hw
    exact hνg_supp (Function.mem_support.mpr fun h0 ↦ hw (by simp [h0]))
  have hhg_c : HasCompactSupport h_g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') hhg_supp
  have hhg_mem : MemLp h_g (p : ℝ≥0∞) volume := hhg_cont.memLp_of_hasCompactSupport hhg_c
  set E : ℂ → ℂ := fun w ↦ g w - w - cauchyTransform h_g w
  have hE_cont : Continuous E := by
    have hTh_cont : Continuous (cauchyTransform h_g) :=
      (hCh hhg_mem hhg_supp).continuous
        (tsub_pos_iff_lt.mpr ((div_lt_one (zero_lt_two.trans hp2)).mpr hp2))
    exact (hg_c1.continuous.sub continuous_id).sub hTh_cont
  have hwk_g : HasWeakFDerivOn volume ⊤ g (fderiv ℝ g) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hg_c1.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun w _ ↦ hg_c1.differentiable one_ne_zero w)
  have hwk_id : HasWeakFDerivOn volume ⊤ (fun w : ℂ ↦ w)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) := by
    have hfeq : fderiv ℝ (fun w : ℂ ↦ w) = fun _ ↦ ContinuousLinearMap.id ℝ ℂ :=
      funext fun _ ↦ fderiv_fun_id
    have hloc : LocallyIntegrableOn (fderiv ℝ (fun w : ℂ ↦ w))
        (⊤ : TopologicalSpace.Opens ℂ) volume := by
      rw [hfeq]
      exact (continuous_const (y := ContinuousLinearMap.id ℝ ℂ)).locallyIntegrable
        |>.locallyIntegrableOn _
    rw [← hfeq]
    exact hasWeakFDerivOn_of_differentiableOn hloc (fun _ _ ↦ differentiableAt_id)
  have hwk_T := hasWeakFDerivOn_cauchyTransform hp2 hhg_mem hhg_supp
  have hwk_E : HasWeakConjWirtingerDerivOn volume ⊤ E 0 := by
    refine ((hwk_g.sub hwk_id).sub hwk_T).hasWeakConjWirtingerDerivOn.congr_ae_deriv
      (ae_of_all _ fun w ↦ ?_)
    have h1 : (fderiv ℝ g w - ContinuousLinearMap.id ℝ ℂ -
        wirtingerCLM (B (hhg_mem.toLp h_g) w) (h_g w)) =
        wirtingerCLM (wirtingerDeriv g w 1 - 1 - B (hhg_mem.toLp h_g) w) 0 := by
      rw [← wirtingerCLM_fderiv g w]
      ext v
      simp only [sub_apply, ContinuousLinearMap.id_apply, wirtingerCLM_apply, h_g]
      ring
    dsimp only
    rw [Pi.sub_apply, Pi.sub_apply, h1, wirtingerCLM_conj_eq, Pi.zero_apply]
  have hE_hol : Differentiable ℂ E :=
    differentiableOn_univ.mp (hwk_E.differentiableOn hE_cont.continuousOn)
  have hE_inf : Tendsto E (cocompact ℂ) (𝓝 0) := by
    have hg_cocomp : Tendsto g (cocompact ℂ) (cocompact ℂ) := by
      have hcc : (cocompact ℂ) = comap norm atTop := by
        rw [← Metric.cobounded_eq_cocompact, comap_norm_atTop]
      nth_rw 2 [hcc]
      rw [tendsto_comap_iff]
      refine tendsto_atTop_mono (fun w ↦ ?_)
        (tendsto_norm_cocompact_atTop.atTop_add (tendsto_const_nhds (x := -M_inv)))
      have htri : ‖w‖ - ‖g w‖ ≤ ‖g w - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le w (g w)
      change ‖w‖ + -M_inv ≤ ‖g w‖
      linarith [hg_disp w]
    have hg_sub_inf : Tendsto (fun w ↦ g w - w) (cocompact ℂ) (𝓝 0) := by
      rw [show (fun w ↦ g w - w) = fun w ↦ -(f (g w) - g w) from
        funext fun w ↦ by rw [hfg w]; ring]
      simpa using ((tendsto_compactBeltramiMap_sub_id_cocompact hp2 hk0 hμm hμbae hsupp
        hcontr).comp hg_cocomp).neg
    have hTh_inf : Tendsto (cauchyTransform h_g) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hhg1 : Integrable h_g volume := hhg_cont.integrable_of_hasCompactSupport hhg_c
      have hlim : Tendsto (fun w : ℂ ↦ (Real.pi * (‖w‖ - R'))⁻¹ * ∫ z, ‖h_g z‖)
          (cocompact ℂ) (𝓝 0) := by
        have hsub : Tendsto (fun w : ℂ ↦ Real.pi * (‖w‖ - R')) (cocompact ℂ) atTop :=
          Tendsto.const_mul_atTop Real.pi_pos
            (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_inv_atTop_zero.comp hsub).mul_const (∫ z, ‖h_g z‖)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R')] with w hw
      exact norm_cauchyTransform_le_of_lt_norm hhg1 hhg_supp hw
    simpa using hg_sub_inf.sub hTh_inf
  have hE_zero : ∀ w, E w = 0 := by
    have hE_bdd : Bornology.IsBounded (Set.range E) := by
      obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact'.mp
        ((tendsto_zero_iff_norm_tendsto_zero.mp hE_inf).eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hE_cont.continuousOn
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max C₁ 1, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases hw : w ∈ K
      · exact (hC₁ w hw).trans (le_max_left _ _)
      · have hlt : ‖E w‖ < 1 := by
          by_contra hnot; exact hw (hKsub hnot)
        exact hlt.le.trans (le_max_right _ _)
    obtain ⟨c₀, hc₀⟩ := hE_hol.exists_const_forall_eq_of_bounded hE_bdd
    have hc₀0 : c₀ = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun w ↦ (hc₀ w).symm) hE_inf
    intro w; rw [hc₀ w, hc₀0]
  have hg_rep : g = fun w ↦ w + cauchyTransform h_g w := funext fun w ↦ by
    have := hE_zero w; dsimp only [E] at this; linear_combination this
  -- Identify `hhg_mem.toLp h_g = thBeltramiSrcLp₁ ν_g` via weak derivatives.
  have hwk_eq : HasWeakFDerivOn volume ⊤ g
      (fun w ↦ wirtingerCLM (1 + B (hhg_mem.toLp h_g) w) (h_g w)) := by
    rw [hg_rep]
    refine (hwk_id.add hwk_T).congr_ae_deriv (ae_of_all _ fun w ↦ ?_)
    ext v
    simp only [Pi.add_apply, add_apply, ContinuousLinearMap.id_apply, wirtingerCLM_apply]
    ring
  have hfd_ae : fderiv ℝ g =ᵐ[volume.restrict (⊤ : TopologicalSpace.Opens ℂ)]
      fun w ↦ wirtingerCLM (1 + B (hhg_mem.toLp h_g) w) (h_g w) :=
    hwk_g.ae_eq hwk_eq
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hfd_ae
  have hu_fix : (hhg_mem.toLp h_g : ℂ → ℂ) =ᵐ[volume]
      fun w ↦ ν_g w * (1 + B (hhg_mem.toLp h_g) w) := by
    filter_upwards [hhg_mem.coeFn_toLp, hfd_ae] with w hw1 hw2
    have hhol : wirtingerDeriv g w 1 = 1 + B (hhg_mem.toLp h_g) w := by
      have := congrArg (fun L ↦ (2 : ℂ)⁻¹ • (L 1 - I • L I)) hw2
      simpa only [← wirtingerCLM_fderiv, wirtingerCLM_hol_eq] using this
    rw [hw1, show h_g w = conjWirtingerDeriv g w 1 from rfl, hg_belt w, hhol]
  have hLp_id : hhg_mem.toLp h_g =
      thBeltramiSrcLp₁ hp1 hptop hk0 hνg_cont.aestronglyMeasurable (ae_of_all _ hνg_bound)
        hνg_supp hcontr :=
    beltramiSourceLp_unique hp1 hptop hk0 hνg_cont.aestronglyMeasurable (ae_of_all _ hνg_bound)
      hνg_supp hcontr (hhg_mem.toLp h_g) hu_fix
  have hhg_eLp : (eLpNorm h_g (p : ℝ≥0∞) volume).toNNReal ≤ Real.toNNReal Lp_bound := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hLp_bound0]
    change (eLpNorm h_g (p : ℝ≥0∞) volume).toReal ≤ Lp_bound
    have hnorm_eq : (eLpNorm h_g (p : ℝ≥0∞) volume).toReal = ‖hhg_mem.toLp h_g‖ := by
      rw [Lp.norm_toLp]
    rw [hnorm_eq, hLp_id]
    have h3 := norm_beltramiSourceLp_le hp1 hptop hk0 hνg_cont.aestronglyMeasurable
      (ae_of_all _ hνg_bound) hνg_supp hcontr
    have h4 : ‖(memLp_of_support_subset_closedBall (p := (p : ℝ≥0∞))
        hνg_cont.aestronglyMeasurable (ae_of_all _ hνg_bound) hνg_supp).toLp ν_g‖ ≤
        k * (volume (closedBall (0 : ℂ) R')).toReal ^ (1 / (p : ℝ≥0∞).toReal) := by
      rw [Lp.norm_toLp]
      exact eLpNorm_le_of_support_subset_closedBall hp0 hptop hk0
        hνg_cont.aestronglyMeasurable (ae_of_all _ hνg_bound) hνg_supp
    have : 0 ≤ (1 - k * ‖B‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hcontr).le
    exact h3.trans (mul_le_mul_of_nonneg_left h4 this)
  have hg_hol : HolderWith C_inv (1 - 2 / p) (fun w ↦ g w - w) := by
    rw [show (fun w ↦ g w - w) = cauchyTransform h_g from funext fun w ↦ by rw [hg_rep]; simp]
    intro x y
    exact (hCh hhg_mem hhg_supp x y).trans (by dsimp only [C_inv]; gcongr)
  exact ⟨⟨eqv, hf_c1.continuous, hg_c1.continuous⟩, fun _ ↦ rfl, hg_c1, hg_disp, hg_hol⟩

end SmoothBeltrami

end Dynamics
