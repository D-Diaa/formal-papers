/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem

import PaperLib.Analysis.ParabolicCauchyRegularity.CoupledWitnesses
import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedGradSmoothing
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit

/-!
# Tempered Moment Evolution at Interior Times

This module passes the positive-time $L^1_\gamma \to W^{1,1}_\gamma$ gradient smoothing estimate
from classical solutions to the weak gradient of a regular coupled parabolic–ODE solution and
establishes interior integrability together with both weak and divergence-form time-derivative
identities for all tempered moment weights $\chi$ at interior times $t \in (0, T)$, proved
unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.Analysis.ParabolicCauchyRegularity.weighted_weakGradient_regularity_on_Icc`:
  interior weighted $W^{1,1}_\gamma$ weak-gradient integrability and uniform approximation by
  classical $C^{1,2}$ divergence-form parabolic solutions on $[t_1, t_2] \subset (0, T)$.
- `PaperLib.Analysis.ParabolicCauchyRegularity.temperedMomentWeight_interior_deriv`:
  interior integrability and both weak and pointwise-divergence time-derivative identities for
  tempered moment weights on $(0, T)$.
-/

public section

open MeasureTheory Filter Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff

namespace PaperLib.Analysis.ParabolicCauchyRegularity

variable {d m : ℕ}

/-! ### Section 1: Private helper lemmas -/

private lemma toEuclideanLin_eq_sum_single (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    M.toEuclideanLin v =
      ∑ i : Fin d, (∑ j : Fin d, M i j * EuclideanSpace.proj (𝕜 := ℝ) j v) •
        EuclideanSpace.single i (1 : ℝ) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]

private lemma integrable_mul_of_memWeightedL1_of_bound {γ C : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : MemWeightedL1 γ g)
    (hg_m : AEStronglyMeasurable g volume)
    (hbd : ∀ v, |f v| ≤ C * japaneseBracket v ^ γ) :
    Integrable (fun v ↦ f v * g v) volume := by
  refine Integrable.mono' ((memWeightedL1_iff.mp hg).norm.const_mul C) (hf.mul hg_m)
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
  calc |f v| * |g v| ≤ (C * japaneseBracket v ^ γ) * |g v| :=
        mul_le_mul_of_nonneg_right (hbd v) (abs_nonneg _)
    _ = C * (japaneseBracket v ^ γ * |g v|) := mul_assoc _ _ _

private lemma norm_integral_mul_sub_le_of_bound {γ C : ℝ}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : MemWeightedL1 γ g₁) (hg₂ : MemWeightedL1 γ g₂)
    (hbd : ∀ v, |f v| ≤ C * japaneseBracket v ^ γ) :
    ‖∫ v, (f v * g₁ v - f v * g₂ v)‖ ≤
      C * ∫ v, japaneseBracket v ^ γ * |g₂ v - g₁ v| := by
  have hi_diff : Integrable (fun v ↦ japaneseBracket v ^ γ * |g₂ v - g₁ v|) volume :=
    ((memWeightedL1_iff.mp hg₂).sub (memWeightedL1_iff.mp hg₁)).norm.congr
      (Eventually.of_forall fun v ↦ by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)])
  calc ‖∫ v, (f v * g₁ v - f v * g₂ v)‖
      ≤ ∫ v, ‖f v * g₁ v - f v * g₂ v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, C * (japaneseBracket v ^ γ * |g₂ v - g₁ v|) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hi_diff.const_mul C) (Eventually.of_forall fun v ↦ by
            dsimp only
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
            calc |f v| * |g₂ v - g₁ v| ≤ (C * japaneseBracket v ^ γ) * |g₂ v - g₁ v| :=
                  mul_le_mul_of_nonneg_right (hbd v) (abs_nonneg _)
              _ = C * (japaneseBracket v ^ γ * |g₂ v - g₁ v|) := mul_assoc _ _ _)
    _ = C * ∫ v, japaneseBracket v ^ γ * |g₂ v - g₁ v| := integral_const_mul _ _

private lemma integrable_weighted_grad_classical
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁_pos : 0 < T₁} {a b}
    (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁_pos a b 0 1)
    {γ : ℝ} {r : ℝ} (hr : r ∈ Set.Icc 0 T₁) :
    Integrable (fun v ↦ japaneseBracket v ^ γ • gradient (S.w r) v) volume := by
  have hcont : Continuous (fun v ↦ japaneseBracket v ^ γ • gradient (S.w r) v) :=
    (continuous_japaneseBracket_rpow γ).smul
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((S.contDiff_two r hr).continuous_fderiv (by simp)))
  refine Integrable.mono'
    ((integrable_japaneseBracket_rpow_mul_exp_neg γ 1 one_pos 0).const_mul S.decayBound)
    hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
  have hbd := S.norm_gradient_le r hr v
  rw [sub_zero] at hbd
  calc japaneseBracket v ^ γ * ‖gradient (S.w r) v‖
      ≤ japaneseBracket v ^ γ * (S.decayBound * Real.exp (-1 * japaneseBracket v)) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
    _ = S.decayBound * (japaneseBracket v ^ γ * Real.exp (-1 * japaneseBracket (v - 0))) := by
        rw [sub_zero]; ring

private lemma weighted_L1_tri_smooth {γ : ℝ}
    {u₀ g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hi1 : Integrable (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g₁ v)) volume)
    (hi2 : Integrable (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g₂ v)) volume)
    (hg1 : ContDiff ℝ ∞ g₁ ∧ HasCompactSupport g₁)
    (hg2 : ContDiff ℝ ∞ g₂ ∧ HasCompactSupport g₂) :
    (∫ v, japaneseBracket v ^ γ * |g₁ v - g₂ v|) ≤
      (∫ v, japaneseBracket v ^ γ * |u₀ v - g₁ v|) +
        (∫ v, japaneseBracket v ^ γ * |u₀ v - g₂ v|) := by
  have hn1 : Integrable (fun v ↦ japaneseBracket v ^ γ * |u₀ v - g₁ v|) volume :=
    hi1.norm.congr (Eventually.of_forall fun v ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)])
  have hn2 : Integrable (fun v ↦ japaneseBracket v ^ γ * |u₀ v - g₂ v|) volume :=
    hi2.norm.congr (Eventually.of_forall fun v ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)])
  have hi_nk : Integrable (fun v ↦ japaneseBracket v ^ γ * |g₁ v - g₂ v|) volume :=
    ((continuous_japaneseBracket_rpow γ).mul
      (hg1.1.continuous.sub hg2.1.continuous).abs).integrable_of_hasCompactSupport
      (((hg1.2.sub hg2.2).comp_left abs_zero).mul_left)
  rw [← integral_add hn1 hn2]
  refine integral_mono hi_nk (hn1.add hn2) fun v ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
  have : g₁ v - g₂ v = -(u₀ v - g₁ v) + (u₀ v - g₂ v) := by ring
  rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])

private lemma eLpNorm_one_weighted_mul_toReal {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun v ↦ japaneseBracket v ^ γ * f v) volume) :
    (eLpNorm (fun v ↦ japaneseBracket v ^ γ * f v) 1 volume).toReal =
      ∫ v, japaneseBracket v ^ γ * |f v| := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]

private lemma eLpNorm_one_weighted_smul_toReal {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Integrable (fun v ↦ japaneseBracket v ^ γ • f v) volume) :
    (eLpNorm (fun v ↦ japaneseBracket v ^ γ • f v) 1 volume).toReal =
      ∫ v, japaneseBracket v ^ γ * ‖f v‖ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]

/-! ### Section 2: Passage to weak gradients on compact interior intervals -/

private lemma classical_weighted_grad_diff_le
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ γ C_g r : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {hT₁_pos : 0 < T₁} (hT₁_lt : T₁ < T) (hr_0T : r ∈ Set.Icc 0 T₁)
    (hgrad_sm : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ {a b} (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        (fun t v ↦ A (y t) v) g hT₁_pos a b 0 1),
        (∫ v, japaneseBracket v ^ γ * ‖gradient (S.w r) v‖) ≤
          C_g * ∫ v, japaneseBracket v ^ γ * |g v|)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁ ∧ HasCompactSupport g₁)
    (hg₂ : ContDiff ℝ ∞ g₂ ∧ HasCompactSupport g₂)
    {a₁ a₂ b₁ b₂}
    (S₁ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g₁ hT₁_pos a₁ b₁ 0 1)
    (S₂ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g₂ hT₁_pos a₂ b₂ 0 1) :
    (∫ v, japaneseBracket v ^ γ * ‖gradient (S₁.w r) v - gradient (S₂.w r) v‖) ≤
      C_g * ∫ v, japaneseBracket v ^ γ * |g₁ v - g₂ v| := by
  obtain ⟨Lam, L_t, hLam, hLt, hA_nn, hA_bdd, hA_cont, hA_c1, hA_lip⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  obtain ⟨a₀, b₀, ⟨S₀⟩⟩ :=
    hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
      (hg₁.1.sub hg₂.1) (hg₁.2.sub hg₂.2) 0 one_pos
  have hlin := S₀.eq_linear_comb hLam hLt hA_nn hA_bdd hA_cont hA_c1 hA_lip S₁ S₂ 1 (-1)
    (fun v ↦ by simp [sub_eq_add_neg]) r hr_0T
  have hgr_eq : ∀ v, gradient (S₀.w r) v = gradient (S₁.w r) v - gradient (S₂.w r) v := fun v ↦ by
    have hfun : S₀.w r = fun z ↦ S₁.w r z - S₂.w r z := funext fun z ↦ by
      have := hlin z; simp only [one_mul, neg_one_mul] at this
      rwa [← sub_eq_add_neg] at this
    rw [hfun]
    have hfd : fderiv ℝ (fun z ↦ S₁.w r z - S₂.w r z) v =
        fderiv ℝ (S₁.w r) v - fderiv ℝ (S₂.w r) v :=
      (((S₁.contDiff_two r hr_0T).differentiable (by norm_num) v).hasFDerivAt.sub
        ((S₂.contDiff_two r hr_0T).differentiable (by norm_num) v).hasFDerivAt).fderiv
    simp only [gradient, hfd, map_sub]
  have hsm := hgrad_sm (hg₁.1.sub hg₂.1) (hg₁.2.sub hg₂.2) S₀
  simpa only [hgr_eq] using hsm

private lemma classical_weighted_grad_limit
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ γ C_g r : ℝ} {hT₁_pos : 0 < T₁} (hCg_nn : 0 ≤ C_g) (hr_0T : r ∈ Set.Icc 0 T₁)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_reg : ∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n))
    (hgi_diff : ∀ n, Integrable (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g n v)) volume)
    (hg_L1_real : Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0))
    {a_n : ℕ → Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b_n : ℕ → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S_n : ∀ n, ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) (g n) hT₁_pos (a_n n) (b_n n) 0 1)
    (hgrad_diff_bd : ∀ n k,
      (∫ v, japaneseBracket v ^ γ * ‖gradient ((S_n n).w r) v - gradient ((S_n k).w r) v‖) ≤
        C_g * ∫ v, japaneseBracket v ^ γ * |g n v - g k v|) :
    ∃ G : Lp (EuclideanSpace ℝ (Fin d)) 1 volume,
      Tendsto (fun n ↦ eLpNorm
        ((fun v ↦ japaneseBracket v ^ γ • gradient ((S_n n).w r) v) -
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 1 volume)
        atTop (𝓝 0) ∧
      (∀ n, (∫ v, ‖(G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v -
          japaneseBracket v ^ γ • gradient ((S_n n).w r) v‖) ≤
        C_g * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) := by
  have hmem_G : ∀ n,
      MemLp (fun v ↦ japaneseBracket v ^ γ • gradient ((S_n n).w r) v) 1 volume :=
    fun n ↦ memLp_one_iff_integrable.mpr (integrable_weighted_grad_classical (S_n n) hr_0T)
  let G_lp : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 1 volume := fun n ↦ (hmem_G n).toLp _
  have hnorm_G_diff : ∀ n k, ‖G_lp n - G_lp k‖ =
      ∫ v, japaneseBracket v ^ γ *
        ‖gradient ((S_n n).w r) v - gradient ((S_n k).w r) v‖ := fun n k ↦ by
    rw [Lp.norm_def]
    have hi_nk : Integrable (fun v ↦ japaneseBracket v ^ γ •
        (gradient ((S_n n).w r) v - gradient ((S_n k).w r) v)) volume :=
      ((memLp_one_iff_integrable.mp (hmem_G n)).sub
        (memLp_one_iff_integrable.mp (hmem_G k))).congr
        (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; rw [smul_sub])
    have hc : eLpNorm (⇑(G_lp n - G_lp k)) 1 volume =
        eLpNorm (fun v ↦ japaneseBracket v ^ γ •
          (gradient ((S_n n).w r) v - gradient ((S_n k).w r) v)) 1 volume :=
      eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_sub (G_lp n) (G_lp k), (hmem_G n).coeFn_toLp,
          (hmem_G k).coeFn_toLp] with v hsub hfn hfk
        rw [hsub, Pi.sub_apply, hfn, hfk, smul_sub])
    rw [hc, eLpNorm_one_weighted_smul_toReal hi_nk]
  have hG_cauchy : CauchySeq G_lp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set δ : ℝ := ε / (2 * (C_g + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := (hg_L1_real.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    rw [dist_eq_norm, hnorm_G_diff n k]
    have htri_g := weighted_L1_tri_smooth (hgi_diff n) (hgi_diff k) (hg_reg n) (hg_reg k)
    calc ∫ v, japaneseBracket v ^ γ * ‖gradient ((S_n n).w r) v - gradient ((S_n k).w r) v‖
        ≤ C_g * ∫ v, japaneseBracket v ^ γ * |g n v - g k v| := hgrad_diff_bd n k
      _ ≤ (C_g + 1) * ((∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) +
            (∫ v, japaneseBracket v ^ γ * |u₀ v - g k v|)) := by
          have hI_nn : 0 ≤ ∫ v, japaneseBracket v ^ γ * |g n v - g k v| :=
            integral_nonneg fun v ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
              (abs_nonneg _)
          calc C_g * ∫ v, japaneseBracket v ^ γ * |g n v - g k v|
              ≤ (C_g + 1) * ∫ v, japaneseBracket v ^ γ * |g n v - g k v| :=
                mul_le_mul_of_nonneg_right (by linarith) hI_nn
            _ ≤ _ := mul_le_mul_of_nonneg_left htri_g (by linarith)
      _ < (C_g + 1) * (δ + δ) :=
          mul_lt_mul_of_pos_left (add_lt_add (hN n hn) (hN k hk)) (by linarith)
      _ = ε := by dsimp only [δ]; field_simp; ring
  obtain ⟨G, hG_tend⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  have hG_eLp : Tendsto (fun n ↦ eLpNorm
      ((fun v ↦ japaneseBracket v ^ γ • gradient ((S_n n).w r) v) -
        (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 1 volume)
      atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' G_lp G).mp hG_tend).congr fun n ↦
      eLpNorm_congr_ae ?_
    filter_upwards [(hmem_G n).coeFn_toLp] with v hv
    simp only [Pi.sub_apply, G_lp, hv]
  refine ⟨G, hG_eLp, fun n ↦ ?_⟩
  have hL_tend : Tendsto (fun k ↦
      ∫ v, japaneseBracket v ^ γ * ‖gradient ((S_n n).w r) v - gradient ((S_n k).w r) v‖)
      atTop (𝓝 (∫ v, ‖(G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v -
        japaneseBracket v ^ γ • gradient ((S_n n).w r) v‖)) := by
    have h1 : Tendsto (fun k ↦ ‖G_lp n - G_lp k‖) atTop (𝓝 ‖G_lp n - G‖) :=
      (tendsto_const_nhds.sub hG_tend).norm
    have hrhs_eq : ‖G_lp n - G‖ =
        ∫ v, ‖(G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v -
          japaneseBracket v ^ γ • gradient ((S_n n).w r) v‖ := by
      rw [Lp.norm_def]
      have hi_nu : Integrable (fun v ↦
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v -
            japaneseBracket v ^ γ • gradient ((S_n n).w r) v) volume :=
        (memLp_one_iff_integrable.mp (Lp.memLp G)).sub (memLp_one_iff_integrable.mp (hmem_G n))
      have hc : eLpNorm (⇑(G_lp n - G)) 1 volume =
          eLpNorm (fun v ↦
            (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v -
              japaneseBracket v ^ γ • gradient ((S_n n).w r) v) 1 volume := by
        rw [← eLpNorm_neg]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (G_lp n) G, (hmem_G n).coeFn_toLp] with v hsub hfn
        rw [Pi.neg_apply, hsub, Pi.sub_apply, hfn, neg_sub]
      rw [hc, eLpNorm_one_eq_lintegral_eNorm hi_nu.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hi_nu,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [hrhs_eq] at h1
    exact h1.congr (hnorm_G_diff n)
  have hR_tend : Tendsto (fun k ↦
      C_g * ((∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) +
        (∫ v, japaneseBracket v ^ γ * |u₀ v - g k v|)))
      atTop (𝓝 (C_g * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C_g)).mul
      ((tendsto_const_nhds
        (x := ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)).add hg_L1_real)
  have hle_k : ∀ k, (∫ v, japaneseBracket v ^ γ *
        ‖gradient ((S_n n).w r) v - gradient ((S_n k).w r) v‖) ≤
      C_g * ((∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) +
        (∫ v, japaneseBracket v ^ γ * |u₀ v - g k v|)) := fun k ↦
    (hgrad_diff_bd n k).trans (mul_le_mul_of_nonneg_left
      (weighted_L1_tri_smooth (hgi_diff n) (hgi_diff k) (hg_reg n) (hg_reg k)) hCg_nn)
  exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall hle_k)

private lemma identify_weakGradient_from_weighted_limit
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {u₀ ur : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ γ C_w r : ℝ} {hT₁_pos : 0 < T₁} (hγ : 0 ≤ γ) (hr_0T : r ∈ Set.Icc 0 T₁)
    (hur_mem : MemWeightedSpaceL γ ur)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {a_n : ℕ → Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b_n : ℕ → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S_n : ∀ n, ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) (g n) hT₁_pos (a_n n) (b_n n) 0 1)
    (hg_L1_real : Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0))
    (hu_err : ∀ n, (∫ v, japaneseBracket v ^ γ * |ur v - (S_n n).w r v|) ≤
      C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)
    (G : Lp (EuclideanSpace ℝ (Fin d)) 1 volume)
    (hG_eLp : Tendsto (fun n ↦ eLpNorm
      ((fun v ↦ japaneseBracket v ^ γ • gradient ((S_n n).w r) v) -
        (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 1 volume)
      atTop (𝓝 0)) :
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      fun v ↦ japaneseBracket v ^ γ • wholeSpaceWeakGradient ur v := by
  have hG_int : Integrable (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp G)
  set g_lim : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ (japaneseBracket v ^ γ)⁻¹ •
      (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v
  have hglim_int : Integrable g_lim volume := by
    refine Integrable.mono' hG_int.norm
      (((continuous_japaneseBracket_rpow γ).inv₀ fun v ↦
        (Real.rpow_pos_of_pos (japaneseBracket_pos v) γ).ne').aestronglyMeasurable.smul
        hG_int.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (Real.rpow_pos_of_pos (japaneseBracket_pos v) γ))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_japaneseBracket v) hγ))
  have hG_eq_smul : ∀ v, (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v =
      japaneseBracket v ^ γ • g_lim v := fun v ↦ by
    dsimp only [g_lim]
    rw [smul_smul,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (japaneseBracket_pos v) γ).ne', one_smul]
  have hu_L1_tend : Tendsto (fun n ↦
      ∫⁻ v in (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
      ‖(S_n n).w r v - ur v‖ₑ) atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun n ↦ ENNReal.ofReal (C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun n ↦ C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := C_w)).mul hg_L1_real
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    have hi_lhs : Integrable (fun v ↦ japaneseBracket v ^ γ * (ur v - (S_n n).w r v)) volume :=
      ((memWeightedL1_iff.mp hur_mem.1).sub
        (memWeightedL1_iff.mp ((S_n n).memWeightedSpaceL γ hγ r hr_0T).1)).congr
        (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
    calc ∫⁻ v, ‖(S_n n).w r v - ur v‖ₑ
        ≤ ∫⁻ v, ‖japaneseBracket v ^ γ * (ur v - (S_n n).w r v)‖ₑ := by
          refine lintegral_mono fun v ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ), abs_sub_comm]
          exact le_mul_of_one_le_left (abs_nonneg _)
            (Real.one_le_rpow (one_le_japaneseBracket v) hγ)
      _ = ENNReal.ofReal (∫ v, japaneseBracket v ^ γ * |ur v - (S_n n).w r v|) := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hi_lhs]
          congr 1; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
      _ ≤ ENNReal.ofReal (C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) :=
          ENNReal.ofReal_le_ofReal (hu_err n)
  have hU_L1_tend : Tendsto (fun n ↦
      ∫⁻ v in (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))),
      ‖innerSL ℝ (gradient ((S_n n).w r) v) - innerSL ℝ (g_lim v)‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG_eLp (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    have hi_n := (integrable_weighted_grad_classical (γ := γ) (S_n n) hr_0T).sub hG_int
    rw [eLpNorm_one_eq_lintegral_eNorm hi_n.aestronglyMeasurable]
    refine lintegral_mono fun v ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hiso : ‖innerSL ℝ (gradient ((S_n n).w r) v) - innerSL ℝ (g_lim v)‖ =
        ‖gradient ((S_n n).w r) v - g_lim v‖ := by
      rw [← map_sub (innerSL ℝ), innerSL_apply_norm]
    rw [hiso]
    simp only [Pi.sub_apply]
    rw [hG_eq_smul v, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_rpow (one_le_japaneseBracket v) hγ)
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ur
      (fun v ↦ innerSL ℝ (g_lim v)) :=
    TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      ((MemWeightedL1.integrable hγ hur_mem.1).locallyIntegrable.locallyIntegrableOn _)
      (fun ξ ↦ (((innerSL ℝ ξ).integrable_comp hglim_int).congr
        (Eventually.of_forall fun v ↦ by
          dsimp only [Function.comp_def]
          rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])).locallyIntegrable
        |>.locallyIntegrableOn _)
      (fun n ↦ TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
        (((S_n n).contDiff_two r hr_0T).of_le one_le_two).contDiffOn)
      hu_L1_tend hU_L1_tend
  have hwg_ae : wholeSpaceWeakGradient ur =ᵐ[volume] g_lim :=
    wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn hw_fderiv
  filter_upwards [hwg_ae] with v hv
  rw [hG_eq_smul v, hv]

private lemma classical_weighted_weakGradient_approx_on_Icc
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T t₁ t₂ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀)
    (ht₁_pos : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂_lt : t₂ < T) :
    let T₁ : ℝ := (t₂ + T) / 2
    have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith
    ∃ (C_w C_g : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (a_n : ℕ → Fin d → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
      (b_n : ℕ → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
      (S_n : ∀ n, ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        (fun t v ↦ A (y t) v) (g n) hT₁_pos (a_n n) (b_n n) 0 1),
      0 ≤ C_w ∧ 0 ≤ C_g ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0) ∧
      (∀ r ∈ Set.Icc t₁ t₂,
        Integrable (fun v ↦ japaneseBracket v ^ γ • wholeSpaceWeakGradient (u r) v) volume ∧
        Integrable (fun v ↦ japaneseBracket v ^ γ *
          ‖wholeSpaceWeakGradient (u r) v‖) volume ∧
        (∀ n, (∫ v, japaneseBracket v ^ γ * |u r v - (S_n n).w r v|) ≤
          C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) ∧
        (∀ n, (∫ v, japaneseBracket v ^ γ *
            ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) ≤
          C_g * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)) := by
  intro T₁ hT₁_pos
  have hT₁_lt : T₁ < T := by dsimp only [T₁]; linarith
  have ht₁_lt : t₁ < T₁ := by dsimp only [T₁]; linarith
  have ht₂_lt_T₁ : t₂ < T₁ := by dsimp only [T₁]; linarith
  obtain ⟨hu_mem, C_w, hCw_nn, happrox⟩ :=
    hsol.weightedL1_regularity_and_approx hsys hinit hT₁_pos hT₁_lt hγ hu₀
  obtain ⟨C_g, hCg_nn, hgrad_sm⟩ :=
    hsol.exists_classical_weighted_grad_smoothing
      hsys hinit hT₁_pos hT₁_lt ht₁_pos ht₁_lt hγ
  obtain ⟨g, hg_reg, hg_tend⟩ := exists_smooth_compactSupport_approx_weightedSpaceL hγ hu₀
  have hg_eLp : Tendsto
      (fun n ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g n v)) 1 volume)
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (g n v - u₀ v)) 1 volume)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
        (fun _ ↦ zero_le) (fun n ↦ by rw [weightedSpaceLENorm_apply]; exact le_self_add)
    refine h1.congr fun n ↦ ?_
    rw [← eLpNorm_neg]
    exact eLpNorm_congr_ae (Eventually.of_forall fun v ↦ by simp only [Pi.neg_apply]; ring)
  have hgi_diff : ∀ n, Integrable (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g n v)) volume :=
    fun n ↦ ((memWeightedL1_iff.mp hu₀.1).sub
      (((continuous_japaneseBracket_rpow γ).mul
        (hg_reg n).1.continuous).integrable_of_hasCompactSupport
        (hg_reg n).2.mul_left)).congr
      (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
  have hg_L1_real :
      Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦
        (eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u₀ v - g n v)) 1 volume).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hg_eLp
    exact h2.congr fun n ↦ eLpNorm_one_weighted_mul_toReal (hgi_diff n)
  choose a_n b_n hS_n using fun n ↦
    hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
      (hg_reg n).1 (hg_reg n).2 0 one_pos
  let S_n := fun n ↦ Classical.choice (hS_n n)
  refine ⟨C_w, C_g, g, a_n, b_n, S_n, hCw_nn, hCg_nn, hg_reg, hg_L1_real, fun r hr ↦ ?_⟩
  have hr_Ico : r ∈ Set.Ico 0 T₁ := ⟨ht₁_pos.le.trans hr.1, hr.2.trans_lt ht₂_lt_T₁⟩
  have hr_Icc : r ∈ Set.Icc t₁ T₁ := ⟨hr.1, hr.2.trans ht₂_lt_T₁.le⟩
  have hr_0T : r ∈ Set.Icc 0 T₁ := ⟨hr_Ico.1, hr_Ico.2.le⟩
  have hu_err : ∀ n, (∫ v, japaneseBracket v ^ γ * |u r v - (S_n n).w r v|) ≤
      C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| := fun n ↦ by
    have h1 := happrox (hg_reg n).1 (hg_reg n).2 one_pos (S_n n) r hr_Ico
    have hi_lhs : Integrable (fun v ↦ japaneseBracket v ^ γ * (u r v - (S_n n).w r v)) volume :=
      ((memWeightedL1_iff.mp (hu_mem r hr_Ico).1).sub
        (memWeightedL1_iff.mp ((S_n n).memWeightedSpaceL γ hγ r hr_0T).1)).congr
        (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [eLpNorm_one_eq_lintegral_eNorm hi_lhs.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm (hgi_diff n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi_lhs,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hgi_diff n),
      ← ENNReal.ofReal_mul hCw_nn] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCw_nn
      (integral_nonneg fun _ ↦ norm_nonneg _))).mp h1
    have hl : (fun v ↦ ‖japaneseBracket v ^ γ * (u r v - (S_n n).w r v)‖) =
        fun v ↦ japaneseBracket v ^ γ * |u r v - (S_n n).w r v| := funext fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
    have hrh : (fun v ↦ ‖japaneseBracket v ^ γ * (u₀ v - g n v)‖) =
        fun v ↦ japaneseBracket v ^ γ * |u₀ v - g n v| := funext fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
    rwa [hl, hrh] at h2
  obtain ⟨G, hG_eLp, hG_err⟩ := classical_weighted_grad_limit hCg_nn hr_0T hg_reg hgi_diff
    hg_L1_real S_n (fun n k ↦ classical_weighted_grad_diff_le hsys hinit hsol hT₁_lt hr_0T
      (fun {_} hg_cd hg_cs {_ _} S ↦ hgrad_sm hg_cd hg_cs one_pos S r hr_Icc)
      (hg_reg n) (hg_reg k) (S_n n) (S_n k))
  have hG_ae := identify_weakGradient_from_weighted_limit hγ hr_0T (hu_mem r hr_Ico) S_n
    hg_L1_real hu_err G hG_eLp
  have hint_smul : Integrable (fun v ↦ japaneseBracket v ^ γ • wholeSpaceWeakGradient (u r) v)
      volume := (memLp_one_iff_integrable.mp (Lp.memLp G)).congr hG_ae
  have hint_norm : Integrable
      (fun v ↦ japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u r) v‖) volume :=
    hint_smul.norm.congr (Eventually.of_forall fun v ↦ by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)])
  have hgrad_err : ∀ n, (∫ v, japaneseBracket v ^ γ *
        ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) ≤
      C_g * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| := fun n ↦ by
    have heq : (∫ v, japaneseBracket v ^ γ *
          ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) =
        ∫ v, ‖(G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) v -
          japaneseBracket v ^ γ • gradient ((S_n n).w r) v‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hG_ae] with v hv
      rw [hv, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]
    rw [heq]
    exact hG_err n
  exact ⟨hint_smul, hint_norm, hu_err, hgrad_err⟩

/-- **Interior weighted $W^{1,1}_\gamma$ weak-gradient regularity and uniform classical
approximation**: on any compact interior interval $[t_1, t_2] \subset (0, T)$, there exist smooth
compactly supported initial approximants $g_n \to u_0$ in weighted $L^1_\gamma(\mathbb{R}^d)$ and
classical $C^{1,2}$ divergence-form parabolic solutions $w_n$ on $(0, t_2) \times \mathbb{R}^d$
(spatially $C^2$ on $[0, t_2]$ with $w_n(0, \cdot) = g_n$) such that for every $r \in [t_1, t_2]$:
1. $\langle \cdot \rangle^\gamma \nabla_w u(r)$ and
   $\langle \cdot \rangle^\gamma \|\nabla_w u(r)\|$ are integrable on $\mathbb{R}^d$;
2. $\langle \cdot \rangle^\gamma (u(r) - w_n(r)) \to 0$ in $L^1$ uniformly on $[t_1, t_2]$;
3. $\langle \cdot \rangle^\gamma (\nabla_w u(r) - \nabla w_n(r)) \to 0$ in $L^1$ uniformly on
   $[t_1, t_2]$. -/
theorem weighted_weakGradient_regularity_on_Icc
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T t₁ t₂ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀)
    (ht₁_pos : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂_lt : t₂ < T) :
    ∃ (C_w C_g : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
      (w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      0 ≤ C_w ∧ 0 ≤ C_g ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n, IsClassicalParabolicDivSolutionOn t₂ (fun t v ↦ A (y t) v) (w n)) ∧
      (∀ n, ∀ r ∈ Set.Icc 0 t₂, ContDiff ℝ 2 (w n r)) ∧
      (∀ n v, w n 0 v = g n v) ∧
      Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0) ∧
      (∀ r ∈ Set.Icc t₁ t₂,
        Integrable (fun v ↦ japaneseBracket v ^ γ • wholeSpaceWeakGradient (u r) v) volume ∧
        Integrable (fun v ↦ japaneseBracket v ^ γ *
          ‖wholeSpaceWeakGradient (u r) v‖) volume ∧
        (∀ n, (∫ v, japaneseBracket v ^ γ * |u r v - w n r v|) ≤
          C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) ∧
        (∀ n, (∫ v, japaneseBracket v ^ γ *
            ‖wholeSpaceWeakGradient (u r) v - gradient (w n r) v‖) ≤
          C_g * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)) := by
  obtain ⟨C_w, C_g, g, _, _, S_n, hCw_nn, hCg_nn, hg_reg, hg_L1, hreg_Icc⟩ :=
    classical_weighted_weakGradient_approx_on_Icc hsys hinit hsol hγ hu₀ ht₁_pos ht₁₂ ht₂_lt
  have ht₂_le : t₂ ≤ (t₂ + T) / 2 := by linarith
  have hsub_oo : Set.Ioo 0 t₂ ⊆ Set.Ioo 0 ((t₂ + T) / 2) := Set.Ioo_subset_Ioo_right ht₂_le
  have hsub_prod : Set.Ioo 0 t₂ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Set.Ioo 0 ((t₂ + T) / 2) ×ˢ Set.univ := Set.prod_mono hsub_oo Set.Subset.rfl
  refine ⟨C_w, C_g, g, fun n ↦ (S_n n).w, hCw_nn, hCg_nn, hg_reg, fun n ↦ ?_,
    fun n r hr ↦ (S_n n).contDiff_two r ⟨hr.1, hr.2.trans ht₂_le⟩,
    fun n v ↦ (S_n n).w_zero v, hg_L1, hreg_Icc⟩
  have hc := (S_n n).hw_classical
  exact ⟨fun t ht ↦ hc.1 t (hsub_oo ht), fun t ht ↦ hc.2.1 t (hsub_oo ht),
    hc.2.2.1.mono hsub_prod, hc.2.2.2.1.mono hsub_prod,
    fun i ↦ (hc.2.2.2.2.1 i).mono hsub_prod, fun t ht ↦ hc.2.2.2.2.2 t (hsub_oo ht)⟩

/-! ### Section 3: Modular helpers for tempered moment differentiation -/

private lemma classical_grad_continuousOn_time
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {t₁ t₂ T₁ : ℝ} {hT₁_pos : 0 < T₁} {a b}
    (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁_pos a b 0 1)
    (hsub_0T₁ : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T₁) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun r ↦ gradient (S.w r) v) (Set.Icc t₁ t₂) := by
  have hfun_eq : Set.EqOn (fun r ↦ gradient (S.w r) v)
      (fun r ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (Real.exp (-1 * japaneseBracket (v - 0)) •
          (TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v
            (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r)) +
            (fderiv ℝ (fun z ↦ -1 * japaneseBracket (z - 0)) v).smulRight
              (S.v (TauCeti.ParabolicSpaceTime.slabMk v
                (Set.projIcc 0 T₁ hT₁_pos.le r)))))) (Set.Icc t₁ t₂) := by
    intro r hr
    have hr_0T₁ := hsub_0T₁ hr
    have hw_eq : S.w r = fun z ↦ Real.exp (-1 * japaneseBracket (z - 0)) *
        S.v (TauCeti.ParabolicSpaceTime.slabMk z ⟨r, hr_0T₁⟩) := funext fun z ↦ by
      rw [S.w_def r z, Set.projIcc_of_mem hT₁_pos.le hr_0T₁]
    have hℓ_cd : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin d) ↦ -1 * japaneseBracket (z - 0)) :=
      contDiff_const.mul (contDiff_japaneseBracket.comp (contDiff_id.sub contDiff_const))
    have hfd := TauCeti.ParabolicC2HolderSpace.hasFDerivAt_exp_smul
      (hℓ_cd.differentiable (by simp) v) S.v ⟨r, hr_0T₁⟩
    have hfd_eq : fderiv ℝ (S.w r) v = Real.exp (-1 * japaneseBracket (v - 0)) •
        (TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v
          (TauCeti.ParabolicSpaceTime.slabMk v ⟨r, hr_0T₁⟩) +
          (fderiv ℝ (fun z ↦ -1 * japaneseBracket (z - 0)) v).smulRight
            (S.v (TauCeti.ParabolicSpaceTime.slabMk v ⟨r, hr_0T₁⟩))) := by
      simpa only [hw_eq, smul_eq_mul] using hfd.fderiv
    simp only [gradient, hfd_eq, Set.projIcc_of_mem hT₁_pos.le hr_0T₁]
  have hslab : Continuous (fun r : ℝ ↦ TauCeti.ParabolicSpaceTime.slabMk v
      (Set.projIcc 0 T₁ hT₁_pos.le r)) :=
    TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
      (continuous_const.prodMk (continuous_projIcc (h := hT₁_pos.le)))
  have hsf : Continuous (fun r ↦ TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v
      (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r))) :=
    (TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v).continuous.comp hslab
  have hsr : Continuous (fun r ↦
      (fderiv ℝ (fun z ↦ -1 * japaneseBracket (z - 0)) v).smulRight
      (S.v (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r)))) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℝ
      (fderiv ℝ (fun z ↦ -1 * japaneseBracket (z - 0)) v)).continuous.comp
      ((TauCeti.ParabolicC2HolderSpace.valueL S.v).continuous.comp hslab)
  have hc : Continuous (fun r ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (Real.exp (-1 * japaneseBracket (v - 0)) •
        (TauCeti.ParabolicC2HolderSpace.spatialFDerivL S.v
          (TauCeti.ParabolicSpaceTime.slabMk v (Set.projIcc 0 T₁ hT₁_pos.le r)) +
          (fderiv ℝ (fun z ↦ -1 * japaneseBracket (z - 0)) v).smulRight
            (S.v (TauCeti.ParabolicSpaceTime.slabMk v
              (Set.projIcc 0 T₁ hT₁_pos.le r)))))) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (continuous_smul.comp (continuous_const.prodMk (continuous_add.comp (hsf.prodMk hsr))))
  exact hc.continuousOn.congr hfun_eq

private lemma classical_flux_pairing_integrable_and_continuousOn
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T t₁ t₂ T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ C Lam : ℝ} (hC_nn : 0 ≤ C) (hLam_pos : 0 < Lam)
    {hT₁_pos : 0 < T₁} (hsub_0T₁ : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T₁)
    (hsub_Ico : Set.Icc t₁ t₂ ⊆ Set.Ico 0 T)
    (hA_op : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ,
      ‖(A (y r) v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ r ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A (y r) w i j))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hgrad_η_c : Continuous (gradient η))
    (hη_grad_bd : ∀ v, ‖gradient η v‖ ≤ C * japaneseBracket v ^ γ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {a b}
    (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁_pos a b 0 1) :
    (∀ r ∈ Set.Icc t₁ t₂,
      Integrable (fun v ↦ inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (gradient (S.w r) v))) volume) ∧
    ContinuousOn (fun r ↦ ∫ v, inner ℝ (gradient η v)
      ((A (y r) v).toEuclideanLin (gradient (S.w r) v))) (Set.Icc t₁ t₂) := by
  have hpt_bd : ∀ r ∈ Set.Icc t₁ t₂, ∀ v,
      ‖inner ℝ (gradient η v) ((A (y r) v).toEuclideanLin (gradient (S.w r) v))‖ ≤
        (C * Lam * S.decayBound) *
          (japaneseBracket v ^ γ * Real.exp (-1 * japaneseBracket (v - 0))) := fun r hr v ↦ by
    have hr_0T₁ := hsub_0T₁ hr
    have hbd := S.norm_gradient_le r hr_0T₁ v
    rw [sub_zero] at hbd
    calc ‖inner ℝ (gradient η v) ((A (y r) v).toEuclideanLin (gradient (S.w r) v))‖
        ≤ ‖gradient η v‖ * ‖(A (y r) v).toEuclideanLin (gradient (S.w r) v)‖ :=
          norm_inner_le_norm _ _
      _ ≤ (C * japaneseBracket v ^ γ) *
            (Lam * (S.decayBound * Real.exp (-1 * japaneseBracket v))) :=
          mul_le_mul (hη_grad_bd v)
            ((hA_op r hr_0T₁ v _).trans (mul_le_mul_of_nonneg_left hbd hLam_pos.le))
            (norm_nonneg _) (mul_nonneg hC_nn (Real.rpow_nonneg (japaneseBracket_nonneg v) γ))
      _ = (C * Lam * S.decayBound) *
            (japaneseBracket v ^ γ * Real.exp (-1 * japaneseBracket (v - 0))) := by
          rw [sub_zero]; ring
  have hF_int : ∀ r ∈ Set.Icc t₁ t₂,
      Integrable (fun v ↦ inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (gradient (S.w r) v))) volume := fun r hr ↦ by
    have hr_0T₁ := hsub_0T₁ hr
    have hgrad_w_c : Continuous (gradient (S.w r)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((S.contDiff_two r hr_0T₁).continuous_fderiv (by simp))
    have hAw_c : Continuous (fun v ↦ (A (y r) v).toEuclideanLin (gradient (S.w r) v)) := by
      simp_rw [toEuclideanLin_eq_sum_single]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_finsetSum Finset.univ fun j _ ↦
          (hA_c1 r hr_0T₁ i j).continuous.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hgrad_w_c)).smul continuous_const
    exact Integrable.mono'
      ((integrable_japaneseBracket_rpow_mul_exp_neg γ 1 one_pos 0).const_mul
        (C * Lam * S.decayBound))
      (hgrad_η_c.inner hAw_c).aestronglyMeasurable (Eventually.of_forall (hpt_bd r hr))
  refine ⟨hF_int, fun r₀ hr₀ ↦ ?_⟩
  refine continuousWithinAt_of_dominated
    (bound := fun v ↦ (C * Lam * S.decayBound) *
      (japaneseBracket v ^ γ * Real.exp (-1 * japaneseBracket (v - 0))))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      (hF_int r hr).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      Eventually.of_forall (hpt_bd r hr))
    ((integrable_japaneseBracket_rpow_mul_exp_neg γ 1 one_pos 0).const_mul
      (C * Lam * S.decayBound))
    (Eventually.of_forall fun v ↦ ?_)
  have hgw_cont := classical_grad_continuousOn_time S hsub_0T₁ v
  have hA_cont_r : ∀ i j, ContinuousOn (fun r ↦ A (y r) v i j) (Set.Icc t₁ t₂) := fun i j ↦ by
    have hcont_Aij : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)
        (U ×ˢ Set.univ) := (hsys.2.2.1.2.1 i j).continuousOn
    exact hcont_Aij.comp ((hsol.continuousOn_ode.mono hsub_Ico).prodMk continuousOn_const)
      (fun r hr ↦ ⟨hsol.2.2.2.1 r (hsub_Ico hr), Set.mem_univ v⟩)
  have hAw_cont_r : ContinuousOn
      (fun r ↦ (A (y r) v).toEuclideanLin (gradient (S.w r) v)) (Set.Icc t₁ t₂) := by
    simp_rw [toEuclideanLin_eq_sum_single]
    exact continuousOn_finsetSum Finset.univ fun i _ ↦
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        (hA_cont_r i j).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hgw_cont)).smul
      continuousOn_const
  exact (continuousOn_const.inner hAw_cont_r) r₀ hr₀

private lemma flux_pairing_continuousOn_and_approx
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T t₁ t₂ T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ C Lam C_g : ℝ} (hC_nn : 0 ≤ C) (hLam_pos : 0 < Lam) (hCg_nn : 0 ≤ C_g)
    (ht₁_pos : 0 < t₁) (ht₂_lt : t₂ < T)
    (hT₁_pos : 0 < T₁) (ht₂_lt_T₁ : t₂ < T₁)
    (hA_op : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ,
      ‖(A (y r) v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ r ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A (y r) w i j))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_grad_bd : ∀ v, ‖gradient η v‖ ≤ C * japaneseBracket v ^ γ)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {a_n : ℕ → Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b_n : ℕ → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S_n : ∀ n, ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) (g n) hT₁_pos (a_n n) (b_n n) 0 1)
    (hg_L1 : Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0))
    (hreg_Icc : ∀ r ∈ Set.Icc t₁ t₂,
      Integrable (fun v ↦ japaneseBracket v ^ γ • wholeSpaceWeakGradient (u r) v) volume ∧
      Integrable (fun v ↦ japaneseBracket v ^ γ *
        ‖wholeSpaceWeakGradient (u r) v‖) volume ∧
      (∀ n, (∫ v, japaneseBracket v ^ γ *
          ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) ≤
        C_g * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)) :
    (∀ r ∈ Set.Icc t₁ t₂,
      Integrable (fun v ↦ inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) volume) ∧
    (∀ n, ContinuousOn (fun r ↦ ∫ v, inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v))) (Set.Icc t₁ t₂)) ∧
    ContinuousOn (fun r ↦ ∫ v, inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) (Set.Icc t₁ t₂) ∧
    (∀ n, ∀ r ∈ Set.Icc t₁ t₂,
      |(∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) -
        (∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v)))| ≤
        (C * Lam * C_g) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) := by
  have hsub_0T₁ : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T₁ := fun r hr ↦
    ⟨ht₁_pos.le.trans hr.1, hr.2.trans ht₂_lt_T₁.le⟩
  have hsub_Ico : Set.Icc t₁ t₂ ⊆ Set.Ico 0 T := fun r hr ↦
    ⟨ht₁_pos.le.trans hr.1, hr.2.trans_lt ht₂_lt⟩
  have hgrad_η_c : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hη_cd.continuous_fderiv (by norm_num))
  have hinner_int : ∀ r ∈ Set.Icc t₁ t₂,
      Integrable (fun v ↦ inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) volume := fun r hr ↦ by
    have hr_0T₁ := hsub_0T₁ hr
    have hwg_aesm : AEStronglyMeasurable (wholeSpaceWeakGradient (u r)) volume :=
      ((hsol.2.2.2.2.2.2.2.1 r ⟨ht₁_pos.trans_le hr.1,
        hr.2.trans_lt ht₂_lt⟩).1.2.memLp_wholeSpaceWeakGradient).aestronglyMeasurable
    have hAw_aesm : AEStronglyMeasurable
        (fun v ↦ (A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v)) volume := by
      simp_rw [toEuclideanLin_eq_sum_single]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((hA_c1 r hr_0T₁ i j).continuous.aestronglyMeasurable).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
            hwg_aesm)).smul aestronglyMeasurable_const
    refine Integrable.mono' ((hreg_Icc r hr).2.1.const_mul (C * Lam))
      (continuous_inner.comp_aestronglyMeasurable
        (hgrad_η_c.aestronglyMeasurable.prodMk hAw_aesm)) (Eventually.of_forall fun v ↦ ?_)
    calc ‖inner ℝ (gradient η v)
            ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))‖
        ≤ ‖gradient η v‖ *
            ‖(A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v)‖ :=
          norm_inner_le_norm _ _
      _ ≤ (C * japaneseBracket v ^ γ) * (Lam * ‖wholeSpaceWeakGradient (u r) v‖) :=
          mul_le_mul (hη_grad_bd v) (hA_op r hr_0T₁ v _) (norm_nonneg _)
            (mul_nonneg hC_nn (Real.rpow_nonneg (japaneseBracket_nonneg v) γ))
      _ = C * Lam * (japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u r) v‖) := by ring
  have hFn_both := fun n ↦ classical_flux_pairing_integrable_and_continuousOn hsys hsol
    hC_nn hLam_pos hsub_0T₁ hsub_Ico hA_op hA_c1 hgrad_η_c hη_grad_bd (S_n n)
  have hFn_int := fun n ↦ (hFn_both n).1
  have hFn_cont := fun n ↦ (hFn_both n).2
  have hFn_diff : ∀ n, ∀ r ∈ Set.Icc t₁ t₂,
      |(∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) -
        (∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v)))| ≤
        (C * Lam * C_g) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| := fun n r hr ↦ by
    have hr_0T₁ := hsub_0T₁ hr
    have hsub : (∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) -
        (∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v))) =
        ∫ v, inner ℝ (gradient η v) ((A (y r) v).toEuclideanLin
          (wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v)) := by
      rw [← integral_sub (hinner_int r hr) (hFn_int n r hr)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [← inner_sub_right, ← map_sub]
    have hi_norm : Integrable (fun v ↦ japaneseBracket v ^ γ *
        ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) volume :=
      ((hreg_Icc r hr).1.sub (integrable_weighted_grad_classical (S_n n) hr_0T₁)).norm.congr
        (Eventually.of_forall fun v ↦ by
          dsimp only [Pi.sub_apply]
          rw [← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)])
    rw [hsub, ← Real.norm_eq_abs]
    calc ‖∫ v, inner ℝ (gradient η v) ((A (y r) v).toEuclideanLin
            (wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v))‖
        ≤ ∫ v, ‖inner ℝ (gradient η v) ((A (y r) v).toEuclideanLin
            (wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v, (C * Lam) * (japaneseBracket v ^ γ *
            ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hi_norm.const_mul (C * Lam)) (Eventually.of_forall fun v ↦ by
              calc ‖inner ℝ (gradient η v) ((A (y r) v).toEuclideanLin
                      (wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v))‖
                  ≤ ‖gradient η v‖ * ‖(A (y r) v).toEuclideanLin
                      (wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v)‖ :=
                    norm_inner_le_norm _ _
                _ ≤ (C * japaneseBracket v ^ γ) *
                      (Lam * ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) :=
                    mul_le_mul (hη_grad_bd v) (hA_op r hr_0T₁ v _) (norm_nonneg _)
                      (mul_nonneg hC_nn (Real.rpow_nonneg (japaneseBracket_nonneg v) γ))
                _ = (C * Lam) * (japaneseBracket v ^ γ *
                      ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖) := by ring)
      _ = (C * Lam) * ∫ v, japaneseBracket v ^ γ *
            ‖wholeSpaceWeakGradient (u r) v - gradient ((S_n n).w r) v‖ :=
          integral_const_mul _ _
      _ ≤ (C * Lam) * (C_g * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) :=
          mul_le_mul_of_nonneg_left ((hreg_Icc r hr).2.2 n) (mul_nonneg hC_nn hLam_pos.le)
      _ = (C * Lam * C_g) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| := by ring
  have hFn_unif : TendstoUniformlyOn
      (fun n r ↦ ∫ v, inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v)))
      (fun r ↦ ∫ v, inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v)))
      atTop (Set.Icc t₁ t₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδ : 0 < ε / (C * Lam * C_g + 1) := by positivity
    filter_upwards [hg_L1.eventually (gt_mem_nhds hδ)] with n hn r hr
    rw [Real.dist_eq]
    calc |(∫ v, inner ℝ (gradient η v)
            ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) -
          (∫ v, inner ℝ (gradient η v)
            ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v)))|
        ≤ (C * Lam * C_g) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| := hFn_diff n r hr
      _ ≤ (C * Lam * C_g + 1) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| :=
          mul_le_mul_of_nonneg_right (by linarith)
            (integral_nonneg fun v ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
              (abs_nonneg _))
      _ < (C * Lam * C_g + 1) * (ε / (C * Lam * C_g + 1)) :=
          mul_lt_mul_of_pos_left hn (by positivity)
      _ = ε := by field_simp
  exact ⟨hinner_int, hFn_cont, hFn_unif.continuousOn (Frequently.of_forall hFn_cont), hFn_diff⟩

private lemma frozen_weight_hasDerivAt
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {T t₁ t t₂ T₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    {γ C₀ C Lam C_w C_g : ℝ} (hγ : 0 ≤ γ) (hC₀_nn : 0 ≤ C₀) (hLam : 0 ≤ Lam)
    (ht₁_pos : 0 < t₁) (ht₁_lt_t : t₁ < t) (ht_lt_t₂ : t < t₂)
    (ht₂_lt : t₂ < T) (hT₁_pos : 0 < T₁) (ht₂_lt_T₁ : t₂ < T₁)
    (hA_op : ∀ r ∈ Set.Icc 0 T₁, ∀ v ξ,
      ‖(A (y r) v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1 : ∀ r ∈ Set.Icc 0 T₁, ∀ i j, ContDiff ℝ 1 (fun w ↦ A (y r) w i j))
    (hu_mem : ∀ s ∈ Set.Ico 0 T, MemWeightedSpaceL γ (u s))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_val_bd : ∀ v, |η v| ≤ C₀ * japaneseBracket v ^ γ)
    (hη_grad_bd : ∀ v, ‖gradient η v‖ ≤ C * japaneseBracket v ^ γ)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {a_n : ℕ → Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b_n : ℕ → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S_n : ∀ n, ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) (g n) hT₁_pos (a_n n) (b_n n) 0 1)
    (hg_L1 : Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0))
    (hu_err : ∀ s ∈ Set.Icc t₁ t₂, ∀ n,
      (∫ v, japaneseBracket v ^ γ * |u s v - (S_n n).w s v|) ≤
        C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)
    (hFn_cont : ∀ n, ContinuousOn (fun r ↦ ∫ v, inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v))) (Set.Icc t₁ t₂))
    (hF_cont : ContinuousOn (fun r ↦ ∫ v, inner ℝ (gradient η v)
        ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) (Set.Icc t₁ t₂))
    (hFn_diff : ∀ n, ∀ r ∈ Set.Icc t₁ t₂,
      |(∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))) -
        (∫ v, inner ℝ (gradient η v)
          ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v)))| ≤
        (C * Lam * C_g) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) :
    HasDerivAt (fun s ↦ ∫ v, η v * u s v)
      (-(∫ v, inner ℝ (gradient η v)
        ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v)))) t := by
  have ht_Icc : t ∈ Set.Icc t₁ t₂ := ⟨ht₁_lt_t.le, ht_lt_t₂.le⟩
  have ht_pos : 0 < t := ht₁_pos.trans ht₁_lt_t
  have ht_0T₁ : t ∈ Set.Icc 0 T₁ := ⟨ht_pos.le, ht_lt_t₂.le.trans ht₂_lt_T₁.le⟩
  obtain ⟨C_exp, hCexp_nn, hjb_exp⟩ :=
    japaneseBracket_rpow_le_mul_exp (d := d) (γ := γ) (by norm_num : (0 : ℝ) < 1 / 2)
  set C_η : ℝ := (max C₀ C) * C_exp
  have hCη_nn : 0 ≤ C_η := by positivity
  have hη_val_exp : ∀ x, |η x| ≤ C_η * Real.exp ((1 / 2) * japaneseBracket (x - 0)) := by
    intro x
    rw [sub_zero]
    calc |η x| ≤ C₀ * japaneseBracket x ^ γ := hη_val_bd x
      _ ≤ max C₀ C * (C_exp * Real.exp ((1 / 2) * japaneseBracket x)) :=
          mul_le_mul (le_max_left _ _) (hjb_exp x) (Real.rpow_nonneg (japaneseBracket_nonneg x) γ)
            (le_trans hC₀_nn (le_max_left _ _))
      _ = C_η * Real.exp ((1 / 2) * japaneseBracket x) := by dsimp only [C_η]; ring
  have hη_grad_exp : ∀ x,
      ‖gradient η x‖ ≤ C_η * Real.exp ((1 / 2) * japaneseBracket (x - 0)) := by
    intro x
    rw [sub_zero]
    calc ‖gradient η x‖ ≤ C * japaneseBracket x ^ γ := hη_grad_bd x
      _ ≤ max C₀ C * (C_exp * Real.exp ((1 / 2) * japaneseBracket x)) :=
          mul_le_mul (le_max_right _ _) (hjb_exp x)
            (Real.rpow_nonneg (japaneseBracket_nonneg x) γ) (le_trans hC₀_nn (le_max_left _ _))
      _ = C_η * Real.exp ((1 / 2) * japaneseBracket x) := by dsimp only [C_η]; ring
  set F : ℝ → ℝ := fun r ↦ ∫ v, inner ℝ (gradient η v)
    ((A (y r) v).toEuclideanLin (wholeSpaceWeakGradient (u r) v))
  set F_n : ℕ → ℝ → ℝ := fun n r ↦ ∫ v, inner ℝ (gradient η v)
    ((A (y r) v).toEuclideanLin (gradient ((S_n n).w r) v))
  have hη_pair_tend : ∀ s ∈ Set.Icc t₁ t₂,
      Tendsto (fun n ↦ ∫ v, η v * (S_n n).w s v) atTop (𝓝 (∫ v, η v * u s v)) := by
    intro s hs
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨ht₁_pos.le.trans hs.1, hs.2.trans_lt ht₂_lt⟩
    have hs_0T₁ : s ∈ Set.Icc 0 T₁ := ⟨ht₁_pos.le.trans hs.1, hs.2.trans ht₂_lt_T₁.le⟩
    have hη_u := integrable_mul_of_memWeightedL1_of_bound hη_cd.continuous.aestronglyMeasurable
      (hu_mem s hs_Ico).1 (hu_mem s hs_Ico).2.aestronglyMeasurable hη_val_bd
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C₀ * C_w)).mul hg_L1))
    have hη_Sn := integrable_mul_of_memWeightedL1_of_bound hη_cd.continuous.aestronglyMeasurable
      ((S_n n).memWeightedSpaceL γ hγ s hs_0T₁).1
      ((S_n n).contDiff_two s hs_0T₁).continuous.aestronglyMeasurable hη_val_bd
    rw [← integral_sub hη_Sn hη_u]
    calc ‖∫ v, (η v * (S_n n).w s v - η v * u s v)‖
        ≤ C₀ * ∫ v, japaneseBracket v ^ γ * |u s v - (S_n n).w s v| :=
          norm_integral_mul_sub_le_of_bound ((S_n n).memWeightedSpaceL γ hγ s hs_0T₁).1
            (hu_mem s hs_Ico).1 hη_val_bd
      _ ≤ C₀ * (C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) :=
          mul_le_mul_of_nonneg_left (hu_err s hs n) hC₀_nn
      _ = C₀ * C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| := by ring
  have hfrozen_eq : ∀ s ∈ Set.Icc t₁ t₂,
      (∫ v, η v * u s v) - (∫ v, η v * u t v) = -∫ r in t..s, F r := fun s hs ↦ by
    have hSn_eq : ∀ n, (∫ v, η v * (S_n n).w s v) - (∫ v, η v * (S_n n).w t v) =
        -∫ r in t..s, F_n n r := fun n ↦ by
      have hs0 : 0 ≤ s := ht₁_pos.le.trans hs.1
      have hsT : s ≤ T₁ := hs.2.trans ht₂_lt_T₁.le
      rcases le_total t s with hts | hst
      · exact (S_n n).integral_sub_eq_neg_intervalIntegral_inner hLam hA_op hA_c1
          (by norm_num : (1 / 2 : ℝ) < 1) hCη_nn hη_cd hη_val_exp hη_grad_exp
          ht_pos.le hts hsT
      · have h := (S_n n).integral_sub_eq_neg_intervalIntegral_inner hLam hA_op hA_c1
          (by norm_num : (1 / 2 : ℝ) < 1) hCη_nn hη_cd hη_val_exp hη_grad_exp
          hs0 hst ht_0T₁.2
        rw [intervalIntegral.integral_symm s t]
        linarith
    have hL := (hη_pair_tend s hs).sub (hη_pair_tend t ht_Icc)
    have hR : Tendsto (fun n ↦ -∫ r in t..s, F_n n r) atTop (𝓝 (-∫ r in t..s, F r)) := by
      refine Tendsto.neg ?_
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (by simpa only [mul_zero] using
          (tendsto_const_nhds (x := (C * Lam * C_g) * |s - t|)).mul hg_L1))
      have hsub_uIcc : Set.uIcc t s ⊆ Set.Icc t₁ t₂ := Set.uIcc_subset_Icc ht_Icc hs
      have hFn_ii : IntervalIntegrable (F_n n) volume t s :=
        ((hFn_cont n).mono hsub_uIcc).intervalIntegrable
      have hF_ii : IntervalIntegrable F volume t s :=
        (hF_cont.mono hsub_uIcc).intervalIntegrable
      rw [← intervalIntegral.integral_sub hFn_ii hF_ii]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
        (f := fun r ↦ F_n n r - F r)
        (C := (C * Lam * C_g) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hFn_diff n r (hsub_uIcc (Set.uIoc_subset_uIcc hr))
      exact hbd.trans_eq (by ring)
    exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hSn_eq n).symm)
  have hF_sm : StronglyMeasurableAtFilter F (𝓝 t) volume := by
    rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht₁_lt_t ht_lt_t₂)]
    exact ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin hF_cont measurableSet_Icc t
  have hF_ca : ContinuousAt F t := hF_cont.continuousAt (Icc_mem_nhds ht₁_lt_t ht_lt_t₂)
  have hftc : HasDerivAt (fun s ↦ (∫ v, η v * u t v) - ∫ r in t..s, F r) (-F t) t :=
    (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hF_sm hF_ca).const_sub
      (∫ v, η v * u t v)
  refine hftc.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht₁_lt_t ht_lt_t₂) fun s hs ↦ ?_)
  linarith [hfrozen_eq s hs]

/-! ### Section 4: Tempered moment weight interior derivatives -/

private lemma weightedL1_sub_tendsto_zero_nhdsWithin
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T t₁ t t₂ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀)
    (ht : t ∈ Set.Ioo 0 T) (ht₁_pos : 0 < t₁) (ht₁_lt_t : t₁ < t)
    (ht_lt_t₂ : t < t₂) (ht₂_lt : t₂ < T)
    (hu_mem : ∀ s ∈ Set.Ico 0 T, MemWeightedSpaceL γ (u s)) :
    Tendsto (fun s ↦ ∫ v, japaneseBracket v ^ γ * |u s v - u t v|) (𝓝[≠] t) (𝓝 0) := by
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hIcc_nhds : Set.Icc t₁ t₂ ∈ 𝓝[≠] t :=
    nhdsWithin_le_nhds (Icc_mem_nhds ht₁_lt_t ht_lt_t₂)
  have hnhds_le : 𝓝[≠] t ≤ 𝓝[Set.Ico 0 T] t :=
    nhdsWithin_le_nhds.trans_eq (nhdsWithin_eq_nhds.mpr (Ico_mem_nhds ht.1 ht.2)).symm
  have h1 : Tendsto
      (fun s ↦ eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u s - u t) v) 1 volume)
      (𝓝[≠] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hsol.tendsto_weightedSpaceLENorm_on_Ico hsys hinit hγ hu₀ ht_Ico).mono_left hnhds_le)
      (fun _ ↦ zero_le) (fun s ↦ by rw [weightedSpaceLENorm_apply]; exact le_self_add)
  have h2 : Tendsto (fun s ↦
      (eLpNorm (fun v ↦ japaneseBracket v ^ γ * (u s - u t) v) 1 volume).toReal)
      (𝓝[≠] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  refine h2.congr' (Filter.eventually_of_mem hIcc_nhds fun s hs ↦ ?_)
  have hs_Ico : s ∈ Set.Ico 0 T := ⟨ht₁_pos.le.trans hs.1, hs.2.trans_lt ht₂_lt⟩
  have hi : Integrable (fun v ↦ japaneseBracket v ^ γ * (u s v - u t v)) volume :=
    ((memWeightedL1_iff.mp (hu_mem s hs_Ico).1).sub
      (memWeightedL1_iff.mp (hu_mem t ht_Ico).1)).congr
      (Eventually.of_forall fun v ↦ by dsimp only [Pi.sub_apply]; ring)
  simpa only [Pi.sub_apply] using eLpNorm_one_weighted_mul_toReal hi

private lemma temperedMomentWeight_weak_hasDerivAt
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {T t₁ t t₂ γ C₀ C : ℝ} {χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsTemperedMomentWeightOn A y T γ χ)
    (ht : t ∈ Set.Ioo 0 T) (ht₁_pos : 0 < t₁) (ht₁_lt_t : t₁ < t)
    (ht_lt_t₂ : t < t₂) (ht₂_lt : t₂ < T)
    (hu_mem : ∀ s ∈ Set.Ico 0 T, MemWeightedSpaceL γ (u s))
    (hχ_val : ∀ s ∈ Set.Icc 0 t₂, ∀ v, |χ s v| ≤ C₀ * japaneseBracket v ^ γ)
    (hχ_der : ∀ s ∈ Set.Icc t₁ t₂, ∀ v,
      |deriv (fun r ↦ χ r v) s| ≤ C * japaneseBracket v ^ γ ∧
      japaneseBracket v * ‖gradient (χ s) v‖ ≤ C * japaneseBracket v ^ γ ∧
      |pointwiseDiv (fun w ↦ (A (y s) w).toEuclideanLin (gradient (χ s) w)) v| ≤
        C * japaneseBracket v ^ γ)
    (hL1_tend : Tendsto (fun s ↦ ∫ v, japaneseBracket v ^ γ * |u s v - u t v|) (𝓝[≠] t) (𝓝 0))
    (hfrozen_deriv : HasDerivAt (fun s ↦ ∫ v, χ t v * u s v)
      (-(∫ v, inner ℝ (gradient (χ t) v)
        ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v)))) t) :
    HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * u t v) -
        ∫ v, inner ℝ (gradient (χ t) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) t := by
  have ht_Icc : t ∈ Set.Icc t₁ t₂ := ⟨ht₁_lt_t.le, ht_lt_t₂.le⟩
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hIcc_nhds : Set.Icc t₁ t₂ ∈ 𝓝[≠] t :=
    nhdsWithin_le_nhds (Icc_mem_nhds ht₁_lt_t ht_lt_t₂)
  have hslope_bound : ∀ s ∈ Set.Icc t₁ t₂, s ≠ t → ∀ v,
      |slope (fun r ↦ χ r v) t s| ≤ C * japaneseBracket v ^ γ := fun s hs hne v ↦ by
    have hmvt := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ χ r v) (f' := fun r ↦ deriv (fun q ↦ χ q v) r)
      (fun r (hr : r ∈ Set.Icc t₁ t₂) ↦ (hχ.2.2.2.1 r ⟨ht₁_pos.trans_le hr.1,
        hr.2.trans_lt ht₂_lt⟩ v).hasDerivAt.hasDerivWithinAt)
      (fun r (hr : r ∈ Set.Icc t₁ t₂) ↦ by rw [Real.norm_eq_abs]; exact (hχ_der r hr v).1)
      ht_Icc hs
    rw [slope_def_field, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr
      (by simpa only [Real.norm_eq_abs] using hmvt)
  have hterm1 : Tendsto (fun s ↦ ∫ v, slope (fun r ↦ χ r v) t s * u t v) (𝓝[≠] t)
      (𝓝 (∫ v, deriv (fun r ↦ χ r v) t * u t v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun v ↦ C * (japaneseBracket v ^ γ * |u t v|))
      (Filter.eventually_of_mem hIcc_nhds fun s hs ↦ by
        have hs_Ico : s ∈ Set.Ico 0 T := ⟨ht₁_pos.le.trans hs.1, hs.2.trans_lt ht₂_lt⟩
        have hsc : Continuous (fun v ↦ slope (fun r ↦ χ r v) t s) := by
          simp_rw [slope_def_field]
          exact ((hχ.2.1 s hs_Ico).continuous.sub (hχ.2.1 t ht_Ico).continuous).div_const _
        exact hsc.aestronglyMeasurable.mul (hu_mem t ht_Ico).2.aestronglyMeasurable)
      (Filter.eventually_of_mem (Filter.inter_mem hIcc_nhds self_mem_nhdsWithin)
        fun s ⟨hs_cc, hs_ne⟩ ↦ Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |slope (fun r ↦ χ r v) t s| * |u t v|
              ≤ (C * japaneseBracket v ^ γ) * |u t v| :=
                mul_le_mul_of_nonneg_right (hslope_bound s hs_cc hs_ne v) (abs_nonneg _)
            _ = C * (japaneseBracket v ^ γ * |u t v|) := mul_assoc _ _ _)
      (((memWeightedL1_iff.mp (hu_mem t ht_Ico).1).norm.const_mul C).congr
        (Eventually.of_forall fun v ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)]))
      (Eventually.of_forall fun v ↦
        ((hχ.2.2.2.1 t ht v).hasDerivAt.tendsto_slope).mul (tendsto_const_nhds (x := u t v)))
  have hterm2 : Tendsto (fun s ↦ ∫ v, slope (fun r ↦ χ r v) t s * (u s v - u t v))
      (𝓝[≠] t) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem (Filter.inter_mem hIcc_nhds self_mem_nhdsWithin)
        fun s ⟨hs_cc, hs_ne⟩ ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hL1_tend))
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨ht₁_pos.le.trans hs_cc.1, hs_cc.2.trans_lt ht₂_lt⟩
    have hbd_sub := norm_integral_mul_sub_le_of_bound (hu_mem t ht_Ico).1 (hu_mem s hs_Ico).1
      (hslope_bound s hs_cc hs_ne)
    simpa only [← mul_sub, ← neg_sub (u s _), mul_neg, integral_neg, norm_neg] using hbd_sub
  rw [hasDerivAt_iff_tendsto_slope]
  have hsum : Tendsto (fun s ↦ (∫ v, slope (fun r ↦ χ r v) t s * u t v) +
      (∫ v, slope (fun r ↦ χ r v) t s * (u s v - u t v)) +
      slope (fun s ↦ ∫ v, χ t v * u s v) t s) (𝓝[≠] t)
      (𝓝 ((∫ v, deriv (fun s ↦ χ s v) t * u t v) -
        ∫ v, inner ℝ (gradient (χ t) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v)))) := by
    have h := (hterm1.add hterm2).add hfrozen_deriv.tendsto_slope
    simpa only [add_zero, sub_eq_add_neg] using h
  refine hsum.congr' (Filter.eventually_of_mem (Filter.inter_mem hIcc_nhds self_mem_nhdsWithin)
    fun s ⟨hs_cc, hs_ne⟩ ↦ ?_)
  have hs_Ico : s ∈ Set.Ico 0 T := ⟨ht₁_pos.le.trans hs_cc.1, hs_cc.2.trans_lt ht₂_lt⟩
  have hxs_us := integrable_mul_of_memWeightedL1_of_bound
    (hχ.2.1 s hs_Ico).continuous.aestronglyMeasurable (hu_mem s hs_Ico).1
    (hu_mem s hs_Ico).2.aestronglyMeasurable (hχ_val s ⟨ht₁_pos.le.trans hs_cc.1, hs_cc.2⟩)
  have hxs_ut := integrable_mul_of_memWeightedL1_of_bound
    (hχ.2.1 s hs_Ico).continuous.aestronglyMeasurable (hu_mem t ht_Ico).1
    (hu_mem t ht_Ico).2.aestronglyMeasurable (hχ_val s ⟨ht₁_pos.le.trans hs_cc.1, hs_cc.2⟩)
  have hxt_us := integrable_mul_of_memWeightedL1_of_bound
    (hχ.2.1 t ht_Ico).continuous.aestronglyMeasurable (hu_mem s hs_Ico).1
    (hu_mem s hs_Ico).2.aestronglyMeasurable (hχ_val t ⟨ht.1.le, ht_lt_t₂.le⟩)
  have hxt_ut := integrable_mul_of_memWeightedL1_of_bound
    (hχ.2.1 t ht_Ico).continuous.aestronglyMeasurable (hu_mem t ht_Ico).1
    (hu_mem t ht_Ico).2.aestronglyMeasurable (hχ_val t ⟨ht.1.le, ht_lt_t₂.le⟩)
  have h1 : (∫ v, slope (fun r ↦ χ r v) t s * u t v) =
      ((∫ v, χ s v * u t v) - ∫ v, χ t v * u t v) / (s - t) := by
    simp_rw [slope_def_field, div_mul_eq_mul_div, integral_div]
    rw [← integral_sub hxs_ut hxt_ut]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
  have h2 : (∫ v, slope (fun r ↦ χ r v) t s * (u s v - u t v)) =
      (((∫ v, χ s v * u s v) - ∫ v, χ s v * u t v) -
        ((∫ v, χ t v * u s v) - ∫ v, χ t v * u t v)) / (s - t) := by
    simp_rw [slope_def_field, div_mul_eq_mul_div, integral_div]
    congr 1
    have hsub1 : Integrable (fun v ↦ χ s v * u s v - χ s v * u t v) volume := hxs_us.sub hxs_ut
    have hsub2 : Integrable (fun v ↦ χ t v * u s v - χ t v * u t v) volume := hxt_us.sub hxt_ut
    rw [← integral_sub hxs_us hxs_ut, ← integral_sub hxt_us hxt_ut, ← integral_sub hsub1 hsub2]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
  have h3 : slope (fun s ↦ ∫ v, χ t v * u s v) t s =
      ((∫ v, χ t v * u s v) - ∫ v, χ t v * u t v) / (s - t) := by
    rw [slope_def_field]
  rw [h1, h2, h3, slope_def_field]
  have hne' : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
  field_simp
  ring

private lemma weak_flux_eq_pointwiseDiv_pairing
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {t T₁ γ C Lam C_w C_g : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hγ : 0 ≤ γ) (hC_nn : 0 ≤ C) (hLam : 0 ≤ Lam) {hT₁_pos : 0 < T₁}
    (ht_0T₁ : t ∈ Set.Icc 0 T₁)
    (hA_symm_t : ∀ v, (A (y t) v).IsSymm)
    (hA_op_t : ∀ v ξ, ‖(A (y t) v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖)
    (hA_c1_t : ∀ i j, ContDiff ℝ 1 (fun w ↦ A (y t) w i j))
    (hu_mem_t : MemWeightedSpaceL γ (u t))
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_grad_bd : ∀ v, ‖gradient η v‖ ≤ C * japaneseBracket v ^ γ)
    (hdiv_cont : Continuous
      (fun v ↦ pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v))
    (hdiv_bd : ∀ v, |pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v| ≤
      C * japaneseBracket v ^ γ)
    (hint3 : Integrable (fun v ↦ pointwiseDiv
      (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v * u t v) volume)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {a_n : ℕ → Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b_n : ℕ → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S_n : ∀ n, ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) (g n) hT₁_pos (a_n n) (b_n n) 0 1)
    (hg_L1 : Tendsto (fun n ↦ ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) atTop (𝓝 0))
    (hu_err_t : ∀ n, (∫ v, japaneseBracket v ^ γ * |u t v - (S_n n).w t v|) ≤
      C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|)
    (hFn_diff_t : ∀ n,
      |(∫ v, inner ℝ (gradient η v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) -
        (∫ v, inner ℝ (gradient η v)
          ((A (y t) v).toEuclideanLin (gradient ((S_n n).w t) v)))| ≤
        (C * Lam * C_g) * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) :
    -(∫ v, inner ℝ (gradient η v)
      ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) =
      ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v * u t v := by
  obtain ⟨C_exp, hCexp_nn, hjb_exp⟩ :=
    japaneseBracket_rpow_le_mul_exp (d := d) (γ := γ) (by norm_num : (0 : ℝ) < 1 / 2)
  set C_η : ℝ := C * C_exp
  have hCη_nn : 0 ≤ C_η := by positivity
  have hη_grad_exp : ∀ x,
      ‖gradient η x‖ ≤ C_η * Real.exp ((1 / 2) * japaneseBracket (x - 0)) := by
    intro x
    rw [sub_zero]
    calc ‖gradient η x‖ ≤ C * japaneseBracket x ^ γ := hη_grad_bd x
      _ ≤ C * (C_exp * Real.exp ((1 / 2) * japaneseBracket x)) :=
          mul_le_mul_of_nonneg_left (hjb_exp x) hC_nn
      _ = C_η * Real.exp ((1 / 2) * japaneseBracket x) := by dsimp only [C_η]; ring
  have hη_div_exp : ∀ x,
      |pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) x| ≤
        C_η * Real.exp ((1 / 2) * japaneseBracket (x - 0)) := fun x ↦ by
    rw [sub_zero]
    calc _ ≤ C * japaneseBracket x ^ γ := hdiv_bd x
      _ ≤ C * (C_exp * Real.exp ((1 / 2) * japaneseBracket x)) :=
          mul_le_mul_of_nonneg_left (hjb_exp x) hC_nn
      _ = C_η * Real.exp ((1 / 2) * japaneseBracket x) := by dsimp only [C_η]; ring
  have hL : Tendsto (fun n ↦ -(∫ v, inner ℝ (gradient η v)
      ((A (y t) v).toEuclideanLin (gradient ((S_n n).w t) v)))) atTop
      (𝓝 (-(∫ v, inner ℝ (gradient η v)
        ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))))) := by
    refine Tendsto.neg (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C * Lam * C_g)).mul hg_L1)))
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hFn_diff_t n
  have hR : Tendsto (fun n ↦ ∫ v, pointwiseDiv
      (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v * (S_n n).w t v) atTop
      (𝓝 (∫ v, pointwiseDiv
        (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v * u t v)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C * C_w)).mul hg_L1))
    have hdiv_Sn := integrable_mul_of_memWeightedL1_of_bound hdiv_cont.aestronglyMeasurable
      ((S_n n).memWeightedSpaceL γ hγ t ht_0T₁).1
      ((S_n n).contDiff_two t ht_0T₁).continuous.aestronglyMeasurable hdiv_bd
    rw [← integral_sub hdiv_Sn hint3]
    calc ‖∫ v, (pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v *
            (S_n n).w t v -
          pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v * u t v)‖
        ≤ C * ∫ v, japaneseBracket v ^ γ * |u t v - (S_n n).w t v| :=
          norm_integral_mul_sub_le_of_bound ((S_n n).memWeightedSpaceL γ hγ t ht_0T₁).1
            hu_mem_t.1 hdiv_bd
      _ ≤ C * (C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v|) :=
          mul_le_mul_of_nonneg_left (hu_err_t n) hC_nn
      _ = C * C_w * ∫ v, japaneseBracket v ^ γ * |u₀ v - g n v| := by ring
  have hEq_n : ∀ n, -(∫ v, inner ℝ (gradient η v)
        ((A (y t) v).toEuclideanLin (gradient ((S_n n).w t) v))) =
      ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v *
        (S_n n).w t v := fun n ↦
    neg_integral_inner_eq_integral_pointwiseDiv_mul (by norm_num : (1 / 2 : ℝ) < 1)
      hLam (S_n n).decayBound_nonneg hCη_nn hA_symm_t hA_op_t hA_c1_t
      ((S_n n).contDiff_two t ht_0T₁) ((S_n n).abs_w_le t ht_0T₁)
      ((S_n n).norm_gradient_le t ht_0T₁) hη_cd hη_grad_exp hη_div_exp
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hEq_n n).symm)

/-- **Tempered moment weight interior integrability and time-derivative identities**: for every
tempered moment weight $\chi$ of order $\gamma \ge 0$ and every $t \in (0, T)$, the
time-derivative, gradient-flux, and divergence pairings are integrable and both the weak and
pointwise-divergence `HasDerivAt` identities hold. -/
theorem temperedMomentWeight_interior_deriv
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀)
    {χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTemperedMomentWeightOn A y T γ χ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    Integrable (fun v ↦ deriv (fun s ↦ χ s v) t * u t v) volume ∧
    Integrable (fun v ↦ inner ℝ (gradient (χ t) v)
      ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) volume ∧
    Integrable (fun v ↦ pointwiseDiv
      (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v * u t v) volume ∧
    HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * u t v) -
        ∫ v, inner ℝ (gradient (χ t) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) t ∧
    HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * u t v) +
        ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v *
          u t v) t := by
  set t₁ : ℝ := t / 2
  set t₂ : ℝ := (t + T) / 2
  set T₁ : ℝ := (t₂ + T) / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [ht.1]
  have ht₁_lt_t : t₁ < t := by dsimp only [t₁]; linarith [ht.1]
  have ht_lt_t₂ : t < t₂ := by dsimp only [t₂]; linarith [ht.2]
  have ht₁₂ : t₁ ≤ t₂ := by linarith
  have ht₂_lt : t₂ < T := by dsimp only [t₂]; linarith [ht.2]
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith
  have hT₁_lt : T₁ < T := by dsimp only [T₁]; linarith
  have ht₂_lt_T₁ : t₂ < T₁ := by dsimp only [T₁]; linarith
  have ht_Icc : t ∈ Set.Icc t₁ t₂ := ⟨ht₁_lt_t.le, ht_lt_t₂.le⟩
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
  have ht_0T₁ : t ∈ Set.Icc 0 T₁ := ⟨ht.1.le, ht_lt_t₂.le.trans ht₂_lt_T₁.le⟩
  obtain ⟨C₀, hC₀_nn, hχ_val⟩ := hχ.2.2.2.2.1 t₂ ⟨by linarith, ht₂_lt⟩
  obtain ⟨C, hC_nn, hχ_der⟩ := hχ.2.2.2.2.2 t₁ t₂ ht₁_pos ht₁₂ ht₂_lt
  obtain ⟨Lam, _, hLam_pos, _, hA_op, _, _, hA_c1⟩ :=
    exists_slab_A_bounds hsys.2.2.1 (hsol.continuousOn_ode.mono (Set.Icc_subset_Ico_right hT₁_lt))
      (fun s hs ↦ hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩)
  have hu_mem := hsol.memWeightedSpaceL_on_Ico hsys hinit hγ hu₀
  obtain ⟨C_w, C_g, g, a_n, b_n, S_n, hCw_nn, hCg_nn, _, hg_L1, hreg_Icc⟩ :=
    classical_weighted_weakGradient_approx_on_Icc hsys hinit hsol hγ hu₀ ht₁_pos ht₁₂ ht₂_lt
  set η : EuclideanSpace ℝ (Fin d) → ℝ := χ t
  have hη_cd : ContDiff ℝ 2 η := hχ.2.1 t ht_Ico
  have hη_val_bd : ∀ v, |η v| ≤ C₀ * japaneseBracket v ^ γ :=
    hχ_val t ⟨ht.1.le, ht_lt_t₂.le⟩
  have hη_grad_bd : ∀ v, ‖gradient η v‖ ≤ C * japaneseBracket v ^ γ := fun v ↦ by
    calc ‖gradient η v‖ = 1 * ‖gradient η v‖ := (one_mul _).symm
      _ ≤ japaneseBracket v * ‖gradient η v‖ :=
          mul_le_mul_of_nonneg_right (one_le_japaneseBracket v) (norm_nonneg _)
      _ ≤ C * japaneseBracket v ^ γ := (hχ_der t ht_Icc v).2.1
  have hdt_aesm : AEStronglyMeasurable (fun v ↦ deriv (fun s ↦ χ s v) t) volume := by
    let hseq : ℕ → ℝ := fun k ↦ (t₂ - t) / ((k : ℝ) + 1)
    have hh_pos : ∀ k, 0 < hseq k := fun k ↦ by dsimp only [hseq]; positivity
    have hh_tend : Tendsto hseq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hh_pos)
      have h1 : Tendsto (fun k : ℕ ↦ (t₂ - t) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := t₂ - t)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact h1.congr fun k ↦ by dsimp only [hseq]; ring
    have hq_meas : ∀ k, AEStronglyMeasurable
        (fun v ↦ (χ (t + hseq k) v - χ t v) / hseq k) volume := fun k ↦ by
      have ht_in : t + hseq k ∈ Set.Ico 0 T := by
        have hle : hseq k ≤ t₂ - t :=
          div_le_self (by linarith) (by linarith : (1 : ℝ) ≤ k + 1)
        exact ⟨by linarith [ht.1, hh_pos k], by linarith⟩
      exact (((hχ.2.1 (t + hseq k) ht_in).continuous.sub
        (hχ.2.1 t ht_Ico).continuous).div_const (hseq k)).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hq_meas (Eventually.of_forall fun v ↦ ?_)
    have hsl := ((hχ.2.2.2.1 t ht v).hasDerivAt.tendsto_slope_zero_right).comp hh_tend
    exact hsl.congr fun k ↦ by simp only [Function.comp_def, smul_eq_mul, div_eq_inv_mul]
  have hint1 : Integrable (fun v ↦ deriv (fun s ↦ χ s v) t * u t v) volume :=
    integrable_mul_of_memWeightedL1_of_bound hdt_aesm (hu_mem t ht_Ico).1
      (hu_mem t ht_Ico).2.aestronglyMeasurable (fun v ↦ (hχ_der t ht_Icc v).1)
  obtain ⟨hinner_int, hFn_cont, hF_cont, hFn_diff⟩ :=
    flux_pairing_continuousOn_and_approx hsys hsol hC_nn hLam_pos hCg_nn
      ht₁_pos ht₂_lt hT₁_pos ht₂_lt_T₁ hA_op hA_c1 hη_cd hη_grad_bd S_n hg_L1
      (fun r hr ↦ ⟨(hreg_Icc r hr).1, (hreg_Icc r hr).2.1, (hreg_Icc r hr).2.2.2⟩)
  have hint2 := hinner_int t ht_Icc
  have hdiv_cont : Continuous
      (fun v ↦ pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient η w)) v) := by
    refine continuous_pointwiseDiv_of_contDiff_one ?_
    simp_rw [toEuclideanLin_eq_sum_single]
    have hgrad_c1 : ContDiff ℝ 1 (gradient η) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hη_cd.fderiv_right (by norm_num))
    exact ContDiff.sum fun i _ ↦ (ContDiff.sum fun j _ ↦
      (hA_c1 t ht_0T₁ i j).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hgrad_c1)).smul contDiff_const
  have hint3 : Integrable (fun v ↦ pointwiseDiv
      (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v * u t v) volume :=
    integrable_mul_of_memWeightedL1_of_bound hdiv_cont.aestronglyMeasurable (hu_mem t ht_Ico).1
      (hu_mem t ht_Ico).2.aestronglyMeasurable (fun v ↦ (hχ_der t ht_Icc v).2.2)
  have hfrozen_deriv := frozen_weight_hasDerivAt hγ hC₀_nn hLam_pos.le
    ht₁_pos ht₁_lt_t ht_lt_t₂ ht₂_lt hT₁_pos ht₂_lt_T₁ hA_op hA_c1 hu_mem
    hη_cd hη_val_bd hη_grad_bd S_n hg_L1 (fun s hs ↦ (hreg_Icc s hs).2.2.1)
    hFn_cont hF_cont hFn_diff
  have hL1_tend := weightedL1_sub_tendsto_zero_nhdsWithin hsys hinit hsol hγ hu₀
    ht ht₁_pos ht₁_lt_t ht_lt_t₂ ht₂_lt hu_mem
  have hderiv4 := temperedMomentWeight_weak_hasDerivAt hχ ht ht₁_pos ht₁_lt_t ht_lt_t₂ ht₂_lt
    hu_mem hχ_val hχ_der hL1_tend hfrozen_deriv
  have hibp_eq := weak_flux_eq_pointwiseDiv_pairing hγ hC_nn hLam_pos.le ht_0T₁
    (hsys.2.2.1.1 (y t) (hsol.2.2.2.1 t ht_Ico)) (hA_op t ht_0T₁) (hA_c1 t ht_0T₁)
    (hu_mem t ht_Ico) hη_cd hη_grad_bd hdiv_cont (fun v ↦ (hχ_der t ht_Icc v).2.2) hint3
    S_n hg_L1 (hreg_Icc t ht_Icc).2.2.1 (fun n ↦ hFn_diff n t ht_Icc)
  have hderiv5 : HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * u t v) +
        ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v *
          u t v) t := by
    simpa only [sub_eq_add_neg, η, hibp_eq] using hderiv4
  exact ⟨hint1, hint2, hint3, hderiv4, hderiv5⟩

/-! ### Non-vacuity witness on the nontrivial Gaussian heat–mass-decay solution -/

example :
    ∃ (y₀ : EuclideanSpace ℝ (Fin 1)),
      y₀ ∈ PDE.heatMassDecayDomain 1 ∧
      wholeSpaceGaussian (d := 1) 1 1 0 ≠ 0 ∧
      Integrable (fun v ↦ japaneseBracket v ^ (1 : ℝ) •
        wholeSpaceWeakGradient (PDE.heatGaussianProfile 1 1) v) volume ∧
      HasDerivAt (fun s ↦ ∫ v, (1 : ℝ) * PDE.heatGaussianProfile 1 s v)
        ((∫ v, deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 * PDE.heatGaussianProfile 1 1 v) +
          ∫ v, pointwiseDiv (fun w ↦ (PDE.identityDiffusion 1 1
            (PDE.heatMassDecayODE 1 1 y₀ 1) w).toEuclideanLin
              (gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) w)) v *
            PDE.heatGaussianProfile 1 1 v) 1 := by
  let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hy₀ : y₀ ∈ PDE.heatMassDecayDomain 1 := by
    simp [y₀, PDE.mem_heatMassDecayDomain_iff]
  have hsys := PDE.isAdmissibleParabolicODESystem_heatMassDecay 1 1
  have hinit := PDE.isAdmissibleParabolicODEInitialData_heatMassDecay (d := 1) hy₀
  have hsol := PDE.isRegularParabolicODESolutionOn_heatMassDecay (d := 1) hy₀ (T := 2) (by norm_num)
  have hreg := weighted_weakGradient_regularity_on_Icc hsys hinit hsol (γ := 1) zero_le_one
    hinit.1.1 (t₁ := 1 / 2) (t₂ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hIcc⟩ := hreg
  have hderiv := temperedMomentWeight_interior_deriv hsys hinit hsol (γ := 1) zero_le_one
    hinit.1.1 (PDE.isTemperedMomentWeightOn_const_one _ _ 2 zero_le_one)
    (t := 1) ⟨by norm_num, by norm_num⟩
  exact ⟨y₀, hy₀, by rw [wholeSpaceGaussian_apply]; simp,
    (hIcc 1 ⟨by norm_num, by norm_num⟩).1, hderiv.2.2.2.2⟩

end PaperLib.Analysis.ParabolicCauchyRegularity
