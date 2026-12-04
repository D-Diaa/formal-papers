/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HilbertAC
public import PaperLib.Analysis.ODE.SweepingProcess.Basic
public import PaperLib.Analysis.ODE.SweepingProcess.CatchingUp

import PaperLib.Analysis.ODE.SqrtDissipation
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Edmond–Thibault Well-Posedness for $L^1$-Perturbed Sweeping Processes

Existence, uniqueness, and a priori velocity bounds for Bochner absolutely continuous solutions to
$L^1$-perturbed Moreau sweeping processes
$\dot{x}(t) \in -N^P(C(t); x(t)) + h(t)$ on $[T_0, T]$ in an arbitrary real Hilbert space $H$
(without finite-dimensionality or separability assumptions), for general moving uniformly
$\rho$-prox-regular sets ($0 < \rho \le +\infty$) with Bochner absolutely continuous variation
$v \colon [T_0, T] \to \mathbb{R}$ and arbitrary Bochner-integrable perturbations
$h \in L^1([T_0, T]; H)$ (`ODE` namespace):

1. **Normalized $L^1$-perturbed existence (`ODE.exists_sweepingSolOn_normalized`)**:
   truncating $h_n(t) = \mathbf{1}_{\{\|h(t)\| \le n\}} h(t)$, solving each bounded-forcing problem
   via Moreau's catching-up theorem (`ODE.exists_sweepingSolOn_normalized_of_ae_norm_le`),
   establishing uniform Cauchy convergence on $[0, L]$ via the two-trajectory energy inequality,
   norm-difference derivative comparison, Bochner AC Grönwall comparison, and Dominated
   Convergence, reparametrizing by the strictly increasing arc-length clock
   $\psi(t) = \int_0^t (2\|h(s)\| + 1)\,\mathrm{d}s$ so that the reparametrized velocities have
   norm at most $1$ almost everywhere, extracting a weak-$L^2$ limit and Mazur convex combinations,
   and pulling back along $\psi$.
2. **Full Edmond–Thibault well-posedness theorem
   (`ODE.existsUnique_sweepingSolOn_of_isUniformlyProxRegular`)**:
   reparametrizing arbitrary moving uniformly $\rho$-prox-regular sets $(C, v, \rho)$ on $[T_0, T]$
   by the strictly increasing variation clock $\psi(t) = \int_{T_0}^t (1 + |v'(s)|)\,\mathrm{d}s$
   to reduce to the normalized $1$-Lipschitz setting, and combining existence with the universal
   velocity bound and uniqueness from `PaperLib.Analysis.ODE.SweepingProcess.Basic`.
3. **Nonconvex moving-set well-posedness witness
   (`ODE.existsUnique_sweepingSolOn_compl_ball_witness`)**:
   concrete realization on `EuclideanSpace ℝ (Fin 2)` for a translated open-disk complement.

## Main declarations

* `ODE.exists_sweepingSolOn_normalized`: existence of a perturbed sweeping process solution on
  `[0, L]` (`0 < L`) for a normalized $1$-Lipschitz moving uniformly $\rho$-prox-regular set and
  arbitrary `IntervalIntegrable h volume 0 L` in an arbitrary real Hilbert space.
* `ODE.existsUnique_sweepingSolOn_of_isUniformlyProxRegular`: full Edmond–Thibault existence,
  uniqueness, and universal velocity bound `‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t|` almost
  everywhere on `Icc T₀ T`.
* `ODE.existsUnique_sweepingSolOn_compl_ball_witness`: concrete nonconvex moving-set well-posedness
  witness in `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace ODE

section Helpers

private lemma isAbsolutelyContinuousOn_deriv_of_complete' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsAbsolutelyContinuousOn γ a b) :
    IntervalIntegrable (deriv γ) volume a b ∧
      ∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, deriv γ s := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have hae : ∀ᵐ s ∂volume.restrict (Icc a b), deriv γ s = v s :=
    (IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep).mono fun s hs ↦ hs.deriv
  refine ⟨hv.congr_ae (uIoc_of_le hab ▸
    Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae)),
    fun t ht ↦ ?_⟩
  rw [hrep t ht]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem; exact (hs ⟨hmem.1.le, hmem.2.trans ht.2⟩).symm

private lemma tendsto_convexCombo_of_tendsto' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {u₀ : E} (hu : Tendsto u atTop (𝓝 u₀))
    {s : ℕ → Finset ℕ} {c : ℕ → ℕ → ℝ}
    (hsc : ∀ K, ∀ j ∈ s K, K ≤ j ∧ 0 ≤ c K j) (hsum : ∀ K, ∑ j ∈ s K, c K j = 1) :
    Tendsto (fun K ↦ ∑ j ∈ s K, c K j • u j) atTop (𝓝 u₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hu) (ε / 2) (half_pos hε)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  have h1 : (∑ j ∈ s K, c K j • u j) - u₀ = ∑ j ∈ s K, c K j • (u j - u₀) := by
    calc (∑ j ∈ s K, c K j • u j) - u₀
        = (∑ j ∈ s K, c K j • u j) - (∑ j ∈ s K, c K j) • u₀ := by rw [hsum K, one_smul]
      _ = ∑ j ∈ s K, (c K j • u j - c K j • u₀) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ j ∈ s K, c K j • (u j - u₀) :=
          Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  rw [dist_eq_norm, h1]
  calc ‖∑ j ∈ s K, c K j • (u j - u₀)‖
      ≤ ∑ j ∈ s K, ‖c K j • (u j - u₀)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s K, c K j * (ε / 2) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hjK, hcj⟩ := hsc K j hj
        rw [norm_smul, Real.norm_of_nonneg hcj]
        refine mul_le_mul_of_nonneg_left ?_ hcj
        rw [← dist_eq_norm]
        exact (hK₀ j (hK.trans hjK)).le
    _ = (∑ j ∈ s K, c K j) * (ε / 2) := (Finset.sum_mul _ _ _).symm
    _ = ε / 2 := by rw [hsum K, one_mul]
    _ < ε := half_lt_self hε

private lemma tendsto_convexCombo_real_of_tendsto' {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) {s : ℕ → Finset ℕ} {c : ℕ → ℕ → ℝ}
    (hsc : ∀ K, ∀ j ∈ s K, K ≤ j ∧ 0 ≤ c K j) (hsum : ∀ K, ∑ j ∈ s K, c K j = 1) :
    Tendsto (fun K ↦ ∑ j ∈ s K, c K j * a j) atTop (𝓝 a₀) := by
  simpa only [smul_eq_mul] using tendsto_convexCombo_of_tendsto' (u := a) ha hsc hsum

/-- Strict-increase AC clock reparametrization on `[a, b]` (`a < b`) with density `w ≥ 1` and
inverse `φ` on `[0, ψ b]`, together with almost-everywhere positivity and reciprocal derivative
identities. -/
private lemma exists_ac_clock_inverse {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_int : IntervalIntegrable w volume a b) (hw_ge : ∀ s, 1 ≤ w s) :
    let ψ : ℝ → ℝ := fun t ↦ ∫ s in a..t, w s
    let L : ℝ := ψ b
    0 < L ∧
    IsAbsolutelyContinuousOn ψ a b ∧
    AbsolutelyContinuousOnInterval ψ a b ∧
    MonotoneOn ψ (Icc a b) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), 0 < deriv ψ t) ∧
    ∃ φ : ℝ → ℝ,
      IsAbsolutelyContinuousOn φ 0 L ∧
      AbsolutelyContinuousOnInterval φ 0 L ∧
      MonotoneOn φ (Icc 0 L) ∧
      MapsTo φ (Icc 0 L) (Icc a b) ∧
      φ 0 = a ∧ φ L = b ∧
      (∀ t ∈ Icc a b, φ (ψ t) = t) ∧
      (∀ τ ∈ Icc 0 L, ψ (φ τ) = τ) ∧
      (∀ᵐ τ ∂volume.restrict (Icc 0 L), 0 < deriv φ τ) ∧
      (∀ᵐ τ ∂volume.restrict (Icc 0 L), deriv φ τ * w (φ τ) = 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), deriv ψ t * deriv φ (ψ t) = 1) := by
  classical
  intro ψ L
  have hψa : ψ a = 0 := by simp [ψ]
  have hψ_ac : IsAbsolutelyContinuousOn ψ a b := ⟨w, hw_int, fun t _ ↦ by simp [ψ]⟩
  have hψ_aci : AbsolutelyContinuousOnInterval ψ a b := hψ_ac.absolutelyContinuousOnInterval hab.le
  have hψ_cont : ContinuousOn ψ (Icc a b) := hψ_ac.continuousOn hab.le
  have hψ_lip_low : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ → t₂ - t₁ ≤ ψ t₂ - ψ t₁ := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hsub1 : uIcc a t₁ ⊆ uIcc a b := by
      rw [uIcc_of_le ht₁.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht₁.2
    have hsub2 : uIcc a t₂ ⊆ uIcc a b := by
      rw [uIcc_of_le ht₂.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht₂.2
    have hsub12 : uIcc t₁ t₂ ⊆ uIcc a b := by
      rw [uIcc_of_le h12, uIcc_of_le hab.le]; exact Icc_subset_Icc ht₁.1 ht₂.2
    have hdiff : ψ t₂ - ψ t₁ = ∫ s in t₁..t₂, w s := by
      dsimp only [ψ]
      exact intervalIntegral.integral_interval_sub_left
        (hw_int.mono_set hsub2) (hw_int.mono_set hsub1)
    have hmono := intervalIntegral.integral_mono_on h12 intervalIntegrable_const
      (hw_int.mono_set hsub12) fun s _ ↦ hw_ge s
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    linarith
  have hψ_strict : StrictMonoOn ψ (Icc a b) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have := hψ_lip_low t₁ ht₁ t₂ ht₂ h12.le
    linarith
  have hψ_mono : MonotoneOn ψ (Icc a b) := hψ_strict.monotoneOn
  have hL_pos : 0 < L := by
    have := hψ_lip_low a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab.le
    dsimp only [L] at this ⊢; linarith
  have hψ_deriv_w : ∀ᵐ t ∂volume.restrict (Icc a b), deriv ψ t = w t :=
    (IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hw_int (fun _ _ ↦ by simp [ψ])).mono
      fun _ h ↦ h.deriv
  have hψ_deriv_pos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < deriv ψ t :=
    hψ_deriv_w.mono fun t ht ↦ by linarith [hw_ge t]
  have hsurj : Icc 0 L ⊆ ψ '' Icc a b := by
    simpa only [hψa] using intermediate_value_Icc hab.le hψ_cont
  let φ : ℝ → ℝ := fun τ ↦ Function.invFunOn ψ (Icc a b) τ
  have hφ_mem : ∀ {τ}, τ ∈ Icc 0 L → φ τ ∈ Icc a b := fun {τ} hτ ↦
    (hsurj hτ).elim fun t ⟨ht, hts⟩ ↦
      (Function.invFunOn_pos (f := ψ) (s := Icc a b) (b := τ) ⟨t, ht, hts⟩).1
  have hψφ : ∀ {τ}, τ ∈ Icc 0 L → ψ (φ τ) = τ := fun {τ} hτ ↦
    (hsurj hτ).elim fun t ⟨ht, hts⟩ ↦
      (Function.invFunOn_pos (f := ψ) (s := Icc a b) (b := τ) ⟨t, ht, hts⟩).2
  have hφψ : ∀ t ∈ Icc a b, φ (ψ t) = t := by
    intro t ht
    have hψt : ψ t ∈ Icc 0 L := by
      rw [← hψa]
      exact ⟨hψ_mono ⟨le_rfl, hab.le⟩ ht ht.1, hψ_mono ht ⟨hab.le, le_rfl⟩ ht.2⟩
    exact hψ_strict.injOn (hφ_mem hψt) ht (hψφ hψt)
  have hφ0 : φ 0 = a := by rw [← hψa, hφψ a ⟨le_rfl, hab.le⟩]
  have hφL : φ L = b := by dsimp only [L]; exact hφψ b ⟨hab.le, le_rfl⟩
  have hφ_mono : MonotoneOn φ (Icc 0 L) := by
    intro τ₁ hτ₁ τ₂ hτ₂ h12
    by_contra hlt; push Not at hlt
    have hstrict := hψ_strict (hφ_mem hτ₂) (hφ_mem hτ₁) hlt
    rw [hψφ hτ₂, hψφ hτ₁] at hstrict
    linarith
  have hφ_lip : LipschitzOnWith 1 φ (Icc 0 L) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro τ₁ hτ₁ τ₂ hτ₂
    wlog h12 : τ₁ ≤ τ₂ generalizing τ₁ τ₂
    · rw [dist_comm (φ τ₁) (φ τ₂), dist_comm τ₁ τ₂]
      exact this τ₂ hτ₂ τ₁ hτ₁ (le_of_not_ge h12)
    have ht12 : φ τ₁ ≤ φ τ₂ := hφ_mono hτ₁ hτ₂ h12
    have hlow := hψ_lip_low (φ τ₁) (hφ_mem hτ₁) (φ τ₂) (hφ_mem hτ₂) ht12
    rw [hψφ hτ₂, hψφ hτ₁] at hlow
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr ht12), abs_of_nonpos (sub_nonpos.mpr h12)]
    linarith
  have hφ_ac : IsAbsolutelyContinuousOn φ 0 L :=
    isAbsolutelyContinuousOn_of_lipschitzOnWith_hilbert hL_pos.le hφ_lip
  have hφ_aci : AbsolutelyContinuousOnInterval φ 0 L :=
    hφ_ac.absolutelyContinuousOnInterval hL_pos.le
  have hφ_cont : ContinuousOn φ (Icc 0 L) := hφ_lip.continuousOn
  have hφ_deriv_pos : ∀ᵐ τ ∂volume.restrict (Icc 0 L), 0 < deriv φ τ := by
    let S : Set ℝ := Icc 0 L ∩ {τ | ¬ 0 < deriv φ τ}
    have hS_meas : MeasurableSet S :=
      measurableSet_Icc.inter (measurableSet_lt measurable_const (measurable_deriv φ)).compl
    have hmap := hψ_aci.map_withDensity_deriv_of_monotoneOn hab.le hψ_mono
    rw [hψa] at hmap
    have hψ_aem : AEMeasurable ψ (volume.restrict (Icc a b)) :=
      hψ_cont.aemeasurable measurableSet_Icc
    have hν_aem : AEMeasurable ψ ((volume.restrict (Icc a b)).withDensity
        (fun t ↦ ENNReal.ofReal (deriv ψ t))) :=
      hψ_aem.mono_ac (withDensity_absolutelyContinuous _ _)
    let ψExt : ℝ → ℝ := fun t ↦ ψ (Set.projIcc a b hab.le t)
    have hψExt_cont : Continuous ψExt :=
      hψ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t ↦ (Set.projIcc a b hab.le t).2
    let T : Set ℝ := Icc a b ∩ ψExt ⁻¹' S
    have hT_meas : MeasurableSet T :=
      measurableSet_Icc.inter (hψExt_cont.measurable hS_meas)
    have hzero_S : volume.restrict (Icc 0 L) S = 0 := by
      have hae_set : (ψ ⁻¹' S : Set ℝ) =ᵐ[volume.restrict (Icc a b)] T := by
        refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
        have hpt : ψExt t = ψ t := by dsimp [ψExt]; rw [Set.projIcc_of_mem hab.le ht]
        simp [T, ht, hpt]
      have hpre_eq :
          ((volume.restrict (Icc a b)).withDensity (fun t ↦ ENNReal.ofReal (deriv ψ t)))
            (ψ ⁻¹' S) =
          ((volume.restrict (Icc a b)).withDensity (fun t ↦ ENNReal.ofReal (deriv ψ t))) T :=
        measure_congr (withDensity_absolutelyContinuous _ _ hae_set)
      rw [← hmap, Measure.map_apply_of_aemeasurable hν_aem hS_meas, hpre_eq,
        withDensity_apply (fun t ↦ ENNReal.ofReal (deriv ψ t)) hT_meas]
      have hae_ioo : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
      have hae_notT : ∀ᵐ t ∂volume.restrict (Icc a b), t ∉ T := by
        filter_upwards [hae_ioo, hψ_ac.ae_hasDerivAt_deriv hab.le, hψ_deriv_pos]
          with t ht hdψ hpos hmem
        have hψt_ioo : ψ t ∈ Ioo 0 L := by
          rw [← hψa]
          exact ⟨hψ_strict ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self ht) ht.1,
            hψ_strict (Ioo_subset_Icc_self ht) ⟨hab.le, le_rfl⟩ ht.2⟩
        have hφ_contAt : ContinuousAt φ (ψ t) :=
          (hφ_cont (ψ t) (Ioo_subset_Icc_self hψt_ioo)).continuousAt
            (Icc_mem_nhds hψt_ioo.1 hψt_ioo.2)
        have hinv_nhds : ∀ᶠ y in 𝓝 (ψ t), ψ (φ y) = y :=
          Filter.mem_of_superset (Ioo_mem_nhds hψt_ioo.1 hψt_ioo.2) fun y hy ↦
            hψφ (Ioo_subset_Icc_self hy)
        have hdψ' : HasDerivAt ψ (deriv ψ t) (φ (ψ t)) := by
          rwa [hφψ t (Ioo_subset_Icc_self ht)]
        have hdφ : HasDerivAt φ (deriv ψ t)⁻¹ (ψ t) :=
          hdψ'.of_local_left_inverse hφ_contAt hpos.ne' hinv_nhds
        have hmemS : ψ t ∈ S := by
          have hpt : ψExt t = ψ t := by
            dsimp [ψExt]; rw [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
          exact (by simpa [T, hpt] using hmem : (t ∈ Icc a b) ∧ ψ t ∈ S).2
        exact hmemS.2 (by rw [hdφ.deriv]; exact inv_pos.mpr hpos)
      rw [setLIntegral_congr_fun_ae (g := fun _ ↦ (0 : ℝ≥0∞)) hT_meas
        (hae_notT.mono fun t ht hmem ↦ absurd hmem ht), lintegral_const]
      exact zero_mul _
    have hnotS_ae : ∀ᵐ τ ∂volume.restrict (Icc 0 L), τ ∉ S := by
      rw [ae_iff]; simp only [not_not]; exact hzero_S
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnotS_ae] with τ hτ hnotS
    by_contra hle; exact hnotS ⟨hτ, hle⟩
  have hφ_recip : ∀ᵐ τ ∂volume.restrict (Icc 0 L), deriv φ τ * w (φ τ) = 1 := by
    have hψ_comp : IsAbsolutelyContinuousOn ψ (φ 0) (φ L) := by
      rwa [hφ0, hφL]
    have hae_chain := ae_deriv_comp_of_ae_deriv_pos_monotoneOn hL_pos.le hφ_aci hφ_mono
      hφ_deriv_pos hψ_comp
    have hae_w := ae_comp_of_ae_deriv_pos_monotoneOn hL_pos.le hφ_aci hφ_mono hφ_deriv_pos
      (P := fun t ↦ deriv ψ t = w t) (by rwa [hφ0, hφL])
    have hae_ioo : ∀ᵐ τ ∂volume.restrict (Icc 0 L), τ ∈ Ioo 0 L := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_ioo, hae_chain, hae_w] with τ hτ hch hw_eq
    have hd_id : deriv (ψ ∘ φ) τ = 1 := by
      have hid := (hasDerivAt_id τ).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2) fun y hy ↦ hψφ (Ioo_subset_Icc_self hy))
      exact hid.deriv
    rw [hd_id, smul_eq_mul, hw_eq] at hch
    exact hch.symm
  have hψ_recip : ∀ᵐ t ∂volume.restrict (Icc a b), deriv ψ t * deriv φ (ψ t) = 1 := by
    have hφ_comp : IsAbsolutelyContinuousOn φ (ψ a) (ψ b) := by
      rw [hψa]; exact hφ_ac
    have hae_chain := ae_deriv_comp_of_ae_deriv_pos_monotoneOn hab.le hψ_aci hψ_mono
      hψ_deriv_pos hφ_comp
    have hae_ioo : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_ioo, hae_chain] with t ht hch
    have hd_id : deriv (φ ∘ ψ) t = 1 := by
      have hid := (hasDerivAt_id t).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦
          hφψ y (Ioo_subset_Icc_self hy))
      exact hid.deriv
    rw [hd_id, smul_eq_mul] at hch
    exact hch.symm
  exact ⟨hL_pos, hψ_ac, hψ_aci, hψ_mono, hψ_deriv_pos,
    ⟨φ, hφ_ac, hφ_aci, hφ_mono, fun _ hτ ↦ hφ_mem hτ, hφ0, hφL, hφψ, fun _ hτ ↦ hψφ hτ,
      hφ_deriv_pos, hφ_recip, hψ_recip⟩⟩

private lemma exists_truncSeq_tendsto_integral_norm_sub {H : Type*} [NormedAddCommGroup H]
    {h : ℝ → H} {L : ℝ} (hL : 0 < L) (hh : IntervalIntegrable h volume 0 L) :
    let hTrunc : ℕ → ℝ → H := fun n t ↦ if ‖h t‖ ≤ (n : ℝ) then h t else 0
    (∀ n, IntervalIntegrable (hTrunc n) volume 0 L) ∧
    (∀ n t, ‖hTrunc n t‖ ≤ (n : ℝ)) ∧
    (∀ t, Tendsto (fun n ↦ hTrunc n t) atTop (𝓝 (h t))) ∧
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..L, ‖hTrunc n s - h s‖) atTop (𝓝 0) := by
  intro hTrunc
  have hh_intOn : IntegrableOn h (Icc 0 L) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hh
  have hTrunc_int : ∀ n, IntervalIntegrable (hTrunc n) volume 0 L := by
    intro n
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le]
    obtain ⟨g, hg_meas, hhg⟩ := hh_intOn.aestronglyMeasurable
    let gTrunc : ℝ → H := fun t ↦ if ‖g t‖ ≤ (n : ℝ) then g t else 0
    have hgTrunc_meas : StronglyMeasurable gTrunc :=
      StronglyMeasurable.ite
        (measurableSet_le (continuous_norm.comp_stronglyMeasurable hg_meas).measurable
          measurable_const) hg_meas stronglyMeasurable_const
    have hae_eq : hTrunc n =ᵐ[volume.restrict (Icc 0 L)] gTrunc := by
      filter_upwards [hhg] with t ht
      simp [hTrunc, gTrunc, ht]
    refine hh_intOn.norm.mono' ⟨gTrunc, hgTrunc_meas, hae_eq⟩ ?_
    refine Eventually.of_forall fun t ↦ ?_
    dsimp only [hTrunc]; split_ifs <;> simp
  have hTrunc_bound : ∀ n t, ‖hTrunc n t‖ ≤ (n : ℝ) := by
    intro n t; dsimp only [hTrunc]; split_ifs with hle
    · exact hle
    · simp
  have hTrunc_pt : ∀ t, Tendsto (fun n ↦ hTrunc n t) atTop (𝓝 (h t)) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_ge ‖h t‖
    have hev : ∀ᶠ n in atTop, hTrunc n t = h t := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : ‖h t‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
      simp [hTrunc, hle]
    exact tendsto_const_nhds.congr' (hev.mono fun _ eq ↦ eq.symm)
  have hTrunc_l1 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..L, ‖hTrunc n s - h s‖) atTop (𝓝 0) := by
    have hcongr : (fun n ↦ ∫ s in (0 : ℝ)..L, ‖hTrunc n s - h s‖) =
        fun n ↦ ∫ s in Ioc 0 L, ‖hTrunc n s - h s‖ :=
      funext fun n ↦ intervalIntegral.integral_of_le hL.le
    rw [hcongr]
    have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc 0 L)) (F := fun n s ↦ ‖hTrunc n s - h s‖)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun s ↦ ‖h s‖)
      (Eventually.of_forall fun n ↦ ((hTrunc_int n).sub hh).norm.1.aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        dsimp only [hTrunc]; split_ifs <;> simp)
      hh.norm.1
      (Eventually.of_forall fun s ↦ by
        simpa only [sub_self, norm_zero] using ((hTrunc_pt s).sub_const (h s)).norm)
    simpa only [integral_zero] using hlim
  exact ⟨hTrunc_int, hTrunc_bound, hTrunc_pt, hTrunc_l1⟩

end Helpers

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence for normalized $L^1$-perturbed sweeping processes (Edmond–Thibault)**:
in an arbitrary real Hilbert space `H` (without finite-dimensionality or separability
assumptions), if `0 < L`, `C` is a normalized `1`-Lipschitz moving uniformly `ρ`-prox-regular
set on `[0, L]` (`0 < ρ ≤ ∞`), `h` is interval integrable on `0..L` (without any $L^\infty$
bound), and `x₀ ∈ C 0`, then there exists a Bochner absolutely continuous solution `x` of
`ODE.IsSweepingSolOn C h 0 L x` with `x 0 = x₀`. -/
theorem exists_sweepingSolOn_normalized
    {C : ℝ → Set H} {ρ : ℝ≥0∞} {L : ℝ} (hL : 0 < L)
    (hC : IsSweepingMovingSet C (fun t ↦ t) ρ 0 L)
    {h : ℝ → H} (hh : IntervalIntegrable h volume 0 L)
    {x₀ : H} (hx₀ : x₀ ∈ C 0) :
    ∃ x : ℝ → H, IsSweepingSolOn C h 0 L x ∧ x 0 = x₀ := by
  let hTrunc : ℕ → ℝ → H := fun n t ↦ if ‖h t‖ ≤ (n : ℝ) then h t else 0
  obtain ⟨hTrunc_int, hTrunc_bound, hTrunc_pt, hTrunc_l1⟩ :=
    exists_truncSeq_tendsto_integral_norm_sub hL hh
  have hex_n (n : ℕ) : ∃ xn : ℝ → H, IsSweepingSolOn C (hTrunc n) 0 L xn ∧ xn 0 = x₀ :=
    exists_sweepingSolOn_normalized_of_ae_norm_le hL (Nat.cast_nonneg n) hC (hTrunc_int n)
      (Eventually.of_forall (hTrunc_bound n)) hx₀
  choose xSeq hxSol hxInit using hex_n
  have hTrunc_le_h (n : ℕ) (t : ℝ) : ‖hTrunc n t‖ ≤ ‖h t‖ := by
    dsimp only [hTrunc]; split_ifs <;> simp
  have hx_vel_bound (n : ℕ) :
      ∀ᵐ t ∂volume.restrict (Icc 0 L),
        ‖deriv (xSeq n) t - hTrunc n t‖ ≤ ‖h t‖ + 1 ∧
        ‖deriv (xSeq n) t‖ ≤ 2 * ‖h t‖ + 1 := by
    filter_upwards [(hxSol n).ae_norm_deriv_sub_le hC] with t ht
    have hid : |deriv (fun s : ℝ ↦ s) t| = 1 := by simp
    rw [hid] at ht
    have h1 : ‖deriv (xSeq n) t - hTrunc n t‖ ≤ ‖h t‖ + 1 := by linarith [hTrunc_le_h n t]
    have h2 : ‖deriv (xSeq n) t‖ ≤ 2 * ‖h t‖ + 1 := by
      calc ‖deriv (xSeq n) t‖ = ‖(deriv (xSeq n) t - hTrunc n t) + hTrunc n t‖ := by
            congr 1; abel
        _ ≤ ‖deriv (xSeq n) t - hTrunc n t‖ + ‖hTrunc n t‖ := norm_add_le _ _
        _ ≤ (‖h t‖ + 1) + ‖h t‖ := add_le_add h1 (hTrunc_le_h n t)
        _ = 2 * ‖h t‖ + 1 := by ring
    exact ⟨h1, h2⟩
  -- Uniform Cauchy convergence of `xSeq` on `Icc 0 L`
  have hcauchy_unif : UniformCauchySeqOn xSeq atTop (Icc 0 L) := by
    let ν : ℝ → ℝ := fun t ↦ ‖h t‖ + 1
    let γ : ℝ → ℝ := fun t ↦ 2 * (ρ⁻¹).toReal * ν t
    have hγ_int : IntervalIntegrable γ volume 0 L :=
      (hh.norm.add (intervalIntegrable_const (c := (1 : ℝ)))).const_mul (2 * (ρ⁻¹).toReal)
    have hγ_half_int : IntervalIntegrable (fun τ ↦ (ρ⁻¹).toReal * ν τ) volume 0 L :=
      (hh.norm.add (intervalIntegrable_const (c := (1 : ℝ)))).const_mul (ρ⁻¹).toReal
    have hγ_nn : ∀ t : ℝ, 0 ≤ γ t := fun t ↦ by
      dsimp [γ, ν]; have := ENNReal.toReal_nonneg (a := ρ⁻¹); positivity
    let G : ℝ := Real.exp (∫ τ in (0 : ℝ)..L, γ τ)
    have hG_pos : 0 < G := Real.exp_pos _
    have hdiff_bound (n m : ℕ) :
        ∀ t ∈ Icc 0 L,
          ‖xSeq n t - xSeq m t‖ ≤ G * ∫ s in (0 : ℝ)..L, ‖hTrunc n s - hTrunc m s‖ := by
      intro t ht
      have hzero_img : (fun s ↦ (· + (0 : H)) '' C s) = C := by ext s y; simp
      have hxn' : IsSweepingSolOn (fun s ↦ (· + (0 : H)) '' C s) (hTrunc n) 0 L (xSeq n) := by
        simpa only [hzero_img] using hxSol n
      have hxm' : IsSweepingSolOn (fun s ↦ (· + (0 : H)) '' C s) (hTrunc m) 0 L (xSeq m) := by
        simpa only [hzero_img] using hxSol m
      have hsq_deriv := hxn'.ae_deriv_half_norm_sq_sub_le_of_translate hC hxm'
        ((hx_vel_bound n).mono fun _ h ↦ h.1) ((hx_vel_bound m).mono fun _ h ↦ h.1)
      have hhalf_sq :
          ∀ᵐ s ∂volume.restrict (Icc 0 L),
            (1 / 2 : ℝ) * deriv (fun u ↦ ‖xSeq n u - xSeq m u‖ ^ 2) s ≤
              ((ρ⁻¹).toReal * ν s) * ‖xSeq n s - xSeq m s‖ ^ 2 +
                ‖hTrunc n s - hTrunc m s‖ * ‖xSeq n s - xSeq m s‖ := by
        filter_upwards [hsq_deriv] with s hs
        simp only [sub_self, norm_zero, mul_zero, add_zero] at hs
        have hderiv_eq :
            (1 / 2 : ℝ) * deriv (fun u ↦ ‖xSeq n u - xSeq m u‖ ^ 2) s =
              deriv (fun u ↦ (1 / 2 : ℝ) * ‖xSeq n u - xSeq m u‖ ^ 2) s := by
          rw [deriv_const_mul_field]
        rw [hderiv_eq]
        have hcs : ⟪xSeq n s - xSeq m s, hTrunc n s - hTrunc m s⟫_ℝ ≤
            ‖hTrunc n s - hTrunc m s‖ * ‖xSeq n s - xSeq m s‖ := by
          rw [mul_comm]; exact real_inner_le_norm _ _
        linarith
      have hnorm_deriv := ae_deriv_norm_sub_le_of_half_norm_sq_deriv_le hL.le
        (hxSol n).ac (hxSol m).ac (Eventually.of_forall fun _ ↦ norm_nonneg _) hhalf_sq
      have hgron := gronwall_ac_le hL.le
        (isAbsolutelyContinuousOn_norm_sub_hilbert hL.le (hxSol n).ac (hxSol m).ac)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp
          ((hTrunc_int n).sub (hTrunc_int m)).norm)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hγ_half_int)
        (hnorm_deriv.mono fun s hs ↦ by linarith) t ht
      rw [hxInit n, hxInit m, sub_self, norm_zero, zero_mul, zero_add] at hgron
      have hint_sub_int : IntervalIntegrable (fun s ↦ ‖hTrunc n s - hTrunc m s‖) volume 0 L :=
        ((hTrunc_int n).sub (hTrunc_int m)).norm
      have hsub_t : uIcc 0 t ⊆ uIcc 0 L := by
        rw [uIcc_of_le ht.1, uIcc_of_le hL.le]; exact Icc_subset_Icc_right ht.2
      have hcont_exp : ContinuousOn
          (fun s ↦ Real.exp (∫ τ in s..t, (ρ⁻¹).toReal * ν τ)) (uIcc 0 t) := by
        have hprim : ContinuousOn (fun s ↦ ∫ τ in t..s, (ρ⁻¹).toReal * ν τ) (uIcc 0 t) :=
          intervalIntegral.continuousOn_primitive_interval' (hγ_half_int.mono_set hsub_t)
            right_mem_uIcc
        simp_rw [intervalIntegral.integral_symm t]
        exact Real.continuous_exp.comp_continuousOn hprim.neg
      have hexp_le :
          ∫ s in (0 : ℝ)..t, ‖hTrunc n s - hTrunc m s‖ *
              Real.exp (∫ τ in s..t, (ρ⁻¹).toReal * ν τ) ≤
            G * ∫ s in (0 : ℝ)..L, ‖hTrunc n s - hTrunc m s‖ := by
        have h1 :
            ∫ s in (0 : ℝ)..t, ‖hTrunc n s - hTrunc m s‖ *
                Real.exp (∫ τ in s..t, (ρ⁻¹).toReal * ν τ) ≤
              ∫ s in (0 : ℝ)..t, ‖hTrunc n s - hTrunc m s‖ * G := by
          refine intervalIntegral.integral_mono_on ht.1
            ((hint_sub_int.mono_set hsub_t).mul_continuousOn hcont_exp)
            ((hint_sub_int.mono_set hsub_t).mul_const G) fun s hs ↦ ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have hsub_st : uIcc s t ⊆ uIcc 0 L := by
            rw [uIcc_of_le hs.2, uIcc_of_le hL.le]; exact Icc_subset_Icc hs.1 ht.2
          calc ∫ τ in s..t, (ρ⁻¹).toReal * ν τ
              ≤ ∫ τ in s..t, γ τ :=
                intervalIntegral.integral_mono_on hs.2 (hγ_half_int.mono_set hsub_st)
                  (hγ_int.mono_set hsub_st) fun τ _ ↦ by
                    dsimp [γ]; have := ENNReal.toReal_nonneg (a := ρ⁻¹)
                    have : 0 ≤ ν τ := by dsimp [ν]; positivity
                    nlinarith
            _ ≤ ∫ τ in (0 : ℝ)..L, γ τ :=
                intervalIntegral.integral_mono_interval hs.1 hs.2 ht.2
                  (Eventually.of_forall hγ_nn) hγ_int
        have h2 :
            ∫ s in (0 : ℝ)..t, ‖hTrunc n s - hTrunc m s‖ ≤
              ∫ s in (0 : ℝ)..L, ‖hTrunc n s - hTrunc m s‖ :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_sub_int
        rw [intervalIntegral.integral_mul_const, mul_comm _ G] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hG_pos.le)
      exact hgron.trans hexp_le
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hTrunc_l1) (ε / (2 * G)) (by positivity)
    refine ⟨N, fun n hn m hm t ht ↦ ?_⟩
    have hn_lt : ∫ s in (0 : ℝ)..L, ‖hTrunc n s - h s‖ < ε / (2 * G) := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ norm_nonneg _)] at h1
      exact h1
    have hm_lt : ∫ s in (0 : ℝ)..L, ‖hTrunc m s - h s‖ < ε / (2 * G) := by
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ norm_nonneg _)] at h1
      exact h1
    have htri :
        ∫ s in (0 : ℝ)..L, ‖hTrunc n s - hTrunc m s‖ ≤
          (∫ s in (0 : ℝ)..L, ‖hTrunc n s - h s‖) +
            ∫ s in (0 : ℝ)..L, ‖hTrunc m s - h s‖ := by
      have hmono := intervalIntegral.integral_mono hL.le
        ((hTrunc_int n).sub (hTrunc_int m)).norm
        (((hTrunc_int n).sub hh).norm.add ((hTrunc_int m).sub hh).norm)
        fun s ↦ (norm_sub_le_norm_sub_add_norm_sub _ (h s) _).trans_eq (by
          rw [norm_sub_rev (h s)])
      rw [intervalIntegral.integral_add ((hTrunc_int n).sub hh).norm
        ((hTrunc_int m).sub hh).norm] at hmono
      exact hmono
    rw [dist_eq_norm]
    calc ‖xSeq n t - xSeq m t‖
        ≤ G * ∫ s in (0 : ℝ)..L, ‖hTrunc n s - hTrunc m s‖ := hdiff_bound n m t ht
      _ ≤ G * ((∫ s in (0 : ℝ)..L, ‖hTrunc n s - h s‖) +
            ∫ s in (0 : ℝ)..L, ‖hTrunc m s - h s‖) :=
          mul_le_mul_of_nonneg_left htri hG_pos.le
      _ < G * (ε / (2 * G) + ε / (2 * G)) :=
          mul_lt_mul_of_pos_left (add_lt_add hn_lt hm_lt) hG_pos
      _ = ε := by field_simp [hG_pos.ne']; ring
  -- Pointwise and uniform limit curve `x`
  choose x_pt hx_pt using fun t (ht : t ∈ Icc 0 L) ↦
    cauchySeq_tendsto_of_complete (hcauchy_unif.cauchySeq ht)
  let x : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 L then x_pt t ht else 0
  have hx_tendsto : TendstoUniformlyOn xSeq x atTop (Icc 0 L) :=
    hcauchy_unif.tendstoUniformlyOn_of_tendsto fun t ht ↦ by
      simpa only [x, dite_eq_left ht] using hx_pt t ht
  have hx0 : x 0 = x₀ := by
    have hlim := hx_tendsto.tendsto_at ⟨le_rfl, hL.le⟩
    have hconst : (fun n ↦ xSeq n 0) = fun _ ↦ x₀ := funext hxInit
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hx_mem : ∀ t ∈ Icc 0 L, x t ∈ C t := fun t ht ↦
    (hC.isClosed ht).mem_of_tendsto (hx_tendsto.tendsto_at ht)
      (Eventually.of_forall fun n ↦ (hxSol n).mem hC hL t ht)
  -- Arc-length clock reparametrization `ψ` and its inverse `φ`
  let w : ℝ → ℝ := fun s ↦ 2 * ‖h s‖ + 1
  obtain ⟨hL'_pos, hψ_ac, hψ_aci, hψ_mono, hψ_deriv_pos,
      φ, hφ_ac, hφ_aci, hφ_mono, hφ_map, hφ0, hφL', hφψ, hψφ,
      hφ_deriv_pos, hφ_recip, hψ_recip⟩ :=
    exists_ac_clock_inverse hL ((hh.norm.const_mul 2).add (intervalIntegrable_const (c := (1 : ℝ))))
      (fun s ↦ show 1 ≤ 2 * ‖h s‖ + 1 by linarith [norm_nonneg (h s)])
  let ψ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w s
  let L' : ℝ := ψ L
  let ySeq : ℕ → ℝ → H := fun n ↦ xSeq n ∘ φ
  let y : ℝ → H := x ∘ φ
  have hy_tendsto : TendstoUniformlyOn ySeq y atTop (Icc 0 L') := by
    rw [Metric.tendstoUniformlyOn_iff] at hx_tendsto ⊢
    intro ε hε
    filter_upwards [hx_tendsto ε hε] with n hn τ hτ
    exact hn (φ τ) (hφ_map hτ)
  have hySeq_ac (n : ℕ) : IsAbsolutelyContinuousOn (ySeq n) 0 L' := by
    have hcomp : IsAbsolutelyContinuousOn (xSeq n) (φ 0) (φ L') := by
      rw [hφ0, hφL']; exact (hxSol n).ac
    exact isAbsolutelyContinuousOn_comp_monotoneOn hL'_pos.le hφ_aci hφ_mono hcomp
  have hySeq_spec (n : ℕ) :
      ∀ᵐ τ ∂volume.restrict (Icc 0 L'),
        ‖deriv (ySeq n) τ‖ ≤ 1 ∧
        deriv φ τ • hTrunc n (φ τ) - deriv (ySeq n) τ ∈
          PaperLib.Optimization.proximalNormalCone (C (φ τ)) (ySeq n τ) ∧
        ‖deriv φ τ • hTrunc n (φ τ) - deriv (ySeq n) τ‖ ≤ 1 := by
    have hx_comp : IsAbsolutelyContinuousOn (xSeq n) (φ 0) (φ L') := by
      rw [hφ0, hφL']; exact (hxSol n).ac
    have hae_chain := ae_deriv_comp_of_ae_deriv_pos_monotoneOn hL'_pos.le hφ_aci hφ_mono
      hφ_deriv_pos hx_comp
    have hae_vel := ae_comp_of_ae_deriv_pos_monotoneOn hL'_pos.le hφ_aci hφ_mono hφ_deriv_pos
      (by rw [hφ0, hφL']; exact hx_vel_bound n)
    have hae_cone := ae_comp_of_ae_deriv_pos_monotoneOn hL'_pos.le hφ_aci hφ_mono hφ_deriv_pos
      (by rw [hφ0, hφL']; exact (hxSol n).ae_mem_proximalNormalCone)
    filter_upwards [hae_chain, hae_vel, hae_cone, hφ_deriv_pos, hφ_recip]
      with τ hch ⟨_, hbd2⟩ hcone hφpos hrec
    have hsmul_cone :
        deriv φ τ • hTrunc n (φ τ) - deriv (ySeq n) τ ∈
          PaperLib.Optimization.proximalNormalCone (C (φ τ)) (ySeq n τ) := by
      rw [hch, ← smul_sub]
      exact PaperLib.Optimization.smul_mem_proximalNormalCone hφpos.le hcone
    have hnorm_y : ‖deriv (ySeq n) τ‖ ≤ 1 := by
      rw [hch, norm_smul, Real.norm_of_nonneg hφpos.le]
      calc deriv φ τ * ‖deriv (xSeq n) (φ τ)‖
          ≤ deriv φ τ * w (φ τ) := mul_le_mul_of_nonneg_left hbd2 hφpos.le
        _ = 1 := hrec
    have hnorm_z : ‖deriv φ τ • hTrunc n (φ τ) - deriv (ySeq n) τ‖ ≤ 1 := by
      rw [hch, ← smul_sub, norm_smul, Real.norm_of_nonneg hφpos.le]
      have hle_w : ‖hTrunc n (φ τ) - deriv (xSeq n) (φ τ)‖ ≤ w (φ τ) := by
        rw [norm_sub_rev]
        dsimp [w]; linarith [norm_nonneg (h (φ τ))]
      calc deriv φ τ * ‖hTrunc n (φ τ) - deriv (xSeq n) (φ τ)‖
          ≤ deriv φ τ * w (φ τ) := mul_le_mul_of_nonneg_left hle_w hφpos.le
        _ = 1 := hrec
    exact ⟨hnorm_y, hsmul_cone, hnorm_z⟩
  -- Weak-`L²` compactness and Mazur extraction for `deriv (ySeq n)` on `[0, L']`
  let μ' : Measure ℝ := volume.restrict (Ioc 0 L')
  let vSeq : ℕ → ℝ → H := fun n ↦ deriv (ySeq n)
  have hv_meas (n : ℕ) : AEStronglyMeasurable (vSeq n) μ' :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL'_pos.le).mp
      (isAbsolutelyContinuousOn_deriv_of_complete' hL'_pos.le (hySeq_ac n)).1).aestronglyMeasurable
  have hv_bound (n : ℕ) : ∀ᵐ τ ∂μ', ‖vSeq n τ‖ ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      ((hySeq_spec n).mono fun _ h ↦ h.1)
  obtain ⟨v₀, hv₀_meas, hv₀_bound, α, hα_mono, ⟨_, _, hweak_α⟩, hweakStar⟩ :=
    TauCeti.exists_subseq_intervalIntegral_weakStar_of_ae_norm_le hL'_pos.le hv_meas hv_bound
  have hv₀_mem : MemLp v₀ 2 μ' := MemLp.of_bound hv₀_meas 1 hv₀_bound
  have hv₀_int : IntervalIntegrable v₀ volume 0 L' :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL'_pos.le).mpr (hv₀_mem.integrable one_le_two)
  have hy_rep : ∀ τ ∈ Icc 0 L', y τ = y 0 + ∫ s in (0 : ℝ)..τ, v₀ s := by
    intro τ hτ
    have hsub_uIcc : uIcc 0 τ ⊆ uIcc 0 L' := by
      rw [uIcc_of_le hτ.1, uIcc_of_le hL'_pos.le]; exact Icc_subset_Icc_right hτ.2
    have hid_inner (u : ℝ → H) (hu : IntervalIntegrable u volume 0 L') (e : H) :
        ∫ s in (0 : ℝ)..L', ⟪u s, (Ioc 0 τ).indicator (fun _ : ℝ ↦ e) s⟫_ℝ =
          ⟪∫ s in (0 : ℝ)..τ, u s, e⟫_ℝ := by
      have hind : (fun s ↦ ⟪u s, (Ioc 0 τ).indicator (fun _ : ℝ ↦ e) s⟫_ℝ) =
          (Ioc 0 τ).indicator (fun s ↦ ⟪u s, e⟫_ℝ) := by
        ext s; by_cases hs : s ∈ Ioc 0 τ <;> simp [hs]
      rw [intervalIntegral.integral_of_le hL'_pos.le, hind, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right hτ.2), ← intervalIntegral.integral_of_le hτ.1]
      have hcomm := (innerSL ℝ e).intervalIntegral_comp_comm (hu.mono_set hsub_uIcc)
      simpa only [innerSL_apply_apply, real_inner_comm] using hcomm
    have hvec_eq : ∫ s in (0 : ℝ)..τ, v₀ s = y τ - y 0 := by
      refine ext_inner_right ℝ fun e ↦ ?_
      let χ : ℝ → H := (Ioc 0 τ).indicator (fun _ ↦ e)
      have hχ_mem : MemLp χ 2 μ' := by
        refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc)
          ‖e‖ (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioc 0 τ <;> simp [χ, hs]
      have hχ_int : IntervalIntegrable χ volume 0 L' :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hL'_pos.le).mpr
          (hχ_mem.integrable one_le_two)
      have hlim1 : Tendsto (fun m ↦ ⟪∫ s in (0 : ℝ)..τ, vSeq (α m) s, e⟫_ℝ) atTop
          (𝓝 ⟪∫ s in (0 : ℝ)..τ, v₀ s, e⟫_ℝ) := by
        have hws : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..L', ⟪vSeq (α k) s, χ s⟫_ℝ) atTop
            (𝓝 (∫ s in (0 : ℝ)..L', ⟪v₀ s, χ s⟫_ℝ)) := hweakStar χ hχ_int
        simpa only [χ, hid_inner (vSeq _)
          (isAbsolutelyContinuousOn_deriv_of_complete' hL'_pos.le (hySeq_ac _)).1 e,
          hid_inner v₀ hv₀_int e] using hws
      have hlim2 : Tendsto (fun m ↦ ⟪∫ s in (0 : ℝ)..τ, vSeq (α m) s, e⟫_ℝ) atTop
          (𝓝 ⟪y τ - y 0, e⟫_ℝ) := by
        have hcurve_lim : Tendsto (fun m ↦ ySeq (α m) τ - y 0) atTop (𝓝 (y τ - y 0)) :=
          ((hy_tendsto.tendsto_at hτ).comp hα_mono.tendsto_atTop).sub tendsto_const_nhds
        have hint_eq : ∀ m, ∫ s in (0 : ℝ)..τ, vSeq (α m) s = ySeq (α m) τ - y 0 := fun m ↦ by
          have hrep_m := (isAbsolutelyContinuousOn_deriv_of_complete' hL'_pos.le
            (hySeq_ac (α m))).2 τ hτ
          have hy0_m : ySeq (α m) 0 = y 0 := by
            dsimp only [ySeq, y, Function.comp_apply]; rw [hφ0, hxInit (α m), hx0]
          rw [hrep_m, hy0_m, add_sub_cancel_left]
        simp_rw [hint_eq]
        exact ((continuous_id.inner (𝕜 := ℝ) continuous_const).continuousAt.tendsto).comp
          hcurve_lim
      exact tendsto_nhds_unique hlim1 hlim2
    rw [hvec_eq, add_sub_cancel]
  have hy_ac : IsAbsolutelyContinuousOn y 0 L' := ⟨v₀, hv₀_int, hy_rep⟩
  have hy_deriv : ∀ᵐ τ ∂volume.restrict (Icc 0 L'), deriv y τ = v₀ τ :=
    (IsAbsolutelyContinuousOn.ae_hasDerivAt hL'_pos.le hv₀_int hy_rep).mono fun _ h ↦ h.deriv
  have hv_mem_sub (m : ℕ) : MemLp (vSeq (α m)) 2 μ' :=
    MemLp.of_bound (hv_meas (α m)) 1 (hv_bound (α m))
  obtain ⟨s, c, hsc, hsum, hv_mazur⟩ :=
    exists_seq_convexCombo_tendsto_ae_of_tendsto_toWeakSpace hv_mem_sub hv₀_mem hweak_α
  -- Pass to the limit in the proximal normal cone on `[0, L']`
  have hae_cone_y :
      ∀ᵐ τ ∂volume.restrict (Icc 0 L'),
        deriv φ τ • h (φ τ) - deriv y τ ∈
          PaperLib.Optimization.proximalNormalCone (C (φ τ)) (y τ) := by
    have hμ'_eq : μ' = volume.restrict (Icc 0 L') := Measure.restrict_congr_set Ioc_ae_eq_Icc
    have hae_all_m : ∀ᵐ τ ∂volume.restrict (Icc 0 L'), ∀ m : ℕ,
        deriv φ τ • hTrunc (α m) (φ τ) - deriv (ySeq (α m)) τ ∈
          PaperLib.Optimization.proximalNormalCone (C (φ τ)) (ySeq (α m) τ) ∧
        ‖deriv φ τ • hTrunc (α m) (φ τ) - deriv (ySeq (α m)) τ‖ ≤ 1 :=
      ae_all_iff.mpr fun m ↦ (hySeq_spec (α m)).mono fun _ hm ↦ ⟨hm.2.1, hm.2.2⟩
    rw [← hμ'_eq] at hy_deriv hae_all_m
    rw [← hμ'_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hy_deriv, hv_mazur, hae_all_m]
      with τ hτ_ioc hdy hv_lim hdisc
    have hτ : τ ∈ Icc 0 L' := Ioc_subset_Icc_self hτ_ioc
    rw [PaperLib.Optimization.mem_proximalNormalCone_iff]
    let σ₀ : ℝ := (ρ⁻¹).toReal / 2
    refine ⟨hx_mem (φ τ) (hφ_map hτ), σ₀,
      by dsimp [σ₀]; have := ENNReal.toReal_nonneg (a := ρ⁻¹); positivity, fun z hz ↦ ?_⟩
    have hyk_lim : Tendsto (fun m ↦ ySeq (α m) τ) atTop (𝓝 (y τ)) :=
      (hy_tendsto.tendsto_at hτ).comp hα_mono.tendsto_atTop
    let ζ : ℕ → H := fun m ↦ deriv φ τ • hTrunc (α m) (φ τ) - deriv (ySeq (α m)) τ
    let α_err : ℕ → ℝ := fun m ↦ σ₀ * ‖z - ySeq (α m) τ‖ ^ 2 + ‖ySeq (α m) τ - y τ‖
    have hα_lim : Tendsto α_err atTop (𝓝 (σ₀ * ‖z - y τ‖ ^ 2)) := by
      have hdiff_lim : Tendsto (fun m ↦ z - ySeq (α m) τ) atTop (𝓝 (z - y τ)) :=
        tendsto_const_nhds.sub hyk_lim
      have hsq : Tendsto (fun m ↦ σ₀ * ‖z - ySeq (α m) τ‖ ^ 2) atTop
          (𝓝 (σ₀ * ‖z - y τ‖ ^ 2)) :=
        (hdiff_lim.norm.pow 2).const_mul σ₀
      have herr := tendsto_iff_norm_sub_tendsto_zero.mp hyk_lim
      simpa only [add_zero] using hsq.add herr
    have hζ_le (m : ℕ) : ⟪ζ m, z - y τ⟫_ℝ ≤ α_err m := by
      obtain ⟨hζ_cone, hζ_norm⟩ := hdisc m
      have hprox := (hC.isUniformlyProxRegular (hφ_map hτ)).inner_le
        (PaperLib.Optimization.mem_proximalNormalCone_iff.mp hζ_cone).1 hζ_cone hz
      have hprox' : ⟪ζ m, z - ySeq (α m) τ⟫_ℝ ≤ σ₀ * ‖z - ySeq (α m) τ‖ ^ 2 := by
        refine hprox.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        dsimp [σ₀]; have := ENNReal.toReal_nonneg (a := ρ⁻¹); nlinarith
      have hsplit : ⟪ζ m, z - y τ⟫_ℝ =
          ⟪ζ m, z - ySeq (α m) τ⟫_ℝ + ⟪ζ m, ySeq (α m) τ - y τ⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have herr : ⟪ζ m, ySeq (α m) τ - y τ⟫_ℝ ≤ ‖ySeq (α m) τ - y τ‖ :=
        (real_inner_le_norm _ _).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hζ_norm (norm_nonneg _))
      rw [hsplit]; dsimp [α_err]; linarith
    have hcombo_le (K : ℕ) :
        ⟪∑ m ∈ s K, c K m • ζ m, z - y τ⟫_ℝ ≤ ∑ m ∈ s K, c K m * α_err m := by
      rw [sum_inner]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hζ_le m) (hsc K m hm).2
    have hforc_lim :
        Tendsto (fun m ↦ deriv φ τ • hTrunc (α m) (φ τ)) atTop (𝓝 (deriv φ τ • h (φ τ))) :=
      tendsto_const_nhds.smul ((hTrunc_pt (φ τ)).comp hα_mono.tendsto_atTop)
    have hζ_combo_lim :
        Tendsto (fun K ↦ ∑ m ∈ s K, c K m • ζ m) atTop
          (𝓝 (deriv φ τ • h (φ τ) - deriv y τ)) := by
      have heq : (fun K ↦ ∑ m ∈ s K, c K m • ζ m) =
          fun K ↦ (∑ m ∈ s K, c K m • (deriv φ τ • hTrunc (α m) (φ τ))) -
            ∑ m ∈ s K, c K m • vSeq (α m) τ := by
        ext K; dsimp only [ζ, vSeq]; simp_rw [smul_sub]; rw [Finset.sum_sub_distrib]
      rw [heq, hdy]
      exact (tendsto_convexCombo_of_tendsto' hforc_lim hsc hsum).sub hv_lim
    have hlhs_lim :
        Tendsto (fun K ↦ ⟪∑ m ∈ s K, c K m • ζ m, z - y τ⟫_ℝ) atTop
          (𝓝 ⟪deriv φ τ • h (φ τ) - deriv y τ, z - y τ⟫_ℝ) :=
      ((continuous_id.inner (𝕜 := ℝ) continuous_const).continuousAt.tendsto).comp hζ_combo_lim
    have hrhs_lim : Tendsto (fun K ↦ ∑ m ∈ s K, c K m * α_err m) atTop
        (𝓝 (σ₀ * ‖z - y τ‖ ^ 2)) :=
      tendsto_convexCombo_real_of_tendsto' hα_lim hsc hsum
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hcombo_le)
  -- Pull back from `y` on `[0, L']` to `x` on `[0, L]` along `ψ`
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hy_comp : IsAbsolutelyContinuousOn y (ψ 0) (ψ L) := by
    rw [hψ0]; exact hy_ac
  have hx_eqOn : EqOn (y ∘ ψ) x (Icc 0 L) := fun t ht ↦ by
    dsimp only [y, Function.comp_apply]; rw [hφψ t ht]
  have hx_ac : IsAbsolutelyContinuousOn x 0 L :=
    (isAbsolutelyContinuousOn_comp_monotoneOn hL.le hψ_aci hψ_mono hy_comp).congr hL.le hx_eqOn
  have hx_deriv_chain :
      ∀ᵐ t ∂volume.restrict (Icc 0 L), deriv x t = deriv ψ t • deriv y (ψ t) := by
    have hae_chain := ae_deriv_comp_of_ae_deriv_pos_monotoneOn hL.le hψ_aci hψ_mono
      hψ_deriv_pos hy_comp
    have hae_ioo : ∀ᵐ t ∂volume.restrict (Icc 0 L), t ∈ Ioo 0 L := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_ioo, hae_chain] with t ht hch
    have hd_congr : deriv (y ∘ ψ) t = deriv x t :=
      Filter.EventuallyEq.deriv_eq
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          hx_eqOn (Ioo_subset_Icc_self hs))
    rwa [hd_congr] at hch
  have hae_cone_x :
      ∀ᵐ t ∂volume.restrict (Icc 0 L),
        h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t) := by
    have hae_pull := ae_comp_of_ae_deriv_pos_monotoneOn hL.le hψ_aci hψ_mono hψ_deriv_pos
      (by rw [← hψ0] at hae_cone_y; exact hae_cone_y)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_pull, hx_deriv_chain,
      hψ_deriv_pos, hψ_recip] with t ht hcone hdx hψpos hrec
    rw [hφψ t ht, show y (ψ t) = x t from hx_eqOn ht] at hcone
    have hsmul := PaperLib.Optimization.smul_mem_proximalNormalCone hψpos.le hcone
    rw [smul_sub, smul_smul, hrec, one_smul, ← hdx] at hsmul
    exact hsmul
  exact ⟨x, ⟨hx_ac, hae_cone_x⟩, hx0⟩

/-- **Edmond–Thibault well-posedness theorem**: in an arbitrary real Hilbert space `H`
(without finite-dimensionality or separability assumptions), for any moving uniformly
`ρ`-prox-regular set `(C, v, ρ)` on `[T₀, T]` (`0 < ρ ≤ ∞`), any `IntervalIntegrable h volume T₀ T`,
and any initial point `x₀ ∈ C T₀`, there exists a unique Bochner absolutely continuous solution `x`
of `ODE.IsSweepingSolOn C h T₀ T x` with `x T₀ = x₀`, and it satisfies the universal velocity
bound `‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t|` almost everywhere on `Icc T₀ T`. -/
theorem existsUnique_sweepingSolOn_of_isUniformlyProxRegular
    {C : ℝ → Set H} {v : ℝ → ℝ} {ρ : ℝ≥0∞} {T₀ T : ℝ}
    (hC : IsSweepingMovingSet C v ρ T₀ T)
    {h : ℝ → H} (hh : IntervalIntegrable h volume T₀ T)
    {x₀ : H} (hx₀ : x₀ ∈ C T₀) :
    ∃ x : ℝ → H, IsSweepingSolOn C h T₀ T x ∧ x T₀ = x₀ ∧
      (∀ᵐ t ∂volume.restrict (Icc T₀ T), ‖deriv x t - h t‖ ≤ ‖h t‖ + |deriv v t|) ∧
      ∀ y : ℝ → H, IsSweepingSolOn C h T₀ T y → y T₀ = x₀ → EqOn y x (Icc T₀ T) := by
  rcases hC.le.eq_or_lt with hEq | hT
  · subst hEq
    have hvol : volume.restrict (Icc T₀ T₀) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
    refine ⟨fun _ ↦ x₀, ⟨⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩, ?_⟩, rfl, ?_,
      fun y _ hy0 t ht ↦ ?_⟩
    · rw [hvol]; simp
    · rw [hvol]; simp
    · have ht0 : t = T₀ := le_antisymm ht.2 ht.1
      rw [ht0, hy0]
  · obtain ⟨hv_int, hv_rep⟩ := isAbsolutelyContinuousOn_deriv_of_complete' hT.le hC.ac
    let w : ℝ → ℝ := fun s ↦ 1 + ‖deriv v s‖
    obtain ⟨hL_pos, _, hψ_aci, hψ_mono, hψ_deriv_pos,
        φ, _, hφ_aci, hφ_mono, hφ_map, hφ0, hφL, hφψ, hψφ,
        _, _, hψ_recip⟩ :=
      exists_ac_clock_inverse hT ((intervalIntegrable_const (c := (1 : ℝ))).add hv_int.norm)
        (fun s ↦ show 1 ≤ 1 + ‖deriv v s‖ by linarith [norm_nonneg (deriv v s)])
    let ψ : ℝ → ℝ := fun t ↦ ∫ s in T₀..t, w s
    let L : ℝ := ψ T
    have hC_norm : IsSweepingMovingSet (C ∘ φ) (fun τ ↦ τ) ρ 0 L := by
      refine ⟨hL_pos.le, ⟨fun _ ↦ 1, intervalIntegrable_const, fun _ _ ↦ by simp⟩, hC.pos,
        fun τ hτ ↦ ⟨hC.nonempty (hφ_map hτ), hC.isUniformlyProxRegular (hφ_map hτ)⟩, ?_⟩
      intro σ hσ τ hτ y hy
      obtain ⟨z, hz_mem, hz_norm⟩ := hC.dist_le (hφ_map hσ) (hφ_map hτ) hy
      refine ⟨z, hz_mem, hz_norm.trans ?_⟩
      have hlip_v : ∀ a b : ℝ, a ∈ Icc 0 L → b ∈ Icc 0 L → a ≤ b →
          |v (φ b) - v (φ a)| ≤ b - a := by
        intro a b ha hb hab
        have hφab : φ a ≤ φ b := hφ_mono ha hb hab
        have hsub : uIcc (φ a) (φ b) ⊆ uIcc T₀ T := by
          rw [uIcc_of_le hφab, uIcc_of_le hT.le]
          exact Icc_subset_Icc (hφ_map ha).1 (hφ_map hb).2
        have hsub_a : uIcc T₀ (φ a) ⊆ uIcc T₀ T := by
          rw [uIcc_of_le (hφ_map ha).1, uIcc_of_le hT.le]
          exact Icc_subset_Icc_right (hφ_map ha).2
        have hsub_b : uIcc T₀ (φ b) ⊆ uIcc T₀ T := by
          rw [uIcc_of_le (hφ_map hb).1, uIcc_of_le hT.le]
          exact Icc_subset_Icc_right (hφ_map hb).2
        have hv_sub : |v (φ b) - v (φ a)| ≤ ∫ s in φ a..φ b, ‖deriv v s‖ := by
          rw [hv_rep (φ b) (hφ_map hb), hv_rep (φ a) (hφ_map ha), add_sub_add_left_eq_sub,
            intervalIntegral.integral_interval_sub_left (hv_int.mono_set hsub_b)
              (hv_int.mono_set hsub_a), ← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hφab
        have hw_mono := intervalIntegral.integral_mono_on hφab
          (hv_int.norm.mono_set hsub)
          (((intervalIntegrable_const (c := (1 : ℝ))).add hv_int.norm).mono_set hsub)
          fun s _ ↦ by dsimp [w]; linarith
        have hψ_diff : ∫ s in φ a..φ b, w s = ψ (φ b) - ψ (φ a) :=
          (intervalIntegral.integral_interval_sub_left
            (((intervalIntegrable_const (c := (1 : ℝ))).add hv_int.norm).mono_set hsub_b)
            (((intervalIntegrable_const (c := (1 : ℝ))).add hv_int.norm).mono_set hsub_a)).symm
        rw [hψ_diff] at hw_mono
        dsimp only [ψ, w] at hw_mono
        have hb_eq : ∫ s in T₀..φ b, 1 + ‖deriv v s‖ = b := hψφ b hb
        have ha_eq : ∫ s in T₀..φ a, 1 + ‖deriv v s‖ = a := hψφ a ha
        rw [hb_eq, ha_eq] at hw_mono
        exact hv_sub.trans hw_mono
      rcases le_total σ τ with hστ | hτσ
      · rw [abs_of_nonneg (sub_nonneg.mpr hστ)]; exact hlip_v σ τ hσ hτ hστ
      · rw [abs_sub_comm (v (φ τ)) (v (φ σ)), abs_of_nonpos (sub_nonpos.mpr hτσ), neg_sub]
        exact hlip_v τ σ hτ hσ hτσ
    let hTil : ℝ → H := fun τ ↦ deriv φ τ • h (φ τ)
    have hh_comp : IntervalIntegrable h volume (φ 0) (φ L) := by
      rw [hφ0, hφL]; exact hh
    have hhTil_int : IntervalIntegrable hTil volume 0 L :=
      hφ_aci.intervalIntegrable_deriv_smul_comp_of_monotoneOn hL_pos.le hφ_mono hh_comp
    have hx₀_til : x₀ ∈ (C ∘ φ) 0 := by
      dsimp only [Function.comp_apply]; rwa [hφ0]
    obtain ⟨xTil, hxTil_sol, hxTil0⟩ :=
      exists_sweepingSolOn_normalized hL_pos hC_norm hhTil_int hx₀_til
    let x : ℝ → H := xTil ∘ ψ
    have hψT₀ : ψ T₀ = 0 := by simp [ψ]
    have hxTil_ac_comp : IsAbsolutelyContinuousOn xTil (ψ T₀) (ψ T) := by
      rw [hψT₀]; exact hxTil_sol.ac
    have hx_ac : IsAbsolutelyContinuousOn x T₀ T :=
      isAbsolutelyContinuousOn_comp_monotoneOn hT.le hψ_aci hψ_mono hxTil_ac_comp
    have hx_deriv := ae_deriv_comp_of_ae_deriv_pos_monotoneOn hT.le hψ_aci hψ_mono hψ_deriv_pos
      hxTil_ac_comp
    have hae_cone_x :
        ∀ᵐ t ∂volume.restrict (Icc T₀ T),
          h t - deriv x t ∈ PaperLib.Optimization.proximalNormalCone (C t) (x t) := by
      have hae_pull := ae_comp_of_ae_deriv_pos_monotoneOn hT.le hψ_aci hψ_mono hψ_deriv_pos
        (by rw [← hψT₀] at hxTil_sol; exact hxTil_sol.ae_mem_proximalNormalCone)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_pull, hx_deriv,
        hψ_deriv_pos, hψ_recip] with t ht hcone hdx hψpos hrec
      dsimp only [hTil, Function.comp_apply] at hcone
      rw [hφψ t ht] at hcone
      have hsmul := PaperLib.Optimization.smul_mem_proximalNormalCone hψpos.le hcone
      rw [smul_sub, smul_smul, hrec, one_smul, ← hdx] at hsmul
      exact hsmul
    have hx_sol : IsSweepingSolOn C h T₀ T x := ⟨hx_ac, hae_cone_x⟩
    have hx0 : x T₀ = x₀ := by
      dsimp only [x, Function.comp_apply]; rw [hψT₀, hxTil0]
    exact ⟨x, hx_sol, hx0, hx_sol.ae_norm_deriv_sub_le hC,
      fun y hy hy0 ↦ hy.eqOn_of_eq hC hh hx_sol (hy0.trans hx0.symm)⟩

/-- **Concrete nonconvex well-posedness witness** on `EuclideanSpace ℝ (Fin 2)`: for `r > 0`,
`C₀ = (Metric.ball 0 r)ᶜ`, `z t = !₂[t, 0]`, `h t = !₂[0, 1]`, and `x₀ = !₂[r, 0] ∈ C₀`,
`ODE.existsUnique_sweepingSolOn_of_isUniformlyProxRegular` yields a unique Bochner absolutely
continuous sweeping solution `x` on `[0, 1]` with `x 0 = x₀`, remaining in `(· + z t) '' C₀` for
all `t ∈ [0, 1]`. -/
theorem existsUnique_sweepingSolOn_compl_ball_witness {r : ℝ} (hr : 0 < r) :
    let C₀ : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.ball 0 r)ᶜ
    let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    let C : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ (· + z t) '' C₀
    let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsSweepingSolOn C h 0 1 x ∧
      x 0 = x₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ C t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsSweepingSolOn C h 0 1 y → y 0 = x₀ → EqOn y x (Icc 0 1) := by
  intro C₀ z C h x₀
  have hC := sweepingMovingSet_compl_ball_translate_witness hr
  have hz0 : z 0 = 0 := by ext i; fin_cases i <;> simp [z]
  have hx₀_C₀ : x₀ ∈ C₀ := by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    have hsq : ‖x₀‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    nlinarith [norm_nonneg x₀]
  have hx₀ : x₀ ∈ C 0 := ⟨x₀, hx₀_C₀, by simp [hz0]⟩
  obtain ⟨x, hx_sol, hx0, _, hx_uniq⟩ :=
    existsUnique_sweepingSolOn_of_isUniformlyProxRegular hC intervalIntegrable_const hx₀
  exact ⟨x, hx_sol, hx0, hx_sol.mem hC zero_lt_one, hx_uniq⟩

end MainTheorems

end ODE
