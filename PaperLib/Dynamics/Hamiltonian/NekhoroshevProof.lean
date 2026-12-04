/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
import PaperLib.Dynamics.Hamiltonian.NekhoroshevDomain
import PaperLib.Dynamics.Hamiltonian.NekhoroshevFourier
import PaperLib.Dynamics.Hamiltonian.NekhoroshevGeometry
import PaperLib.Dynamics.Hamiltonian.NekhoroshevNormalForm
import PaperLib.Dynamics.Hamiltonian.NekhoroshevReductions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Final Assembly of Nekhoroshev Exponential Action Stability

This module completes the pure-proof under standard Lean axioms of
`Dynamics.nekhoroshev_exponential_stability` by
combining the $m$-step resonant normal form (`NekhoroshevNormalForm`) with steep geometric
trapping (`NekhoroshevGeometry`) and dimensional / symmetry reductions (`NekhoroshevReductions`).
-/

open Complex Filter Metric Set Topology
open scoped InnerProductSpace Real

namespace Dynamics

section FinalAssembly

variable {ι : Type*}

/-- Transverse action drift bound on any time segment where an integral curve stays in the
nonresonant set $G$: combines the $m$-step normal form with $M^\perp$-invariance of $Z_m$. -/
private lemma transverse_drift_of_normal_form [Fintype ι]
    {D S₀ G : Set (EuclideanSpace ℝ ι)} (hGS₀ : G ⊆ S₀)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    {ρ_h r₀ s₀ E₀ ε : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hr₀ : 0 < r₀) (hs₀ : 0 < s₀) (hr₀_h : r₀ ≤ ρ_h)
    (hthick_hD : Metric.thickening ρ_h S₀ ⊆ D)
    {h_C : (ι → ℂ) → ℂ}
    (hhC : DifferentiableOn ℂ h_C (actionThick S₀ ρ_h))
    (hhCstar : ∀ I ∈ actionThick S₀ ρ_h, h_C (star I) = star (h_C I))
    (hhC_real : ∀ I ∈ Metric.thickening ρ_h S₀, h_C (ofRealVecN I) = (h I : ℂ))
    {F_C : (ι → ℂ) × (ι → ℂ) → ℂ}
    (hFC_real : ∀ θ : EuclideanSpace ℝ ι, ∀ I ∈ D,
      F_C (ofRealPhase (θ, I)) = (f (θ, I) : ℂ))
    {M_sub : Submodule ℝ (EuclideanSpace ℝ ι)}
    (st : NFState G h_C F_C M_sub r₀ s₀ E₀ ε
      (r₀ / (4 * (m : ℝ))) (s₀ / (6 * (m : ℝ)))
      ((1 + 2 / (s₀ / (6 * (m : ℝ)))) ^ Fintype.card ι) m m)
    {T t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hγ_sol : ∀ u ∈ Set.Icc t₀ t₁,
      (γ u).2 ∈ G ∧
      HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
          (perturbedHamiltonian h f ε) (γ u)) u) :
    ∀ s ∈ Set.Icc t₀ t₁,
      ‖M_subᗮ.starProjection ((γ s).2 - (γ t₀).2)‖ ≤
        r₀ / 64 + T * (8 * (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) ^ m * E₀) / s₀) := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)
  let E_m : ℝ := (1 / 2 : ℝ) ^ m * E₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrm : r₀ - 2 * (m : ℝ) * (r₀ / (4 * (m : ℝ))) = r₀ / 2 := by
    field_simp [hm_pos.ne']; ring
  have hsm : s₀ - 3 * (m : ℝ) * (s₀ / (6 * (m : ℝ))) = s₀ / 2 := by
    field_simp [hm_pos.ne']; ring
  have hρm : r₀ / 3 + ((m - m : ℕ) : ℝ) * (r₀ / (4 * (m : ℝ)) / 32) = r₀ / 3 := by simp
  have hρ0 : r₀ / 3 + (m : ℝ) * (r₀ / (4 * (m : ℝ)) / 32) = r₀ / 3 + r₀ / 128 := by
    field_simp [hm_pos.ne']; ring
  have hm_disp : (m : ℝ) * (r₀ / (4 * (m : ℝ)) / 32) = r₀ / 128 := by
    field_simp [hm_pos.ne']; ring
  let W_m := complexDom G (r₀ / 2) (s₀ / 2)
  have hZm_d : DifferentiableOn ℂ st.Z W_m := by simpa [W_m, hrm, hsm] using st.hZ_d
  have hZm_s : IsRealSymmC st.Z W_m := by simpa [W_m, hrm, hsm] using st.hZ_s
  have hZm_inv : IsResonantInvar M_sub st.Z W_m := by simpa [W_m, hrm, hsm] using st.hZ_inv
  have hgm_d : DifferentiableOn ℂ st.g W_m := by simpa [W_m, hrm, hsm] using st.hg_d
  have hgm_s : IsRealSymmC st.g W_m := by simpa [W_m, hrm, hsm] using st.hg_s
  have hgm_bd : ∀ z ∈ W_m, ‖st.g z‖ ≤ E_m := by simpa [W_m, E_m, hrm, hsm] using st.hg_bd
  let H_m : (ι → ℂ) × (ι → ℂ) → ℂ := fun z ↦ h_C z.2 + st.Z z + st.g z
  let H_m_R : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ (H_m (ofRealPhase x)).re
  have hWm_act : actionThick G (r₀ / 2) ⊆ actionThick S₀ ρ_h :=
    actionThick_mono hGS₀ (by linarith)
  have hH0_d : DifferentiableOn ℂ (fun z : (ι → ℂ) × (ι → ℂ) ↦ h_C z.2) W_m :=
    (hhC.mono hWm_act).comp (differentiableOn_snd (s := W_m)) (fun _ hz ↦ hz.2)
  have hHm_d : DifferentiableOn ℂ H_m W_m := (hH0_d.add hZm_d).add hgm_d
  have hHm_s : IsRealSymmC H_m W_m := fun z hz ↦ by
    simp only [H_m, star_add, Prod.snd_star, hhCstar z.2 (hWm_act hz.2), hZm_s z hz, hgm_s z hz]
  have hH0_eq : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      x.2 ∈ Metric.thickening ρ_h S₀ →
      (h_C (ofRealVecN x.2) + (ε : ℂ) * F_C (ofRealPhase x)).re =
        perturbedHamiltonian h f ε x := fun x hx ↦ by
    rw [hhC_real x.2 hx, hFC_real x.1 x.2 (hthick_hD hx)]
    simp [perturbedHamiltonian_def]
  let γ_tilde : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun u ↦ st.ψ (γ u)
  have hγ_th4 : ∀ u ∈ Set.Icc t₀ t₁,
      (γ u).2 ∈ Metric.thickening (r₀ / 4) G := fun u hu ↦
    Metric.self_subset_thickening (by positivity) G (hγ_sol u hu).1
  have hγt_th3 : ∀ u ∈ Set.Icc t₀ t₁,
      (γ_tilde u).2 ∈ Metric.thickening (r₀ / 3) G := fun u hu ↦ by
    have hdisp : ‖(γ_tilde u).2 - (γ u).2‖ ≤ r₀ / 128 := by
      simpa [γ_tilde, hm_disp] using st.hψ_disp (γ u) (hγ_th4 u hu)
    rw [Metric.mem_thickening_iff]
    exact ⟨(γ u).2, (hγ_sol u hu).1, by rw [dist_eq_norm]; linarith⟩
  have hγt_deriv : ∀ u ∈ Set.Icc t₀ t₁,
      HasDerivAt γ_tilde (ω.hamiltonianVectorField H_m_R (γ_tilde u)) u := by
    intro u hu
    have hUψ_open : IsOpen {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
        x.2 ∈ Metric.thickening (r₀ / 4) G} :=
      Metric.isOpen_thickening.preimage continuous_snd
    have hUφ_open : IsOpen {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
        x.2 ∈ Metric.thickening (r₀ / 3) G} :=
      Metric.isOpen_thickening.preimage continuous_snd
    have hγu_D : (γ u).2 ∈ D :=
      hthick_hD (Metric.self_subset_thickening (by linarith) S₀ (hGS₀ (hγ_sol u hu).1))
    have hH_diff : DifferentiableAt ℝ (perturbedHamiltonian h f ε) (γ u) := by
      have hh_at : DifferentiableAt ℝ
          (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ h x.2) (γ u) :=
        (hh (γ u).2 hγu_D).differentiableAt.comp (γ u) differentiableAt_snd
      have hf_at : DifferentiableAt ℝ f (γ u) :=
        (hf_an (γ u) ⟨Set.mem_univ _, hγu_D⟩).differentiableAt
      exact hh_at.add (hf_at.const_mul ε)
    have hH_pull : ∀ᶠ w in 𝓝 (γ_tilde u),
        perturbedHamiltonian h f ε (st.φ w) = H_m_R w := by
      filter_upwards [hUφ_open.mem_nhds (hγt_th3 u hu)] with w hw
      have hw' : w.2 ∈ Metric.thickening
          (r₀ / 3 + ((m - m : ℕ) : ℝ) * (r₀ / (4 * (m : ℝ)) / 32)) G := by rwa [hρm]
      have hmaps := st.hφ_maps w hw'
      rw [hρ0] at hmaps
      have hφ_S : (st.φ w).2 ∈ Metric.thickening ρ_h S₀ :=
        Metric.thickening_subset_of_subset ρ_h hGS₀
          (Metric.thickening_mono (by linarith) G hmaps)
      rw [← hH0_eq (st.φ w) hφ_S, st.hφ_pull w hw']
      rfl
    have hyt' : (γ_tilde u).2 ∈ Metric.thickening
        (r₀ / 3 + ((m - m : ℕ) : ℝ) * (r₀ / (4 * (m : ℝ)) / 32)) G := by
      rw [hρm]; exact hγt_th3 u hu
    exact hasDerivAt_comp_symplectic_inv
      (Filter.eventually_of_mem (hUψ_open.mem_nhds (hγ_th4 u hu)) st.hφψ)
      (st.hφ_d (γ_tilde u) hyt') (st.hψ_d (γ u) (hγ_th4 u hu))
      (st.hφ_symp (γ_tilde u) hyt') hH_diff hH_pull (hγ_sol u hu).2
  have hinner_deriv_bd : ∀ u ∈ Set.Icc t₀ t₁, ∀ v ∈ M_subᗮ,
      |⟪(ω.hamiltonianVectorField H_m_R (γ_tilde u)).2, v⟫_ℝ| ≤
        (8 * (Fintype.card ι : ℝ) * E_m / s₀) * ‖v‖ := by
    intro u hu v hv
    let y := γ_tilde u
    have hy_Wm : ofRealPhase y ∈ W_m :=
      ⟨ofRealVec_mem_angleStrip y.1 (by positivity),
        ofRealVec_mem_actionThick_of_mem_thickening
          (Metric.thickening_mono (by linarith) G (hγt_th3 u hu))⟩
    have hev_Hm : ∀ᶠ w in 𝓝 y, H_m (ofRealPhase w) = (H_m_R w : ℂ) := by
      filter_upwards [((isOpen_complexDom _ _ _).preimage
        continuous_ofRealPhase).mem_nhds hy_Wm] with w hw
      have hst : star (H_m (ofRealPhase w)) = H_m (ofRealPhase w) := by
        have := hHm_s (ofRealPhase w) hw; rw [star_ofRealPhase] at this; exact this.symm
      exact Complex.ext rfl (by simp [H_m_R, Complex.conj_eq_iff_im.mp hst])
    have hvf := (hamiltonianVectorField_eq_toRealPhase_complexHamVF (isOpen_complexDom _ _ _)
      (fun _ ↦ star_mem_complexDom_iff) hHm_d hHm_s hy_Wm hev_Hm).1
    have hdot_eq : ⟪(ω.hamiltonianVectorField H_m_R y).2, v⟫_ℝ =
        (-(∑ j : ι, (v.ofLp j : ℂ) * partialTheta H_m j (ofRealPhase y))).re := by
      rw [hvf, PiLp.inner_apply, Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [complexHamVF_def]
    have hsum_eq : ∑ j : ι, (v.ofLp j : ℂ) * partialTheta H_m j (ofRealPhase y) =
        ∑ j : ι, (v.ofLp j : ℂ) * partialTheta st.g j (ofRealPhase y) := by
      have hnhds := (isOpen_complexDom _ _ _).mem_nhds hy_Wm
      have hdH₀ : DifferentiableAt ℂ
          (fun z : (ι → ℂ) × (ι → ℂ) ↦ h_C z.2) (ofRealPhase y) :=
        hH0_d.differentiableAt hnhds
      have hdZ : DifferentiableAt ℂ st.Z (ofRealPhase y) := hZm_d.differentiableAt hnhds
      have hdg : DifferentiableAt ℂ st.g (ofRealPhase y) := hgm_d.differentiableAt hnhds
      have hpt : ∀ j : ι, partialTheta H_m j (ofRealPhase y) =
          partialTheta st.Z j (ofRealPhase y) + partialTheta st.g j (ofRealPhase y) := fun j ↦ by
        have hpt0 : partialTheta (fun z : (ι → ℂ) × (ι → ℂ) ↦ h_C z.2)
            j (ofRealPhase y) = 0 :=
          partialTheta_actionOnly
            ((hhC.mono hWm_act).differentiableAt ((isOpen_actionThick _ _).mem_nhds hy_Wm.2)) j
        have h1 : partialTheta H_m j (ofRealPhase y) =
            partialTheta (fun z ↦ h_C z.2 + st.Z z) j (ofRealPhase y) +
              partialTheta st.g j (ofRealPhase y) := by
          simp only [partialTheta_def, H_m]
          rw [fderiv_fun_add (hdH₀.fun_add hdZ) hdg, add_apply]
        have h2 : partialTheta (fun z ↦ h_C z.2 + st.Z z) j (ofRealPhase y) =
            partialTheta (fun z ↦ h_C z.2) j (ofRealPhase y) +
              partialTheta st.Z j (ofRealPhase y) := by
          simp only [partialTheta_def]; rw [fderiv_fun_add hdH₀ hdZ, add_apply]
        rw [h1, h2, hpt0, zero_add]
      simp_rw [hpt, mul_add, Finset.sum_add_distrib]
      rw [hZm_inv (ofRealPhase y) hy_Wm v hv, zero_add]
    rw [hdot_eq, hsum_eq, Complex.neg_re, abs_neg]
    have hy_Wm4 : ofRealPhase y ∈ complexDom G (r₀ / 2) (s₀ / 2 - s₀ / 4) :=
      ⟨ofRealVec_mem_angleStrip y.1 (by linarith), hy_Wm.2⟩
    calc
      |(∑ j : ι, (v.ofLp j : ℂ) * partialTheta st.g j (ofRealPhase y)).re|
          ≤ ‖∑ j : ι, (v.ofLp j : ℂ) * partialTheta st.g j (ofRealPhase y)‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ∑ j : ι, ‖(v.ofLp j : ℂ) * partialTheta st.g j (ofRealPhase y)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j : ι, (‖v‖ * (8 * E_m / s₀)) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real]
            have hvj : ‖v.ofLp j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
            have hgj : ‖partialTheta st.g j (ofRealPhase y)‖ ≤ 8 * E_m / s₀ :=
              (norm_partialTheta_le hgm_d hgm_bd (by positivity : 0 < s₀ / 4) hy_Wm4 j).trans_eq
                (by ring)
            exact mul_le_mul hvj hgj (norm_nonneg _) (norm_nonneg v)
      _ = (8 * (Fintype.card ι : ℝ) * E_m / s₀) * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  intro s hs
  let Δ_tilde : EuclideanSpace ℝ ι := (γ_tilde s).2 - (γ_tilde t₀).2
  let v : EuclideanSpace ℝ ι := M_subᗮ.starProjection Δ_tilde
  have hv_mem : v ∈ M_subᗮ := Submodule.starProjection_apply_mem M_subᗮ Δ_tilde
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ ⟪(γ_tilde u).2, v⟫_ℝ)
    (C := (8 * (Fintype.card ι : ℝ) * E_m / s₀) * ‖v‖)
    (fun u hu ↦ by
      have hd := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt u (hγt_deriv u hu).snd
      have hderiv_eq : (innerSL ℝ v) (ω.hamiltonianVectorField H_m_R (γ_tilde u)).2 =
          ⟪(ω.hamiltonianVectorField H_m_R (γ_tilde u)).2, v⟫_ℝ := by
        simp [real_inner_comm]
      have hfn_eq : (⇑(innerSL ℝ v) ∘ fun u ↦ (γ_tilde u).2) =
          (fun u ↦ ⟪(γ_tilde u).2, v⟫_ℝ) := by
        funext u; simp [real_inner_comm]
      rw [hderiv_eq] at hd
      exact (hfn_eq ▸ hd).hasDerivWithinAt)
    (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hinner_deriv_bd u hu v hv_mem)
    (convex_Icc t₀ t₁) ⟨le_rfl, ht₀₁⟩ hs
  have hv_norm_sq : ‖v‖ ^ 2 = ⟪Δ_tilde, v⟫_ℝ := by
    have h1 : ⟪Δ_tilde, v⟫_ℝ = ⟪v, v⟫_ℝ :=
      calc
        ⟪Δ_tilde, v⟫_ℝ = ⟪Δ_tilde, M_subᗮ.starProjection v⟫_ℝ := by
          rw [Submodule.starProjection_eq_self_iff.mpr hv_mem]
        _ = ⟪M_subᗮ.starProjection Δ_tilde, v⟫_ℝ :=
          (Submodule.inner_starProjection_left_eq_right M_subᗮ Δ_tilde v).symm
    rw [h1, real_inner_self_eq_norm_sq]
  have hsub_inner :
      ⟪(γ_tilde s).2, v⟫_ℝ - ⟪(γ_tilde t₀).2, v⟫_ℝ = ⟪Δ_tilde, v⟫_ℝ := by
    dsimp only [Δ_tilde]; rw [inner_sub_left]
  rw [hsub_inner, ← hv_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖),
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hmvt
  have hst_le : s - t₀ ≤ T := by linarith [hs.2]
  have hT_nn : 0 ≤ T := by linarith
  have hv_le : ‖v‖ ≤ T * (8 * (Fintype.card ι : ℝ) * E_m / s₀) := by
    have hEm_nn : 0 ≤ E_m := by
      exact (norm_nonneg (st.g (ofRealPhase (γ_tilde t₀)))).trans
        (hgm_bd (ofRealPhase (γ_tilde t₀))
          ⟨ofRealVec_mem_angleStrip _ (by positivity),
            ofRealVec_mem_actionThick_of_mem_thickening
              (Metric.thickening_mono (by linarith) G (hγt_th3 t₀ ⟨le_rfl, ht₀₁⟩))⟩)
    have h2 : ‖v‖ ^ 2 ≤ (T * (8 * (Fintype.card ι : ℝ) * E_m / s₀)) * ‖v‖ :=
      hmvt.trans (by
        have hmul := mul_le_mul_of_nonneg_left hst_le
          (mul_nonneg (by positivity : 0 ≤ 8 * (Fintype.card ι : ℝ) * E_m / s₀)
            (norm_nonneg v))
        exact hmul.trans_eq (by ring))
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq] using h2)
        (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0))
  have hdiff_disp : ‖((γ s).2 - (γ t₀).2) - Δ_tilde‖ ≤ r₀ / 64 := by
    have h1 : ‖(γ_tilde s).2 - (γ s).2‖ ≤ r₀ / 128 := by
      simpa [γ_tilde, hm_disp] using st.hψ_disp (γ s) (hγ_th4 s hs)
    have h2 : ‖(γ_tilde t₀).2 - (γ t₀).2‖ ≤ r₀ / 128 := by
      simpa [γ_tilde, hm_disp] using st.hψ_disp (γ t₀) (hγ_th4 t₀ ⟨le_rfl, ht₀₁⟩)
    have heq : ((γ s).2 - (γ t₀).2) - Δ_tilde =
        ((γ s).2 - (γ_tilde s).2) - ((γ t₀).2 - (γ_tilde t₀).2) := by
      dsimp only [Δ_tilde]; abel
    rw [heq]
    calc
      ‖((γ s).2 - (γ_tilde s).2) - ((γ t₀).2 - (γ_tilde t₀).2)‖
          ≤ ‖(γ s).2 - (γ_tilde s).2‖ + ‖(γ t₀).2 - (γ_tilde t₀).2‖ :=
        norm_sub_le _ _
      _ = ‖(γ_tilde s).2 - (γ s).2‖ + ‖(γ_tilde t₀).2 - (γ t₀).2‖ := by
        rw [norm_sub_rev (γ s).2, norm_sub_rev (γ t₀).2]
      _ ≤ r₀ / 128 + r₀ / 128 := add_le_add h1 h2
      _ = r₀ / 64 := by ring
  have hdecomp_proj : M_subᗮ.starProjection ((γ s).2 - (γ t₀).2) =
      v + M_subᗮ.starProjection (((γ s).2 - (γ t₀).2) - Δ_tilde) := by
    rw [← map_add]; congr 1; abel
  rw [hdecomp_proj]
  calc
    ‖v + M_subᗮ.starProjection (((γ s).2 - (γ t₀).2) - Δ_tilde)‖
        ≤ ‖v‖ + ‖M_subᗮ.starProjection (((γ s).2 - (γ t₀).2) - Δ_tilde)‖ :=
      norm_add_le _ _
    _ ≤ ‖v‖ + ‖((γ s).2 - (γ t₀).2) - Δ_tilde‖ :=
      add_le_add le_rfl (M_subᗮ.norm_starProjection_apply_le _)
    _ ≤ r₀ / 64 + T * (8 * (Fintype.card ι : ℝ) * E_m / s₀) := by linarith

/-- Tail decay condition `hA` for the $m$-step resonant normal-form iteration. -/
private lemma nf_tail_condition (n : ℕ) {s₀ K : ℝ} {m : ℕ}
    (hs₀ : 0 < s₀) (hK_pos : 0 < K) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_le : (m : ℝ) ≤ K ^ (1 / 2 : ℝ)) (hKhalf_ge2 : (2 : ℝ) ≤ K ^ (1 / 2 : ℝ))
    (hCA_sq : (4 * ((((n + 1).factorial : ℝ) / (s₀ / 12) ^ (n + 1)) * (1 + 24 / s₀) ^ n)) ^ 2
      ≤ K) :
    Real.exp (-((s₀ / (6 * (m : ℝ))) / 2) * K) *
        (1 + 4 / (s₀ / (6 * (m : ℝ)))) ^ n ≤ 1 / 4 := by
  let δs : ℝ := s₀ / (6 * (m : ℝ))
  let C_A : ℝ := (((n + 1).factorial : ℝ) / (s₀ / 12) ^ (n + 1)) * (1 + 24 / s₀) ^ n
  have hKhalf_pos : 0 < K ^ (1 / 2 : ℝ) := by linarith only [hKhalf_ge2]
  have hK_div_m : K ^ (1 / 2 : ℝ) ≤ K / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    calc
      K ^ (1 / 2 : ℝ) * (m : ℝ) ≤ K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le hKhalf_pos.le
      _ = K := by rw [← Real.rpow_add hK_pos]; norm_num
  let x : ℝ := (s₀ / 12) * K ^ (1 / 2 : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ (δs / 2) * K := by
    have heq : (δs / 2) * K = (s₀ / 12) * (K / (m : ℝ)) := by dsimp only [δs]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hK_div_m (by positivity)
  have hexp_le : Real.exp (-(δs / 2) * K) ≤ ((n + 1).factorial : ℝ) / x ^ (n + 1) := by
    have h1 : Real.exp (-(δs / 2) * K) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith only [hx_le])
    have h2 := Real.pow_div_factorial_le_exp x hx_pos.le (n + 1)
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : Real.exp (-x) ≤ ((n + 1).factorial : ℝ) / x ^ (n + 1) := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos _), inv_mul_le_iff₀ (Real.exp_pos x)]
      rwa [div_le_iff₀ hfac_pos] at h2
    exact h1.trans h3
  have h4_le : (1 + 4 / δs) ^ n ≤ (1 + 24 / s₀) ^ n * (K ^ (1 / 2 : ℝ)) ^ n := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have h4eq : 4 / δs = (24 / s₀) * (m : ℝ) := by
      dsimp only [δs]; field_simp [hm_pos.ne', hs₀.ne']; ring
    rw [h4eq]
    have h1le : (1 : ℝ) ≤ K ^ (1 / 2 : ℝ) := by linarith only [hKhalf_ge2]
    have hmul : (24 / s₀) * (m : ℝ) ≤ (24 / s₀) * K ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    linarith only [h1le, hmul]
  have hCA_pos : 0 < C_A := by
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hCA_lt : 4 * C_A ≤ K ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hCA_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : ((4 * C_A) ^ 2) ^ (1 / 2 : ℝ) = 4 * C_A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [h2] at h1
  calc
    Real.exp (-(δs / 2) * K) * (1 + 4 / δs) ^ n
        ≤ (((n + 1).factorial : ℝ) / x ^ (n + 1)) *
            ((1 + 24 / s₀) ^ n * (K ^ (1 / 2 : ℝ)) ^ n) :=
      mul_le_mul hexp_le h4_le (by positivity) (by positivity)
    _ = C_A / K ^ (1 / 2 : ℝ) := by
      dsimp only [C_A, x]
      rw [mul_pow, pow_succ (K ^ (1 / 2 : ℝ)) n]
      field_simp [hKhalf_pos.ne', (pow_pos hKhalf_pos n).ne',
        (pow_pos (by positivity : 0 < s₀ / 12) (n + 1)).ne']
    _ ≤ 1 / 4 := by rw [div_le_iff₀ hKhalf_pos]; linarith only [hCA_lt]

/-- Poisson smallness condition `hB` for the $m$-step resonant normal-form iteration. -/
private lemma nf_poisson_condition (n : ℕ) {s₀ M_f A₁ r_coeff p₁ K : ℝ} {m : ℕ}
    (hs₀ : 0 < s₀) (hM_f : 0 < M_f) (hA₁ : 0 < A₁) (hr_coeff : 0 < r_coeff)
    (hK_pos : 0 < K) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_le : (m : ℝ) ≤ K ^ (1 / 2 : ℝ)) (hKhalf_ge2 : (2 : ℝ) ≤ K ^ (1 / 2 : ℝ))
    (hCB_le : (320 * ((n : ℝ) + 1) * M_f * (1 + 12 / s₀) ^ (2 * n)) /
        (A₁ * r_coeff * s₀ / 96) ≤ K) :
    let P : ℝ := 2 * p₁ + (n : ℝ) + 3
    let δr : ℝ := (r_coeff * K ^ (-(p₁ + 1))) / (4 * (m : ℝ))
    let δs : ℝ := s₀ / (6 * (m : ℝ))
    320 * ((n : ℝ) + 1) * (K ^ (-P) * M_f) * ((1 + 2 / δs) ^ n) ^ 2 ≤
      ((A₁ / 4) * K ^ (-p₁)) * δr * δs := by
  intro P δr δs
  have h2_le : ((1 + 2 / δs) ^ n) ^ 2 ≤ (1 + 12 / s₀) ^ (2 * n) * K ^ (n : ℝ) := by
    rw [← pow_mul, mul_comm n 2]
    have hbase : 1 + 2 / δs ≤ (1 + 12 / s₀) * K ^ (1 / 2 : ℝ) := by
      have h2eq : 2 / δs = (12 / s₀) * (m : ℝ) := by
        dsimp only [δs]; field_simp [hm_pos.ne', hs₀.ne']; ring
      rw [h2eq]
      have h1le : (1 : ℝ) ≤ K ^ (1 / 2 : ℝ) := by linarith only [hKhalf_ge2]
      have hmul : (12 / s₀) * (m : ℝ) ≤ (12 / s₀) * K ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
      linarith only [h1le, hmul]
    calc
      (1 + 2 / δs) ^ (2 * n) ≤ ((1 + 12 / s₀) * K ^ (1 / 2 : ℝ)) ^ (2 * n) :=
        pow_le_pow_left₀ (by positivity) hbase (2 * n)
      _ = (1 + 12 / s₀) ^ (2 * n) * ((K ^ (1 / 2 : ℝ)) ^ 2) ^ n := by
        rw [mul_pow]; congr 1; rw [pow_mul]
      _ = (1 + 12 / s₀) ^ (2 * n) * K ^ (n : ℝ) := by
        have hsq : (K ^ (1 / 2 : ℝ)) ^ 2 = K := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
        rw [hsq, Real.rpow_natCast]
  have hm2_le : (m : ℝ) ^ 2 ≤ K := by
    have h1 := pow_le_pow_left₀ hm_pos.le hm_le 2
    have hsq : (K ^ (1 / 2 : ℝ)) ^ 2 = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
    rwa [hsq] at h1
  have hconst : 320 * ((n : ℝ) + 1) * M_f * (1 + 12 / s₀) ^ (2 * n) ≤
      (A₁ * r_coeff * s₀ / 96) * K := by
    rw [div_le_iff₀ (by positivity)] at hCB_le
    exact hCB_le.trans_eq (mul_comm _ _)
  have hpow_eq : K ^ (-P) * K ^ (n : ℝ) = K ^ (-(2 * p₁ + 2)) / K := by
    rw [eq_div_iff hK_pos.ne']
    calc
      K ^ (-P) * K ^ (n : ℝ) * K = K ^ (-P) * K ^ (n : ℝ) * K ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = K ^ (-P + (n : ℝ) + 1) := by rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
      _ = K ^ (-(2 * p₁ + 2)) := by congr 1; dsimp only [P]; ring
  have hrhs_ge : (A₁ * r_coeff * s₀ / 96) * K ^ (-(2 * p₁ + 2)) ≤
      ((A₁ / 4) * K ^ (-p₁)) * δr * δs := by
    have h1 : ((A₁ / 4) * K ^ (-p₁)) * δr * δs =
        (A₁ * r_coeff * s₀ / 96) * (K ^ (-p₁) * K ^ (-(p₁ + 1))) / (m : ℝ) ^ 2 := by
      dsimp only [δr, δs]; ring
    have h2 : K ^ (-p₁) * K ^ (-(p₁ + 1)) = K ^ (-(2 * p₁ + 1)) := by
      rw [← Real.rpow_add hK_pos]; congr 1; ring
    rw [h1, h2]
    have hdiv_ge : K ^ (-(2 * p₁ + 1)) / K ≤ K ^ (-(2 * p₁ + 1)) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hK_pos _).le (sq_pos_of_pos hm_pos) hm2_le
    have h3 : K ^ (-(2 * p₁ + 1)) / K = K ^ (-(2 * p₁ + 2)) := by
      rw [div_eq_iff hK_pos.ne']
      calc
        K ^ (-(2 * p₁ + 1)) = K ^ (-(2 * p₁ + 2) + 1) := by congr 1; ring
        _ = K ^ (-(2 * p₁ + 2)) * K ^ (1 : ℝ) := Real.rpow_add hK_pos _ _
        _ = K ^ (-(2 * p₁ + 2)) * K := by rw [Real.rpow_one]
    rw [h3] at hdiv_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge
      (by positivity : 0 ≤ A₁ * r_coeff * s₀ / 96)
    exact hmul.trans_eq
      (mul_div_assoc (A₁ * r_coeff * s₀ / 96) (K ^ (-(2 * p₁ + 1))) ((m : ℝ) ^ 2)).symm
  calc
    320 * ((n : ℝ) + 1) * (K ^ (-P) * M_f) * ((1 + 2 / δs) ^ n) ^ 2
        ≤ 320 * ((n : ℝ) + 1) * (K ^ (-P) * M_f) *
            ((1 + 12 / s₀) ^ (2 * n) * K ^ (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h2_le (by positivity)
    _ = (320 * ((n : ℝ) + 1) * M_f * (1 + 12 / s₀) ^ (2 * n)) *
          (K ^ (-P) * K ^ (n : ℝ)) := by ring
    _ ≤ ((A₁ * r_coeff * s₀ / 96) * K) * (K ^ (-(2 * p₁ + 2)) / K) := by
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_right hconst
        (div_nonneg (Real.rpow_pos_of_pos hK_pos _).le hK_pos.le)
    _ = (A₁ * r_coeff * s₀ / 96) * K ^ (-(2 * p₁ + 2)) := by
      field_simp [hK_pos.ne']
    _ ≤ ((A₁ / 4) * K ^ (-p₁)) * δr * δs := hrhs_ge

/-- Total transverse drift over time $T \le T_0 \exp(c|\varepsilon|^{-a})$ stays within
$\rho_{\mathrm{tr}}$. -/
private lemma nf_drift_bound (n : ℕ) {s₀ M_f A₁ L_ω r_coeff p₁ K T : ℝ} {m : ℕ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hs₀ : 0 < s₀) (hM_f : 0 < M_f) (hA₁ : 0 < A₁)
    (hLω : 0 < L_ω) (hp₁ : 0 < p₁) (hK_one : 1 ≤ K)
    (hrc_le : r_coeff ≤ A₁ / (16 * L_ω)) (hm_ge : K ^ (1 / 2 : ℝ) / 2 ≤ (m : ℝ))
    (hT_le : T ≤ ((A₁ * s₀) / (64 * (n : ℝ) * L_ω * M_f)) *
      Real.exp ((Real.log 2 / 2) * K ^ (1 / 2 : ℝ))) :
    let P : ℝ := 2 * p₁ + (n : ℝ) + 3
    (r_coeff * K ^ (-(p₁ + 1))) / 64 +
      T * (8 * (n : ℝ) * ((1 / 2 : ℝ) ^ m * (K ^ (-P) * M_f)) / s₀) ≤
      (A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1)) := by
  intro P
  let T₀ : ℝ := (A₁ * s₀) / (64 * (n : ℝ) * L_ω * M_f)
  let ρ_tr : ℝ := (A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1))
  have hK_pos : 0 < K := by linarith only [hK_one]
  have hr1 : (r_coeff * K ^ (-(p₁ + 1))) / 64 ≤ ρ_tr / 2 := by
    have h1 : r_coeff / 64 ≤ (A₁ / (4 * L_ω)) / 2 := by
      have hpos : 0 < A₁ / L_ω := div_pos hA₁ hLω
      have h16 : A₁ / (16 * L_ω) = (A₁ / L_ω) / 16 := by ring
      have h4 : A₁ / (4 * L_ω) = (A₁ / L_ω) / 4 := by ring
      linarith only [hrc_le, hpos, h16, h4]
    have hKp_pos : 0 < K ^ (-(p₁ + 1)) := Real.rpow_pos_of_pos hK_pos _
    calc
      (r_coeff * K ^ (-(p₁ + 1))) / 64 = (r_coeff / 64) * K ^ (-(p₁ + 1)) := by ring
      _ ≤ ((A₁ / (4 * L_ω)) / 2) * K ^ (-(p₁ + 1)) :=
        mul_le_mul_of_nonneg_right h1 hKp_pos.le
      _ = ρ_tr / 2 := by dsimp only [ρ_tr]; ring
  have hT_bd : T * (1 / 2 : ℝ) ^ m ≤ T₀ := by
    have hexp_le : Real.exp ((Real.log 2 / 2) * K ^ (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ m := by
      have harg : (Real.log 2 / 2) * K ^ (1 / 2 : ℝ) ≤ (m : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hm_ge (Real.log_pos one_lt_two).le
        linarith only [this]
      calc
        Real.exp ((Real.log 2 / 2) * K ^ (1 / 2 : ℝ)) ≤ Real.exp ((m : ℝ) * Real.log 2) :=
          Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log 2)) ^ m := Real.exp_nat_mul (Real.log 2) m
        _ = (2 : ℝ) ^ m := by rw [Real.exp_log two_pos]
    have hT1 : T ≤ T₀ * (2 : ℝ) ^ m :=
      hT_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hmul := mul_le_mul_of_nonneg_right hT1 (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)
    have hcancel : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hT0_eq : T₀ * (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = T₀ := by
      rw [mul_assoc, hcancel, mul_one]
    linarith only [hmul, hT0_eq]
  have hE0_le : K ^ (-P) * M_f ≤ K ^ (-(p₁ + 1)) * M_f :=
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hK_one (by dsimp only [P]; linarith only [hp₁, hn_pos]))
      hM_f.le
  have hT2 : T * (8 * (n : ℝ) * ((1 / 2 : ℝ) ^ m * (K ^ (-P) * M_f)) / s₀) ≤ ρ_tr / 2 := by
    have heq : T * (8 * (n : ℝ) * ((1 / 2 : ℝ) ^ m * (K ^ (-P) * M_f)) / s₀) =
        (T * (1 / 2 : ℝ) ^ m) * (8 * (n : ℝ) * (K ^ (-P) * M_f) / s₀) := by ring
    rw [heq]
    calc
      (T * (1 / 2 : ℝ) ^ m) * (8 * (n : ℝ) * (K ^ (-P) * M_f) / s₀)
          ≤ T₀ * (8 * (n : ℝ) * (K ^ (-(p₁ + 1)) * M_f) / s₀) :=
        mul_le_mul hT_bd
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE0_le (by positivity)) hs₀.le)
          (by positivity) (by positivity)
      _ = ρ_tr / 2 := by
        dsimp only [T₀, ρ_tr]; field_simp [hn_pos.ne', hLω.ne', hM_f.ne', hs₀.ne']; ring
  linarith only [hr1, hT2]

/-- Forward-time Nekhoroshev confinement in dimension $|\iota| \ge 2$. -/
private lemma nekhoroshev_forward_dim_ge_two [Fintype ι]
    {D U K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUD : U ⊆ D)
    (hn : 2 ≤ Fintype.card ι)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {g₀ C δ α : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D)) :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        ∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ K →
            (∀ t ∈ Set.Icc 0 T,
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t) →
            ∀ t ∈ Set.Icc 0 T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b := by
  let n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨r_U, hr_U, hthick_U⟩ := exists_pos_cthickening_subset hK hU hKU
  let r₂ : ℝ := r_U / 2
  have hr₂ : 0 < r₂ := half_pos hr_U
  let S₀ : Set (EuclideanSpace ℝ ι) := Metric.cthickening r₂ K
  have hS₀_U : S₀ ⊆ U :=
    (Metric.cthickening_mono (by dsimp only [r₂]; linarith only [hr_U]) K).trans hthick_U
  have hS₀_D : S₀ ⊆ D := hS₀_U.trans hUD
  have hS₀_comp : IsCompact S₀ :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hK.isBounded.cthickening
  obtain ⟨ρ_h, M_h, h_C, hρ_h, hM_h, hthick_hD, hhC, hhC_bd, hhC_star, hhC_real⟩ :=
    exists_complexification_action hD hS₀_comp hS₀_D hh
  obtain ⟨ρ_f, M_f, F_C, hρ_f, hM_f, _, hFC, hFC_bd, hFC_per, hFC_star, hFC_real⟩ :=
    exists_complexification_periodic hD hS₀_comp hS₀_D hf_per hf_an
  let ρ_dom : ℝ := min (ρ_h / 2) ρ_f
  have hρ_dom : 0 < ρ_dom := lt_min (half_pos hρ_h) hρ_f
  have h2ρ_dom : 2 * ρ_dom ≤ ρ_h := by linarith only [min_le_left (ρ_h / 2) ρ_f]
  have hρ_dom_f : ρ_dom ≤ ρ_f := min_le_right _ _
  let s₀ : ℝ := ρ_f
  obtain ⟨M₁, L_C, L_ω, hM₁, hLC, hLω, hgrad_bd, hgrad_lip, hnonres_ext⟩ :=
    cauchy_grad_bounds_on_compact hM_h hρ_dom h2ρ_dom hhC hhC_bd hhC_star hhC_real
  obtain ⟨p₁, q_top, A₁, R_geom, K_min, hp₁, hq_top, hA₁, hR_geom, hK_min, htrap⟩ :=
    nekhoroshev_geometric_trapping hn hsteep hM₁ hLω hr₂ hS₀_U hgrad_bd hgrad_lip
  let P : ℝ := 2 * p₁ + (n : ℝ) + 3
  have hP : 0 < P := by positivity
  let r_coeff : ℝ := min (ρ_dom / 2) (min (A₁ / (8 * L_C)) (A₁ / (16 * L_ω)))
  have hr_coeff : 0 < r_coeff := lt_min (half_pos hρ_dom) (lt_min (by positivity) (by positivity))
  let C_A : ℝ := (((n + 1).factorial : ℝ) / (s₀ / 12) ^ (n + 1)) * (1 + 24 / s₀) ^ n
  let C_B : ℝ := (320 * ((n : ℝ) + 1) * M_f * (1 + 12 / s₀) ^ (2 * n)) /
      (A₁ * r_coeff * s₀ / 96)
  let K_thresh : ℝ := max (max K_min 4) (max ((4 * C_A) ^ 2 + 1) (C_B + 1))
  have hKt_ge4 : 4 ≤ K_thresh := (le_max_right K_min 4).trans (le_max_left _ _)
  have hKt_pos : 0 < K_thresh := by linarith only [hKt_ge4]
  let a : ℝ := 1 / (2 * P)
  let b : ℝ := q_top / P
  let c : ℝ := Real.log 2 / 2
  let T₀ : ℝ := (A₁ * s₀) / (64 * (n : ℝ) * L_ω * M_f)
  let R₀ : ℝ := R_geom
  let ε₀ : ℝ := K_thresh ^ (-P)
  refine ⟨a, b, c, T₀, R₀, ε₀, by positivity, by positivity,
    half_pos (Real.log_pos one_lt_two), by positivity, hR_geom,
    Real.rpow_pos_of_pos hKt_pos (-P), ?_⟩
  intro ε hε_pos hε_lt T hT_nn hT_le γ hγ0 hγ_ode
  let K : ℝ := |ε| ^ (-(1 / P))
  have hK_gt : K_thresh < K := by
    have h1 : |ε| ^ (1 / P) < (K_thresh ^ (-P)) ^ (1 / P) :=
      Real.rpow_lt_rpow (abs_nonneg ε) hε_lt (by positivity)
    have h2 : (K_thresh ^ (-P)) ^ (1 / P) = K_thresh⁻¹ := by
      rw [← Real.rpow_mul hKt_pos.le]
      have : -P * (1 / P) = -1 := by field_simp [hP.ne']
      rw [this, Real.rpow_neg_one]
    rw [h2] at h1
    have h3 : K_thresh < (|ε| ^ (1 / P))⁻¹ := by
      have hinv := (inv_lt_inv₀ (inv_pos.mpr hKt_pos) (Real.rpow_pos_of_pos hε_pos _)).mpr h1
      simpa only [inv_inv] using hinv
    simpa only [K, Real.rpow_neg hε_pos.le] using h3
  have hK_pos : 0 < K := by linarith only [hKt_pos, hK_gt]
  have hK_one : 1 ≤ K := by linarith only [hKt_ge4, hK_gt]
  have hK_min_le : K_min ≤ K :=
    ((le_max_left K_min 4).trans (le_max_left _ _)).trans hK_gt.le
  have hε_eq_K : |ε| = K ^ (-P) := by
    dsimp only [K]; rw [← Real.rpow_mul hε_pos.le]
    have : -(1 / P) * -P = 1 := by field_simp [hP.ne']
    rw [this, Real.rpow_one]
  have hKq_eq : K ^ (-q_top) = |ε| ^ b := by
    dsimp only [K, b]; rw [← Real.rpow_mul hε_pos.le]
    have : -(1 / P) * -q_top = q_top / P := by ring
    rw [this]
  have hKhalf_eq : K ^ (1 / 2 : ℝ) = |ε| ^ (-a) := by
    dsimp only [K, a]; rw [← Real.rpow_mul hε_pos.le]
    have : -(1 / P) * (1 / 2) = -(1 / (2 * P)) := by field_simp [hP.ne']
    rw [this]
  have hKhalf_ge2 : (2 : ℝ) ≤ K ^ (1 / 2 : ℝ) := by
    have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]
      norm_num
    calc
      (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4
      _ ≤ K ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by linarith only [hKt_ge4, hK_gt]) (by norm_num)
  have hKhalf_pos : 0 < K ^ (1 / 2 : ℝ) := by linarith only [hKhalf_ge2]
  let m : ℕ := Nat.floor (K ^ (1 / 2 : ℝ))
  have hm_ge2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hKhalf_ge2)
  have hm1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ K ^ (1 / 2 : ℝ) := Nat.floor_le hKhalf_pos.le
  have hm_ge : K ^ (1 / 2 : ℝ) / 2 ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (K ^ (1 / 2 : ℝ))
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    dsimp only [m] at hm1_r ⊢; linarith only [hlt, hm1_r]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge, hKhalf_pos]
  let r₀ : ℝ := r_coeff * K ^ (-(p₁ + 1))
  let ρ_tr : ℝ := (A₁ / (4 * L_ω)) * K ^ (-(p₁ + 1))
  let α_nr : ℝ := (A₁ / 4) * K ^ (-p₁)
  let E₀ : ℝ := |ε| * M_f
  have hr₀_pos : 0 < r₀ := mul_pos hr_coeff (Real.rpow_pos_of_pos hK_pos _)
  have hρ_tr_pos : 0 < ρ_tr := mul_pos (by positivity) (Real.rpow_pos_of_pos hK_pos _)
  have hα_nr_pos : 0 < α_nr := mul_pos (by positivity) (Real.rpow_pos_of_pos hK_pos _)
  have hE₀_nn : 0 ≤ E₀ := by positivity
  have hKp1_le1 : K ^ (-(p₁ + 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK_one (by linarith only [hp₁])
  have hr₀_le_dom : r₀ ≤ ρ_dom / 2 :=
    (mul_le_of_le_one_right hr_coeff.le hKp1_le1).trans (min_le_left _ _)
  have hKLr : K * L_C * r₀ ≤ ((A₁ / 2) * K ^ (-p₁)) / 2 := by
    have hKmul : K * K ^ (-(p₁ + 1)) = K ^ (-p₁) :=
      calc
        K * K ^ (-(p₁ + 1)) = K ^ (1 : ℝ) * K ^ (-(p₁ + 1)) := by rw [Real.rpow_one]
        _ = K ^ (1 + -(p₁ + 1)) := (Real.rpow_add hK_pos _ _).symm
        _ = K ^ (-p₁) := by congr 1; ring
    have hrc : r_coeff ≤ A₁ / (8 * L_C) := (min_le_right _ _).trans (min_le_left _ _)
    have hLr : L_C * r_coeff ≤ A₁ / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hrc hLC.le
      have heq : L_C * (A₁ / (8 * L_C)) = A₁ / 8 := by field_simp [hLC.ne']
      linarith only [h1, heq]
    have h1 : K * L_C * r₀ = (L_C * r_coeff) * K ^ (-p₁) := by
      dsimp only [r₀]; rw [← hKmul]; ring
    rw [h1]
    have h84 : A₁ / 8 ≤ A₁ / 4 := by linarith only [hA₁]
    exact (mul_le_mul_of_nonneg_right (hLr.trans h84)
      (Real.rpow_pos_of_pos hK_pos _).le).trans_eq (by ring)
  have hCA_sq : (4 * C_A) ^ 2 ≤ K := by
    have h1 : (4 * C_A) ^ 2 + 1 ≤ K_thresh := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [h1, hK_gt]
  have hCB_le : C_B ≤ K := by
    have h1 : C_B + 1 ≤ K_thresh := (le_max_right _ _).trans (le_max_right _ _)
    linarith only [h1, hK_gt]
  have hA_cond : Real.exp (-(s₀ / (6 * (m : ℝ)) / 2) * K) *
      (1 + 4 / (s₀ / (6 * (m : ℝ)))) ^ n ≤ 1 / 4 :=
    nf_tail_condition n hρ_f hK_pos hm_pos hm_le hKhalf_ge2 hCA_sq
  have hB_cond : 320 * ((n : ℝ) + 1) * E₀ *
      ((1 + 2 / (s₀ / (6 * (m : ℝ)))) ^ n) ^ 2 ≤
      α_nr * (r₀ / (4 * (m : ℝ))) * (s₀ / (6 * (m : ℝ))) := by
    have hE0_eq : E₀ = K ^ (-P) * M_f := by dsimp only [E₀]; rw [hε_eq_K]
    rw [hE0_eq]
    exact nf_poisson_condition n hρ_f hM_f hA₁ hr_coeff hK_pos hm_pos hm_le hKhalf_ge2 hCB_le
  have hdrift_le :
      r₀ / 64 + T * (8 * (n : ℝ) * ((1 / 2 : ℝ) ^ m * E₀) / s₀) ≤ ρ_tr := by
    have hE0_eq : E₀ = K ^ (-P) * M_f := by dsimp only [E₀]; rw [hε_eq_K]
    rw [hE0_eq]
    exact nf_drift_bound n hn_pos hρ_f hM_f hA₁ hLω hp₁ hK_one
      ((min_le_right _ _).trans (min_le_right _ _)) hm_ge
      (by simpa only [T₀, c, hKhalf_eq] using hT_le)
  have hcont_I : ContinuousOn (fun t ↦ (γ t).2) (Set.Icc 0 T) := fun t ht ↦
    ((hγ_ode t ht).2.continuousAt.snd).continuousWithinAt
  have htrapped := htrap K hK_min_le ρ_tr hρ_tr_pos le_rfl T hT_nn (fun t ↦ (γ t).2)
    hcont_I hγ0 (fun M_sub t₀ t₁ ht₀ ht₀₁ ht₁ hnr ↦ by
      let G := nonresonantZone h S₀ M_sub K ((A₁ / 2) * K ^ (-p₁))
      have hGS₀ : G ⊆ S₀ := fun y hy ↦ (mem_nonresonantZone.mp hy).1
      have hr₀_h : r₀ ≤ ρ_h := by linarith only [hr₀_le_dom, h2ρ_dom, hρ_dom]
      have hr₀_f : r₀ ≤ ρ_f := by linarith only [hr₀_le_dom, hρ_dom_f, hρ_dom]
      have hG_act_h : actionThick G r₀ ⊆ actionThick S₀ ρ_h := actionThick_mono hGS₀ hr₀_h
      have hG_dom_f : complexDom G r₀ s₀ ⊆ complexDom S₀ ρ_f ρ_f :=
        complexDom_mono hGS₀ hr₀_f le_rfl
      obtain ⟨st⟩ := normal_form_iterate (G := G) (r₀ := r₀) (s₀ := s₀) (K := K)
        (α_nr := α_nr) (E₀ := E₀) (ε := ε) (m := m) hm1 hr₀_pos hρ_f hα_nr_pos hE₀_nn
        hA_cond hB_cond (hhC.mono hG_act_h) (fun I hI ↦ hhC_star I (hG_act_h hI))
        (hFC.mono hG_dom_f) (hFC_per.mono (subset_univ _)) (hFC_star.mono (subset_univ _))
        (fun z hz ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hFC_bd z (hG_dom_f hz)) (abs_nonneg ε))
        (M_sub := M_sub) (fun I hI k _ hkK hkM ↦ by
          have := hnonres_ext M_sub G K ((A₁ / 2) * K ^ (-p₁)) r₀ Subset.rfl
            hr₀_pos hr₀_le_dom hKLr I hI k hkK hkM
          have heq : ((A₁ / 2) * K ^ (-p₁)) / 2 = α_nr := by dsimp only [α_nr]; ring
          rwa [heq] at this)
      intro s hs
      have htd := transverse_drift_of_normal_form hGS₀ hh hf_an hm1 hr₀_pos hρ_f
        hr₀_h hthick_hD hhC hhC_star hhC_real hFC_real st ht₀ ht₀₁ ht₁
        (fun u hu ↦ ⟨hnr u hu, (hγ_ode u ⟨ht₀.trans hu.1, hu.2.trans ht₁⟩).2⟩) s hs
      exact htd.trans hdrift_le)
  intro t ht
  simpa only [R₀, hKq_eq] using htrapped t ht

end FinalAssembly

public section

/-- Complete proof under standard Lean axioms of Nekhoroshev's exponential action-stability
theorem across all
dimensions $|\iota| \ge 0$. -/
theorem nekhoroshev_exponential_stability_proof
    {ι : Type*} [Fintype ι]
    {D U K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUD : U ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {g₀ C δ α : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D)) :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
                           (T₀ * Real.exp (c * |ε| ^ (-a))),
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ R₀ * |ε| ^ b)) ∧
        (∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ K →
            (∀ t ∈ Set.Icc (-T) T,
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t) →
            ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) := by
  by_cases h0 : Fintype.card ι = 0
  · have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hK_eq : K = ∅ :=
      @empty_of_isEmpty_of_isSteepOn ι _ hempty D U K hKU h g₀ C δ α hsteep
    subst hK_eq
    exact nekhoroshev_of_empty
  · by_cases h1 : Fintype.card ι = 1
    · exact nekhoroshev_dim_one hD hU hK hKU hUD h1 hh hsteep hf_per hf_an
    · have hn : 2 ≤ Fintype.card ι := by omega
      exact nekhoroshev_of_forward_confinement hD hU hK hKU hUD hh hsteep hf_per hf_an
        fun h' hh' hsteep' f' hf'_per hf'_an ↦
          nekhoroshev_forward_dim_ge_two hD hU hK hKU hUD hn hh' hsteep' hf'_per hf'_an

end

end Dynamics
