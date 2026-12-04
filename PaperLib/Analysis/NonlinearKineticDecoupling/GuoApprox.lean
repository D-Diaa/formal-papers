/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoLocal
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoHypoTame
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoApproxData
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoMacroPde

/-!
# Global-in-Time Approximate Solutions for the Cutoff Boltzmann Equation

Glues local-in-time `IsGuoApproxPdeSolOn` solutions from `GuoLocal`, iterates across `[0, ∞)`
using the uniform-in-`R` `H^N` decay from `GuoHypoBound`, and applies `GuoHypoTame` and
`GuoApproxData` to construct a global sequence of smooth `thetaR`-cutoff approximate solutions
with uniform `H^N` exponential decay and uniform higher-order `H^m` bounds.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section GlobalApproxGlue

lemma thetaR_radial {d : ℕ} (γ R : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin d))
    (h : ‖w₁‖ = ‖w₂‖) : thetaR γ R w₁ = thetaR γ R w₂ := by
  simp only [thetaR_def, h]

lemma IsGuoApproxPdeSolOn.mono_time {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T₁ T₂ : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : T₁ ≤ T₂) (hs : IsGuoApproxPdeSolOn d γ b θ T₂ h) :
    IsGuoApproxPdeSolOn d γ b θ T₁ h := by
  have hsub : Set.Icc (0 : ℝ) T₁ ⊆ Set.Icc (0 : ℝ) T₂ := Set.Icc_subset_Icc_right hT
  refine ⟨fun t ht ↦ hs.smooth t (hsub ht), fun t ht ↦ hs.enorm_fin t (hsub ht),
    fun t ht ↦ hs.vel_moment t (hsub ht), fun α β ↦ ?_⟩
  obtain ⟨hder, M, hM_l2, hM_bd⟩ := hs.deriv_and_dom α β
  exact ⟨fun t ht x v ↦ (hder t (hsub ht) x v).mono hsub, M, hM_l2,
    fun s hs' x v ↦ hM_bd s (hsub hs') x v⟩

lemma IsGuoApproxPdeSolOn.congr {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {h₁ h₂ : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h₁)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, h₂ t = h₁ t) :
    IsGuoApproxPdeSolOn d γ b θ T h₂ := by
  refine ⟨fun t ht ↦ by rw [heq t ht]; exact hs.smooth t ht,
    fun t ht ↦ by rw [heq t ht]; exact hs.enorm_fin t ht,
    fun t ht ↦ by rw [heq t ht]; exact hs.vel_moment t ht, fun α β ↦ ?_⟩
  obtain ⟨hder, M, hM_l2, hM_bd⟩ := hs.deriv_and_dom α β
  refine ⟨fun t ht x v ↦ ?_, M, hM_l2, fun s hs' x v ↦ ?_⟩
  · have hd' : HasDerivWithinAt (fun s ↦ phasePartialDeriv α β (h₂ s) x v)
        (phasePartialDeriv α β (guoPdeRhs d γ b θ (h₁ t)) x v) (Set.Icc (0 : ℝ) T) t :=
      (hder t ht x v).congr (fun s hs' ↦ by rw [heq s hs']) (by rw [heq t ht])
    rw [heq t ht]
    exact hd'
  · rw [heq s hs']
    exact hM_bd s hs' x v

lemma IsGuoApproxPdeSolOn.glue {d : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T₁ T₂ : ℝ}
    {h₁ h₂ : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hs₁ : IsGuoApproxPdeSolOn d γ b θ T₁ h₁)
    (hs₂ : IsGuoApproxPdeSolOn d γ b θ T₂ h₂)
    (hmatch : h₂ 0 = h₁ T₁) :
    IsGuoApproxPdeSolOn d γ b θ (T₁ + T₂)
      (fun t ↦ if t ≤ T₁ then h₁ t else h₂ (t - T₁)) := by
  have hg_le : ∀ t ≤ T₁, (if t ≤ T₁ then h₁ t else h₂ (t - T₁)) = h₁ t :=
    fun t ht ↦ by simp [ht]
  have hg_ge : ∀ t ≥ T₁,
      (if t ≤ T₁ then h₁ t else h₂ (t - T₁)) = h₂ (t - T₁) := fun t ht ↦ by
    by_cases h : t ≤ T₁
    · have hteq : t = T₁ := le_antisymm h ht
      subst hteq
      simp [hmatch]
    · simp [h]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun α β ↦ ?_⟩
  · by_cases ht1 : t ≤ T₁
    · rw [hg_le t ht1]; exact hs₁.smooth t ⟨ht.1, ht1⟩
    · rw [hg_ge t (le_of_not_ge ht1)]
      exact hs₂.smooth (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  · by_cases ht1 : t ≤ T₁
    · rw [hg_le t ht1]; exact hs₁.enorm_fin t ⟨ht.1, ht1⟩
    · rw [hg_ge t (le_of_not_ge ht1)]
      exact hs₂.enorm_fin (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  · by_cases ht1 : t ≤ T₁
    · rw [hg_le t ht1]; exact hs₁.vel_moment t ⟨ht.1, ht1⟩
    · rw [hg_ge t (le_of_not_ge ht1)]
      exact hs₂.vel_moment (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  · obtain ⟨hder₁, M₁, hM₁_l2, hM₁_bd⟩ := hs₁.deriv_and_dom α β
    obtain ⟨hder₂, M₂, hM₂_l2, hM₂_bd⟩ := hs₂.deriv_and_dom α β
    refine ⟨fun t ht x v ↦ ?_, fun v ↦ Real.sqrt ((M₁ v) ^ 2 + (M₂ v) ^ 2), ?_, ?_⟩
    · have hder₂_shift : ∀ s ∈ Set.Icc T₁ (T₁ + T₂),
          HasDerivWithinAt (fun r ↦ phasePartialDeriv α β (h₂ (r - T₁)) x v)
            (phasePartialDeriv α β (guoPdeRhs d γ b θ (h₂ (s - T₁))) x v)
            (Set.Icc T₁ (T₁ + T₂)) s := fun s hs ↦ by
        have hsub : HasDerivWithinAt (fun r : ℝ ↦ r - T₁) 1
            (Set.Icc T₁ (T₁ + T₂)) s :=
          (hasDerivWithinAt_id s (Set.Icc T₁ (T₁ + T₂))).sub_const T₁
        have hmap : Set.MapsTo (fun r : ℝ ↦ r - T₁)
            (Set.Icc T₁ (T₁ + T₂)) (Set.Icc (0 : ℝ) T₂) :=
          fun r hr ↦ ⟨sub_nonneg.mpr hr.1, sub_le_iff_le_add'.mpr hr.2⟩
        have hcomp := (hder₂ (s - T₁) (hmap hs) x v).comp s hsub hmap
        simpa only [Function.comp_def, mul_one] using hcomp
      rcases lt_trichotomy t T₁ with ht_lt | ht_eq | ht_gt
      · have hsub : Set.Icc (0 : ℝ) (T₁ + T₂) ∩ Set.Iio T₁ ⊆ Set.Icc (0 : ℝ) T₁ :=
          fun s hs ↦ ⟨hs.1.1, hs.2.le⟩
        have h1' : HasDerivWithinAt
            (fun s ↦ phasePartialDeriv α β (if s ≤ T₁ then h₁ s else h₂ (s - T₁)) x v)
            (phasePartialDeriv α β (guoPdeRhs d γ b θ (h₁ t)) x v)
            (Set.Icc (0 : ℝ) (T₁ + T₂) ∩ Set.Iio T₁) t :=
          ((hder₁ t ⟨ht.1, ht_lt.le⟩ x v).mono hsub).congr
            (fun s hs ↦ by rw [hg_le s hs.2.le]) (by rw [hg_le t ht_lt.le])
        rw [hg_le t ht_lt.le]
        exact h1'.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Iio_mem_nhds ht_lt))
      · subst ht_eq
        have hleft : HasDerivWithinAt
            (fun s ↦ phasePartialDeriv α β (if s ≤ t then h₁ s else h₂ (s - t)) x v)
            (phasePartialDeriv α β (guoPdeRhs d γ b θ
              (if t ≤ t then h₁ t else h₂ (t - t))) x v)
            (Set.Icc (0 : ℝ) t) t := by
          have hl : HasDerivWithinAt
              (fun s ↦ phasePartialDeriv α β (if s ≤ t then h₁ s else h₂ (s - t)) x v)
              (phasePartialDeriv α β (guoPdeRhs d γ b θ (h₁ t)) x v)
              (Set.Icc (0 : ℝ) t) t :=
            (hder₁ t ⟨hT₁, le_rfl⟩ x v).congr
              (fun s hs ↦ by rw [hg_le s hs.2]) (by rw [hg_le t le_rfl])
          rw [hg_le t le_rfl]
          exact hl
        have hright : HasDerivWithinAt
            (fun s ↦ phasePartialDeriv α β (if s ≤ t then h₁ s else h₂ (s - t)) x v)
            (phasePartialDeriv α β (guoPdeRhs d γ b θ
              (if t ≤ t then h₁ t else h₂ (t - t))) x v)
            (Set.Icc t (t + T₂)) t := by
          have hr : HasDerivWithinAt
              (fun s ↦ phasePartialDeriv α β (if s ≤ t then h₁ s else h₂ (s - t)) x v)
              (phasePartialDeriv α β (guoPdeRhs d γ b θ (h₂ (t - t))) x v)
              (Set.Icc t (t + T₂)) t :=
            (hder₂_shift t ⟨le_rfl, by linarith⟩).congr
              (fun s hs ↦ by rw [hg_ge s hs.1]) (by rw [hg_ge t le_rfl])
          rw [hg_ge t le_rfl]
          exact hr
        have hun : Set.Icc (0 : ℝ) t ∪ Set.Icc t (t + T₂) =
            Set.Icc (0 : ℝ) (t + T₂) := Set.Icc_union_Icc_eq_Icc hT₁ (by linarith)
        rw [← hun]
        exact hleft.union hright
      · have hsub : Set.Icc (0 : ℝ) (T₁ + T₂) ∩ Set.Ioi T₁ ⊆
            Set.Icc T₁ (T₁ + T₂) := fun s hs ↦ ⟨hs.2.le, hs.1.2⟩
        have h2' : HasDerivWithinAt
            (fun s ↦ phasePartialDeriv α β (if s ≤ T₁ then h₁ s else h₂ (s - T₁)) x v)
            (phasePartialDeriv α β (guoPdeRhs d γ b θ (h₂ (t - T₁))) x v)
            (Set.Icc (0 : ℝ) (T₁ + T₂) ∩ Set.Ioi T₁) t :=
          ((hder₂_shift t ⟨ht_gt.le, ht.2⟩).mono hsub).congr
            (fun s hs ↦ by rw [hg_ge s hs.2.le]) (by rw [hg_ge t ht_gt.le])
        rw [hg_ge t ht_gt.le]
        exact h2'.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Ioi_mem_nhds ht_gt))
    · refine (hM₁_l2.add hM₂_l2).congr (.of_forall fun v ↦ ?_)
      exact (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    · intro s hs x v
      by_cases hs1 : s ≤ T₁
      · rw [hg_le s hs1]
        have hbd := hM₁_bd s ⟨hs.1, hs1⟩ x v
        have hle : M₁ v ≤ Real.sqrt ((M₁ v) ^ 2 + (M₂ v) ^ 2) :=
          Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (M₂ v)])
        exact ⟨hbd.1.trans hle, hbd.2.trans hle⟩
      · have hs_ge : T₁ ≤ s := le_of_not_ge hs1
        rw [hg_ge s hs_ge]
        have hbd := hM₂_bd (s - T₁) ⟨by linarith, by linarith [hs.2]⟩ x v
        have hle : M₂ v ≤ Real.sqrt ((M₁ v) ^ 2 + (M₂ v) ^ 2) :=
          Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (M₁ v)])
        exact ⟨hbd.1.trans hle, hbd.2.trans hle⟩

private structure ApproxStepData (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (R Δt : ℝ)
    (φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) where
  fn : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  zero_eq : fn 0 = φ₀
  sol : IsGuoApproxPdeSolOn d γ b (thetaR γ R) ((k + 1 : ℕ) * Δt) fn
  mom4 : ∀ t ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) * Δt), ∀ α β : Fin d → ℕ, Integrable
    (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β (fn t) q.1 q.2) ^ 2)
    (volume.prod volume)

private lemma approx_step_state_exists {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ δ_loc C₀ C₁ lam₀ : ℝ,
      0 < δ_loc ∧ 1 ≤ C₀ ∧ 0 < C₁ ∧ 0 < lam₀ ∧
      ∀ {R : ℝ}, 0 < R →
      ∀ {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ₀ → (∀ k : ℕ, phaseSobolevENorm k φ₀ < ⊤) →
        (∀ α β : Fin d → ℕ, Integrable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β φ₀ q.1 q.2) ^ 2)
          (volume.prod volume)) →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            φ₀ q.1 q.2 * guoBasis d j q.2) = 0) →
        phaseNormSq d N φ₀ ≤ δ_loc ^ 2 →
        ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
          h 0 = φ₀ ∧
          (∀ T ≥ 0, IsGuoApproxPdeSolOn d γ b (thetaR γ R) T h) ∧
          (∀ t ≥ 0,
            phaseNormSq d N (h t) ≤ C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N φ₀) ∧
          (∀ T ≥ 0,
            IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b N (h s)) volume 0 T ∧
            (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s)) ≤ C₁ * phaseNormSq d N φ₀) := by
  obtain ⟨δ₀, C₀, C₁, lam₀, hδ₀, hC₀, hC₁, hlam₀, hHN⟩ :=
    exists_hypo_H_N_bounds (N := N) hd hN hγ₀ hγ₁ hb
  let M₀ : ℝ := C₀ * δ₀ ^ 2
  have hM₀ : 0 ≤ M₀ := by positivity
  refine ⟨δ₀, C₀, C₁, lam₀, hδ₀, hC₀, hC₁, hlam₀,
    fun {R} hR {φ₀} hφ_sm hφ_fin hφ_mom4 hφ_zero hφ_bd ↦ ?_⟩
  obtain ⟨Δt, hΔt_pos, _, hloc⟩ :=
    exists_local_guoApproxPdeSol (N := N) hd hN hγ₀ hγ₁ hb hR hM₀
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w : EuclideanSpace ℝ (Fin d), |thetaR γ R w| ≤ 1 := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hth_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = ‖w₂‖ → thetaR γ R w₁ = thetaR γ R w₂ := thetaR_radial γ R
  have hp0_mom : phaseNormSq d N φ₀ ≤ M₀ := by
    dsimp only [M₀]
    exact hφ_bd.trans (le_mul_of_one_le_left (sq_nonneg δ₀) hC₀)
  have hbase_ex := hloc hφ_sm hφ_fin hφ_mom4 hp0_mom
  let hbase : ApproxStepData d γ b R Δt φ₀ 0 :=
    ⟨Classical.choose hbase_ex, (Classical.choose_spec hbase_ex).1,
      by simpa only [zero_add, Nat.cast_one, one_mul] using
        (Classical.choose_spec hbase_ex).2.1,
      by simpa only [zero_add, Nat.cast_one, one_mul] using
        (Classical.choose_spec hbase_ex).2.2⟩
  let stepEx : ∀ (k : ℕ) (s : ApproxStepData d γ b R Δt φ₀ k),
      ∃ g : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
        g 0 = s.fn ((k + 1 : ℕ) * Δt) ∧
        IsGuoApproxPdeSolOn d γ b (thetaR γ R) Δt g ∧
        (∀ t ∈ Set.Icc (0 : ℝ) Δt, ∀ α β : Fin d → ℕ, Integrable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β (g t) q.1 q.2) ^ 2)
          (volume.prod volume)) := fun k s ↦ by
    let T_k : ℝ := (k + 1 : ℕ) * Δt
    have hTk_pos : 0 < T_k := by positivity
    have hTk_mem : T_k ∈ Set.Icc (0 : ℝ) T_k := ⟨hTk_pos.le, le_rfl⟩
    have hdecay := hHN hth_m hth_bd hth_rad le_rfl hTk_pos.le s.sol
      (by rw [s.zero_eq]; exact hφ_zero) (by rw [s.zero_eq]; exact hφ_bd)
    have hexp_le : Real.exp (-lam₀ * T_k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hlam₀, hTk_pos])
    have hnorm_Tk : phaseNormSq d N (s.fn T_k) ≤ M₀ := by
      have h1 := hdecay.1 T_k hTk_mem
      rw [s.zero_eq] at h1
      calc phaseNormSq d N (s.fn T_k)
          ≤ C₀ * Real.exp (-lam₀ * T_k) * phaseNormSq d N φ₀ := h1
        _ ≤ C₀ * 1 * δ₀ ^ 2 := mul_le_mul
            (mul_le_mul_of_nonneg_left hexp_le (by linarith))
            hφ_bd (phaseNormSq_nonneg _ _ _) (by positivity)
        _ = M₀ := by simp [M₀]
    exact hloc (s.sol.smooth T_k hTk_mem) (s.sol.enorm_fin T_k hTk_mem)
      (s.mom4 T_k hTk_mem) hnorm_Tk
  let stepFn : ∀ k : ℕ, ApproxStepData d γ b R Δt φ₀ k →
      ApproxStepData d γ b R Δt φ₀ (k + 1) := fun k s ↦ by
    let T_k : ℝ := (k + 1 : ℕ) * Δt
    have hTk_pos : 0 < T_k := by positivity
    let g := Classical.choose (stepEx k s)
    have hg := Classical.choose_spec (stepEx k s)
    let fn' : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t ↦ if t ≤ T_k then s.fn t else g (t - T_k)
    have hT_eq : T_k + Δt = ((k + 1 + 1 : ℕ) : ℝ) * Δt := by
      dsimp only [T_k]; push_cast; ring
    refine ⟨fn', ?_, ?_, ?_⟩
    · simp [fn', hTk_pos.le, s.zero_eq]
    · rw [← hT_eq]
      exact s.sol.glue hTk_pos.le hΔt_pos.le hg.2.1 hg.1
    · intro t ht α β
      by_cases ht1 : t ≤ T_k
      · simp only [fn', ite_eq_left_iff.mpr (fun h ↦ (h ht1).elim)]
        exact s.mom4 t ⟨ht.1, ht1⟩ α β
      · have hgt : T_k < t := lt_of_not_ge ht1
        simp only [fn', ite_eq_right_iff.mpr (fun h ↦ (ht1 h).elim)]
        exact hg.2.2 (t - T_k) ⟨by linarith, by rw [← hT_eq] at ht; linarith [ht.2]⟩ α β
  let seq : ∀ k : ℕ, ApproxStepData d γ b R Δt φ₀ k := Nat.rec hbase stepFn
  have hstep_agree : ∀ k {t : ℝ}, t ≤ (k + 1 : ℕ) * Δt →
      (seq (k + 1)).fn t = (seq k).fn t := fun k {t} ht ↦ by
    change (stepFn k (seq k)).fn t = (seq k).fn t
    have ht' : t ≤ ((k : ℝ) + 1) * Δt := by push_cast at ht; exact ht
    simp only [stepFn, Nat.cast_add, Nat.cast_one, ite_eq_left_iff]
    exact fun h ↦ (h ht').elim
  have hagree : ∀ k m : ℕ, k ≤ m → ∀ {t : ℝ}, t ≤ (k + 1 : ℕ) * Δt →
      (seq m).fn t = (seq k).fn t := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0; exact fun _ _ ↦ rfl
    | succ m ih =>
      intro t ht
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
        have ht' : t ≤ (m + 1 : ℕ) * Δt := by
          refine ht.trans (mul_le_mul_of_nonneg_right ?_ hΔt_pos.le)
          exact_mod_cast Nat.add_le_add_right hkm' 1
        rw [hstep_agree m ht', ih hkm' ht]
  let h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t ↦ (seq (Nat.floor (max t 0 / Δt))).fn t
  have h_eq_seq : ∀ K : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) ((K + 1 : ℕ) * Δt),
      h t = (seq K).fn t := by
    intro K t ht
    let k₀ : ℕ := Nat.floor (max t 0 / Δt)
    change (seq k₀).fn t = (seq K).fn t
    rcases le_or_gt k₀ K with hk | hk
    · have hlt : max t 0 / Δt < (k₀ + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have ht_le : t ≤ (k₀ + 1 : ℕ) * Δt := by
        have h1 : t / Δt < (k₀ + 1 : ℕ) := by
          simpa [max_eq_left ht.1] using hlt
        exact ((div_lt_iff₀ hΔt_pos).mp h1).le
      exact (hagree k₀ K hk ht_le).symm
    · exact hagree K k₀ hk.le ht.2
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((0 + 1 : ℕ) * Δt) :=
      ⟨le_rfl, by positivity⟩
    rw [h_eq_seq 0 0 h0_mem, (seq 0).zero_eq]
  · intro T hT
    let K : ℕ := Nat.floor (T / Δt)
    have hTK : T ≤ (K + 1 : ℕ) * Δt := by
      have h1 : T / Δt < (K + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact ((div_lt_iff₀ hΔt_pos).mp h1).le
    have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Icc (0 : ℝ) ((K + 1 : ℕ) * Δt) :=
      Set.Icc_subset_Icc_right hTK
    exact ((seq K).sol.mono_time hTK).congr fun t ht ↦ h_eq_seq K t (hsub ht)
  · intro t ht
    let K : ℕ := Nat.floor (t / Δt)
    have htK : t ≤ (K + 1 : ℕ) * Δt := by
      have h1 : t / Δt < (K + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact ((div_lt_iff₀ hΔt_pos).mp h1).le
    have hTK_nn : 0 ≤ (K + 1 : ℕ) * Δt := by positivity
    have hdecay := hHN hth_m hth_bd hth_rad le_rfl hTK_nn (seq K).sol
      (by rw [(seq K).zero_eq]; exact hφ_zero) (by rw [(seq K).zero_eq]; exact hφ_bd)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) ((K + 1 : ℕ) * Δt) := ⟨ht, htK⟩
    rw [h_eq_seq K t ht_mem]
    simpa only [(seq K).zero_eq] using hdecay.1 t ht_mem
  · intro T hT
    let K : ℕ := Nat.floor (T / Δt)
    have hTK : T ≤ (K + 1 : ℕ) * Δt := by
      have h1 : T / Δt < (K + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact ((div_lt_iff₀ hΔt_pos).mp h1).le
    have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Icc (0 : ℝ) ((K + 1 : ℕ) * Δt) :=
      Set.Icc_subset_Icc_right hTK
    have hsolT := ((seq K).sol.mono_time hTK).congr fun t ht ↦ h_eq_seq K t (hsub ht)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((0 + 1 : ℕ) * Δt) :=
      ⟨le_rfl, by positivity⟩
    have hh0_eq : h 0 = φ₀ := by rw [h_eq_seq 0 0 h0_mem, (seq 0).zero_eq]
    have hdecay := hHN hth_m hth_bd hth_rad le_rfl hT hsolT
      (by rw [hh0_eq]; exact hφ_zero) (by rw [hh0_eq]; exact hφ_bd)
    simpa only [hh0_eq] using hdecay.2

private lemma integrable_mom4_of_smooth_compact {d : ℕ}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sm : IsPhaseSmooth d ∞ f)
    {R₀ : ℝ} (hf_supp : ∀ x v, R₀ < ‖v‖ → f x v = 0) :
    ∀ α β : Fin d → ℕ, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β f q.1 q.2) ^ 2)
      (volume.prod volume) := fun α β ↦ by
  have hcont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α β f q.1 q.2) ^ 2) :=
    ((continuous_const.add continuous_norm).pow 4).comp continuous_snd |>.mul
      ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β hf_sm.of_infty).continuous.pow 2)
  refine integrable_of_vanish_outside_ball
    (F := fun x v ↦ (1 + ‖v‖) ^ 4 * (phasePartialDeriv α β f x v) ^ 2) (R0 := R₀) hcont
    fun x v hv ↦ ?_
  rw [phasePartialDeriv_vanish_outside_ball α β hf_supp x v hv]
  ring

theorem exists_approx_boltzmann_seq {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {m : ℕ} (hm : N ≤ m) :
    ∃ δN C₀ C₁ lam₀ : ℝ, 0 < δN ∧ 1 ≤ C₀ ∧ 0 < C₁ ∧ 0 < lam₀ ∧
      ∀ {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsVillaniGuoInitialPerturbation N δN h₀ →
        ∃ (B_m : ℝ)
          (h0S : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
          (hSeq : ℕ → ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
          0 ≤ B_m ∧
          (∀ n : ℕ, hSeq n 0 = h0S n) ∧
          (∀ (n : ℕ) (T : ℝ), 0 ≤ T →
            IsGuoApproxPdeSolOn d γ b (thetaR γ ((n : ℝ) + 1)) T (hSeq n)) ∧
          (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
            phaseNormSq d N (hSeq n t) ≤
              C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h0S n)) ∧
          (∀ (n : ℕ) (T : ℝ), 0 ≤ T →
            IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b N (hSeq n s)) volume 0 T ∧
            (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (hSeq n s)) ≤
              C₁ * phaseNormSq d N (h0S n)) ∧
          (∀ (n : ℕ) (t : ℝ), 0 ≤ t → phaseNormSq d m (hSeq n t) ≤ B_m) ∧
          (∀ k : ℕ, Tendsto (fun n ↦ phaseNormSq d k (fun x v ↦ h0S n x v - h₀ x v))
            atTop (nhds 0)) ∧
          (∀ k : ℕ, Tendsto (fun n ↦ phaseNormSq d k (h0S n))
            atTop (nhds (phaseNormSq d k h₀))) ∧
          (∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x v,
            |phasePartialDeriv α β (h0S n) x v - phasePartialDeriv α β h₀ x v| ≤ ε) := by
  obtain ⟨δ_loc, C₀, C₁, lam₀, hδ_loc, hC₀, hC₁, hlam₀, hstep⟩ :=
    approx_step_state_exists (N := N) hd hN hγ₀ hγ₁ hb
  obtain ⟨δ_tame, Bm_fn, _, hδ_tame, hmono_m, hnn_m, hTame⟩ :=
    exists_hypo_tame_bounds hd hN hm hγ₀ hγ₁ hb
  let δ_eff : ℝ := min δ_loc δ_tame
  have hδ_eff : 0 < δ_eff := lt_min hδ_loc hδ_tame
  let δN : ℝ := δ_eff / 2
  have hδN : 0 < δN := half_pos hδ_eff
  refine ⟨δN, C₀, C₁, lam₀, hδN, hC₀, hC₁, hlam₀, fun {h₀} hh₀ ↦ ?_⟩
  have hh₀_sm : IsPhaseSmooth d ∞ h₀ := hh₀.2.1
  have hh₀_fin : ∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤ := hh₀.2.2.2.2.2.2.2.2.1
  have hh₀_eb : phaseSobolevENorm N h₀ ≤ ENNReal.ofReal δN := hh₀.2.2.2.2.2.2.2.2.2
  have hh₀_l2 : ∀ p ∈ phaseMultiIndices d N, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h₀ q.1 q.2) ^ 2) (volume.prod volume) := fun p _ ↦
    integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top hh₀_sm.of_infty (hh₀_fin N)
      (mem_phaseMultiIndices.mp ‹_›)
  have hh₀_sob : phaseSobolevNorm N h₀ ≤ δN := by
    simpa only [phaseSobolevNorm_def] using ENNReal.toReal_le_of_le_ofReal hδN.le hh₀_eb
  have hh₀_sq : phaseNormSq d N h₀ ≤ δN ^ 2 := by
    have h1 := (phaseNormSq_le_phaseSobolevNorm_sq hh₀_sm.of_infty hh₀_l2).1
    have h2 : (phaseSobolevNorm N h₀) ^ 2 ≤ δN ^ 2 :=
      sq_le_sq' (by linarith [phaseSobolevNorm_nonneg N h₀]) hh₀_sob
    exact h1.trans h2
  obtain ⟨h0Seq, hseq_sm, hseq_supp, hseq_fin, hseq_zero, hdiff_lim, hnorm_lim, hpt_unif⟩ :=
    exists_compact_smooth_approx_initial_data hd hh₀
  have hδ_lt : δN ^ 2 < δ_eff ^ 2 := by
    have h1 : δN < δ_eff := by dsimp only [δN]; linarith
    exact sq_lt_sq' (by linarith) h1
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_atTop.mp (hnorm_lim N)) (δ_eff ^ 2 - δN ^ 2) (by linarith)
  let h0S : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ h0Seq (n + N₀)
  have hh0S_bd : ∀ n, phaseNormSq d N (h0S n) ≤ δ_eff ^ 2 := fun n ↦ by
    have hd_lt := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    rw [Real.dist_eq, abs_lt] at hd_lt
    linarith [hd_lt.2, hh₀_sq]
  have hstep_ex : ∀ n : ℕ,
      ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      h 0 = h0S n ∧
      (∀ T ≥ 0, IsGuoApproxPdeSolOn d γ b (thetaR γ ((n : ℝ) + 1)) T h) ∧
      (∀ t ≥ 0,
        phaseNormSq d N (h t) ≤ C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h0S n)) ∧
      (∀ T ≥ 0,
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b N (h s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s)) ≤
          C₁ * phaseNormSq d N (h0S n)) :=
    fun n ↦ by
    obtain ⟨R₀, _, hR₀⟩ := hseq_supp (n + N₀)
    exact hstep (R := (n : ℝ) + 1) (by positivity) (hseq_sm (n + N₀)) (hseq_fin (n + N₀))
      (integrable_mom4_of_smooth_compact (hseq_sm (n + N₀)) hR₀) (hseq_zero (n + N₀))
      ((hh0S_bd n).trans (sq_le_sq' (by linarith [min_le_left δ_loc δ_tame])
        (min_le_left δ_loc δ_tame)))
  let hSeq : ℕ → ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ Classical.choose (hstep_ex n)
  have hSeq_spec : ∀ n, hSeq n 0 = h0S n ∧
      (∀ T ≥ 0, IsGuoApproxPdeSolOn d γ b (thetaR γ ((n : ℝ) + 1)) T (hSeq n)) ∧
      (∀ t ≥ 0, phaseNormSq d N (hSeq n t) ≤
        C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h0S n)) ∧
      (∀ T ≥ 0,
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b N (hSeq n s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (hSeq n s)) ≤
          C₁ * phaseNormSq d N (h0S n)) :=
    fun n ↦ Classical.choose_spec (hstep_ex n)
  obtain ⟨N_m, hNm⟩ := (Metric.tendsto_atTop.mp (hnorm_lim m)) 1 zero_lt_one
  let M_init : ℝ := phaseNormSq d m h₀ + 1
  have hMinit_nn : 0 ≤ M_init := add_nonneg (phaseNormSq_nonneg d m h₀) zero_le_one
  let B_init : ℝ :=
    (Finset.range (N_m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N_m)⟩
      (fun k ↦ phaseNormSq d m (h0Seq k))
  let B_sup : ℝ := max M_init B_init
  have hBsup_nn : 0 ≤ B_sup := le_max_of_le_left hMinit_nn
  have h0S_m_le : ∀ n, phaseNormSq d m (h0S n) ≤ B_sup := fun n ↦ by
    by_cases hn : n + N₀ < N_m + 1
    · exact (Finset.le_sup' (fun k ↦ phaseNormSq d m (h0Seq k))
        (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have hge : N_m ≤ n + N₀ := by omega
      have hd_lt := hNm (n + N₀) hge
      rw [Real.dist_eq, abs_lt] at hd_lt
      exact (by linarith [hd_lt.2] : phaseNormSq d m (h0S n) ≤ M_init).trans (le_max_left _ _)
  let B_m : ℝ := Bm_fn B_sup
  have hBm_nn : 0 ≤ B_m := (hnn_m B_sup hBsup_nn).1
  refine ⟨B_m, h0S, hSeq, hBm_nn, fun n ↦ (hSeq_spec n).1,
    fun n T hT ↦ (hSeq_spec n).2.1 T hT, fun n t ht ↦ (hSeq_spec n).2.2.1 t ht,
    fun n T hT ↦ (hSeq_spec n).2.2.2 T hT,
    fun n t ht ↦ ?_, fun k ↦ (hdiff_lim k).comp (tendsto_add_atTop_nat N₀),
    fun k ↦ (hnorm_lim k).comp (tendsto_add_atTop_nat N₀), fun α β ε hε ↦ ?_⟩
  · have hth_m : Measurable (thetaR (d := d) γ ((n : ℝ) + 1)) :=
      measurable_thetaR γ ((n : ℝ) + 1)
    have hth_bd : ∀ w : EuclideanSpace ℝ (Fin d),
        |thetaR γ ((n : ℝ) + 1) w| ≤ 1 := fun w ↦ by
      rw [abs_of_nonneg (thetaR_nonneg γ ((n : ℝ) + 1) w)]
      exact thetaR_le_one hγ₀ ((n : ℝ) + 1) w
    have hth_rad : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
        ‖w₁‖ = ‖w₂‖ →
          thetaR γ ((n : ℝ) + 1) w₁ = thetaR γ ((n : ℝ) + 1) w₂ :=
      thetaR_radial γ ((n : ℝ) + 1)
    have htame_n := hTame hth_m hth_bd hth_rad le_rfl ht ((hSeq_spec n).2.1 t ht)
      (by rw [(hSeq_spec n).1]; exact hseq_zero (n + N₀))
      (by
        rw [(hSeq_spec n).1]
        exact (hh0S_bd n).trans (sq_le_sq' (by linarith [min_le_right δ_loc δ_tame])
          (min_le_right δ_loc δ_tame)))
    have hle := htame_n.1 t ⟨ht, le_rfl⟩
    rw [(hSeq_spec n).1] at hle
    exact hle.trans (hmono_m _ _ (phaseNormSq_nonneg d m _) (h0S_m_le n)).1
  · obtain ⟨N₁, hN₁⟩ := hpt_unif α β ε hε
    exact ⟨N₁, fun n hn x v ↦ hN₁ (n + N₀) (hn.trans (Nat.le_add_right n N₀)) x v⟩

end GlobalApproxGlue

end MeasureTheory
