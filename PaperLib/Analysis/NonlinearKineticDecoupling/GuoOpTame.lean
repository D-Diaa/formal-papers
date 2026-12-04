/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoOpBounds

/-!
# Duhamel Forcing Persistence and Tame Higher-Order `Γ_{θ_R}` Estimates

1. `isDuhamelForcing_guoGammaWith` and `isDuhamelForcing_guoLinearK`: persistence of
   `IsDuhamelForcing` on `[0, T]` under `guoGammaWith` and `guoLinearK` given uniform-in-time
   pointwise derivative bounds.
2. `exists_phase_guoGamma_thetaR_tame_l2` and `exists_phase_guoGamma_thetaR_tame_nuInv`: tame
   `H^m` (`m ≥ N + 1`, `N ≥ d + 2`) bilinear bounds for `guoGammaWith d γ b (thetaR γ R)` that
   are linear in `‖·‖_{H^m}` once `‖·‖_{H^N}` and `‖·‖_{H^{m-1}}` are controlled.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section DuhamelForcingOps

variable {d : ℕ}

private lemma continuous_list_map_sum {ι α : Type*} [TopologicalSpace α]
    (L : List ι) (f : ι → α → ℝ) (hf : ∀ t ∈ L, Continuous (f t)) :
    Continuous (fun p : α ↦ (L.map fun t ↦ f t p).sum) := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons hdL tlL ihL =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf hdL (List.mem_cons_self ..)).add
      (ihL fun t ht ↦ hf t (List.mem_cons_of_mem _ ht))

private lemma hasPhaseBoundedDerivs_of_unif_bound {T : ℝ}
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsDuhamelForcing d T G)
    (hG_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (G s) x v| ≤ C)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    HasPhaseBoundedDerivs d k (G s) := by
  refine ⟨(hG.smooth s hs).of_infty, fun α β hord ↦ ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := hG_bd k
  exact ⟨C, hC_nn, fun x v ↦ hC s hs α β hord x v⟩

lemma isDuhamelForcing_guoGammaWith (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ) {T : ℝ}
    {G H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsDuhamelForcing d T G) (hH : IsDuhamelForcing d T H)
    (hG_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (G s) x v| ≤ C)
    (hH_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (H s) x v| ≤ C) :
    IsDuhamelForcing d T (fun s x v ↦ guoGammaWith d γ b θ (G s x) (H s x) v) := by
  refine ⟨fun s hs ↦ fun x₀ ↦ contDiff_infty.mpr fun k ↦
      isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd k
        (hasPhaseBoundedDerivs_of_unif_bound hG hG_bd (2 * k) hs)
        (hasPhaseBoundedDerivs_of_unif_bound hH hH_bd (2 * k) hs) x₀,
    fun α β ↦ ?_⟩
  have hcont_op : ∀ (a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)),
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        a p.1 p.2) →
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        b₀ p.1 p.2) →
      ∀ (f₁ : EuclideanSpace ℝ (Fin d) → ℝ), HasQMDecay d f₁ →
      ∀ (α₁ β₁ α₂ β₂ : Fin d → ℕ),
      Continuous (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁
          (phasePartialDeriv α₁ β₁ (G p.1.1))
          (phasePartialDeriv α₂ β₂ (H p.1.1)) p.2.1 p.2.2) := by
    intro a b₀ ha_c hb_c f₁ hf₁ α₁ β₁ α₂ β₂
    obtain ⟨M1, hM1_nn, hM1⟩ := hG_bd (∑ i, α₁ i + ∑ i, β₁ i)
    obtain ⟨M2, hM2_nn, hM2⟩ := hH_bd (∑ i, α₂ i + ∑ i, β₂ i)
    exact continuous_guoGammaPhaseShiftOp_param (P := Set.Icc (0 : ℝ) T) hd hγ₀ hγ₁
      (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
      hθ_m hθ_bd ha_c hb_c hf₁ (hG.cont_deriv α₁ β₁) (hH.cont_deriv α₂ β₂)
      hM1_nn hM2_nn (fun s x v ↦ hM1 s.1 s.2 α₁ β₁ le_rfl x v)
      (fun s x v ↦ hM2 s.1 s.2 α₂ β₂ le_rfl x v)
  have hcont_op_swap : ∀ (a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)),
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        a p.1 p.2) →
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        b₀ p.1 p.2) →
      ∀ (f₁ : EuclideanSpace ℝ (Fin d) → ℝ), HasQMDecay d f₁ →
      ∀ (α₁ β₁ α₂ β₂ : Fin d → ℕ),
      Continuous (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ a b₀ f₁
          (phasePartialDeriv α₁ β₁ (H p.1.1))
          (phasePartialDeriv α₂ β₂ (G p.1.1)) p.2.1 p.2.2) := by
    intro a b₀ ha_c hb_c f₁ hf₁ α₁ β₁ α₂ β₂
    obtain ⟨M1, hM1_nn, hM1⟩ := hH_bd (∑ i, α₁ i + ∑ i, β₁ i)
    obtain ⟨M2, hM2_nn, hM2⟩ := hG_bd (∑ i, α₂ i + ∑ i, β₂ i)
    exact continuous_guoGammaPhaseShiftOp_param (P := Set.Icc (0 : ℝ) T) hd hγ₀ hγ₁
      (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
      hθ_m hθ_bd ha_c hb_c hf₁ (hH.cont_deriv α₁ β₁) (hG.cont_deriv α₂ β₂)
      hM1_nn hM2_nn (fun s x v ↦ hM1 s.1 s.2 α₁ β₁ le_rfl x v)
      (fun s x v ↦ hM2 s.1 s.2 α₂ β₂ le_rfl x v)
  have hcont_gamma_pair : ∀ (α₁ β₁ α₂ β₂ : Fin d → ℕ),
      Continuous (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        guoGammaWith d γ b θ
          (phasePartialDeriv α₁ β₁ (G p.1.1) p.2.1)
          (phasePartialDeriv α₂ β₂ (H p.1.1) p.2.1) p.2.2) := by
    intro α₁ β₁ α₂ β₂
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        guoGammaWith d γ b θ
          (phasePartialDeriv α₁ β₁ (G p.1.1) p.2.1)
          (phasePartialDeriv α₂ β₂ (H p.1.1) p.2.1) p.2.2) =
        fun p ↦ (1 / 2 : ℝ) *
          ((guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              (fun w ↦ Real.sqrt (standardMaxwellian d w))
              (phasePartialDeriv α₁ β₁ (G p.1.1))
              (phasePartialDeriv α₂ β₂ (H p.1.1)) p.2.1 p.2.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              (fun w ↦ Real.sqrt (standardMaxwellian d w))
              (phasePartialDeriv α₁ β₁ (G p.1.1))
              (phasePartialDeriv α₂ β₂ (H p.1.1)) p.2.1 p.2.2) +
           (guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              (fun w ↦ Real.sqrt (standardMaxwellian d w))
              (phasePartialDeriv α₂ β₂ (H p.1.1))
              (phasePartialDeriv α₁ β₁ (G p.1.1)) p.2.1 p.2.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              (fun w ↦ Real.sqrt (standardMaxwellian d w))
              (phasePartialDeriv α₂ β₂ (H p.1.1))
              (phasePartialDeriv α₁ β₁ (G p.1.1)) p.2.1 p.2.2)) := by
      ext p
      have hG0 := (hasPhaseBoundedDerivs_of_unif_bound hG hG_bd
        (0 + (∑ i, α₁ i + ∑ i, β₁ i) + 1) p.1.2).phasePartialDeriv_bdd α₁ β₁
      have hH0 := (hasPhaseBoundedDerivs_of_unif_bound hH hH_bd
        (0 + (∑ i, α₂ i + ∑ i, β₂ i) + 1) p.1.2).phasePartialDeriv_bdd α₂ β₂
      rw [guoGammaWith_def,
        guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hG0 hH0,
        guoGammaRawWith_eq_phaseShift hd hγ₀ hγ₁ hb hθ_m hθ_bd hH0 hG0]
      ring
    rw [heq]
    have hf1 := hasQMDecay_sqrt_standardMaxwellian d
    have hg1 := hcont_op (gainShiftA d) (gainShiftB d)
      (continuous_gainShiftA d) (continuous_gainShiftB d) _ hf1 α₁ β₁ α₂ β₂
    have hl1 := hcont_op (lossShiftA d) (lossShiftB d)
      (continuous_lossShiftA d) (continuous_lossShiftB d) _ hf1 α₁ β₁ α₂ β₂
    have hg2 := hcont_op_swap (gainShiftA d) (gainShiftB d)
      (continuous_gainShiftA d) (continuous_gainShiftB d) _ hf1 α₂ β₂ α₁ β₁
    have hl2 := hcont_op_swap (lossShiftA d) (lossShiftB d)
      (continuous_lossShiftA d) (continuous_lossShiftB d) _ hf1 α₂ β₂ α₁ β₁
    exact continuous_const.mul ((hg1.sub hl1).add (hg2.sub hl2))
  by_cases hm0 : ∑ i, α i + ∑ i, β i = 0
  · have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα0; subst hβ0
    simpa [phasePartialDeriv_zero_zero] using hcont_gamma_pair 0 0 0 0
  · have hm_pos : 1 ≤ ∑ i, α i + ∑ i, β i := Nat.pos_of_ne_zero hm0
    obtain ⟨L, _, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α β hm_pos
    let k_ord : ℕ := 2 * (∑ i, α i + ∑ i, β i + 1)
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (G p.1.1 y) (H p.1.1 y) w)
          p.2.1 p.2.2) =
        fun p ↦
          guoGammaWith d γ b θ
            (phasePartialDeriv α β (G p.1.1) p.2.1) (H p.1.1 p.2.1) p.2.2 +
          guoGammaWith d γ b θ
            (G p.1.1 p.2.1) (phasePartialDeriv α β (H p.1.1) p.2.1) p.2.2 +
          (1 / 2 : ℝ) * ((L.map fun t ↦
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv t.2.1.1 t.2.1.2 (G p.1.1))
              (phasePartialDeriv t.2.2.1 t.2.2.2 (H p.1.1)) p.2.1 p.2.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv t.2.1.1 t.2.1.2 (G p.1.1))
              (phasePartialDeriv t.2.2.1 t.2.2.2 (H p.1.1)) p.2.1 p.2.2).sum +
          (L.map fun t ↦
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv t.2.1.1 t.2.1.2 (H p.1.1))
              (phasePartialDeriv t.2.2.1 t.2.2.2 (G p.1.1)) p.2.1 p.2.2 -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv t.2.1.1 t.2.1.2 (H p.1.1))
              (phasePartialDeriv t.2.2.1 t.2.2.2 (G p.1.1)) p.2.1 p.2.2).sum) := by
      ext p
      exact hL_eq hd hγ₀ hγ₁ hb hθ_m hθ_bd
        (hasPhaseBoundedDerivs_of_unif_bound hG hG_bd k_ord p.1.2)
        (hasPhaseBoundedDerivs_of_unif_bound hH hH_bd k_ord p.1.2) p.2.1 p.2.2
    rw [heq]
    have hc1 := hcont_gamma_pair α β 0 0
    have hc2 := hcont_gamma_pair 0 0 α β
    simp only [phasePartialDeriv_zero_zero] at hc1 hc2
    have hM_qm := hasQMDecay_sqrt_standardMaxwellian d
    have hlistL := continuous_list_map_sum L
      (fun t (p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 (G p.1.1))
          (phasePartialDeriv t.2.2.1 t.2.2.2 (H p.1.1)) p.2.1 p.2.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 (G p.1.1))
          (phasePartialDeriv t.2.2.1 t.2.2.2 (H p.1.1)) p.2.1 p.2.2)
      fun t _ ↦
        (hcont_op (gainShiftA d) (gainShiftB d) (continuous_gainShiftA d)
          (continuous_gainShiftB d) _ (hM_qm.velOnlyMultiDeriv t.1)
          t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2).sub
        (hcont_op (lossShiftA d) (lossShiftB d) (continuous_lossShiftA d)
          (continuous_lossShiftB d) _ (hM_qm.velOnlyMultiDeriv t.1)
          t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
    have hlistR := continuous_list_map_sum L
      (fun t (p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 (H p.1.1))
          (phasePartialDeriv t.2.2.1 t.2.2.2 (G p.1.1)) p.2.1 p.2.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 (H p.1.1))
          (phasePartialDeriv t.2.2.1 t.2.2.2 (G p.1.1)) p.2.1 p.2.2)
      fun t _ ↦
        (hcont_op_swap (gainShiftA d) (gainShiftB d) (continuous_gainShiftA d)
          (continuous_gainShiftB d) _ (hM_qm.velOnlyMultiDeriv t.1)
          t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2).sub
        (hcont_op_swap (lossShiftA d) (lossShiftB d) (continuous_lossShiftA d)
          (continuous_lossShiftB d) _ (hM_qm.velOnlyMultiDeriv t.1)
          t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
    exact (hc1.add hc2).add (continuous_const.mul (hlistL.add hlistR))

lemma isDuhamelForcing_guoLinearK (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) {T : ℝ}
    {H : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsDuhamelForcing d T H)
    (hH_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (H s) < ⊤)
    (hH_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α β : Fin d → ℕ,
        ∑ i, α i + ∑ i, β i ≤ k → ∀ x v, |phasePartialDeriv α β (H s) x v| ≤ C) :
    IsDuhamelForcing d T (fun s x v ↦ guoLinearK d γ b (H s x) v) := by
  refine ⟨fun s hs ↦
      isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb (hH.smooth s hs) (hH_fin s hs),
    fun α β ↦ ?_⟩
  have hKS_cont : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ),
      HasQMDecay d f₁ → HasQMDecay d f₂ →
      ∀ (α' β' : Fin d → ℕ),
      Continuous (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        guoKSplit d γ b f₁ f₂ (phasePartialDeriv α' β' (H p.1.1) p.2.1) p.2.2) := by
    intro f₁ f₂ hf₁ hf₂ α' β'
    obtain ⟨M', hM'_nn, hM'⟩ := hH_bd (∑ i, α' i + ∑ i, β' i)
    have hf2_bd := hasBoundedVelDerivs_of_hasQMDecay hf₂
    obtain ⟨M2, hM2_nn, hM2⟩ := hf2_bd.2 0
    have hf2_c : Continuous (fun p : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ f₂ p.2.2) :=
      hf₂.1.continuous.comp (continuous_snd.comp continuous_snd)
    have hf2_b : ∀ (_ : Set.Icc (0 : ℝ) T) (_ : UnitAddTorus (Fin d)) v, |f₂ v| ≤ M2 :=
      fun _ _ v ↦ by simpa [velOnlyMultiDeriv_zero] using hM2 v
    let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) := fun w uω ↦ w - (inner ℝ w uω) • uω
    let b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) := fun w uω ↦ (inner ℝ w uω) • uω
    have ha_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        a p.1 p.2) :=
      continuous_fst.sub ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul
        continuous_snd)
    have hb_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        b₀ p.1 p.2) :=
      (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul continuous_snd
    have hθ_m : Measurable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) := measurable_const
    have hθ_b : ∀ w : EuclideanSpace ℝ (Fin d), |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
    have hW_c := hH.cont_deriv α' β'
    have hW_b : ∀ (s : Set.Icc (0 : ℝ) T) x v,
        |phasePartialDeriv α' β' (H s.1) x v| ≤ M' :=
      fun s x v ↦ hM' s.1 s.2 α' β' le_rfl x v
    have hcg := continuous_guoGammaPhaseShiftOp_param (P := Set.Icc (0 : ℝ) T) hd hγ₀ hγ₁
      (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
      hθ_m hθ_b ha_c hb_c hf₁ hf2_c hW_c hM2_nn hM'_nn hf2_b hW_b
    have hcs := continuous_guoGammaPhaseShiftOp_param (P := Set.Icc (0 : ℝ) T) hd hγ₀ hγ₁
      (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
      hθ_m hθ_b hb_c ha_c hf₁ hf2_c hW_c hM2_nn hM'_nn hf2_b hW_b
    have hc1 := continuous_guoK1Split_param (P := Set.Icc (0 : ℝ) T) hγ₀ hγ₁ b hf₁ hf₂
      hW_c hM'_nn hW_b
    have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        guoKSplit d γ b f₁ f₂ (phasePartialDeriv α' β' (H p.1.1) p.2.1) p.2.2) =
        fun p ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) a b₀
            f₁ (fun _ w ↦ f₂ w) (phasePartialDeriv α' β' (H p.1.1)) p.2.1 p.2.2 +
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) b₀ a
            f₁ (fun _ w ↦ f₂ w) (phasePartialDeriv α' β' (H p.1.1)) p.2.1 p.2.2 -
          guoK1Split d γ b f₁ f₂ (phasePartialDeriv α' β' (H p.1.1) p.2.1) p.2.2 := by
      ext p
      have hp_bd := hasBoundedVelDerivs_phasePartialDeriv
        (hH.smooth p.1.1 p.1.2) (hH_fin p.1.1 p.1.2) α' β' p.2.1
      rw [guoKSplit_def,
        guoK2GainSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
          (symCutoffProfile_integrableOn hb) hf₁ hf2_bd hp_bd,
        guoK2StarSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
          (symCutoffProfile_integrableOn hb) hf₁ hf2_bd hp_bd]
      simp only [guoGammaPhaseShiftOp_def, guoTripleShiftOp_def, mul_one, a, b₀]
    rw [heq]
    exact (hcg.add hcs).sub hc1
  obtain ⟨L_K, _, hL_K_eq⟩ := exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β
  have hM_qm := hasQMDecay_sqrt_standardMaxwellian d
  have heq : (fun p : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H p.1.1 y) w) p.2.1 p.2.2) =
      fun p ↦
        guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (phasePartialDeriv α β (H p.1.1) p.2.1) p.2.2 +
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 (H p.1.1) p.2.1) p.2.2).sum := by
    ext p
    rw [phasePartialDeriv_guoLinearK_vel_eq hd hγ₀ hγ₁ hb α β
      (hH.smooth p.1.1 p.1.2) (hH_fin p.1.1 p.1.2) p.2.1 p.2.2]
    have hK_split : guoLinearK d γ b (phasePartialDeriv α 0 (H p.1.1) p.2.1) =
        guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (phasePartialDeriv α 0 (H p.1.1) p.2.1) := by
      ext w; exact (guoKSplit_sqrt_maxwellian d γ b _ w).symm
    have hbd_α0 := hasBoundedVelDerivs_phasePartialDeriv
      (hH.smooth p.1.1 p.1.2) (hH_fin p.1.1 p.1.2) α 0 p.2.1
    have hvel_eq : ∀ (q : Fin d → ℕ) (w : EuclideanSpace ℝ (Fin d)),
        velOnlyMultiDeriv q (phasePartialDeriv α 0 (H p.1.1) p.2.1) w =
          phasePartialDeriv α q (H p.1.1) p.2.1 w := by
      intro q w
      have hcomp := phasePartialDeriv_comp_phasePartialDeriv 0 q α 0
        ((hH.smooth p.1.1 p.1.2).of_infty (k := ∑ i, (0 : Fin d → ℕ) i + ∑ i, q i +
          (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1))
      simp only [zero_add, add_zero] at hcomp
      rw [velOnlyMultiDeriv_eq_phasePartialDeriv q _ p.2.1 w, hcomp]
    rw [hK_split, hL_K_eq hM_qm hM_qm hbd_α0 p.2.2]
    have hmain_eq : phasePartialDeriv α β (H p.1.1) p.2.1 =
        velOnlyMultiDeriv β (phasePartialDeriv α 0 (H p.1.1) p.2.1) := by
      ext w; exact (hvel_eq β w).symm
    rw [← hmain_eq]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    have ht_eq : phasePartialDeriv α t.2.2 (H p.1.1) p.2.1 =
        velOnlyMultiDeriv t.2.2 (phasePartialDeriv α 0 (H p.1.1) p.2.1) := by
      ext w; exact (hvel_eq t.2.2 w).symm
    rw [ht_eq]
  rw [heq]
  refine (hKS_cont _ _ hM_qm hM_qm α β).add ?_
  exact continuous_list_map_sum L_K
    (fun t (p : Set.Icc (0 : ℝ) T ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ↦
      guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 (H p.1.1) p.2.1) p.2.2)
    fun t _ ↦ hKS_cont _ _ (hM_qm.velOnlyMultiDeriv t.1) (hM_qm.velOnlyMultiDeriv t.2.1)
      α t.2.2

end DuhamelForcingOps

section TamePhaseThetaR

variable {d : ℕ}

private lemma phase_l2_lift_of_vel_l2_tame {op B : UnitAddTorus (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ}
    (hop_m : Measurable (Function.uncurry op))
    (hB_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B q.1 q.2) ^ 2) (volume.prod volume))
    {M₀ : ℝ} (_hM₀_nn : 0 ≤ M₀)
    (hvel : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (op x v) ^ 2) volume ∧
      (∫ v, (op x v) ^ 2) ≤ M₀ * ∫ v, (B x v) ^ 2) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (op q.1 q.2) ^ 2) ≤
      M₀ * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (B q.1 q.2) ^ 2 := by
  have hsq_aem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (op q.1 q.2) ^ 2)
      (volume.prod volume) := (hop_m.pow_const 2).aestronglyMeasurable
  have hop_x_aem : AEStronglyMeasurable
      (fun x : UnitAddTorus (Fin d) ↦ ∫ v : EuclideanSpace ℝ (Fin d), (op x v) ^ 2) volume :=
    hsq_aem.integral_prod_right'
  have houter_int : Integrable
      (fun x : UnitAddTorus (Fin d) ↦ M₀ * ∫ v : EuclideanSpace ℝ (Fin d), (B x v) ^ 2)
      volume :=
    hB_l2.integral_prod_left.const_mul M₀
  have hnorm_int : Integrable
      (fun x : UnitAddTorus (Fin d) ↦ ∫ v : EuclideanSpace ℝ (Fin d), ‖(op x v) ^ 2‖)
      volume := by
    have heq : (fun x : UnitAddTorus (Fin d) ↦
        ∫ v : EuclideanSpace ℝ (Fin d), ‖(op x v) ^ 2‖) =
        fun x ↦ ∫ v : EuclideanSpace ℝ (Fin d), (op x v) ^ 2 := by
      ext x
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [heq]
    refine houter_int.mono' hop_x_aem ?_
    filter_upwards [hvel] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hx.2
  have hInt : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) :=
    (integrable_prod_iff hsq_aem).mpr ⟨hvel.mono fun _ hx ↦ hx.1, hnorm_int⟩
  refine ⟨hInt, ?_⟩
  have hlhs_x_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v : EuclideanSpace ℝ (Fin d), (op x v) ^ 2) volume := hInt.integral_prod_left
  rw [Measure.volume_eq_prod, integral_prod _ hInt, integral_prod _ hB_l2,
    ← integral_const_mul]
  exact integral_mono_ae hlhs_x_int houter_int (hvel.mono fun _ hx ↦ hx.2)

lemma list_forall_sq_sum_tame {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Params : Type*} (H : ι → Params → Prop)
    (f : Params → ι → α → ℝ) (R : Params → ℝ)
    (_hR_nn : ∀ p, 0 ≤ R p) (L : List ι)
    (hL : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : Params, H t p →
      AEStronglyMeasurable (f p t) μ ∧
      Integrable (fun x ↦ (f p t x) ^ 2) μ ∧ (∫ x, (f p t x) ^ 2 ∂μ) ≤ Kt * R p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Params, (∀ t ∈ L, H t p) →
      AEStronglyMeasurable (fun x ↦ (L.map fun t ↦ f p t x).sum) μ ∧
      Integrable (fun x ↦ (L.map fun t ↦ f p t x).sum ^ 2) μ ∧
      (∫ x, (L.map fun t ↦ f p t x).sum ^ 2 ∂μ) ≤ K * R p := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun p _ ↦ ⟨?_, ?_, ?_⟩⟩
    · simp only [List.map_nil, List.sum_nil]; exact aestronglyMeasurable_const
    · simp only [List.map_nil, List.sum_nil, zero_pow (by norm_num : 2 ≠ 0)]
      exact integrable_zero α ℝ μ
    · simp only [List.map_nil, List.sum_nil, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
        zero_mul, le_refl]
  | cons t L ih =>
    obtain ⟨Kt, hKt_nn, hKt⟩ := hL t (by simp)
    obtain ⟨KL, hKL_nn, hKL⟩ := ih (fun t' ht' ↦ hL t' (by simp [ht']))
    refine ⟨2 * (Kt + KL), mul_nonneg (by norm_num) (add_nonneg hKt_nn hKL_nn), fun p hp ↦ ?_⟩
    obtain ⟨hAt, hIt, hBt⟩ := hKt p (hp t (by simp))
    obtain ⟨hAL, hIL, hBL⟩ := hKL p (fun t' ht' ↦ hp t' (by simp [ht']))
    have hAem : AEStronglyMeasurable
        (fun x ↦ ((t :: L).map fun t' ↦ f p t' x).sum) μ :=
      (hAt.add hAL).congr (.of_forall fun x ↦ by
        simp only [List.map_cons, List.sum_cons]; rfl)
    have hMaj : Integrable (fun x ↦
        2 * ((f p t x) ^ 2 + (L.map fun t' ↦ f p t' x).sum ^ 2)) μ :=
      (hIt.add hIL).const_mul 2
    have hle : ∀ x, ((t :: L).map fun t' ↦ f p t' x).sum ^ 2 ≤
        2 * ((f p t x) ^ 2 + (L.map fun t' ↦ f p t' x).sum ^ 2) := fun x ↦ by
      simp only [List.map_cons, List.sum_cons]
      nlinarith [sq_nonneg (f p t x - (L.map fun t' ↦ f p t' x).sum)]
    have hInt : Integrable (fun x ↦ ((t :: L).map fun t' ↦ f p t' x).sum ^ 2) μ :=
      hMaj.mono' (hAem.pow 2) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
    refine ⟨hAem, hInt, ?_⟩
    calc (∫ x, ((t :: L).map fun t' ↦ f p t' x).sum ^ 2 ∂μ)
        ≤ ∫ x, 2 * ((f p t x) ^ 2 + (L.map fun t' ↦ f p t' x).sum ^ 2) ∂μ :=
          integral_mono hInt hMaj hle
      _ = 2 * ((∫ x, (f p t x) ^ 2 ∂μ) +
            (∫ x, (L.map fun t' ↦ f p t' x).sum ^ 2 ∂μ)) := by
          rw [integral_const_mul, integral_add hIt hIL]
      _ ≤ 2 * (Kt * R p + KL * R p) := by gcongr
      _ = 2 * (Kt + KL) * R p := by ring

lemma single_deriv_guoGamma_thetaR_l2_tame {m₁ m₂ : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (K₀ : ℝ) (hK₀_nn : 0 ≤ K₀)
    (hvel : ∀ {R : ℝ}, 0 < R → ∀ {A B : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable A → Measurable B →
      Integrable (fun v ↦ (A v) ^ 2) volume → Integrable (fun v ↦ (B v) ^ 2) volume →
      Integrable (fun v ↦ (guoGammaWith d γ b (thetaR γ R) A B v) ^ 2) volume ∧
      (∫ v, (guoGammaWith d γ b (thetaR γ R) A B v) ^ 2) ≤
        K₀ * R ^ (2 * γ) * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2))
    {R : ℝ} (hR : 0 < R)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    {α₁ β₁ α₂ β₂ : Fin d → ℕ}
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ m₁)
    (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ m₂)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ m₁ ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ m₂) :
    let A := phasePartialDeriv α₁ β₁ g
    let B := phasePartialDeriv α₂ β₂ h
    let op : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
      guoGammaWith d γ b (thetaR γ R) (A x) (B x) v
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (op q.1 q.2) ^ 2) ≤
      max (torusSobolevConst d) 1 * K₀ * R ^ (2 * γ) *
        phaseNormSq d m₁ g * phaseNormSq d m₂ h := by
  have hg_l2 : ∀ p ∈ phaseMultiIndices d m₁,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 g q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hg_sm.of_infty) (hg_fin m₁)
      (mem_phaseMultiIndices.mp hp)
  have hh_l2 : ∀ p ∈ phaseMultiIndices d m₂,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hh_sm.of_infty) (hh_fin m₂)
      (mem_phaseMultiIndices.mp hp)
  have hA_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₁ β₁ g) :=
    (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin _).phasePartialDeriv_bdd α₁ β₁
  have hB_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₂ β₂ h) :=
    (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _).phasePartialDeriv_bdd α₂ β₂
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hop_sm : IsPhaseSmooth d 0 (fun x v ↦
      guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α₁ β₁ g x)
        (phasePartialDeriv α₂ β₂ h x) v) :=
    isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
      0 hA_bdd hB_bdd
  have hop_m : Measurable (Function.uncurry (fun x v ↦
      guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α₁ β₁ g x)
        (phasePartialDeriv α₂ β₂ h x) v)) := hop_sm.continuous.measurable
  have hAm : ∀ x, Measurable (phasePartialDeriv α₁ β₁ g x) := fun x ↦
    (hA_bdd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hBm : ∀ x, Measurable (phasePartialDeriv α₂ β₂ h x) := fun x ↦
    (hB_bdd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hA_l2 := hg_l2 (α₁, β₁) (mem_phaseMultiIndices.mpr hs1)
  have hB_l2 := hh_l2 (α₂, β₂) (mem_phaseMultiIndices.mpr hs2)
  set CS : ℝ := max (torusSobolevConst d) 1
  have hCS_nn : 0 ≤ CS := le_trans zero_le_one (le_max_right _ _)
  have hCS_tor : torusSobolevConst d ≤ CS := le_max_left _ _
  have hR2g : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
  rcases hsobolev with hsob1 | hsob2
  · have hA_x : ∀ x, Integrable (fun v ↦ (phasePartialDeriv α₁ β₁ g x v) ^ 2) volume ∧
        (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) ≤
          CS * phaseNormSq d m₁ g := fun x ↦ by
      obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
        (hg_sm.of_infty) hg_l2 hsob1 x
      exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m₁ g))⟩
    let M₀ : ℝ := CS * K₀ * R ^ (2 * γ) * phaseNormSq d m₁ g
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK₀_nn) hR2g)
      (phaseNormSq_nonneg d m₁ g)
    have hvel_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
        Integrable (fun v ↦ (guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv α₁ β₁ g x) (phasePartialDeriv α₂ β₂ h x) v) ^ 2) volume ∧
        (∫ v, (guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv α₁ β₁ g x) (phasePartialDeriv α₂ β₂ h x) v) ^ 2) ≤
          M₀ * ∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2 := by
      filter_upwards [hB_l2.prod_right_ae] with x hBx
      obtain ⟨hvI, hvB⟩ := hvel hR (hAm x) (hBm x) (hA_x x).1 hBx
      refine ⟨hvI, hvB.trans ?_⟩
      have h1 : K₀ * R ^ (2 * γ) * (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
          K₀ * R ^ (2 * γ) * (CS * phaseNormSq d m₁ g) *
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) := by
        gcongr; exact (hA_x x).2
      exact h1.trans_eq (by dsimp only [M₀]; ring)
    obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2_tame hop_m hB_l2 hM₀_nn hvel_ae
    refine ⟨hInt, hBd.trans ?_⟩
    have hB_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α₂ β₂ h q.1 q.2) ^ 2) ≤ phaseNormSq d m₂ h :=
      integral_sq_le_phaseNormSq hs2
    exact (mul_le_mul_of_nonneg_left hB_le hM₀_nn).trans_eq rfl
  · have hB_x : ∀ x, Integrable (fun v ↦ (phasePartialDeriv α₂ β₂ h x v) ^ 2) volume ∧
        (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
          CS * phaseNormSq d m₂ h := fun x ↦ by
      obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
        (hh_sm.of_infty) hh_l2 hsob2 x
      exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m₂ h))⟩
    let M₀ : ℝ := CS * K₀ * R ^ (2 * γ) * phaseNormSq d m₂ h
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK₀_nn) hR2g)
      (phaseNormSq_nonneg d m₂ h)
    have hvel_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
        Integrable (fun v ↦ (guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv α₁ β₁ g x) (phasePartialDeriv α₂ β₂ h x) v) ^ 2) volume ∧
        (∫ v, (guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv α₁ β₁ g x) (phasePartialDeriv α₂ β₂ h x) v) ^ 2) ≤
          M₀ * ∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2 := by
      filter_upwards [hA_l2.prod_right_ae] with x hAx
      obtain ⟨hvI, hvB⟩ := hvel hR (hAm x) (hBm x) hAx (hB_x x).1
      refine ⟨hvI, hvB.trans ?_⟩
      have h1 : K₀ * R ^ (2 * γ) * (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
          K₀ * R ^ (2 * γ) * (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
          (CS * phaseNormSq d m₂ h) := by
        gcongr; exact (hB_x x).2
      exact h1.trans_eq (by dsimp only [M₀]; ring)
    obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2_tame hop_m hA_l2 hM₀_nn hvel_ae
    refine ⟨hInt, hBd.trans ?_⟩
    have hA_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α₁ β₁ g q.1 q.2) ^ 2) ≤ phaseNormSq d m₁ g :=
      integral_sq_le_phaseNormSq hs1
    exact (mul_le_mul_of_nonneg_left hA_le hM₀_nn).trans_eq (by dsimp only [M₀]; ring)

lemma single_deriv_phaseShift_diff_thetaR_l2_tame {m₁ m₂ : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (K1 : ℝ) (hK1_nn : 0 ≤ K1)
    (hvel1 : ∀ {R : ℝ}, 0 < R →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
      ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        (x : UnitAddTorus (Fin d)),
        Measurable (A x) → Measurable (B x) →
        Integrable (fun v ↦ (A x v) ^ 2) volume → Integrable (fun v ↦ (B x v) ^ 2) volume →
        Integrable (fun v ↦
          (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) volume ∧
        (∫ v, (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) ≤
          K1 * R ^ (2 * γ) * (max C₁ 0) ^ 2 * (∫ v, (A x v) ^ 2) * (∫ v, (B x v) ^ 2))
    (K2 : ℝ) (hK2_nn : 0 ≤ K2)
    (hvel2 : ∀ {R : ℝ}, 0 < R →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
      ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        (x : UnitAddTorus (Fin d)),
        Measurable (A x) → Measurable (B x) →
        Integrable (fun v ↦ (A x v) ^ 2) volume → Integrable (fun v ↦ (B x v) ^ 2) volume →
        Integrable (fun v ↦
          (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) volume ∧
        (∫ v, (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) ≤
          K2 * R ^ (2 * γ) * (max C₁ 0) ^ 2 * (∫ v, (A x v) ^ 2) * (∫ v, (B x v) ^ 2))
    (δ : Fin d → ℕ)
    {C₁ : ℝ}
    (hf1_bd : ∀ w,
      |velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)) w| ≤ C₁ * qM d w)
    {R : ℝ} (hR : 0 < R)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    {α₁ β₁ α₂ β₂ : Fin d → ℕ}
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ m₁)
    (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ m₂)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ m₁ ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ m₂) :
    let f₁ := velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w))
    let op : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (gainShiftA d) (gainShiftB d)
        f₁ (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
        f₁ (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v
    AEStronglyMeasurable (Function.uncurry op) (volume.prod volume) ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (op q.1 q.2) ^ 2) ≤
      2 * max (torusSobolevConst d) 1 * (K1 + K2) * (max C₁ 0) ^ 2 *
        R ^ (2 * γ) * phaseNormSq d m₁ g * phaseNormSq d m₂ h := by
  have hf1_qm := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv δ
  have hf1_m : Measurable (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w))) :=
    hf1_qm.1.continuous.measurable
  have hg_l2 : ∀ p ∈ phaseMultiIndices d m₁,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 g q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hg_sm.of_infty) (hg_fin m₁)
      (mem_phaseMultiIndices.mp hp)
  have hh_l2 : ∀ p ∈ phaseMultiIndices d m₂,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hh_sm.of_infty) (hh_fin m₂)
      (mem_phaseMultiIndices.mp hp)
  have hA_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₁ β₁ g) :=
    (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin _).phasePartialDeriv_bdd α₁ β₁
  have hB_bdd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α₂ β₂ h) :=
    (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _).phasePartialDeriv_bdd α₂ β₂
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hsm1 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) (measurable_thetaR γ R) hth_bd
    (continuous_gainShiftA d) (continuous_gainShiftB d) 0 hf1_qm hA_bdd hB_bdd
  have hsm2 := isPhaseSmooth_guoGammaPhaseShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) (measurable_thetaR γ R) hth_bd
    (continuous_lossShiftA d) (continuous_lossShiftB d) 0 hf1_qm hA_bdd hB_bdd
  have hm1 : Measurable (Function.uncurry (guoGammaPhaseShiftOp d γ (symCutoffProfile b)
      (thetaR γ R) (gainShiftA d) (gainShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g)
      (phasePartialDeriv α₂ β₂ h))) := hsm1.continuous.measurable
  have hm2 : Measurable (Function.uncurry (guoGammaPhaseShiftOp d γ (symCutoffProfile b)
      (thetaR γ R) (lossShiftA d) (lossShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g)
      (phasePartialDeriv α₂ β₂ h))) := hsm2.continuous.measurable
  have hAm : ∀ x, Measurable (phasePartialDeriv α₁ β₁ g x) := fun x ↦
    (hA_bdd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hBm : ∀ x, Measurable (phasePartialDeriv α₂ β₂ h x) := fun x ↦
    (hB_bdd.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hA_l2 := hg_l2 (α₁, β₁) (mem_phaseMultiIndices.mpr hs1)
  have hB_l2 := hh_l2 (α₂, β₂) (mem_phaseMultiIndices.mpr hs2)
  set CS : ℝ := max (torusSobolevConst d) 1
  have hCS_nn : 0 ≤ CS := le_trans zero_le_one (le_max_right _ _)
  have hCS_tor : torusSobolevConst d ≤ CS := le_max_left _ _
  have hR2g : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
  have lift_one : ∀ {K_op : ℝ} (_hK_nn : 0 ≤ K_op)
      {op : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable (Function.uncurry op) →
      (∀ x, Measurable (phasePartialDeriv α₁ β₁ g x) →
        Measurable (phasePartialDeriv α₂ β₂ h x) →
        Integrable (fun v ↦ (phasePartialDeriv α₁ β₁ g x v) ^ 2) volume →
        Integrable (fun v ↦ (phasePartialDeriv α₂ β₂ h x v) ^ 2) volume →
        Integrable (fun v ↦ (op x v) ^ 2) volume ∧
        (∫ v, (op x v) ^ 2) ≤ K_op * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
          (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2)) →
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (op q.1 q.2) ^ 2) (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (op q.1 q.2) ^ 2) ≤
        CS * K_op * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m₁ g *
          phaseNormSq d m₂ h := by
    intro K_op hK_nn op hop_m hvop
    rcases hsobolev with hsob1 | hsob2
    · have hA_x : ∀ x,
          Integrable (fun v ↦ (phasePartialDeriv α₁ β₁ g x v) ^ 2) volume ∧
          (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) ≤
            CS * phaseNormSq d m₁ g := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
          (hg_sm.of_infty) hg_l2 hsob1 x
        refine ⟨hx1, hx2.trans ?_⟩
        exact mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m₁ g)
      let M₀ : ℝ := CS * K_op * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m₁ g
      have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK_nn)
        (sq_nonneg _)) hR2g) (phaseNormSq_nonneg d m₁ g)
      have hvel_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
          Integrable (fun v ↦ (op x v) ^ 2) volume ∧
          (∫ v, (op x v) ^ 2) ≤ M₀ * ∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2 := by
        filter_upwards [hB_l2.prod_right_ae] with x hBx
        obtain ⟨hvI, hvB⟩ := hvop x (hAm x) (hBm x) (hA_x x).1 hBx
        refine ⟨hvI, hvB.trans ?_⟩
        have h1 : K_op * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
            (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
            (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            K_op * R ^ (2 * γ) * (max C₁ 0) ^ 2 * (CS * phaseNormSq d m₁ g) *
            (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) := by
          gcongr; exact (hA_x x).2
        exact h1.trans_eq (by dsimp only [M₀]; ring)
      obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2_tame hop_m hB_l2 hM₀_nn hvel_ae
      refine ⟨hInt, hBd.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (integral_sq_le_phaseNormSq hs2) hM₀_nn).trans_eq rfl
    · have hB_x : ∀ x,
          Integrable (fun v ↦ (phasePartialDeriv α₂ β₂ h x v) ^ 2) volume ∧
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            CS * phaseNormSq d m₂ h := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
          (hh_sm.of_infty) hh_l2 hsob2 x
        refine ⟨hx1, hx2.trans ?_⟩
        exact mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m₂ h)
      let M₀ : ℝ := CS * K_op * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m₂ h
      have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK_nn)
        (sq_nonneg _)) hR2g) (phaseNormSq_nonneg d m₂ h)
      have hvel_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
          Integrable (fun v ↦ (op x v) ^ 2) volume ∧
          (∫ v, (op x v) ^ 2) ≤ M₀ * ∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2 := by
        filter_upwards [hA_l2.prod_right_ae] with x hAx
        obtain ⟨hvI, hvB⟩ := hvop x (hAm x) (hBm x) hAx (hB_x x).1
        refine ⟨hvI, hvB.trans ?_⟩
        have h1 : K_op * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
            (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
            (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            K_op * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
            (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) * (CS * phaseNormSq d m₂ h) := by
          gcongr; exact (hB_x x).2
        exact h1.trans_eq (by dsimp only [M₀]; ring)
      obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2_tame hop_m hA_l2 hM₀_nn hvel_ae
      refine ⟨hInt, hBd.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (integral_sq_le_phaseNormSq hs1) hM₀_nn).trans_eq
        (by dsimp only [M₀]; ring)
  obtain ⟨hI1, hB1⟩ := lift_one hK1_nn hm1 (fun x ↦ hvel1 hR hf1_m hf1_bd x)
  obtain ⟨hI2, hB2⟩ := lift_one hK2_nn hm2 (fun x ↦ hvel2 hR hf1_m hf1_bd x)
  let A1 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (gainShiftA d) (gainShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2
  let A2 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2
  have hop_aem : AEStronglyMeasurable (fun q ↦ A1 q - A2 q) (volume.prod volume) :=
    (hm1.sub hm2).aestronglyMeasurable
  have hMaj : Integrable (fun q ↦ 2 * ((A1 q) ^ 2 + (A2 q) ^ 2)) (volume.prod volume) :=
    (hI1.add hI2).const_mul 2
  have hle : ∀ q, (A1 q - A2 q) ^ 2 ≤ 2 * ((A1 q) ^ 2 + (A2 q) ^ 2) := fun q ↦ by
    nlinarith [sq_nonneg (A1 q + A2 q)]
  have hInt : Integrable (fun q ↦ (A1 q - A2 q) ^ 2) (volume.prod volume) :=
    hMaj.mono' (hop_aem.pow 2) (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
  refine ⟨hop_aem, hInt, ?_⟩
  have hadd_int : (∫ q, 2 * (A1 q ^ 2 + A2 q ^ 2)) =
      2 * ((∫ q, A1 q ^ 2) + ∫ q, A2 q ^ 2) := by
    rw [integral_const_mul]; congr 1; exact integral_add hI1 hI2
  change (∫ q, (A1 q - A2 q) ^ 2) ≤ _
  calc (∫ q, (A1 q - A2 q) ^ 2)
      ≤ ∫ q, 2 * (A1 q ^ 2 + A2 q ^ 2) := integral_mono hInt hMaj hle
    _ = 2 * ((∫ q, A1 q ^ 2) + ∫ q, A2 q ^ 2) := hadd_int
    _ ≤ 2 * (CS * K1 * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m₁ g *
            phaseNormSq d m₂ h +
          CS * K2 * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m₁ g *
            phaseNormSq d m₂ h) := by
        gcongr
    _ = 2 * CS * (K1 + K2) * (max C₁ 0) ^ 2 * R ^ (2 * γ) *
          phaseNormSq d m₁ g * phaseNormSq d m₂ h := by ring

private structure PhaseThetaRTameParams (d : ℕ) where
  R : ℝ
  hR : 0 < R
  g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hg_sm : IsPhaseSmooth d ∞ g
  hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤
  h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hh_sm : IsPhaseSmooth d ∞ h
  hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤

private lemma phasePartialDeriv_guoGamma_thetaR_tame_single {N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
            (volume.prod volume) ∧
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) ≤
            K * R ^ (2 * γ) *
              (phaseNormSq d m g * phaseNormSq d N h +
               phaseNormSq d N g * phaseNormSq d m h +
               phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by
  obtain ⟨Kg, hKg_nn, hvelG⟩ := exists_vel_guoGamma_thetaR_l2_const hd hγ₀ hb
  obtain ⟨K1, hK1_nn, hvel1⟩ := exists_vel_gain_thetaR_l2_const hd hγ₀ hb
  obtain ⟨K2, hK2_nn, hvel2⟩ := exists_vel_loss_thetaR_l2_const hd hγ₀ hb
  by_cases hm0 : ∑ i, α i + ∑ i, β i = 0
  · have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα0; subst hβ0
    refine ⟨max (torusSobolevConst d) 1 * Kg,
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hKg_nn,
      fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv 0 0 (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) =
        fun q ↦ (guoGammaWith d γ b (thetaR γ R)
          (phasePartialDeriv 0 0 g q.1) (phasePartialDeriv 0 0 h q.1) q.2) ^ 2 := by
      ext q; simp only [phasePartialDeriv_zero_zero]
    rw [heq]
    obtain ⟨hI, hB⟩ := single_deriv_guoGamma_thetaR_l2_tame (m₁ := m) (m₂ := N)
      hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := 0) (β₁ := 0) (α₂ := 0) (β₂ := 0)
      (by simp) (by simp) (Or.inr (by simp; omega))
    refine ⟨hI, hB.trans ?_⟩
    have hnn : 0 ≤ max (torusSobolevConst d) 1 * Kg * R ^ (2 * γ) :=
      mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hKg_nn)
        (Real.rpow_nonneg hR.le _)
    have hadd : phaseNormSq d m g * phaseNormSq d N h ≤
        phaseNormSq d m g * phaseNormSq d N h +
        phaseNormSq d N g * phaseNormSq d m h +
        phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h := by
      have h1 : 0 ≤ phaseNormSq d N g * phaseNormSq d m h :=
        mul_nonneg (phaseNormSq_nonneg d N g) (phaseNormSq_nonneg d m h)
      have h2 : 0 ≤ phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h :=
        mul_nonneg (phaseNormSq_nonneg d (m - 1) g) (phaseNormSq_nonneg d (m - 1) h)
      linarith
    exact (mul_le_mul_of_nonneg_left hadd hnn).trans_eq' (by ring)
  · have hm_pos : 1 ≤ ∑ i, α i + ∑ i, β i := Nat.pos_of_ne_zero hm0
    obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α β hm_pos
    let P := PhaseThetaRTameParams d
    let Rp : P → ℝ := fun p ↦
      p.R ^ (2 * γ) * phaseNormSq d (m - 1) p.g * phaseNormSq d (m - 1) p.h
    have hRp_nn : ∀ p : P, 0 ≤ Rp p := fun p ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg p.hR.le _) (phaseNormSq_nonneg d (m - 1) p.g))
      (phaseNormSq_nonneg d (m - 1) p.h)
    let fL : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R) (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.g)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R) (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.g)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.h) q.1 q.2
    let fR : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R) (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.h)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.g) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ p.R) (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv t.2.1.1 t.2.1.2 p.h)
          (phasePartialDeriv t.2.2.1 t.2.2.2 p.g) q.1 q.2
    have hL_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        AEStronglyMeasurable (fL p t) (volume.prod volume) ∧
        Integrable (fun q ↦ (fL p t q) ^ 2) (volume.prod volume) ∧
        (∫ q, (fL p t q) ^ 2) ≤ Kt * Rp p := by
      intro t ht
      rcases hL_prop t ht with ⟨ht1, ht2, hlt1, hlt2⟩
      have h1_lt : ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < m := lt_of_lt_of_le hlt1 hαβ
      have h2_lt : ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < m := lt_of_lt_of_le hlt2 hαβ
      have hsum12 : (∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i) +
          (∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i) ≤ m := by
        have ha : ∑ i, t.2.1.1 i + ∑ i, t.2.2.1 i = ∑ i, α i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ congrFun ht1 i
        have hb' : ∑ i, t.2.1.2 i + ∑ i, t.2.2.2 i ≤ ∑ i, β i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ by
            have := congrFun ht2 i; dsimp at this ⊢; omega
        omega
      have hpred := sobolev_add_min_le_pred hN hm h1_lt h2_lt hsum12
      have hs1 : ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ m - 1 := by omega
      have hs2 : ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ m - 1 := by omega
      have hsob : d / 2 + 1 + ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ m - 1 ∨
          d / 2 + 1 + ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ m - 1 := by omega
      have hf1_qm := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv t.1
      obtain ⟨C₁, _, hC₁⟩ := hf1_qm.2 0
      have hf1_bd : ∀ w,
          |velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)) w| ≤
            C₁ * qM d w :=
        fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hC₁ w
      refine ⟨2 * max (torusSobolevConst d) 1 * (K1 + K2) * (max C₁ 0) ^ 2,
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (le_trans zero_le_one (le_max_right _ _))) (add_nonneg hK1_nn hK2_nn)) (sq_nonneg _),
        fun p _ ↦ ?_⟩
      obtain ⟨hAem, hI, hB⟩ := single_deriv_phaseShift_diff_thetaR_l2_tame (m₁ := m - 1)
        (m₂ := m - 1) hd hγ₀ hγ₁ hb
        K1 hK1_nn (fun {_} hR' {_} h1 {_} h2 {_ _} x hAm hBm hAl2 hBl2 ↦
          hvel1 hR' h1 h2 x hAm hBm hAl2 hBl2)
        K2 hK2_nn (fun {_} hR' {_} h1 {_} h2 {_ _} x hAm hBm hAl2 hBl2 ↦
          hvel2 hR' h1 h2 x hAm hBm hAl2 hBl2)
        t.1 hf1_bd p.hR p.hg_sm p.hg_fin p.hh_sm p.hh_fin hs1 hs2 hsob
      exact ⟨hAem, hI, hB.trans_eq (by dsimp only [Rp]; ring)⟩
    have hR_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        AEStronglyMeasurable (fR p t) (volume.prod volume) ∧
        Integrable (fun q ↦ (fR p t q) ^ 2) (volume.prod volume) ∧
        (∫ q, (fR p t q) ^ 2) ≤ Kt * Rp p := by
      intro t ht
      obtain ⟨Kt, hKt_nn, hKt⟩ := hL_term t ht
      refine ⟨Kt, hKt_nn, fun p _ ↦ ?_⟩
      let p' : P := ⟨p.R, p.hR, p.h, p.hh_sm, p.hh_fin, p.g, p.hg_sm, p.hg_fin⟩
      obtain ⟨hAem, hI, hB⟩ := hKt p' trivial
      refine ⟨hAem, hI, hB.trans_eq ?_⟩
      dsimp only [Rp, p']; ring
    obtain ⟨KL, hKL_nn, hKL⟩ := list_forall_sq_sum_tame
      (fun _ _ ↦ True) fL Rp hRp_nn L hL_term
    obtain ⟨KR, hKR_nn, hKR⟩ := list_forall_sq_sum_tame
      (fun _ _ ↦ True) fR Rp hRp_nn L hR_term
    let K : ℝ := max (4 * (max (torusSobolevConst d) 1 * Kg)) (KL + KR)
    have hK_nn : 0 ≤ K := le_max_of_le_right (add_nonneg hKL_nn hKR_nn)
    refine ⟨K, hK_nn, fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
    let p : P := ⟨R, hR, g, hg_sm, hg_fin, h, hh_sm, hh_fin⟩
    have hg_bdd := hasPhaseBoundedDerivs_of_infty hg_sm hg_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    have hh_bdd := hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    obtain ⟨hI1, hB1⟩ := single_deriv_guoGamma_thetaR_l2_tame (m₁ := m) (m₂ := N)
      hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := α) (β₁ := β) (α₂ := 0) (β₂ := 0)
      hαβ (by simp) (Or.inr (by simp; omega))
    obtain ⟨hI2, hB2⟩ := single_deriv_guoGamma_thetaR_l2_tame (m₁ := N) (m₂ := m)
      hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := 0) (β₁ := 0) (α₂ := α) (β₂ := β)
      (by simp) hαβ (Or.inl (by simp; omega))
    simp only [phasePartialDeriv_zero_zero] at hI1 hB1 hI2 hB2
    obtain ⟨_, hIL, hBL⟩ := hKL p fun _ _ ↦ trivial
    obtain ⟨_, hIR, hBR⟩ := hKR p fun _ _ ↦ trivial
    have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
      rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
    have hsm_deriv : IsPhaseSmooth d 0 (phasePartialDeriv α β
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w)) := by
      have hsm_k := isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R)
        hth_bd (∑ i, α i + ∑ i, β i)
        (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin _)
        (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin _)
      exact IsPhaseSmooth.phasePartialDeriv_smooth α β (hsm_k.of_le (by simp))
    have hpt : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv α β (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) =
        fun q ↦ (guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β g q.1) (h q.1) q.2 +
          guoGammaWith d γ b (thetaR γ R) (g q.1) (phasePartialDeriv α β h q.1) q.2 +
          (1 / 2 : ℝ) * ((L.map fun t ↦ fL p t q).sum +
            (L.map fun t ↦ fR p t q).sum)) ^ 2 := by
      ext q
      rw [hL_eq hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd hg_bdd hh_bdd q.1 q.2]
    rw [hpt]
    let T1 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β g q.1) (h q.1) q.2
    let T2 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      guoGammaWith d γ b (thetaR γ R) (g q.1) (phasePartialDeriv α β h q.1) q.2
    let TL : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      (L.map fun t ↦ fL p t q).sum
    let TR : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      (L.map fun t ↦ fR p t q).sum
    have hMaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2)) (volume.prod volume) :=
      ((hI1.add hI2).const_mul 4).add (hIL.add hIR)
    have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2 ≤
        4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2) := fun q ↦ by
      nlinarith [sq_nonneg (T1 q + T2 q - (1 / 2 : ℝ) * (TL q + TR q)),
        sq_nonneg (T1 q - T2 q), sq_nonneg (TL q - TR q)]
    have hsq_aem : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2) (volume.prod volume) := by
      have ha : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2) =
          fun q ↦ (phasePartialDeriv α β (fun y w ↦
            guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2 := hpt.symm
      rw [ha]
      exact (hsm_deriv.continuous.pow 2).aestronglyMeasurable
    have hInt : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2) (volume.prod volume) :=
      hMaj.mono' hsq_aem (.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
    refine ⟨hInt, ?_⟩
    rw [← Measure.volume_eq_prod] at hI1 hI2 hIL hIR hBL hBR hMaj hInt
    have h12_int : Integrable (fun q ↦ (T1 q) ^ 2 + (T2 q) ^ 2) volume := hI1.add hI2
    have h412_int : Integrable (fun q ↦ 4 * ((T1 q) ^ 2 + (T2 q) ^ 2)) volume :=
      h12_int.const_mul 4
    have hLR_int : Integrable (fun q ↦ (TL q) ^ 2 + (TR q) ^ 2) volume := hIL.add hIR
    have hMaj_int : (∫ q, 4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2)) =
        4 * ((∫ q, (T1 q) ^ 2) + ∫ q, (T2 q) ^ 2) +
        ((∫ q, (TL q) ^ 2) + ∫ q, (TR q) ^ 2) := by
      rw [integral_add h412_int hLR_int, integral_const_mul,
        integral_add hI1 hI2, integral_add hIL hIR]
    have hR2g_nn : 0 ≤ R ^ (2 * γ) := Real.rpow_nonneg hR.le _
    calc (∫ q, (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2)
        ≤ ∫ q, 4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2) :=
          integral_mono hInt hMaj hle
      _ = 4 * ((∫ q, (T1 q) ^ 2) + ∫ q, (T2 q) ^ 2) +
            ((∫ q, (TL q) ^ 2) + ∫ q, (TR q) ^ 2) := hMaj_int
      _ ≤ 4 * (max (torusSobolevConst d) 1 * Kg * R ^ (2 * γ) *
              phaseNormSq d m g * phaseNormSq d N h +
            max (torusSobolevConst d) 1 * Kg * R ^ (2 * γ) *
              phaseNormSq d N g * phaseNormSq d m h) +
          (KL * Rp p + KR * Rp p) := by gcongr
      _ = (4 * (max (torusSobolevConst d) 1 * Kg)) * (R ^ (2 * γ) *
            (phaseNormSq d m g * phaseNormSq d N h +
              phaseNormSq d N g * phaseNormSq d m h)) +
          (KL + KR) * (R ^ (2 * γ) *
            (phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h)) := by
          dsimp only [Rp, p]; ring
      _ ≤ K * (R ^ (2 * γ) * (phaseNormSq d m g * phaseNormSq d N h +
              phaseNormSq d N g * phaseNormSq d m h)) +
          K * (R ^ (2 * γ) * (phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
          · exact mul_nonneg hR2g_nn (add_nonneg
              (mul_nonneg (phaseNormSq_nonneg d m g) (phaseNormSq_nonneg d N h))
              (mul_nonneg (phaseNormSq_nonneg d N g) (phaseNormSq_nonneg d m h)))
          · exact mul_nonneg hR2g_nn
              (mul_nonneg (phaseNormSq_nonneg d (m - 1) g) (phaseNormSq_nonneg d (m - 1) h))
      _ = K * R ^ (2 * γ) *
            (phaseNormSq d m g * phaseNormSq d N h +
             phaseNormSq d N g * phaseNormSq d m h +
             phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by ring

lemma exists_phase_guoGamma_thetaR_tame_l2 {N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phasePartialDeriv p.1 p.2 (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
              (volume.prod volume)) ∧
          phaseNormSq d m (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) ≤
            K * R ^ (2 * γ) *
              (phaseNormSq d m g * phaseNormSq d N h +
               phaseNormSq d N g * phaseNormSq d m h +
               phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by
  have hp_bd : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m },
      ∃ Kp : ℝ, 0 ≤ Kp ∧
        ∀ {R : ℝ}, 0 < R →
          ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
            IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
            IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phasePartialDeriv p.1.1 p.1.2 (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
              (volume.prod volume) ∧
            (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv p.1.1 p.1.2 (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) ≤
              Kp * R ^ (2 * γ) *
                (phaseNormSq d m g * phaseNormSq d N h +
                 phaseNormSq d N g * phaseNormSq d m h +
                 phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) :=
    fun p ↦ phasePartialDeriv_guoGamma_thetaR_tame_single hd hN hm hγ₀ hγ₁ hb p.1.1 p.1.2
      (mem_phaseMultiIndices.mp p.2)
  classical
  choose Kp hKp_nn hKp_bd using hp_bd
  let K : ℝ :=
    ∑ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m }, Kp p
  refine ⟨K, Finset.sum_nonneg fun p _ ↦ hKp_nn p,
    fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
  refine ⟨fun p hp ↦ (hKp_bd ⟨p, hp⟩ hR hg_sm hg_fin hh_sm hh_fin).1, ?_⟩
  rw [phaseNormSq_def, ← Finset.sum_coe_sort (phaseMultiIndices d m)]
  refine (Finset.sum_le_sum fun p _ ↦
    (hKp_bd p hR hg_sm hg_fin hh_sm hh_fin).2).trans_eq ?_
  simp only [← Finset.sum_mul, K]

lemma phase_nuInv_sq_le_of_l2 (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ Cν : ℝ, 0 < Cν ∧
      ∀ {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (F q.1 q.2) ^ 2) (volume.prod volume) →
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ * (F q.1 q.2) ^ 2) (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (F q.1 q.2) ^ 2) ≤
          Cν * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (F q.1 q.2) ^ 2 := by
  obtain ⟨ν₀, _, hν₀, _, hbdν⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_low : ∀ v, ν₀ ≤ guoCollisionFreq d γ b v := fun v ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
      Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
    calc ν₀ = ν₀ * 1 := (mul_one _).symm
      _ ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_left h1 hν₀.le
      _ ≤ guoCollisionFreq d γ b v := (hbdν v).1
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  refine ⟨ν₀⁻¹, inv_pos.mpr hν₀, fun {F} hF ↦ ?_⟩
  have hinv_m : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (F q.1 q.2) ^ 2) (volume.prod volume) :=
    ((hν_cont.comp continuous_snd).inv₀ fun q ↦
      (lt_of_lt_of_le hν₀ (hν_low q.2)).ne').aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  have hdom : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖(guoCollisionFreq d γ b q.2)⁻¹ * (F q.1 q.2) ^ 2‖ ≤
        ν₀⁻¹ * (F q.1 q.2) ^ 2 := by
    intro q
    have hν_pos : 0 < guoCollisionFreq d γ b q.2 := lt_of_lt_of_le hν₀ (hν_low q.2)
    have hinv_le : (guoCollisionFreq d γ b q.2)⁻¹ ≤ ν₀⁻¹ :=
      (inv_le_inv₀ hν_pos hν₀).mpr (hν_low q.2)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  have hInt : Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (F q.1 q.2) ^ 2) (volume.prod volume) :=
    (hF.const_mul ν₀⁻¹).mono' hinv_m (.of_forall hdom)
  refine ⟨hInt, ?_⟩
  have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (F q.1 q.2) ^ 2 ≤
        ν₀⁻¹ * (F q.1 q.2) ^ 2 := fun q ↦ by
    have hν_pos : 0 < guoCollisionFreq d γ b q.2 := lt_of_lt_of_le hν₀ (hν_low q.2)
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hν_pos hν₀).mpr (hν_low q.2))
      (sq_nonneg _)
  have hmono : (∫ q, (guoCollisionFreq d γ b q.2)⁻¹ * (F q.1 q.2) ^ 2
      ∂(volume.prod volume)) ≤
      ∫ q, ν₀⁻¹ * (F q.1 q.2) ^ 2 ∂(volume.prod volume) :=
    integral_mono hInt (hF.const_mul ν₀⁻¹) hle
  rw [integral_const_mul] at hmono
  simpa only [← Measure.volume_eq_prod] using hmono

lemma exists_phase_guoGamma_thetaR_tame_nuInv {N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv α β (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2)
              (volume.prod volume) ∧
            (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv α β (fun y w ↦
                guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2) ≤
              K * R ^ (2 * γ) *
                (phaseNormSq d m g * phaseNormSq d N h +
                 phaseNormSq d N g * phaseNormSq d m h +
                 phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by
  obtain ⟨K2, hK2_nn, hK2⟩ := exists_phase_guoGamma_thetaR_tame_l2 hd hN hm hγ₀ hγ₁ hb
  obtain ⟨Cν, hCν_pos, hCν⟩ := phase_nuInv_sq_le_of_l2 hd hγ₀ hγ₁ hb
  refine ⟨Cν * K2, mul_nonneg hCν_pos.le hK2_nn,
    fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin α β hαβ ↦ ?_⟩
  obtain ⟨hL2_int, hL2_bd⟩ := hK2 hR hg_sm hg_fin hh_sm hh_fin
  obtain ⟨hInt, hBd⟩ := hCν (hL2_int (α, β) (mem_phaseMultiIndices.mpr hαβ))
  refine ⟨hInt, hBd.trans ?_⟩
  have hsq_le := integral_sq_le_phaseNormSq (d := d) (M := m)
    (h := fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) hαβ
  calc Cν * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α β (fun y w ↦
          guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) q.1 q.2) ^ 2
      ≤ Cν * phaseNormSq d m (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) :=
        mul_le_mul_of_nonneg_left hsq_le hCν_pos.le
    _ ≤ Cν * (K2 * R ^ (2 * γ) *
          (phaseNormSq d m g * phaseNormSq d N h +
           phaseNormSq d N g * phaseNormSq d m h +
           phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h)) :=
        mul_le_mul_of_nonneg_left hL2_bd hCν_pos.le
    _ = Cν * K2 * R ^ (2 * γ) *
          (phaseNormSq d m g * phaseNormSq d N h +
           phaseNormSq d N g * phaseNormSq d m h +
           phaseNormSq d (m - 1) g * phaseNormSq d (m - 1) h) := by ring

end TamePhaseThetaR

end MeasureTheory
