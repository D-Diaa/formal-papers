module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPhaseEst
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelR

/-!
# Tame $H^m$ Trilinear Estimates and Phase-Space $O(R^\gamma)$ $L^2$ Bounds

1. Tame $H^m$ ($m \ge N + 1$, $N \ge d + 2$) phase-space trilinear bounds for `guoGammaWith` and
   `guoGamma`, separating top-order $H^m$–$H^N$ terms from strictly lower-order $H^{m-1}$ terms.
2. Phase-space $L^2$-lifting of the $O(R^\gamma)$ velocity-space `thetaR γ R` bilinear estimates
   from `GuoVelR` to `phaseNormSq d m` for every $m \ge d + 2$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Tame $H^m$ Phase-Space Trilinear Estimates -/

section TamePhaseTrilinear

private lemma list_sum_map_mul_right {ι : Type*} (L : List ι) (f : ι → ℝ) (c : ℝ) :
    (L.map fun t ↦ f t * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private lemma phasePartialDeriv_guoGammaWith_tame_single {d N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          HasPhaseNuNorm d γ b m g →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          HasPhaseNuNorm d γ b m h →
          Measurable (Function.uncurry C) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2) (volume.prod volume) ∧
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2| ≤
            K * max Mθ 0 *
              (Real.sqrt (phaseNormSq d m g) * Real.sqrt (phaseNuNormSq d γ b N h) +
                Real.sqrt (phaseNuNormSq d γ b m g) * Real.sqrt (phaseNormSq d N h) +
                Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b m h) +
                Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d m h) +
                Real.sqrt (phaseNormSq d (m - 1) g) * Real.sqrt (phaseNuNormSq d γ b (m - 1) h) +
                Real.sqrt (phaseNuNormSq d γ b (m - 1) g) *
                  Real.sqrt (phaseNormSq d (m - 1) h)) *
              Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) := by
  have hNm : N ≤ m := by omega
  obtain ⟨Kg, hKg_nn, hvelG⟩ := exists_vel_guoGammaWith_asym_bilinear_const hd hγ₀ hγ₁ hb
  obtain ⟨K1, hK1_nn, hvel1⟩ := exists_vel_gain_asym_bilinear_const hd hγ₀ hγ₁ hb
  obtain ⟨K2, hK2_nn, hvel2⟩ := exists_vel_loss_asym_bilinear_const hd hγ₀ hγ₁ hb
  by_cases hm0 : ∑ i, α i + ∑ i, β i = 0
  · have hα0 : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα0; subst hβ0
    refine ⟨Real.sqrt 2 * max (torusSobolevConst d) 1 * Kg,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_trans zero_le_one (le_max_right _ _))) hKg_nn,
      fun {θ} hθ_m {Mθ} hθ_bd {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_m hC_nu ↦ ?_⟩
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phasePartialDeriv 0 0 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
          C q.1 q.2) =
        fun q ↦ guoGammaWith d γ b θ (phasePartialDeriv 0 0 g q.1) (phasePartialDeriv 0 0 h q.1)
          q.2 * C q.1 q.2 := by
      ext q; simp only [phasePartialDeriv_zero_zero]
    rw [heq]
    obtain ⟨hI, hB⟩ := single_deriv_guoGammaWith_bound hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hm' {_} hb' ↦ hvelG hm' hb')
      hθ_m hθ_bd hg_sm hg_fin hg_nu hh_sm hh_fin (hh_nu.of_le (N₁ := N) hNm) hC_m hC_nu
      (α₁ := 0) (β₁ := 0) (α₂ := 0) (β₂ := 0)
      (by simp) (by simp) (Or.inr (by simp; omega))
    refine ⟨hI, hB.trans ?_⟩
    have hnn1 : 0 ≤ Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b m h) +
        Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d m h) :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hnn2 : 0 ≤ Real.sqrt (phaseNormSq d (m - 1) g) *
          Real.sqrt (phaseNuNormSq d γ b (m - 1) h) +
        Real.sqrt (phaseNuNormSq d γ b (m - 1) g) * Real.sqrt (phaseNormSq d (m - 1) h) :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hK_nn : 0 ≤ Real.sqrt 2 * max (torusSobolevConst d) 1 * Kg * max Mθ 0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (le_trans zero_le_one (le_max_right _ _))) hKg_nn) (le_max_right _ _)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK_nn) (Real.sqrt_nonneg _)
    linarith
  · have hm_pos : 1 ≤ ∑ i, α i + ∑ i, β i := Nat.pos_of_ne_zero hm0
    obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α β hm_pos
    let P := { p : PhaseTrilinParams d γ b //
      HasPhaseNuNorm d γ b m p.g ∧ HasPhaseNuNorm d γ b m p.h }
    let R : P → ℝ := fun p ↦
      max p.1.Mθ 0 *
        (Real.sqrt (phaseNormSq d (m - 1) p.1.g) * Real.sqrt (phaseNuNormSq d γ b (m - 1) p.1.h) +
          Real.sqrt (phaseNuNormSq d γ b (m - 1) p.1.g) *
            Real.sqrt (phaseNormSq d (m - 1) p.1.h)) *
        Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (p.1.C q.1 q.2) ^ 2)
    let fL : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.g)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.h) q.1 q.2 -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.g)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.h) q.1 q.2) * p.1.C q.1 q.2
    let fR : P → ((Fin d → ℕ) ×
        ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) →
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun p t q ↦
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.h)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.g) q.1 q.2 -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) p.1.θ (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 p.1.h)
            (phasePartialDeriv t.2.2.1 t.2.2.2 p.1.g) q.1 q.2) * p.1.C q.1 q.2
    have hL_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        Integrable (fL p t) (volume.prod volume) ∧ |∫ q, fL p t q| ≤ Kt * R p := by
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
      refine ⟨Real.sqrt 2 * max (torusSobolevConst d) 1 * (K1 + K2) * max C₁ 0,
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (le_trans zero_le_one (le_max_right _ _))) (add_nonneg hK1_nn hK2_nn)) (le_max_right _ _),
        fun p _ ↦ ?_⟩
      obtain ⟨hI, hB⟩ := single_deriv_phaseShift_diff_bound hd hγ₀ hγ₁ hb
        K1 hK1_nn (fun {_} h1 {_} h2 {_} h3 {_} h4 ↦ hvel1 h1 h2 h3 h4)
        K2 hK2_nn (fun {_} h1 {_} h2 {_} h3 {_} h4 ↦ hvel2 h1 h2 h3 h4)
        t.1 hf1_bd p.1.hθ_m p.1.hθ_bd p.1.hg_sm p.1.hg_fin (p.2.1.of_le (Nat.sub_le m 1))
        p.1.hh_sm p.1.hh_fin (p.2.2.of_le (Nat.sub_le m 1)) p.1.hC_m p.1.hC_nu hs1 hs2 hsob
      exact ⟨hI, hB.trans_eq (by dsimp only [R]; ring)⟩
    have hR_term : ∀ t ∈ L, ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ p : P, True →
        Integrable (fR p t) (volume.prod volume) ∧ |∫ q, fR p t q| ≤ Kt * R p := by
      intro t ht
      obtain ⟨Kt, hKt_nn, hKt⟩ := hL_term t ht
      refine ⟨Kt, hKt_nn, fun p _ ↦ ?_⟩
      let p' : P := ⟨⟨p.1.θ, p.1.hθ_m, p.1.Mθ, p.1.hθ_bd, p.1.h, p.1.hh_sm, p.1.hh_fin,
        p.1.g, p.1.hg_sm, p.1.hg_fin, p.1.C, p.1.hC_m, p.1.hC_nu⟩, p.2.2, p.2.1⟩
      obtain ⟨hI, hB⟩ := hKt p' trivial
      refine ⟨hI, hB.trans_eq ?_⟩
      dsimp only [R, p']; ring
    obtain ⟨KL, hKL_nn, hKL⟩ := list_forall_bound_sum (fun _ _ ↦ True) fL R L hL_term
    obtain ⟨KR, hKR_nn, hKR⟩ := list_forall_bound_sum (fun _ _ ↦ True) fR R L hR_term
    let K : ℝ := max (Real.sqrt 2 * max (torusSobolevConst d) 1 * Kg) ((1 / 2 : ℝ) * (KL + KR))
    have hK_nn : 0 ≤ K := le_max_of_le_left (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (le_trans zero_le_one (le_max_right _ _))) hKg_nn)
    refine ⟨K, hK_nn,
      fun {θ} hθ_m {Mθ} hθ_bd {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_m hC_nu ↦ ?_⟩
    let p : P := ⟨⟨θ, hθ_m, Mθ, hθ_bd, g, hg_sm, hg_fin,
      h, hh_sm, hh_fin, C, hC_m, hC_nu⟩, hg_nu, hh_nu⟩
    have hg_bdd := hasPhaseBoundedDerivs_of_infty hg_sm hg_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    have hh_bdd := hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    obtain ⟨hI1, hB1⟩ := single_deriv_guoGammaWith_bound hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hm' {_} hb' ↦ hvelG hm' hb') hθ_m hθ_bd hg_sm hg_fin hg_nu
      hh_sm hh_fin (hh_nu.of_le (N₁ := N) hNm) hC_m hC_nu
      (α₁ := α) (β₁ := β) (α₂ := 0) (β₂ := 0)
      hαβ (by simp) (Or.inr (by simp; omega))
    obtain ⟨hI2, hB2⟩ := single_deriv_guoGammaWith_bound hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hm' {_} hb' ↦ hvelG hm' hb') hθ_m hθ_bd hg_sm hg_fin
      (hg_nu.of_le (N₁ := N) hNm) hh_sm hh_fin hh_nu hC_m hC_nu
      (α₁ := 0) (β₁ := 0) (α₂ := α) (β₂ := β)
      (by simp) hαβ (Or.inl (by simp; omega))
    simp only [phasePartialDeriv_zero_zero] at hI1 hB1 hI2 hB2
    obtain ⟨hIL, hBL⟩ := hKL p fun _ _ ↦ trivial
    obtain ⟨hIR, hBR⟩ := hKR p fun _ _ ↦ trivial
    have hpt : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phasePartialDeriv α β (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
          C q.1 q.2) =
        fun q ↦
          (guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2 +
          guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2) +
          (1 / 2 : ℝ) * ((L.map fun t ↦ fL p t q).sum + (L.map fun t ↦ fR p t q).sum) := by
      ext q
      rw [hL_eq hd hγ₀ hγ₁ hb hθ_m hθ_bd hg_bdd hh_bdd q.1 q.2]
      dsimp only [fL, fR, p]
      rw [add_mul, add_mul, mul_assoc (1 / 2 : ℝ), add_mul, list_sum_map_mul_right,
        list_sum_map_mul_right]
    rw [hpt]
    have hI_12 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2 +
        guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2)
        (volume.prod volume) := hI1.add hI2
    have hI_LR : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ((L.map fun t ↦ fL p t q).sum + (L.map fun t ↦ fR p t q).sum))
        (volume.prod volume) := (hIL.add hIR).const_mul (1 / 2 : ℝ)
    refine ⟨hI_12.add hI_LR, ?_⟩
    have hint_eq1 := integral_add hI_12 hI_LR
    have hint_eq2 := integral_add hI1 hI2
    have hint_eq3 := integral_const_mul (μ := volume.prod volume) (1 / 2 : ℝ)
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (L.map fun t ↦ fL p t q).sum + (L.map fun t ↦ fR p t q).sum)
    have hint_eq4 := integral_add hIL hIR
    rw [← Measure.volume_eq_prod] at hint_eq1 hint_eq2 hint_eq3 hint_eq4 hBL hBR
    rw [hint_eq1, hint_eq2, hint_eq3, hint_eq4]
    have htri : |((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2) +
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2)) +
        (1 / 2 : ℝ) * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fL p t q).sum) +
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fR p t q).sum)| ≤
        (|∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoGammaWith d γ b θ (phasePartialDeriv α β g q.1) (h q.1) q.2 * C q.1 q.2| +
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoGammaWith d γ b θ (g q.1) (phasePartialDeriv α β h q.1) q.2 * C q.1 q.2|) +
        (1 / 2 : ℝ) * (|∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fL p t q).sum| +
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (L.map fun t ↦ fR p t q).sum|) := by
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    set S1 : ℝ := Real.sqrt (phaseNormSq d m g) * Real.sqrt (phaseNuNormSq d γ b N h) +
      Real.sqrt (phaseNuNormSq d γ b m g) * Real.sqrt (phaseNormSq d N h)
    set S2 : ℝ := Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b m h) +
      Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d m h)
    set S3 : ℝ := Real.sqrt (phaseNormSq d (m - 1) g) *
        Real.sqrt (phaseNuNormSq d γ b (m - 1) h) +
      Real.sqrt (phaseNuNormSq d γ b (m - 1) g) * Real.sqrt (phaseNormSq d (m - 1) h)
    set I_C : ℝ := Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2)
    set CS : ℝ := max (torusSobolevConst d) 1
    set Kgp : ℝ := Real.sqrt 2 * CS * Kg
    have hS1_nn : 0 ≤ S1 := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hS2_nn : 0 ≤ S2 := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hS3_nn : 0 ≤ S3 := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hIC_nn : 0 ≤ I_C := Real.sqrt_nonneg _
    have hM_nn : 0 ≤ max Mθ 0 := le_max_right _ _
    have hKgp_le : Kgp ≤ K := le_max_left _ _
    have hKLR_le : (1 / 2 : ℝ) * (KL + KR) ≤ K := le_max_right _ _
    have hstep1 := htri.trans (add_le_add (add_le_add hB1 hB2)
      (mul_le_mul_of_nonneg_left (add_le_add hBL hBR) (by norm_num)))
    have hring1 : (Kgp * max Mθ 0 * S1 * I_C + Kgp * max Mθ 0 * S2 * I_C) +
        (1 / 2 : ℝ) * (KL * R p + KR * R p) =
        Kgp * max Mθ 0 * (S1 + S2) * I_C +
          ((1 / 2 : ℝ) * (KL + KR)) * max Mθ 0 * S3 * I_C := by
      change (Kgp * max Mθ 0 * S1 * I_C + Kgp * max Mθ 0 * S2 * I_C) +
          (1 / 2 : ℝ) * (KL * (max Mθ 0 * S3 * I_C) + KR * (max Mθ 0 * S3 * I_C)) = _
      ring
    have hstep2 : Kgp * max Mθ 0 * (S1 + S2) * I_C +
        ((1 / 2 : ℝ) * (KL + KR)) * max Mθ 0 * S3 * I_C ≤
        K * max Mθ 0 * (S1 + S2 + S3) * I_C := by
      have h1 : Kgp * max Mθ 0 * (S1 + S2) * I_C ≤ K * max Mθ 0 * (S1 + S2) * I_C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKgp_le hM_nn) (add_nonneg hS1_nn hS2_nn)) hIC_nn
      have h2 : ((1 / 2 : ℝ) * (KL + KR)) * max Mθ 0 * S3 * I_C ≤
          K * max Mθ 0 * S3 * I_C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKLR_le hM_nn) hS3_nn) hIC_nn
      linarith
    refine (hstep1.trans_eq hring1).trans (hstep2.trans_eq ?_)
    simp only [S1, S2, S3]; ring

theorem exists_phase_guoGammaWith_tame_const {d N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          HasPhaseNuNorm d γ b m g →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          HasPhaseNuNorm d γ b m h →
          IsPhaseSmooth d m C → HasPhaseNuNorm d γ b m C →
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
                phasePartialDeriv p.1 p.2 C q.1 q.2) (volume.prod volume)) ∧
          ∑ p ∈ phaseMultiIndices d m,
            |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
                phasePartialDeriv p.1 p.2 C q.1 q.2| ≤
            K * max Mθ 0 *
              (Real.sqrt (phaseNormSq d m g) * Real.sqrt (phaseNuNormSq d γ b N h) +
                Real.sqrt (phaseNuNormSq d γ b m g) * Real.sqrt (phaseNormSq d N h) +
                Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b m h) +
                Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d m h) +
                Real.sqrt (phaseNormSq d (m - 1) g) * Real.sqrt (phaseNuNormSq d γ b (m - 1) h) +
                Real.sqrt (phaseNuNormSq d γ b (m - 1) g) *
                  Real.sqrt (phaseNormSq d (m - 1) h)) *
              Real.sqrt (phaseNuNormSq d γ b m C) := by
  have hp_bd : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m },
      ∃ Kp : ℝ, 0 ≤ Kp ∧
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
          HasPhaseNuNorm d γ b m g →
          IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
          HasPhaseNuNorm d γ b m h →
          Measurable (Function.uncurry C) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume) →
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv p.1.1 p.1.2
              (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2) (volume.prod volume) ∧
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1.1 p.1.2
              (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
              C q.1 q.2| ≤
            Kp * max Mθ 0 *
              (Real.sqrt (phaseNormSq d m g) * Real.sqrt (phaseNuNormSq d γ b N h) +
                Real.sqrt (phaseNuNormSq d γ b m g) * Real.sqrt (phaseNormSq d N h) +
                Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b m h) +
                Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d m h) +
                Real.sqrt (phaseNormSq d (m - 1) g) * Real.sqrt (phaseNuNormSq d γ b (m - 1) h) +
                Real.sqrt (phaseNuNormSq d γ b (m - 1) g) *
                  Real.sqrt (phaseNormSq d (m - 1) h)) *
              Real.sqrt (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) :=
    fun p ↦ phasePartialDeriv_guoGammaWith_tame_single hd hN hm hγ₀ hγ₁ hb p.1.1 p.1.2
      (mem_phaseMultiIndices.mp p.2)
  classical
  choose Kp hKp_nn hKp_bd using hp_bd
  let Kmax : ℝ :=
    ∑ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m }, Kp p
  let K : ℝ := Kmax * Real.sqrt ((phaseMultiIndices d m).card : ℝ)
  have hKmax_nn : 0 ≤ Kmax := Finset.sum_nonneg fun p _ ↦ hKp_nn p
  refine ⟨K, mul_nonneg hKmax_nn (Real.sqrt_nonneg _),
    fun {θ} hθ_m {Mθ} hθ_bd {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_sm hC_nu ↦ ?_⟩
  have hC_m : ∀ p ∈ phaseMultiIndices d m,
      Measurable (Function.uncurry (phasePartialDeriv p.1 p.2 C)) := fun p hp ↦ by
    have hord := mem_phaseMultiIndices.mp hp
    have hsm := IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2
      (hC_sm.of_le (by exact_mod_cast (by omega : 0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ m)))
    exact hsm.continuous.measurable
  refine ⟨fun p hp ↦ (hKp_bd ⟨p, hp⟩ hθ_m hθ_bd hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu
    (hC_m p hp) (hC_nu p hp)).1, ?_⟩
  let A_f : ℝ := max Mθ 0 *
    (Real.sqrt (phaseNormSq d m g) * Real.sqrt (phaseNuNormSq d γ b N h) +
      Real.sqrt (phaseNuNormSq d γ b m g) * Real.sqrt (phaseNormSq d N h) +
      Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b m h) +
      Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d m h) +
      Real.sqrt (phaseNormSq d (m - 1) g) * Real.sqrt (phaseNuNormSq d γ b (m - 1) h) +
      Real.sqrt (phaseNuNormSq d γ b (m - 1) g) * Real.sqrt (phaseNormSq d (m - 1) h))
  have hA_nn : 0 ≤ A_f := mul_nonneg (le_max_right _ _)
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  let cν : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 C q.1 q.2) ^ 2
  have hcν_le : ∀ p ∈ phaseMultiIndices d m, Real.sqrt (cν p) ≤
      Real.sqrt (phaseNuNormSq d γ b m C) := fun p hp ↦
    Real.sqrt_le_sqrt (integral_nu_mul_sq_le_phaseNuNormSq hd hγ₀ hγ₁ hb
      ((mem_phaseMultiIndices (d := d) (N := m)).mp hp))
  have hterm : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m },
      |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv p.1.1 p.1.2 (fun y w ↦ guoGammaWith d γ b θ (g y) (h y) w) q.1 q.2 *
          phasePartialDeriv p.1.1 p.1.2 C q.1 q.2| ≤
        Kp p * A_f * Real.sqrt (phaseNuNormSq d γ b m C) := fun p ↦ by
    have hb1 := (hKp_bd p hθ_m hθ_bd hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu
      (hC_m p.1 p.2) (hC_nu p.1 p.2)).2
    have h2 : Kp p * A_f * Real.sqrt (cν p.1) ≤
        Kp p * A_f * Real.sqrt (phaseNuNormSq d γ b m C) :=
      mul_le_mul_of_nonneg_left (hcν_le p.1 p.2) (mul_nonneg (hKp_nn p) hA_nn)
    exact hb1.trans (le_trans (le_of_eq (by dsimp only [A_f, cν]; ring)) h2)
  rw [(Finset.sum_coe_sort (phaseMultiIndices d m) _).symm]
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hsqrt_ge : 1 ≤ Real.sqrt ((phaseMultiIndices d m).card : ℝ) := Real.one_le_sqrt.mpr <| by
    exact_mod_cast Finset.card_pos.mpr
      ⟨((0 : Fin d → ℕ), (0 : Fin d → ℕ)), mem_phaseMultiIndices.mpr (by simp)⟩
  calc Kmax * A_f * Real.sqrt (phaseNuNormSq d γ b m C)
      ≤ (Kmax * Real.sqrt ((phaseMultiIndices d m).card : ℝ)) * A_f *
          Real.sqrt (phaseNuNormSq d γ b m C) := by
        gcongr; exact le_mul_of_one_le_right hKmax_nn hsqrt_ge
    _ = _ := by dsimp only [K, A_f]; ring

theorem exists_phase_guoGamma_tame_const {d N m : ℕ} (hd : 2 ≤ d)
    (hN : d + 2 ≤ N) (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {g h C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ g → (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
        HasPhaseNuNorm d γ b m g →
        IsPhaseSmooth d ∞ h → (∀ k : ℕ, phaseSobolevENorm k h < ⊤) →
        HasPhaseNuNorm d γ b m h →
        IsPhaseSmooth d m C → HasPhaseNuNorm d γ b m C →
        (∀ p ∈ phaseMultiIndices d m,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGamma d γ b (g y) (h y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2) (volume.prod volume)) ∧
        ∑ p ∈ phaseMultiIndices d m,
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGamma d γ b (g y) (h y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2| ≤
          K * (Real.sqrt (phaseNormSq d m g) * Real.sqrt (phaseNuNormSq d γ b N h) +
              Real.sqrt (phaseNuNormSq d γ b m g) * Real.sqrt (phaseNormSq d N h) +
              Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b m h) +
              Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d m h) +
              Real.sqrt (phaseNormSq d (m - 1) g) * Real.sqrt (phaseNuNormSq d γ b (m - 1) h) +
              Real.sqrt (phaseNuNormSq d γ b (m - 1) g) *
                Real.sqrt (phaseNormSq d (m - 1) h)) *
            Real.sqrt (phaseNuNormSq d γ b m C) := by
  obtain ⟨K, hK_nn, hbd⟩ := exists_phase_guoGammaWith_tame_const hd hN hm hγ₀ hγ₁ hb
  refine ⟨K, hK_nn, fun {g h C} hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_sm hC_nu ↦ ?_⟩
  obtain ⟨hInt, hBd⟩ := hbd (θ := fun _ ↦ (1 : ℝ)) measurable_const (Mθ := 1)
    (fun _ ↦ by norm_num) hg_sm hg_fin hg_nu hh_sm hh_fin hh_nu hC_sm hC_nu
  have heq : (fun y w ↦ guoGamma d γ b (g y) (h y) w) =
      fun y w ↦ guoGammaWith d γ b (fun _ ↦ 1) (g y) (h y) w := by
    ext y w; rw [guoGammaWith_one]
  rw [heq]; exact ⟨hInt, by simpa [max_eq_left zero_le_one] using hBd⟩

end TamePhaseTrilinear

/-! ### Section 2: Phase-Space $O(R^\gamma)$ $L^2$ Bounds for `thetaR γ R` -/

section PhaseThetaRL2

private lemma phase_l2_lift_of_vel_l2 {d : ℕ}
    {op B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hop_m : Measurable (Function.uncurry op))
    (hB_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B q.1 q.2) ^ 2) (volume.prod volume))
    {M₀ : ℝ} (_hM₀ : 0 ≤ M₀)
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
  rw [Measure.volume_eq_prod, integral_prod _ hInt, integral_prod _ hB_l2, ← integral_const_mul]
  exact integral_mono_ae hlhs_x_int houter_int (hvel.mono fun _ hx ↦ hx.2)

private lemma list_forall_sq_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Params : Type*} (H : ι → Params → Prop)
    (f : Params → ι → α → ℝ) (R : Params → ℝ)
    (_hR_nn : ∀ p, 0 ≤ R p)
    (L : List ι)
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

private lemma single_deriv_guoGamma_thetaR_l2 {d m : ℕ} (hd : 2 ≤ d)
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
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ m) (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ m)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ m ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ m) :
    let A := phasePartialDeriv α₁ β₁ g
    let B := phasePartialDeriv α₂ β₂ h
    let op : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
      guoGammaWith d γ b (thetaR γ R) (A x) (B x) v
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (op q.1 q.2) ^ 2) ≤
      max (torusSobolevConst d) 1 * K₀ * R ^ (2 * γ) *
        phaseNormSq d m g * phaseNormSq d m h := by
  have hg_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 g q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hg_sm.of_infty) (hg_fin m)
      (mem_phaseMultiIndices.mp hp)
  have hh_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hh_sm.of_infty) (hh_fin m)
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
          CS * phaseNormSq d m g := fun x ↦ by
      obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
        (hg_sm.of_infty) hg_l2 hsob1 x
      exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m g))⟩
    let M₀ : ℝ := CS * K₀ * R ^ (2 * γ) * phaseNormSq d m g
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK₀_nn) hR2g)
      (phaseNormSq_nonneg d m g)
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
          K₀ * R ^ (2 * γ) * (CS * phaseNormSq d m g) *
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) := by
        gcongr; exact (hA_x x).2
      exact h1.trans_eq (by dsimp only [M₀]; ring)
    obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2 hop_m hB_l2 hM₀_nn hvel_ae
    refine ⟨hInt, hBd.trans ?_⟩
    have hB_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α₂ β₂ h q.1 q.2) ^ 2) ≤ phaseNormSq d m h :=
      integral_sq_le_phaseNormSq hs2
    exact (mul_le_mul_of_nonneg_left hB_le hM₀_nn).trans_eq rfl
  · have hB_x : ∀ x, Integrable (fun v ↦ (phasePartialDeriv α₂ β₂ h x v) ^ 2) volume ∧
        (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
          CS * phaseNormSq d m h := fun x ↦ by
      obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
        (hh_sm.of_infty) hh_l2 hsob2 x
      exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m h))⟩
    let M₀ : ℝ := CS * K₀ * R ^ (2 * γ) * phaseNormSq d m h
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK₀_nn) hR2g)
      (phaseNormSq_nonneg d m h)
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
          (CS * phaseNormSq d m h) := by
        gcongr; exact (hB_x x).2
      exact h1.trans_eq (by dsimp only [M₀]; ring)
    obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2 hop_m hA_l2 hM₀_nn hvel_ae
    refine ⟨hInt, hBd.trans ?_⟩
    have hA_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α₁ β₁ g q.1 q.2) ^ 2) ≤ phaseNormSq d m g :=
      integral_sq_le_phaseNormSq hs1
    exact (mul_le_mul_of_nonneg_left hA_le hM₀_nn).trans_eq (by dsimp only [M₀]; ring)

private lemma single_deriv_phaseShift_diff_thetaR_l2 {d m : ℕ} (hd : 2 ≤ d)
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
    (hs1 : ∑ i, α₁ i + ∑ i, β₁ i ≤ m) (hs2 : ∑ i, α₂ i + ∑ i, β₂ i ≤ m)
    (hsobolev : d / 2 + 1 + ∑ i, α₁ i + ∑ i, β₁ i ≤ m ∨
      d / 2 + 1 + ∑ i, α₂ i + ∑ i, β₂ i ≤ m) :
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
        R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h := by
  have hf1_qm := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv δ
  have hf1_m : Measurable (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w))) :=
    hf1_qm.1.continuous.measurable
  have hg_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 g q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hg_sm.of_infty) (hg_fin m)
      (mem_phaseMultiIndices.mp hp)
  have hh_l2 : ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
    integrable_sq_phasePartialDeriv_of_enorm (hh_sm.of_infty) (hh_fin m)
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
  have lift_one : ∀ {K_op : ℝ} (hK_nn : 0 ≤ K_op)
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
        CS * K_op * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h := by
    intro K_op hK_nn op hop_m hvop
    rcases hsobolev with hsob1 | hsob2
    · have hA_x : ∀ x,
          Integrable (fun v ↦ (phasePartialDeriv α₁ β₁ g x v) ^ 2) volume ∧
          (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) ≤
            CS * phaseNormSq d m g := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
          (hg_sm.of_infty) hg_l2 hsob1 x
        exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m g))⟩
      let M₀ : ℝ := CS * K_op * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m g
      have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK_nn)
        (sq_nonneg _)) hR2g) (phaseNormSq_nonneg d m g)
      have hvel_ae : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
          Integrable (fun v ↦ (op x v) ^ 2) volume ∧
          (∫ v, (op x v) ^ 2) ≤ M₀ * ∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2 := by
        filter_upwards [hB_l2.prod_right_ae] with x hBx
        obtain ⟨hvI, hvB⟩ := hvop x (hAm x) (hBm x) (hA_x x).1 hBx
        refine ⟨hvI, hvB.trans ?_⟩
        have h1 : K_op * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
            (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) *
            (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            K_op * R ^ (2 * γ) * (max C₁ 0) ^ 2 * (CS * phaseNormSq d m g) *
            (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) := by
          gcongr; exact (hA_x x).2
        exact h1.trans_eq (by dsimp only [M₀]; ring)
      obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2 hop_m hB_l2 hM₀_nn hvel_ae
      refine ⟨hInt, hBd.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (integral_sq_le_phaseNormSq hs2) hM₀_nn).trans_eq rfl
    · have hB_x : ∀ x,
          Integrable (fun v ↦ (phasePartialDeriv α₂ β₂ h x v) ^ 2) volume ∧
          (∫ v, (phasePartialDeriv α₂ β₂ h x v) ^ 2) ≤
            CS * phaseNormSq d m h := fun x ↦ by
        obtain ⟨hx1, hx2⟩ := integral_vel_sq_phasePartialDeriv_le_of_add hd
          (hh_sm.of_infty) hh_l2 hsob2 x
        exact ⟨hx1, hx2.trans (mul_le_mul_of_nonneg_right hCS_tor (phaseNormSq_nonneg d m h))⟩
      let M₀ : ℝ := CS * K_op * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m h
      have hM₀_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCS_nn hK_nn)
        (sq_nonneg _)) hR2g) (phaseNormSq_nonneg d m h)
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
            (∫ v, (phasePartialDeriv α₁ β₁ g x v) ^ 2) * (CS * phaseNormSq d m h) := by
          gcongr; exact (hB_x x).2
        exact h1.trans_eq (by dsimp only [M₀]; ring)
      obtain ⟨hInt, hBd⟩ := phase_l2_lift_of_vel_l2 hop_m hA_l2 hM₀_nn hvel_ae
      refine ⟨hInt, hBd.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (integral_sq_le_phaseNormSq hs1) hM₀_nn).trans_eq
        (by dsimp only [M₀]; ring)
  obtain ⟨hI1, hB1⟩ := lift_one hK1_nn hm1 (fun x ↦ hvel1 hR hf1_m hf1_bd x)
  obtain ⟨hI2, hB2⟩ := lift_one hK2_nn hm2 (fun x ↦ hvel2 hR hf1_m hf1_bd x)
  have hop_aem : AEStronglyMeasurable (Function.uncurry fun x v ↦
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (gainShiftA d) (gainShiftB d)
        (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v -
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
        (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) x v)
      (volume.prod volume) :=
    (hm1.sub hm2).aestronglyMeasurable
  have hMaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * ((guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) ^ 2 +
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) ^ 2))
      (volume.prod volume) := (hI1.add hI2).const_mul 2
  have hle : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) ^ 2 ≤
      2 * ((guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) ^ 2 +
        (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g)
          (phasePartialDeriv α₂ β₂ h) q.1 q.2) ^ 2) := fun q ↦ by
    nlinarith [sq_nonneg (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d)
        (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 +
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
        (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2)]
  have hInt : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (gainShiftA d) (gainShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2 -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
          (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2) ^ 2)
      (volume.prod volume) :=
    hMaj.mono' (hop_aem.pow 2) (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
  refine ⟨hop_aem, hInt, ?_⟩
  let A1 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (gainShiftA d) (gainShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2
  let A2 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) (lossShiftA d) (lossShiftB d)
      (velOnlyMultiDeriv δ (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α₁ β₁ g) (phasePartialDeriv α₂ β₂ h) q.1 q.2
  have hadd_int : (∫ q, 2 * (A1 q ^ 2 + A2 q ^ 2)) =
      2 * ((∫ q, A1 q ^ 2) + ∫ q, A2 q ^ 2) := by
    rw [integral_const_mul]
    congr 1
    exact integral_add hI1 hI2
  change (∫ q, (A1 q - A2 q) ^ 2) ≤ _
  calc (∫ q, (A1 q - A2 q) ^ 2)
      ≤ ∫ q, 2 * (A1 q ^ 2 + A2 q ^ 2) := integral_mono hInt hMaj hle
    _ = 2 * ((∫ q, A1 q ^ 2) + ∫ q, A2 q ^ 2) := hadd_int
    _ ≤ 2 * (CS * K1 * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h +
          CS * K2 * (max C₁ 0) ^ 2 * R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h) := by
        gcongr
    _ = 2 * CS * (K1 + K2) * (max C₁ 0) ^ 2 * R ^ (2 * γ) *
          phaseNormSq d m g * phaseNormSq d m h := by ring

private structure PhaseThetaRL2Params (d : ℕ) where
  R : ℝ
  hR : 0 < R
  g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hg_sm : IsPhaseSmooth d ∞ g
  hg_fin : ∀ k : ℕ, phaseSobolevENorm k g < ⊤
  h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  hh_sm : IsPhaseSmooth d ∞ h
  hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤

private lemma phasePartialDeriv_guoGamma_thetaR_l2_single {d m : ℕ} (hd : 2 ≤ d)
    (hm : d + 2 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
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
            K * R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h := by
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
    exact single_deriv_guoGamma_thetaR_l2 hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := 0) (β₁ := 0) (α₂ := 0) (β₂ := 0)
      (by simp) (by simp) (Or.inl (by simp; omega))
  · have hm_pos : 1 ≤ ∑ i, α i + ∑ i, β i := Nat.pos_of_ne_zero hm0
    obtain ⟨L, hL_prop, hL_eq⟩ := exists_phasePartialDeriv_guoGammaWith α β hm_pos
    let P := PhaseThetaRL2Params d
    let Rp : P → ℝ := fun p ↦ p.R ^ (2 * γ) * phaseNormSq d m p.g * phaseNormSq d m p.h
    have hRp_nn : ∀ p : P, 0 ≤ Rp p := fun p ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg p.hR.le _) (phaseNormSq_nonneg d m p.g))
      (phaseNormSq_nonneg d m p.h)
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
      rcases hL_prop t ht with ⟨ht1, ht2, _, _⟩
      have hs1 : ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ m := by
        have ha : t.2.1.1 ≤ α := ht1 ▸ fun i ↦ Nat.le_add_right _ _
        have hb' : t.2.1.2 ≤ β := fun i ↦ by have := congrFun ht2 i; dsimp at this ⊢; omega
        exact (Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ ha i)
          (Finset.sum_le_sum fun i _ ↦ hb' i)).trans hαβ
      have hs2 : ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ m := by
        have ha : t.2.2.1 ≤ α := ht1 ▸ fun i ↦ Nat.le_add_left _ _
        have hb' : t.2.2.2 ≤ β := fun i ↦ by have := congrFun ht2 i; dsimp at this ⊢; omega
        exact (Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ ha i)
          (Finset.sum_le_sum fun i _ ↦ hb' i)).trans hαβ
      have hsum12 : (∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i) +
          (∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i) ≤ m := by
        have ha : ∑ i, t.2.1.1 i + ∑ i, t.2.2.1 i = ∑ i, α i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ congrFun ht1 i
        have hb' : ∑ i, t.2.1.2 i + ∑ i, t.2.2.2 i ≤ ∑ i, β i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ by
            have := congrFun ht2 i; dsimp at this ⊢; omega
        omega
      have hsob : d / 2 + 1 + ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i ≤ m ∨
          d / 2 + 1 + ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i ≤ m := by
        have hm' := sobolev_add_min_le_N hm hsum12; omega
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
      obtain ⟨hAem, hI, hB⟩ := single_deriv_phaseShift_diff_thetaR_l2 hd hγ₀ hγ₁ hb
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
    obtain ⟨KL, hKL_nn, hKL⟩ := list_forall_sq_sum (fun _ _ ↦ True) fL Rp hRp_nn L hL_term
    obtain ⟨KR, hKR_nn, hKR⟩ := list_forall_sq_sum (fun _ _ ↦ True) fR Rp hRp_nn L hR_term
    let K : ℝ := 4 * (2 * (max (torusSobolevConst d) 1 * Kg)) + 2 * (KL + KR)
    have hK_nn : 0 ≤ K := add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hKg_nn)))
      (mul_nonneg (by norm_num) (add_nonneg hKL_nn hKR_nn))
    refine ⟨K, hK_nn, fun {R} hR {g h} hg_sm hg_fin hh_sm hh_fin ↦ ?_⟩
    let p : P := ⟨R, hR, g, hg_sm, hg_fin, h, hh_sm, hh_fin⟩
    have hg_bdd := hasPhaseBoundedDerivs_of_infty hg_sm hg_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    have hh_bdd := hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (2 * (∑ i, α i + ∑ i, β i + 1))
    obtain ⟨hI1, hB1⟩ := single_deriv_guoGamma_thetaR_l2 hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := α) (β₁ := β) (α₂ := 0) (β₂ := 0)
      hαβ (by simp) (Or.inr (by simp; omega))
    obtain ⟨hI2, hB2⟩ := single_deriv_guoGamma_thetaR_l2 hd hγ₀ hγ₁ hb Kg hKg_nn
      (fun {_} hR' {_ _} hAm hBm hAl2 hBl2 ↦ hvelG hR' hAm hBm hAl2 hBl2)
      hR hg_sm hg_fin hh_sm hh_fin (α₁ := 0) (β₁ := 0) (α₂ := α) (β₂ := β)
      (by simp) hαβ (Or.inl (by simp; omega))
    simp only [phasePartialDeriv_zero_zero] at hI1 hB1 hI2 hB2
    obtain ⟨hAL, hIL, hBL⟩ := hKL p fun _ _ ↦ trivial
    obtain ⟨hAR, hIR, hBR⟩ := hKR p fun _ _ ↦ trivial
    have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
      rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
    have hsm_all : IsPhaseSmooth d 0
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) :=
      isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb (measurable_thetaR γ R) hth_bd
        0 (hasPhaseBoundedDerivs_of_infty hg_sm hg_fin 0)
        (hasPhaseBoundedDerivs_of_infty hh_sm hh_fin 0)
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
    calc (∫ q, (T1 q + T2 q + (1 / 2 : ℝ) * (TL q + TR q)) ^ 2)
        ≤ ∫ q, 4 * ((T1 q) ^ 2 + (T2 q) ^ 2) + ((TL q) ^ 2 + (TR q) ^ 2) :=
          integral_mono hInt hMaj hle
      _ = 4 * ((∫ q, (T1 q) ^ 2) + ∫ q, (T2 q) ^ 2) +
            ((∫ q, (TL q) ^ 2) + ∫ q, (TR q) ^ 2) := hMaj_int
      _ ≤ 4 * (max (torusSobolevConst d) 1 * Kg * R ^ (2 * γ) *
              phaseNormSq d m g * phaseNormSq d m h +
            max (torusSobolevConst d) 1 * Kg * R ^ (2 * γ) *
              phaseNormSq d m g * phaseNormSq d m h) +
          (KL * Rp p + KR * Rp p) := by gcongr
      _ ≤ K * R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h := by
          dsimp only [K, Rp, p]
          have hnn : 0 ≤ (KL + KR) * (R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h) :=
            mul_nonneg (add_nonneg hKL_nn hKR_nn) (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg hR.le _) (phaseNormSq_nonneg d m g)) (phaseNormSq_nonneg d m h))
          linarith

theorem exists_phase_guoGamma_thetaR_l2_const {d m : ℕ} (hd : 2 ≤ d) (hm : d + 2 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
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
            K * R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h := by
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
              Kp * R ^ (2 * γ) * phaseNormSq d m g * phaseNormSq d m h :=
    fun p ↦ phasePartialDeriv_guoGamma_thetaR_l2_single hd hm hγ₀ hγ₁ hb p.1.1 p.1.2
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

end PhaseThetaRL2

end MeasureTheory
