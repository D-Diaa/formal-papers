/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDiss

/-!
# Macroscopic PDE identities and moment conservation

This module proves time-differentiation identities for `macroPairing` products along
`IsGuoApproxPdeSolOn`, splits `macroPairing d (phasePartialDeriv α 0 (guoPdeRhs ...))`,
and establishes exact conservation of the `d + 2` hydrodynamic moments `(a, b, c)` along
regular approximate solutions.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section MacroPdeIdentities

private lemma list_map_sum_mul {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map f).sum * c = (L.map fun a ↦ f a * c).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [add_mul, ih]

lemma hasDerivWithinAt_macroPairing {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v)
    (α β : Fin d → ℕ) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      HasDerivWithinAt (fun s ↦ macroPairing d (phasePartialDeriv α β (h s)) ζ x)
        (macroPairing d (phasePartialDeriv α β (guoPdeRhs d γ b θ (h t))) ζ x)
        (Set.Icc (0 : ℝ) T) t) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin d),
      |macroPairing d (phasePartialDeriv α β (h s)) ζ x| ≤ B ∧
      |macroPairing d (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s))) ζ x| ≤ B := by
  obtain ⟨hderiv_pt, M, hM_l2, hM_bd⟩ := hs.deriv_and_dom α β
  let k : ℕ := ∑ i, α i + ∑ i, β i
  have hζ_l2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (ζ v) ^ 2) volume :=
    integrable_sq_of_le_qM hζ_meas hbd
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ (M v) ^ 2 + (ζ v) ^ 2
  have hbound_int : Integrable bound volume := hM_l2.add hζ_l2
  have hF_meas : ∀ (x : UnitAddTorus (Fin d)) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      AEStronglyMeasurable (fun v ↦ phasePartialDeriv α β (h s) x v * ζ v) volume := by
    intro x s hss
    have hc : Continuous (fun v ↦ phasePartialDeriv α β (h s) x v) :=
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
        ((hs.smooth s hss).of_infty)).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact hc.aestronglyMeasurable.mul hζ_meas
  have hF_int : ∀ (x : UnitAddTorus (Fin d)) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      Integrable (fun v ↦ phasePartialDeriv α β (h s) x v * ζ v) volume := by
    intro x s hss
    refine hbound_int.mono' (hF_meas x s hss) (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [(hM_bd s hss x v).1, abs_nonneg (phasePartialDeriv α β (h s) x v),
      abs_nonneg (ζ v), sq_abs (M v), sq_abs (ζ v),
      sq_nonneg (|phasePartialDeriv α β (h s) x v| - |ζ v|)]
  have hF'_meas : ∀ (x : UnitAddTorus (Fin d)) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      AEStronglyMeasurable
        (fun v ↦ phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v * ζ v) volume := by
    intro x s hss
    have hrhs_sm : IsPhaseSmooth d (k : ℕ) (guoPdeRhs d γ b θ (h s)) :=
      isPhaseSmooth_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd k
        ((hs.smooth s hss).of_infty) (hs.hasPhaseBoundedDerivs hss (2 * k))
    have hc : Continuous (fun v ↦ phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v) :=
      (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
        (hrhs_sm.of_le (by exact_mod_cast by simp [k]))).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact hc.aestronglyMeasurable.mul hζ_meas
  have hF'_int : ∀ (x : UnitAddTorus (Fin d)) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      Integrable (fun v ↦
        phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v * ζ v) volume := by
    intro x s hss
    refine hbound_int.mono' (hF'_meas x s hss) (.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [(hM_bd s hss x v).2,
      abs_nonneg (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v),
      abs_nonneg (ζ v), sq_abs (M v), sq_abs (ζ v),
      sq_nonneg (|phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v| - |ζ v|)]
  refine ⟨fun t ht x ↦ ?_, ∫ v, bound v,
    integral_nonneg fun v ↦ by positivity, fun s hss x ↦ ?_⟩
  · have hderiv : ∀ᵐ v ∂volume, ∀ s ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun u ↦ phasePartialDeriv α β (h u) x v * ζ v)
          (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v * ζ v)
          (Set.Icc (0 : ℝ) T) s :=
      .of_forall fun v s hss ↦ (hderiv_pt s hss x v).mul_const (ζ v)
    have hbound : ∀ᵐ v ∂volume, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v * ζ v‖ ≤ bound v := by
      refine .of_forall fun v s hss ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [(hM_bd s hss x v).2,
        abs_nonneg (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v),
        abs_nonneg (ζ v), sq_abs (M v), sq_abs (ζ v),
        sq_nonneg (|phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v| - |ζ v|)]
    exact (hasDerivWithinAt_integral_of_dominated_icc (hF_meas x) (hF_int x)
      (hF'_meas x) hderiv bound hbound_int hbound ht).2
  · refine ⟨?_, ?_⟩
    · calc |macroPairing d (phasePartialDeriv α β (h s)) ζ x|
          ≤ ∫ v, |phasePartialDeriv α β (h s) x v * ζ v| := abs_integral_le_integral_abs
        _ ≤ ∫ v, bound v := integral_mono (hF_int x s hss).abs hbound_int fun v ↦ by
            rw [abs_mul]
            nlinarith [(hM_bd s hss x v).1, abs_nonneg (phasePartialDeriv α β (h s) x v),
              abs_nonneg (ζ v), sq_abs (M v), sq_abs (ζ v),
              sq_nonneg (|phasePartialDeriv α β (h s) x v| - |ζ v|)]
    · calc |macroPairing d (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s))) ζ x|
          ≤ ∫ v, |phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v * ζ v| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ v, bound v := integral_mono (hF'_int x s hss).abs hbound_int fun v ↦ by
            rw [abs_mul]
            nlinarith [(hM_bd s hss x v).2,
              abs_nonneg (phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v),
              abs_nonneg (ζ v), sq_abs (M v), sq_abs (ζ v),
              sq_nonneg (|phasePartialDeriv α β (guoPdeRhs d γ b θ (h s)) x v| - |ζ v|)]

lemma continuous_macroPairing_of_dom {d : ℕ}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    {M : EuclideanSpace ℝ (Fin d) → ℝ} (hM_l2 : Integrable (fun v ↦ (M v) ^ 2) volume)
    (hf_bd : ∀ x v, |f x v| ≤ M v)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v) :
    Continuous (macroPairing d f ζ) := by
  have hζ_l2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (ζ v) ^ 2) volume :=
    integrable_sq_of_le_qM hζ_meas hbd
  refine continuous_of_dominated (fun x ↦ ?_) (fun x ↦ .of_forall fun v ↦ ?_)
    (hM_l2.add hζ_l2) (.of_forall fun v ↦ ?_)
  · exact (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hζ_meas
  · rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    nlinarith [hf_bd x v, abs_nonneg (f x v), abs_nonneg (ζ v), sq_abs (M v), sq_abs (ζ v),
      sq_nonneg (|f x v| - |ζ v|)]
  · exact (hf_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const

lemma hasDerivWithinAt_integral_macroPairing_mul {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h)
    {ζ₁ ζ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ₁_m : AEStronglyMeasurable ζ₁ volume)
    {C₁ : ℝ} (hbd₁ : ∀ v, |ζ₁ v| ≤ C₁ * qM d v)
    (hζ₂_m : AEStronglyMeasurable ζ₂ volume)
    {C₂ : ℝ} (hbd₂ : ∀ v, |ζ₂ v| ≤ C₂ * qM d v)
    (α₁ β₁ α₂ β₂ : Fin d → ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (fun s ↦ ∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv α₁ β₁ (h s)) ζ₁ x *
          macroPairing d (phasePartialDeriv α₂ β₂ (h s)) ζ₂ x)
      ((∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv α₁ β₁ (guoPdeRhs d γ b θ (h t))) ζ₁ x *
          macroPairing d (phasePartialDeriv α₂ β₂ (h t)) ζ₂ x) +
       ∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv α₁ β₁ (h t)) ζ₁ x *
          macroPairing d (phasePartialDeriv α₂ β₂ (guoPdeRhs d γ b θ (h t))) ζ₂ x)
      (Set.Icc (0 : ℝ) T) t := by
  obtain ⟨hd₁, B₁, _, hB₁⟩ :=
    hasDerivWithinAt_macroPairing hd hγ₀ hγ₁ hb hθ_m hθ_bd hs hζ₁_m hbd₁ α₁ β₁
  obtain ⟨hd₂, B₂, _, hB₂⟩ :=
    hasDerivWithinAt_macroPairing hd hγ₀ hγ₁ hb hθ_m hθ_bd hs hζ₂_m hbd₂ α₂ β₂
  obtain ⟨_, M₁, hM₁_l2, hM₁_bd⟩ := hs.deriv_and_dom α₁ β₁
  obtain ⟨_, M₂, hM₂_l2, hM₂_bd⟩ := hs.deriv_and_dom α₂ β₂
  let k₁ : ℕ := ∑ i, α₁ i + ∑ i, β₁ i
  let k₂ : ℕ := ∑ i, α₂ i + ∑ i, β₂ i
  let P₁ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    macroPairing d (phasePartialDeriv α₁ β₁ (h s)) ζ₁ x
  let P₂ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    macroPairing d (phasePartialDeriv α₂ β₂ (h s)) ζ₂ x
  let Q₁ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    macroPairing d (phasePartialDeriv α₁ β₁ (guoPdeRhs d γ b θ (h s))) ζ₁ x
  let Q₂ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    macroPairing d (phasePartialDeriv α₂ β₂ (guoPdeRhs d γ b θ (h s))) ζ₂ x
  have hP_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (P₁ s) ∧ Continuous (P₂ s) := by
    intro s hss
    have hc1 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α₁ β₁
      ((hs.smooth s hss).of_infty)).continuous
    have hc2 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α₂ β₂
      ((hs.smooth s hss).of_infty)).continuous
    exact ⟨continuous_macroPairing_of_dom hc1 hM₁_l2
        (fun x v ↦ (hM₁_bd s hss x v).1) hζ₁_m hbd₁,
      continuous_macroPairing_of_dom hc2 hM₂_l2
        (fun x v ↦ (hM₂_bd s hss x v).1) hζ₂_m hbd₂⟩
  have hQ_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (Q₁ s) ∧ Continuous (Q₂ s) := by
    intro s hss
    have hr1 : IsPhaseSmooth d (k₁ : ℕ) (guoPdeRhs d γ b θ (h s)) :=
      isPhaseSmooth_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd k₁
        ((hs.smooth s hss).of_infty) (hs.hasPhaseBoundedDerivs hss (2 * k₁))
    have hr2 : IsPhaseSmooth d (k₂ : ℕ) (guoPdeRhs d γ b θ (h s)) :=
      isPhaseSmooth_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd k₂
        ((hs.smooth s hss).of_infty) (hs.hasPhaseBoundedDerivs hss (2 * k₂))
    have hc1 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α₁ β₁
      (hr1.of_le (by exact_mod_cast by simp [k₁]))).continuous
    have hc2 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α₂ β₂
      (hr2.of_le (by exact_mod_cast by simp [k₂]))).continuous
    exact ⟨continuous_macroPairing_of_dom hc1 hM₁_l2
        (fun x v ↦ (hM₁_bd s hss x v).2) hζ₁_m hbd₁,
      continuous_macroPairing_of_dom hc2 hM₂_l2
        (fun x v ↦ (hM₂_bd s hss x v).2) hζ₂_m hbd₂⟩
  let F : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦ P₁ s x * P₂ s x
  let F' : ℝ → UnitAddTorus (Fin d) → ℝ :=
    fun s x ↦ Q₁ s x * P₂ s x + P₁ s x * Q₂ s x
  have hF_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F s) volume := fun s hss ↦
    ((hP_cont s hss).1.mul (hP_cont s hss).2).aestronglyMeasurable
  have hF_int : ∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (F s) volume := fun s hss ↦
    ((hP_cont s hss).1.mul (hP_cont s hss).2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : ∀ s ∈ Set.Icc (0 : ℝ) T, AEStronglyMeasurable (F' s) volume := fun s hss ↦
    (((hQ_cont s hss).1.mul (hP_cont s hss).2).add
      ((hP_cont s hss).1.mul (hQ_cont s hss).2)).aestronglyMeasurable
  have hderiv : ∀ᵐ x ∂volume, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u ↦ F u x) (F' s x) (Set.Icc (0 : ℝ) T) s :=
    .of_forall fun x s hss ↦ (hd₁ s hss x).mul (hd₂ s hss x)
  have hbound_int : Integrable (fun _ : UnitAddTorus (Fin d) ↦ 2 * (B₁ * B₂)) volume :=
    integrable_const _
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖F' s x‖ ≤ 2 * (B₁ * B₂) := by
    refine .of_forall fun x s hss ↦ ?_
    have h1 := hB₁ s hss x
    have h2 := hB₂ s hss x
    rw [Real.norm_eq_abs]
    calc |Q₁ s x * P₂ s x + P₁ s x * Q₂ s x|
        ≤ |Q₁ s x * P₂ s x| + |P₁ s x * Q₂ s x| := abs_add_le _ _
      _ = |Q₁ s x| * |P₂ s x| + |P₁ s x| * |Q₂ s x| := by rw [abs_mul, abs_mul]
      _ ≤ B₁ * B₂ + B₁ * B₂ := by
        gcongr <;> [exact h1.2; exact h2.1; exact h1.1; exact h2.2]
      _ = 2 * (B₁ * B₂) := by ring
  obtain ⟨_, hmain⟩ := hasDerivWithinAt_integral_of_dominated_icc hF_meas hF_int hF'_meas hderiv
    _ hbound_int hbound ht
  have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ Q₁ t x * P₂ t x) volume :=
    ((hQ_cont t ht).1.mul (hP_cont t ht).2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : UnitAddTorus (Fin d) ↦ P₁ t x * Q₂ t x) volume :=
    ((hP_cont t ht).1.mul (hQ_cont t ht).2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ x : UnitAddTorus (Fin d), F' t x) =
      (∫ x : UnitAddTorus (Fin d), Q₁ t x * P₂ t x) +
        ∫ x : UnitAddTorus (Fin d), P₁ t x * Q₂ t x :=
    integral_add hint1 hint2
  simpa only [hsplit] using hmain

private lemma torusDeriv_guoGammaWith {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (j : Fin d) {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasPhaseBoundedDerivs d 4 g) (hh : HasPhaseBoundedDerivs d 4 h) :
    ∀ x v, torusDeriv j (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') x v =
      guoGammaWith d γ b θ (torusDeriv j g x) (h x) v +
      guoGammaWith d γ b θ (g x) (torusDeriv j h x) v := by
  have hm : 1 ≤ ∑ i, (Pi.single j 1 : Fin d → ℕ) i + ∑ i, (0 : Fin d → ℕ) i := by
    simp
  obtain ⟨L₀, hL₀_prop, hL₀_eq⟩ :=
    exists_phasePartialDeriv_guoGammaWith (Pi.single j 1) 0 hm
  have hL₀_nil : L₀ = [] := by
    cases L₀ with
    | nil => rfl
    | cons t ts =>
      have ht := hL₀_prop t List.mem_cons_self
      have h1 : ∑ i, t.2.1.1 i = 0 := by
        have hlt := ht.2.2.1
        simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte] at hlt
        omega
      have h2 : ∑ i, t.2.2.1 i = 0 := by
        have hlt := ht.2.2.2
        simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte] at hlt
        omega
      have h1j : t.2.1.1 j = 0 :=
        Finset.sum_eq_zero_iff.mp h1 j (Finset.mem_univ j)
      have h2j : t.2.2.1 j = 0 :=
        Finset.sum_eq_zero_iff.mp h2 j (Finset.mem_univ j)
      have hsumj := congrFun ht.1 j
      simp only [Pi.add_apply, Pi.single_eq_same] at hsumj
      omega
  have hord : 2 * (∑ i, (Pi.single j 1 : Fin d → ℕ) i +
      ∑ i, (0 : Fin d → ℕ) i + 1) = 4 := by
    simp
  have hg4 : HasPhaseBoundedDerivs d
      (2 * (∑ i, (Pi.single j 1 : Fin d → ℕ) i + ∑ i, (0 : Fin d → ℕ) i + 1)) g :=
    hord ▸ hg
  have hh4 : HasPhaseBoundedDerivs d
      (2 * (∑ i, (Pi.single j 1 : Fin d → ℕ) i + ∑ i, (0 : Fin d → ℕ) i + 1)) h :=
    hord ▸ hh
  intro x v
  have heq := hL₀_eq hd hγ₀ hγ₁ hb hθ_m hθ_bd hg4 hh4 x v
  rw [hL₀_nil] at heq
  simp only [List.map_nil, List.sum_nil, add_zero, mul_zero] at heq
  have hL : phasePartialDeriv (Pi.single j 1) 0
      (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') x v =
      torusDeriv j (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') x v := by
    have hsm := isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd 1
      (hg.of_le (by omega)) (hh.of_le (by omega))
    have htd := phasePartialDeriv_add_single_left_sharp (0 : Fin d → ℕ) 0 j
      (hsm.of_le (by simp))
    simpa [phasePartialDeriv_zero_zero] using congrFun (congrFun htd x) v
  have hlg : phasePartialDeriv (Pi.single j 1) 0 g x = torusDeriv j g x := by
    have htd := phasePartialDeriv_add_single_left_sharp (0 : Fin d → ℕ) 0 j
      (hg.1.of_le (by norm_num))
    simpa [phasePartialDeriv_zero_zero] using congrFun htd x
  have hlh : phasePartialDeriv (Pi.single j 1) 0 h x = torusDeriv j h x := by
    have htd := phasePartialDeriv_add_single_left_sharp (0 : Fin d → ℕ) 0 j
      (hh.1.of_le (by norm_num))
    simpa [phasePartialDeriv_zero_zero] using congrFun htd x
  rwa [hL, hlg, hlh] at heq

private lemma phasePartialDeriv_torus_guoGammaWith_gen {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ) :
    ∀ (n : ℕ) (α : Fin d → ℕ), 1 ≤ n → ∑ i, α i = n →
    ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      HasPhaseBoundedDerivs d (2 * (n + 1)) g →
      HasPhaseBoundedDerivs d (2 * (n + 1)) h →
      ∃ L : List ((Fin d → ℕ) × (Fin d → ℕ)),
        (∀ p ∈ L,
          p.1 + p.2 = α ∧ ∑ i, p.1 i < ∑ i, α i ∧ ∑ i, p.2 i < ∑ i, α i) ∧
        ∀ x v, phasePartialDeriv α 0 (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') x v =
          guoGammaWith d γ b θ (phasePartialDeriv α 0 g x) (h x) v +
          guoGammaWith d γ b θ (g x) (phasePartialDeriv α 0 h x) v +
          (L.map fun p ↦ guoGammaWith d γ b θ
            (phasePartialDeriv p.1 0 g x) (phasePartialDeriv p.2 0 h x) v).sum := by
  intro n
  induction n with
  | zero => intro α h0 _; omega
  | succ m ih =>
    intro α _ hsum g h hg hh
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hex : ∃ j : Fin d, α j = 1 := by
        by_contra hall
        push Not at hall
        have hz : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have hle : α i ≤ 1 := by
            have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hne := hall i
          omega
        omega
      obtain ⟨j, hj⟩ := hex
      have hα_eq : α = Pi.single j 1 := funext fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [hj]
        · have hle : α i + α j ≤ ∑ k, α k := by
            have hadd := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
            have hle2 := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
            omega
          simp [hij]; omega
      refine ⟨[], fun _ hp ↦ absurd hp List.not_mem_nil, fun x v ↦ ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      subst hα_eq
      have hsm := isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd 1
        (hg.of_le (by omega)) (hh.of_le (by omega))
      have hL : phasePartialDeriv (Pi.single j 1) 0
          (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') x v =
          torusDeriv j (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') x v := by
        have htd := phasePartialDeriv_add_single_left_sharp (0 : Fin d → ℕ) 0 j
          (hsm.of_le (by simp))
        simpa [phasePartialDeriv_zero_zero] using congrFun (congrFun htd x) v
      have hlg : phasePartialDeriv (Pi.single j 1) 0 g x = torusDeriv j g x := by
        have htd := phasePartialDeriv_add_single_left_sharp (0 : Fin d → ℕ) 0 j
          (hg.1.of_le (by norm_num))
        simpa [phasePartialDeriv_zero_zero] using congrFun htd x
      have hlh : phasePartialDeriv (Pi.single j 1) 0 h x = torusDeriv j h x := by
        have htd := phasePartialDeriv_add_single_left_sharp (0 : Fin d → ℕ) 0 j
          (hh.1.of_le (by norm_num))
        simpa [phasePartialDeriv_zero_zero] using congrFun htd x
      rw [hL, hlg, hlh]
      exact torusDeriv_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd j
        (hg.of_le (by omega)) (hh.of_le (by omega)) x v
    · have hex : ∃ j : Fin d, α j ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨j, hj⟩ := hex
      let α' : Fin d → ℕ := fun i ↦ if i = j then α i - 1 else α i
      have hα_eq : α = α' + Pi.single j 1 := funext fun i ↦ by
        simp only [Pi.add_apply, Pi.single_apply, α']
        split_ifs with hij
        · subst hij; omega
        · simp
      have hα'_sum : ∑ i, α' i = m := by
        have hs1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
        have hs2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ j)
        have hrest : ∑ x ∈ Finset.univ.erase j, α' x = ∑ x ∈ Finset.univ.erase j, α x :=
          Finset.sum_congr rfl fun x hx ↦ by simp [α', (Finset.mem_erase.mp hx).1]
        have hj' : α' j = α j - 1 := by simp [α']
        omega
      obtain ⟨L', hL'_prop, hL'_eq⟩ := ih α' hm_pos hα'_sum
        (hg.of_le (by omega)) (hh.of_le (by omega))
      let L : List ((Fin d → ℕ) × (Fin d → ℕ)) :=
        (α', Pi.single j 1) :: (Pi.single j 1, α') ::
          (L'.map (fun p ↦ (p.1 + Pi.single j 1, p.2)) ++
           L'.map (fun p ↦ (p.1, p.2 + Pi.single j 1)))
      refine ⟨L, fun p hp ↦ ?_, fun x v ↦ ?_⟩
      · simp only [L, List.mem_cons, List.mem_append, List.mem_map] at hp
        rcases hp with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · refine ⟨hα_eq.symm, ?_, ?_⟩ <;> simp [hα'_sum, hsum, hm_pos]
        · refine ⟨by rw [add_comm, hα_eq], ?_, ?_⟩ <;> simp [hα'_sum, hsum, hm_pos]
        · obtain ⟨h1, h2, h3⟩ := hL'_prop q hq
          dsimp only
          refine ⟨by rw [add_right_comm, h1, hα_eq], ?_, by omega⟩
          simp only [Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          omega
        · obtain ⟨h1, h2, h3⟩ := hL'_prop q hq
          dsimp only
          refine ⟨by rw [← add_assoc, h1, hα_eq], by omega, ?_⟩
          simp only [Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          omega
      · have hsmF : IsPhaseSmooth d (m + 1 : ℕ)
            (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') :=
          isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd (m + 1)
            (hg.of_le (by omega)) (hh.of_le (by omega))
        have hstepF : phasePartialDeriv α 0
              (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') =
            torusDeriv j (phasePartialDeriv α' 0
              (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w')) := by
          rw [hα_eq]
          exact phasePartialDeriv_add_single_left_sharp α' 0 j (by
            simpa only [Pi.zero_apply, Finset.sum_const_zero, add_zero, hα'_sum] using hsmF)
        have hstep_pair : ∀ {a₁ a₂ : Fin d → ℕ},
            ∑ i, a₁ i ≤ m → ∑ i, a₂ i ≤ m →
            IsPhaseSmooth d (1 : ℕ) (fun y w' ↦ guoGammaWith d γ b θ
              (phasePartialDeriv a₁ 0 g y) (phasePartialDeriv a₂ 0 h y) w') ∧
            ∀ y w', torusDeriv j (fun y' w'' ↦ guoGammaWith d γ b θ
              (phasePartialDeriv a₁ 0 g y') (phasePartialDeriv a₂ 0 h y') w'') y w' =
              guoGammaWith d γ b θ (phasePartialDeriv (a₁ + Pi.single j 1) 0 g y)
                (phasePartialDeriv a₂ 0 h y) w' +
              guoGammaWith d γ b θ (phasePartialDeriv a₁ 0 g y)
                (phasePartialDeriv (a₂ + Pi.single j 1) 0 h y) w' := by
          intro a₁ a₂ ha₁ ha₂
          have hg1 : HasPhaseBoundedDerivs d 4 (phasePartialDeriv a₁ 0 g) :=
            (hg.of_le (by simp; omega)).phasePartialDeriv_bdd a₁ 0
          have hh2 : HasPhaseBoundedDerivs d 4 (phasePartialDeriv a₂ 0 h) :=
            (hh.of_le (by simp; omega)).phasePartialDeriv_bdd a₂ 0
          refine ⟨isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd 1
            (hg1.of_le (by omega)) (hh2.of_le (by omega)), fun y w' ↦ ?_⟩
          have htd := torusDeriv_guoGammaWith hd hγ₀ hγ₁ hb hθ_m hθ_bd j hg1 hh2 y w'
          have heq1 : torusDeriv j (phasePartialDeriv a₁ 0 g) y =
              phasePartialDeriv (a₁ + Pi.single j 1) 0 g y := by
            have h1 := phasePartialDeriv_add_single_left_sharp a₁ 0 j (hg.1.of_le (by
              exact_mod_cast (by simp; omega :
                ∑ k, a₁ k + ∑ k, (0 : Fin d → ℕ) k + 1 ≤ 2 * (m + 1 + 1))))
            exact congrFun h1.symm y
          have heq2 : torusDeriv j (phasePartialDeriv a₂ 0 h) y =
              phasePartialDeriv (a₂ + Pi.single j 1) 0 h y := by
            have h2 := phasePartialDeriv_add_single_left_sharp a₂ 0 j (hh.1.of_le (by
              exact_mod_cast (by simp; omega :
                ∑ k, a₂ k + ∑ k, (0 : Fin d → ℕ) k + 1 ≤ 2 * (m + 1 + 1))))
            exact congrFun h2.symm y
          rwa [heq1, heq2] at htd
        have hF_fun : phasePartialDeriv α' 0
              (fun y w' ↦ guoGammaWith d γ b θ (g y) (h y) w') =
            (fun y w' ↦ guoGammaWith d γ b θ (phasePartialDeriv α' 0 g y) (h y) w') +
            (fun y w' ↦ guoGammaWith d γ b θ (g y) (phasePartialDeriv α' 0 h y) w') +
            (fun y w' ↦ (L'.map fun p ↦ guoGammaWith d γ b θ
              (phasePartialDeriv p.1 0 g y) (phasePartialDeriv p.2 0 h y) w').sum) := by
          ext y w'; exact hL'_eq y w'
        have hp1 := hstep_pair (a₁ := α') (a₂ := 0) (le_of_eq hα'_sum) (by simp)
        have hp2 := hstep_pair (a₁ := 0) (a₂ := α') (by simp) (le_of_eq hα'_sum)
        have hL_sum_sm : ∀ (M : List ((Fin d → ℕ) × (Fin d → ℕ))),
            (∀ q ∈ M, ∑ i, q.1 i ≤ m ∧ ∑ i, q.2 i ≤ m) →
            IsPhaseSmooth d (1 : ℕ) (fun y w' ↦ (M.map fun p ↦ guoGammaWith d γ b θ
              (phasePartialDeriv p.1 0 g y) (phasePartialDeriv p.2 0 h y) w').sum) ∧
            ∀ y w', torusDeriv j (fun y' w'' ↦ (M.map fun p ↦ guoGammaWith d γ b θ
              (phasePartialDeriv p.1 0 g y') (phasePartialDeriv p.2 0 h y') w'').sum) y w' =
              ((M.map fun p ↦ (p.1 + Pi.single j 1, p.2)).map fun p ↦ guoGammaWith d γ b θ
                (phasePartialDeriv p.1 0 g y) (phasePartialDeriv p.2 0 h y) w').sum +
              ((M.map fun p ↦ (p.1, p.2 + Pi.single j 1)).map fun p ↦ guoGammaWith d γ b θ
                (phasePartialDeriv p.1 0 g y) (phasePartialDeriv p.2 0 h y) w').sum := by
          intro M hM
          induction M with
          | nil =>
            refine ⟨fun _ ↦ contDiff_const, fun y w' ↦ ?_⟩
            simp [torusDeriv_def]
          | cons q qs ihM =>
            have hq := hstep_pair (hM q List.mem_cons_self).1 (hM q List.mem_cons_self).2
            have hqs := ihM fun r hr ↦ hM r (List.mem_cons_of_mem q hr)
            have heq_s : (fun y w' ↦ ((q :: qs).map fun p ↦ guoGammaWith d γ b θ
                  (phasePartialDeriv p.1 0 g y) (phasePartialDeriv p.2 0 h y) w').sum) =
                (fun y w' ↦ guoGammaWith d γ b θ
                  (phasePartialDeriv q.1 0 g y) (phasePartialDeriv q.2 0 h y) w') +
                (fun y w' ↦ (qs.map fun p ↦ guoGammaWith d γ b θ
                  (phasePartialDeriv p.1 0 g y) (phasePartialDeriv p.2 0 h y) w').sum) := by
              ext y w'; simp only [List.map_cons, List.sum_cons, Pi.add_apply]
            refine ⟨by rw [heq_s]; exact hq.1.add hqs.1, fun y w' ↦ ?_⟩
            rw [heq_s, torusDeriv_add hq.1 hqs.1 j]
            simp only [Pi.add_apply]
            rw [hq.2 y w', hqs.2 y w']
            simp only [List.map_cons, List.sum_cons]
            ring
        have hL_pair := hL_sum_sm L' fun q hq ↦
          ⟨by have := (hL'_prop q hq).2.1; omega, by have := (hL'_prop q hq).2.2; omega⟩
        simp only [phasePartialDeriv_zero_zero] at hp1 hp2
        rw [hstepF, hF_fun, torusDeriv_add (hp1.1.add hp2.1) hL_pair.1 j,
          torusDeriv_add hp1.1 hp2.1 j]
        simp only [Pi.add_apply]
        rw [hp1.2 x v, hp2.2 x v, hL_pair.2 x v]
        have h1g : phasePartialDeriv (α' + Pi.single j 1) 0 g x =
            phasePartialDeriv α 0 g x := by rw [hα_eq]
        have h1h : phasePartialDeriv (α' + Pi.single j 1) 0 h x =
            phasePartialDeriv α 0 h x := by rw [hα_eq]
        rw [h1g, h1h, zero_add]
        simp only [L, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        ring

lemma phasePartialDeriv_torus_guoGammaWith_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (α : Fin d → ℕ) (hα : 1 ≤ ∑ i, α i)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_bdd : HasPhaseBoundedDerivs d (2 * (∑ i, α i + 1)) H) :
    ∃ L : List ((Fin d → ℕ) × (Fin d → ℕ)),
      (∀ p ∈ L,
        p.1 + p.2 = α ∧ ∑ i, p.1 i < ∑ i, α i ∧ ∑ i, p.2 i < ∑ i, α i) ∧
      ∀ x v, phasePartialDeriv α 0 (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x v =
        2 * guoGammaWith d γ b θ (phasePartialDeriv α 0 H x) (H x) v +
        (L.map fun p ↦ guoGammaWith d γ b θ
          (phasePartialDeriv p.1 0 H x) (phasePartialDeriv p.2 0 H x) v).sum := by
  obtain ⟨L, hL_prop, hL_eq⟩ := phasePartialDeriv_torus_guoGammaWith_gen hd hγ₀ hγ₁ hb
    hθ_m hθ_bd (∑ i, α i) α hα rfl hh_bdd hh_bdd
  refine ⟨L, hL_prop, fun x v ↦ ?_⟩
  rw [hL_eq x v]
  have hsymm : guoGammaWith d γ b θ (H x) (phasePartialDeriv α 0 H x) v =
      guoGammaWith d γ b θ (phasePartialDeriv α 0 H x) (H x) v := by
    rw [guoGammaWith_def, guoGammaWith_def, add_comm]
  rw [hsymm, ← two_mul]

lemma macroPairing_phasePartialDeriv_torus_guoPdeRhs_ae {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (α : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hh_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b (∑ i, α i) H)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable ζ volume) {C : ℝ} (hbd : ∀ v, |ζ v| ≤ C * qM d v) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ H)) ζ x =
        -(∑ k : Fin d, ∫ w, w k * torusDeriv k (phasePartialDeriv α 0 H) x w * ζ w) -
          (∫ w, guoLinearL d γ b (phasePartialDeriv α 0 H x) w * ζ w) +
          (∫ w, phasePartialDeriv α 0 (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w *
            ζ w) := by
  have hh_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k H := fun k ↦
    hasPhaseBoundedDerivs_of_infty hh_sm hh_fin k
  let k_ord : ℕ := ∑ i, α i
  have hrhs_eq := phasePartialDeriv_guoPdeRhs_eq hd hγ₀ hγ₁ hb hθ_m hθ_bd α 0 hh_sm hh_bdd
  have htr_eq : phasePartialDeriv α 0 (transportOp H) =
      transportOp (phasePartialDeriv α 0 H) := by
    rw [phasePartialDeriv_transportOp α 0 (hh_sm.of_infty)]
    ext y w; simp
  have hL_eq : phasePartialDeriv α 0 (fun y w ↦ guoLinearL d γ b (H y) w) =
      fun y w ↦ guoLinearL d γ b (phasePartialDeriv α 0 H y) w := by
    ext y w
    exact phasePartialDeriv_torus_guoLinearL hd hγ₀ hγ₁ hb α
      (hh_bdd (2 * (∑ i, α i + 1))) y w
  have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg (ζ 0)).trans (hbd 0)) (qM_pos 0)
  have hζ_nu : guoNuMem d γ b ζ := guoNuMem_of_le_qM hd hγ₀ hγ₁ hb hζ_meas hbd
  have hζ_coord_l1 : ∀ k : Fin d, Integrable (fun w ↦ |w k * ζ w|) volume := fun k ↦ by
    have hbase : Integrable
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (2 * C) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
      simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * C)
    have hm : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦ |w k * ζ w|) volume :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hζ_meas).norm
    refine hbase.mono' hm (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
    have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
      have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
      nlinarith [sq_nonneg (‖w‖ - 1)]
    calc |w k| * |ζ w| ≤ (2 * (1 + ‖w‖ ^ 2)) * (C * qM d w) :=
          mul_le_mul hwk (hbd w) (abs_nonneg _) (by positivity)
      _ = (2 * C) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
  have hae_all : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      ∀ α' ∈ torusMultiIndices d k_ord, guoNuMem d γ b (phasePartialDeriv α' 0 H x) := by
    rw [eventually_all_finset]
    intro α' hα'
    exact hh_nu.ae_guoNuMem (hh_sm.of_infty)
      (by simpa using mem_torusMultiIndices.mp hα')
  obtain ⟨_, _, hbi⟩ := exists_vel_guoGammaRawWith_bilinear_const hd hγ₀ hγ₁ hb
  obtain ⟨_, _, hL_mul⟩ :=
    abs_integral_guoLinearL_mul_sub_proj_le hd hγ₀ hγ₁ hb hζ_meas hbd
  filter_upwards [hae_all] with x hx
  have hT_coord_int : ∀ k : Fin d, Integrable
      (fun w ↦ w k * torusDeriv k (phasePartialDeriv α 0 H) x w * ζ w) volume := by
    intro k
    obtain ⟨M_k, hM_k_nn, hM_k⟩ := (hh_bdd (k_ord + 1)).2 (α + Pi.single k 1) 0 (by
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
        Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      omega)
    have htd_eq : torusDeriv k (phasePartialDeriv α 0 H) =
        phasePartialDeriv (α + Pi.single k 1) 0 H :=
      (phasePartialDeriv_add_single_left α 0 k (hh_sm.of_infty)).symm
    have htd_bd : ∀ w, |torusDeriv k (phasePartialDeriv α 0 H) x w| ≤ M_k := fun w ↦ by
      rw [htd_eq]; exact hM_k x w
    have htd_c : Continuous (fun w ↦ torusDeriv k (phasePartialDeriv α 0 H) x w) := by
      have hsm := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 1) α 0
        (hh_sm.of_infty)).torusDeriv_smooth k
      exact hsm.continuous.comp (continuous_const.prodMk continuous_id)
    have hm : AEStronglyMeasurable
        (fun w ↦ w k * torusDeriv k (phasePartialDeriv α 0 H) x w * ζ w) volume :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
        htd_c.aestronglyMeasurable).mul hζ_meas)
    refine ((hζ_coord_l1 k).const_mul M_k).mono' hm (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, show w k * torusDeriv k (phasePartialDeriv α 0 H) x w * ζ w =
        torusDeriv k (phasePartialDeriv α 0 H) x w * (w k * ζ w) by ring, abs_mul]
    exact mul_le_mul (htd_bd w) le_rfl (abs_nonneg _) hM_k_nn
  have hT_int : Integrable (fun w ↦
      transportOp (phasePartialDeriv α 0 H) x w * ζ w) volume := by
    have heq : (fun w ↦ transportOp (phasePartialDeriv α 0 H) x w * ζ w) =
        fun w ↦ ∑ k : Fin d, w k * torusDeriv k (phasePartialDeriv α 0 H) x w * ζ w := by
      ext w; rw [transportOp_def, Finset.sum_mul]
    rw [heq]
    exact integrable_finset_sum_macro Finset.univ fun k _ ↦ hT_coord_int k
  have hxα : guoNuMem d γ b (phasePartialDeriv α 0 H x) :=
    hx α (mem_torusMultiIndices.mpr le_rfl)
  have hL_int : Integrable (fun w ↦ guoLinearL d γ b (phasePartialDeriv α 0 H x) w * ζ w)
      volume := (hL_mul hxα).1
  have hG_bilin : ∀ {α₁ α₂ : Fin d → ℕ},
      ∑ i, α₁ i ≤ k_ord → ∑ i, α₂ i ≤ k_ord →
      Integrable (fun w ↦ guoGammaWith d γ b θ
        (phasePartialDeriv α₁ 0 H x) (phasePartialDeriv α₂ 0 H x) w * ζ w) volume := by
    intro α₁ α₂ h1 h2
    have hm1 := hx α₁ (mem_torusMultiIndices.mpr h1)
    have hm2 := hx α₂ (mem_torusMultiIndices.mpr h2)
    have hi1 := (hbi hθ_m hθ_bd hm1 hm2 hζ_nu).1
    have hi2 := (hbi hθ_m hθ_bd hm2 hm1 hζ_nu).1
    have heq : (fun w ↦ guoGammaWith d γ b θ
          (phasePartialDeriv α₁ 0 H x) (phasePartialDeriv α₂ 0 H x) w * ζ w) =
        fun w ↦ (1 / 2 : ℝ) *
          (guoGammaRawWith d γ b θ
              (phasePartialDeriv α₁ 0 H x) (phasePartialDeriv α₂ 0 H x) w * ζ w +
           guoGammaRawWith d γ b θ
              (phasePartialDeriv α₂ 0 H x) (phasePartialDeriv α₁ 0 H x) w * ζ w) := by
      ext w; rw [guoGammaWith_def]; ring
    rw [heq]
    exact (hi1.add hi2).const_mul _
  have hG_int : Integrable (fun w ↦
      phasePartialDeriv α 0 (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w)
      volume := by
    by_cases hα0 : ∑ i, α i = 0
    · have hα_z : α = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.mp hα0 i (Finset.mem_univ i)
      subst hα_z
      simpa [phasePartialDeriv_zero_zero] using hG_bilin le_rfl le_rfl
    · have hα_pos : 1 ≤ ∑ i, α i := Nat.one_le_iff_ne_zero.mpr hα0
      obtain ⟨L, hL_prop, hL_eq⟩ := phasePartialDeriv_torus_guoGammaWith_eq hd hγ₀ hγ₁ hb
        hθ_m hθ_bd α hα_pos (hh_bdd (2 * (∑ i, α i + 1)))
      have heq : (fun w ↦ phasePartialDeriv α 0
            (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w) =
          fun w ↦ 2 * (guoGammaWith d γ b θ (phasePartialDeriv α 0 H x) (H x) w * ζ w) +
            (L.map fun p ↦ guoGammaWith d γ b θ
              (phasePartialDeriv p.1 0 H x) (phasePartialDeriv p.2 0 H x) w * ζ w).sum := by
        ext w
        rw [hL_eq x w, add_mul, mul_assoc, list_map_sum_mul]
      have h0_int : Integrable (fun w ↦
          guoGammaWith d γ b θ (phasePartialDeriv α 0 H x) (H x) w * ζ w) volume := by
        simpa [phasePartialDeriv_zero_zero] using
          hG_bilin le_rfl (by simp : ∑ i, (0 : Fin d → ℕ) i ≤ k_ord)
      rw [heq]
      refine (h0_int.const_mul 2).add ?_
      clear heq hL_eq
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have hp_mem : p ∈ p :: ps := List.mem_cons_self
        have h12 := (hL_prop p hp_mem).2
        refine (hG_bilin h12.1.le h12.2.le).add
          (ih fun q hq ↦ hL_prop q (List.mem_cons_of_mem p hq))
  have hpt : (fun w ↦ phasePartialDeriv α 0 (guoPdeRhs d γ b θ H) x w * ζ w) =
      fun w ↦ -(transportOp (phasePartialDeriv α 0 H) x w * ζ w) -
        guoLinearL d γ b (phasePartialDeriv α 0 H x) w * ζ w +
        phasePartialDeriv α 0 (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * ζ w := by
    ext w
    rw [hrhs_eq, htr_eq, hL_eq]
    dsimp only
    ring
  have hTneg_int : Integrable
      (fun w ↦ -(transportOp (phasePartialDeriv α 0 H) x w * ζ w)) volume :=
    hT_int.neg
  have hTL_int : Integrable (fun w ↦
      -(transportOp (phasePartialDeriv α 0 H) x w * ζ w) -
        guoLinearL d γ b (phasePartialDeriv α 0 H x) w * ζ w) volume :=
    hTneg_int.sub hL_int
  change (∫ w, phasePartialDeriv α 0 (guoPdeRhs d γ b θ H) x w * ζ w) = _
  rw [hpt, integral_add hTL_int hG_int, integral_sub hTneg_int hL_int, integral_neg]
  have hT_sum : (∫ w, transportOp (phasePartialDeriv α 0 H) x w * ζ w) =
      ∑ k : Fin d, ∫ w, w k * torusDeriv k (phasePartialDeriv α 0 H) x w * ζ w := by
    have heq : (fun w ↦ transportOp (phasePartialDeriv α 0 H) x w * ζ w) =
        fun w ↦ ∑ k : Fin d, w k * torusDeriv k (phasePartialDeriv α 0 H) x w * ζ w := by
      ext w; rw [transportOp_def, Finset.sum_mul]
    rw [heq, integral_finset_sum_macro Finset.univ fun k _ ↦ hT_coord_int k]
  rw [hT_sum]

lemma macroPairing_phasePartialDeriv_torus_guoPdeRhs_guoBasis_ae {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (hθ_rad :
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    (α : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hh_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b (∑ i, α i) H)
    (j : Fin (d + 2)) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ H)) (guoBasis d j) x =
        -(∑ k : Fin d,
          ∫ w, w k * torusDeriv k (phasePartialDeriv α 0 H) x w * guoBasis d j w) := by
  obtain ⟨Cj, _, hj_bd⟩ := guoBasis_abs_le_qM d j
  have hj_m : AEStronglyMeasurable (guoBasis d j) volume :=
    (measurable_guoBasis d j).aestronglyMeasurable
  have hae_eq := macroPairing_phasePartialDeriv_torus_guoPdeRhs_ae hd hγ₀ hγ₁ hb hθ_m hθ_bd
    α hh_sm hh_fin hh_nu hj_m hj_bd
  have hae_all : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      ∀ α' ∈ torusMultiIndices d (∑ i, α i),
        guoNuMem d γ b (phasePartialDeriv α' 0 H x) := by
    rw [eventually_all_finset]
    intro α' hα'
    exact hh_nu.ae_guoNuMem (hh_sm.of_infty)
      (by simpa using mem_torusMultiIndices.mp hα')
  have hh_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k H := fun k ↦
    hasPhaseBoundedDerivs_of_infty hh_sm hh_fin k
  have hj_nu : guoNuMem d γ b (guoBasis d j) := guoNuMem_guoBasis hd hγ₀ hγ₁ hb j
  obtain ⟨_, _, hbi⟩ := exists_vel_guoGammaRawWith_bilinear_const hd hγ₀ hγ₁ hb
  filter_upwards [hae_eq, hae_all] with x hx_eq hx_nu
  have hxα : guoNuMem d γ b (phasePartialDeriv α 0 H x) :=
    hx_nu α (mem_torusMultiIndices.mpr le_rfl)
  have hL0 : (∫ w, guoLinearL d γ b (phasePartialDeriv α 0 H x) w * guoBasis d j w) = 0 :=
    integral_guoLinearL_mul_guoBasis_eq_zero hd hγ₀ hγ₁ hb hxα j
  have hG0 : (∫ w, phasePartialDeriv α 0
      (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * guoBasis d j w) = 0 := by
    by_cases hα0 : ∑ i, α i = 0
    · have hα_z : α = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.mp hα0 i (Finset.mem_univ i)
      subst hα_z
      simpa [phasePartialDeriv_zero_zero] using
        integral_guoGammaWith_mul_guoBasis hd hγ₀ hγ₁ hb hθ_m hθ_bd hθ_rad hxα hxα j
    · have hα_pos : 1 ≤ ∑ i, α i := Nat.one_le_iff_ne_zero.mpr hα0
      obtain ⟨L, hL_prop, hL_eq⟩ := phasePartialDeriv_torus_guoGammaWith_eq hd hγ₀ hγ₁ hb
        hθ_m hθ_bd α hα_pos (hh_bdd (2 * (∑ i, α i + 1)))
      have heq : (fun w ↦ phasePartialDeriv α 0
            (fun y w' ↦ guoGammaWith d γ b θ (H y) (H y) w') x w * guoBasis d j w) =
          fun w ↦ 2 * (guoGammaWith d γ b θ (phasePartialDeriv α 0 H x) (H x) w *
              guoBasis d j w) +
            (L.map fun p ↦ guoGammaWith d γ b θ
              (phasePartialDeriv p.1 0 H x) (phasePartialDeriv p.2 0 H x) w *
              guoBasis d j w).sum := by
        ext w
        rw [hL_eq x w, add_mul, mul_assoc, list_map_sum_mul]
      have hG_bilin : ∀ {α₁ α₂ : Fin d → ℕ},
          ∑ i, α₁ i ≤ ∑ i, α i → ∑ i, α₂ i ≤ ∑ i, α i →
          Integrable (fun w ↦ guoGammaWith d γ b θ (phasePartialDeriv α₁ 0 H x)
            (phasePartialDeriv α₂ 0 H x) w * guoBasis d j w) volume ∧
          (∫ w, guoGammaWith d γ b θ (phasePartialDeriv α₁ 0 H x)
            (phasePartialDeriv α₂ 0 H x) w * guoBasis d j w) = 0 := by
        intro α₁ α₂ h1 h2
        have hm1 := hx_nu α₁ (mem_torusMultiIndices.mpr h1)
        have hm2 := hx_nu α₂ (mem_torusMultiIndices.mpr h2)
        have hi1 := (hbi hθ_m hθ_bd hm1 hm2 hj_nu).1
        have hi2 := (hbi hθ_m hθ_bd hm2 hm1 hj_nu).1
        have heq' : (fun w ↦ guoGammaWith d γ b θ
              (phasePartialDeriv α₁ 0 H x) (phasePartialDeriv α₂ 0 H x) w * guoBasis d j w) =
            fun w ↦ (1 / 2 : ℝ) *
              (guoGammaRawWith d γ b θ (phasePartialDeriv α₁ 0 H x)
                  (phasePartialDeriv α₂ 0 H x) w * guoBasis d j w +
               guoGammaRawWith d γ b θ (phasePartialDeriv α₂ 0 H x)
                  (phasePartialDeriv α₁ 0 H x) w * guoBasis d j w) := by
          ext w; rw [guoGammaWith_def]; ring
        refine ⟨by rw [heq']; exact (hi1.add hi2).const_mul _, ?_⟩
        exact integral_guoGammaWith_mul_guoBasis hd hγ₀ hγ₁ hb hθ_m hθ_bd hθ_rad hm1 hm2 j
      have h0_pair := hG_bilin le_rfl (by simp : ∑ i, (0 : Fin d → ℕ) i ≤ ∑ i, α i)
      have hsum_zero :
          Integrable (fun w ↦ (L.map fun p ↦ guoGammaWith d γ b θ
            (phasePartialDeriv p.1 0 H x) (phasePartialDeriv p.2 0 H x) w *
            guoBasis d j w).sum) volume ∧
          (∫ w, (L.map fun p ↦ guoGammaWith d γ b θ
            (phasePartialDeriv p.1 0 H x) (phasePartialDeriv p.2 0 H x) w *
            guoBasis d j w).sum) = 0 := by
        clear heq hL_eq
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp_mem : p ∈ p :: ps := List.mem_cons_self
          have h12 := (hL_prop p hp_mem).2
          have hp_pair := hG_bilin h12.1.le h12.2.le
          have hps_pair := ih fun q hq ↦ hL_prop q (List.mem_cons_of_mem p hq)
          refine ⟨hp_pair.1.add hps_pair.1, ?_⟩
          rw [integral_add hp_pair.1 hps_pair.1, hp_pair.2, hps_pair.2, add_zero]
      simp only [phasePartialDeriv_zero_zero] at h0_pair
      rw [heq, integral_add (h0_pair.1.const_mul 2) hsum_zero.1, integral_const_mul,
        h0_pair.2, hsum_zero.2, mul_zero, add_zero]
  rw [hx_eq, hL0, hG0, sub_zero, add_zero]

lemma conserved_moments_zero_of_pde {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_m : Measurable θ) {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    (hθ_rad :
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h)
    (h0 : ∀ j : Fin (d + 2),
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        h 0 q.1 q.2 * guoBasis d j q.2) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin (d + 2)) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      h t q.1 q.2 * guoBasis d j q.2) = 0 := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT_nn⟩
  obtain ⟨Cj, _, hj_bd⟩ := guoBasis_abs_le_qM d j
  have hj_m : AEStronglyMeasurable (guoBasis d j) volume :=
    (measurable_guoBasis d j).aestronglyMeasurable
  obtain ⟨hd_pt, B, _, hB⟩ :=
    hasDerivWithinAt_macroPairing hd hγ₀ hγ₁ hb hθ_m hθ_bd hs hj_m hj_bd 0 0
  obtain ⟨_, M, hM_l2, hM_bd⟩ := hs.deriv_and_dom 0 0
  let P : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦ macroPairing d (h s) (guoBasis d j) x
  let Q : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    macroPairing d (guoPdeRhs d γ b θ (h s)) (guoBasis d j) x
  have hP_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (P s) := fun s hss ↦
    continuous_macroPairing_of_dom (hs.smooth s hss).continuous hM_l2
      (fun x v ↦ by simpa [phasePartialDeriv_zero_zero] using (hM_bd s hss x v).1) hj_m hj_bd
  have hQ_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (Q s) := fun s hss ↦ by
    have hrhs_sm := isPhaseSmooth_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd 0
      ((hs.smooth s hss).of_infty) (hs.hasPhaseBoundedDerivs hss 0)
    exact continuous_macroPairing_of_dom hrhs_sm.continuous hM_l2
      (fun x v ↦ by simpa [phasePartialDeriv_zero_zero] using (hM_bd s hss x v).2) hj_m hj_bd
  have hP_int : ∀ s ∈ Set.Icc (0 : ℝ) T, Integrable (P s) volume := fun s hss ↦
    (hP_cont s hss).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ_zero : ∀ s ∈ Set.Icc (0 : ℝ) T, (∫ x : UnitAddTorus (Fin d), Q s x) = 0 := by
    intro s hss
    have hae := macroPairing_phasePartialDeriv_torus_guoPdeRhs_guoBasis_ae
      hd hγ₀ hγ₁ hb hθ_m hθ_bd hθ_rad 0 (hs.smooth s hss) (hs.enorm_fin s hss)
      (by simpa using hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb hss 0) j
    have heq_int : (∫ x : UnitAddTorus (Fin d), Q s x) =
        -∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
          ∫ w, w k * torusDeriv k (h s) x w * guoBasis d j w := by
      have hpt : Q s =ᵐ[volume] fun x ↦ -∑ k : Fin d,
          ∫ w, w k * torusDeriv k (h s) x w * guoBasis d j w := by
        filter_upwards [hae] with x hx
        simpa [Q, phasePartialDeriv_zero_zero] using hx
      rw [integral_congr_ae hpt, integral_neg]
      congr 1
      have hterm_int : ∀ k : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
          ∫ w, w k * torusDeriv k (h s) x w * guoBasis d j w) volume := by
        intro k
        let ζk : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ w k * guoBasis d j w
        have hζk_m : AEStronglyMeasurable ζk volume :=
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hj_m
        have hζk_l1 : Integrable (fun w ↦ |ζk w|) volume := by
          have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
              (2 * Cj) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
            simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cj)
          refine hbase.mono' hζk_m.norm (.of_forall fun w ↦ ?_)
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
            have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
            nlinarith [sq_nonneg (‖w‖ - 1)]
          change |w k * guoBasis d j w| ≤ _
          rw [abs_mul]
          calc |w k| * |guoBasis d j w| ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cj * qM d w) :=
                mul_le_mul hwk (hj_bd w) (abs_nonneg _) (by positivity)
            _ = (2 * Cj) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
        have hh2 := hs.hasPhaseBoundedDerivs hss 2
        have hcd := (macroPairing_contDiff_one (hh2.torusDeriv_one k) hζk_m hζk_l1).1
        have hcont : Continuous (fun x : UnitAddTorus (Fin d) ↦
            ∫ w, w k * torusDeriv k (h s) x w * guoBasis d j w) := by
          have hc' : Continuous (macroPairing d (torusDeriv k (h s)) ζk) :=
            continuous_of_torus (fun x₀ ↦ (hcd x₀).of_le (by norm_num))
          refine hc'.congr fun x ↦ ?_
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          dsimp only [ζk]; ring
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact integral_finset_sum_macro Finset.univ fun k _ ↦ hterm_int k
    have hsum_zero : (∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
        ∫ w, w k * torusDeriv k (h s) x w * guoBasis d j w) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      let ζk : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ w k * guoBasis d j w
      have hζk_m : AEStronglyMeasurable ζk volume :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul hj_m
      have hζk_l1 : Integrable (fun w ↦ |ζk w|) volume := by
        have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
            (2 * Cj) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
          simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cj)
        refine hbase.mono' hζk_m.norm (.of_forall fun w ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
          have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
          nlinarith [sq_nonneg (‖w‖ - 1)]
        change |w k * guoBasis d j w| ≤ _
        rw [abs_mul]
        calc |w k| * |guoBasis d j w| ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cj * qM d w) :=
              mul_le_mul hwk (hj_bd w) (abs_nonneg _) (by positivity)
          _ = (2 * Cj) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
      have hh1 := hs.hasPhaseBoundedDerivs hss 1
      have hmp := macroPairing_contDiff_one hh1 hζk_m hζk_l1
      have hzero := integral_torusOnlyDeriv_eq_zero (fun x₀ ↦ hmp.1 x₀) k
      have heq : (fun x : UnitAddTorus (Fin d) ↦
            ∫ w, w k * torusDeriv k (h s) x w * guoBasis d j w) =
          torusOnlyDeriv k (macroPairing d (h s) ζk) := funext fun x ↦ by
        rw [hmp.2 k x]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only [ζk]; ring
      rwa [heq]
    rw [heq_int, hsum_zero, neg_zero]
  have hderiv_P : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u ↦ ∫ x : UnitAddTorus (Fin d), P u x) 0
        (Set.Icc (0 : ℝ) T) s := by
    intro s hss
    have h1 := (hasDerivWithinAt_integral_of_dominated_icc
      (fun u hu ↦ (hP_cont u hu).aestronglyMeasurable)
      hP_int
      (fun u hu ↦ (hQ_cont u hu).aestronglyMeasurable)
      (.of_forall fun x u hu ↦ by simpa [P, Q, phasePartialDeriv_zero_zero] using hd_pt u hu x)
      (fun _ ↦ B) (integrable_const B)
      (.of_forall fun x u hu ↦ by
        rw [Real.norm_eq_abs]
        simpa [Q, phasePartialDeriv_zero_zero] using (hB u hu x).2)
      hss).2
    rwa [hQ_zero s hss] at h1
  have hdiff_zero : ‖(∫ x : UnitAddTorus (Fin d), P t x) -
      ∫ x : UnitAddTorus (Fin d), P 0 x‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_P (fun _ _ ↦ by simp) h0_mem ht
  have hPt_eq : (∫ x : UnitAddTorus (Fin d), P t x) = ∫ x : UnitAddTorus (Fin d), P 0 x := by
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff_zero
    exact hdiff_zero
  have hint_prod : ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), h s q.1 q.2 * guoBasis d j q.2) =
      ∫ x : UnitAddTorus (Fin d), P s x := by
    intro s hss
    have hint_s : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h s q.1 q.2 * guoBasis d j q.2) (volume.prod volume) :=
      integrable_phase_mul_guoBasis (hs.hasPhaseBoundedDerivs hss 0) j
    rw [Measure.volume_eq_prod, integral_prod _ hint_s]
    rfl
  rw [hint_prod t ht, hPt_eq, ← hint_prod 0 h0_mem, h0 j]

end MacroPdeIdentities

end MeasureTheory
