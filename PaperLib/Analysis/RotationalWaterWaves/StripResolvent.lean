module

public import PaperLib.Analysis.RotationalWaterWaves.StripBvpRiemann

import PaperLib.Analysis.ODE.Wronskian

/-!
# Bundled Complex Strip BVP Resolvent Operator

This module constructs the complex-linear strip BVP resolvent operator
`WaterWave.stripResolventCLM` via two-parameter Dyson propagators (`TauCeti.linearPropagator`),
establishes its uniform frequency-weighted $L^\infty$ operator bound, proves operator-norm
continuity in the horizontal frequency $k$, and certifies its Hermitian conjugate and
zero-shift even-frequency symmetries.
-/

public section

namespace WaterWave

open Set MeasureTheory
open scoped Topology ComplexConjugate
/-! ### Dyson Propagator Existence, Bundled Resolvent CLM, Continuity, and Symmetries -/

private noncomputable def stripBvpMatrix (Ω : ℝ → ℝ) (s lam σ k : ℝ) (p : ℝ) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp
    (ContinuousLinearMap.mul ℝ ℂ
      (((laminarDerivProfile Ω s (clampUnit p).1 ^ 3 : ℝ) : ℂ)))).comp
    (ContinuousLinearMap.snd ℝ ℂ ℂ) +
  ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp
    (ContinuousLinearMap.mul ℝ ℂ
      (stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s (clampUnit p).1 : ℂ)))).comp
    (ContinuousLinearMap.fst ℝ ℂ ℂ)

private lemma stripBvpMatrix_apply (Ω : ℝ → ℝ) (s lam σ k p : ℝ) (x : ℂ × ℂ) :
    stripBvpMatrix Ω s lam σ k p x =
      (((laminarDerivProfile Ω s (clampUnit p).1 ^ 3 : ℝ) : ℂ) * x.2,
        (stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s (clampUnit p).1 : ℂ)) * x.1) := by
  ext <;> simp [stripBvpMatrix]

private lemma continuous_stripBvpMatrix {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hm₀ : 0 < m₀)
    (ha_lo : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p) (lam σ k : ℝ) :
    Continuous (stripBvpMatrix Ω s lam σ k) := by
  have ha_c : Continuous (fun p : ℝ ↦ laminarDerivProfile Ω s (clampUnit p).1) :=
    (continuousOn_laminarDerivProfile hΩ hs).comp_continuous
      (continuous_subtype_val.comp continuous_clampUnit) fun p ↦ (clampUnit p).2
  have ha_ne : ∀ p : ℝ, (laminarDerivProfile Ω s (clampUnit p).1 : ℂ) ≠ 0 := fun p ↦
    Complex.ofReal_ne_zero.mpr (hm₀.trans_le (ha_lo (clampUnit p).1 (clampUnit p).2)).ne'
  have h1 : Continuous (fun p : ℝ ↦
      ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp
        (ContinuousLinearMap.mul ℝ ℂ
          (((laminarDerivProfile Ω s (clampUnit p).1 ^ 3 : ℝ) : ℂ)))).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) :=
    ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ (ℂ × ℂ)).flip
      (ContinuousLinearMap.snd ℝ ℂ ℂ)).continuous.comp
      (((ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ × ℂ))
        (ContinuousLinearMap.inl ℝ ℂ ℂ)).continuous.comp
        ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp
          (Complex.continuous_ofReal.comp (ha_c.pow 3))))
  have h2 : Continuous (fun p : ℝ ↦
      ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp
        (ContinuousLinearMap.mul ℝ ℂ
          (stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s (clampUnit p).1 : ℂ)))).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ)) :=
    ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ (ℂ × ℂ)).flip
      (ContinuousLinearMap.fst ℝ ℂ ℂ)).continuous.comp
      (((ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ × ℂ))
        (ContinuousLinearMap.inr ℝ ℂ ℂ)).continuous.comp
        ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp
          (continuous_const.div (Complex.continuous_ofReal.comp ha_c) ha_ne)))
  exact h1.add h2

private noncomputable def stripBvpForcing (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) (σ k : ℝ)
    (n₁ m₂ : StripSlice) (p : ℝ) : ℂ × ℂ :=
  (-(((laminarDerivProfile Ω s (clampUnit p).1 ^ 3 : ℝ) : ℂ)) * evalClamped n₁ p,
    -(Complex.I * stripFreq lam σ k) * evalClamped m₂ p +
      stripProjCoeff Ω s lam φ σ k n₁ m₂ *
        (((φ (clampUnit p).1 / laminarDerivProfile Ω s (clampUnit p).1 : ℝ) : ℂ)))

private lemma continuous_stripBvpForcing {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hm₀ : 0 < m₀)
    (ha_lo : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) (σ k : ℝ) (n₁ m₂ : StripSlice) :
    Continuous (stripBvpForcing Ω s lam φ σ k n₁ m₂) := by
  have ha_c : Continuous (fun p : ℝ ↦ laminarDerivProfile Ω s (clampUnit p).1) :=
    (continuousOn_laminarDerivProfile hΩ hs).comp_continuous
      (continuous_subtype_val.comp continuous_clampUnit) fun p ↦ (clampUnit p).2
  have hφ_c : Continuous (fun p : ℝ ↦ φ (clampUnit p).1) :=
    hφ.comp_continuous (continuous_subtype_val.comp continuous_clampUnit) fun p ↦ (clampUnit p).2
  have ha_ne : ∀ p : ℝ, laminarDerivProfile Ω s (clampUnit p).1 ≠ 0 := fun p ↦
    (hm₀.trans_le (ha_lo (clampUnit p).1 (clampUnit p).2)).ne'
  refine Continuous.prodMk ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (ha_c.pow 3)).neg).mul (continuous_evalClamped n₁)
  · exact (continuous_const.mul (continuous_evalClamped m₂)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hφ_c.div ha_c ha_ne)))

private noncomputable def stripBvpShootSol (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) (σ k : ℝ)
    (n₁ m₂ : StripSlice) (p : ℝ) : ℂ × ℂ :=
  let M := stripBvpMatrix Ω s lam σ k
  let f := stripBvpForcing Ω s lam φ σ k n₁ m₂
  let yHom := fun τ ↦ TauCeti.linearPropagator M τ 0 (0, 1)
  let yInh := fun τ ↦ ∫ t in (0 : ℝ)..τ, TauCeti.linearPropagator M τ t (f t)
  let β := -((yInh 1).2 - (yInh 1).1) / ((yHom 1).2 - (yHom 1).1)
  (β * (yHom p).1 + (yInh p).1, β * (yHom p).2 + (yInh p).2)

private lemma isStripBvpSol_stripBvpShootSol {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ ((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10)
    (n₁ m₂ : StripSlice) :
    IsStripBvpSol Ω s lam φ σ k n₁ m₂
      (fun p ↦ (stripBvpShootSol Ω s lam φ σ k n₁ m₂ p).1)
      (fun p ↦ (stripBvpShootSol Ω s lam φ σ k n₁ m₂ p).2) := by
  set M := stripBvpMatrix Ω s lam σ k
  set f := stripBvpForcing Ω s lam φ σ k n₁ m₂
  set yHom : ℝ → ℂ × ℂ := fun τ ↦ TauCeti.linearPropagator M τ 0 (0, 1)
  set yInh : ℝ → ℂ × ℂ := fun τ ↦ ∫ t in (0 : ℝ)..τ, TauCeti.linearPropagator M τ t (f t)
  have hM : Continuous M := continuous_stripBvpMatrix hΩ hs hm₀ (fun p hp ↦ (ha_bdd p hp).1) lam σ k
  have hf : Continuous f := continuous_stripBvpForcing hΩ hs hm₀ (fun p hp ↦ (ha_bdd p hp).1)
    hprinc.robin.continuousOn_phi σ k n₁ m₂
  have hd_hom : ∀ p, HasDerivAt yHom (M p (yHom p)) p := fun p ↦ by
    have h := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM
      (f := fun _ ↦ (0 : ℂ × ℂ)) continuous_const 0 (0, 1) p
    simpa [yHom] using h
  have hd_inh : ∀ p, HasDerivAt yInh (M p (yInh p) + f p) p := fun p ↦ by
    have h := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM hf 0 0 p
    simp only [map_zero, zero_add] at h
    exact h
  have hyHom0 : yHom 0 = (0, 1) := by simp [yHom]
  have hyInh0 : yInh 0 = (0, 0) := by simp [yInh]; rfl
  -- Nonvanishing of shooting determinant `Δ = (yHom 1).2 - (yHom 1).1 ≠ 0`.
  have hΔ_ne : (yHom 1).2 - (yHom 1).1 ≠ 0 := by
    intro h0
    have hw1 : (yHom 1).2 = (yHom 1).1 := sub_eq_zero.mp h0
    have hhom_sol : IsStripBvpSol Ω s lam φ σ k 0 0 (fun p ↦ (yHom p).1) (fun p ↦ (yHom p).2) := by
      refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, hw1⟩
      · have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt p (hd_hom p)
        refine h1.hasDerivWithinAt.congr_deriv ?_
        simp [M, stripBvpMatrix_apply, clampUnit_eq_of_mem_Icc hp, evalClamped_def]
      · have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt p (hd_hom p)
        refine h2.hasDerivWithinAt.congr_deriv ?_
        simp [M, stripBvpMatrix_apply, clampUnit_eq_of_mem_Icc hp,
          stripProjCoeff_def, evalClamped_def]
      · simp [hyHom0]
    have hzero := (stripBvpSol_eq_zero_of_hom hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hσ1
      hlam_sq hhom_sol 0 (left_mem_Icc.mpr zero_le_one)).2
    have h1 : (yHom 0).2 = 1 := by simp [hyHom0]
    exact one_ne_zero (h1.symm.trans hzero)
  set β : ℂ := -((yInh 1).2 - (yInh 1).1) / ((yHom 1).2 - (yHom 1).1)
  have hd_hom1 : ∀ p, HasDerivAt (fun τ ↦ (yHom τ).1) (M p (yHom p)).1 p := fun p ↦
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt p (hd_hom p)
  have hd_hom2 : ∀ p, HasDerivAt (fun τ ↦ (yHom τ).2) (M p (yHom p)).2 p := fun p ↦
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt p (hd_hom p)
  have hd_inh1 : ∀ p, HasDerivAt (fun τ ↦ (yInh τ).1) ((M p (yInh p)).1 + (f p).1) p := fun p ↦
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt p (hd_inh p)
  have hd_inh2 : ∀ p, HasDerivAt (fun τ ↦ (yInh τ).2) ((M p (yInh p)).2 + (f p).2) p := fun p ↦
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt p (hd_inh p)
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
  · have h := (((hd_hom1 p).const_mul β).add (hd_inh1 p)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    refine h.congr_deriv ?_
    simp only [stripBvpShootSol, M, f, stripBvpMatrix_apply, stripBvpForcing,
      clampUnit_eq_of_mem_Icc hp]
    change β * (((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) * (yHom p).2) +
      (((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) * (yInh p).2 +
        -((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) * evalClamped n₁ p) =
      ((laminarDerivProfile Ω s p ^ 3 : ℝ) : ℂ) *
        (β * (yHom p).2 + (yInh p).2 - evalClamped n₁ p)
    ring
  · have h := (((hd_hom2 p).const_mul β).add (hd_inh2 p)).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    refine h.congr_deriv ?_
    simp only [stripBvpShootSol, M, f, stripBvpMatrix_apply, stripBvpForcing,
      clampUnit_eq_of_mem_Icc hp]
    change β * (stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s p : ℂ) * (yHom p).1) +
      (stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s p : ℂ) * (yInh p).1 +
        (-(Complex.I * stripFreq lam σ k) * evalClamped m₂ p +
          stripProjCoeff Ω s lam φ σ k n₁ m₂ *
            ((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ))) =
      stripFreq lam σ k ^ 2 / (laminarDerivProfile Ω s p : ℂ) *
        (β * (yHom p).1 + (yInh p).1) -
        (Complex.I * stripFreq lam σ k) * evalClamped m₂ p +
        stripProjCoeff Ω s lam φ σ k n₁ m₂ *
          ((φ p / laminarDerivProfile Ω s p : ℝ) : ℂ)
    ring
  · simp [stripBvpShootSol]
  · dsimp only [stripBvpShootSol]
    change β * (yHom 1).2 + (yInh 1).2 = β * (yHom 1).1 + (yInh 1).1
    dsimp only [β]
    field_simp [hΔ_ne]
    ring

/-- Uniqueness of solutions to `IsStripBvpSol` on `[0, 1]`. -/
theorem stripBvpSol_unique {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ cφ Cφ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hm₀ : 0 < m₀) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    {σ k : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ ((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10)
    {n₁ m₂ : StripSlice} {u₁ w₁ u₂ w₂ : ℝ → ℂ}
    (h1 : IsStripBvpSol Ω s lam φ σ k n₁ m₂ u₁ w₁)
    (h2 : IsStripBvpSol Ω s lam φ σ k n₁ m₂ u₂ w₂) :
    ∀ p ∈ Icc (0 : ℝ) 1, u₁ p = u₂ p ∧ w₁ p = w₂ p := by
  have hdiff : IsStripBvpSol Ω s lam φ σ k 0 0 (fun p ↦ u₁ p - u₂ p) (fun p ↦ w₁ p - w₂ p) := by
    refine ⟨fun p hp ↦ ((h1.1 p hp).sub (h2.1 p hp)).congr_deriv ?_,
      fun p hp ↦ ((h1.2.1 p hp).sub (h2.2.1 p hp)).congr_deriv ?_,
      by simp [h1.2.2.1, h2.2.2.1], by simp [h1.2.2.2, h2.2.2.2]⟩
    · simp [evalClamped_def]; ring
    · simp [stripProjCoeff_def, evalClamped_def]; ring
  intro p hp
  have h0 := stripBvpSol_eq_zero_of_hom hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hσ1 hlam_sq
    hdiff p hp
  exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩

private lemma stripProjCoeff_add {Ω : ℝ → ℝ} {s lam : ℝ}
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair Ω s lam φ)
    (σ k : ℝ) (n₁ n₁' m₂ m₂' : StripSlice) :
    stripProjCoeff Ω s lam φ σ k (n₁ + n₁') (m₂ + m₂') =
      stripProjCoeff Ω s lam φ σ k n₁ m₂ + stripProjCoeff Ω s lam φ σ k n₁' m₂' := by
  have hφ_c : ContinuousOn (fun p ↦ (φ p : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hprinc.robin.continuousOn_phi
  have hφ'_c : ContinuousOn (fun p ↦ ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hprinc.robin.continuousOn_derivWithin
  have hi1 : ∀ f : StripSlice, IntervalIntegrable
      (fun p ↦ ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped f p) volume 0 1 :=
    fun f ↦ (hφ'_c.mul (continuous_evalClamped f).continuousOn).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hi2 : ∀ f : StripSlice, IntervalIntegrable
      (fun p ↦ ((φ p : ℝ) : ℂ) * evalClamped f p) volume 0 1 :=
    fun f ↦ (hφ_c.mul (continuous_evalClamped f).continuousOn).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have heq1 : (∫ p in (0 : ℝ)..1,
      ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped (n₁ + n₁') p) =
      (∫ p in (0 : ℝ)..1,
        ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) +
      (∫ p in (0 : ℝ)..1,
        ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁' p) := by
    rw [← intervalIntegral.integral_add (hi1 n₁) (hi1 n₁')]
    exact intervalIntegral.integral_congr fun p _ ↦ by simp [evalClamped_def, mul_add]
  have heq2 : (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped (m₂ + m₂') p) =
      (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p) +
      (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂' p) := by
    rw [← intervalIntegral.integral_add (hi2 m₂) (hi2 m₂')]
    exact intervalIntegral.integral_congr fun p _ ↦ by simp [evalClamped_def, mul_add]
  simp only [stripProjCoeff_def, heq1, heq2]; ring

private lemma stripProjCoeff_smul (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) (σ k : ℝ)
    (α : ℂ) (n₁ m₂ : StripSlice) :
    stripProjCoeff Ω s lam φ σ k (α • n₁) (α • m₂) =
      α * stripProjCoeff Ω s lam φ σ k n₁ m₂ := by
  have heq1 : (∫ p in (0 : ℝ)..1,
      ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped (α • n₁) p) =
      α * (∫ p in (0 : ℝ)..1,
        ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun p _ ↦ by simp [evalClamped_def]; ring
  have heq2 : (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped (α • m₂) p) =
      α * (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun p _ ↦ by simp [evalClamped_def]; ring
  simp only [stripProjCoeff_def, heq1, heq2]; ring

/-- Complex conjugate of a `StripSlice`. -/
@[expose] def conjSlice (f : StripSlice) : StripSlice :=
  ⟨fun x ↦ star (f x), Complex.continuous_conj.comp f.continuous⟩

@[simp] lemma conjSlice_apply (f : StripSlice) (x : Icc (0 : ℝ) 1) :
    conjSlice f x = star (f x) := rfl

lemma norm_conjSlice (f : StripSlice) : ‖conjSlice f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
      simpa [conjSlice] using f.norm_coe_le_norm x
  · exact (ContinuousMap.norm_le _ (norm_nonneg (conjSlice f))).mpr fun x ↦ by
      have := (conjSlice f).norm_coe_le_norm x
      simpa [conjSlice] using this

/-- The bundled complex-linear strip BVP resolvent operator
$(n_1, m_2) \mapsto (u, w) \in C([0,1],\mathbb{C})^2$ at shift $\sigma$ and frequency $k$. -/
noncomputable def stripResolventCLM {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    (k : ℝ) : (StripSlice × StripSlice) →L[ℂ] (StripSlice × StripSlice) := by
  have hΩ : ContinuousOn (vorticityPrimitive ω) (Icc (0 : ℝ) 1) :=
    continuousOn_vorticityPrimitive_Icc hω
  have hsol : ∀ x : StripSlice × StripSlice,
      IsStripBvpSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2
        (fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).1)
        (fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).2) :=
    fun x ↦ isStripBvpSol_stripBvpShootSol hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hσ1
      (hlam_sq.trans (min_le_left _ _)) x.1 x.2
  let toFun : StripSlice × StripSlice → StripSlice × StripSlice := fun x ↦
    (⟨fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p.1).1,
        (show ContinuousOn
            (fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).1)
            (Icc (0 : ℝ) 1) from fun p hp ↦ ((hsol x).1 p hp).continuousWithinAt).comp_continuous
          continuous_subtype_val fun p ↦ p.2⟩,
     ⟨fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p.1).2,
        (show ContinuousOn
            (fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).2)
            (Icc (0 : ℝ) 1) from fun p hp ↦ ((hsol x).2.1 p hp).continuousWithinAt).comp_continuous
          continuous_subtype_val fun p ↦ p.2⟩)
  let hlin : LinearMap (RingHom.id ℂ) (StripSlice × StripSlice) (StripSlice × StripSlice) :=
    { toFun := toFun
      map_add' := fun x y ↦ by
        have hsum : IsStripBvpSol (vorticityPrimitive ω) s lam φ σ k (x.1 + y.1) (x.2 + y.2)
            (fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).1 +
              (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k y.1 y.2 p).1)
            (fun p ↦ (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).2 +
              (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k y.1 y.2 p).2) := by
          refine ⟨fun p hp ↦ (((hsol x).1 p hp).add ((hsol y).1 p hp)).congr_deriv ?_,
            fun p hp ↦ (((hsol x).2.1 p hp).add ((hsol y).2.1 p hp)).congr_deriv ?_,
            by simp [(hsol x).2.2.1, (hsol y).2.2.1], by simp [(hsol x).2.2.2, (hsol y).2.2.2]⟩
          · simp only [evalClamped_def, ContinuousMap.add_apply]; ring
          · rw [stripProjCoeff_add hprinc]
            simp only [evalClamped_def, ContinuousMap.add_apply]; ring
        have huniq := stripBvpSol_unique hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hσ1
          (hlam_sq.trans (min_le_left _ _)) (hsol (x + y)) hsum
        exact Prod.ext (ContinuousMap.ext fun p ↦ (huniq p.1 p.2).1)
          (ContinuousMap.ext fun p ↦ (huniq p.1 p.2).2)
      map_smul' := fun α x ↦ by
        have hsmul : IsStripBvpSol (vorticityPrimitive ω) s lam φ σ k (α • x.1) (α • x.2)
            (fun p ↦ α * (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).1)
            (fun p ↦ α * (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k x.1 x.2 p).2) := by
          refine ⟨fun p hp ↦ (((hsol x).1 p hp).const_mul α).congr_deriv ?_,
            fun p hp ↦ (((hsol x).2.1 p hp).const_mul α).congr_deriv ?_,
            by simp [(hsol x).2.2.1], by simp [(hsol x).2.2.2]⟩
          · simp only [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul]; ring
          · rw [stripProjCoeff_smul]
            simp only [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul]; ring
        have huniq := stripBvpSol_unique hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hσ1
          (hlam_sq.trans (min_le_left _ _)) (hsol (α • x)) hsmul
        exact Prod.ext (ContinuousMap.ext fun p ↦ (huniq p.1 p.2).1)
          (ContinuousMap.ext fun p ↦ (huniq p.1 p.2).2) }
  refine hlin.mkContinuous (2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁) fun x ↦ ?_
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCres : 0 < stripResolventConst m₀ M₀ Mω cφ Cφ m₁ :=
    stripResolventConst_pos hm₀ hM₀ hcφ hCφ hm₁
  have hbd := stripBvpSol_linf_bound hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd
    hM1_lo hσ hσ1 hlam_sq (hsol x)
  have hsum_le : ‖x.1‖ + ‖x.2‖ ≤ 2 * ‖x‖ := by
    have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
    have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
    linarith
  have hB_nn : 0 ≤ 2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * ‖x‖ := by positivity
  have hlam_pos := hprinc.lam_pos
  have hRHS_le : stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * (‖x.1‖ + ‖x.2‖) ≤
      2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * ‖x‖ := by nlinarith
  refine max_le ((ContinuousMap.norm_le _ hB_nn).mpr fun p ↦ ?_)
    ((ContinuousMap.norm_le _ hB_nn).mpr fun p ↦ ?_)
  · have hp := hbd p.1 p.2
    have h1 : ‖(toFun x).1 p‖ ≤ (1 + lam * |k|) * ‖(toFun x).1 p‖ + ‖(toFun x).2 p‖ := by
      have : 0 ≤ lam * |k| * ‖(toFun x).1 p‖ :=
        mul_nonneg (mul_nonneg hlam_pos.le (abs_nonneg k)) (norm_nonneg _)
      linarith [norm_nonneg ((toFun x).2 p)]
    exact h1.trans (hp.trans hRHS_le)
  · have hp := hbd p.1 p.2
    have h1 : ‖(toFun x).2 p‖ ≤ (1 + lam * |k|) * ‖(toFun x).1 p‖ + ‖(toFun x).2 p‖ := by
      have : 0 ≤ (1 + lam * |k|) * ‖(toFun x).1 p‖ := mul_nonneg (by positivity) (norm_nonneg _)
      linarith
    exact h1.trans (hp.trans hRHS_le)

/-- The output of `stripResolventCLM` solves the 1D strip BVP on `[0, 1]`. -/
theorem isStripBvpSol_stripResolventCLM {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    (k : ℝ) (n₁ m₂ : StripSlice) :
    let R := stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
      hσ hσ1 hlam_sq k (n₁, m₂)
    IsStripBvpSol (vorticityPrimitive ω) s lam φ σ k n₁ m₂
      (evalClamped R.1) (evalClamped R.2) := by
  intro R
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hsol := isStripBvpSol_stripBvpShootSol hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hσ1
    (hlam_sq.trans (min_le_left _ _)) n₁ m₂ (k := k)
  have heq1 : ∀ p ∈ Icc (0 : ℝ) 1, evalClamped R.1 p =
      (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k n₁ m₂ p).1 := fun p hp ↦ by
    rw [evalClamped_of_mem _ hp]; simp [R, stripResolventCLM]
  have heq2 : ∀ p ∈ Icc (0 : ℝ) 1, evalClamped R.2 p =
      (stripBvpShootSol (vorticityPrimitive ω) s lam φ σ k n₁ m₂ p).2 := fun p hp ↦ by
    rw [evalClamped_of_mem _ hp]; simp [R, stripResolventCLM]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
  · refine ((hsol.1 p hp).congr heq1 (heq1 p hp)).congr_deriv ?_
    rw [heq2 p hp]
  · refine ((hsol.2.1 p hp).congr heq2 (heq2 p hp)).congr_deriv ?_
    rw [heq1 p hp]
  · rw [heq1 0 (left_mem_Icc.mpr zero_le_one)]; exact hsol.2.2.1
  · rw [heq1 1 (right_mem_Icc.mpr zero_le_one), heq2 1 (right_mem_Icc.mpr zero_le_one)]
    exact hsol.2.2.2

/-- Uniform weighted $L^\infty$ estimate for `stripResolventCLM`. -/
theorem stripResolventCLM_norm_bound {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    (k : ℝ) (n₁ m₂ : StripSlice) :
    let R := stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
      hσ hσ1 hlam_sq k (n₁, m₂)
    (1 + lam * |k|) * ‖R.1‖ ≤ stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * (‖n₁‖ + ‖m₂‖) ∧
    ‖R.2‖ ≤ stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * (‖n₁‖ + ‖m₂‖) := by
  intro R
  have hsol := isStripBvpSol_stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
    hφ_bdd hM1_lo hσ hσ1 hlam_sq k n₁ m₂
  have hbd := stripBvpSol_linf_bound hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd
    hM1_lo hσ hσ1 hlam_sq hsol
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hB_nn : 0 ≤ stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * (‖n₁‖ + ‖m₂‖) :=
    mul_nonneg (stripResolventConst_pos hm₀ hM₀ hcφ hCφ hm₁).le (by positivity)
  have hlam_pos := hprinc.lam_pos
  have hfac_pos : 0 < 1 + lam * |k| := by positivity
  constructor
  · rw [mul_comm, ← le_div_iff₀ hfac_pos]
    refine (ContinuousMap.norm_le _ (div_nonneg hB_nn hfac_pos.le)).mpr fun p ↦ ?_
    rw [le_div_iff₀ hfac_pos, mul_comm]
    have hp := hbd p.1 p.2
    rw [evalClamped_of_mem _ p.2, evalClamped_of_mem _ p.2] at hp
    linarith [norm_nonneg (R.2 p)]
  · refine (ContinuousMap.norm_le _ hB_nn).mpr fun p ↦ ?_
    have hp := hbd p.1 p.2
    rw [evalClamped_of_mem _ p.2, evalClamped_of_mem _ p.2] at hp
    have : 0 ≤ (1 + lam * |k|) * ‖R.1 p‖ := mul_nonneg hfac_pos.le (norm_nonneg _)
    linarith

private lemma stripResolventCLM_sub_le {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    {k k₀ Bζ : ℝ} (hζ_k : ‖stripFreq lam σ k‖ ≤ Bζ) (hζ_k0 : ‖stripFreq lam σ k₀‖ ≤ Bζ)
    (x : StripSlice × StripSlice) :
    let μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
    let C_tr := M₀ + 2 * M₀ ^ 4
    let θ := μstar / (2 * (C_tr + μstar))
    let C_u := Real.sqrt ((4 * M₀ ^ 3 / θ) * max (M₀ ^ 3 / θ) (2 * M₀ / μstar))
    let C_f := (2 * Bζ / m₀) * (2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁) + 1
    let L := ((1 + Bζ ^ 2 / m₀) * C_u + 1) * (2 * Real.pi * lam * C_f) +
      (Cφ / m₁) * (2 * Real.pi * lam) * (Cφ / m₀)
    let R := stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
      hσ hσ1 hlam_sq
    ‖R k x - R k₀ x‖ ≤ L * |k - k₀| * ‖x‖ := by
  intro μstar C_tr θ C_u C_f L R
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have ha_cont := continuousOn_laminarDerivProfile hΩ hs
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  have hlam_pos : 0 < lam := hprinc.lam_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hBζ_nn : 0 ≤ Bζ := (norm_nonneg _).trans hζ_k
  have hCres_pos : 0 < stripResolventConst m₀ M₀ Mω cφ Cφ m₁ :=
    stripResolventConst_pos hm₀ hM₀ hcφ hCφ hm₁
  have hCf_nn : 0 ≤ C_f := by dsimp only [C_f]; positivity
  have hCu_nn : 0 ≤ C_u := Real.sqrt_nonneg _
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hζ_sub : ‖stripFreq lam σ k - stripFreq lam σ k₀‖ = 2 * Real.pi * lam * |k - k₀| := by
    have heq : stripFreq lam σ k - stripFreq lam σ k₀ =
        ((2 * Real.pi * lam * (k - k₀) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have hsol1 := isStripBvpSol_stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
    hφ_bdd hM1_lo hσ hσ1 hlam_sq k x.1 x.2
  have hsol0 := isStripBvpSol_stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
    hφ_bdd hM1_lo hσ hσ1 hlam_sq k₀ x.1 x.2
  have horth1 := stripBvpSol_orth hΩ hs hm₀ ha_bdd hprinc hσ.1 hσ1 hsol1
  have horth0 := stripBvpSol_orth hΩ hs hm₀ ha_bdd hprinc hσ.1 hσ1 hsol0
  set du : ℝ → ℂ := fun p ↦ evalClamped (R k x).1 p - evalClamped (R k₀ x).1 p
  set dw : ℝ → ℂ := fun p ↦ evalClamped (R k x).2 p - evalClamped (R k₀ x).2 p
  set a_inv : StripSlice :=
    ⟨fun p ↦ ((laminarDerivProfile (vorticityPrimitive ω) s p.1 : ℂ)⁻¹),
      (Complex.continuous_ofReal.comp
        (ha_cont.comp_continuous continuous_subtype_val fun p ↦ p.2)).inv₀
        fun p ↦ Complex.ofReal_ne_zero.mpr (hm₀.trans_le (ha_bdd p.1 p.2).1).ne'⟩
  set f₂ : StripSlice :=
    -((stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2) • (a_inv * (R k₀ x).1)) +
      (Complex.I * (stripFreq lam σ k - stripFreq lam σ k₀)) • x.2
  set dc : ℂ := stripProjCoeff (vorticityPrimitive ω) s lam φ σ k x.1 x.2 -
    stripProjCoeff (vorticityPrimitive ω) s lam φ σ k₀ x.1 x.2
  have hdu : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt du
        (((laminarDerivProfile (vorticityPrimitive ω) s p ^ 3 : ℝ) : ℂ) *
          (dw p - evalClamped (0 : StripSlice) p))
        (Icc (0 : ℝ) 1) p := fun p hp ↦
    ((hsol1.1 p hp).sub (hsol0.1 p hp)).congr_deriv (by simp [dw, evalClamped_def]; ring)
  have hdw : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt dw
        ((stripFreq lam σ k ^ 2 / (laminarDerivProfile (vorticityPrimitive ω) s p : ℂ)) * du p -
          evalClamped f₂ p +
          dc * (((φ p / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ)))
        (Icc (0 : ℝ) 1) p := fun p hp ↦
    ((hsol1.2.1 p hp).sub (hsol0.2.1 p hp)).congr_deriv (by
      simp only [du, dc, f₂, evalClamped_of_mem _ hp, ContinuousMap.add_apply,
        ContinuousMap.neg_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
        a_inv, ContinuousMap.coe_mk, smul_eq_mul, div_eq_mul_inv]
      ring)
  have hdu0 : du 0 = 0 := by
    dsimp only [du]; rw [hsol1.2.2.1, hsol0.2.2.1, sub_self]
  have hdw1 : dw 1 = du 1 := by
    dsimp only [du, dw]; rw [hsol1.2.2.2, hsol0.2.2.2]
  have horth_d : (∫ p in (0 : ℝ)..1,
      ((φ p / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ) * du p) = 0 := by
    have hi : ∀ u : StripSlice, IntervalIntegrable
        (fun p ↦ ((φ p / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ) *
          evalClamped u p) volume 0 1 := fun u ↦
      ((Complex.continuous_ofReal.comp_continuousOn
        (hprinc.robin.continuousOn_phi.div ha_cont fun p hp ↦
          (hm₀.trans_le (ha_bdd p hp).1).ne')).mul
        (continuous_evalClamped u).continuousOn).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have heq : (∫ p in (0 : ℝ)..1,
        ((φ p / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ) * du p) =
        (∫ p in (0 : ℝ)..1,
          ((φ p / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ) *
            evalClamped (R k x).1 p) -
        (∫ p in (0 : ℝ)..1,
          ((φ p / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ) *
            evalClamped (R k₀ x).1 p) := by
      rw [← intervalIntegral.integral_sub (hi (R k x).1) (hi (R k₀ x).1)]
      exact intervalIntegral.integral_congr fun p _ ↦ by dsimp only [du]; ring
    rw [heq, horth1, horth0, sub_self]
  have hbd := stripBvp_general_linf_bound hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ
    (hlam_sq.trans (min_le_left _ _)) hdu hdw hdu0 hdw1 horth_d
  have hu0_le : ‖(R k₀ x).1‖ ≤ 2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * ‖x‖ := by
    have hb0 := (stripResolventCLM_norm_bound hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
      hφ_bdd hM1_lo hσ hσ1 hlam_sq k₀ x.1 x.2).1
    have h1 : ‖(R k₀ x).1‖ ≤ (1 + lam * |k₀|) * ‖(R k₀ x).1‖ := by
      nlinarith [mul_nonneg hlam_pos.le (abs_nonneg k₀), norm_nonneg (R k₀ x).1]
    have hx : ‖x.1‖ + ‖x.2‖ ≤ 2 * ‖x‖ := by
      have h1' : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
      have h2' : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
      linarith
    exact h1.trans (hb0.trans (by nlinarith))
  have hainv_le : ‖a_inv‖ ≤ m₀⁻¹ :=
    (ContinuousMap.norm_le _ (inv_nonneg.mpr hm₀.le)).mpr fun p ↦ by
      simp only [a_inv, ContinuousMap.coe_mk, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hm₀.trans_le (ha_bdd p.1 p.2).1)]
      exact inv_anti₀ hm₀ (ha_bdd p.1 p.2).1
  have hζ2_sub : ‖stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2‖ ≤
      2 * Bζ * (2 * Real.pi * lam * |k - k₀|) := by
    have hfac : stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2 =
        (stripFreq lam σ k + stripFreq lam σ k₀) * (stripFreq lam σ k - stripFreq lam σ k₀) := by
      ring
    rw [hfac, norm_mul, hζ_sub]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (by positivity)
  have hf₂_le : ‖f₂‖ ≤ 2 * Real.pi * lam * C_f * |k - k₀| * ‖x‖ := by
    have h1 : ‖(stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2) • (a_inv * (R k₀ x).1)‖ ≤
        (2 * Bζ / m₀) * (2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁) *
          (2 * Real.pi * lam * |k - k₀|) * ‖x‖ := by
      calc _ = ‖stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2‖ * ‖a_inv * (R k₀ x).1‖ :=
            norm_smul _ _
        _ ≤ ‖stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2‖ * (‖a_inv‖ * ‖(R k₀ x).1‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (2 * Bζ * (2 * Real.pi * lam * |k - k₀|)) *
            (m₀⁻¹ * (2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁ * ‖x‖)) :=
            mul_le_mul hζ2_sub (mul_le_mul hainv_le hu0_le (norm_nonneg _) (inv_nonneg.mpr hm₀.le))
              (by positivity) (by positivity)
        _ = _ := by ring
    have h2 : ‖(Complex.I * (stripFreq lam σ k - stripFreq lam σ k₀)) • x.2‖ ≤
        (2 * Real.pi * lam * |k - k₀|) * ‖x‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, hζ_sub]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    calc ‖f₂‖ ≤ ‖-((stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2) • (a_inv * (R k₀ x).1))‖ +
          ‖(Complex.I * (stripFreq lam σ k - stripFreq lam σ k₀)) • x.2‖ := norm_add_le _ _
      _ = ‖(stripFreq lam σ k ^ 2 - stripFreq lam σ k₀ ^ 2) • (a_inv * (R k₀ x).1)‖ +
          ‖(Complex.I * (stripFreq lam σ k - stripFreq lam σ k₀)) • x.2‖ := by rw [norm_neg]
      _ ≤ _ := by dsimp only [C_f]; linarith
  have hdc_le : ‖dc‖ ≤ (Cφ / m₁) * (2 * Real.pi * lam * |k - k₀|) * ‖x‖ := by
    have heq : dc = ((∫ p in (0 : ℝ)..1,
        φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ)⁻¹ *
        ((Complex.I * (stripFreq lam σ k - stripFreq lam σ k₀)) *
          (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped x.2 p)) := by
      simp only [dc, stripProjCoeff_def]; ring
    rw [heq, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hζ_sub]
    have hM1_pos : 0 < ∫ p in (0 : ℝ)..1,
        φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p := hm₁.trans_le hM1_lo
    have hinv : ‖((∫ p in (0 : ℝ)..1,
        φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ)⁻¹‖ ≤ m₁⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM1_pos]
      exact inv_anti₀ hm₁ hM1_lo
    have hint : ‖∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped x.2 p‖ ≤ Cφ * ‖x‖ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := Cφ * ‖x‖) (f := fun p ↦ ((φ p : ℝ) : ℂ) * evalClamped x.2 p) fun p hp ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hp
          have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
          have hφ_nn : 0 ≤ φ p := le_trans (mul_nonneg hcφ.le hp'.1) (hφ_bdd p hp').1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ_nn]
          exact mul_le_mul (hφ_bdd p hp').2.1
            ((norm_evalClamped_le x.2 p).trans (le_max_right _ _)) (norm_nonneg _) hCφ_pos.le
      simpa [abs_of_pos zero_lt_one] using hle
    calc _ ≤ m₁⁻¹ * ((2 * Real.pi * lam * |k - k₀|) * (Cφ * ‖x‖)) :=
          mul_le_mul hinv (mul_le_mul_of_nonneg_left hint (by positivity))
            (by positivity) (inv_nonneg.mpr hm₁.le)
      _ = (Cφ / m₁) * (2 * Real.pi * lam * |k - k₀|) * ‖x‖ := by ring
  have hRHS_nn : 0 ≤ L * |k - k₀| * ‖x‖ := by positivity
  refine max_le ((ContinuousMap.norm_le _ hRHS_nn).mpr fun p ↦ ?_)
    ((ContinuousMap.norm_le _ hRHS_nn).mpr fun p ↦ ?_)
  · have hp := hbd.1 p.1 p.2
    simp only [du, evalClamped_of_mem _ p.2, norm_zero, zero_add] at hp
    have h1 : C_u * ‖f₂‖ ≤ C_u * (2 * Real.pi * lam * C_f * |k - k₀| * ‖x‖) :=
      mul_le_mul_of_nonneg_left hf₂_le hCu_nn
    have hcoeff : C_u * (2 * Real.pi * lam * C_f) ≤ L := by
      dsimp only [L]
      have : 0 ≤ (Bζ ^ 2 / m₀) * C_u * (2 * Real.pi * lam * C_f) := by positivity
      have : 0 ≤ 2 * Real.pi * lam * C_f := by positivity
      have : 0 ≤ (Cφ / m₁) * (2 * Real.pi * lam) * (Cφ / m₀) := by positivity
      nlinarith
    have h2 : C_u * (2 * Real.pi * lam * C_f * |k - k₀| * ‖x‖) ≤ L * |k - k₀| * ‖x‖ := by
      have hmul := mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (abs_nonneg (k - k₀)) (norm_nonneg x))
      linarith
    exact hp.trans (h1.trans h2)
  · have hp := hbd.2 p.1 p.2
    simp only [dw, evalClamped_of_mem _ p.2, norm_zero, zero_add] at hp
    have hζ2 : 1 + ‖stripFreq lam σ k‖ ^ 2 / m₀ ≤ 1 + Bζ ^ 2 / m₀ := by
      have := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hζ_k 2) hm₀.le
      linarith
    have h1 : (1 + ‖stripFreq lam σ k‖ ^ 2 / m₀) * (C_u * ‖f₂‖) ≤
        (1 + Bζ ^ 2 / m₀) * (C_u * (2 * Real.pi * lam * C_f * |k - k₀| * ‖x‖)) :=
      mul_le_mul hζ2 (mul_le_mul_of_nonneg_left hf₂_le hCu_nn)
        (mul_nonneg hCu_nn (norm_nonneg _)) (by positivity)
    have h3 : ‖dc‖ * (Cφ / m₀) ≤
        (Cφ / m₁) * (2 * Real.pi * lam * |k - k₀|) * ‖x‖ * (Cφ / m₀) :=
      mul_le_mul_of_nonneg_right hdc_le (div_nonneg hCφ_pos.le hm₀.le)
    calc ‖(R k x).2 p - (R k₀ x).2 p‖
        ≤ (1 + ‖stripFreq lam σ k‖ ^ 2 / m₀) * (C_u * ‖f₂‖) + ‖f₂‖ + ‖dc‖ * (Cφ / m₀) := hp
      _ ≤ L * |k - k₀| * ‖x‖ := by dsimp only [L]; linarith

/-- Operator-norm continuity of `k ↦ stripResolventCLM ... k`. -/
theorem continuous_stripResolventCLM {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4)) :
    Continuous (stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
      hσ hσ1 hlam_sq) := by
  set R := stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
    hσ hσ1 hlam_sq
  have hM₀ : 0 < M₀ := hm₀.trans_le ((ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  have hlam_pos : 0 < lam := hprinc.lam_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hCres_pos : 0 < stripResolventConst m₀ M₀ Mω cφ Cφ m₁ :=
    stripResolventConst_pos hm₀ hM₀ hcφ hCφ hm₁
  rw [continuous_iff_continuousAt]
  intro k₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set μstar := (cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)
  set C_tr := M₀ + 2 * M₀ ^ 4
  set θ := μstar / (2 * (C_tr + μstar))
  set C_u := Real.sqrt ((4 * M₀ ^ 3 / θ) * max (M₀ ^ 3 / θ) (2 * M₀ / μstar))
  set Bζ : ℝ := 2 * Real.pi * lam * (|k₀| + 1) + lam * σ
  set C_f : ℝ := (2 * Bζ / m₀) * (2 * stripResolventConst m₀ M₀ Mω cφ Cφ m₁) + 1
  set L : ℝ := ((1 + Bζ ^ 2 / m₀) * C_u + 1) * (2 * Real.pi * lam * C_f) +
    (Cφ / m₁) * (2 * Real.pi * lam) * (Cφ / m₀)
  have hBζ_nn : 0 ≤ Bζ := by dsimp only [Bζ]; have := hσ.1; positivity
  have hCu_nn : 0 ≤ C_u := Real.sqrt_nonneg _
  have hCf_nn : 0 ≤ C_f := by dsimp only [C_f]; positivity
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun k hk ↦ ?_⟩
  have hk_dist : |k - k₀| < min 1 (ε / (L + 1)) := by rwa [Real.dist_eq] at hk
  have hk_le1 : |k - k₀| ≤ 1 := (hk_dist.trans_le (min_le_left _ _)).le
  have hζ_k : ‖stripFreq lam σ k‖ ≤ Bζ := by
    have hk_abs : |k| ≤ |k₀| + 1 := by
      calc |k| = |(k - k₀) + k₀| := by ring_nf
        _ ≤ |k - k₀| + |k₀| := abs_add_le _ _
        _ ≤ 1 + |k₀| := by linarith
        _ = |k₀| + 1 := by ring
    calc ‖stripFreq lam σ k‖
        ≤ |(stripFreq lam σ k).re| + |(stripFreq lam σ k).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = 2 * Real.pi * lam * |k| + lam * σ := by
          rw [stripFreq_re, stripFreq_im, abs_mul, abs_of_pos (by positivity),
            abs_of_nonneg (mul_nonneg hlam_pos.le hσ.1)]
      _ ≤ Bζ := by
          dsimp only [Bζ]
          nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hlam_pos]
  have hζ_k0 : ‖stripFreq lam σ k₀‖ ≤ Bζ := by
    calc ‖stripFreq lam σ k₀‖
        ≤ |(stripFreq lam σ k₀).re| + |(stripFreq lam σ k₀).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = 2 * Real.pi * lam * |k₀| + lam * σ := by
          rw [stripFreq_re, stripFreq_im, abs_mul, abs_of_pos (by positivity),
            abs_of_nonneg (mul_nonneg hlam_pos.le hσ.1)]
      _ ≤ Bζ := by
          dsimp only [Bζ]
          nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hlam_pos]
  have hop : ‖R k - R k₀‖ ≤ L * |k - k₀| :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_nn (abs_nonneg _)) fun x ↦
      stripResolventCLM_sub_le hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
        hσ hσ1 hlam_sq hζ_k hζ_k0 x
  rw [dist_eq_norm]
  calc ‖R k - R k₀‖ ≤ L * |k - k₀| := hop
    _ ≤ (L + 1) * |k - k₀| := by nlinarith [abs_nonneg (k - k₀)]
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_left (hk_dist.trans_le (min_le_right _ _)) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Hermitian conjugate symmetry of `stripResolventCLM`: complex-conjugating the data and negating
$k$ complex-conjugates the solution. -/
theorem stripResolventCLM_conj_neg {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    (k : ℝ) (n₁ m₂ : StripSlice) :
    let R := stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
      hσ hσ1 hlam_sq
    R (-k) (conjSlice n₁, conjSlice m₂) =
      (conjSlice (R k (n₁, m₂)).1, conjSlice (R k (n₁, m₂)).2) := by
  intro R
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hsol_k := isStripBvpSol_stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
    hφ_bdd hM1_lo hσ hσ1 hlam_sq k n₁ m₂
  have hsol_nk := isStripBvpSol_stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
    hφ_bdd hM1_lo hσ hσ1 hlam_sq (-k) (conjSlice n₁) (conjSlice m₂)
  have hc_conj : stripProjCoeff (vorticityPrimitive ω) s lam φ σ (-k)
      (conjSlice n₁) (conjSlice m₂) =
      star (stripProjCoeff (vorticityPrimitive ω) s lam φ σ k n₁ m₂) := by
    have hφ_c : ContinuousOn (fun p ↦ (φ p : ℂ)) (Icc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn hprinc.robin.continuousOn_phi
    have hφ'_c : ContinuousOn (fun p ↦ ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ))
        (Icc (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn hprinc.robin.continuousOn_derivWithin
    have hi1 : IntervalIntegrable
        (fun p ↦ ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) volume 0 1 :=
      (hφ'_c.mul (continuous_evalClamped n₁).continuousOn).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hi2 : IntervalIntegrable
        (fun p ↦ ((φ p : ℝ) : ℂ) * evalClamped m₂ p) volume 0 1 :=
      (hφ_c.mul (continuous_evalClamped m₂).continuousOn).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hcomm1 := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi1
    have hcomm2 := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi2
    have heq1 : (∫ p in (0 : ℝ)..1,
        ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped (conjSlice n₁) p) =
        star (∫ p in (0 : ℝ)..1,
          ((derivWithin φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped n₁ p) := by
      change _ = (Complex.conjCLE.toContinuousLinearMap) _
      rw [← hcomm1]
      exact intervalIntegral.integral_congr fun p _ ↦ by
        simp [evalClamped_def, conjSlice]
    have heq2 : (∫ p in (0 : ℝ)..1,
        ((φ p : ℝ) : ℂ) * evalClamped (conjSlice m₂) p) =
        star (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p) := by
      change _ = (Complex.conjCLE.toContinuousLinearMap) _
      rw [← hcomm2]
      exact intervalIntegral.integral_congr fun p _ ↦ by
        simp [evalClamped_def, conjSlice]
    simp only [stripProjCoeff_def, heq1, heq2, I_mul_stripFreq_neg, map_mul, map_add, map_neg,
      map_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hconj_sol : IsStripBvpSol (vorticityPrimitive ω) s lam φ σ (-k)
      (conjSlice n₁) (conjSlice m₂)
      (evalClamped (conjSlice (R k (n₁, m₂)).1))
      (evalClamped (conjSlice (R k (n₁, m₂)).2)) := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
    · have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt p
        (hsol_k.1 p hp)
      refine h.congr_deriv ?_
      change starRingEnd ℂ (((laminarDerivProfile (vorticityPrimitive ω) s p ^ 3 : ℝ) : ℂ) *
        (evalClamped (R k (n₁, m₂)).2 p - evalClamped n₁ p)) = _
      simp only [map_mul, map_sub, Complex.conj_ofReal, evalClamped_def, conjSlice,
        ContinuousMap.coe_mk, Complex.star_def]
    · have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt p
        (hsol_k.2.1 p hp)
      refine h.congr_deriv ?_
      change starRingEnd ℂ ((stripFreq lam σ k ^ 2 /
        (laminarDerivProfile (vorticityPrimitive ω) s p : ℂ)) *
        evalClamped (R k (n₁, m₂)).1 p -
        (Complex.I * stripFreq lam σ k) * evalClamped m₂ p +
        stripProjCoeff (vorticityPrimitive ω) s lam φ σ k n₁ m₂ *
          (((φ p / laminarDerivProfile (vorticityPrimitive ω) s p : ℝ) : ℂ))) = _
      have hsq : starRingEnd ℂ (stripFreq lam σ k ^ 2) = stripFreq lam σ (-k) ^ 2 := by
        simpa [Complex.star_def] using (stripFreq_sq_neg lam σ k).symm
      have hi : starRingEnd ℂ Complex.I * starRingEnd ℂ (stripFreq lam σ k) =
          Complex.I * stripFreq lam σ (-k) := by
        rw [← map_mul]
        simpa [Complex.star_def] using (I_mul_stripFreq_neg lam σ k).symm
      have hc' : starRingEnd ℂ (stripProjCoeff (vorticityPrimitive ω) s lam φ σ k n₁ m₂) =
          stripProjCoeff (vorticityPrimitive ω) s lam φ σ (-k) (conjSlice n₁) (conjSlice m₂) := by
        simpa [Complex.star_def] using hc_conj.symm
      simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal]
      rw [hsq, hi, hc']
      simp only [evalClamped_def, conjSlice, ContinuousMap.coe_mk, Complex.star_def]
    · have := congrArg star hsol_k.2.2.1
      simpa [evalClamped_def, conjSlice] using this
    · have := congrArg star hsol_k.2.2.2
      simpa [evalClamped_def, conjSlice] using this
  have huniq := stripBvpSol_unique hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ hσ1
    (hlam_sq.trans (min_le_left _ _)) hsol_nk hconj_sol
  refine Prod.ext (ContinuousMap.ext fun p ↦ ?_) (ContinuousMap.ext fun p ↦ ?_)
  · simpa [evalClamped_of_mem _ p.2] using (huniq p.1 p.2).1
  · simpa [evalClamped_of_mem _ p.2] using (huniq p.1 p.2).2

/-- Even-frequency parity symmetry of `stripResolventCLM` at $\sigma = 0$: negating $k$ and $m_2$
leaves $(u, w)$ invariant. -/
theorem stripResolventCLM_even_zero {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s lam m₀ M₀ Mω cφ Cφ m₁ : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hMω : 0 ≤ Mω) (hcφ : 0 < cφ) (hCφ : cφ ≤ Cφ) (hm₁ : 0 < m₁)
    (ha_bdd : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω)
    {φ : ℝ → ℝ} (hprinc : IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ)
    (hφ_bdd : ∀ p ∈ Icc (0 : ℝ) 1, cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ)
    (hM1_lo : m₁ ≤ ∫ p in (0 : ℝ)..1,
      φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p)
    (hlam_sq : lam ^ 2 ≤ min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10) (1 / 4))
    (k : ℝ) (n₁ m₂ : StripSlice) :
    let hσ0 : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    let R := stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc hφ_bdd hM1_lo
      hσ0 zero_ne_one hlam_sq
    R (-k) (n₁, -m₂) = R k (n₁, m₂) := by
  intro hσ0 R
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hsol_k := isStripBvpSol_stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
    hφ_bdd hM1_lo hσ0 zero_ne_one hlam_sq k n₁ m₂
  have hsol_nk := isStripBvpSol_stripResolventCLM hω hs hm₀ hMω hcφ hCφ hm₁ ha_bdd hω_bdd hprinc
    hφ_bdd hM1_lo hσ0 zero_ne_one hlam_sq (-k) n₁ (-m₂)
  have hc_eq : stripProjCoeff (vorticityPrimitive ω) s lam φ 0 (-k) n₁ (-m₂) =
      stripProjCoeff (vorticityPrimitive ω) s lam φ 0 k n₁ m₂ := by
    have heq2 : (∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped (-m₂) p) =
        -(∫ p in (0 : ℝ)..1, ((φ p : ℝ) : ℂ) * evalClamped m₂ p) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun p _ ↦ by simp [evalClamped_def]
    simp only [stripProjCoeff_def, stripFreq_zero_sigma_neg, heq2]; ring
  have hsame : IsStripBvpSol (vorticityPrimitive ω) s lam φ 0 (-k) n₁ (-m₂)
      (evalClamped (R k (n₁, m₂)).1) (evalClamped (R k (n₁, m₂)).2) := by
    refine ⟨hsol_k.1, fun p hp ↦ (hsol_k.2.1 p hp).congr_deriv ?_, hsol_k.2.2.1, hsol_k.2.2.2⟩
    simp only [stripFreq_zero_sigma_neg, hc_eq, evalClamped_def, ContinuousMap.neg_apply]; ring
  have huniq := stripBvpSol_unique hΩ hs hm₀ hcφ hCφ ha_bdd hprinc hφ_bdd hσ0 zero_ne_one
    (hlam_sq.trans (min_le_left _ _)) hsol_nk hsame
  refine Prod.ext (ContinuousMap.ext fun p ↦ ?_) (ContinuousMap.ext fun p ↦ ?_)
  · simpa [evalClamped_of_mem _ p.2] using (huniq p.1 p.2).1
  · simpa [evalClamped_of_mem _ p.2] using (huniq p.1 p.2).2


end WaterWave
