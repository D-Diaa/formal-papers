module

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Dynamics.HybridSystem.Stability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Carathéodory Hybrid Solutions, Shifted Hybrid Domains, and Perturbation Enlargements

Carathéodory solution theory, hybrid-time shift invariance, jointly continuous relaxed
class-$\mathcal{KL}$ envelopes, and classical/deterministic/enlargement bridges for hybrid
inclusions:

1. **Shifted hybrid domains and jointly continuous $\mathcal{KL}$ envelopes**:
   `Dynamics.shiftHybridDomain`, `Dynamics.IsHybridTimeDomain.shiftHybridDomain`, and
   `Dynamics.IsHybridArc.shiftHybridDomain` establish autonomous time-and-jump shift invariance of
   hybrid time domains and hybrid arcs. `Dynamics.exists_continuousOn_isRelaxedClassKL_ge`
   dominates any relaxed class-$\mathcal{KL}$ function on $[0, \infty)^2$ by a jointly continuous
   relaxed class-$\mathcal{KL}$ function.
2. **Carathéodory hybrid solutions, stability, and window-Lyapunov UGpAS**:
   `Dynamics.HybridInclusion.IsCaratheodorySolution` formalizes Carathéodory hybrid solutions using
   `ODE.IsAbsolutelyContinuousOn` on compact slice subintervals and almost-everywhere derivative
   inclusions, together with `Dynamics.HybridInclusion.IsCompleteCaratheodorySolution`,
   `Dynamics.HybridInclusion.caratheodoryBasinOfPreAttraction`,
   `Dynamics.HybridInclusion.IsCaratheodoryKLStableOn`,
   `Dynamics.HybridInclusion.IsCaratheodoryUGpAS`,
   `Dynamics.HybridInclusion.IsCaratheodoryUGpAS.exists_continuousOn_isRelaxedClassKL`, and
   `Dynamics.HybridInclusion.isCaratheodoryUGpAS_of_nonincreasing_window_lyapunov`.
3. **Classical bridges, zero enlargement, and state-dependent enlargements**:
   We prove classical-to-Carathéodory inclusion (`IsSolution.isCaratheodorySolution`,
   `IsSolution.isCaratheodorySolution_enlarge`), exact equivalence for continuous deterministic
   systems (`isCaratheodorySolution_ofDeterministic_iff`,
   `isCaratheodoryUGpAS_ofDeterministic_iff`), zero-enlargement recovery under
   `SatisfiesBasicConditions` (`enlarge_zero_sets_and_maps`,
   `isCaratheodorySolution_enlarge_zero_iff`), and state-dependent enlargements
   `Dynamics.HybridInclusion.enlargeState` (`IsCaratheodorySolution.enlarge_of_enlargeState`,
   `IsSolution.enlarge_of_enlargeState`).
4. **Non-vacuity and non-tautology witnesses**: `[Nontrivial]` positive and negative witnesses on
   `ℝ` for every new Carathéodory solution and stability predicate.

## Main declarations

- `Dynamics.shiftHybridDomain`, `Dynamics.IsHybridTimeDomain.shiftHybridDomain`,
  `Dynamics.IsHybridArc.shiftHybridDomain`, `Dynamics.exists_continuousOn_isRelaxedClassKL_ge`.
- `Dynamics.HybridInclusion.IsCaratheodorySolution`,
  `Dynamics.HybridInclusion.IsCompleteCaratheodorySolution`,
  `Dynamics.HybridInclusion.caratheodoryBasinOfPreAttraction`,
  `Dynamics.HybridInclusion.IsCaratheodoryKLStableOn`,
  `Dynamics.HybridInclusion.IsCaratheodoryUGpAS`,
  `Dynamics.HybridInclusion.IsCaratheodoryUGpAS.exists_continuousOn_isRelaxedClassKL`,
  `Dynamics.HybridInclusion.isCaratheodoryUGpAS_of_nonincreasing_window_lyapunov`.
- `Dynamics.HybridInclusion.IsSolution.isCaratheodorySolution`,
  `Dynamics.HybridInclusion.IsSolution.isCaratheodorySolution_enlarge`,
  `Dynamics.HybridInclusion.isCaratheodorySolution_ofDeterministic_iff`,
  `Dynamics.HybridInclusion.isCaratheodoryUGpAS_ofDeterministic_iff`,
  `Dynamics.HybridInclusion.enlarge_zero_sets_and_maps`,
  `Dynamics.HybridInclusion.isCaratheodorySolution_enlarge_zero_iff`,
  `Dynamics.HybridInclusion.enlargeState`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped NNReal Pointwise Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Shifted hybrid time domains and jointly continuous relaxed class-$\mathcal{KL}$ envelopes -/

section ShiftAndSmoothKL

/-- The hybrid time domain obtained by shifting `E` so that `(t₀, j₀)` becomes `(0, 0)`:
`(s, k) ∈ shiftHybridDomain E t₀ j₀ ↔ 0 ≤ s ∧ (t₀ + s, j₀ + k) ∈ E`. -/
def shiftHybridDomain (E : Set (ℝ × ℕ)) (t₀ : ℝ) (j₀ : ℕ) : Set (ℝ × ℕ) :=
  {p : ℝ × ℕ | 0 ≤ p.1 ∧ (t₀ + p.1, j₀ + p.2) ∈ E}

lemma shiftHybridDomain_def (E : Set (ℝ × ℕ)) (t₀ : ℝ) (j₀ : ℕ) :
    shiftHybridDomain E t₀ j₀ = {p : ℝ × ℕ | 0 ≤ p.1 ∧ (t₀ + p.1, j₀ + p.2) ∈ E} := rfl

@[simp, grind =] lemma mem_shiftHybridDomain_iff {E : Set (ℝ × ℕ)} {t₀ : ℝ} {j₀ : ℕ}
    {p : ℝ × ℕ} :
    p ∈ shiftHybridDomain E t₀ j₀ ↔ 0 ≤ p.1 ∧ (t₀ + p.1, j₀ + p.2) ∈ E := Iff.rfl

lemma zero_mem_shiftHybridDomain_of_mem {E : Set (ℝ × ℕ)} {t₀ : ℝ} {j₀ : ℕ}
    (h0 : (t₀, j₀) ∈ E) : (0, 0) ∈ shiftHybridDomain E t₀ j₀ := by simpa using h0

lemma hybridTimeSlice_shiftHybridDomain (E : Set (ℝ × ℕ)) (t₀ : ℝ) (j₀ k : ℕ) :
    hybridTimeSlice (shiftHybridDomain E t₀ j₀) k =
      Set.Ici 0 ∩ (fun s ↦ t₀ + s) ⁻¹' hybridTimeSlice E (j₀ + k) := rfl

/-- Shifting a hybrid time domain `E` to any anchor `(t₀, j₀) ∈ E` yields a hybrid time
domain. -/
theorem IsHybridTimeDomain.shiftHybridDomain {E : Set (ℝ × ℕ)} (hE : IsHybridTimeDomain E)
    {t₀ : ℝ} {j₀ : ℕ} (h0 : (t₀, j₀) ∈ E) :
    IsHybridTimeDomain (Dynamics.shiftHybridDomain E t₀ j₀) := by
  refine ⟨fun p hp ↦ hp.1, fun p q hp hq hpq ↦ ?_, fun T J hTJ ↦ ?_⟩
  · have hle : t₀ + p.1 ≤ t₀ + q.1 := hE.fst_le_of_lt hp.2 hq.2 (Nat.add_lt_add_left hpq j₀)
    linarith
  · obtain ⟨τ, _, hτend, hstep, htrunc⟩ := hE.exists_truncation_of_mem hTJ.2
    have hτ_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ j₀ + J + 1 → τ a ≤ τ b := fun a b hab hb ↦ by
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih =>
        exact (ih (Nat.le_of_succ_le hb)).trans (hstep m (Nat.le_of_succ_le_succ hb))
    have h0_in : (t₀, j₀) ∈ E ∩ (Set.Icc 0 (t₀ + T) ×ˢ Set.Iic (j₀ + J)) :=
      ⟨h0, ⟨hE.nonneg_of_mem h0, by linarith [hTJ.1]⟩,
        Set.mem_Iic.mpr (Nat.le_add_right j₀ J)⟩
    rw [htrunc, Set.mem_iUnion₂] at h0_in
    rcases h0_in with ⟨m, _, h0_Icc, hmj⟩; cases hmj
    let σ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else τ (j₀ + k) - t₀
    refine ⟨σ, rfl, ?_, ?_, ?_⟩
    · simp only [σ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [show j₀ + (J + 1) = j₀ + J + 1 by omega, hτend]; ring
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp only [σ, ↓reduceIte, zero_add, one_ne_zero]; linarith [h0_Icc.2]
      · simp only [σ, hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have h1 := hstep (j₀ + k) (by omega)
        rw [show j₀ + (k + 1) = (j₀ + k) + 1 by omega]; linarith
    · ext ⟨s, k⟩; constructor
      · rintro ⟨⟨hs0, hmem⟩, ⟨_, hsT⟩, hkJ⟩
        have h_in : (t₀ + s, j₀ + k) ∈ E ∩ (Set.Icc 0 (t₀ + T) ×ˢ Set.Iic (j₀ + J)) :=
          ⟨hmem, ⟨by linarith [hE.nonneg_of_mem h0], by linarith⟩,
            Set.mem_Iic.mpr (Nat.add_le_add_left (Set.mem_Iic.mp hkJ) j₀)⟩
        rw [htrunc, Set.mem_iUnion₂] at h_in; rcases h_in with ⟨m, _, hm, hmk⟩; cases hmk
        refine Set.mem_iUnion₂.mpr ⟨k, Set.mem_Iic.mp hkJ, ⟨?_, ?_⟩, rfl⟩
        · by_cases hk0 : k = 0
          · subst hk0; simpa [σ] using hs0
          · simp only [σ, hk0, ↓reduceIte]; linarith [hm.1]
        · simp only [σ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [show j₀ + (k + 1) = (j₀ + k) + 1 by omega]; linarith [hm.2]
      · intro hmem; rw [Set.mem_iUnion₂] at hmem
        rcases hmem with ⟨m, hmJ, hm_Icc, hmk⟩
        have hmk' : k = m := Set.mem_singleton_iff.mp hmk; subst hmk'
        have hs0 : 0 ≤ s := by
          by_cases hk0 : k = 0
          · subst hk0; simpa [σ] using hm_Icc.1
          · have hle : τ (j₀ + 1) ≤ τ (j₀ + k) := hτ_mono (by omega) (by omega)
            have h1 : τ (j₀ + k) - t₀ ≤ s := by simpa [σ, hk0] using hm_Icc.1
            linarith [h0_Icc.2]
        have hsT : s ≤ T := by
          have h1 : s ≤ τ (j₀ + (k + 1)) - t₀ := by simpa [σ] using hm_Icc.2
          linarith [hτ_mono (a := j₀ + (k + 1)) (b := j₀ + J + 1) (by omega) le_rfl, hτend]
        have hin_orig : (t₀ + s, j₀ + k) ∈
            ⋃ p ≤ j₀ + J, Set.Icc (τ p) (τ (p + 1)) ×ˢ {p} := by
          refine Set.mem_iUnion₂.mpr ⟨j₀ + k, Nat.add_le_add_left hmJ j₀, ⟨?_, ?_⟩, rfl⟩
          · by_cases hk0 : k = 0
            · subst hk0; rw [Nat.add_zero]; linarith [h0_Icc.1]
            · have h1 : τ (j₀ + k) - t₀ ≤ s := by simpa [σ, hk0] using hm_Icc.1
              linarith
          · have h1 : s ≤ τ (j₀ + (k + 1)) - t₀ := by simpa [σ] using hm_Icc.2
            rw [show j₀ + k + 1 = j₀ + (k + 1) by omega]; linarith
        rw [← htrunc] at hin_orig
        exact ⟨⟨hs0, hin_orig.1⟩, ⟨hs0, hsT⟩, Set.mem_Iic.mpr hmJ⟩

/-- Shifting a hybrid arc `(E, φ)` to any anchor `(t₀, j₀) ∈ E` yields a hybrid arc. -/
theorem IsHybridArc.shiftHybridDomain {X : Type*} [TopologicalSpace X]
    {E : Set (ℝ × ℕ)} {φ : ℝ × ℕ → X} (hφ : IsHybridArc E φ) {t₀ : ℝ} {j₀ : ℕ}
    (h0 : (t₀, j₀) ∈ E) :
    IsHybridArc (Dynamics.shiftHybridDomain E t₀ j₀) (fun p ↦ φ (t₀ + p.1, j₀ + p.2)) :=
  ⟨Dynamics.IsHybridTimeDomain.shiftHybridDomain hφ.isHybridTimeDomain h0, fun k ↦
    (hφ.continuousOn_slice (j₀ + k)).comp (continuous_const.add continuous_id).continuousOn
      fun _ hs ↦ hs.2⟩

/-- Any relaxed class-$\mathcal{KL}$ function is bounded above on `[0, ∞) × [0, ∞)` by a jointly
continuous relaxed class-$\mathcal{KL}$ function. -/
theorem exists_continuousOn_isRelaxedClassKL_ge {β : ℝ → ℝ → ℝ} (hβ : IsRelaxedClassKL β) :
    ∃ β' : ℝ → ℝ → ℝ, IsRelaxedClassKL β' ∧
      ContinuousOn (Function.uncurry β') (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      ∀ ⦃r s : ℝ⦄, 0 ≤ r → 0 ≤ s → β r s ≤ β' r s := by
  let β₁ : ℝ → ℝ → ℝ := fun r s ↦ ∫ u in (s - 1)..s, β r (max u 0)
  have hβ₁_int : ∀ {r : ℝ}, 0 ≤ r → ∀ a b : ℝ,
      IntervalIntegrable (fun u ↦ β r (max u 0)) volume a b := fun hr a b ↦
    (show Antitone (fun u : ℝ ↦ β _ (max u 0)) from fun _ _ hu ↦
      hβ.anti_right hr (le_max_right _ _) (max_le_max_right 0 hu)).intervalIntegrable
  have hβ₁_ge : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → β r s ≤ β₁ r s := fun {r s} hr hs ↦ by
    rw [show β r s = ∫ _ in (s - 1)..s, β r s by simp]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hβ₁_int hr _ _) fun u hu ↦ hβ.anti_right hr (le_max_right _ _) (max_le hu.2 hs)
  have hβ₁_le : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → β₁ r s ≤ β r (max (s - 1) 0) := fun {r s} hr _ ↦ by
    rw [show β r (max (s - 1) 0) = ∫ _ in (s - 1)..s, β r (max (s - 1) 0) by simp]
    exact intervalIntegral.integral_mono_on (by linarith) (hβ₁_int hr _ _)
      intervalIntegrable_const fun u hu ↦
        hβ.anti_right hr (le_max_right _ _) (max_le_max_right 0 hu.1)
  have hβ₁_nn : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → 0 ≤ β₁ r s :=
    fun hr hs ↦ (hβ.nonneg hr hs).trans (hβ₁_ge hr hs)
  have hβ₁_mono : ∀ {r₁ r₂ s : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → β₁ r₁ s ≤ β₁ r₂ s :=
    fun hr₁ hrr ↦ intervalIntegral.integral_mono_on (by linarith) (hβ₁_int hr₁ _ _)
      (hβ₁_int (hr₁.trans hrr) _ _) fun _ _ ↦ hβ.mono_left hr₁ hrr (le_max_right _ _)
  have hβ₁_anti : ∀ {r s₁ s₂ : ℝ}, 0 ≤ r → s₁ ≤ s₂ → β₁ r s₂ ≤ β₁ r s₁ :=
    fun {r s₁ s₂} hr hs ↦ by
      have hsub := intervalIntegral.integral_comp_add_right
        (f := fun u ↦ β r (max u 0)) (a := s₁ - 1) (b := s₁) (s₂ - s₁)
      rw [show s₁ - 1 + (s₂ - s₁) = s₂ - 1 by ring, show s₁ + (s₂ - s₁) = s₂ by ring] at hsub
      change ∫ u in (s₂ - 1)..s₂, β r (max u 0) ≤ _; rw [← hsub]
      have hanti2 : Antitone (fun u : ℝ ↦ β r (max (u + (s₂ - s₁)) 0)) := fun _ _ hu ↦
        hβ.anti_right hr (le_max_right _ _) (max_le_max_right 0 (by linarith))
      exact intervalIntegral.integral_mono_on (by linarith) hanti2.intervalIntegrable
        (hβ₁_int hr _ _) fun _ _ ↦
          hβ.anti_right hr (le_max_right _ _) (max_le_max_right 0 (by linarith))
  have hβ₁_lip_s : ∀ {r s₁ s₂ : ℝ}, 0 ≤ r → 0 ≤ s₁ → 0 ≤ s₂ →
      |β₁ r s₁ - β₁ r s₂| ≤ β r 0 * |s₁ - s₂| := fun {r s₁ s₂} hr _ _ ↦ by
    have hstep : ∀ a b : ℝ, a ≤ b → β₁ r a - β₁ r b ≤ β r 0 * (b - a) := fun a b hab ↦ by
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hβ₁_int hr (a - 1) a) (hβ₁_int hr a b)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hβ₁_int hr (a - 1) (b - 1)) (hβ₁_int hr (b - 1) b)
      have hnn2 : 0 ≤ ∫ u in a..b, β r (max u 0) :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ hβ.nonneg hr (le_max_right _ _)
      have hle1 : (∫ u in (a - 1)..(b - 1), β r (max u 0)) ≤ β r 0 * (b - a) :=
        (intervalIntegral.integral_mono_on (by linarith) (hβ₁_int hr _ _)
          intervalIntegrable_const fun _ _ ↦
            hβ.anti_right hr le_rfl (le_max_right _ _)).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
      dsimp [β₁]; linarith
    rcases le_total s₁ s₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (hβ₁_anti hr hle)),
        abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; exact hstep s₁ s₂ hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (hβ₁_anti hr hle)), neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep s₂ s₁ hle
  let β' : ℝ → ℝ → ℝ := fun r s ↦
    if r ≤ 0 then 0 else ∫ θ in (0 : ℝ)..1, β₁ ((1 + θ) * r) s
  have hβ'_int : ∀ {r s : ℝ}, 0 ≤ r →
      IntervalIntegrable (fun θ : ℝ ↦ β₁ ((1 + θ) * r) s) volume 0 1 := fun {r s} hr ↦
    (show MonotoneOn (fun θ : ℝ ↦ β₁ ((1 + θ) * r) s) (Set.uIcc 0 1) from
      fun θ₁ hθ₁ θ₂ hθ₂ hθ ↦ by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ₁ hθ₂
        exact hβ₁_mono (by nlinarith [hθ₁.1]) (by nlinarith)).intervalIntegrable
  have hβ'_ge : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → β₁ r s ≤ β' r s := fun {r s} hr hs ↦ by
    by_cases hr0 : r ≤ 0
    · obtain rfl : r = 0 := le_antisymm hr0 hr
      simpa [β', hβ.map_zero_left (le_max_right (s - 1) 0)] using hβ₁_le le_rfl hs
    · push Not at hr0; simp only [β', not_le.mpr hr0, ↓reduceIte]
      rw [show β₁ r s = ∫ _ in (0 : ℝ)..1, β₁ r s by simp]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hβ'_int hr0.le) fun θ hθ ↦ hβ₁_mono hr0.le (by nlinarith [hθ.1])
  have hβ'_le : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
      β' r s ≤ β (2 * r) (max (s - 1) 0) := fun {r s} hr hs ↦ by
    by_cases hr0 : r ≤ 0
    · simp only [β', hr0, ↓reduceIte]; exact hβ.nonneg (by linarith) (le_max_right _ _)
    · push Not at hr0; simp only [β', not_le.mpr hr0, ↓reduceIte]
      rw [show β (2 * r) (max (s - 1) 0) =
          ∫ _ in (0 : ℝ)..1, β (2 * r) (max (s - 1) 0) by simp]
      exact intervalIntegral.integral_mono_on zero_le_one (hβ'_int hr0.le)
        intervalIntegrable_const fun θ hθ ↦
          (hβ₁_mono (by nlinarith [hθ.1]) (by nlinarith [hθ.2])).trans (hβ₁_le (by linarith) hs)
  have hβ'_kl : IsRelaxedClassKL β' := by
    refine ⟨fun s hs ↦ ⟨fun r hr ↦ (hβ₁_nn hr hs).trans (hβ'_ge hr hs),
        fun r₁ hr₁ r₂ hr₂ hrr ↦ ?_, ?_⟩, fun r hr ↦ ⟨fun s₁ _ s₂ _ hss ↦ ?_, ?_⟩⟩
    · by_cases h1 : r₁ ≤ 0
      · simp only [β', h1, ↓reduceIte]; exact (hβ₁_nn hr₂ hs).trans (hβ'_ge hr₂ hs)
      · push Not at h1
        simp only [β', not_le.mpr h1, not_le.mpr (h1.trans_le hrr), ↓reduceIte]
        exact intervalIntegral.integral_mono_on zero_le_one (hβ'_int hr₁) (hβ'_int hr₂)
          fun θ hθ ↦ hβ₁_mono (by nlinarith [hθ.1]) (by nlinarith [hθ.1])
    · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_lt⟩ := hβ.exists_pos_forall_lt (le_max_right (s - 1) 0) hε
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hβ₁_nn hr.1.le hs).trans (hβ'_ge hr.1.le hs))]
      exact (hβ'_le hr.1.le hs).trans_lt
        (hδ_lt (2 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    · by_cases hr0 : r ≤ 0
      · simp [β', hr0]
      · simp only [β', hr0, ↓reduceIte]
        exact intervalIntegral.integral_mono_on zero_le_one (hβ'_int hr) (hβ'_int hr)
          fun θ hθ ↦ hβ₁_anti (by nlinarith [hθ.1]) hss
    · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨M, hM⟩ :=
        (Metric.tendsto_atTop.mp (hβ.tendsto_atTop_right (by linarith : 0 ≤ 2 * r))) ε hε
      filter_upwards [eventually_ge_atTop (max M 0 + 1)] with s hs
      have hs0 : 0 ≤ s := by linarith [le_max_right M 0]
      have hdist := hM (max (s - 1) 0)
        ((by linarith [le_max_left M 0] : M ≤ s - 1).trans (le_max_left _ _))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (hβ.nonneg (by linarith) (le_max_right _ _))] at hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hβ₁_nn hr hs0).trans (hβ'_ge hr hs0))]
      exact (hβ'_le hr hs0).trans_lt hdist
  have hβ'_cont : ContinuousOn (Function.uncurry β')
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
    rintro ⟨r₀, s₀⟩ ⟨hr₀, hs₀⟩
    change (0 : ℝ) ≤ r₀ at hr₀; change (0 : ℝ) ≤ s₀ at hs₀
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · obtain ⟨δ, hδ, hδ_lt⟩ := hβ.exists_pos_forall_lt le_rfl hε
      refine ⟨δ / 2, half_pos hδ, fun ⟨r, s⟩ ⟨hr, hs⟩ hdist ↦ ?_⟩
      change (0 : ℝ) ≤ r at hr; change (0 : ℝ) ≤ s at hs
      have hr_lt : r < δ / 2 := by
        have h1 : dist r 0 < δ / 2 := (le_max_left _ _).trans_lt hdist
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hr] at h1
      simp only [Function.uncurry, show β' 0 s₀ = 0 by simp [β'], Real.dist_eq, sub_zero,
        abs_of_nonneg (hβ'_kl.nonneg hr hs)]
      exact (hβ'_le hr hs).trans_lt
        ((hβ.anti_right (by linarith) le_rfl (le_max_right _ _)).trans_lt
          (hδ_lt (2 * r) ⟨by linarith, by linarith⟩))
    · have hβ'_eq : ∀ {r s : ℝ}, 0 < r →
          β' r s = r⁻¹ * ∫ u in r..(2 * r), β₁ u s := fun {r s} hr ↦ by
        simp only [β', not_le.mpr hr, ↓reduceIte]
        have h1 := intervalIntegral.integral_comp_mul_right
          (f := fun y ↦ β₁ (r + y) s) (a := (0 : ℝ)) (b := 1) hr.ne'
        have h2 := intervalIntegral.integral_comp_add_left
          (f := fun u ↦ β₁ u s) (a := (0 : ℝ)) (b := r) r
        rw [show (fun θ : ℝ ↦ β₁ ((1 + θ) * r) s) = fun θ ↦ β₁ (r + θ * r) s from
          by ext θ; congr 1; ring, h1]
        simp only [zero_mul, one_mul, smul_eq_mul]
        rw [h2, add_zero, show r + r = 2 * r by ring]
      have hβ₁_int_u : ∀ {s a b : ℝ}, 0 ≤ a → 0 ≤ b →
          IntervalIntegrable (fun u ↦ β₁ u s) volume a b := fun ha hb ↦
        (show MonotoneOn (fun u ↦ β₁ u _) (Set.uIcc _ _) from fun _ hu₁ _ _ hu ↦
          hβ₁_mono ((le_min ha hb).trans hu₁.1) hu).intervalIntegrable
      have hM : 0 ≤ β (4 * r₀) 0 := hβ.nonneg (by linarith) le_rfl
      set C : ℝ := β (4 * r₀) 0 + 1
      have hC_pos : 0 < C := by linarith
      set δ : ℝ := min (r₀ / 2) (min (ε / (2 * C)) (ε * r₀ / (24 * C)))
      have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos)
        (lt_min (div_pos hε (by positivity)) (div_pos (mul_pos hε hr₀_pos) (by positivity)))
      refine ⟨δ, hδ_pos, fun ⟨r, s⟩ ⟨hr, hs⟩ hdist ↦ ?_⟩
      change (0 : ℝ) ≤ r at hr; change (0 : ℝ) ≤ s at hs
      have hr_dist : |r - r₀| < δ := by
        simpa [Real.dist_eq] using (le_max_left _ _).trans_lt hdist
      have hs_dist : |s - s₀| < δ := by
        simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hdist
      have hr_half : r₀ / 2 < r := by
        linarith [(abs_lt.mp (hr_dist.trans_le (min_le_left _ _))).1]
      have hr_pos : 0 < r := by linarith
      have hr_hi : 2 * r ≤ 4 * r₀ := by
        linarith [(abs_lt.mp (hr_dist.trans_le (min_le_left _ _))).2]
      have h_s_diff : |β' r s - β' r s₀| ≤ C * |s - s₀| := by
        simp only [β', not_le.mpr hr_pos, ↓reduceIte]
        rw [← intervalIntegral.integral_sub (hβ'_int hr) (hβ'_int hr)]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := C * |s - s₀|)
          (f := fun θ ↦ β₁ ((1 + θ) * r) s - β₁ ((1 + θ) * r) s₀) fun θ hθ ↦ by
            rw [Set.uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs]
            have h1 := hβ₁_lip_s (r := (1 + θ) * r) (by nlinarith [hθ.1]) hs hs₀
            have h2 : β ((1 + θ) * r) 0 ≤ C := by
              have hle := hβ.mono_left (by nlinarith [hθ.1] : 0 ≤ (1 + θ) * r)
                (by nlinarith [hθ.2] : (1 + θ) * r ≤ 4 * r₀) le_rfl
              linarith
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        simpa [Real.norm_eq_abs] using hbd
      have h_s_lt : |β' r s - β' r s₀| < ε / 2 := by
        have h1 := mul_lt_mul_of_pos_left
          (hs_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hC_pos
        have heq : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC_pos.ne']
        linarith
      have h_r_diff : |β' r s₀ - β' r₀ s₀| < ε / 2 := by
        rw [hβ'_eq hr_pos, hβ'_eq hr₀_pos]
        set I₁ := ∫ u in r..(2 * r), β₁ u s₀
        set I₀ := ∫ u in r₀..(2 * r₀), β₁ u s₀
        have hbd_seg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 4 * r₀ → b ≤ 4 * r₀ →
            |∫ u in a..b, β₁ u s₀| ≤ C * |b - a| := fun a b ha hb ha4 hb4 ↦ by
          have hni := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
            (f := fun u ↦ β₁ u s₀) (a := a) (b := b) fun u hu ↦ by
              have hu_lo : 0 ≤ u := (le_min ha hb).trans hu.1.le
              have hu_hi : u ≤ 4 * r₀ := hu.2.trans (max_le ha4 hb4)
              rw [Real.norm_eq_abs, abs_of_nonneg (hβ₁_nn hu_lo hs₀)]
              linarith [(hβ₁_le (r := u) hu_lo hs₀).trans
                (hβ.anti_right hu_lo le_rfl (le_max_right _ _)),
                hβ.mono_left hu_lo hu_hi le_rfl]
          rwa [Real.norm_eq_abs] at hni
        have hI₀_le : |I₀| ≤ r₀ * C := by
          have h0 := hbd_seg r₀ (2 * r₀) hr₀ (by linarith) (by linarith) (by linarith)
          rw [show 2 * r₀ - r₀ = r₀ by ring, abs_of_pos hr₀_pos] at h0; linarith
        have hI_diff : |I₁ - I₀| ≤ 3 * C * |r - r₀| := by
          have hsp1 := intervalIntegral.integral_add_adjacent_intervals
            (hβ₁_int_u (s := s₀) (a := r₀) (b := r) hr₀ hr)
            (hβ₁_int_u (s := s₀) (a := r) (b := 2 * r) hr (by linarith))
          have hsp2 := intervalIntegral.integral_add_adjacent_intervals
            (hβ₁_int_u (s := s₀) (a := r₀) (b := 2 * r₀) hr₀ (by linarith))
            (hβ₁_int_u (s := s₀) (a := 2 * r₀) (b := 2 * r) (by linarith) (by linarith))
          have hsub : I₁ - I₀ = (∫ u in (2 * r₀)..(2 * r), β₁ u s₀) -
              ∫ u in r₀..r, β₁ u s₀ := by dsimp [I₁, I₀]; linarith
          have h1 := hbd_seg (2 * r₀) (2 * r) (by linarith) (by linarith) (by linarith) hr_hi
          have h2 := hbd_seg r₀ r hr₀ hr (by linarith) (by linarith)
          have h3 : |2 * r - 2 * r₀| = 2 * |r - r₀| := by
            rw [show 2 * r - 2 * r₀ = 2 * (r - r₀) by ring, abs_mul, abs_of_pos two_pos]
          rw [h3] at h1; rw [hsub]
          linarith [abs_sub (∫ u in (2 * r₀)..(2 * r), β₁ u s₀) (∫ u in r₀..r, β₁ u s₀)]
        have halg : r⁻¹ * I₁ - r₀⁻¹ * I₀ =
            r⁻¹ * (I₁ - I₀) + ((r₀ - r) / (r * r₀)) * I₀ := by
          field_simp [hr_pos.ne', hr₀_pos.ne']; ring
        rw [halg]
        have hterm1 : |r⁻¹ * (I₁ - I₀)| ≤ (2 / r₀) * (3 * C * |r - r₀|) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
          have hinv : r⁻¹ ≤ 2 / r₀ := by
            rw [inv_eq_one_div, div_le_div_iff₀ hr_pos hr₀_pos]; linarith
          exact mul_le_mul hinv hI_diff (abs_nonneg _) (by positivity)
        have hterm2 : |((r₀ - r) / (r * r₀)) * I₀| ≤ (2 / r₀) * C * |r - r₀| := by
          rw [abs_mul, abs_div, abs_sub_comm, abs_of_pos (mul_pos hr_pos hr₀_pos)]
          have hdiv : |r - r₀| / (r * r₀) ≤ (2 / (r₀ * r₀)) * |r - r₀| := by
            rw [div_eq_mul_inv, mul_comm |r - r₀|]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hr_pos hr₀_pos)
              (mul_pos hr₀_pos hr₀_pos)]; nlinarith
          exact (mul_le_mul hdiv hI₀_le (abs_nonneg _) (by positivity)).trans_eq
            (by field_simp [hr₀_pos.ne'])
        have hlt_r : |r - r₀| < ε * r₀ / (24 * C) :=
          hr_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hfin : (8 * C / r₀) * |r - r₀| < ε / 2 :=
          (mul_lt_mul_of_pos_left hlt_r (by positivity : 0 < 8 * C / r₀)).trans
            (by rw [show (8 * C / r₀) * (ε * r₀ / (24 * C)) = (2 / 3) * (ε / 2) by
              field_simp [hr₀_pos.ne', hC_pos.ne']; ring]; linarith)
        have hcomb : (2 / r₀) * (3 * C * |r - r₀|) + (2 / r₀) * C * |r - r₀| =
            (8 * C / r₀) * |r - r₀| := by ring
        have htri := abs_add_le (r⁻¹ * (I₁ - I₀)) (((r₀ - r) / (r * r₀)) * I₀)
        linarith
      simp only [Function.uncurry, Real.dist_eq]
      linarith [abs_sub_le (β' r s) (β' r s₀) (β' r₀ s₀)]
  exact ⟨β', hβ'_kl, hβ'_cont, fun r s hr hs ↦ (hβ₁_ge hr hs).trans (hβ'_ge hr hs)⟩

end ShiftAndSmoothKL

/-! ### Carathéodory hybrid solutions, stability, and window-Lyapunov UGpAS -/

namespace HybridInclusion

section Caratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(E_dom, φ)` is a *Carathéodory hybrid solution* to a hybrid inclusion `H` on a real
normed vector space `E` if `(E_dom, φ)` is a hybrid arc in `E`, every compact subinterval `[a, b]`
of each nontrivial slice `j` admits an absolutely continuous representation
`ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b`, `φ (t, j) ∈ H.flowSet` and
`deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j))` hold on (and almost everywhere on)
`interior (hybridTimeSlice E_dom j)`, and every discrete jump `(t, j) → (t, j + 1)` satisfies
`φ (t, j) ∈ H.jumpSet` and `φ (t, j + 1) ∈ H.jumpMap (φ (t, j))`. -/
def IsCaratheodorySolution (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : Prop :=
  IsHybridArc E_dom φ ∧
    (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
      (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
        ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
      (∀ t ∈ interior (hybridTimeSlice E_dom j), φ (t, j) ∈ H.flowSet) ∧
      (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
        deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)))) ∧
    ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
      φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j))

lemma isCaratheodorySolution_def (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) :
    H.IsCaratheodorySolution E_dom φ =
      (IsHybridArc E_dom φ ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
            ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
          (∀ t ∈ interior (hybridTimeSlice E_dom j), φ (t, j) ∈ H.flowSet) ∧
          (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
            deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)))) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j))) := rfl

@[simp, grind =] lemma isCaratheodorySolution_iff {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} :
    H.IsCaratheodorySolution E_dom φ ↔
      IsHybridArc E_dom φ ∧
        (∀ j : ℕ, (hybridTimeSlice E_dom j).Nontrivial →
          (∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ hybridTimeSlice E_dom j →
            ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b) ∧
          (∀ t ∈ interior (hybridTimeSlice E_dom j), φ (t, j) ∈ H.flowSet) ∧
          (∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
            deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)))) ∧
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
          φ (t, j) ∈ H.jumpSet ∧ φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) := Iff.rfl

private lemma nontrivial_of_mem_interior {S : Set ℝ} {t : ℝ} (ht : t ∈ interior S) :
    S.Nontrivial := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  refine ⟨t, interior_subset ht, t + ε / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith

lemma IsCaratheodorySolution.isHybridArc {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ) : IsHybridArc E_dom φ := h.1

lemma IsCaratheodorySolution.isHybridTimeDomain {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ) : IsHybridTimeDomain E_dom :=
  h.1.isHybridTimeDomain

lemma IsCaratheodorySolution.isAbsolutelyContinuousOn {H : HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ)
    {j : ℕ} {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ hybridTimeSlice E_dom j) :
    ODE.IsAbsolutelyContinuousOn (fun s ↦ φ (s, j)) a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ by
      have ht_eq : t = a := le_antisymm ht.2 ht.1; simp [ht_eq]⟩
  · exact (h.2.1 j ⟨a, hsub ⟨le_rfl, hlt.le⟩, b, hsub ⟨hlt.le, le_rfl⟩, hlt.ne⟩).1
      a b hlt.le hsub

lemma IsCaratheodorySolution.mem_flowSet {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ) {j : ℕ} {t : ℝ}
    (ht : t ∈ interior (hybridTimeSlice E_dom j)) : φ (t, j) ∈ H.flowSet :=
  (h.2.1 j (nontrivial_of_mem_interior ht)).2.1 t ht

lemma IsCaratheodorySolution.ae_deriv_mem_flowMap {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ) {j : ℕ}
    (hne : (hybridTimeSlice E_dom j).Nontrivial) :
    ∀ᵐ t ∂volume.restrict (interior (hybridTimeSlice E_dom j)),
      deriv (fun s ↦ φ (s, j)) t ∈ H.flowMap (φ (t, j)) := (h.2.1 j hne).2.2

lemma IsCaratheodorySolution.mem_jumpSet {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ) {t : ℝ} {j : ℕ}
    (htj : (t, j) ∈ E_dom) (htj1 : (t, j + 1) ∈ E_dom) : φ (t, j) ∈ H.jumpSet :=
  (h.2.2 htj htj1).1

lemma IsCaratheodorySolution.mem_jumpMap {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ) {t : ℝ} {j : ℕ}
    (htj : (t, j) ∈ E_dom) (htj1 : (t, j + 1) ∈ E_dom) :
    φ (t, j + 1) ∈ H.jumpMap (φ (t, j)) := (h.2.2 htj htj1).2

/-- A complete Carathéodory hybrid solution is a Carathéodory hybrid solution whose domain is
complete. -/
def IsCompleteCaratheodorySolution (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) : Prop :=
  H.IsCaratheodorySolution E_dom φ ∧ IsCompleteHybridTimeDomain E_dom

lemma isCompleteCaratheodorySolution_def (H : HybridInclusion E) (E_dom : Set (ℝ × ℕ))
    (φ : ℝ × ℕ → E) :
    H.IsCompleteCaratheodorySolution E_dom φ =
      (H.IsCaratheodorySolution E_dom φ ∧ IsCompleteHybridTimeDomain E_dom) := rfl

@[simp, grind =] lemma isCompleteCaratheodorySolution_iff {H : HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    H.IsCompleteCaratheodorySolution E_dom φ ↔
      H.IsCaratheodorySolution E_dom φ ∧ IsCompleteHybridTimeDomain E_dom := Iff.rfl

/-- Shifting a Carathéodory hybrid solution to any anchor `(t₀, j₀) ∈ E_dom` yields a
Carathéodory hybrid solution on `shiftHybridDomain E_dom t₀ j₀`. -/
theorem IsCaratheodorySolution.shiftHybridDomain {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (hsol : H.IsCaratheodorySolution E_dom φ) {t₀ : ℝ} {j₀ : ℕ}
    (h0 : (t₀, j₀) ∈ E_dom) :
    H.IsCaratheodorySolution (Dynamics.shiftHybridDomain E_dom t₀ j₀)
      (fun p ↦ φ (t₀ + p.1, j₀ + p.2)) := by
  refine ⟨hsol.isHybridArc.shiftHybridDomain h0, fun k hk ↦ ?_,
    fun t k htk htk1 ↦ hsol.2.2 htk.2 htk1.2⟩
  have hsub_int : (fun s : ℝ ↦ t₀ + s) ''
      interior (hybridTimeSlice (Dynamics.shiftHybridDomain E_dom t₀ j₀) k) ⊆
      interior (hybridTimeSlice E_dom (j₀ + k)) := by
    rintro y ⟨s, hs, rfl⟩; rw [hybridTimeSlice_shiftHybridDomain] at hs
    have hs' : s ∈ interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) :=
      (interior_mono Set.inter_subset_right) hs
    have hpre := (Homeomorph.addLeft t₀).preimage_interior (hybridTimeSlice E_dom (j₀ + k))
    change (fun u ↦ t₀ + u) ⁻¹' interior (hybridTimeSlice E_dom (j₀ + k)) =
      interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) at hpre
    rwa [← hpre] at hs'
  have hne_orig : (hybridTimeSlice E_dom (j₀ + k)).Nontrivial := by
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := hk
    exact ⟨t₀ + s₁, hs₁.2, t₀ + s₂, hs₂.2, fun heq ↦ hne (add_left_cancel heq)⟩
  refine ⟨fun a b hab hsub ↦ ?_, fun s hs ↦ hsol.mem_flowSet (hsub_int ⟨s, hs, rfl⟩), ?_⟩
  · have hsub' : Set.Icc (t₀ + a) (t₀ + b) ⊆ hybridTimeSlice E_dom (j₀ + k) := fun u hu ↦ by
      have h1 : (t₀ + (u - t₀), j₀ + k) ∈ E_dom :=
        (@hsub (u - t₀) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2
      rwa [add_sub_cancel] at h1
    obtain ⟨v, hv_int, hv_rep⟩ := hsol.isAbsolutelyContinuousOn (by linarith) hsub'
    refine ⟨fun s ↦ v (t₀ + s), by simpa using hv_int.comp_add_left t₀, fun s hs ↦ ?_⟩
    rw [intervalIntegral.integral_comp_add_left (f := v) (a := a) (b := s) t₀]
    exact hv_rep (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have hae := hsol.ae_deriv_mem_flowMap hne_orig
    rw [ae_restrict_iff' isOpen_interior.measurableSet] at hae ⊢
    filter_upwards [(MeasureTheory.measurePreserving_add_left volume t₀).quasiMeasurePreserving.ae
      hae] with s hs hs_int
    have hderiv_eq : deriv (fun u ↦ φ (t₀ + u, j₀ + k)) s =
        deriv (fun u ↦ φ (u, j₀ + k)) (t₀ + s) := by
      simpa [add_comm] using deriv_comp_add_const (f := fun u ↦ φ (u, j₀ + k)) t₀ s
    rw [hderiv_eq]; exact hs (hsub_int ⟨s, hs_int, rfl⟩)

/-- Shifting a classical hybrid solution to any anchor `(t₀, j₀) ∈ E_dom` yields a classical
hybrid solution on `shiftHybridDomain E_dom t₀ j₀`. -/
theorem IsSolution.shiftHybridDomain {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (hsol : H.IsSolution E_dom φ) {t₀ : ℝ} {j₀ : ℕ} (h0 : (t₀, j₀) ∈ E_dom) :
    H.IsSolution (Dynamics.shiftHybridDomain E_dom t₀ j₀)
      (fun p ↦ φ (t₀ + p.1, j₀ + p.2)) := by
  refine ⟨hsol.isHybridArc.shiftHybridDomain h0, fun k _ s hs ↦ ?_,
    fun t k htk htk1 ↦ hsol.2.2 htk.2 htk1.2⟩
  rw [hybridTimeSlice_shiftHybridDomain] at hs
  have hs' : s ∈ interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) :=
    (interior_mono Set.inter_subset_right) hs
  have hpre := (Homeomorph.addLeft t₀).preimage_interior (hybridTimeSlice E_dom (j₀ + k))
  change (fun u ↦ t₀ + u) ⁻¹' interior (hybridTimeSlice E_dom (j₀ + k)) =
    interior ((fun u ↦ t₀ + u) ⁻¹' hybridTimeSlice E_dom (j₀ + k)) at hpre
  rw [← hpre] at hs'
  obtain ⟨v, hvF, hdv⟩ := hsol.exists_hasDerivAt hs'
  refine ⟨hsol.mem_flowSet hs', v, hvF, ?_⟩
  have hdv' : HasDerivAt (fun u ↦ φ (u, j₀ + k)) v (s + t₀) := by simpa [add_comm] using hdv
  simpa [add_comm] using hdv'.comp_add_const s t₀

/-- Every Carathéodory solution of `H` is a Carathéodory solution of `H.enlarge ρ` for `0 ≤ ρ`. -/
theorem IsCaratheodorySolution.enlarge {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (hsol : H.IsCaratheodorySolution E_dom φ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (H.enlarge ρ).IsCaratheodorySolution E_dom φ := by
  refine ⟨hsol.isHybridArc, fun j hj ↦ ⟨(hsol.2.1 j hj).1,
    fun t ht ↦ H.subset_enlarge_flowSet hρ (hsol.mem_flowSet ht), ?_⟩, fun t j htj htj1 ↦ ?_⟩
  · filter_upwards [hsol.ae_deriv_mem_flowMap hj,
      ae_restrict_mem isOpen_interior.measurableSet] with t ht ht_int
    exact H.subset_enlarge_flowMap hρ (hsol.mem_flowSet ht_int) ht
  · have hxD := hsol.mem_jumpSet htj htj1
    exact ⟨H.subset_enlarge_jumpSet hρ hxD,
      H.subset_enlarge_jumpMap hρ hxD (hsol.mem_jumpMap htj htj1)⟩

/-- Carathéodory solutions of `H.enlarge ρ₁` remain Carathéodory solutions of `H.enlarge ρ₂`
whenever `ρ₁ ≤ ρ₂`. -/
theorem IsCaratheodorySolution.enlarge_mono {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} {ρ₁ ρ₂ : ℝ} (hsol : (H.enlarge ρ₁).IsCaratheodorySolution E_dom φ)
    (h : ρ₁ ≤ ρ₂) : (H.enlarge ρ₂).IsCaratheodorySolution E_dom φ := by
  refine ⟨hsol.isHybridArc, fun j hj ↦ ⟨(hsol.2.1 j hj).1,
    fun t ht ↦ H.enlarge_flowSet_mono h (hsol.mem_flowSet ht), ?_⟩, fun t j htj htj1 ↦ ?_⟩
  · filter_upwards [hsol.ae_deriv_mem_flowMap hj] with t ht
    exact H.enlarge_flowMap_mono h _ ht
  · exact ⟨H.enlarge_jumpSet_mono h (hsol.mem_jumpSet htj htj1),
      H.enlarge_jumpMap_mono h _ (hsol.mem_jumpMap htj htj1)⟩

/-- Carathéodory basin of pre-attraction $\mathcal{B}_p^{\mathrm{Car}}(A)$: initial states from
which all Carathéodory solutions of `H` are bounded and all complete Carathéodory solutions
converge to `A`. -/
def caratheodoryBasinOfPreAttraction (H : HybridInclusion E) (A : Set E) : Set E :=
  {ζ : E | ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
    (0, 0) ∈ E_dom → φ (0, 0) = ζ →
    Bornology.IsBounded (φ '' E_dom) ∧
      (IsCompleteHybridTimeDomain E_dom →
        ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
          (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε)}

lemma caratheodoryBasinOfPreAttraction_def (H : HybridInclusion E) (A : Set E) :
    H.caratheodoryBasinOfPreAttraction A =
      {ζ : E | ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) = ζ →
        Bornology.IsBounded (φ '' E_dom) ∧
          (IsCompleteHybridTimeDomain E_dom →
            ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
              (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε)} := rfl

@[simp, grind =] lemma mem_caratheodoryBasinOfPreAttraction_iff {H : HybridInclusion E}
    {A : Set E} {ζ : E} :
    ζ ∈ H.caratheodoryBasinOfPreAttraction A ↔
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
        (0, 0) ∈ E_dom → φ (0, 0) = ζ →
        Bornology.IsBounded (φ '' E_dom) ∧
          (IsCompleteHybridTimeDomain E_dom →
            ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄,
              (t, j) ∈ E_dom → T ≤ t + (j : ℝ) → Metric.infDist (φ (t, j)) A < ε) := Iff.rfl

/-- Carathéodory class-$\mathcal{KL}$ stability of `A` on `B ⊆ E` with respect to an indicator
`ω : E → ℝ`: there exists `β ∈ IsRelaxedClassKL` such that every Carathéodory solution `(E_dom, φ)`
of `H` starting in `B` stays in `B` and satisfies `ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + j)`. -/
def IsCaratheodoryKLStableOn (H : HybridInclusion E) (ω : E → ℝ) (B : Set E) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
    ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
      H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
        ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
          φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ))

lemma isCaratheodoryKLStableOn_def (H : HybridInclusion E) (ω : E → ℝ) (B : Set E) :
    H.IsCaratheodoryKLStableOn ω B =
      (∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
          H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ))) := rfl

@[simp, grind =] lemma isCaratheodoryKLStableOn_iff {H : HybridInclusion E} {ω : E → ℝ}
    {B : Set E} :
    H.IsCaratheodoryKLStableOn ω B ↔
      ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
          H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom → φ (0, 0) ∈ B →
            ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
              φ (t, j) ∈ B ∧ ω (φ (t, j)) ≤ β (ω (φ (0, 0))) (t + (j : ℝ)) := Iff.rfl

/-- Carathéodory uniform global pre-asymptotic stability (UGpAS) of `A` for `H`. -/
def IsCaratheodoryUGpAS (H : HybridInclusion E) (A : Set E) : Prop :=
  (∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
    ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
        Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A)) ∧
  (∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ T > (0 : ℝ),
    ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
      Metric.infDist (φ (0, 0)) A ≤ r →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
        Metric.infDist (φ (t, j)) A ≤ δ)

lemma isCaratheodoryUGpAS_def (H : HybridInclusion E) (A : Set E) :
    H.IsCaratheodoryUGpAS A =
      ((∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A)) ∧
      (∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ T > (0 : ℝ),
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
          Metric.infDist (φ (0, 0)) A ≤ r →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
            Metric.infDist (φ (t, j)) A ≤ δ)) := rfl

@[simp, grind =] lemma isCaratheodoryUGpAS_iff {H : HybridInclusion E} {A : Set E} :
    H.IsCaratheodoryUGpAS A ↔
      (∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤ α (Metric.infDist (φ (0, 0)) A)) ∧
      (∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ T > (0 : ℝ),
        ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
          Metric.infDist (φ (0, 0)) A ≤ r →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → T ≤ t + (j : ℝ) →
            Metric.infDist (φ (t, j)) A ≤ δ) := Iff.rfl

/-- Carathéodory UGpAS implies a globally valid, jointly continuous relaxed
class-$\mathcal{KL}$ bound on `Set.univ`. -/
theorem IsCaratheodoryUGpAS.exists_continuousOn_isRelaxedClassKL {H : HybridInclusion E}
    {A : Set E} (h : H.IsCaratheodoryUGpAS A) :
    ∃ β : ℝ → ℝ → ℝ, IsRelaxedClassKL β ∧
      ContinuousOn (Function.uncurry β) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄,
        H.IsCaratheodorySolution E_dom φ → (0, 0) ∈ E_dom →
          ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom →
            Metric.infDist (φ (t, j)) A ≤
              β (Metric.infDist (φ (0, 0)) A) (t + (j : ℝ)) := by
  classical
  obtain ⟨⟨α, hα, hstab⟩, hattr⟩ := h
  let S : ℝ → ℝ → Set ℝ := fun r s ↦
    {d : ℝ | ∃ (E_dom : Set (ℝ × ℕ)) (φ : ℝ × ℕ → E) (t : ℝ) (j : ℕ),
      H.IsCaratheodorySolution E_dom φ ∧ Metric.infDist (φ (0, 0)) A ≤ r ∧
        (t, j) ∈ E_dom ∧ s ≤ t + (j : ℝ) ∧ d = Metric.infDist (φ (t, j)) A}
  let β₀ : ℝ → ℝ → ℝ := fun r s ↦ sSup (S r s)
  have hS_bdd : ∀ {r s : ℝ}, 0 ≤ r → ∀ d ∈ S r s, 0 ≤ d ∧ d ≤ α r := by
    rintro r s hr d ⟨E_dom, φ, t, j, hsol, h0, hp, _, rfl⟩
    exact ⟨Metric.infDist_nonneg,
      (hstab hsol hp).trans (hα.isClassK.monotoneOn Metric.infDist_nonneg hr h0)⟩
  have hBdd : ∀ {r s : ℝ}, 0 ≤ r → BddAbove (S r s) := fun hr ↦
    ⟨α _, fun d hd ↦ (hS_bdd hr d hd).2⟩
  have hβ_bounds : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ β₀ r s ∧ β₀ r s ≤ α r := fun {r s} hr ↦ by
    rcases (S r s).eq_empty_or_nonempty with hemp | ⟨d, hd⟩
    · simp [β₀, hemp, hα.isClassK.nonneg hr]
    · exact ⟨(hS_bdd hr d hd).1.trans (le_csSup (hBdd hr) hd),
        csSup_le ⟨d, hd⟩ fun d' hd' ↦ (hS_bdd hr d' hd').2⟩
  have hβ₀_kl : IsRelaxedClassKL β₀ := by
    refine ⟨fun s _ ↦ ⟨fun r hr ↦ (hβ_bounds hr).1, fun r₁ hr₁ r₂ _ hrr ↦ ?_, ?_⟩,
      fun r hr ↦ ⟨fun s₁ _ s₂ _ hss ↦ ?_, ?_⟩⟩
    · rcases (S r₁ s).eq_empty_or_nonempty with hemp | hne
      · simp only [β₀, hemp, Real.sSup_empty]; exact (hβ_bounds (hr₁.trans hrr)).1
      · exact csSup_le_csSup (hBdd (hr₁.trans hrr)) hne fun d ⟨E, φ, t, j, hs, h0, hp, ht, he⟩ ↦
          ⟨E, φ, t, j, hs, h0.trans hrr, hp, ht, he⟩
    · have hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0) := by
        simpa [hα.isClassK.map_zero] using (hα.isClassK.continuousOn 0 le_rfl).tendsto.mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      exact squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ_bounds (Set.mem_Ioi.mp hr).le).1)
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ_bounds (Set.mem_Ioi.mp hr).le).2) hα_lim
    · rcases (S r s₂).eq_empty_or_nonempty with hemp | hne
      · simp only [β₀, hemp, Real.sSup_empty]; exact (hβ_bounds hr).1
      · exact csSup_le_csSup (hBdd hr) hne fun d ⟨E, φ, t, j, hs, h0, hp, ht, he⟩ ↦
          ⟨E, φ, t, j, hs, h0, hp, hss.trans ht, he⟩
    · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · refine ⟨0, fun s _ ↦ ?_⟩
        have h0 : β₀ 0 s = 0 := le_antisymm
          (by simpa [hα.isClassK.map_zero] using (hβ_bounds le_rfl).2) (hβ_bounds le_rfl).1
        simpa [h0] using hε
      · obtain ⟨T, _, hT⟩ := hattr (ε / 2) (half_pos hε) r hr_pos
        refine ⟨T, fun s hs ↦ ?_⟩
        have hle : β₀ r s ≤ ε / 2 := by
          rcases (S r s).eq_empty_or_nonempty with hemp | hne
          · simp [β₀, hemp, (half_pos hε).le]
          · exact csSup_le hne fun d ⟨E, φ, t, j, hsol, h0, hp, hts, heq⟩ ↦
              heq ▸ hT hsol h0 hp (hs.trans hts)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ_bounds hr).1]; linarith
  obtain ⟨β, hβ_kl, hβ_cont, hβ_ge⟩ := exists_continuousOn_isRelaxedClassKL_ge hβ₀_kl
  refine ⟨β, hβ_kl, hβ_cont, fun E_dom φ hsol _ t j hp ↦ ?_⟩
  have hs0 : 0 ≤ t + (j : ℝ) :=
    add_nonneg (hsol.isHybridTimeDomain.nonneg_of_mem hp) (Nat.cast_nonneg j)
  exact (le_csSup (hBdd Metric.infDist_nonneg)
    ⟨E_dom, φ, t, j, hsol, le_rfl, hp, le_rfl, rfl⟩).trans (hβ_ge Metric.infDist_nonneg hs0)

/-- Carathéodory counterpart of `isUGpAS_of_nonincreasing_window_lyapunov`: a $\mathcal{K}_\infty$
sandwiched Lyapunov function `V` that is nonincreasing along Carathéodory flows and jumps and
strictly decreases across every hybrid window `[Δ, Δ + 1]` certifies `H.IsCaratheodoryUGpAS A`. -/
theorem isCaratheodoryUGpAS_of_nonincreasing_window_lyapunov {H : HybridInclusion E} {A : Set E}
    {V : E → ℝ} {α₁ α₂ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hsand : ∀ x : E, α₁ (Metric.infDist x A) ≤ V x ∧ V x ≤ α₂ (Metric.infDist x A))
    (hflow_mono : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j : ℕ⦄, t₁ ≤ t₂ → (t₁, j) ∈ E_dom → (t₂, j) ∈ E_dom →
        V (φ (t₂, j)) ≤ V (φ (t₁, j)))
    (hjump_mono : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
      ∀ ⦃t : ℝ⦄ ⦃j : ℕ⦄, (t, j) ∈ E_dom → (t, j + 1) ∈ E_dom →
        V (φ (t, j + 1)) ≤ V (φ (t, j)))
    (hwindow : ∃ Δ > (0 : ℝ), ∃ ρ : ℝ → ℝ, IsPosDefScalar ρ ∧
      ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
        ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j₁ j₂ : ℕ⦄, (t₁, j₁) ∈ E_dom → (t₂, j₂) ∈ E_dom →
          t₁ ≤ t₂ → j₁ ≤ j₂ → t₁ + (j₁ : ℝ) + Δ ≤ t₂ + (j₂ : ℝ) →
          t₂ + (j₂ : ℝ) ≤ t₁ + (j₁ : ℝ) + Δ + 1 →
          V (φ (t₂, j₂)) ≤ V (φ (t₁, j₁)) - ρ (Metric.infDist (φ (t₁, j₁)) A)) :
    H.IsCaratheodoryUGpAS A := by
  classical
  have hanti : ∀ ⦃E_dom : Set (ℝ × ℕ)⦄ ⦃φ : ℝ × ℕ → E⦄, H.IsCaratheodorySolution E_dom φ →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃j₁ j₂ : ℕ⦄, (t₁, j₁) ∈ E_dom → (t₂, j₂) ∈ E_dom →
        t₁ ≤ t₂ → j₁ ≤ j₂ → V (φ (t₂, j₂)) ≤ V (φ (t₁, j₁)) :=
    fun _ φ hsol _ _ _ _ ht₁ ht₂ ht hj ↦
      Dynamics.IsHybridTimeDomain.antitone_along hsol.isHybridTimeDomain
        (f := fun p ↦ V (φ p))
        (fun j a b hab ha hb ↦ hflow_mono hsol hab ha hb)
        (fun t j ht₁' ht₂' ↦ hjump_mono hsol ht₁' ht₂') ht₁ ht₂ ht hj
  refine ⟨⟨fun r ↦ invClassKInf α₁ hα₁ (α₂ r), ⟨⟨?_, ?_, ?_⟩, ?_⟩,
      fun E_dom φ hsol t j hp ↦ ?_⟩, ?_⟩
  · exact (isClassKInf_invClassKInf hα₁).isClassK.continuousOn.comp
      hα₂.isClassK.continuousOn fun _ hx ↦ hα₂.isClassK.nonneg hx
  · simp [hα₂.isClassK.map_zero, invClassKInf_zero]
  · intro a ha b hb hab
    exact (invClassKInf_strictMonoOn hα₁) (hα₂.isClassK.nonneg ha) (hα₂.isClassK.nonneg hb)
      (hα₂.isClassK.strictMonoOn ha hb hab)
  · exact (isClassKInf_invClassKInf hα₁).tendsto_atTop.comp hα₂.tendsto_atTop
  · have h0 : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
    have hV : V (φ (t, j)) ≤ V (φ (0, 0)) :=
      hanti hsol h0 hp (hsol.isHybridTimeDomain.nonneg_of_mem hp) (Nat.zero_le j)
    exact le_invClassKInf_of_le hα₁ Metric.infDist_nonneg
      (hα₂.isClassK.nonneg Metric.infDist_nonneg)
      ((hsand (φ (t, j))).1.trans (hV.trans (hsand (φ (0, 0))).2))
  · obtain ⟨Δ, hΔ, ρ, hρ, hwin⟩ := hwindow
    intro δ hδ r hr
    let δ₀ : ℝ := min δ r
    have hδ₀ : 0 < δ₀ := lt_min hδ hr
    have hV_top : 0 ≤ α₂ r := hα₂.isClassK.nonneg hr.le
    let c₀ : ℝ := α₁ δ₀
    have hc₀_pos : 0 < c₀ := hα₁.isClassK.pos hδ₀
    have hlo : 0 < invClassKInf α₂ hα₂ c₀ := by
      rw [← invClassKInf_zero hα₂]; exact invClassKInf_strictMonoOn hα₂ le_rfl hc₀_pos.le hc₀_pos
    have hband : ∃ η > (0 : ℝ), ∀ d ∈ Set.Icc (invClassKInf α₂ hα₂ c₀)
        (invClassKInf α₁ hα₁ (α₂ r)), η ≤ ρ d := by
      rcases lt_or_ge (invClassKInf α₁ hα₁ (α₂ r)) (invClassKInf α₂ hα₂ c₀) with hra | har
      · exact ⟨1, zero_lt_one, fun _ hd ↦ False.elim (by linarith [hd.1, hd.2])⟩
      · obtain ⟨dmin, hdmin, hmin⟩ := isCompact_Icc.exists_isMinOn
          ⟨invClassKInf α₂ hα₂ c₀, le_rfl, har⟩ (hρ.1.mono fun _ hx ↦ hlo.le.trans hx.1)
        exact ⟨ρ dmin, hρ.2.2 dmin (hlo.trans_le hdmin.1), fun d hd ↦ hmin hd⟩
    obtain ⟨η, hη_pos, hη_le⟩ := hband
    obtain ⟨N, hN⟩ := exists_nat_gt (α₂ r / η)
    refine ⟨((N + 1 : ℕ) : ℝ) * (Δ + 1), by positivity, fun E_dom φ hsol h0_le t j hp hT ↦ ?_⟩
    have h0 : (0, 0) ∈ E_dom := hsol.isHybridTimeDomain.zero_mem_of_nonempty ⟨(t, j), hp⟩
    by_contra hnot
    have hV_end : c₀ ≤ V (φ (t, j)) :=
      (hα₁.isClassK.monotoneOn hδ₀.le Metric.infDist_nonneg
        ((min_le_left _ _).trans_lt (lt_of_not_ge hnot)).le).trans (hsand (φ (t, j))).1
    have hstep_chain : ∀ n : ℕ, (n : ℝ) * (Δ + 1) ≤ t + (j : ℝ) →
        ∃ (tₙ : ℝ) (jₙ : ℕ), (tₙ, jₙ) ∈ E_dom ∧ tₙ ≤ t ∧ jₙ ≤ j ∧
          (n : ℝ) * Δ ≤ tₙ + (jₙ : ℝ) ∧ tₙ + (jₙ : ℝ) ≤ (n : ℝ) * (Δ + 1) ∧
          V (φ (tₙ, jₙ)) ≤ V (φ (0, 0)) - (n : ℝ) * η := by
      intro n; induction n with
      | zero =>
        intro _; exact ⟨0, 0, h0, hsol.isHybridTimeDomain.nonneg_of_mem hp, Nat.zero_le j,
          by simp, by simp, by simp⟩
      | succ n ih =>
        intro hn_le
        obtain ⟨tₙ, jₙ, htₙ, htₙt, hjₙj, _, htₙ_hi, hVₙ⟩ := ih
          ((mul_le_mul_of_nonneg_right (by norm_cast; omega) (by linarith)).trans hn_le)
        have hspan : tₙ + (jₙ : ℝ) + Δ ≤ t + (j : ℝ) := by push_cast at hn_le; linarith
        obtain ⟨s, k, hsk, htₙs, hst, hjₙk, hkj, hsk_lo, hsk_hi⟩ :=
          Dynamics.IsHybridTimeDomain.exists_step_le_add hsol.isHybridTimeDomain
            htₙ hp htₙt hjₙj hΔ hspan
        have ha_le : invClassKInf α₂ hα₂ c₀ ≤ Metric.infDist (φ (tₙ, jₙ)) A := by
          have hle : c₀ ≤ α₂ (Metric.infDist (φ (tₙ, jₙ)) A) :=
            ((hV_end.trans (hanti hsol hsk hp hst hkj)).trans
              (hanti hsol htₙ hsk htₙs hjₙk)).trans (hsand (φ (tₙ, jₙ))).2
          simpa [invClassKInf_apply hα₂ Metric.infDist_nonneg] using
            (invClassKInf_strictMonoOn hα₂).monotoneOn hc₀_pos.le
              (hα₂.isClassK.nonneg Metric.infDist_nonneg) hle
        have hd_le_R : Metric.infDist (φ (tₙ, jₙ)) A ≤ invClassKInf α₁ hα₁ (α₂ r) :=
          le_invClassKInf_of_le hα₁ Metric.infDist_nonneg hV_top ((hsand (φ (tₙ, jₙ))).1.trans
            ((hanti hsol h0 htₙ (hsol.isHybridTimeDomain.nonneg_of_mem htₙ) (Nat.zero_le jₙ)).trans
              ((hsand (φ (0, 0))).2.trans
                (hα₂.isClassK.monotoneOn Metric.infDist_nonneg hr.le h0_le))))
        have hdec := hwin hsol htₙ hsk htₙs hjₙk hsk_lo hsk_hi
        have hη_n : η ≤ ρ (Metric.infDist (φ (tₙ, jₙ)) A) := hη_le _ ⟨ha_le, hd_le_R⟩
        exact ⟨s, k, hsk, hst, hkj, by push_cast; linarith, by push_cast; linarith,
          by push_cast; linarith⟩
    obtain ⟨tN, jN, _, _, _, _, _, hVN⟩ := hstep_chain (N + 1) hT
    have hV0_le : V (φ (0, 0)) ≤ α₂ r :=
      (hsand (φ (0, 0))).2.trans (hα₂.isClassK.monotoneOn Metric.infDist_nonneg hr.le h0_le)
    have hVN_nn : 0 ≤ V (φ (tN, jN)) :=
      (hα₁.isClassK.nonneg Metric.infDist_nonneg).trans (hsand (φ (tN, jN))).1
    have hN_mul : α₂ r < ((N + 1 : ℕ) : ℝ) * η := by
      have h2 : α₂ r < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN
      push_cast; nlinarith [hη_pos]
    linarith

end Caratheodory

/-! ### Classical-to-Carathéodory bridges, zero enlargement, and state-dependent enlargements -/

section ClassicalBridgesAndStateEnlarge

variable {E : Type*} [NormedAddCommGroup E]

/-- On any compact set `K`, a set-valued map `M` that is locally bounded on a closed domain `D`
is uniformly bounded in norm on `K ∩ D`. -/
lemma exists_bound_on_compact_of_isLocallyBoundedOn {M : E → Set E} {D K : Set E}
    (hM : IsLocallyBoundedSetValuedOn M D) (hD : IsClosed D) (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ K ∩ D, ∀ v ∈ M z, ‖v‖ ≤ C := by
  have hall := (isLocallyBoundedSetValuedOn_iff_forall_of_isClosed hD).mp hM
  choose U hU_nhds C hC using fun x : E ↦ isLocallyBoundedSetValuedWithinAt_iff_norm.mp (hall x)
  choose r hr_pos hr_sub using fun x : E ↦ Metric.mem_nhds_iff.mp (hU_nhds x)
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun x : E ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  refine ⟨((Finset.sup s (fun x ↦ Real.toNNReal (C x)) : ℝ≥0) : ℝ), NNReal.coe_nonneg _,
    fun z hz v hv ↦ ?_⟩
  obtain ⟨x, hx_mem, hzx⟩ := Set.mem_iUnion₂.mp (hs_cov hz.1)
  have hv_le : ‖v‖ ≤ C x := hC x z ⟨hr_sub x hzx, hz.2⟩ v hv
  have hCx : C x ≤ (Real.toNNReal (C x) : ℝ) := le_max_left (C x) 0
  exact hv_le.trans (hCx.trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun y ↦ Real.toNNReal (C y)) hx_mem)))

variable [NormedSpace ℝ E]

/-- On a finite-dimensional real normed space, every classical solution of `H` is a Carathéodory
solution whenever `H.flowMap` is locally bounded on a closed `H.flowSet`. -/
theorem IsSolution.isCaratheodorySolution [FiniteDimensional ℝ E] {H : HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} (hsol : H.IsSolution E_dom φ)
    (hC_cl : IsClosed H.flowSet) (hF_bdd : IsLocallyBoundedSetValuedOn H.flowMap H.flowSet) :
    H.IsCaratheodorySolution E_dom φ := by
  refine ⟨hsol.isHybridArc, fun j _ ↦ ⟨fun a b hab hsub ↦ ?_,
    fun t ht ↦ hsol.mem_flowSet ht, ?_⟩, fun t j htj htj1 ↦ hsol.2.2 htj htj1⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun t ht ↦ by
        have ht_eq : t = a := le_antisymm ht.2 ht.1; simp [ht_eq]⟩
    · have hcont : ContinuousOn (fun s ↦ φ (s, j)) (Set.Icc a b) :=
        hsol.isHybridArc.continuousOn_Icc hsub
      obtain ⟨M, hM0, hM⟩ := exists_bound_on_compact_of_isLocallyBoundedOn hF_bdd hC_cl
        (isCompact_Icc.image_of_continuousOn hcont)
      have hIoo_int : Set.Ioo a b ⊆ interior (hybridTimeSlice E_dom j) :=
        (interior_Icc (a := a) (b := b)) ▸ interior_mono hsub
      have hIoo_dist : ∀ u v : ℝ, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b →
          dist (φ (u, j)) (φ (v, j)) ≤ M * dist u v := by
        intro u v hu hv
        wlog huv : u ≤ v generalizing u v
        · rw [dist_comm, dist_comm u v]; exact this v u hv hu (le_of_not_ge huv)
        have hd : ∀ t ∈ Set.Icc u v,
            ∃ w, HasDerivAt (fun s ↦ φ (s, j)) w t ∧ ‖w‖ ≤ M := by
          intro t ht
          have ht_int : t ∈ interior (hybridTimeSlice E_dom j) :=
            hIoo_int ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
          obtain ⟨w, hwF, hdw⟩ := hsol.exists_hasDerivAt ht_int
          exact ⟨w, hdw, hM (φ (t, j))
            ⟨⟨t, ⟨hu.1.le.trans ht.1, ht.2.trans hv.2.le⟩, rfl⟩,
              hsol.mem_flowSet ht_int⟩ w hwF⟩
        choose w hw_deriv hw_norm using hd
        have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ φ (s, j))
          (f' := fun t ↦ if h : t ∈ Set.Icc u v then w t h else 0) (C := M)
          (s := Set.Icc u v)
          (fun t ht ↦ by simpa [ht] using (hw_deriv t ht).hasDerivWithinAt)
          (fun t ht ↦ by simpa [ht] using hw_norm t ht)
          (convex_Icc u v) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
        simpa [dist_eq_norm, Real.dist_eq, norm_sub_rev] using hbound
      let Mnn : ℝ≥0 := ⟨M, hM0⟩
      have hlip_Ioo : LipschitzOnWith Mnn (fun s ↦ φ (s, j)) (Set.Ioo a b) :=
        lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ hIoo_dist u v hu hv
      have hlip : LipschitzOnWith Mnn (fun s ↦ φ (s, j)) (Set.Icc a b) := by
        rw [← closure_Ioo hlt.ne]
        exact hlip_Ioo.closure (by rwa [closure_Ioo hlt.ne])
      obtain ⟨v, hv_int, hv_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hlt.le hlip
      exact ⟨v, hv_int, hv_rep⟩
  · refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (Eventually.of_forall fun t ht ↦ ?_)
    obtain ⟨v, hvF, hdv⟩ := hsol.exists_hasDerivAt ht
    rwa [hdv.deriv]

/-- On a finite-dimensional real normed space, every classical solution of `H.enlarge ρ`
(`0 ≤ ρ`) is a Carathéodory solution whenever `H.flowMap` is locally bounded on closed
`H.flowSet`. -/
theorem IsSolution.isCaratheodorySolution_enlarge [FiniteDimensional ℝ E] {H : HybridInclusion E}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsol : (H.enlarge ρ).IsSolution E_dom φ)
    (hC_cl : IsClosed H.flowSet) (hF_bdd : IsLocallyBoundedSetValuedOn H.flowMap H.flowSet) :
    (H.enlarge ρ).IsCaratheodorySolution E_dom φ := by
  refine hsol.isCaratheodorySolution ?_ ?_
  · rw [enlarge_flowSet_eq_cthickening hC_cl hρ]; exact Metric.isClosed_cthickening
  · intro x _
    obtain ⟨M, _, hM⟩ := exists_bound_on_compact_of_isLocallyBoundedOn hF_bdd hC_cl
      (isCompact_closedBall x (ρ + 1))
    refine isLocallyBoundedSetValuedWithinAt_iff_norm.mpr ⟨Metric.ball x 1,
      Metric.ball_mem_nhds x zero_lt_one, M + ρ, fun z hz v hv ↦ ?_⟩
    rcases hv with ⟨u, hu_cl, w, hw_ball, rfl⟩
    have hu_norm : ‖u‖ ≤ M := by
      have hsub : ⋃ y ∈ H.flowSet ∩ Metric.closedBall z ρ, H.flowMap y ⊆
          Metric.closedBall (0 : E) M := by
        intro q hq
        obtain ⟨y, ⟨hyC, hyz⟩, hqy⟩ := Set.mem_iUnion₂.mp hq
        have hyx : y ∈ Metric.closedBall x (ρ + 1) := by
          rw [Metric.mem_closedBall] at hyz ⊢
          have hzx : dist z x < 1 := hz.1
          linarith [dist_triangle y z x]
        simpa [Metric.mem_closedBall, dist_zero_right] using hM y ⟨hyx, hyC⟩ q hqy
      have hcl_sub : closure (convexHull ℝ
          (⋃ y ∈ H.flowSet ∩ Metric.closedBall z ρ, H.flowMap y)) ⊆
          Metric.closedBall (0 : E) M :=
        closure_minimal ((convex_closedBall (0 : E) M).convexHull_subset_iff.mpr hsub)
          Metric.isClosed_closedBall
      simpa [Metric.mem_closedBall, dist_zero_right] using hcl_sub hu_cl
    have hw_norm : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
    exact (norm_add_le u w).trans (add_le_add hu_norm hw_norm)

/-- For a deterministic hybrid system `ofDeterministic C f D g` with closed `C` and continuous `f`
on `C` over a finite-dimensional real normed space, Carathéodory solutions coincide with classical
solutions. -/
theorem isCaratheodorySolution_ofDeterministic_iff [FiniteDimensional ℝ E] {C D : Set E}
    {f g : E → E} (hC : IsClosed C) (hf : ContinuousOn f C) {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} :
    (ofDeterministic C f D g).IsCaratheodorySolution E_dom φ ↔
      (ofDeterministic C f D g).IsSolution E_dom φ := by
  refine ⟨fun hcar ↦ ?_, fun hsol ↦ hsol.isCaratheodorySolution hC
    (isLocallyBoundedSetValuedOn_singleton hf)⟩
  refine isSolution_ofDeterministic_iff.mpr ⟨hcar.isHybridArc, fun j hj t ht ↦ ?_,
    fun t j htj htj1 ↦ by simpa using hcar.2.2 htj htj1⟩
  refine ⟨hcar.mem_flowSet ht, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  set a := t - ε / 2; set b := t + ε / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hIcc_int : Set.Icc a b ⊆ interior (hybridTimeSlice E_dom j) := fun s hs ↦
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [a, b] at hs; constructor <;> linarith [hs.1, hs.2])) hball)
  obtain ⟨v, hv_int, hv_rep⟩ := hcar.isAbsolutelyContinuousOn hab
    (hIcc_int.trans interior_subset)
  have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv_int hv_rep
  have hae_f := ae_restrict_of_ae_restrict_of_subset hIcc_int (hcar.ae_deriv_mem_flowMap hj)
  have hae_eq : ∀ᵐ s ∂volume.restrict (Set.Icc a b), v s = f (φ (s, j)) := by
    filter_upwards [hae_d, hae_f] with s hds hfs
    have hfs' : deriv (fun u ↦ φ (u, j)) s = f (φ (s, j)) := by simpa using hfs
    rw [← hds.deriv]; exact hfs'
  have hf_cont : ContinuousOn (fun s ↦ f (φ (s, j))) (Set.Icc a b) :=
    hf.comp (hcar.isHybridArc.continuousOn_Icc (hIcc_int.trans interior_subset))
      fun s hs ↦ hcar.mem_flowSet (hIcc_int hs)
  have hrep_f : ∀ s ∈ Set.Icc a b, φ (s, j) = φ (a, j) + ∫ u in a..s, f (φ (u, j)) := by
    intro s hs; have hrep := hv_rep s hs; dsimp only at hrep; rw [hrep]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hae_eq
    filter_upwards [hae_eq] with u hu hu_mem
    refine hu ?_; rw [Set.uIoc_of_le hs.1] at hu_mem; exact ⟨hu_mem.1.le, hu_mem.2.trans hs.2⟩
  have hmem_t : t ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hftc : HasDerivAt (fun s ↦ ∫ u in a..s, f (φ (u, j))) (f (φ (t, j))) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.intervalIntegrable_of_Icc hab).mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le hab]; exact Set.Ioo_subset_Icc_self hmem_t)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hf_cont.mono Set.Ioo_subset_Icc_self) t hmem_t)
      (hf_cont.continuousAt (Icc_mem_nhds hmem_t.1 hmem_t.2))
  exact (hftc.const_add (φ (a, j))).congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioo_mem_nhds hmem_t.1 hmem_t.2)
      fun s hs ↦ hrep_f s (Set.Ioo_subset_Icc_self hs))

/-- For a continuous deterministic hybrid system on a finite-dimensional real normed space,
Carathéodory UGpAS is equivalent to classical `IsUGpAS`. -/
theorem isCaratheodoryUGpAS_ofDeterministic_iff [FiniteDimensional ℝ E] {C D : Set E}
    {f g : E → E} (hC : IsClosed C) (hf : ContinuousOn f C) {A : Set E} :
    (ofDeterministic C f D g).IsCaratheodoryUGpAS A ↔ (ofDeterministic C f D g).IsUGpAS A := by
  simp only [isCaratheodoryUGpAS_iff, isUGpAS_iff, isUniformlyGloballyStable_iff,
    isUniformlyGloballyPreAttractive_iff, isCaratheodorySolution_ofDeterministic_iff hC hf]

/-- For a continuous deterministic hybrid system on a finite-dimensional real normed space,
`caratheodoryBasinOfPreAttraction` coincides with `basinOfPreAttraction`. -/
theorem caratheodoryBasinOfPreAttraction_ofDeterministic_eq [FiniteDimensional ℝ E] {C D : Set E}
    {f g : E → E} (hC : IsClosed C) (hf : ContinuousOn f C) (A : Set E) :
    (ofDeterministic C f D g).caratheodoryBasinOfPreAttraction A =
      (ofDeterministic C f D g).basinOfPreAttraction A := by
  ext ζ
  simp only [mem_caratheodoryBasinOfPreAttraction_iff, mem_basinOfPreAttraction_iff,
    isCaratheodorySolution_ofDeterministic_iff hC hf]

/-- Under `SatisfiesBasicConditions`, the zero-radius enlargement `H.enlarge 0` has the same
flow set, jump set, flow map on `H.flowSet`, and jump map on `H.jumpSet` as `H`. -/
theorem enlarge_zero_sets_and_maps {H : HybridInclusion E} (hH : H.SatisfiesBasicConditions) :
    (H.enlarge 0).flowSet = H.flowSet ∧ (H.enlarge 0).jumpSet = H.jumpSet ∧
      (∀ x ∈ H.flowSet, (H.enlarge 0).flowMap x = H.flowMap x) ∧
      (∀ x ∈ H.jumpSet, (H.enlarge 0).jumpMap x = H.jumpMap x) := by
  refine ⟨Subset.antisymm (fun x ⟨y, hy, hd⟩ ↦ by rwa [dist_le_zero.mp hd])
      (H.subset_enlarge_flowSet le_rfl),
    Subset.antisymm (fun x ⟨y, hy, hd⟩ ↦ by rwa [dist_le_zero.mp hd])
      (H.subset_enlarge_jumpSet le_rfl),
    fun x hx ↦ Subset.antisymm ?_ (H.subset_enlarge_flowMap le_rfl hx),
    fun x hx ↦ Subset.antisymm ?_ (H.subset_enlarge_jumpMap le_rfl hx)⟩
  · rintro v ⟨u, hu_cl, w, hw_z, rfl⟩
    have hw0 : w = 0 := by simpa using hw_z
    subst hw0; change u + 0 ∈ H.flowMap x; rw [add_zero]
    have hsub : ⋃ y ∈ H.flowSet ∩ Metric.closedBall x 0, H.flowMap y ⊆ H.flowMap x := by
      intro q hq; obtain ⟨y, ⟨_, hyx⟩, hqy⟩ := Set.mem_iUnion₂.mp hq
      rwa [dist_le_zero.mp (Metric.mem_closedBall.mp hyx)] at hqy
    exact closure_minimal ((hH.flowMap_convex hx).convexHull_subset_iff.mpr hsub)
      ((hH.isOuterSemicontinuousOn_flowMap x hx).isClosed_apply hx) hu_cl
  · rintro v ⟨y, _, hdy, w, hw, hdw⟩
    rw [dist_le_zero.mp hdw, ← dist_le_zero.mp hdy]; exact hw

/-- Under `SatisfiesBasicConditions`, Carathéodory solutions of `H.enlarge 0` coincide with
Carathéodory solutions of `H`. -/
theorem isCaratheodorySolution_enlarge_zero_iff {H : HybridInclusion E}
    (hH : H.SatisfiesBasicConditions) {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E} :
    (H.enlarge 0).IsCaratheodorySolution E_dom φ ↔ H.IsCaratheodorySolution E_dom φ := by
  obtain ⟨hC, hD, hF, hG⟩ := enlarge_zero_sets_and_maps hH
  refine ⟨fun hsol ↦ ⟨hsol.isHybridArc, fun j hj ↦ ⟨(hsol.2.1 j hj).1,
    fun t ht ↦ hC ▸ hsol.mem_flowSet ht, ?_⟩, fun t j htj htj1 ↦ ?_⟩,
    fun hsol ↦ hsol.enlarge le_rfl⟩
  · filter_upwards [hsol.ae_deriv_mem_flowMap hj,
      ae_restrict_mem isOpen_interior.measurableSet] with t ht ht_int
    have hx : φ (t, j) ∈ H.flowSet := hC ▸ hsol.mem_flowSet ht_int
    rwa [← hF _ hx]
  · have hx : φ (t, j) ∈ H.jumpSet := hD ▸ hsol.mem_jumpSet htj htj1
    exact ⟨hx, hG _ hx ▸ hsol.mem_jumpMap htj htj1⟩

/-- State-dependent enlargement $\mathcal{H}_\rho$ with radius function `ρ : E → ℝ`. -/
def enlargeState (H : HybridInclusion E) (ρ : E → ℝ) : HybridInclusion E where
  flowSet := {x : E | ∃ y ∈ H.flowSet, dist x y ≤ ρ x}
  flowMap := fun x ↦
    closure (convexHull ℝ (⋃ y ∈ H.flowSet ∩ Metric.closedBall x (ρ x), H.flowMap y)) +
      Metric.closedBall (0 : E) (ρ x)
  jumpSet := {x : E | ∃ y ∈ H.jumpSet, dist x y ≤ ρ x}
  jumpMap := fun x ↦
    {v : E | ∃ y ∈ H.jumpSet, dist y x ≤ ρ x ∧ ∃ w ∈ H.jumpMap y, dist v w ≤ ρ x}

lemma enlargeState_def (H : HybridInclusion E) (ρ : E → ℝ) :
    H.enlargeState ρ =
      HybridInclusion.mk {x : E | ∃ y ∈ H.flowSet, dist x y ≤ ρ x}
        (fun x ↦ closure (convexHull ℝ
          (⋃ y ∈ H.flowSet ∩ Metric.closedBall x (ρ x), H.flowMap y)) +
          Metric.closedBall (0 : E) (ρ x))
        {x : E | ∃ y ∈ H.jumpSet, dist x y ≤ ρ x}
        (fun x ↦ {v : E | ∃ y ∈ H.jumpSet, dist y x ≤ ρ x ∧
          ∃ w ∈ H.jumpMap y, dist v w ≤ ρ x}) := rfl

@[simp, grind =] lemma enlargeState_flowSet (H : HybridInclusion E) (ρ : E → ℝ) :
    (H.enlargeState ρ).flowSet = {x : E | ∃ y ∈ H.flowSet, dist x y ≤ ρ x} := rfl

@[simp, grind =] lemma enlargeState_flowMap (H : HybridInclusion E) (ρ : E → ℝ) (x : E) :
    (H.enlargeState ρ).flowMap x =
      closure (convexHull ℝ (⋃ y ∈ H.flowSet ∩ Metric.closedBall x (ρ x), H.flowMap y)) +
        Metric.closedBall (0 : E) (ρ x) := rfl

@[simp, grind =] lemma enlargeState_jumpSet (H : HybridInclusion E) (ρ : E → ℝ) :
    (H.enlargeState ρ).jumpSet = {x : E | ∃ y ∈ H.jumpSet, dist x y ≤ ρ x} := rfl

@[simp, grind =] lemma enlargeState_jumpMap (H : HybridInclusion E) (ρ : E → ℝ) (x : E) :
    (H.enlargeState ρ).jumpMap x =
      {v : E | ∃ y ∈ H.jumpSet, dist y x ≤ ρ x ∧ ∃ w ∈ H.jumpMap y, dist v w ≤ ρ x} := rfl

@[simp] lemma enlargeState_const (H : HybridInclusion E) (δ : ℝ) :
    H.enlargeState (fun _ ↦ δ) = H.enlarge δ := rfl

/-- Any Carathéodory solution `(E_dom, φ)` of `H.enlargeState ρ` on which `ρ (φ p) ≤ δ` for
all `p ∈ E_dom` is a Carathéodory solution of `H.enlarge δ`. -/
theorem IsCaratheodorySolution.enlarge_of_enlargeState {H : HybridInclusion E} {ρ : E → ℝ}
    {δ : ℝ} {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : (H.enlargeState ρ).IsCaratheodorySolution E_dom φ)
    (hbound : ∀ p ∈ E_dom, ρ (φ p) ≤ δ) :
    (H.enlarge δ).IsCaratheodorySolution E_dom φ := by
  refine ⟨hsol.isHybridArc, fun j hj ↦ ⟨(hsol.2.1 j hj).1, fun t ht ↦ ?_, ?_⟩,
    fun t j htj htj1 ↦ ?_⟩
  · obtain ⟨y, hy, hd⟩ := hsol.mem_flowSet ht
    exact ⟨y, hy, hd.trans (hbound (t, j) (mem_hybridTimeSlice_iff.mp (interior_subset ht)))⟩
  · filter_upwards [hsol.ae_deriv_mem_flowMap hj,
      ae_restrict_mem isOpen_interior.measurableSet] with t ht ht_int
    exact H.enlarge_flowMap_mono
      (hbound (t, j) (mem_hybridTimeSlice_iff.mp (interior_subset ht_int))) (φ (t, j)) ht
  · have hle : ρ (φ (t, j)) ≤ δ := hbound (t, j) htj
    obtain ⟨y, hy, hd⟩ := hsol.mem_jumpSet htj htj1
    exact ⟨⟨y, hy, hd.trans hle⟩,
      H.enlarge_jumpMap_mono hle (φ (t, j)) (hsol.mem_jumpMap htj htj1)⟩

/-- Classical counterpart of `IsCaratheodorySolution.enlarge_of_enlargeState`. -/
theorem IsSolution.enlarge_of_enlargeState {H : HybridInclusion E} {ρ : E → ℝ} {δ : ℝ}
    {E_dom : Set (ℝ × ℕ)} {φ : ℝ × ℕ → E}
    (hsol : (H.enlargeState ρ).IsSolution E_dom φ)
    (hbound : ∀ p ∈ E_dom, ρ (φ p) ≤ δ) :
    (H.enlarge δ).IsSolution E_dom φ := by
  refine ⟨hsol.isHybridArc, fun j _ t ht ↦ ?_, fun t j htj htj1 ↦ ?_⟩
  · have hle : ρ (φ (t, j)) ≤ δ :=
      hbound (t, j) (mem_hybridTimeSlice_iff.mp (interior_subset ht))
    obtain ⟨y, hy, hd⟩ := hsol.mem_flowSet ht
    obtain ⟨v, hv, hdv⟩ := hsol.exists_hasDerivAt ht
    exact ⟨⟨y, hy, hd.trans hle⟩, v, H.enlarge_flowMap_mono hle _ hv, hdv⟩
  · have hle : ρ (φ (t, j)) ≤ δ := hbound (t, j) htj
    obtain ⟨y, hy, hd⟩ := hsol.mem_jumpSet htj htj1
    exact ⟨⟨y, hy, hd.trans hle⟩, H.enlarge_jumpMap_mono hle _ (hsol.mem_jumpMap htj htj1)⟩

end ClassicalBridgesAndStateEnlarge

/-! ### Non-vacuity and non-tautology witnesses on `ℝ` -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses on `ℝ` for `IsCaratheodorySolution` and
`IsCompleteCaratheodorySolution`: the damped exponential trajectory `φ(t, 0) = e^{-t}` is a
complete Carathéodory solution of `ẋ = -x`, whereas `ψ(t, 0) = e^t` is not even a Carathéodory
solution. -/
theorem exists_caratheodorySolution_witnesses :
    ∃ (H : HybridInclusion ℝ) (E_dom : Set (ℝ × ℕ)) (φ ψ : ℝ × ℕ → ℝ),
      H.IsCompleteCaratheodorySolution E_dom φ ∧
      ¬ H.IsCaratheodorySolution E_dom ψ := by
  let H : HybridInclusion ℝ := ofDeterministic Set.univ (fun x ↦ -x) ∅ id
  let φ : ℝ × ℕ → ℝ := pureFlowArc (fun t ↦ Real.exp (-t))
  let ψ : ℝ × ℕ → ℝ := pureFlowArc Real.exp
  refine ⟨H, pureFlowTimeDomain, φ, ψ, ⟨?_, isCompleteHybridTimeDomain_pureFlowTimeDomain⟩, ?_⟩
  · rw [isCaratheodorySolution_ofDeterministic_iff isClosed_univ continuous_neg.continuousOn]
    refine isSolution_ofDeterministic_iff.mpr
      ⟨isHybridArc_pureFlowArc (Real.continuous_exp.comp continuous_neg).continuousOn,
      fun j hj t ht ↦ ⟨Set.mem_univ _, ?_⟩,
      fun t j htj htj1 ↦ False.elim (by
        have h1 := (mem_pureFlowTimeDomain_iff.mp htj1).2; omega)⟩
    have hj0 : j = 0 := by
      by_contra hne; simp [hybridTimeSlice_pureFlowTimeDomain, hne] at hj
    subst hj0
    simpa [φ] using (hasDerivAt_neg t).exp
  · rw [isCaratheodorySolution_ofDeterministic_iff isClosed_univ continuous_neg.continuousOn,
      isSolution_ofDeterministic_iff]
    intro hsol
    have h1_int : (1 : ℝ) ∈ interior (hybridTimeSlice pureFlowTimeDomain 0) := by
      rw [hybridTimeSlice_pureFlowTimeDomain]; simp only [↓reduceIte, interior_Ici]
      exact zero_lt_one
    have h1_nt : (hybridTimeSlice pureFlowTimeDomain 0).Nontrivial :=
      ⟨0, by simp [hybridTimeSlice_pureFlowTimeDomain],
        1, by simp [hybridTimeSlice_pureFlowTimeDomain], zero_ne_one⟩
    have hd := (hsol.2.1 0 h1_nt 1 h1_int).2
    have hexp : HasDerivAt (fun s ↦ ψ (s, 0)) (Real.exp 1) 1 := by
      simpa [ψ] using Real.hasDerivAt_exp 1
    have heq : Real.exp 1 = -Real.exp 1 := hexp.unique hd
    linarith [Real.exp_pos 1]

/-- Positive and negative `[Nontrivial]` witnesses on `ℝ` for `IsCaratheodoryUGpAS` and
`IsCaratheodoryKLStableOn`: `{0}` is Carathéodory UGpAS and Carathéodory $\mathcal{KL}$-stable on
`Set.univ` for `ẋ = -x`, whereas `{0}` fails both properties for `ẋ = x`. -/
theorem exists_caratheodoryUGpAS_witnesses :
    ∃ (H₁ H₂ : HybridInclusion ℝ),
      H₁.IsCaratheodoryUGpAS {0} ∧ H₁.IsCaratheodoryKLStableOn (fun x ↦ |x|) Set.univ ∧
      ¬ H₂.IsCaratheodoryUGpAS {0} ∧ ¬ H₂.IsCaratheodoryKLStableOn (fun x ↦ |x|) Set.univ := by
  let H₁ : HybridInclusion ℝ := ofDeterministic Set.univ (fun x ↦ -x) ∅ id
  let H₂ : HybridInclusion ℝ := ofDeterministic Set.univ id ∅ id
  have hV : H₁.IsLyapunovUGpAS {0} (fun x : ℝ ↦ x ^ 2) := by
    have hsq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) :=
      ⟨⟨(continuous_pow 2).continuousOn, by simp, fun a ha b _ hab ↦
        pow_lt_pow_left₀ hab ha (by decide)⟩, tendsto_pow_atTop (by decide)⟩
    refine ⟨fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ 2 * r ^ 2, hsq, hsq,
      ⟨by fun_prop, by simp, fun r hr ↦ by positivity⟩,
      fun x ↦ by simp [Metric.infDist_singleton, sq_abs],
      fun E_dom φ hsol t₁ t₂ j h12 ht₁ ht₂ ↦ ?_, fun x _ hx _ ↦ hx.elim⟩
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hsub : Set.Icc t₁ t₂ ⊆ hybridTimeSlice E_dom j := fun s hs ↦
        hsol.isHybridTimeDomain.Icc_subset_hybridTimeSlice ht₁ ht₂ hs
      have hIoo : Set.Ioo t₁ t₂ ⊆ interior (hybridTimeSlice E_dom j) :=
        (interior_Icc (a := t₁) (b := t₂)) ▸ interior_mono hsub
      have hcont : ContinuousOn (fun s ↦ φ (s, j)) (Set.Icc t₁ t₂) :=
        hsol.isHybridArc.continuousOn_Icc hsub
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
        (f := fun s ↦ (φ (s, j)) ^ 2) (f' := fun s ↦ -2 * (φ (s, j)) ^ 2)
        ((continuous_pow 2).comp_continuousOn hcont)
        (fun s hs ↦ by
          have hd := (isSolution_ofDeterministic_iff.mp hsol).2.1 j
            ⟨t₁, ht₁, t₂, ht₂, hlt.ne⟩ s (hIoo hs)
          convert hd.2.pow 2 using 1; ring)
        (((continuous_pow 2).comp_continuousOn hcont).const_mul (-2)
          |>.intervalIntegrable_of_Icc hlt.le)
      have heq : (∫ t in t₁..t₂, -2 * (φ (t, j)) ^ 2) =
          -∫ t in t₁..t₂, 2 * (Metric.infDist (φ (t, j)) ({0} : Set ℝ)) ^ 2 := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [Metric.infDist_singleton, sq_abs]
      linarith
  have hug₁ : H₁.IsCaratheodoryUGpAS {0} :=
    (isCaratheodoryUGpAS_ofDeterministic_iff isClosed_univ continuous_neg.continuousOn).mpr
      (isUGpAS_of_lyapunov hV)
  have hkl₁ : H₁.IsCaratheodoryKLStableOn (fun x ↦ |x|) Set.univ := by
    obtain ⟨β, hβ_kl, _, hbd⟩ := hug₁.exists_continuousOn_isRelaxedClassKL
    refine ⟨β, hβ_kl, fun E_dom φ hsol h0 _ t j hp ↦ ⟨Set.mem_univ _, ?_⟩⟩
    simpa [Metric.infDist_singleton] using hbd hsol h0 hp
  have hexp_sol : H₂.IsCaratheodorySolution pureFlowTimeDomain (pureFlowArc Real.exp) := by
    rw [isCaratheodorySolution_ofDeterministic_iff isClosed_univ continuous_id.continuousOn]
    refine isSolution_ofDeterministic_iff.mpr
      ⟨isHybridArc_pureFlowArc Real.continuous_exp.continuousOn,
      fun j hj t _ ↦ ⟨Set.mem_univ _, ?_⟩,
      fun t j htj htj1 ↦ False.elim (by
        have h1 := (mem_pureFlowTimeDomain_iff.mp htj1).2; omega)⟩
    have hj0 : j = 0 := by
      by_contra hne; simp [hybridTimeSlice_pureFlowTimeDomain, hne] at hj
    subst hj0
    simpa using Real.hasDerivAt_exp t
  have hnot_ug₂ : ¬ H₂.IsCaratheodoryUGpAS {0} := by
    rintro ⟨_, hattr⟩
    obtain ⟨T, hT_pos, hT⟩ := hattr (1 / 2) (by norm_num) 1 zero_lt_one
    have hbd := hT hexp_sol
      (by simp [Metric.infDist_singleton])
      (t := T) (j := 0) (mem_pureFlowTimeDomain_iff.mpr ⟨hT_pos.le, rfl⟩) (by simp)
    simp only [pureFlowArc_apply, Metric.infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_pos (Real.exp_pos T)] at hbd
    linarith [Real.one_lt_exp_iff.mpr hT_pos]
  have hnot_kl₂ : ¬ H₂.IsCaratheodoryKLStableOn (fun x ↦ |x|) Set.univ := by
    rintro ⟨β, hβ, hbd⟩
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_atTop_right zero_le_one)
      (1 / 2) (by norm_num)
    set s : ℝ := max T 1
    have hs1 : 1 ≤ s := le_max_right _ _
    have h1 := (hbd hexp_sol (mem_pureFlowTimeDomain_iff.mpr ⟨le_rfl, rfl⟩) (Set.mem_univ _)
      (t := s) (j := 0) (mem_pureFlowTimeDomain_iff.mpr ⟨by linarith, rfl⟩)).2
    simp only [pureFlowArc_apply, Real.exp_zero, abs_one, abs_of_pos (Real.exp_pos s),
      Nat.cast_zero, add_zero] at h1
    have h2 := hT s (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg zero_le_one (by linarith))] at h2
    linarith [Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < s)]
  exact ⟨H₁, H₂, hug₁, hkl₁, hnot_ug₂, hnot_kl₂⟩

end Witnesses

end HybridInclusion

end Dynamics
