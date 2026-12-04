/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoHypo
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Global Small-Data `H^N` Decay and Uniform Tame `H^m` Bounds

This module combines the hypocoercive differential inequalities from `GuoHypo`, `GuoHypoCombine`,
`GuoPhaseEst`, and `GuoPhaseTame` with Gronwall/bootstrap arguments and truncated-`ν` monotone
convergence to establish:
1. Analytic ODE, bootstrap, and truncated-`ν` integration helpers (`Section 1`).
2. `exists_hypo_H_N_bounds`: uniform small-data `H^N` exponential decay and `ν`-dissipation
   integrability on `[0, T]`.
3. `exists_hypo_tame_bounds`: uniform-in-`(θ, T)` tame `H^m` energy and `ν`-dissipation bounds
   for any `m ≥ N` under small `H^N` initial data.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section AnalyticHelpers

lemma hasDerivWithinAt_Ioi_of_Icc {f : ℝ → ℝ} {D a b x : ℝ}
    (hf : HasDerivWithinAt f D (Set.Icc a b) x) (hx : x ∈ Set.Ico a b) :
    HasDerivWithinAt f D (Set.Ioi x) x :=
  hf.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Set.Iio b, isOpen_Iio, hx.2, fun _ hy ↦ ⟨hx.1.trans hy.2.le, hy.1.le⟩⟩)

lemma gronwall_exp_le_of_deriv_le {f : ℝ → ℝ} {a b K : ℝ} (_hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b,
      ∃ D, HasDerivWithinAt f D (Set.Icc a b) t ∧ D ≤ K * f t) :
    ∀ t ∈ Set.Icc a b, f t ≤ f a * Real.exp (K * (t - a)) := by
  classical
  let f' : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ico a b then (hderiv t ht).choose else 0
  have hbound : ∀ t ∈ Set.Ico a b, f' t ≤ K * f t + 0 := fun t ht ↦ by
    dsimp only [f']
    simp only [ht, ↓reduceDIte, add_zero]
    exact (hderiv t ht).choose_spec.2
  have hslope : ∀ x ∈ Set.Ico a b, ∀ r, f' x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (f z - f x) < r := by
    intro x hx r hr
    have hD : HasDerivWithinAt f (f' x) (Set.Icc a b) x := by
      dsimp only [f']
      simp only [hx, ↓reduceDIte]
      exact (hderiv x hx).choose_spec.1
    have htend : Tendsto (fun z ↦ (z - x)⁻¹ * (f z - f x)) (𝓝[>] x) (𝓝 (f' x)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_Ioi_of_Icc hD hx)
      rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] at h1
      exact h1.congr fun z ↦ by simp [slope_def_field, div_eq_inv_mul]
    exact (htend.eventually (gt_mem_nhds hr)).frequently
  intro t ht
  simpa only [gronwallBound_ε0] using
    le_gronwallBound_of_liminf_deriv_right_le hf hslope le_rfl hbound t ht

lemma prefix_bootstrap {u : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T) (hB : 0 < B)
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu0 : u 0 ≤ B / 2)
    (hboot : ∀ t ∈ Set.Icc 0 T, (∀ s ∈ Set.Icc 0 t, u s ≤ B) → u t ≤ B / 2) :
    ∀ t ∈ Set.Icc 0 T, u t ≤ B / 2 := by
  let S : Set (Set.Icc (0 : ℝ) T) := {t | ∀ s ∈ Set.Icc 0 t.1, u s ≤ B / 2}
  have hu_sub : Continuous (fun t : Set.Icc (0 : ℝ) T ↦ u t.1) := hu.domRestrict
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro t ht
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at ht
    obtain ⟨s, hs, hsu⟩ := ht
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · refine ⟨{y | B / 2 < u y.1}, fun y hy hys ↦
          not_le_of_gt hy (hys y.1 ⟨y.2.1, le_rfl⟩),
        isOpen_Ioi.preimage hu_sub, hsu⟩
    · refine ⟨{y : Set.Icc (0 : ℝ) T | s < y.1}, fun y hy hys ↦
          not_le_of_gt hsu (hys s ⟨hs.1, hy.le⟩),
        isOpen_Ioi.preimage continuous_subtype_val, hst⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    have hut : u t.1 < B := lt_of_le_of_lt (ht t.1 ⟨t.2.1, le_rfl⟩) (by linarith)
    have hmem_nhds : (fun y : Set.Icc (0 : ℝ) T ↦ u y.1) ⁻¹' Set.Iio B ∈ 𝓝 t :=
      (isOpen_Iio.preimage hu_sub).mem_nhds hut
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    refine ⟨Metric.ball t δ, fun y hy s hs ↦ hboot s ⟨hs.1, hs.2.trans y.2.2⟩ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    intro r hr
    by_cases hrt : r ≤ t.1
    · exact (ht r ⟨hr.1, hrt⟩).trans (by linarith)
    · have hdist :
          dist (⟨r, hr.1, hr.2.trans (hs.2.trans y.2.2)⟩ : Set.Icc (0 : ℝ) T) t < δ := by
        have hy' : |y.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge hrt))]
        exact lt_of_le_of_lt (sub_le_sub_right (hr.2.trans hs.2) t.1) ((le_abs_self _).trans_lt hy')
      exact (hball hdist).le
  have hS_ne : S.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩, fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    exact hu0⟩
  have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) T) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S = Set.univ := @IsClopen.eq_univ _ _ hpre S ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Icc (0 : ℝ) T) ∈ S := by rw [hS_univ]; trivial
  exact hmem t ⟨ht.1, le_rfl⟩

lemma exp_weighted_integral_bound {E φ : ℝ → ℝ} {T lam : ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_deriv : ∀ t ∈ Set.Icc 0 T, ∃ D, HasDerivWithinAt E D (Set.Icc 0 T) t ∧
      D ≤ -lam * E t + φ t)
    (hφ_int : IntegrableOn φ (Set.Icc 0 T) volume)
    (hφ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t) :
    ∀ t ∈ Set.Icc 0 T, E t ≤ Real.exp (-lam * t) * E 0 + ∫ s in (0 : ℝ)..T, φ s := by
  intro t ht
  obtain ⟨ht0, htT⟩ := ht
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [mul_zero, Real.exp_zero, one_mul]
    have hI : 0 ≤ ∫ s in (0 : ℝ)..T, φ s :=
      intervalIntegral.integral_nonneg hT fun s hs ↦ hφ_nn s hs
    linarith
  have hIcc_sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right htT
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * E s
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hE_cont.mono hIcc_sub)
  have hmaj_int : IntegrableOn (fun s ↦ Real.exp (lam * t) * φ s) (Set.Icc 0 t) volume :=
    (hφ_int.mono_set hIcc_sub).const_mul (Real.exp (lam * t))
  classical
  let g' : ℝ → ℝ := fun s ↦
    if hs : s ∈ Set.Ioo 0 t then
      Real.exp (lam * s) * (lam * E s + (hE_deriv s (hIcc_sub ⟨hs.1.le, hs.2.le⟩)).choose)
    else 0
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt g (g' s) (Set.Ioi s) s := by
    intro s hs
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨hs.1.le, hs.2.trans_le htT⟩
    have hs_Icc : s ∈ Set.Icc 0 T := hIcc_sub ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hDs, _⟩ := (hE_deriv s hs_Icc).choose_spec
    have hDs_Ioi := hasDerivWithinAt_Ioi_of_Icc hDs hs_Ico
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (lam * u))
        (lam * Real.exp (lam * s)) (Set.Ioi s) s := by
      have h1 := (((hasDerivAt_id s).const_mul lam).exp.hasDerivWithinAt (s := Set.Ioi s))
      simpa only [id, mul_one, mul_comm (Real.exp (lam * s)) lam] using h1
    have hmul := hexp.mul hDs_Ioi
    dsimp only [g']
    simp only [hs, ↓reduceDIte]
    refine hmul.congr_deriv ?_
    ring
  have hg_le : ∀ s ∈ Set.Ioo 0 t, g' s ≤ Real.exp (lam * t) * φ s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 T := hIcc_sub ⟨hs.1.le, hs.2.le⟩
    dsimp only [g']
    simp only [hs, ↓reduceDIte]
    have hD_le := (hE_deriv s hs_Icc).choose_spec.2
    have h1 : lam * E s + (hE_deriv s hs_Icc).choose ≤ φ s := by linarith
    have hexp_le : Real.exp (lam * s) ≤ Real.exp (lam * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le hlam)
    calc Real.exp (lam * s) * (lam * E s + (hE_deriv s hs_Icc).choose)
        ≤ Real.exp (lam * s) * φ s := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (lam * t) * φ s := mul_le_mul_of_nonneg_right hexp_le (hφ_nn s hs_Icc)
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    ht0 hg_cont hg_deriv hmaj_int hg_le
  have hsub : Real.exp (lam * t) * E t - E 0 ≤
      Real.exp (lam * t) * ∫ s in (0 : ℝ)..t, φ s := by
    simpa only [g, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_const_mul] using hftc
  have hint_le : ∫ s in (0 : ℝ)..t, φ s ≤ ∫ s in (0 : ℝ)..T, φ s :=
    intervalIntegral.integral_mono_interval le_rfl ht0 htT
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun s hs ↦ hφ_nn s ⟨hs.1.le, hs.2⟩))
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT |>.mpr hφ_int)
  have hexp_neg : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hsub hexp_neg.le
  have he1 : Real.exp (-lam * t) * (Real.exp (lam * t) * E t - E 0) =
      E t - Real.exp (-lam * t) * E 0 := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add]
    have h0 : -lam * t + lam * t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  have he2 : Real.exp (-lam * t) * (Real.exp (lam * t) * ∫ s in (0 : ℝ)..t, φ s) =
      ∫ s in (0 : ℝ)..t, φ s := by
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : -lam * t + lam * t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [he1, he2] at hmul
  linarith

/-- Velocity-ball truncated $\nu$-weighted $H^m$ squared norm over
$\mathbb{T}^d \times \{\|v\|\le n\}$. -/
noncomputable def truncPhaseNuNormSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (m n : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d m,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0) *
        (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2

lemma truncPhaseNuNormSq_nonneg {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (m n : ℕ) (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ truncPhaseNuNormSq d γ b m n H := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  refine Finset.sum_nonneg fun p _ ↦ integral_nonneg fun q ↦ ?_
  refine mul_nonneg ?_ (sq_nonneg _)
  split_ifs
  · exact (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd q.2).1
  · exact le_rfl

lemma truncPhaseNuNormSq_mono {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (m : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : HasPhaseNuNorm d γ b m H) :
    truncPhaseNuNormSq d γ b m n₁ H ≤ truncPhaseNuNormSq d γ b m n₂ H := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
      (volume.prod volume) := hH p hp
  have hbnd : ∀ k : ℕ, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (if ‖q.2‖ ≤ (k : ℝ) then guoCollisionFreq d γ b q.2 else 0) *
          (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume) := fun k ↦ by
    refine hint.mono' ?_ (.of_forall fun q ↦ ?_)
    · have hν_m : Measurable (guoCollisionFreq d γ b) :=
        (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
      have htrunc_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
          if ‖v‖ ≤ (k : ℝ) then guoCollisionFreq d γ b v else 0) :=
        Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
          hν_m measurable_const
      have hsq_m : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume) :=
        (hint.1.mul (hν_m.inv.comp measurable_snd).aestronglyMeasurable).congr
          (.of_forall fun q ↦ by
            have hpos : 0 < guoCollisionFreq d γ b q.2 :=
              lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd q.2).1
            dsimp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply]
            rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
      exact (htrunc_m.comp measurable_snd).aestronglyMeasurable.mul hsq_m
    · have htr_nn : 0 ≤ if ‖q.2‖ ≤ (k : ℝ) then guoCollisionFreq d γ b q.2 else 0 := by
        split_ifs <;> [exact hν_nn q.2; exact le_rfl]
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg htr_nn (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      split_ifs <;> [exact le_rfl; exact hν_nn q.2]
  rw [Measure.volume_eq_prod]
  refine integral_mono (hbnd n₁) (hbnd n₂) fun q ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (Nat.cast_le.mpr hn)) h2
  · exact hν_nn q.2
  · exact le_rfl

lemma truncPhaseNuNormSq_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (m n : ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : HasPhaseNuNorm d γ b m H) :
    truncPhaseNuNormSq d γ b m n H ≤ phaseNuNormSq d γ b m H := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  rw [phaseNuNormSq_def]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
      (volume.prod volume) := hH p hp
  have hbnd : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0) *
        (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume) := by
    refine hint.mono' ?_ (.of_forall fun q ↦ ?_)
    · have hν_m : Measurable (guoCollisionFreq d γ b) :=
        (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
      have htrunc_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
          if ‖v‖ ≤ (n : ℝ) then guoCollisionFreq d γ b v else 0) :=
        Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
          hν_m measurable_const
      have hsq_m : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume) :=
        (hint.1.mul (hν_m.inv.comp measurable_snd).aestronglyMeasurable).congr
          (.of_forall fun q ↦ by
            have hpos : 0 < guoCollisionFreq d γ b q.2 :=
              lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd q.2).1
            dsimp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply]
            rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
      exact (htrunc_m.comp measurable_snd).aestronglyMeasurable.mul hsq_m
    · have htr_nn : 0 ≤ if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0 := by
        split_ifs <;> [exact hν_nn q.2; exact le_rfl]
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg htr_nn (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      split_ifs <;> [exact le_rfl; exact hν_nn q.2]
  rw [Measure.volume_eq_prod]
  refine integral_mono hbnd hint fun q ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split_ifs <;> [exact le_rfl; exact hν_nn q.2]

lemma continuousOn_truncPhaseNuNormSq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) (m n : ℕ) :
    ContinuousOn (fun s ↦ truncPhaseNuNormSq d γ b m n (h s)) (Set.Icc 0 T) := by
  obtain ⟨ν₀, ν₁, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  have hν₁ : 0 ≤ ν₁ := by
    have h0 := (hν_nn 0).trans (hbd 0).2
    have hr : (0 : ℝ) < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ γ := by positivity
    exact nonneg_of_mul_nonneg_left h0 hr
  dsimp only [truncPhaseNuNormSq]
  induction phaseMultiIndices d m using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert p s_idx hp_not ih =>
    simp_rw [Finset.sum_insert hp_not]
    refine ContinuousOn.add ?_ ih
    rw [continuousOn_iff_continuous_domRestrict]
    obtain ⟨hderiv_p, M, hM_l2, hM_bd⟩ := hs.deriv_and_dom p.1 p.2
    let Cn : ℝ := ν₁ * (1 + (n : ℝ)) ^ γ
    have hCn_nn : 0 ≤ Cn := by positivity
    have hM_prod : Integrable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Cn * (M q.2) ^ 2) volume := by
      rw [Measure.volume_eq_prod]
      exact (((integrable_const (1 : ℝ)).mul_prod hM_l2).congr
        (.of_forall fun q ↦ one_mul _)).const_mul Cn
    have hν_m : Measurable (guoCollisionFreq d γ b) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
    have htrunc_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
        if ‖v‖ ≤ (n : ℝ) then guoCollisionFreq d γ b v else 0) :=
      Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        hν_m measurable_const
    refine continuous_of_dominated
      (F := fun s : Set.Icc (0 : ℝ) T ↦
        fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0) *
            (phasePartialDeriv p.1 p.2 (h s.1) q.1 q.2) ^ 2)
      (bound := fun q ↦ Cn * (M q.2) ^ 2) ?_ ?_ hM_prod ?_
    · intro s
      have hp_sm : Continuous (Function.uncurry (phasePartialDeriv p.1 p.2 (h s.1))) :=
        (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
          ((hs.smooth s.1 s.2).of_infty)).continuous
      exact ((htrunc_m.comp measurable_snd).aestronglyMeasurable.mul
        (hp_sm.pow 2).aestronglyMeasurable)
    · intro s
      refine .of_forall fun q ↦ ?_
      have htr_le :
          (if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0) ≤ Cn := by
        split_ifs with hqn
        · refine (hbd q.2).2.trans (mul_le_mul_of_nonneg_left ?_ hν₁)
          exact Real.rpow_le_rpow (by linarith [norm_nonneg q.2]) (by linarith) hγ₀
        · exact hCn_nn
      have htr_nn : 0 ≤ if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0 := by
        split_ifs <;> [exact hν_nn q.2; exact le_rfl]
      rw [Real.norm_of_nonneg (mul_nonneg htr_nn (sq_nonneg _))]
      have hsq : (phasePartialDeriv p.1 p.2 (h s.1) q.1 q.2) ^ 2 ≤ (M q.2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM_bd s.1 s.2 q.1 q.2).1 2
      exact mul_le_mul htr_le hsq (sq_nonneg _) hCn_nn
    · refine .of_forall fun q ↦ ?_
      have hcont_q : ContinuousOn
          (fun s ↦ phasePartialDeriv p.1 p.2 (h s) q.1 q.2) (Set.Icc 0 T) :=
        fun u hu ↦ (hderiv_p u hu q.1 q.2).continuousWithinAt
      exact continuous_const.mul ((continuousOn_iff_continuous_domRestrict.mp hcont_q).pow 2)

private lemma tendsto_trunc_single {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d 0 H)
    (hH_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2) volume) :
    Tendsto (fun n : ℕ ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0) * (H q.1 q.2) ^ 2)
      atTop
      (𝓝 (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2)) := by
  obtain ⟨ν₀, _, hν₀, _, hν_bd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hν_bd v).1
  have hν_m : Measurable (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
  refine tendsto_integral_of_dominated_convergence
    (F := fun (n : ℕ) (q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0) * (H q.1 q.2) ^ 2)
    (bound := fun q ↦ guoCollisionFreq d γ b q.2 * (H q.1 q.2) ^ 2) ?_ hH_int ?_ ?_
  · intro n
    have htr_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
        if ‖v‖ ≤ (n : ℝ) then guoCollisionFreq d γ b v else 0) :=
      Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        hν_m measurable_const
    exact ((htr_m.comp measurable_snd).aestronglyMeasurable.mul
      (hH_sm.continuous.pow 2).aestronglyMeasurable)
  · intro n
    refine .of_forall fun q ↦ ?_
    have htr_nn : 0 ≤ if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0 := by
      split_ifs <;> [exact hν_nn q.2; exact le_rfl]
    rw [Real.norm_of_nonneg (mul_nonneg htr_nn (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs <;> [exact le_rfl; exact hν_nn q.2]
  · refine .of_forall fun q ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖q.2‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    simp only [hN.trans (Nat.cast_le.mpr hn), ↓reduceIte]

lemma intervalIntegrable_phaseNuNormSq_of_deriv_bound {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) (m : ℕ)
    (hbd : ∀ n : ℕ, ∫ s in (0 : ℝ)..T, truncPhaseNuNormSq d γ b m n (h s) ≤ B) :
    IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b m (h s)) volume 0 T ∧
      ∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b m (h s) ≤ B := by
  let g : ℕ → ℝ → ℝ := fun n s ↦ truncPhaseNuNormSq d γ b m n (h s)
  let g_lim : ℝ → ℝ := fun s ↦ phaseNuNormSq d γ b m (h s)
  have hlim_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun n ↦ g n s) atTop (𝓝 (g_lim s)) := by
    intro s hs_mem
    have hnu_s := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb hs_mem m
    dsimp only [g, g_lim, truncPhaseNuNormSq]
    rw [phaseNuNormSq_def]
    have hsum_tend : ∀ s_sub : Finset ((Fin d → ℕ) × (Fin d → ℕ)),
        s_sub ⊆ phaseMultiIndices d m →
        Tendsto (fun (n : ℕ) ↦ ∑ a ∈ s_sub,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (if ‖q.2‖ ≤ (n : ℝ) then guoCollisionFreq d γ b q.2 else 0) *
              (phasePartialDeriv a.1 a.2 (h s) q.1 q.2) ^ 2) atTop
          (𝓝 (∑ a ∈ s_sub,
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 * (phasePartialDeriv a.1 a.2 (h s) q.1 q.2) ^ 2)) := by
      intro s_sub hs_sub
      induction s_sub using Finset.induction_on with
      | empty => simp
      | insert a s_idx ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine Tendsto.add ?_ (ih ((Finset.subset_insert a s_idx).trans hs_sub))
        have hap : a ∈ phaseMultiIndices d m := hs_sub (Finset.mem_insert_self a s_idx)
        have ha_sm : IsPhaseSmooth d 0 (phasePartialDeriv a.1 a.2 (h s)) :=
          IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) a.1 a.2
            ((hs.smooth s hs_mem).of_infty)
        have ha_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv a.1 a.2 (h s) q.1 q.2) ^ 2)
            volume := by
          rw [Measure.volume_eq_prod]; exact hnu_s a hap
        exact tendsto_trunc_single hd hγ₀ hγ₁ hb ha_sm ha_int
    exact hsum_tend (phaseMultiIndices d m) Finset.Subset.rfl
  have hmeas_n : ∀ n : ℕ,
      AEStronglyMeasurable (g n) (volume.restrict (Set.Icc 0 T)) := fun n ↦
    (continuousOn_truncPhaseNuNormSq hd hγ₀ hγ₁ hb hs m n).aestronglyMeasurable
      measurableSet_Icc
  have hmeas_lim : AEStronglyMeasurable g_lim (volume.restrict (Set.Icc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_n
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hlim_s))
  have hmono_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      Monotone (fun n ↦ ENNReal.ofReal (g n s)) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs_mem ↦
      monotone_nat_of_le_succ fun n ↦ ENNReal.ofReal_le_ofReal
        (truncPhaseNuNormSq_mono hd hγ₀ hγ₁ hb m (Nat.le_succ n)
          (hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb hs_mem m)))
  have htend_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      Tendsto (fun n ↦ ENNReal.ofReal (g n s)) atTop (𝓝 (ENNReal.ofReal (g_lim s))) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs_mem ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim_s s hs_mem))
  have hlin_tend := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hmeas_n n).aemeasurable)
    hmono_ae htend_ae
  have hlin_bd : ∀ n : ℕ,
      ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal (g n s) ≤ ENNReal.ofReal B := by
    intro n
    have hint_n : IntegrableOn (g n) (Set.Icc 0 T) volume :=
      (continuousOn_truncPhaseNuNormSq hd hγ₀ hγ₁ hb hs m n).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (.of_forall fun s ↦ truncPhaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m n (h s))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    exact hbd n
  have hlin_lim_le :
      ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal (g_lim s) ≤ ENNReal.ofReal B :=
    le_of_tendsto hlin_tend (Eventually.of_forall hlin_bd)
  have hnorm : (fun s ↦ ‖g_lim s‖ₑ) = fun s ↦ ENNReal.ofReal (g_lim s) :=
    funext fun s ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m (h s))]
  have hfin_int : HasFiniteIntegral g_lim (volume.restrict (Set.Icc 0 T)) := by
    rw [HasFiniteIntegral, hnorm]
    exact hlin_lim_le.trans_lt ENNReal.ofReal_lt_top
  have hint_Icc : IntegrableOn g_lim (Set.Icc 0 T) volume := ⟨hmeas_lim, hfin_int⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hint_Icc.mono_set Set.Ioc_subset_Icc_self), ?_⟩
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun s ↦ phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb m (h s)) hmeas_lim]
  exact (ENNReal.toReal_le_toReal (ne_of_lt (hlin_lim_le.trans_lt ENNReal.ofReal_lt_top))
    ENNReal.ofReal_ne_top).mpr hlin_lim_le |>.trans_eq (ENNReal.toReal_ofReal hB)

lemma integral_add_trunc_bound {E f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hE_cont : ContinuousOn E (Set.Icc 0 T))
    (hE_deriv : ∀ t ∈ Set.Icc 0 T, ∃ D, HasDerivWithinAt E D (Set.Icc 0 T) t ∧
      D + f t ≤ g t)
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hg_int : IntervalIntegrable g volume 0 T) :
    ∀ t ∈ Set.Icc 0 T,
      E t + ∫ s in (0 : ℝ)..t, f s ≤ E 0 + ∫ s in (0 : ℝ)..t, g s := by
  intro t ht
  obtain ⟨ht0, htT⟩ := ht
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [intervalIntegral.integral_same, add_zero, le_rfl]
  have hIcc_sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right htT
  have hf_int : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hf_cont.integrableOn_Icc
  let F : ℝ → ℝ := fun s ↦ E s + ∫ u in (0 : ℝ)..s, f u
  have hprim_cont : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (Set.Icc 0 T) := by
    rw [← Set.uIcc_of_le hT]
    refine intervalIntegral.continuousOn_primitive_interval ?_
    rw [Set.uIcc_of_le hT]
    exact hf_cont.integrableOn_Icc
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    (hE_cont.mono hIcc_sub).add (hprim_cont.mono hIcc_sub)
  have hg_int_sub : IntegrableOn g (Set.Icc 0 t) volume := by
    have h1 : IntervalIntegrable g volume 0 t := hg_int.mono_set (by
      rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hT]; exact hIcc_sub)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mp h1
  let Dfun : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Icc 0 T then (hE_deriv s hs).choose else 0
  have hF_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivWithinAt F (Dfun s + f s) (Set.Ioi s) s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 T := hIcc_sub ⟨hs.1.le, hs.2.le⟩
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨hs.1.le, hs.2.trans_le htT⟩
    have hDs := hasDerivWithinAt_Ioi_of_Icc (hE_deriv s hs_Icc).choose_spec.1 hs_Ico
    have hDeq : Dfun s = (hE_deriv s hs_Icc).choose := by
      simp only [Dfun, hs_Icc, ↓reduceDIte]
    have hnhds : 𝓝[>] s ≤ 𝓝[Set.Icc (0 : ℝ) T] s := by
      refine nhdsWithin_le_iff.mpr ?_
      exact mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hs.2.trans_le htT,
        fun y hy ↦ ⟨hs.1.le.trans hy.2.le, hy.1.le⟩⟩
    have hf_sub : IntervalIntegrable f volume 0 s :=
      hf_int.mono_set (by
        rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hT]
        exact Set.Icc_subset_Icc_right (hs.2.le.trans htT))
    have hsm : StronglyMeasurableAtFilter f (𝓝[>] s) := by
      obtain ⟨U, hU, hUm⟩ :=
        hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
      exact ⟨U, hnhds hU, hUm⟩
    have hcw : ContinuousWithinAt f (Set.Ioi s) s :=
      (hf_cont s hs_Icc).mono_left hnhds
    have hprim_d : HasDerivWithinAt (fun u ↦ ∫ x in (0 : ℝ)..u, f x) (f s) (Set.Ici s) s :=
      intervalIntegral.integral_hasDerivWithinAt_right hf_sub hsm hcw
    rw [hDeq]
    exact hDs.add (hprim_d.mono Set.Ioi_subset_Ici_self)
  have hF_le : ∀ s ∈ Set.Ioo 0 t, Dfun s + f s ≤ g s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 T := hIcc_sub ⟨hs.1.le, hs.2.le⟩
    simp only [Dfun, hs_Icc, ↓reduceDIte]
    exact (hE_deriv s hs_Icc).choose_spec.2
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    ht0 hF_cont hF_deriv hg_int_sub hF_le
  have hF0 : F 0 = E 0 := by simp [F]
  rw [hF0] at hftc
  linarith

end AnalyticHelpers

section UniformHypoBounds

private lemma microGamTerm_sum_le_H_N {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ) (hMθ_le1 : max Mθ 0 ≤ 1)
    {K_gam : ℝ} (hKgam_nn : 0 ≤ K_gam)
    (hKgam : ∀ {θ' : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ' →
      ∀ {Mθ' : ℝ}, (∀ w, |θ' w| ≤ Mθ') →
      ∀ {g h' C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) g →
        (∀ k : ℕ, phaseSobolevENorm k g < ⊤) →
        HasPhaseNuNorm d γ b N g →
        IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) h' →
        (∀ k : ℕ, phaseSobolevENorm k h' < ⊤) →
        HasPhaseNuNorm d γ b N h' →
        IsPhaseSmooth d N C → HasPhaseNuNorm d γ b N C →
        (∀ p ∈ phaseMultiIndices d N,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ' (g y) (h' y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2) (volume.prod volume)) ∧
        ∑ p ∈ phaseMultiIndices d N,
          |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv p.1 p.2 (fun y w ↦ guoGammaWith d γ b θ' (g y) (h' y) w) q.1 q.2 *
              phasePartialDeriv p.1 p.2 C q.1 q.2| ≤
          K_gam * max Mθ' 0 *
            (Real.sqrt (phaseNormSq d N g) * Real.sqrt (phaseNuNormSq d γ b N h') +
              Real.sqrt (phaseNuNormSq d γ b N g) * Real.sqrt (phaseNormSq d N h')) *
            Real.sqrt (phaseNuNormSq d γ b N C))
    {μ : ℕ → ℝ} {μmax : ℝ} (hμ_nn : ∀ k ≤ N, 0 ≤ μ k)
    (hμ_bd : ∀ k ≤ N, μ k ≤ μmax) (hμmax_nn : 0 ≤ μmax)
    {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : IsGuoApproxPdeSolOn d γ b θ T h) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ p ∈ phaseMultiIndices d N, μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t) ≤
      4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) *
        phaseNuNormSq d γ b N (h t) := by
  have hh_sm := hs.smooth t ht
  have hh_fin := hs.enorm_fin t ht
  have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht N
  have hgam_pair := hKgam hθ_m hθ_bd hh_sm hh_fin hh_nu hh_sm hh_fin hh_nu
    (hh_sm.of_infty) hh_nu
  have h1 : ∑ p ∈ phaseMultiIndices d N,
        μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t) ≤
      ∑ p ∈ phaseMultiIndices d N,
        |μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t)| :=
    Finset.sum_le_sum fun p _ ↦ le_abs_self _
  have h2 : ∑ p ∈ phaseMultiIndices d N,
        |μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t)| ≤
      (2 * μmax) * ∑ p ∈ phaseMultiIndices d N,
        |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv p.1 p.2
              (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
            phasePartialDeriv p.1 p.2 (h t) q.1 q.2| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_ord : ∑ i, p.2 i ≤ N := by have := mem_phaseMultiIndices.mp hp; omega
    have hμp : 0 ≤ μ (∑ i, p.2 i) := hμ_nn (∑ i, p.2 i) hp_ord
    have hmu_le : μ (∑ i, p.2 i) ≤ μmax := hμ_bd (∑ i, p.2 i) hp_ord
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [microGamTerm_def, abs_mul, abs_mul, abs_of_nonneg hμp, abs_of_nonneg htwo]
    have hia_nn : 0 ≤ |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv p.1 p.2
            (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
          phasePartialDeriv p.1 p.2 (h t) q.1 q.2| := abs_nonneg _
    calc μ (∑ i, p.2 i) * (2 * |∫ q, _|)
        = 2 * μ (∑ i, p.2 i) * |∫ q, _| := by ring
      _ ≤ 2 * μmax * |∫ q, _| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu_le htwo) hia_nn
  have h3 : (2 * μmax) * (K_gam * max Mθ 0 *
        (Real.sqrt (phaseNormSq d N (h t)) * Real.sqrt (phaseNuNormSq d γ b N (h t)) +
          Real.sqrt (phaseNuNormSq d γ b N (h t)) * Real.sqrt (phaseNormSq d N (h t))) *
        Real.sqrt (phaseNuNormSq d γ b N (h t))) ≤
      4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) *
        phaseNuNormSq d γ b N (h t) := by
    have hsqrt_sq : Real.sqrt (phaseNuNormSq d γ b N (h t)) *
        Real.sqrt (phaseNuNormSq d γ b N (h t)) = phaseNuNormSq d γ b N (h t) :=
      Real.mul_self_sqrt (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h t))
    have hr1 : K_gam * max Mθ 0 *
          (Real.sqrt (phaseNormSq d N (h t)) * Real.sqrt (phaseNuNormSq d γ b N (h t)) +
            Real.sqrt (phaseNuNormSq d γ b N (h t)) * Real.sqrt (phaseNormSq d N (h t))) *
          Real.sqrt (phaseNuNormSq d γ b N (h t)) =
        2 * K_gam * max Mθ 0 * Real.sqrt (phaseNormSq d N (h t)) *
          phaseNuNormSq d γ b N (h t) := by
      calc K_gam * max Mθ 0 *
            (Real.sqrt (phaseNormSq d N (h t)) * Real.sqrt (phaseNuNormSq d γ b N (h t)) +
              Real.sqrt (phaseNuNormSq d γ b N (h t)) * Real.sqrt (phaseNormSq d N (h t))) *
            Real.sqrt (phaseNuNormSq d γ b N (h t))
          = 2 * K_gam * max Mθ 0 * Real.sqrt (phaseNormSq d N (h t)) *
              (Real.sqrt (phaseNuNormSq d γ b N (h t)) *
                Real.sqrt (phaseNuNormSq d γ b N (h t))) := by ring
        _ = 2 * K_gam * max Mθ 0 * Real.sqrt (phaseNormSq d N (h t)) *
              phaseNuNormSq d γ b N (h t) := by rw [hsqrt_sq]
    rw [hr1]
    have hsqrt_nn := Real.sqrt_nonneg (phaseNormSq d N (h t))
    have hpnu_nn := phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h t)
    calc 2 * μmax * (2 * K_gam * max Mθ 0 * Real.sqrt (phaseNormSq d N (h t)) *
          phaseNuNormSq d γ b N (h t))
        ≤ 2 * μmax * (2 * K_gam * 1 * Real.sqrt (phaseNormSq d N (h t)) *
            phaseNuNormSq d γ b N (h t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMθ_le1 (by positivity)) hsqrt_nn)
              hpnu_nn)
            (by positivity)
      _ = 4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) *
            phaseNuNormSq d γ b N (h t) := by ring
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam_pair.2
    (mul_nonneg (by norm_num) hμmax_nn)).trans h3))

/-- Global-in-`T` small-data `H^N` exponential decay and time-integrated `ν`-dissipation
uniform in radial cutoffs `θ` with `|θ w| ≤ Mθ ≤ 1`. -/
theorem exists_hypo_H_N_bounds {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ δ₀ C₀ C₁ lam₀ : ℝ, 0 < δ₀ ∧ 1 ≤ C₀ ∧ 0 < C₁ ∧ 0 < lam₀ ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ} {Mθ T : ℝ}
        {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        Measurable θ → (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        Mθ ≤ 1 → 0 ≤ T → IsGuoApproxPdeSolOn d γ b θ T h →
        (∀ j : Fin (d + 2),
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            h 0 q.1 q.2 * guoBasis d j q.2) = 0) →
        phaseNormSq d N (h 0) ≤ δ₀ ^ 2 →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          phaseNormSq d N (h t) ≤ C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h 0)) ∧
        IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b N (h s)) volume 0 T ∧
        (∫ s in (0 : ℝ)..T, phaseNuNormSq d γ b N (h s)) ≤ C₁ * phaseNormSq d N (h 0) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨ν₀, hν₀, hnorm_le_nu⟩ :=
    phaseNormSq_le_inv_nu_mul_phaseNuNormSq (N := N) hd hγ₀ hγ₁ hb
  obtain ⟨Ceq, hCeq_nn, hCeq⟩ :=
    exists_macroHypoFunc_abs_le_zero (d := d) hN1 (2 / kappaC d) ((d : ℝ) + 1)
  obtain ⟨C_dm, C_Γm, hCdm_nn, hCΓm_nn, hmacro_deriv⟩ :=
    hasDerivWithinAt_macroHypoFunc_H_N hd hN hγ₀ hγ₁ hb
  obtain ⟨η, μmin, μmax, c_diss, c_macro, μ, hη_pos, hη_eq, hμ0, hμmin_pos, hμ_bd,
      hcdiss_pos, hcmacro_pos, hlin⟩ :=
    exists_hypoEnergy_weights_linear (m := N) hd hN1 hγ₀ hγ₁ hb C_dm Ceq hCdm_nn hCeq_nn
  obtain ⟨C_nu, hCnu_pos, hCnu⟩ :=
    phaseNuNormSq_le_diss_add_macroGrad (m := N) hd hN1 hγ₀ hγ₁ hb
  obtain ⟨K_gam, hKgam_nn, hKgam⟩ := exists_phase_guoGammaWith_H_N_const hd hN hγ₀ hγ₁ hb
  let c_min : ℝ := min c_diss c_macro
  have hcmin_pos : 0 < c_min := lt_min hcdiss_pos hcmacro_pos
  let c_nu : ℝ := c_min / C_nu
  have hcnu_pos : 0 < c_nu := div_pos hcmin_pos hCnu_pos
  let C_nl : ℝ := 4 * μmax * K_gam + η * C_Γm
  have hCnl_nn : 0 ≤ C_nl := by
    have hμmax_pos : 0 < μmax := hμmin_pos.trans_le ((hμ_bd 0 (Nat.zero_le N)).1.trans
      (hμ_bd 0 (Nat.zero_le N)).2)
    positivity
  let C_lo : ℝ := (1 / 2 : ℝ) * μmin
  have hClo_pos : 0 < C_lo := by positivity
  let C_hi : ℝ := μmax + η * Ceq
  have hμmax_ge1 : 1 ≤ μmax := by simpa [hμ0] using (hμ_bd 0 (Nat.zero_le N)).2
  have hChi_ge1 : 1 ≤ C_hi := by linarith [mul_nonneg hη_pos.le hCeq_nn]
  have hChi_pos : 0 < C_hi := by linarith
  have hClo_le_Chi : C_lo ≤ C_hi := by
    have h1 : μmin ≤ μ 0 := (hμ_bd 0 (Nat.zero_le N)).1
    dsimp only [C_lo]
    linarith [hμ0]
  let B_norm : ℝ := (min 1 ((c_nu / 2) / (C_nl + 1))) ^ 2
  have hBnorm_pos : 0 < B_norm := by
    dsimp only [B_norm]
    exact sq_pos_of_pos (lt_min one_pos (div_pos (half_pos hcnu_pos) (by linarith)))
  let B_E : ℝ := C_lo * B_norm
  have hBE_pos : 0 < B_E := mul_pos hClo_pos hBnorm_pos
  let δ₀ : ℝ := Real.sqrt (B_E / (2 * C_hi))
  have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (by positivity)
  have hδ₀_sq : δ₀ ^ 2 = B_E / (2 * C_hi) := Real.sq_sqrt (by positivity)
  let C₀ : ℝ := C_hi / C_lo
  have hC₀_ge1 : 1 ≤ C₀ := (one_le_div hClo_pos).mpr hClo_le_Chi
  let C₁ : ℝ := 2 * C_hi / c_nu
  have hC₁_pos : 0 < C₁ := by positivity
  let lam₀ : ℝ := (c_nu / 2) * ν₀ / C_hi
  have hlam₀_pos : 0 < lam₀ := by positivity
  refine ⟨δ₀, C₀, C₁, lam₀, hδ₀_pos, hC₀_ge1, hC₁_pos, hlam₀_pos, ?_⟩
  intro θ Mθ T h hθ_m hθ_bd hθ_rad hMθ hT hs h0 hh0_bd
  let E : ℝ → ℝ := fun s ↦ hypoEnergy d N μ η (h s)
  have hMθ_le1 : max Mθ 0 ≤ 1 := max_le hMθ zero_le_one
  have hμ_nn : ∀ k ≤ N, 0 ≤ μ k := fun k hk ↦ hμmin_pos.le.trans (hμ_bd k hk).1
  have hμmax_nn : 0 ≤ μmax := (hμ_nn 0 (Nat.zero_le N)).trans (hμ_bd 0 (Nat.zero_le N)).2
  have hE_equiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      C_lo * phaseNormSq d N (h t) ≤ E t ∧ E t ≤ C_hi * phaseNormSq d N (h t) := by
    intro t ht
    have hh_sm : IsPhaseSmooth d N (h t) := (hs.smooth t ht).of_infty
    have hh_l2 : ∀ p ∈ phaseMultiIndices d N,
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv p.1 p.2 (h t) q.1 q.2) ^ 2) (volume.prod volume) :=
      fun p _ ↦ hs.integrable_sq ht p.1 p.2
    exact hypoEnergy_equiv hN1 hμ0 hμmin_pos (fun k hk ↦ (hμ_bd k hk).1)
      (fun k hk ↦ (hμ_bd k hk).2) hη_pos.le hCeq_nn hη_eq hh_sm hh_l2 (hCeq hh_sm hh_l2)
  have hE_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ E t := fun t ht ↦
    (mul_nonneg hClo_pos.le (phaseNormSq_nonneg d N (h t))).trans (hE_equiv t ht).1
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ D : ℝ,
      HasDerivWithinAt E D (Set.Icc (0 : ℝ) T) t ∧
      D ≤ -c_nu * phaseNuNormSq d γ b N (h t) +
        (4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) +
          η * C_Γm * phaseNormSq d N (h t)) * phaseNuNormSq d γ b N (h t) := by
    intro t ht
    have hmic := hasDerivWithinAt_microEnergy (m := N) hd hγ₀ hγ₁ hb hθ_m hθ_bd hs ht μ
    obtain ⟨Dm, hDm, hDm_le⟩ := hmacro_deriv hθ_m hθ_bd hθ_rad hs ht
    have hEt : HasDerivWithinAt E
        ((∑ p ∈ phaseMultiIndices d N, μ (∑ i, p.2 i) * microLinTerm d γ b p (h t) +
          ∑ p ∈ phaseMultiIndices d N, μ (∑ i, p.2 i) * microGamTerm d γ b θ p (h t)) +
          η * Dm)
        (Set.Icc (0 : ℝ) T) t :=
      hmic.add (hDm.const_mul η)
    refine ⟨_, hEt, ?_⟩
    have hlin_t := hlin hθ_m hθ_bd hθ_rad hs h0 ht
    have hnu_t := hCnu hθ_m hθ_bd hθ_rad hs h0 ht
    have hlin_sum : (∑ p ∈ phaseMultiIndices d N,
          μ (∑ i, p.2 i) * microLinTerm d γ b p (h t)) + η * Dm ≤
        -c_nu * phaseNuNormSq d γ b N (h t) +
          η * C_Γm * phaseNormSq d N (h t) * phaseNuNormSq d γ b N (h t) := by
      have hlin1 : (∑ p ∈ phaseMultiIndices d N,
            μ (∑ i, p.2 i) * microLinTerm d γ b p (h t)) +
          η * (-(1 / 4 : ℝ) * macroGradTotal d N (h t) +
            C_dm * phaseZeroDissSq d γ b N (h t)) ≤
          -c_min * (phaseDissSq d γ b N (h t) + macroGradTotal d N (h t)) := by
        have hc1 : -c_diss * phaseDissSq d γ b N (h t) ≤
            -c_min * phaseDissSq d γ b N (h t) := by
          have h1 := mul_le_mul_of_nonneg_right (min_le_left c_diss c_macro)
            (phaseDissSq_nonneg hd hγ₀ hγ₁ hb N (h t))
          linarith only [h1]
        have hc2 : -c_macro * macroGradTotal d N (h t) ≤
            -c_min * macroGradTotal d N (h t) := by
          have h2 := mul_le_mul_of_nonneg_right (min_le_right c_diss c_macro)
            (macroGradTotal_nonneg d N (h t))
          linarith only [h2]
        linarith only [hlin_t, hc1, hc2]
      have hcnu_le : -c_min * (phaseDissSq d γ b N (h t) + macroGradTotal d N (h t)) ≤
          -c_nu * phaseNuNormSq d γ b N (h t) := by
        have hmul := mul_le_mul_of_nonneg_left hnu_t hcmin_pos.le
        have heq : c_nu * phaseNuNormSq d γ b N (h t) ≤
            c_min * (phaseDissSq d γ b N (h t) + macroGradTotal d N (h t)) := by
          dsimp only [c_nu]
          rw [div_mul_eq_mul_div, div_le_iff₀ hCnu_pos]
          linarith only [hmul]
        linarith only [heq]
      have hM_sq : (max Mθ 0) ^ 2 ≤ 1 := by
        nlinarith only [le_max_right Mθ 0, hMθ_le1]
      have hΓ_le : η * (C_Γm * (max Mθ 0) ^ 2 * phaseNormSq d N (h t) *
            phaseNuNormSq d γ b N (h t)) ≤
          η * C_Γm * phaseNormSq d N (h t) * phaseNuNormSq d γ b N (h t) := by
        have hpn_nn := phaseNormSq_nonneg d N (h t)
        have hpnu_nn := phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h t)
        calc η * (C_Γm * (max Mθ 0) ^ 2 * phaseNormSq d N (h t) *
              phaseNuNormSq d γ b N (h t))
            ≤ η * (C_Γm * 1 * phaseNormSq d N (h t) * phaseNuNormSq d γ b N (h t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hM_sq hCΓm_nn) hpn_nn)
                  hpnu_nn)
                hη_pos.le
          _ = η * C_Γm * phaseNormSq d N (h t) * phaseNuNormSq d γ b N (h t) := by ring
      have hDm_scaled := mul_le_mul_of_nonneg_left hDm_le hη_pos.le
      linarith only [hlin_t, hlin1, hcnu_le, hΓ_le, hDm_scaled]
    have hgam_abs := microGamTerm_sum_le_H_N hd hγ₀ hγ₁ hb hθ_m hθ_bd hMθ_le1
      hKgam_nn hKgam hμ_nn (fun k hk ↦ (hμ_bd k hk).2) hμmax_nn hs ht
    linarith only [hlin_sum, hgam_abs]
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := fun t ht ↦
    (hE_deriv t ht).choose_spec.1.continuousWithinAt
  have hE_step : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ B_E →
      ∃ D : ℝ, HasDerivWithinAt E D (Set.Icc (0 : ℝ) T) t ∧
        D ≤ -(c_nu / 2) * phaseNuNormSq d γ b N (h t) ∧ D ≤ -lam₀ * E t := by
    intro t ht hEt_le
    obtain ⟨D, hD, hD_le⟩ := hE_deriv t ht
    have hnorm_le : phaseNormSq d N (h t) ≤ B_norm := by
      have h1 := (hE_equiv t ht).1.trans hEt_le
      have heq : B_E = C_lo * B_norm := rfl
      rw [heq] at h1
      exact le_of_mul_le_mul_left h1 hClo_pos
    let sB : ℝ := min 1 ((c_nu / 2) / (C_nl + 1))
    have hCnl1_pos : 0 < C_nl + 1 := add_pos_of_nonneg_of_pos hCnl_nn zero_lt_one
    have hsB_nn : 0 ≤ sB :=
      le_min zero_le_one (div_nonneg (half_pos hcnu_pos).le hCnl1_pos.le)
    have hsB_le1 : sB ≤ 1 := min_le_left _ _
    have hsB_le2 : sB ≤ (c_nu / 2) / (C_nl + 1) := min_le_right _ _
    have hsqrt_le : Real.sqrt (phaseNormSq d N (h t)) ≤ sB := by
      have h1 : Real.sqrt (phaseNormSq d N (h t)) ≤ Real.sqrt B_norm := Real.sqrt_le_sqrt hnorm_le
      have hBsq : Real.sqrt B_norm = sB := Real.sqrt_sq hsB_nn
      exact h1.trans_eq hBsq
    have hsq_le_sB : phaseNormSq d N (h t) ≤ sB := by
      have hB_le : B_norm ≤ sB := by
        dsimp only [B_norm]
        calc sB ^ 2 = sB * sB := sq sB
          _ ≤ sB * 1 := mul_le_mul_of_nonneg_left hsB_le1 hsB_nn
          _ = sB := mul_one sB
      exact hnorm_le.trans hB_le
    have hnl_le : 4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) +
        η * C_Γm * phaseNormSq d N (h t) ≤ c_nu / 2 := by
      have h1 : 4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) +
          η * C_Γm * phaseNormSq d N (h t) ≤ C_nl * sB := by
        have hK_nn : 0 ≤ 4 * μmax * K_gam := by positivity
        have hΓ_nn : 0 ≤ η * C_Γm := by positivity
        calc 4 * μmax * K_gam * Real.sqrt (phaseNormSq d N (h t)) +
              η * C_Γm * phaseNormSq d N (h t)
            ≤ 4 * μmax * K_gam * sB + η * C_Γm * sB := add_le_add
              (mul_le_mul_of_nonneg_left hsqrt_le hK_nn)
              (mul_le_mul_of_nonneg_left hsq_le_sB hΓ_nn)
          _ = C_nl * sB := by dsimp only [C_nl]; ring
      have h2 : C_nl * sB ≤ c_nu / 2 := by
        calc C_nl * sB ≤ C_nl * ((c_nu / 2) / (C_nl + 1)) :=
              mul_le_mul_of_nonneg_left hsB_le2 hCnl_nn
          _ ≤ (C_nl + 1) * ((c_nu / 2) / (C_nl + 1)) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (div_nonneg (half_pos hcnu_pos).le hCnl1_pos.le)
          _ = c_nu / 2 := by field_simp [hCnl1_pos.ne']
      exact h1.trans h2
    have hD_nu : D ≤ -(c_nu / 2) * phaseNuNormSq d γ b N (h t) := by
      have hpnu_nn := phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h t)
      have hmul := mul_le_mul_of_nonneg_right hnl_le hpnu_nn
      linarith only [hD_le, hmul]
    have hD_lam : D ≤ -lam₀ * E t := by
      have hh_sm : IsPhaseSmooth d N (h t) := (hs.smooth t ht).of_infty
      have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht N
      have hinv := hnorm_le_nu hh_sm hh_nu
      have hnu_ge : ν₀ * phaseNormSq d N (h t) ≤ phaseNuNormSq d γ b N (h t) := by
        have hmul := mul_le_mul_of_nonneg_left hinv hν₀.le
        rwa [← mul_assoc, mul_inv_cancel₀ hν₀.ne', one_mul] at hmul
      have hE_le := (hE_equiv t ht).2
      have hlam_eq : lam₀ * C_hi = (c_nu / 2) * ν₀ := by
        dsimp only [lam₀]; field_simp [hChi_pos.ne']
      have hmul1 : (c_nu / 2) * (ν₀ * phaseNormSq d N (h t)) ≤
          (c_nu / 2) * phaseNuNormSq d γ b N (h t) :=
        mul_le_mul_of_nonneg_left hnu_ge (half_pos hcnu_pos).le
      have hmul2 : lam₀ * (C_hi * phaseNormSq d N (h t)) =
          (c_nu / 2) * (ν₀ * phaseNormSq d N (h t)) := by
        calc lam₀ * (C_hi * phaseNormSq d N (h t))
            = (lam₀ * C_hi) * phaseNormSq d N (h t) := by ring
          _ = ((c_nu / 2) * ν₀) * phaseNormSq d N (h t) := by rw [hlam_eq]
          _ = (c_nu / 2) * (ν₀ * phaseNormSq d N (h t)) := by ring
      have hmul3 : lam₀ * E t ≤ lam₀ * (C_hi * phaseNormSq d N (h t)) :=
        mul_le_mul_of_nonneg_left hE_le hlam₀_pos.le
      linarith only [hD_nu, hmul1, hmul2, hmul3]
    exact ⟨D, hD, hD_nu, hD_lam⟩
  have hE0_le : E 0 ≤ B_E / 2 := by
    have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
    calc E 0 ≤ C_hi * phaseNormSq d N (h 0) := (hE_equiv 0 ht0).2
      _ ≤ C_hi * δ₀ ^ 2 := mul_le_mul_of_nonneg_left hh0_bd hChi_pos.le
      _ = B_E / 2 := by rw [hδ₀_sq]; field_simp [hChi_pos.ne']
  have hE_boot : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ B_E / 2 := by
    refine prefix_bootstrap hT hBE_pos hE_cont hE0_le fun t ht hsub ↦ ?_
    have hgron : ∀ s ∈ Set.Icc (0 : ℝ) t, E s ≤ E 0 * Real.exp (-lam₀ * (s - 0)) := by
      refine gronwall_exp_le_of_deriv_le ht.1 (hE_cont.mono (Set.Icc_subset_Icc_right ht.2)) ?_
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      obtain ⟨D, hDs, _, hD_lam⟩ := hE_step s hs_Icc (hsub s ⟨hs.1, hs.2.le⟩)
      exact ⟨D, hDs.mono (Set.Icc_subset_Icc_right ht.2), hD_lam⟩
    have hEt_gr := hgron t ⟨ht.1, le_rfl⟩
    have hexp_le1 : Real.exp (-lam₀ * (t - 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hlam₀_pos, ht.1])
    calc E t ≤ E 0 * Real.exp (-lam₀ * (t - 0)) := hEt_gr
      _ ≤ E 0 * 1 := mul_le_mul_of_nonneg_left hexp_le1 (hE_nn 0 (Set.left_mem_Icc.mpr hT))
      _ ≤ B_E / 2 := by simpa only [mul_one] using hE0_le
  have hE_exp : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ E 0 * Real.exp (-lam₀ * t) := by
    have hgron := gronwall_exp_le_of_deriv_le hT hE_cont fun t ht ↦ by
      have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
      obtain ⟨D, hDt, _, hD_lam⟩ := hE_step t ht_Icc
        ((hE_boot t ht_Icc).trans (half_le_self hBE_pos.le))
      exact ⟨D, hDt, hD_lam⟩
    intro t ht
    simpa only [sub_zero] using hgron t ht
  have hnorm_decay : ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseNormSq d N (h t) ≤ C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h 0) := by
    intro t ht
    have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
    have h1 := (hE_equiv t ht).1.trans (hE_exp t ht)
    have h2 : E 0 * Real.exp (-lam₀ * t) ≤
        (C_hi * phaseNormSq d N (h 0)) * Real.exp (-lam₀ * t) :=
      mul_le_mul_of_nonneg_right (hE_equiv 0 ht0).2 (Real.exp_pos _).le
    have h3 : C_lo * phaseNormSq d N (h t) ≤
        (C_hi * phaseNormSq d N (h 0)) * Real.exp (-lam₀ * t) := h1.trans h2
    calc phaseNormSq d N (h t)
        ≤ ((C_hi * phaseNormSq d N (h 0)) * Real.exp (-lam₀ * t)) / C_lo :=
          (le_div_iff₀ hClo_pos).mpr (by linarith only [h3])
      _ = C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h 0) := by
          dsimp only [C₀]; ring
  have htrunc_bd : ∀ n : ℕ,
      ∫ s in (0 : ℝ)..T, truncPhaseNuNormSq d γ b N n (h s) ≤
        C₁ * phaseNormSq d N (h 0) := by
    intro n
    let tr : ℝ → ℝ := fun s ↦ (c_nu / 2) * truncPhaseNuNormSq d γ b N n (h s)
    have htr_cont : ContinuousOn tr (Set.Icc 0 T) :=
      continuousOn_const.mul (continuousOn_truncPhaseNuNormSq hd hγ₀ hγ₁ hb hs N n)
    have htr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ D,
        HasDerivWithinAt E D (Set.Icc (0 : ℝ) T) t ∧ D + tr t ≤ 0 := by
      intro t ht
      obtain ⟨D, hD, hD_nu, _⟩ := hE_step t ht
        ((hE_boot t ht).trans (half_le_self hBE_pos.le))
      have htr_le : truncPhaseNuNormSq d γ b N n (h t) ≤ phaseNuNormSq d γ b N (h t) :=
        truncPhaseNuNormSq_le hd hγ₀ hγ₁ hb N n (hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht N)
      refine ⟨D, hD, ?_⟩
      dsimp only [tr]
      have hc2 := half_pos hcnu_pos
      have hmul := mul_le_mul_of_nonneg_left htr_le hc2.le
      linarith only [hD_nu, hmul]
    have hbd := integral_add_trunc_bound hT hE_cont htr_deriv htr_cont
      (intervalIntegrable_const) T (Set.right_mem_Icc.mpr hT)
    have hET := hE_nn T (Set.right_mem_Icc.mpr hT)
    have hE0 := (hE_equiv 0 (Set.left_mem_Icc.mpr hT)).2
    rw [intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const_mul] at hbd
    have h1 : (c_nu / 2) * ∫ s in (0 : ℝ)..T, truncPhaseNuNormSq d γ b N n (h s) ≤
        C_hi * phaseNormSq d N (h 0) := by linarith only [hbd, hET, hE0]
    calc ∫ s in (0 : ℝ)..T, truncPhaseNuNormSq d γ b N n (h s)
        ≤ (C_hi * phaseNormSq d N (h 0)) / (c_nu / 2) :=
          (le_div_iff₀' (half_pos hcnu_pos)).mpr h1
      _ = C₁ * phaseNormSq d N (h 0) := by dsimp only [C₁]; ring
  have hnu_int := intervalIntegrable_phaseNuNormSq_of_deriv_bound hd hγ₀ hγ₁ hb hT
    (mul_nonneg hC₁_pos.le (phaseNormSq_nonneg d N (h 0))) hs N htrunc_bd
  exact ⟨hnorm_decay, hnu_int.1, hnu_int.2⟩

end UniformHypoBounds

end MeasureTheory
