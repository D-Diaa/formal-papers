/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelPhase
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDiss

/-!
# Velocity-Truncated Phase Energy Derivative Bounds

1. Torus transport cancellation `integral_phase_velWeight_transportOp_mul_self_eq_zero` and
   collision-frequency velocity derivative bounds `exists_velOnlyMultiDeriv_guoCollisionFreq_le`.
2. Phase-space lift `phase_velTruncWeight_inv_nu_lift` and continuity of `guoKSplit`.
3. Pointwise Cauchy-Schwarz absorption bound `integral_velRadCutoff_velTruncWeight_deriv_bound`
   on weighted derivatives of `guoPdeRhs`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section VelBoundHelpers

lemma integral_torus_torusDeriv_eq_zero {d : ℕ}
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d 1 φ) (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x : UnitAddTorus (Fin d), torusDeriv i φ x v) = 0 := by
  let F : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    φ (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v
  let F' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    torusDeriv i φ (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v
  have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ
      (Set.univ : Set (UnitAddTorus (Fin d)))) :=
    (isCompact_closedBall 0 1).prod isCompact_univ
  have hF'_cont : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦ F' q.1 q.2) := by
    have ht_cont : Continuous (Function.uncurry (torusDeriv i φ)) :=
      (hφ.torusDeriv_smooth i).continuous
    have harg : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦
        (q.2 + toUnitAddTorus (q.1 • EuclideanSpace.single i (1 : ℝ)), v)) :=
      ((continuous_snd.add (continuous_toUnitAddTorus.comp
        (continuous_fst.smul continuous_const))).prodMk continuous_const)
    exact ht_cont.comp harg
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
    .of_forall fun s ↦ by
      have hc : Continuous (F s) := hφ.continuous.comp
        ((continuous_id.add continuous_const).prodMk continuous_const)
      exact hc.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have hc : Continuous (F 0) := hφ.continuous.comp
      ((continuous_id.add continuous_const).prodMk continuous_const)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hc : Continuous (F' 0) := (hφ.torusDeriv_smooth i).continuous.comp
      ((continuous_id.add continuous_const).prodMk continuous_const)
    exact hc.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1, ‖F' s x‖ ≤ C :=
    .of_forall fun x s hs ↦ hC (s, x) ⟨hs, Set.mem_univ x⟩
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1,
      HasDerivAt (F · x) (F' s x) s :=
    .of_forall fun x s _ ↦ hφ.hasDerivAt_torus i x v s
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds 0 one_pos) hF_meas hF_int hF'_meas hbound
    (integrable_const C) hdiff).2
  have hconst : (fun s : ℝ ↦ ∫ x : UnitAddTorus (Fin d), F s x) =
      fun _ ↦ ∫ x : UnitAddTorus (Fin d), φ x v := funext fun s ↦
    integral_add_right_eq_self (fun x ↦ φ x v) (toUnitAddTorus (s • EuclideanSpace.single i 1))
  rw [hconst] at hderiv
  have h0 := hderiv.deriv
  rw [deriv_const] at h0
  simpa [F'] using h0.symm

lemma integral_torus_transportOp_mul_self_eq_zero {d : ℕ}
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d 1 φ) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x : UnitAddTorus (Fin d), transportOp φ x v * φ x v) = 0 := by
  have heq : (fun x : UnitAddTorus (Fin d) ↦ transportOp φ x v * φ x v) =
      fun x ↦ ∑ i : Fin d,
        (v i * (1 / 2 : ℝ)) * torusDeriv i (fun y w ↦ φ y w * φ y w) x v := by
    ext x
    rw [transportOp_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : torusDeriv i (fun y w ↦ φ y w * φ y w) x v =
        2 * torusDeriv i φ x v * φ x v := by
      rw [torusDeriv_mul hφ hφ i]
      dsimp only
      ring
    rw [hsq]
    ring
  have hterm_int : ∀ i : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
      (v i * (1 / 2 : ℝ)) * torusDeriv i (fun y w ↦ φ y w * φ y w) x v) volume := fun i ↦ by
    have hc : Continuous (fun x : UnitAddTorus (Fin d) ↦
        (v i * (1 / 2 : ℝ)) * torusDeriv i (fun y w ↦ φ y w * φ y w) x v) :=
      continuous_const.mul (((hφ.mul hφ).torusDeriv_smooth i).continuous.comp
        (continuous_id.prodMk continuous_const))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_zero : ∀ s : Finset (Fin d), (∫ x : UnitAddTorus (Fin d),
      ∑ i ∈ s, (v i * (1 / 2 : ℝ)) * torusDeriv i (fun y w ↦ φ y w * φ y w) x v) = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, integral_zero]
    | @insert i s hi ih =>
      have hsplit : (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ insert i s,
          (v j * (1 / 2 : ℝ)) * torusDeriv j (fun y w ↦ φ y w * φ y w) x v) =
          (fun x ↦ (v i * (1 / 2 : ℝ)) * torusDeriv i (fun y w ↦ φ y w * φ y w) x v +
            ∑ j ∈ s, (v j * (1 / 2 : ℝ)) *
              torusDeriv j (fun y w ↦ φ y w * φ y w) x v) := by
        ext x; exact Finset.sum_insert hi
      have hs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ s,
          (v j * (1 / 2 : ℝ)) * torusDeriv j (fun y w ↦ φ y w * φ y w) x v) volume := by
        clear ih hsplit hi
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
        | @insert j s' hj ihs =>
          have hs'_eq : (fun x : UnitAddTorus (Fin d) ↦ ∑ k ∈ insert j s',
              (v k * (1 / 2 : ℝ)) * torusDeriv k (fun y w ↦ φ y w * φ y w) x v) =
              (fun x ↦ (v j * (1 / 2 : ℝ)) *
                  torusDeriv j (fun y w ↦ φ y w * φ y w) x v +
                ∑ k ∈ s',
                  (v k * (1 / 2 : ℝ)) * torusDeriv k (fun y w ↦ φ y w * φ y w) x v) := by
            ext x; exact Finset.sum_insert hj
          rw [hs'_eq]
          exact (hterm_int j).add ihs
      rw [hsplit, integral_add (hterm_int i) hs_int, ih, add_zero, integral_const_mul,
        integral_torus_torusDeriv_eq_zero (hφ.mul hφ) i v, mul_zero]
  rw [heq]
  exact hsum_zero Finset.univ

lemma integral_phase_velWeight_transportOp_mul_self_eq_zero {d : ℕ}
    {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d 1 φ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) {R0 : ℝ} (hg_supp : ∀ v, R0 < ‖v‖ → g v = 0) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      g q.2 * transportOp φ q.1 q.2 * φ q.1 q.2) = 0 := by
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g q.2 * transportOp φ q.1 q.2 * φ q.1 q.2) (volume.prod volume) := by
    refine integrable_of_vanish_outside_ball
      (F := fun x v ↦ g v * transportOp φ x v * φ x v) (R0 := R0) ?_ fun x v hv ↦ ?_
    · exact ((hg_cont.comp continuous_snd).mul
        (hφ.transportOp_smooth.continuous)).mul hφ.continuous
    · rw [hg_supp v hv, zero_mul, zero_mul]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hzero : (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : UnitAddTorus (Fin d), g v * transportOp φ x v * φ x v) = fun _ ↦ 0 := by
    ext v
    have heq : (fun x : UnitAddTorus (Fin d) ↦ g v * transportOp φ x v * φ x v) =
        fun x ↦ g v * (transportOp φ x v * φ x v) := funext fun x ↦ by ring
    rw [heq, integral_const_mul, integral_torus_transportOp_mul_self_eq_zero hφ v, mul_zero]
  rw [hzero, integral_zero]

lemma velOnlyMultiDeriv_le_norm_iteratedFDeriv {d : ℕ} (q : Fin d → ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : EuclideanSpace ℝ (Fin d)) :
    |velOnlyMultiDeriv q g v| ≤ ‖iteratedFDeriv ℝ (∑ i, q i) g v‖ := by
  suffices h : ∀ (n : ℕ) (β : Fin d → ℕ), ∑ i, β i = n →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ∞ f →
      ∀ w, |velOnlyMultiDeriv β f w| ≤ ‖iteratedFDeriv ℝ n f w‖ from
    h (∑ i, q i) q rfl hg v
  intro n
  induction n with
  | zero =>
    intro β hβ f _ w
    have hβ0 : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp hβ) i (Finset.mem_univ i)
    subst hβ0
    rw [velOnlyMultiDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ n ih =>
    intro β hβ f hf w
    have hne : ∑ i, β i ≠ 0 := by omega
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let β' : Fin d → ℕ := fun k ↦ if k = j then β k - 1 else β k
    have hβ_eq : β = β' + Pi.single j 1 := by
      ext k; dsimp only [β', Pi.add_apply]
      by_cases hk : k = j
      · subst hk; simp; omega
      · simp [hk]
    have hsum' : ∑ i, β' i = n := by
      have hs : ∑ i, (β' i + (Pi.single j 1 : Fin d → ℕ) i) = ∑ i, β' i + 1 := by
        rw [Finset.sum_add_distrib]; simp
      have hβs : ∑ i, β i = ∑ i, (β' i + (Pi.single j 1 : Fin d → ℕ) i) :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hβ_eq i
      omega
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    have hdj : velOnlyDeriv j f = ev ∘ fderiv ℝ f := by
      ext u
      dsimp only [Function.comp_apply, ev, ContinuousLinearMap.apply_apply, velOnlyDeriv_def]
      have hd : HasFDerivAt f (fderiv ℝ f u) (u + (0 : ℝ) • EuclideanSpace.single j 1) := by
        simpa only [zero_smul, add_zero] using
          ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ ↦ u + s • EuclideanSpace.single j (1 : ℝ))
          (0 + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) u).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))
      rw [zero_add, one_smul] at hl
      simpa [Function.comp_def] using (hd.comp_hasDerivAt 0 hl).deriv
    have hdj_cd : ContDiff ℝ ∞ (velOnlyDeriv j f) := by
      rw [hdj]; exact ev.contDiff.comp (hf.fderiv_right (m := ∞) le_rfl)
    rw [hβ_eq, ← velOnlyMultiDeriv_velOnlyDeriv β' j hf]
    have h1 := ih β' hsum' hdj_cd w
    rw [hdj, ev.iteratedFDeriv_comp_left
      ((hf.fderiv_right (m := ∞) le_rfl).contDiffAt) (by simp)] at h1
    have hev_norm : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound ev zero_le_one fun L ↦ ?_
      dsimp only [ev, ContinuousLinearMap.apply_apply]
      calc ‖L (EuclideanSpace.single j (1 : ℝ))‖
          ≤ ‖L‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := L.le_opNorm _
        _ = ‖L‖ * 1 := by simp [PiLp.norm_single]
        _ = 1 * ‖L‖ := by ring
    have h2 : ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ f) w)‖ ≤
        ‖iteratedFDeriv ℝ n (fderiv ℝ f) w‖ := by
      calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ f) w)‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ f) w‖ :=
            ev.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * ‖iteratedFDeriv ℝ n (fderiv ℝ f) w‖ :=
            mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ n (fderiv ℝ f) w‖ := one_mul _
    rw [norm_iteratedFDeriv_fderiv] at h2
    rw [hdj]
    exact h1.trans h2

lemma exists_velOnlyMultiDeriv_guoCollisionFreq_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (q : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      |velOnlyMultiDeriv q (guoCollisionFreq d γ b) v| ≤ C * guoCollisionFreq d γ b v := by
  obtain ⟨_, C', _, hC', hbd⟩ :=
    norm_iteratedFDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb (∑ i, q i)
  refine ⟨C', hC', fun v ↦ ?_⟩
  exact (velOnlyMultiDeriv_le_norm_iteratedFDeriv q
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b) v).trans (hbd v).2

lemma phase_velTruncWeight_inv_nu_lift {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {K : ℝ} (_hK : 1 ≤ K) {ε C_abs : ℝ}
    {op g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hop_m : AEStronglyMeasurable (Function.uncurry op) (volume.prod volume))
    (hg_cont : Continuous (Function.uncurry g))
    (hg_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (g q.1 q.2) ^ 2) (volume.prod volume))
    (hg_sq : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (g q.1 q.2) ^ 2) (volume.prod volume))
    (hvel : ∀ x : UnitAddTorus (Fin d),
      guoNuMem d γ b (g x) → Integrable (fun v ↦ (g x v) ^ 2) volume →
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * op x v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (velTruncWeight K v * op x v) ^ 2) ≤
        ε * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g x u) +
          C_abs * (guoNuNormSq d γ b (g x) + ∫ u, (g x u) ^ 2)) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * op q.1 q.2) ^ 2)
      (volume.prod volume) ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (velTruncWeight K q.2 * g q.1 q.2) ^ 2)
      (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * op q.1 q.2) ^ 2) ≤
      ε * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (velTruncWeight K q.2 * g q.1 q.2) ^ 2) +
        C_abs * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (g q.1 q.2) ^ 2) +
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (g q.1 q.2) ^ 2)) := by
  obtain ⟨ν₀, _, hν₀, _, hbdν⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).trans_le (hbdν v).1
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hwK_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (velTruncWeight K q.2 * g q.1 q.2) ^ 2)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (velTruncWeight K q.2 * g q.1 q.2) ^ 2)
        (volume.prod volume) :=
      ((hν_cont.comp continuous_snd).mul
        ((((continuous_velTruncWeight K).comp continuous_snd).mul hg_cont).pow 2)
        ).aestronglyMeasurable
    refine (hg_nu.const_mul (K ^ 4)).mono' hm (.of_forall fun q ↦ ?_)
    have h1 := velTruncWeight_le_sq (by linarith : (0 : ℝ) ≤ K) q.2
    have h2 := velTruncWeight_nonneg (d := d) K q.2
    rw [Real.norm_of_nonneg (mul_nonneg (hν_pos q.2).le (sq_nonneg _)), mul_pow]
    calc guoCollisionFreq d γ b q.2 * ((velTruncWeight K q.2) ^ 2 * (g q.1 q.2) ^ 2)
        ≤ guoCollisionFreq d γ b q.2 * ((K ^ 2) ^ 2 * (g q.1 q.2) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ h2 h1 2) (sq_nonneg _)) (hν_pos q.2).le
      _ = K ^ 4 * (guoCollisionFreq d γ b q.2 * (g q.1 q.2) ^ 2) := by ring
  let F : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * op q.1 q.2) ^ 2
  have hF_nn : ∀ q, 0 ≤ F q := fun q ↦
    mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _)
  have hF_m : AEStronglyMeasurable F (volume.prod volume) :=
    (((hν_cont.comp continuous_snd).inv₀
      fun q ↦ (hν_pos q.2).ne').aestronglyMeasurable.mul
      ((((continuous_velTruncWeight K).comp continuous_snd).aestronglyMeasurable.mul
        hop_m).pow 2))
  let R : UnitAddTorus (Fin d) → ℝ := fun x ↦
    ε * (∫ v, guoCollisionFreq d γ b v * (velTruncWeight K v * g x v) ^ 2) +
      C_abs * ((∫ v, guoCollisionFreq d γ b v * (g x v) ^ 2) + (∫ v, (g x v) ^ 2))
  have ha : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v, guoCollisionFreq d γ b v * (velTruncWeight K v * g x v) ^ 2) volume :=
    hwK_nu.integral_prod_left
  have hb1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v, guoCollisionFreq d γ b v * (g x v) ^ 2) volume :=
    hg_nu.integral_prod_left
  have hc1 : Integrable (fun x : UnitAddTorus (Fin d) ↦ ∫ v, (g x v) ^ 2) volume :=
    hg_sq.integral_prod_left
  have hR_int : Integrable R volume :=
    ((ha.const_mul ε).add ((hb1.add hc1).const_mul C_abs))
  have hvel_ae : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun v ↦ F (x, v)) volume ∧ (∫ v, ‖F (x, v)‖) ≤ R x := by
    filter_upwards [hg_nu.prod_right_ae, hg_sq.prod_right_ae] with x hx_nu hx_sq
    have hx_gm : guoNuMem d γ b (g x) :=
      ⟨(hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable, hx_nu⟩
    obtain ⟨hIx, hBx⟩ := hvel x hx_gm hx_sq
    refine ⟨hIx, ?_⟩
    rw [integral_congr_ae (.of_forall fun v ↦ Real.norm_of_nonneg (hF_nn (x, v)))]
    exact hBx
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_m]
    refine ⟨hvel_ae.mono fun _ hx ↦ hx.1, ?_⟩
    have hm_norm : AEStronglyMeasurable
        (fun x : UnitAddTorus (Fin d) ↦ ∫ v, ‖F (x, v)‖) volume :=
      AEStronglyMeasurable.integral_prod_right' hF_m.norm
    refine hR_int.mono' hm_norm (hvel_ae.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hx.2
  refine ⟨hF_int, hwK_nu, ?_⟩
  have hprod_le : (∫ x : UnitAddTorus (Fin d), ∫ v, F (x, v)) ≤
      ∫ x : UnitAddTorus (Fin d), R x :=
    integral_mono_ae hF_int.integral_prod_left hR_int (hvel_ae.mono fun x hx ↦ by
      have heq : (∫ v, F (x, v)) = ∫ v, ‖F (x, v)‖ :=
        integral_congr_ae (.of_forall fun v ↦ (Real.norm_of_nonneg (hF_nn (x, v))).symm)
      dsimp only
      rw [heq]
      exact hx.2)
  have hLHS_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), F q) =
      ∫ x : UnitAddTorus (Fin d), ∫ v, F (x, v) := by
    rw [Measure.volume_eq_prod, integral_prod _ hF_int]
  have hR_eq : (∫ x : UnitAddTorus (Fin d), R x) =
      ε * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (velTruncWeight K q.2 * g q.1 q.2) ^ 2) +
        C_abs * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (g q.1 q.2) ^ 2) +
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (g q.1 q.2) ^ 2)) := by
    dsimp only [R]
    have hadd1 := integral_add (ha.const_mul ε) ((hb1.add hc1).const_mul C_abs)
    have hadd2 := integral_add hb1 hc1
    have hcm1 : (∫ x : UnitAddTorus (Fin d),
        ε * ∫ v, guoCollisionFreq d γ b v * (velTruncWeight K v * g x v) ^ 2) =
        ε * ∫ x : UnitAddTorus (Fin d),
          ∫ v, guoCollisionFreq d γ b v * (velTruncWeight K v * g x v) ^ 2 :=
      integral_const_mul _ _
    have hcm2 : (∫ x : UnitAddTorus (Fin d),
        C_abs * ((∫ v, guoCollisionFreq d γ b v * (g x v) ^ 2) + ∫ v, (g x v) ^ 2)) =
        C_abs * ∫ x : UnitAddTorus (Fin d),
          ((∫ v, guoCollisionFreq d γ b v * (g x v) ^ 2) + ∫ v, (g x v) ^ 2) :=
      integral_const_mul _ _
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hcm1, hcm2, hadd2,
      ← integral_prod _ hwK_nu, ← integral_prod _ hg_nu, ← integral_prod _ hg_sq,
      ← Measure.volume_eq_prod]
  exact hLHS_eq.trans_le (hprod_le.trans_eq hR_eq)

lemma continuous_guoKSplit_phase' {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasQMDecay d f₂)
    {W : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_bd : HasPhaseBoundedDerivs d 0 W) (hW_vel : ∀ x, HasBoundedVelDerivs d (W x)) :
    Continuous (Function.uncurry fun x v ↦ guoKSplit d γ b f₁ f₂ (W x) v) := by
  have hW_c : Continuous (fun p : Unit × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      W p.2.1 p.2.2) := hW_bd.1.continuous.comp continuous_snd
  obtain ⟨MW, hMW_nn, hMW⟩ := hW_bd.2 0 0 (by simp)
  have hW_b : ∀ (_ : Unit) x v, |W x v| ≤ MW := fun _ x v ↦ by
    simpa [phasePartialDeriv_zero_zero] using hMW x v
  have hf2_bd := hasBoundedVelDerivs_of_hasQMDecay hf₂
  obtain ⟨M2, hM2_nn, hM2⟩ := hf2_bd.2 0
  have hf2_c : Continuous (fun p : Unit × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f₂ p.2.2) := hf₂.1.continuous.comp (continuous_snd.comp continuous_snd)
  have hf2_b : ∀ (_ : Unit) (_ : UnitAddTorus (Fin d)) v, |f₂ v| ≤ M2 := fun _ _ v ↦ by
    simpa [velOnlyMultiDeriv_zero] using hM2 v
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) :=
    fun w uω ↦ w - (inner ℝ w uω) • uω
  let b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) :=
    fun w uω ↦ (inner ℝ w uω) • uω
  have ha_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2) :=
    continuous_fst.sub ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul
      continuous_snd)
  have hb_c : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2) :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).smul continuous_snd
  have hθ_m : Measurable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) := measurable_const
  have hθ_b : ∀ w : EuclideanSpace ℝ (Fin d), |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hcg := continuous_guoGammaPhaseShiftOp_param (P := Unit) hd hγ₀ hγ₁
    (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
    hθ_m hθ_b ha_c hb_c hf₁ hf2_c hW_c hM2_nn hMW_nn hf2_b hW_b
  have hcs := continuous_guoGammaPhaseShiftOp_param (P := Unit) hd hγ₀ hγ₁
    (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb)
    hθ_m hθ_b hb_c ha_c hf₁ hf2_c hW_c hM2_nn hMW_nn hf2_b hW_b
  have hc1 := continuous_guoK1Split_param (P := Unit) hγ₀ hγ₁ b hf₁ hf₂ hW_c hMW_nn hW_b
  have heq : (Function.uncurry fun x v ↦ guoKSplit d γ b f₁ f₂ (W x) v) =
      fun q ↦ (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) a b₀
          f₁ (fun _ w ↦ f₂ w) W q.1 q.2 +
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (fun _ ↦ 1) b₀ a
          f₁ (fun _ w ↦ f₂ w) W q.1 q.2 -
        guoK1Split d γ b f₁ f₂ (W q.1) q.2) := by
    ext q
    dsimp only [Function.uncurry]
    have hWq_bd : HasBoundedVelDerivs d (W q.1) := hW_vel q.1
    rw [guoKSplit_def,
      guoK2GainSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
        (symCutoffProfile_integrableOn hb) hf₁ hf2_bd hWq_bd,
      guoK2StarSplit_eq_guoTripleShiftOp hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
        (symCutoffProfile_integrableOn hb) hf₁ hf2_bd hWq_bd]
    simp only [guoGammaPhaseShiftOp_def, guoTripleShiftOp_def, mul_one, a, b₀]
  rw [heq]
  have hp_emb : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((() : Unit), q)) := continuous_const.prodMk continuous_id
  exact ((hcg.comp hp_emb).add (hcs.comp hp_emb)).sub (hc1.comp hp_emb)

private lemma two_mul_le_weighted_sq {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) (a b : ℝ) :
    2 * a * b ≤ η * ν * a ^ 2 + (η * ν)⁻¹ * b ^ 2 := by
  have h1 : 0 < η * ν := mul_pos hη hν
  have hs : 0 ≤ (Real.sqrt (η * ν) * a - (1 / Real.sqrt (η * ν)) * b) ^ 2 := sq_nonneg _
  have hsp : Real.sqrt (η * ν) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq : Real.sqrt (η * ν) ^ 2 = η * ν := Real.sq_sqrt h1.le
  have hid : (Real.sqrt (η * ν) * a - (1 / Real.sqrt (η * ν)) * b) ^ 2 =
      η * ν * a ^ 2 + (η * ν)⁻¹ * b ^ 2 - 2 * a * b := by
    calc (Real.sqrt (η * ν) * a - (1 / Real.sqrt (η * ν)) * b) ^ 2
        = Real.sqrt (η * ν) ^ 2 * a ^ 2 -
            2 * (Real.sqrt (η * ν) * (1 / Real.sqrt (η * ν))) * a * b +
            (1 / Real.sqrt (η * ν) ^ 2) * b ^ 2 := by ring
      _ = η * ν * a ^ 2 - 2 * 1 * a * b + (η * ν)⁻¹ * b ^ 2 := by
            rw [hsq, mul_one_div_cancel hsp, one_div]
      _ = η * ν * a ^ 2 + (η * ν)⁻¹ * b ^ 2 - 2 * a * b := by ring
  linarith

private lemma nu_comm_sum_weighted_sq {ι : Type*} (S : Finset ι) (c C_ν dν val : ι → ℝ)
    {ν W wK φ0 : ℝ} (hν : 0 < ν) (hW_nn : 0 ≤ W) (hW_le : W ≤ wK)
    (hCν : ∀ p, |dν p| ≤ C_ν p * ν) :
    -2 * W ^ 2 * φ0 * (∑ p ∈ S, c p * dν p * val p) ≤
      (1 / 8 : ℝ) * (ν * (W * φ0) ^ 2) +
        ∑ p ∈ S, (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) *
          (ν * (wK * val p) ^ 2) := by
  have hneg : -2 * W ^ 2 * φ0 * (∑ p ∈ S, c p * dν p * val p) =
      ∑ p ∈ S, 2 * (W * φ0) * (-(c p * dν p) * W * val p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
  rw [hneg]
  have hSc_pos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  have hle_each : ∀ p ∈ S,
      2 * (W * φ0) * (-(c p * dν p) * W * val p) ≤
        (1 / (8 * ((S.card : ℝ) + 1))) * (ν * (W * φ0) ^ 2) +
          (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) *
            (ν * (wK * val p) ^ 2) := fun p _ ↦ by
    have hcs := two_mul_le_weighted_sq (η := 1 / (8 * ((S.card : ℝ) + 1))) (ν := ν)
      (by positivity) hν (W * φ0) (-(c p * dν p) * W * val p)
    have hinv : ((1 / (8 * ((S.card : ℝ) + 1))) * ν)⁻¹ =
        8 * ((S.card : ℝ) + 1) * ν⁻¹ := by
      field_simp [hSc_pos.ne', hν.ne']
    have hbd1 : |c p * dν p| ≤ (|c p| * C_ν p) * ν := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCν p) (abs_nonneg _)
    have hsq1 : (-(c p * dν p)) ^ 2 ≤ (|c p| * C_ν p) ^ 2 * ν ^ 2 := by
      rw [neg_sq, ← sq_abs (c p * dν p), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd1 2
    have hWsq : W ^ 2 ≤ wK ^ 2 := pow_le_pow_left₀ hW_nn hW_le 2
    have h2 : ((1 / (8 * ((S.card : ℝ) + 1))) * ν)⁻¹ * (-(c p * dν p) * W * val p) ^ 2 ≤
        (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) * (ν * (wK * val p) ^ 2) := by
      rw [hinv]
      have heq1 : (-(c p * dν p) * W * val p) ^ 2 =
          (-(c p * dν p)) ^ 2 * (W ^ 2 * (val p) ^ 2) := by ring
      rw [heq1]
      have hstep1 : 8 * ((S.card : ℝ) + 1) * ν⁻¹ *
            ((-(c p * dν p)) ^ 2 * (W ^ 2 * (val p) ^ 2)) ≤
          8 * ((S.card : ℝ) + 1) * ν⁻¹ *
            (((|c p| * C_ν p) ^ 2 * ν ^ 2) * (wK ^ 2 * (val p) ^ 2)) := by
        gcongr
      refine hstep1.trans_eq ?_
      field_simp [hν.ne']
    refine hcs.trans (add_le_add (le_of_eq (by ring)) h2)
  refine (Finset.sum_le_sum hle_each).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  have hcard : (S.card : ℝ) * (1 / (8 * ((S.card : ℝ) + 1))) ≤ 1 / 8 := by
    have : (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hnn : 0 ≤ ν * (W * φ0) ^ 2 := mul_nonneg hν.le (sq_nonneg _)
  nlinarith

private lemma two_mul_list_sum_le (a : ℝ) (L : List ℝ) :
    2 * a * L.sum ≤ (L.length : ℝ) * a ^ 2 + (L.map fun x ↦ x ^ 2).sum := by
  induction L with
  | nil => simp
  | cons b t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have h0 : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    linarith

private lemma sq_list_sum_le_length_mul_sum_sq (L : List ℝ) :
    L.sum ^ 2 ≤ (L.length : ℝ) * (L.map fun x ↦ x ^ 2).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have h := two_mul_list_sum_le a t
    nlinarith

private lemma integrable_list_sum {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (L : List α) (f : α → X → ℝ) (hf : ∀ t ∈ L, Integrable (f t) μ) :
    Integrable (fun x ↦ (L.map fun t ↦ f t x).sum) μ := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact integrable_zero _ _ _
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf hd (List.mem_cons_self ..)).add (ih fun t ht ↦ hf t (List.mem_cons_of_mem _ ht))

private lemma integral_list_sum {α X : Type*} [MeasurableSpace X] {μ : Measure X}
    (L : List α) (f : α → X → ℝ) (hf : ∀ t ∈ L, Integrable (f t) μ) :
    (∫ x, (L.map fun t ↦ f t x).sum ∂μ) = (L.map fun t ↦ ∫ x, f t x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hf hd (List.mem_cons_self ..))
      (integrable_list_sum tl f fun t ht ↦ hf t (List.mem_cons_of_mem _ ht)),
      ih fun t ht ↦ hf t (List.mem_cons_of_mem _ ht)]

private lemma sum_add_pi_single_sub_le {d M : ℕ} {α β : Fin d → ℕ}
    (hαβ : ∑ i, α i + ∑ i, β i ≤ M) {i : Fin d} (hbi : β i ≠ 0) :
    ∑ k, (α + Pi.single i (1 : ℕ) : Fin d → ℕ) k +
      ∑ k, (fun k ↦ if k = i then β k - 1 else β k) k ≤ M := by
  have hs1 : ∑ k : Fin d, (α + Pi.single i (1 : ℕ) : Fin d → ℕ) k =
      ∑ k : Fin d, α k + 1 := by
    have heq : (fun k : Fin d ↦ (α + Pi.single i (1 : ℕ) : Fin d → ℕ) k) =
        fun k ↦ α k + (Pi.single i (1 : ℕ) : Fin d → ℕ) k := rfl
    rw [heq, Finset.sum_add_distrib]
    simp [Pi.single_apply]
  have hs2 : ∑ k : Fin d, (if k = i then β k - 1 else β k) + 1 = ∑ k : Fin d, β k := by
    have h1 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun k ↦ if k = i then β k - 1 else β k) (Finset.mem_univ i)
    have hrest : ∑ k ∈ Finset.univ.erase i, (if k = i then β k - 1 else β k) =
        ∑ k ∈ Finset.univ.erase i, β k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    simp only [↓reduceIte] at h2
    have hbi_pos : 1 ≤ β i := Nat.one_le_iff_ne_zero.mpr hbi
    omega
  change ∑ k : Fin d, (α + Pi.single i (1 : ℕ) : Fin d → ℕ) k +
      ∑ k : Fin d, (if k = i then β k - 1 else β k) ≤ M
  omega

private lemma integral_add5 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f1 f2 f3 f4 f5 : X → ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) :
    (∫ x, f1 x + f2 x + f3 x + f4 x + f5 x ∂μ) =
      (∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) + (∫ x, f3 x ∂μ) +
        (∫ x, f4 x ∂μ) + (∫ x, f5 x ∂μ) := by
  have heq5 := integral_add (f := fun x ↦ f1 x + f2 x + f3 x + f4 x)
    (((h1.add h2).add h3).add h4) h5
  have heq4 := integral_add (f := fun x ↦ f1 x + f2 x + f3 x) ((h1.add h2).add h3) h4
  have heq3 := integral_add (f := fun x ↦ f1 x + f2 x) (h1.add h2) h3
  have heq2 := integral_add h1 h2
  linarith [heq5, heq4, heq3, heq2]

private lemma weighted_cs_one_eighth {ν W wK : ℝ} (hν : 0 < ν) (hW0 : 0 ≤ W) (hWw : W ≤ wK)
    (φ Y : ℝ) :
    2 * W ^ 2 * φ * Y ≤
      (1 / 8 : ℝ) * (ν * (W * φ) ^ 2) + 8 * (ν⁻¹ * (wK * Y) ^ 2) := by
  have hcs := two_mul_le_weighted_sq (η := 1 / 8) (ν := ν) (by norm_num) hν (W * φ) (W * Y)
  have heq1 : 2 * W ^ 2 * φ * Y = 2 * (W * φ) * (W * Y) := by ring
  have hWsq : (W * Y) ^ 2 ≤ (wK * Y) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW0 hWw 2) (sq_nonneg _)
  have hinv : ((1 / 8 : ℝ) * ν)⁻¹ = 8 * ν⁻¹ := by field_simp [hν.ne']
  rw [heq1]
  refine hcs.trans ?_
  have h1 : (1 / 8 : ℝ) * ν * (W * φ) ^ 2 = (1 / 8 : ℝ) * (ν * (W * φ) ^ 2) := by ring
  rw [hinv, h1, mul_assoc (8 : ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hWsq (inv_nonneg.mpr hν.le)) (by norm_num))

private lemma velRadCutoff_tr_pt_le {d : ℕ} (hd_pos : (0 : ℝ) < d)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {ν W wK φ0 : ℝ} (hν_low : ν₀ ≤ ν) (hW0 : 0 ≤ W) (hWw : W ≤ wK)
    (β : Fin d → ℕ) (D : Fin d → ℝ) :
    -2 * W ^ 2 * φ0 * (∑ i : Fin d, (β i : ℝ) * D i) ≤
      (1 / 8 : ℝ) * (ν * (W * φ0) ^ 2) +
        ∑ i : Fin d, (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 * (wK * D i) ^ 2 := by
  have hle_each : ∀ i : Fin d,
      2 * (W * φ0) * (-(β i : ℝ) * W * D i) ≤
      (1 / (8 * (d : ℝ))) * (ν * (W * φ0) ^ 2) +
        (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 * (wK * D i) ^ 2 := fun i ↦ by
    have hcs := two_mul_le_weighted_sq (η := 1 / (8 * (d : ℝ))) (ν := ν₀)
      (by positivity) hν₀ (W * φ0) (-(β i : ℝ) * W * D i)
    have h1 : (1 / (8 * (d : ℝ))) * ν₀ * (W * φ0) ^ 2 ≤
        (1 / (8 * (d : ℝ))) * (ν * (W * φ0) ^ 2) := by
      rw [mul_assoc (1 / (8 * (d : ℝ)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hν_low (sq_nonneg (W * φ0))) (by positivity)
    have hWsq : W ^ 2 ≤ wK ^ 2 := pow_le_pow_left₀ hW0 hWw 2
    have hinv : ((1 / (8 * (d : ℝ))) * ν₀)⁻¹ = 8 * (d : ℝ) / ν₀ := by
      field_simp [hd_pos.ne', hν₀.ne']
    have h2 : ((1 / (8 * (d : ℝ))) * ν₀)⁻¹ * (-(β i : ℝ) * W * D i) ^ 2 ≤
        (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 * (wK * D i) ^ 2 := by
      rw [hinv, show (-(β i : ℝ) * W * D i) ^ 2 = (β i : ℝ) ^ 2 * W ^ 2 * (D i) ^ 2 by ring,
        show (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 * (wK * D i) ^ 2 =
          (8 * (d : ℝ) / ν₀) * ((β i : ℝ) ^ 2 * wK ^ 2 * (D i) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWsq (sq_nonneg _)) (sq_nonneg _))
        (by positivity)
    exact hcs.trans (add_le_add h1 h2)
  have hsum_le : ∑ i : Fin d, 2 * (W * φ0) * (-(β i : ℝ) * W * D i) ≤
      (1 / 8 : ℝ) * (ν * (W * φ0) ^ 2) +
        ∑ i : Fin d, (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 * (wK * D i) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ hle_each i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    field_simp [hd_pos.ne']
  have hneg : -2 * W ^ 2 * φ0 * (∑ i : Fin d, (β i : ℝ) * D i) =
      ∑ i : Fin d, 2 * (W * φ0) * (-(β i : ℝ) * W * D i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hneg]
  exact hsum_le

private lemma integral_le_add5_of_pointwise {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G f1 f2 f3 f4 f5 : X → ℝ}
    (hG : Integrable G μ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (h5 : Integrable f5 μ)
    (hpt : ∀ q, G q ≤ f1 q + f2 q + f3 q + f4 q + f5 q) :
    (∫ q, G q ∂μ) ≤
      (∫ q, f1 q ∂μ) + (∫ q, f2 q ∂μ) + (∫ q, f3 q ∂μ) +
        (∫ q, f4 q ∂μ) + (∫ q, f5 q ∂μ) :=
  (integral_mono hG ((((h1.add h2).add h3).add h4).add h5) hpt).trans_eq
    (integral_add5 h1 h2 h3 h4 h5)

private lemma integral_sq_phasePartialDeriv_le_velTruncPhaseNormSq {d M : ℕ}
    {K : ℝ} (hK : 1 ≤ K)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    {α' β' : Fin d → ℕ} (hord : ∑ i, α' i + ∑ i, β' i ≤ M) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α' β' H q.1 q.2) ^ 2) ≤ velTruncPhaseNormSq d M K H := by
  have h1_int := integrable_sq_phasePartialDeriv_of_enorm hH_sm.of_infty (hH_fin M) hord
  have h2_int := integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm
    hK hH_sm hH_fin hord
  have hle_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α' β' H q.1 q.2) ^ 2 ≤
        (velTruncWeight K q.2 * phasePartialDeriv α' β' H q.1 q.2) ^ 2 := fun q ↦ by
    have h1K : 1 ≤ velTruncWeight K q.2 := one_le_velTruncWeight hK q.2
    have hsq : (1 : ℝ) ≤ (velTruncWeight K q.2) ^ 2 := one_le_pow₀ h1K
    calc (phasePartialDeriv α' β' H q.1 q.2) ^ 2
        = 1 * (phasePartialDeriv α' β' H q.1 q.2) ^ 2 := (one_mul _).symm
      _ ≤ (velTruncWeight K q.2) ^ 2 * (phasePartialDeriv α' β' H q.1 q.2) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (velTruncWeight K q.2 * phasePartialDeriv α' β' H q.1 q.2) ^ 2 := (mul_pow _ _ _).symm
  have hm := integral_mono h1_int h2_int hle_pt
  rw [← Measure.volume_eq_prod] at hm
  exact hm.trans (integral_velTruncWeight_mul_sq_le_phase K hord)

private lemma velRadCutoff_deriv_p4_le {d M : ℕ} {γ : ℝ} {b : ℝ → ℝ}
    (hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v)
    {α β : Fin d → ℕ} (hαβ : ∑ i, α i + ∑ i, β i ≤ M)
    {L_K : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))}
    (hL_K_lt : ∀ t ∈ L_K, ∑ i, t.2.2 i < ∑ i, β i)
    {C_Ksub : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    (hCKsub_nn : ∀ t, 0 ≤ C_Ksub t)
    {K : ℝ} (hK : 1 ≤ K)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (F_low : ℝ) (hF_low_def : F_low =
      ∑ p ∈ (phaseMultiIndices d M).filter (fun p ↦ ∑ i, p.2 i < ∑ i, β i),
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
    (hKsub_bd : ∀ t ∈ L_K,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) ≤
        1 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2) +
          C_Ksub t * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2) +
            (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2))) :
    8 * (L_K.length : ℝ) * (L_K.map fun t ↦
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum ≤
      (8 * (L_K.length : ℝ) * (L_K.length : ℝ)) * F_low +
        (8 * (L_K.length : ℝ) * (L_K.map C_Ksub).sum) * phaseNuNormSq d γ b M H +
        (8 * (L_K.length : ℝ) * (L_K.map C_Ksub).sum) * velTruncPhaseNormSq d M K H := by
  have hterm_bd : ∀ t ∈ L_K,
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) ≤
        F_low + C_Ksub t * (phaseNuNormSq d γ b M H + velTruncPhaseNormSq d M K H) := by
    intro t ht
    have hlt := hL_K_lt t ht
    have hord_t : ∑ i, α i + ∑ i, t.2.2 i ≤ M := by omega
    have h1 := hKsub_bd t ht
    have hlow : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2) ≤ F_low := by
      rw [hF_low_def]
      exact Finset.single_le_sum
        (s := (phaseMultiIndices d M).filter (fun r ↦ ∑ i, r.2 i < ∑ i, β i))
        (a := (α, t.2.2))
        (f := fun r ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv r.1 r.2 H q.1 q.2) ^ 2)
        (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
        (Finset.mem_filter.mpr ⟨mem_phaseMultiIndices.mpr hord_t, hlt⟩)
    have hnu_t : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2) ≤
        phaseNuNormSq d γ b M H := by
      rw [phaseNuNormSq_def]
      exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := (α, t.2.2))
        (f := fun r ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv r.1 r.2 H q.1 q.2) ^ 2)
        (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
        (mem_phaseMultiIndices.mpr hord_t)
    have hsq_t :=
      integral_sq_phasePartialDeriv_le_velTruncPhaseNormSq hK hH_sm hH_fin hord_t
    have hmul_c := mul_le_mul_of_nonneg_left (add_le_add hnu_t hsq_t) (hCKsub_nn t)
    linarith only [h1, hlow, hmul_c]
  have hsum_bd : (L_K.map fun t ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum ≤
      (L_K.length : ℝ) * F_low +
        (L_K.map C_Ksub).sum * (phaseNuNormSq d γ b M H + velTruncPhaseNormSq d M K H) := by
    have h1 : (L_K.map fun t ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum ≤
        (L_K.map fun t ↦ F_low +
          C_Ksub t * (phaseNuNormSq d γ b M H + velTruncPhaseNormSq d M K H)).sum :=
      List.sum_le_sum hterm_bd
    have hsplit_eq : ∀ M' : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)),
        (M'.map fun t ↦ F_low +
          C_Ksub t * (phaseNuNormSq d γ b M H + velTruncPhaseNormSq d M K H)).sum =
        (M'.length : ℝ) * F_low +
          (M'.map C_Ksub).sum *
            (phaseNuNormSq d γ b M H + velTruncPhaseNormSq d M K H) := by
      intro M'
      induction M' with
      | nil => simp
      | cons hdM tlM ihM =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ihM]
        ring
    exact h1.trans_eq (hsplit_eq L_K)
  have hmul := mul_le_mul_of_nonneg_left hsum_bd
    (by positivity : 0 ≤ 8 * (L_K.length : ℝ))
  refine hmul.trans_eq ?_
  ring

private lemma velRadCutoff_deriv_rhs_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) {R : ℝ}
    (S : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
    (c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (L_K : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)))
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hν_pt : ∀ x v, phasePartialDeriv α β
        (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v =
      guoCollisionFreq d γ b v * phasePartialDeriv α β H x v +
        ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          phasePartialDeriv α p.2 H x v)
    (hK_pt : ∀ x v, phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v =
      guoLinearK d γ b (phasePartialDeriv α β H x) v +
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H x) v).sum) :
    ∀ x v, phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) H) x v =
      -(transportOp (phasePartialDeriv α β H) x v + ∑ i : Fin d, (β i : ℝ) *
        phasePartialDeriv (α + Pi.single i 1)
          (fun k ↦ if k = i then β k - 1 else β k) H x v) -
      (guoCollisionFreq d γ b v * phasePartialDeriv α β H x v +
        ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          phasePartialDeriv α p.2 H x v -
        (guoLinearK d γ b (phasePartialDeriv α β H x) v +
          (L_K.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H x) v).sum)) +
      phasePartialDeriv α β
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) x v := by
  intro x v
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hH_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k H :=
    fun k ↦ hasPhaseBoundedDerivs_of_infty hH_sm hH_fin k
  have hpde := congrFun (congrFun (phasePartialDeriv_guoPdeRhs_eq hd hγ₀ hγ₁ hb
    hth_m hth_bd α β hH_sm hH_bdd) x) v
  have htr := congrFun (congrFun (phasePartialDeriv_transportOp α β (hH_sm.of_infty)) x) v
  have hL_pt : phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (H y) w) x v =
      phasePartialDeriv α β (fun y w ↦ guoCollisionFreq d γ b w * H y w) x v -
        phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v := by
    have heqL : (fun y w ↦ guoLinearL d γ b (H y) w) =
        (fun y w ↦ guoCollisionFreq d γ b w * H y w) -
          (fun y w ↦ guoLinearK d γ b (H y) w) := by
      ext y w
      dsimp only [Pi.sub_apply]
      have hk := guoLinearK_eq_nu_mul_sub_L d γ b (H y) w
      linarith
    have hν_sm : IsPhaseSmooth d (∑ i, α i + ∑ i, β i : ℕ)
        (fun _ w ↦ guoCollisionFreq d γ b w) :=
      fun _ ↦ ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
        (by exact_mod_cast le_top)).comp contDiff_snd
    have h1 : IsPhaseSmooth d (∑ i, α i + ∑ i, β i : ℕ)
        (fun y w ↦ guoCollisionFreq d γ b w * H y w) :=
      hν_sm.mul hH_sm.of_infty
    have h2 : IsPhaseSmooth d (∑ i, α i + ∑ i, β i : ℕ)
        (fun y w ↦ guoLinearK d γ b (H y) w) :=
      (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hH_sm hH_fin).of_infty
    rw [heqL, phasePartialDeriv_sub α β h1 h2]
    rfl
  rw [hpde, htr, hL_pt, hν_pt x v, hK_pt x v]

private lemma velRadCutoff_deriv_ktop_p3 {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ M)
    {C_Ktop : ℝ} (hCKtop_nn : 0 ≤ C_Ktop)
    (hCKtop : ∀ {K : ℝ}, 1 ≤ K →
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg : ℝ}, 0 ≤ Mg → Measurable g →
        (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
        Integrable (fun w ↦ (g w) ^ 2) volume →
        Integrable (fun w ↦ (guoCollisionFreq d γ b w)⁻¹ *
          (velTruncWeight K w * guoLinearK d γ b g w) ^ 2) volume ∧
        (∫ w, (guoCollisionFreq d γ b w)⁻¹ *
            (velTruncWeight K w * guoLinearK d γ b g w) ^ 2) ≤
          (1 / 64 : ℝ) * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            C_Ktop * (guoNuNormSq d γ b g + (∫ w, (g w) ^ 2)))
    {K : ℝ} (hK : 1 ≤ K)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hH_nu : HasPhaseNuNorm d γ b M H) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      8 * ((guoCollisionFreq d γ b q.2)⁻¹ *
        (velTruncWeight K q.2 * guoLinearK d γ b (phasePartialDeriv α β H q.1) q.2) ^ 2))
      (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      8 * ((guoCollisionFreq d γ b q.2)⁻¹ *
        (velTruncWeight K q.2 * guoLinearK d γ b (phasePartialDeriv α β H q.1) q.2) ^ 2)) ≤
      (1 / 4 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv α β H q.1 q.2) ^ 2) +
        (8 * C_Ktop) * phaseNuNormSq d γ b M H +
        (8 * C_Ktop) * velTruncPhaseNormSq d M K H := by
  let φ := phasePartialDeriv α β H
  have hH_bdd : ∀ k : ℕ, HasPhaseBoundedDerivs d k H :=
    fun k ↦ hasPhaseBoundedDerivs_of_infty hH_sm hH_fin k
  have hφ_sm : IsPhaseSmooth d 1 φ := IsPhaseSmooth.phasePartialDeriv_smooth α β hH_sm.of_infty
  have hφ_bd : HasPhaseBoundedDerivs d 0 φ := (hH_bdd _).phasePartialDeriv_bdd α β
  have hK_c : Continuous (Function.uncurry fun x v ↦ guoLinearK d γ b (φ x) v) :=
    (isPhaseSmooth_guoLinearK hd hγ₀ hγ₁ hb 0 hφ_bd).continuous
  have hφ_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) (volume.prod volume) :=
    hH_nu (α, β) (mem_phaseMultiIndices.mpr hαβ)
  have hφ_sq : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 q.2) ^ 2) (volume.prod volume) :=
    integrable_sq_phasePartialDeriv_of_enorm hH_sm.of_infty (hH_fin M) hαβ
  have hKtop_lift :=
    phase_velTruncWeight_inv_nu_lift hd hγ₀ hγ₁ hb hK hK_c.aestronglyMeasurable
      hφ_sm.continuous hφ_nu hφ_sq fun x hx_gm hx_sq ↦ by
        obtain ⟨Mg, hMg_nn, hMg⟩ := hφ_bd.2 0 0 (by simp)
        exact hCKtop hK hMg_nn (hφ_sm.continuous.comp
          (continuous_const.prodMk continuous_id)).measurable
          (fun w ↦ by simpa [phasePartialDeriv_zero_zero] using hMg x w) hx_gm hx_sq
  refine ⟨hKtop_lift.1.const_mul 8, ?_⟩
  rw [integral_const_mul]
  have hnu_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) ≤ phaseNuNormSq d γ b M H := by
    rw [phaseNuNormSq_def]
    exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := (α, β))
      (f := fun p ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
      (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
      (mem_phaseMultiIndices.mpr hαβ)
  have hsq_le := integral_sq_phasePartialDeriv_le_velTruncPhaseNormSq hK hH_sm hH_fin hαβ
  have hmul1 : 8 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ *
          (velTruncWeight K q.2 * guoLinearK d γ b (φ q.1) q.2) ^ 2) ≤
      8 * ((1 / 64 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (velTruncWeight K q.2 * φ q.1 q.2) ^ 2) +
        C_Ktop * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) +
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (φ q.1 q.2) ^ 2))) :=
    mul_le_mul_of_nonneg_left hKtop_lift.2.2 (by norm_num)
  have hmul2 : C_Ktop * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) +
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (φ q.1 q.2) ^ 2)) ≤
      C_Ktop * (phaseNuNormSq d γ b M H + velTruncPhaseNormSq d M K H) :=
    mul_le_mul_of_nonneg_left (add_le_add hnu_le hsq_le) hCKtop_nn
  have hnn_phi : 0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (velTruncWeight K q.2 * φ q.1 q.2) ^ 2 :=
    integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _)
  linarith only [hmul1, hmul2, hnn_phi]

private lemma velRadCutoff_deriv_ksub_term {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ M)
    (t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) (hlt : ∑ i, t.2.2 i < ∑ i, β i)
    (cK : ℝ)
    (hcK : ∀ {K : ℝ}, 1 ≤ K →
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg : ℝ}, 0 ≤ Mg → Measurable g →
        (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g → Integrable (fun w ↦ (g w) ^ 2) volume →
        Integrable (fun w ↦ (guoCollisionFreq d γ b w)⁻¹ *
          (velTruncWeight K w * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            g w) ^ 2) volume ∧
        (∫ w, (guoCollisionFreq d γ b w)⁻¹ *
          (velTruncWeight K w * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            g w) ^ 2) ≤
          1 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            cK * (guoNuNormSq d γ b g + (∫ w, (g w) ^ 2)))
    {K : ℝ} (hK : 1 ≤ K)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hH_nu : HasPhaseNuNorm d γ b M H) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) (volume.prod volume) ∧
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 *
        (velTruncWeight K q.2 * phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2)
      (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) ≤
      1 * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2) +
        cK * ((∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2) +
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2)) := by
  have hord_t : ∑ i, α i + ∑ i, t.2.2 i ≤ M := by omega
  let φ := phasePartialDeriv α t.2.2 H
  have hg_bd : HasPhaseBoundedDerivs d 0 φ :=
    (hasPhaseBoundedDerivs_of_infty hH_sm hH_fin _).phasePartialDeriv_bdd α t.2.2
  have hQM := hasQMDecay_sqrt_standardMaxwellian d
  have hsplit_c : Continuous (Function.uncurry fun x v ↦ guoKSplit d γ b
      (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (φ x) v) :=
    continuous_guoKSplit_phase' hd hγ₀ hγ₁ hb (hQM.velOnlyMultiDeriv t.1)
      (hQM.velOnlyMultiDeriv t.2.1) hg_bd
      (fun x ↦ hasBoundedVelDerivs_phasePartialDeriv hH_sm hH_fin α t.2.2 x)
  have hg_sm : IsPhaseSmooth d 0 φ :=
    IsPhaseSmooth.phasePartialDeriv_smooth α t.2.2 hH_sm.of_infty
  have hg_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (φ q.1 q.2) ^ 2) (volume.prod volume) :=
    hH_nu (α, t.2.2) (mem_phaseMultiIndices.mpr hord_t)
  have hg_sq : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 q.2) ^ 2) (volume.prod volume) :=
    integrable_sq_phasePartialDeriv_of_enorm hH_sm.of_infty (hH_fin M) hord_t
  have hres := phase_velTruncWeight_inv_nu_lift hd hγ₀ hγ₁ hb hK hsplit_c.aestronglyMeasurable
    hg_sm.continuous hg_nu hg_sq fun x hx_gm hx_sq ↦ by
      obtain ⟨Mg, hMg_nn, hMg⟩ := hg_bd.2 0 0 (by simp)
      exact hcK hK hMg_nn (hg_sm.continuous.comp
        (continuous_const.prodMk continuous_id)).measurable
        (fun w ↦ by simpa [phasePartialDeriv_zero_zero] using hMg x w) hx_gm hx_sq
  exact ⟨hres.1, hres.2.1, hres.2.2⟩

private lemma velRadCutoff_deriv_ksub_p4 {d M : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ M)
    (L_K : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)))
    (hL_K_lt : ∀ t ∈ L_K, ∑ i, t.2.2 i < ∑ i, β i)
    (C_Ksub : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (hCKsub_nn : ∀ t, 0 ≤ C_Ksub t)
    (hCKsub : ∀ t {K : ℝ}, 1 ≤ K →
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg : ℝ}, 0 ≤ Mg → Measurable g →
        (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g → Integrable (fun w ↦ (g w) ^ 2) volume →
        Integrable (fun w ↦ (guoCollisionFreq d γ b w)⁻¹ *
          (velTruncWeight K w * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            g w) ^ 2) volume ∧
        (∫ w, (guoCollisionFreq d γ b w)⁻¹ *
          (velTruncWeight K w * guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            g w) ^ 2) ≤
          1 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            C_Ksub t * (guoNuNormSq d γ b g + (∫ w, (g w) ^ 2)))
    {K : ℝ} (hK : 1 ≤ K)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hH_nu : HasPhaseNuNorm d γ b M H) :
    let F_low : ℝ :=
      ∑ p ∈ (phaseMultiIndices d M).filter (fun p ↦ ∑ i, p.2 i < ∑ i, β i),
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      8 * (L_K.length : ℝ) * (L_K.map fun t ↦ (guoCollisionFreq d γ b q.2)⁻¹ *
        (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      8 * (L_K.length : ℝ) * (L_K.map fun t ↦ (guoCollisionFreq d γ b q.2)⁻¹ *
        (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) ≤
      (8 * (L_K.length : ℝ) * (L_K.length : ℝ)) * F_low +
        (8 * (L_K.length : ℝ) * (L_K.map C_Ksub).sum) * phaseNuNormSq d γ b M H +
        (8 * (L_K.length : ℝ) * (L_K.map C_Ksub).sum) * velTruncPhaseNormSq d M K H := by
  intro F_low
  have hint_t : ∀ t ∈ L_K, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) (volume.prod volume) := fun t ht ↦
    (velRadCutoff_deriv_ksub_term hd hγ₀ hγ₁ hb α β hαβ t (hL_K_lt t ht) (C_Ksub t)
      (hCKsub t) hK hH_sm hH_fin hH_nu).1
  have hint : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      8 * (L_K.length : ℝ) * (L_K.map fun t ↦ (guoCollisionFreq d γ b q.2)⁻¹ *
        (velTruncWeight K q.2 * guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) (volume.prod volume) :=
    (integrable_list_sum L_K _ hint_t).const_mul _
  refine ⟨hint, ?_⟩
  have hvol : (volume.prod volume : Measure
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) = volume :=
    (Measure.volume_eq_prod (α := UnitAddTorus (Fin d))
      (β := EuclideanSpace ℝ (Fin d))).symm
  have hls := integral_list_sum L_K
    (fun t (q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (velTruncWeight K q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2)
    (fun t ht ↦ hvol ▸ hint_t t ht)
  rw [integral_const_mul, hls]
  refine velRadCutoff_deriv_p4_le hν_pos hαβ hL_K_lt hCKsub_nn hK hH_sm hH_fin F_low rfl ?_
  intro t ht
  exact (velRadCutoff_deriv_ksub_term hd hγ₀ hγ₁ hb α β hαβ t (hL_K_lt t ht) (C_Ksub t)
    (hCKsub t) hK hH_sm hH_fin hH_nu).2.2

private lemma velRadCutoff_deriv_nu_p2 {d M : ℕ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ}
    (hν_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < guoCollisionFreq d γ b v)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ M)
    (S : Finset ((Fin d → ℕ) × (Fin d → ℕ)))
    (c : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (C_ν : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (hS_lt : ∀ p ∈ S, ∑ i, p.2 i < ∑ i, β i)
    {K : ℝ} (hK : 1 ≤ K)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_nu : HasPhaseNuNorm d γ b M H) :
    let F_low : ℝ :=
      ∑ p ∈ (phaseMultiIndices d M).filter (fun p ↦ ∑ i, p.2 i < ∑ i, β i),
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∑ p ∈ S, (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) *
        (guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv α p.2 H q.1 q.2) ^ 2))
      (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ∑ p ∈ S, (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) *
        (guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv α p.2 H q.1 q.2) ^ 2)) ≤
      (∑ p ∈ S, 8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) * F_low := by
  intro F_low
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hν_term_int : ∀ p ∈ S, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) *
          (guoCollisionFreq d γ b q.2 *
            (velTruncWeight K q.2 * phasePartialDeriv α p.2 H q.1 q.2) ^ 2))
      (volume.prod volume) := fun p hp ↦ by
    have hlt := hS_lt p hp
    have hord_p : ∑ i, α i + ∑ i, p.2 i ≤ M := by omega
    have hnu_p := hH_nu (α, p.2) (mem_phaseMultiIndices.mpr hord_p)
    have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv α p.2 H) :=
      IsPhaseSmooth.phasePartialDeriv_smooth α p.2 hH_sm.of_infty
    have hw_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv α p.2 H q.1 q.2) ^ 2)
        (volume.prod volume) := by
      have hm : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 *
              (velTruncWeight K q.2 * phasePartialDeriv α p.2 H q.1 q.2) ^ 2)
          (volume.prod volume) :=
        ((hν_cont.comp continuous_snd).mul
          ((((continuous_velTruncWeight K).comp continuous_snd).mul hsm_p.continuous).pow 2)
          ).aestronglyMeasurable
      refine (hnu_p.const_mul (K ^ 4)).mono' hm (.of_forall fun q ↦ ?_)
      have h1 := velTruncWeight_le_sq (by linarith : (0 : ℝ) ≤ K) q.2
      have h2 := velTruncWeight_nonneg (d := d) K q.2
      rw [Real.norm_of_nonneg (mul_nonneg (hν_pos q.2).le (sq_nonneg _)), mul_pow]
      calc guoCollisionFreq d γ b q.2 *
            ((velTruncWeight K q.2) ^ 2 * (phasePartialDeriv α p.2 H q.1 q.2) ^ 2)
          ≤ guoCollisionFreq d γ b q.2 *
              ((K ^ 2) ^ 2 * (phasePartialDeriv α p.2 H q.1 q.2) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ h2 h1 2) (sq_nonneg _)) (hν_pos q.2).le
        _ = K ^ 4 * (guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv α p.2 H q.1 q.2) ^ 2) := by ring
    exact hw_nu.const_mul _
  have hvol : (volume.prod volume : Measure
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) = volume :=
    (Measure.volume_eq_prod (α := UnitAddTorus (Fin d))
      (β := EuclideanSpace ℝ (Fin d))).symm
  refine ⟨integrable_finset_sum_macro S hν_term_int, ?_⟩
  rw [integral_finset_sum_macro S fun p hp ↦ hvol ▸ hν_term_int p hp]
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [← Finset.sum_mul])
  rw [integral_const_mul]
  have hlt := hS_lt p hp
  have hmem : (α, p.2) ∈
      (phaseMultiIndices d M).filter (fun r ↦ ∑ i, r.2 i < ∑ i, β i) := by
    rw [Finset.mem_filter, mem_phaseMultiIndices]
    exact ⟨by dsimp; omega, hlt⟩
  have hterm_nn : ∀ r ∈ (phaseMultiIndices d M).filter (fun r ↦ ∑ i, r.2 i < ∑ i, β i),
      0 ≤ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (velTruncWeight K q.2 * phasePartialDeriv r.1 r.2 H q.1 q.2) ^ 2 :=
    fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hterm_nn hmem) (by positivity)

lemma integral_velRadCutoff_velTruncWeight_deriv_bound {d M : ℕ} (hd : 2 ≤ d)
    (hM : d + 2 ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) (hαβ : ∑ i, α i + ∑ i, β i ≤ M)
    {R : ℝ} (hR : 0 < R) {C_HM : ℝ} (hCHM : 0 ≤ C_HM) :
    ∃ C_self C_nu C_low : ℝ, 0 ≤ C_self ∧ 0 ≤ C_nu ∧ 0 ≤ C_low ∧
      ∀ {L K : ℝ}, 0 < L → 1 ≤ K →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ∞ H → (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b M H → phaseNormSq d M H ≤ C_HM →
          let W : EuclideanSpace ℝ (Fin d) → ℝ :=
            fun v ↦ velRadCutoff L v * velTruncWeight K v
          let wK : EuclideanSpace ℝ (Fin d) → ℝ := velTruncWeight K
          let φ := phasePartialDeriv α β H
          (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            2 * (W q.2) ^ 2 * φ q.1 q.2 *
              phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) H) q.1 q.2) +
            (5 / 4 : ℝ) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2 ≤
          ((1 / 4 : ℝ) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (wK q.2 * φ q.1 q.2) ^ 2) +
            C_self * velTruncPhaseNormSq d M K H +
            C_nu * phaseNuNormSq d γ b M H +
            C_low * ∑ p ∈ (phaseMultiIndices d M).filter (fun p ↦ ∑ i, p.2 i < ∑ i, β i),
              ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b q.2 *
                  (wK q.2 * phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 := by
  obtain ⟨ν₀, _, hν₀, _, hbdν⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_low : ∀ v, ν₀ ≤ guoCollisionFreq d γ b v := fun v ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
      Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
    calc ν₀ = ν₀ * 1 := (mul_one _).symm
      _ ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_left h1 hν₀.le
      _ ≤ guoCollisionFreq d γ b v := (hbdν v).1
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := fun v ↦ lt_of_lt_of_le hν₀ (hν_low v)
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  obtain ⟨S, c, hS_lt, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α β
  choose C_ν hCν_nn hCν_bd using fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    exists_velOnlyMultiDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb p.1
  obtain ⟨L_K, _, hL_K_lt, _, hL_K⟩ :=
    exists_phasePartialDeriv_guoLinearK_comm_bound hd hγ₀ hγ₁ hb β
  obtain ⟨C_Ktop, hCKtop_nn, hCKtop⟩ :=
    exists_velTruncWeight_guoLinearK_absorb hd hγ₀ hγ₁ hb (ε := 1 / 64) (by norm_num)
  choose C_Ksub hCKsub_nn hCKsub using
    fun t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ) ↦
      exists_velTruncWeight_guoKSplit_sqrtM_deriv_absorb hd hγ₀ hγ₁ hb t.1 t.2.1
        (ε := 1) one_pos
  obtain ⟨C_Γ, hCΓ_nn, hCΓ⟩ :=
    exists_velTruncWeight_guoGamma_thetaR_phase_nuInv_le hd hM hγ₀ hγ₁ hb α β hαβ
  let C_tr : ℝ := ∑ i : Fin d, (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2
  let C_νsum : ℝ := ∑ p ∈ S, 8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2
  let C_LKsub : ℝ := (L_K.map C_Ksub).sum
  have hCLK_nn : 0 ≤ C_LKsub := List.sum_nonneg fun x hx ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact hCKsub_nn t
  let C_self : ℝ := C_tr + 8 * C_Ktop + 8 * (L_K.length : ℝ) * C_LKsub +
    16 * C_Γ * R ^ (2 * γ) * C_HM
  let C_nu : ℝ := 8 * C_Ktop + 8 * (L_K.length : ℝ) * C_LKsub
  let C_low : ℝ := C_νsum + 8 * (L_K.length : ℝ) * (L_K.length : ℝ)
  refine ⟨C_self, C_nu, C_low, by positivity, by positivity, by positivity, ?_⟩
  intro L K hL hK H hH_sm hH_fin hH_nu hH_hm W wK φ
  have hd_pos : (0 : ℝ) < d := by positivity
  have hW_cont : Continuous W :=
    (contDiff_velRadCutoff L).continuous.mul (continuous_velTruncWeight K)
  have hW_supp : ∀ v, 2 * L < ‖v‖ → W v = 0 := fun v hv ↦ by
    simp [W, velRadCutoff_eq_zero hL hv.le]
  have hW_nn : ∀ v, 0 ≤ W v := fun v ↦
    mul_nonneg (velRadCutoff_nonneg v) (velTruncWeight_nonneg K v)
  have hW_le : ∀ v, W v ≤ wK v := fun v ↦
    mul_le_of_le_one_left (velTruncWeight_nonneg K v) (velRadCutoff_le_one v)
  have hφ_sm : IsPhaseSmooth d 1 φ := IsPhaseSmooth.phasePartialDeriv_smooth α β hH_sm.of_infty
  have hRHS_eq := velRadCutoff_deriv_rhs_eq hd hγ₀ hγ₁ hb α β (R := R) S c L_K hH_sm hH_fin
    (hS_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hH_sm)
    (hL_K α hH_sm hH_fin (fun p hp ↦
      hH_nu p (mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hp).trans hαβ)))).1
  let remK : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
    (L_K.map fun t ↦ guoKSplit d γ b
      (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α t.2.2 H x) v).sum
  let G : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    2 * (W q.2) ^ 2 * φ q.1 q.2 *
        phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) H) q.1 q.2 +
      (5 / 4 : ℝ) * (guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) +
      2 * (W q.2) ^ 2 * transportOp φ q.1 q.2 * φ q.1 q.2
  have htr_zero : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * (W q.2) ^ 2 * transportOp φ q.1 q.2 * φ q.1 q.2) = 0 := by
    rw [show (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * (W q.2) ^ 2 * transportOp φ q.1 q.2 * φ q.1 q.2) =
        fun q ↦ (2 * (W q.2) ^ 2) * transportOp φ q.1 q.2 * φ q.1 q.2 from by ext q; ring]
    exact integral_phase_velWeight_transportOp_mul_self_eq_zero
      (g := fun v ↦ 2 * (W v) ^ 2) (R0 := 2 * L) hφ_sm
      (continuous_const.mul (hW_cont.pow 2)) fun v hv ↦ by simp [hW_supp v hv]
  have hRHS_sm : IsPhaseSmooth d (∑ i, α i + ∑ i, β i : ℕ)
      (guoPdeRhs d γ b (thetaR γ R) H) :=
    isPhaseSmooth_guoPdeRhs hd hγ₀ hγ₁ hb (measurable_thetaR γ R)
      (fun w ↦ by rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w)
      (∑ i, α i + ∑ i, β i) hH_sm.of_infty (hasPhaseBoundedDerivs_of_infty hH_sm hH_fin _)
  have hG_lhs_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (W q.2) ^ 2 * φ q.1 q.2 *
        phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) H) q.1 q.2) (volume.prod volume) :=
    integrable_of_vanish_outside_ball
      (F := fun x v ↦ 2 * (W v) ^ 2 * φ x v *
        phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) H) x v) (R0 := 2 * L)
      (((continuous_const.mul ((hW_cont.pow 2).comp continuous_snd)).mul hφ_sm.continuous).mul
        (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
          (by simpa using hRHS_sm)).continuous)
      fun x v hv ↦ by rw [hW_supp v hv]; ring
  have hW_nu_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) (volume.prod volume) :=
    integrable_of_vanish_outside_ball
      (F := fun x v ↦ guoCollisionFreq d γ b v * (W v * φ x v) ^ 2) (R0 := 2 * L)
      ((hν_cont.comp continuous_snd).mul
        (((hW_cont.comp continuous_snd).mul hφ_sm.continuous).pow 2))
      fun x v hv ↦ by rw [hW_supp v hv]; ring
  have htr_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (W q.2) ^ 2 * transportOp φ q.1 q.2 * φ q.1 q.2) (volume.prod volume) :=
    integrable_of_vanish_outside_ball
      (F := fun x v ↦ 2 * (W v) ^ 2 * transportOp φ x v * φ x v) (R0 := 2 * L)
      (((continuous_const.mul ((hW_cont.pow 2).comp continuous_snd)).mul
        hφ_sm.transportOp_smooth.continuous).mul hφ_sm.continuous)
      fun x v hv ↦ by rw [hW_supp v hv]; ring
  have hG_int : Integrable G (volume.prod volume) :=
    (hG_lhs_int.add (hW_nu_int.const_mul (5 / 4 : ℝ))).add htr_int
  have hG_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        2 * (W q.2) ^ 2 * φ q.1 q.2 *
          phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) H) q.1 q.2) +
        (5 / 4 : ℝ) * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2 =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), G q := by
    rw [← Measure.volume_eq_prod] at hG_lhs_int hW_nu_int htr_int
    have h1 := integral_add (hG_lhs_int.add (hW_nu_int.const_mul (5 / 4 : ℝ))) htr_int
    have h2 := integral_add hG_lhs_int (hW_nu_int.const_mul (5 / 4 : ℝ))
    dsimp only [G, Pi.add_apply] at h1 h2 ⊢
    rw [h1, htr_zero, add_zero, h2, integral_const_mul]
  have htr_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      -2 * (W q.2) ^ 2 * φ q.1 q.2 * (∑ i : Fin d, (β i : ℝ) *
        phasePartialDeriv (α + Pi.single i 1)
          (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) ≤
      (1 / 8 : ℝ) * (guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) +
        ∑ i : Fin d, (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 *
          (wK q.2 * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) ^ 2 := fun q ↦
    velRadCutoff_tr_pt_le hd_pos hν₀ (hν_low q.2) (hW_nn q.2) (hW_le q.2) β
      fun i ↦ phasePartialDeriv (α + Pi.single i 1)
        (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2
  have hν_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      -2 * (W q.2) ^ 2 * φ q.1 q.2 * (∑ p ∈ S, c p *
          velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) q.2 *
          phasePartialDeriv α p.2 H q.1 q.2) ≤
      (1 / 8 : ℝ) * (guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) +
        ∑ p ∈ S, (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) *
          (guoCollisionFreq d γ b q.2 * (wK q.2 * phasePartialDeriv α p.2 H q.1 q.2) ^ 2) :=
    fun q ↦ nu_comm_sum_weighted_sq S c C_ν
      (fun p ↦ velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) q.2)
      (fun p ↦ phasePartialDeriv α p.2 H q.1 q.2)
      (hν_pos q.2) (hW_nn q.2) (hW_le q.2) (fun p ↦ hCν_bd p q.2)
  have hKtop_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * (W q.2) ^ 2 * φ q.1 q.2 * guoLinearK d γ b (φ q.1) q.2 ≤
        (1 / 8 : ℝ) * (guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) +
          8 * ((guoCollisionFreq d γ b q.2)⁻¹ *
            (wK q.2 * guoLinearK d γ b (φ q.1) q.2) ^ 2) := fun q ↦
    weighted_cs_one_eighth (hν_pos q.2) (hW_nn q.2) (hW_le q.2)
      (φ q.1 q.2) (guoLinearK d γ b (φ q.1) q.2)
  have hremK_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * (W q.2) ^ 2 * φ q.1 q.2 * remK q.1 q.2 ≤
        (1 / 8 : ℝ) * (guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) +
          8 * (L_K.length : ℝ) * (L_K.map fun t ↦ (guoCollisionFreq d γ b q.2)⁻¹ *
            (wK q.2 * guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum := fun q ↦ by
    have hcs := weighted_cs_one_eighth (hν_pos q.2) (hW_nn q.2) (hW_le q.2)
      (φ q.1 q.2) (remK q.1 q.2)
    have h2 := sq_list_sum_le_length_mul_sum_sq (L_K.map fun t ↦
      wK q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2)
    rw [List.length_map, List.map_map, show (L_K.map fun t ↦ wK q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2).sum = wK q.2 * remK q.1 q.2 from by
      dsimp only [remK]; rw [List.sum_map_mul_left]] at h2
    refine hcs.trans (add_le_add le_rfl ?_)
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (hν_pos q.2).le))
      (by norm_num : (0 : ℝ) ≤ 8)
    refine hmul.trans_eq ?_
    simp only [Function.comp_def, List.sum_map_mul_left, mul_pow]
    ring
  have hΓ_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * (W q.2) ^ 2 * φ q.1 q.2 *
          phasePartialDeriv α β
            (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) q.1 q.2 ≤
        (1 / 8 : ℝ) * (guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) +
          8 * ((guoCollisionFreq d γ b q.2)⁻¹ * (wK q.2 *
            phasePartialDeriv α β
              (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) q.1 q.2) ^ 2) :=
    fun q ↦ weighted_cs_one_eighth (hν_pos q.2) (hW_nn q.2) (hW_le q.2) (φ q.1 q.2)
      (phasePartialDeriv α β
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) q.1 q.2)
  have hp3 := velRadCutoff_deriv_ktop_p3 hd hγ₀ hγ₁ hb hν_pos α β hαβ
    hCKtop_nn hCKtop hK hH_sm hH_fin hH_nu
  have hp4 := velRadCutoff_deriv_ksub_p4 hd hγ₀ hγ₁ hb hν_pos α β hαβ
    L_K hL_K_lt C_Ksub hCKsub_nn hCKsub hK hH_sm hH_fin hH_nu
  have hp2 := velRadCutoff_deriv_nu_p2 hγ₀ hγ₁ hν_pos α β hαβ
    S c C_ν hS_lt hK hH_sm hH_nu
  have hΓ_lift := hCΓ hR hK hH_sm hH_fin hH_sm hH_fin
  have htr_term_int : ∀ i : Fin d, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 *
          (wK q.2 * phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) ^ 2)
      (volume.prod volume) := fun i ↦ by
    by_cases hbi : β i = 0
    · simp only [hbi, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul]
      exact integrable_zero _ _ _
    · exact (integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm hK hH_sm hH_fin
        (sum_add_pi_single_sub_le hαβ hbi)).const_mul _
  let f1 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ∑ i : Fin d, (8 * (d : ℝ) / ν₀) * (β i : ℝ) ^ 2 *
      (wK q.2 * phasePartialDeriv (α + Pi.single i 1)
        (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) ^ 2
  let f2 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    ∑ p ∈ S, (8 * ((S.card : ℝ) + 1) * (|c p| * C_ν p) ^ 2) *
      (guoCollisionFreq d γ b q.2 * (wK q.2 * phasePartialDeriv α p.2 H q.1 q.2) ^ 2)
  let f3 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    8 * ((guoCollisionFreq d γ b q.2)⁻¹ * (wK q.2 * guoLinearK d γ b (φ q.1) q.2) ^ 2)
  let f4 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    8 * (L_K.length : ℝ) * (L_K.map fun t ↦ (guoCollisionFreq d γ b q.2)⁻¹ *
      (wK q.2 * guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum
  let f5 : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    8 * ((guoCollisionFreq d γ b q.2)⁻¹ * (wK q.2 *
      phasePartialDeriv α β
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) q.1 q.2) ^ 2)
  have hvol : (volume.prod volume : Measure
      (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) = volume :=
    (Measure.volume_eq_prod (α := UnitAddTorus (Fin d))
      (β := EuclideanSpace ℝ (Fin d))).symm
  have hf1_int : Integrable f1 volume :=
    hvol ▸ integrable_finset_sum_macro Finset.univ fun i _ ↦ htr_term_int i
  have hG_le_sum : ∀ q, G q ≤ f1 q + f2 q + f3 q + f4 q + f5 q := fun q ↦ by
    have hGq : G q =
        -2 * (W q.2) ^ 2 * φ q.1 q.2 * (∑ i : Fin d, (β i : ℝ) *
          phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) H q.1 q.2) +
        -2 * (W q.2) ^ 2 * φ q.1 q.2 * (∑ p ∈ S, c p *
          velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) q.2 *
          phasePartialDeriv α p.2 H q.1 q.2) +
        2 * (W q.2) ^ 2 * φ q.1 q.2 * guoLinearK d γ b (φ q.1) q.2 +
        2 * (W q.2) ^ 2 * φ q.1 q.2 * remK q.1 q.2 +
        2 * (W q.2) ^ 2 * φ q.1 q.2 * phasePartialDeriv α β
          (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (H y) (H y) w) q.1 q.2 -
        (3 / 4 : ℝ) * (guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2) := by
      dsimp only [G, remK]; rw [hRHS_eq q.1 q.2]; ring
    rw [hGq]
    have hnn : 0 ≤ guoCollisionFreq d γ b q.2 * (W q.2 * φ q.1 q.2) ^ 2 :=
      mul_nonneg (hν_pos q.2).le (sq_nonneg _)
    linarith [htr_pt q, hν_pt q, hKtop_pt q, hremK_pt q, hΓ_pt q]
  have hsplit_int : (∫ q, G q) ≤
      (∫ q, f1 q) + (∫ q, f2 q) + (∫ q, f3 q) + (∫ q, f4 q) + (∫ q, f5 q) :=
    integral_le_add5_of_pointwise (hvol ▸ hG_int) hf1_int (hvol ▸ hp2.1)
      (hvol ▸ hp3.1) (hvol ▸ hp4.1) (hvol ▸ hΓ_lift.1.const_mul 8) hG_le_sum
  let F_low : ℝ :=
    ∑ p ∈ (phaseMultiIndices d M).filter (fun p ↦ ∑ i, p.2 i < ∑ i, β i),
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (wK q.2 * phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2
  have hP1 : (∫ q, f1 q) ≤ C_tr * velTruncPhaseNormSq d M K H := by
    dsimp only [f1]
    rw [integral_finset_sum_macro Finset.univ fun i _ ↦ hvol ▸ htr_term_int i]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul])
    rw [integral_const_mul]
    by_cases hbi : β i = 0
    · simp [hbi]
    · exact mul_le_mul_of_nonneg_left
        (integral_velTruncWeight_mul_sq_le_phase K (sum_add_pi_single_sub_le hαβ hbi))
        (by positivity)
  have hP5 : (∫ q, f5 q) ≤
      (16 * C_Γ * R ^ (2 * γ) * C_HM) * velTruncPhaseNormSq d M K H := by
    dsimp only [f5]
    rw [integral_const_mul]
    have hvt_nn := velTruncPhaseNormSq_nonneg d M K H
    have h2 : velTruncPhaseNormSq d M K H * phaseNormSq d M H +
        phaseNormSq d M H * velTruncPhaseNormSq d M K H ≤
        2 * C_HM * velTruncPhaseNormSq d M K H := by
      linarith only [mul_le_mul_of_nonneg_left hH_hm hvt_nn]
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
        (mul_nonneg hCΓ_nn (Real.rpow_nonneg hR.le (2 * γ))))
    have h4 : 8 * (C_Γ * R ^ (2 * γ) * (velTruncPhaseNormSq d M K H * phaseNormSq d M H +
        phaseNormSq d M H * velTruncPhaseNormSq d M K H)) ≤
        (16 * C_Γ * R ^ (2 * γ) * C_HM) * velTruncPhaseNormSq d M K H := by
      linarith only [h3]
    exact (mul_le_mul_of_nonneg_left hΓ_lift.2 (by norm_num)).trans h4
  have heq_rhs : (1 / 4 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (wK q.2 * φ q.1 q.2) ^ 2) +
        C_self * velTruncPhaseNormSq d M K H +
        C_nu * phaseNuNormSq d γ b M H + C_low * F_low =
      C_tr * velTruncPhaseNormSq d M K H + C_νsum * F_low +
        ((1 / 4 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (wK q.2 * φ q.1 q.2) ^ 2) +
          (8 * C_Ktop) * phaseNuNormSq d γ b M H +
          (8 * C_Ktop) * velTruncPhaseNormSq d M K H) +
        ((8 * (L_K.length : ℝ) * (L_K.length : ℝ)) * F_low +
          (8 * (L_K.length : ℝ) * C_LKsub) * phaseNuNormSq d γ b M H +
          (8 * (L_K.length : ℝ) * C_LKsub) * velTruncPhaseNormSq d M K H) +
        (16 * C_Γ * R ^ (2 * γ) * C_HM) * velTruncPhaseNormSq d M K H := by
    dsimp only [C_self, C_nu, C_low]; ring
  change _ ≤ (1 / 4 : ℝ) * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (wK q.2 * φ q.1 q.2) ^ 2) +
      C_self * velTruncPhaseNormSq d M K H +
      C_nu * phaseNuNormSq d γ b M H + C_low * F_low
  rw [hG_eq, heq_rhs]
  exact hsplit_int.trans
    (add_le_add (add_le_add (add_le_add (add_le_add hP1 hp2.2) hp3.2) hp4.2) hP5)

end VelBoundHelpers

end MeasureTheory
