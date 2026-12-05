/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDuhamelEst

/-!
# Phase-Space Operator Bounds for `guoLinearK`

Phase-space smoothness, torus-derivative commutation, `ν⁻¹ L²` bounds, finite-rank Schwartz
splitting (`K = K_m + R_m`), and multi-derivative commutator bounds for the compact collision
operator `guoLinearK`.

## Main results

- `isPhaseSmooth_guoLinearK`, `isPhaseSmooth_guoLinearK_infty`: phase-space smoothness of
  `guoLinearK`.
- `phasePartialDeriv_torus_guoLinearK`, `phasePartialDeriv_guoLinearK_vel_eq`: commutation of
  `guoLinearK` with torus derivatives and velocity multi-derivative formula.
- `phase_inv_nu_sq_guoLinearK_le`: phase-space `ν⁻¹ L²` bound for `guoLinearK`.
- `continuous_guoGammaPhaseShiftOp_param`, `continuous_guoK1Split_param`: parameter continuity
  for phase-shift and split collision operators.
- `exists_phase_guoLinearK_finrank_split`: phase-space finite-rank Schwartz splitting
  `K = K_m + R_m` for `guoLinearK`.
- `exists_phasePartialDeriv_guoLinearK_comm_bound`: multi-derivative commutator bound for
  `guoLinearK`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section LinearKPhaseLift

variable {d : ℕ}

private lemma guoCollisionFreq_pos (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) : 0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  exact lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1

lemma guoLinearK_eq_nu_mul_sub_L (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK d γ b g v = guoCollisionFreq d γ b v * g v - guoLinearL d γ b g v := by
  rw [guoLinearL_def]
  ring

lemma isPhaseSmooth_guoLinearK (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (k : ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : HasPhaseBoundedDerivs d (2 * k) H) :
    IsPhaseSmooth d k (fun x v ↦ guoLinearK d γ b (H x) v) := by
  have heq : (fun x v ↦ guoLinearK d γ b (H x) v) =
      fun x v ↦ guoCollisionFreq d γ b v * H x v - guoLinearL d γ b (H x) v := by
    ext x v; exact guoLinearK_eq_nu_mul_sub_L d γ b (H x) v
  rw [heq]
  have hnu : IsPhaseSmooth d k (fun _ v ↦ guoCollisionFreq d γ b v) := fun _ ↦
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le (by simp)).comp contDiff_snd
  have hHk : IsPhaseSmooth d k H := (hH.of_le (by omega)).1
  exact (hnu.mul hHk).sub (isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb k hH)

lemma isPhaseSmooth_guoLinearK_infty (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ m : ℕ, phaseSobolevENorm m H < ⊤) :
    IsPhaseSmooth d ∞ (fun x v ↦ guoLinearK d γ b (H x) v) := fun x₀ ↦
  contDiff_infty.mpr fun k ↦
    isPhaseSmooth_guoLinearK hd hγ₀ hγ₁ hb k
      (hasPhaseBoundedDerivs_of_infty hH_sm hH_fin (2 * k)) x₀

private lemma phasePartialDeriv_velFun_zero_right
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (α : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : IsPhaseSmooth d ∞ H) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α 0 (fun y w ↦ g w * H y w) x v =
      g v * phasePartialDeriv α 0 H x v := by
  obtain ⟨S, _, hS_lt, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α 0
  have hS_empty : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hlt := hS_lt q hq
    simp at hlt
  rw [hS_eq hg hH x v, hS_empty, Finset.sum_empty, add_zero]

lemma phasePartialDeriv_torus_guoLinearK (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ m : ℕ, phaseSobolevENorm m H < ⊤)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α 0 (fun y w ↦ guoLinearK d γ b (H y) w) x v =
      guoLinearK d γ b (phasePartialDeriv α 0 H x) v := by
  have heq : (fun y w ↦ guoLinearK d γ b (H y) w) =
      (fun y w ↦ guoCollisionFreq d γ b w * H y w) -
        (fun y w ↦ guoLinearL d γ b (H y) w) := by
    ext y w; exact guoLinearK_eq_nu_mul_sub_L d γ b (H y) w
  have hHb := hasPhaseBoundedDerivs_of_infty hH_sm hH_fin (2 * (∑ i, α i + 1))
  have hnu_sm : IsPhaseSmooth d (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i : ℕ)
      (fun _ w ↦ guoCollisionFreq d γ b w) := fun _ ↦
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le (by simp)).comp contDiff_snd
  have h1 : IsPhaseSmooth d (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i : ℕ)
      (fun y w ↦ guoCollisionFreq d γ b w * H y w) :=
    hnu_sm.mul hH_sm.of_infty
  have h2 : IsPhaseSmooth d (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i : ℕ)
      (fun y w ↦ guoLinearL d γ b (H y) w) :=
    (isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb (∑ i, α i)
      (hasPhaseBoundedDerivs_of_infty hH_sm hH_fin (2 * ∑ i, α i))).of_le (by simp)
  rw [heq, phasePartialDeriv_sub α 0 h1 h2]
  dsimp only [Pi.sub_apply]
  rw [phasePartialDeriv_velFun_zero_right (contDiff_guoCollisionFreq hγ₀ hγ₁ b) α hH_sm x v,
    phasePartialDeriv_torus_guoLinearL hd hγ₀ hγ₁ hb α hHb x v,
    ← guoLinearK_eq_nu_mul_sub_L]

lemma phasePartialDeriv_guoLinearK_vel_eq (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_sm : IsPhaseSmooth d ∞ H) (hH_fin : ∀ m : ℕ, phaseSobolevENorm m H < ⊤)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v =
      velOnlyMultiDeriv β (guoLinearK d γ b (phasePartialDeriv α 0 H x)) v := by
  have hsm_K := isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hH_sm hH_fin
  have hcomp := phasePartialDeriv_comp_phasePartialDeriv 0 β α 0
    (hsm_K.of_infty (k := ∑ i, (0 : Fin d → ℕ) i + ∑ i, β i +
      (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1))
  simp only [zero_add, add_zero] at hcomp
  rw [← hcomp, ← velOnlyMultiDeriv_eq_phasePartialDeriv β _ x v]
  congr 1
  ext w
  exact phasePartialDeriv_torus_guoLinearK hd hγ₀ hγ₁ hb α hH_sm hH_fin x w

private lemma phase_l2_lift_of_vel_inv_nu {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {op w : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hop_m : AEStronglyMeasurable (Function.uncurry op) (volume.prod volume))
    (hw_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (w q.1 q.2) ^ 2) (volume.prod volume))
    {C : ℝ} (_hC_nn : 0 ≤ C)
    (hvel : ∀ x : UnitAddTorus (Fin d),
      Integrable (fun v ↦ guoCollisionFreq d γ b v * (w x v) ^ 2) volume →
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (op x v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (op x v) ^ 2) ≤
        C * ∫ v, guoCollisionFreq d γ b v * (w x v) ^ 2) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (op q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (op q.1 q.2) ^ 2) ≤
      C * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (w q.1 q.2) ^ 2 := by
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoCollisionFreq_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  let F : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (guoCollisionFreq d γ b q.2)⁻¹ * (op q.1 q.2) ^ 2
  have hF_nn : ∀ q, 0 ≤ F q := fun q ↦
    mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _)
  have hF_inv_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹) :=
    (hν_cont.comp continuous_snd).inv₀ fun q ↦ (hν_pos q.2).ne'
  have hF_m : AEStronglyMeasurable F (volume.prod volume) :=
    hF_inv_cont.aestronglyMeasurable.mul (hop_m.pow 2)
  have hvel_ae : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun v ↦ F (x, v)) volume ∧
      (∫ v, ‖F (x, v)‖) ≤ C * ∫ v, guoCollisionFreq d γ b v * (w x v) ^ 2 := by
    filter_upwards [hw_nu.prod_right_ae] with x hx
    obtain ⟨hIx, hBx⟩ := hvel x hx
    refine ⟨hIx, ?_⟩
    rw [integral_congr_ae (.of_forall fun v ↦ Real.norm_of_nonneg (hF_nn (x, v)))]
    exact hBx
  have hint_x : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v, guoCollisionFreq d γ b v * (w x v) ^ 2) volume := hw_nu.integral_prod_left
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_m]
    refine ⟨hvel_ae.mono fun _ hx ↦ hx.1, ?_⟩
    have hm_norm : AEStronglyMeasurable
        (fun x : UnitAddTorus (Fin d) ↦ ∫ v, ‖F (x, v)‖) volume :=
      (AEStronglyMeasurable.integral_prod_right' hF_m.norm)
    refine (hint_x.const_mul C).mono' hm_norm (hvel_ae.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hx.2
  refine ⟨hF_int, ?_⟩
  have hprod_le : (∫ x : UnitAddTorus (Fin d), ∫ v, F (x, v)) ≤
      ∫ x : UnitAddTorus (Fin d), C * ∫ v, guoCollisionFreq d γ b v * (w x v) ^ 2 := by
    refine integral_mono_ae hF_int.integral_prod_left (hint_x.const_mul C) ?_
    filter_upwards [hvel_ae] with x hx
    have heq : (∫ v, F (x, v)) = ∫ v, ‖F (x, v)‖ :=
      integral_congr_ae (.of_forall fun v ↦ (Real.norm_of_nonneg (hF_nn (x, v))).symm)
    rw [heq]
    exact hx.2
  rw [Measure.volume_eq_prod, integral_prod _ hF_int]
  rw [integral_const_mul, ← integral_prod _ hw_nu, ← Measure.volume_eq_prod] at hprod_le
  exact hprod_le

lemma phase_inv_nu_sq_guoLinearK_le (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ CK : ℝ, 0 ≤ CK ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        HasPhaseBoundedDerivs d 0 H → HasPhaseNuNorm d γ b 0 H →
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ * (guoLinearK d γ b (H q.1) q.2) ^ 2)
          (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (guoLinearK d γ b (H q.1) q.2) ^ 2) ≤
          CK ^ 2 * phaseNuNormSq d γ b 0 H := by
  obtain ⟨CK, hCK_nn, hCK⟩ := integrable_inv_nu_sq_guoLinearK_le hd hγ₀ hγ₁ hb
  refine ⟨CK, hCK_nn, fun {H} hH_bd hH_nu ↦ ?_⟩
  have hH_n0 := hH_nu (0, 0) (mem_phaseMultiIndices.mpr (by simp))
  simp only [phasePartialDeriv_zero_zero] at hH_n0
  have hK_cont : Continuous
      (Function.uncurry fun x v ↦ guoLinearK d γ b (H x) v) :=
    (isPhaseSmooth_guoLinearK hd hγ₀ hγ₁ hb 0 hH_bd).continuous
  have hL_res := phase_l2_lift_of_vel_inv_nu hd hγ₀ hγ₁ hb
    (op := fun x v ↦ guoLinearK d γ b (H x) v) (w := H)
    hK_cont.aestronglyMeasurable hH_n0 (sq_nonneg CK) fun x hx_int ↦ by
      have hx_nu : guoNuMem d γ b (H x) :=
        ⟨(hH_bd.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
          hx_int⟩
      obtain ⟨_, hIx, hBx⟩ := hCK hx_nu
      exact ⟨hIx, hBx⟩
  refine ⟨hL_res.1, hL_res.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg CK)
  have hmem0 : ((0 : Fin d → ℕ), (0 : Fin d → ℕ)) ∈ phaseMultiIndices d 0 :=
    mem_phaseMultiIndices.mpr (by simp)
  rw [phaseNuNormSq_def]
  simpa [phasePartialDeriv_zero_zero] using
    Finset.single_le_sum (s := phaseMultiIndices d 0)
      (f := fun p ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
      (fun p _ ↦ integral_nonneg fun q ↦
        mul_nonneg (guoCollisionFreq_pos hd hγ₀ hγ₁ hb q.2).le (sq_nonneg _)) hmem0

private lemma sq_list_sum_le_length_mul_sum_sq (L : List ℝ) :
    L.sum ^ 2 ≤ (L.length : ℝ) * (L.map fun x ↦ x ^ 2).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
    rcases eq_or_ne t.length 0 with h0 | hne
    · have ht : t = [] := List.length_eq_zero_iff.mp h0
      simp [ht]
    · have hpos : (0 : ℝ) < t.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have hsr : Real.sqrt t.length ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : 0 ≤ (Real.sqrt t.length * a - t.sum / Real.sqrt t.length) ^ 2 := sq_nonneg _
      rw [sub_sq, mul_pow, Real.sq_sqrt hpos.le, div_pow, Real.sq_sqrt hpos.le] at hsq
      have hm : 2 * (Real.sqrt t.length * a) * (t.sum / Real.sqrt t.length) = 2 * (a * t.sum) := by
        field_simp [hsr]
      rw [hm] at hsq
      have hdiv : (t.sum) ^ 2 / (t.length : ℝ) ≤ (t.map fun x ↦ x ^ 2).sum := by
        rw [div_le_iff₀ hpos, mul_comm]; exact ih
      nlinarith

private lemma schwartz_sq_integrable {d : ℕ}
    (ϕ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (ϕ v) ^ 2) volume := by
  have h0 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ |ϕ v|) volume := by
    simpa using ϕ.integrable_pow_mul_iteratedFDeriv volume 0 0
  obtain ⟨C0, hC0⟩ := ϕ.decay' 0 0
  have hC0' : ∀ v, |ϕ v| ≤ max C0 0 := fun v ↦ by
    have hv := hC0 v
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hv
    exact hv.trans (le_max_left _ _)
  refine (h0.const_mul (max C0 0)).mono' (ϕ.continuous.pow 2).aestronglyMeasurable
    (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (ϕ v), sq]
  exact mul_le_mul_of_nonneg_right (hC0' v) (abs_nonneg _)

private lemma schwartz_mul_sqrt_nu_integrable (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      |ψ v * Real.sqrt (guoCollisionFreq d γ b v)|) volume ∧
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (ψ v * Real.sqrt (guoCollisionFreq d γ b v)) ^ 2) volume := by
  obtain ⟨ν₀, Cν, hν₀_pos, hν₀_le, hbd⟩ :=
    exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hCν_nn : 0 ≤ Cν := hν₀_pos.le.trans hν₀_le
  have hν_le1 : ∀ v : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b v ≤ Cν * (1 + ‖v‖) := fun v ↦ by
    have h1v : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
    have h1 : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1v hγ₁
    rw [Real.rpow_one] at h1
    exact (hbd v).2.trans (mul_le_mul_of_nonneg_left h1 hCν_nn)
  have h0 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ |ψ v|) volume := by
    simpa using ψ.integrable_pow_mul_iteratedFDeriv volume 0 0
  have h1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ * |ψ v|) volume := by
    simpa using ψ.integrable_pow_mul_iteratedFDeriv volume 1 0
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hm_abs : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      |ψ v * Real.sqrt (guoCollisionFreq d γ b v)|) volume :=
    (ψ.continuous.mul hν_cont.sqrt).abs.aestronglyMeasurable
  have h_abs : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      |ψ v * Real.sqrt (guoCollisionFreq d γ b v)|) volume := by
    refine ((h0.add h1).const_mul (Real.sqrt Cν + 1)).mono' hm_abs (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs1 : Real.sqrt (guoCollisionFreq d γ b v) ≤ Real.sqrt Cν * (1 + ‖v‖) := by
      have hsq : Real.sqrt (guoCollisionFreq d γ b v) ≤
          Real.sqrt (Cν * (1 + ‖v‖)) := Real.sqrt_le_sqrt (hν_le1 v)
      have h1v : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
      have hsq1 : Real.sqrt (1 + ‖v‖) ≤ 1 + ‖v‖ := by
        nlinarith [Real.sqrt_nonneg (1 + ‖v‖), Real.sq_sqrt (by linarith : 0 ≤ 1 + ‖v‖)]
      calc Real.sqrt (guoCollisionFreq d γ b v)
          ≤ Real.sqrt (Cν * (1 + ‖v‖)) := hsq
        _ = Real.sqrt Cν * Real.sqrt (1 + ‖v‖) := Real.sqrt_mul hCν_nn _
        _ ≤ Real.sqrt Cν * (1 + ‖v‖) := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg _)
    calc |ψ v| * Real.sqrt (guoCollisionFreq d γ b v)
        ≤ |ψ v| * (Real.sqrt Cν * (1 + ‖v‖)) :=
          mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
      _ ≤ (Real.sqrt Cν + 1) * (|ψ v| + ‖v‖ * |ψ v|) := by
          have : 0 ≤ |ψ v| * (1 + ‖v‖) :=
            mul_nonneg (abs_nonneg _) (by linarith [norm_nonneg v])
          nlinarith
  refine ⟨h_abs, ?_⟩
  obtain ⟨C0, hC0⟩ := ψ.decay' 0 0
  have hC0' : ∀ v, |ψ v| ≤ max C0 0 := fun v ↦ by
    have hv := hC0 v
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hv
    exact hv.trans (le_max_left _ _)
  have hm_sq : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (ψ v * Real.sqrt (guoCollisionFreq d γ b v)) ^ 2) volume :=
    ((ψ.continuous.mul hν_cont.sqrt).pow 2).aestronglyMeasurable
  refine ((h0.add h1).const_mul (Cν * (max C0 0))).mono' hm_sq (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow,
    Real.sq_sqrt (guoCollisionFreq_pos hd hγ₀ hγ₁ hb v).le]
  have hψ2 : (ψ v) ^ 2 ≤ max C0 0 * |ψ v| := by
    rw [← sq_abs (ψ v), sq]; exact mul_le_mul_of_nonneg_right (hC0' v) (abs_nonneg _)
  calc (ψ v) ^ 2 * guoCollisionFreq d γ b v
      ≤ (max C0 0 * |ψ v|) * (Cν * (1 + ‖v‖)) :=
        mul_le_mul hψ2 (hν_le1 v) (guoCollisionFreq_pos hd hγ₀ hγ₁ hb v).le (by positivity)
    _ = Cν * max C0 0 * (|ψ v| + ‖v‖ * |ψ v|) := by ring

lemma continuous_guoGammaPhaseShiftOp_param {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P]
    {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {a b₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : HasQMDecay d f₁)
    {A B : P → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_cont : Continuous (fun p : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      A p.1 p.2.1 p.2.2))
    (hB_cont : Continuous (fun p : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      B p.1 p.2.1 p.2.2))
    {MA MB : ℝ} (hMA_nn : 0 ≤ MA) (_hMB_nn : 0 ≤ MB)
    (hMA : ∀ s x v, |A s x v| ≤ MA) (hMB : ∀ s x v, |B s x v| ≤ MB) :
    Continuous (fun p : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      guoGammaPhaseShiftOp d γ φ θ a b₀ f₁ (A p.1) (B p.1) p.2.1 p.2.2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    volume.prod (sphereSurfaceMeasure d)
  let F : (P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q p ↦ ‖p.1‖ ^ γ * φ (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
      (f₁ (q.2.2 - p.1) * A q.1 q.2.1 (q.2.2 - a p.1 p.2) *
        B q.1 q.2.1 (q.2.2 - b₀ p.1 p.2))
  refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
  obtain ⟨C1, hC1_nn, hC1⟩ := hf₁.2 0
  have hMθ_nn : 0 ≤ Mθ := (abs_nonneg _).trans (hθ_bd 0)
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    (Mθ * C_exp * C1 * MA * MB) *
      (‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| *
        Real.exp (-‖q₀.2.2 - p.1‖ ^ 2 / 16))
  have hnb : {q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) |
      q.2.2 ∈ Metric.ball q₀.2.2 1} ∈ 𝓝 q₀ :=
    (continuous_snd.comp continuous_snd).continuousAt (Metric.ball_mem_nhds q₀.2.2 zero_lt_one)
  refine continuousAt_of_dominated (μ := μ) (F := F) (x₀ := q₀) (bound := bound) ?_ ?_ ?_ ?_
  · refine .of_forall fun q ↦ Measurable.aestronglyMeasurable ?_
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ γ) :=
      (continuous_norm.comp continuous_fst).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ (inner ℝ p.1 p.2 / ‖p.1‖)) :=
      hφ_meas.comp
        (((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.div
        (continuous_norm.comp continuous_fst).measurable))
    have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        θ p.1) := hθ_meas.comp measurable_fst
    have hA_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A q.1 q.2.1 (q.2.2 - a p.1 p.2)) :=
      (hA_cont.comp (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.sub ha_cont)))).measurable
    have hB_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B q.1 q.2.1 (q.2.2 - b₀ p.1 p.2)) :=
      (hB_cont.comp (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.sub hb_cont)))).measurable
    have hf1_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f₁ (q.2.2 - p.1)) :=
      (hf₁.1.continuous.comp (continuous_const.sub continuous_fst)).measurable
    exact ((hm1.mul hm2).mul hm3).mul ((hf1_m.mul hA_m).mul hB_m)
  · refine Eventually.mono hnb fun q hq ↦ .of_forall fun p ↦ ?_
    have hqM := qM_ball_le q₀.2.2 (w := p.1) hq
    have hfa : |f₁ (q.2.2 - p.1)| ≤
        C1 * (C_exp * Real.exp (-‖q₀.2.2 - p.1‖ ^ 2 / 16)) := by
      have h := hC1 (q.2.2 - p.1); simp only [velOnlyMultiDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hqM hC1_nn)
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * |θ p.1| *
          (|f₁ (q.2.2 - p.1)| * |A q.1 q.2.1 (q.2.2 - a p.1 p.2)| *
            |B q.1 q.2.1 (q.2.2 - b₀ p.1 p.2)|)
        ≤ ‖p.1‖ ^ γ * |φ (inner ℝ p.1 p.2 / ‖p.1‖)| * Mθ *
            (C1 * (C_exp * Real.exp (-‖q₀.2.2 - p.1‖ ^ 2 / 16)) * MA * MB) := by
          gcongr
          · exact hθ_bd p.1
          · exact hMA q.1 q.2.1 (q.2.2 - a p.1 p.2)
          · exact hMB q.1 q.2.1 (q.2.2 - b₀ p.1 p.2)
      _ = bound p := by dsimp only [bound]; ring
  · exact (integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁
      hφ_meas hφ_int q₀.2.2).const_mul _
  · refine .of_forall fun p ↦ Continuous.continuousAt ?_
    refine continuous_const.mul ?_
    have hc1 : Continuous (fun q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f₁ (q.2.2 - p.1)) :=
      hf₁.1.continuous.comp ((continuous_snd.comp continuous_snd).sub continuous_const)
    have hcA : Continuous (fun q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        A q.1 q.2.1 (q.2.2 - a p.1 p.2)) :=
      hA_cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_const)))
    have hcB : Continuous (fun q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        B q.1 q.2.1 (q.2.2 - b₀ p.1 p.2)) :=
      hB_cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_const)))
    exact (hc1.mul hcA).mul hcB

lemma continuous_guoK1Split_param {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P]
    {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : HasQMDecay d f₁) (hf₂ : HasQMDecay d f₂)
    {W : P → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_cont : Continuous (fun p : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      W p.1 p.2.1 p.2.2))
    {MW : ℝ} (_hMW_nn : 0 ≤ MW) (hMW : ∀ s x v, |W s x v| ≤ MW) :
    Continuous (fun p : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      guoK1Split d γ b f₁ f₂ (W p.1 p.2.1) p.2.2) := by
  have hI_eq : ∀ s x v, (∫ vStar : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * f₂ vStar * W s x vStar) =
      ∫ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ^ γ * (f₂ (v - w) * W s x (v - w)) := fun s x v ↦ by
    rw [← integral_sub_left_eq_self
      (fun vStar : EuclideanSpace ℝ (Fin d) ↦
        ‖v - vStar‖ ^ γ * f₂ vStar * W s x vStar) volume v]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [sub_sub_cancel]; ring
  have heq : (fun p : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      guoK1Split d γ b f₁ f₂ (W p.1 p.2.1) p.2.2) =
      fun p ↦ gradCutoffConst d b * f₁ p.2.2 *
        ∫ w : EuclideanSpace ℝ (Fin d),
          ‖w‖ ^ γ * (f₂ (p.2.2 - w) * W p.1 p.2.1 (p.2.2 - w)) := by
    ext p; rw [guoK1Split_def, hI_eq]
  rw [heq]
  refine (continuous_const.mul (hf₁.1.continuous.comp
    (continuous_snd.comp continuous_snd))).mul (continuous_iff_continuousAt.mpr fun q₀ ↦ ?_)
  obtain ⟨C2, hC2_nn, hC2⟩ := hf₂.2 0
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  have hnb : {q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) |
      q.2.2 ∈ Metric.ball q₀.2.2 1} ∈ 𝓝 q₀ :=
    (continuous_snd.comp continuous_snd).continuousAt (Metric.ball_mem_nhds q₀.2.2 zero_lt_one)
  refine continuousAt_of_dominated
    (F := fun (q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
      (w : EuclideanSpace ℝ (Fin d)) ↦
      ‖w‖ ^ γ * (f₂ (q.2.2 - w) * W q.1 q.2.1 (q.2.2 - w)))
    (bound := fun w ↦
      (C_exp * C2 * MW) * (‖w‖ ^ γ * Real.exp (-‖q₀.2.2 - w‖ ^ 2 / 16)))
    ?_ ?_ ?_ ?_
  · refine .of_forall fun q ↦ Continuous.aestronglyMeasurable ?_
    refine (continuous_norm.rpow_const (fun _ ↦ Or.inr hγ₀)).mul ?_
    have hf2c : Continuous (fun w ↦ f₂ (q.2.2 - w)) :=
      hf₂.1.continuous.comp (continuous_const.sub continuous_id)
    have hWc : Continuous (fun w ↦ W q.1 q.2.1 (q.2.2 - w)) :=
      hW_cont.comp (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.sub continuous_id)))
    exact hf2c.mul hWc
  · refine Eventually.mono hnb fun q hq ↦ .of_forall fun w ↦ ?_
    have hqM := qM_ball_le q₀.2.2 (w := w) hq
    have hf2a : |f₂ (q.2.2 - w)| ≤ C2 * (C_exp * Real.exp (-‖q₀.2.2 - w‖ ^ 2 / 16)) := by
      have h := hC2 (q.2.2 - w); simp only [velOnlyMultiDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hqM hC2_nn)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖w‖ ^ γ * (|f₂ (q.2.2 - w)| * |W q.1 q.2.1 (q.2.2 - w)|)
        ≤ ‖w‖ ^ γ * (C2 * (C_exp * Real.exp (-‖q₀.2.2 - w‖ ^ 2 / 16)) * MW) := by
          gcongr; exact hMW q.1 q.2.1 (q.2.2 - w)
      _ = (C_exp * C2 * MW) * (‖w‖ ^ γ * Real.exp (-‖q₀.2.2 - w‖ ^ 2 / 16)) := by ring
  · exact (integrable_rpow_norm_exp_div_16 hγ₀ hγ₁ q₀.2.2).const_mul _
  · refine .of_forall fun w ↦ Continuous.continuousAt ?_
    refine continuous_const.mul ?_
    have hc2 : Continuous (fun q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f₂ (q.2.2 - w)) :=
      hf₂.1.continuous.comp ((continuous_snd.comp continuous_snd).sub continuous_const)
    have hcW : Continuous (fun q : P × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        W q.1 q.2.1 (q.2.2 - w)) :=
      hW_cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_const)))
    exact hc2.mul hcW

private lemma continuous_guoKSplit_phase (hd : 2 ≤ d)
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

lemma exists_phase_guoLinearK_finrank_split (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Km : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
      (C_Km : ℝ), 0 ≤ C_Km ∧
      ∀ {W : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        HasPhaseBoundedDerivs d 0 W → HasPhaseNuNorm d γ b 0 W →
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (W q.1 q.2) ^ 2) (volume.prod volume) →
        Continuous (Function.uncurry fun x v ↦ Km (W x) v) ∧
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ * (Km (W q.1) q.2) ^ 2) (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (Km (W q.1) q.2) ^ 2) ≤
          C_Km * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (W q.1 q.2) ^ 2 ∧
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (guoLinearK d γ b (W q.1) q.2 - Km (W q.1) q.2) ^ 2) (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (guoLinearK d γ b (W q.1) q.2 - Km (W q.1) q.2) ^ 2) ≤
          ε ^ 2 * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (W q.1 q.2) ^ 2 := by
  obtain ⟨m, ϕ, ψ, hKm⟩ := exists_guoLinearK_finrank_split hd hγ₀ hγ₁ hb hε
  let Km : (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) := fun h v ↦
    ∑ k : Fin m,
      (∫ u : EuclideanSpace ℝ (Fin d), ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * h u) *
        (Real.sqrt (guoCollisionFreq d γ b v) * ϕ k v)
  let C_Km : ℝ := (m : ℝ) * ∑ k : Fin m,
    (∫ u, (ψ k u * Real.sqrt (guoCollisionFreq d γ b u)) ^ 2) * (∫ v, (ϕ k v) ^ 2)
  have hCKm_nn : 0 ≤ C_Km := mul_nonneg (Nat.cast_nonneg m)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  refine ⟨Km, C_Km, hCKm_nn, fun {W} hW_bd hW_nu hW_sq ↦ ?_⟩
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoCollisionFreq_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  obtain ⟨MW, _, hMW⟩ := hW_bd.2 0 0 (by simp)
  have hW_abs_bd : ∀ x v, |W x v| ≤ MW := fun x v ↦ by
    simpa [phasePartialDeriv_zero_zero] using hMW x v
  have hcoeff_cont : ∀ k : Fin m, Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∫ u : EuclideanSpace ℝ (Fin d),
        ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) := fun k ↦ by
    have hψ_int := (schwartz_mul_sqrt_nu_integrable hd hγ₀ hγ₁ hb (ψ k)).1
    refine continuous_of_dominated (bound := fun u ↦
        MW * |ψ k u * Real.sqrt (guoCollisionFreq d γ b u)|) ?_ ?_ (hψ_int.const_mul MW) ?_
    · intro x
      have hc : Continuous (fun u ↦
          ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) :=
        ((ψ k).continuous.mul hν_cont.sqrt).mul
          (hW_bd.1.continuous.comp (continuous_const.prodMk continuous_id))
      exact hc.aestronglyMeasurable
    · intro x; refine .of_forall fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm MW]
      exact mul_le_mul_of_nonneg_left (hW_abs_bd x u) (abs_nonneg _)
    · refine .of_forall fun u ↦ ?_
      exact continuous_const.mul
        (hW_bd.1.continuous.comp (continuous_id.prodMk continuous_const))
  have hKm_cont : Continuous (Function.uncurry fun x v ↦ Km (W x) v) := by
    refine continuous_finset_sum_diff Finset.univ fun k _ ↦ ?_
    exact ((hcoeff_cont k).comp continuous_fst).mul
      ((hν_cont.sqrt.mul (ϕ k).continuous).comp continuous_snd)
  have hW_n0 := hW_nu (0, 0) (mem_phaseMultiIndices.mpr (by simp))
  simp only [phasePartialDeriv_zero_zero] at hW_n0
  have hK_cont : Continuous (Function.uncurry fun x v ↦ guoLinearK d γ b (W x) v) :=
    (isPhaseSmooth_guoLinearK hd hγ₀ hγ₁ hb 0 hW_bd).continuous
  have hR_res := phase_l2_lift_of_vel_inv_nu hd hγ₀ hγ₁ hb
    (op := fun x v ↦ guoLinearK d γ b (W x) v - Km (W x) v) (w := W)
    (hK_cont.sub hKm_cont).aestronglyMeasurable hW_n0 (sq_nonneg ε) fun x hx_int ↦ by
      have hx_nu : guoNuMem d γ b (W x) :=
        ⟨(hW_bd.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
          hx_int⟩
      obtain ⟨_, hIx, hBx⟩ := hKm (W x) hx_nu
      exact ⟨hIx, hBx⟩
  have hKm_dom : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (Km (W q.1) q.2) ^ 2 ≤
        (m : ℝ) * ∑ k : Fin m,
          (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) ^ 2 *
            (ϕ k q.2) ^ 2 := fun q ↦ by
    have hsq : (Km (W q.1) q.2) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m,
        ((∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) *
          (Real.sqrt (guoCollisionFreq d γ b q.2) * ϕ k q.2)) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq_diff (Finset.univ : Finset (Fin m))
        (fun k ↦ (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) *
          (Real.sqrt (guoCollisionFreq d γ b q.2) * ϕ k q.2))
    calc (guoCollisionFreq d γ b q.2)⁻¹ * (Km (W q.1) q.2) ^ 2
        ≤ (guoCollisionFreq d γ b q.2)⁻¹ * ((m : ℝ) * ∑ k : Fin m,
            ((∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) *
              (Real.sqrt (guoCollisionFreq d γ b q.2) * ϕ k q.2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (hν_pos q.2).le)
      _ = (m : ℝ) * ∑ k : Fin m,
            (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) ^ 2 *
              ((guoCollisionFreq d γ b q.2)⁻¹ *
                (Real.sqrt (guoCollisionFreq d γ b q.2) * ϕ k q.2) ^ 2) := by
          rw [← mul_assoc, mul_comm ((guoCollisionFreq d γ b q.2)⁻¹) (m : ℝ), mul_assoc,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (m : ℝ) * ∑ k : Fin m,
            (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) ^ 2 *
              (ϕ k q.2) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hν_pos q.2).le]
          field_simp [(hν_pos q.2).ne']
  have hKm_cs_ae : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun u ↦ (W x u) ^ 2) volume := hW_sq.prod_right_ae
  have hcs_coeff : ∀ k : Fin m, ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2 ≤
        (∫ u, (ψ k u * Real.sqrt (guoCollisionFreq d γ b u)) ^ 2) *
          (∫ u, (W x u) ^ 2) := fun k ↦ by
    filter_upwards [hKm_cs_ae] with x hxW
    have hψ2 := (schwartz_mul_sqrt_nu_integrable hd hγ₀ hγ₁ hb (ψ k)).2
    have hprod : Integrable (fun u ↦
        ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) volume := by
      have hψ1 := (schwartz_mul_sqrt_nu_integrable hd hγ₀ hγ₁ hb (ψ k)).1
      refine (hψ1.const_mul MW).mono' ?_ (.of_forall fun u ↦ ?_)
      · exact (((ψ k).continuous.mul hν_cont.sqrt).mul
          (hW_bd.1.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, mul_comm MW]
        exact mul_le_mul_of_nonneg_left (hW_abs_bd x u) (abs_nonneg _)
    exact integral_sq_mul_le hψ2 hxW hprod
  have hterm_prod : ∀ k : Fin m, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) ^ 2 *
          (ϕ k q.2) ^ 2) (volume.prod volume) := fun k ↦ by
    have hf1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2) volume :=
      ((hcoeff_cont k).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact hf1.mul_prod (schwartz_sq_integrable (ϕ k))
  have hdom_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (m : ℝ) * ∑ k : Fin m,
        (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) ^ 2 *
          (ϕ k q.2) ^ 2) (volume.prod volume) :=
    (integrable_finset_sum_macro Finset.univ fun k _ ↦ hterm_prod k).const_mul _
  have hKm_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (Km (W q.1) q.2) ^ 2) (volume.prod volume) := by
    have hinv_m : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (Km (W q.1) q.2) ^ 2) (volume.prod volume) :=
      (((hν_cont.comp continuous_snd).inv₀ fun q ↦ (hν_pos q.2).ne').mul
        (hKm_cont.pow 2)).aestronglyMeasurable
    refine hdom_int.mono' hinv_m (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))]
    exact hKm_dom q
  refine ⟨hKm_cont, hKm_int, ?_, hR_res.1, hR_res.2⟩
  have hint_xW : Integrable (fun x : UnitAddTorus (Fin d) ↦ ∫ u, (W x u) ^ 2) volume :=
    hW_sq.integral_prod_left
  have hKm_le := integral_mono hKm_int hdom_int hKm_dom
  have hrhs_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (m : ℝ) * ∑ k : Fin m,
        (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W q.1 u) ^ 2 *
          (ϕ k q.2) ^ 2) =
      (m : ℝ) * ∑ k : Fin m,
        (∫ x : UnitAddTorus (Fin d),
          (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2) *
          (∫ v : EuclideanSpace ℝ (Fin d), (ϕ k v) ^ 2) := by
    rw [Measure.volume_eq_prod, integral_const_mul,
      integral_finset_sum_macro Finset.univ fun k _ ↦ hterm_prod k]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_prod_mul
      (fun x : UnitAddTorus (Fin d) ↦
        (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2)
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (ϕ k v) ^ 2)
  have hsum_le : (m : ℝ) * ∑ k : Fin m,
      (∫ x : UnitAddTorus (Fin d),
        (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2) *
        (∫ v : EuclideanSpace ℝ (Fin d), (ϕ k v) ^ 2) ≤
      C_Km * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (W q.1 q.2) ^ 2 := by
    have hkx : ∀ k : Fin m, (∫ x : UnitAddTorus (Fin d),
        (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2) ≤
        (∫ u, (ψ k u * Real.sqrt (guoCollisionFreq d γ b u)) ^ 2) *
          (∫ x : UnitAddTorus (Fin d), ∫ u, (W x u) ^ 2) := fun k ↦ by
      have hf1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
          (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2) volume :=
        ((hcoeff_cont k).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine (integral_mono_ae hf1 (hint_xW.const_mul _) (hcs_coeff k)).trans_eq ?_
      rw [integral_const_mul]
    calc (m : ℝ) * ∑ k : Fin m,
          (∫ x : UnitAddTorus (Fin d),
            (∫ u, ψ k u * Real.sqrt (guoCollisionFreq d γ b u) * W x u) ^ 2) *
            (∫ v : EuclideanSpace ℝ (Fin d), (ϕ k v) ^ 2)
        ≤ (m : ℝ) * ∑ k : Fin m,
            ((∫ u, (ψ k u * Real.sqrt (guoCollisionFreq d γ b u)) ^ 2) *
              (∫ x : UnitAddTorus (Fin d), ∫ u, (W x u) ^ 2)) *
              (∫ v : EuclideanSpace ℝ (Fin d), (ϕ k v) ^ 2) := by
          gcongr with k _; exact hkx k
      _ = C_Km * ∫ x : UnitAddTorus (Fin d), ∫ u, (W x u) ^ 2 := by
          dsimp only [C_Km]; rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ = C_Km * ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (W q.1 q.2) ^ 2 := by
          rw [Measure.volume_eq_prod, integral_prod _ hW_sq]
  exact hKm_le.trans (hrhs_eq.le.trans hsum_le)

lemma exists_phasePartialDeriv_guoLinearK_comm_bound (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (β : Fin d → ℕ) :
    ∃ (L_K : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))) (C_comm : ℝ),
      (∀ t ∈ L_K, ∑ i, t.2.2 i < ∑ i, β i) ∧ 0 ≤ C_comm ∧
      ∀ (α : Fin d → ℕ) {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ H → (∀ m : ℕ, phaseSobolevENorm m H < ⊤) →
        HasPhaseNuNorm d γ b (∑ i, α i + ∑ i, β i) H →
        let rem := fun x v ↦
          (L_K.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H x) v).sum
        (∀ x v, phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v =
          guoLinearK d γ b (phasePartialDeriv α β H x) v + rem x v) ∧
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2) (volume.prod volume) ∧
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2) ≤
          C_comm * ∑ t ∈ L_K.toFinset,
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2 := by
  obtain ⟨L_K, hL_K_lt, hL_K_eq⟩ := exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β
  obtain ⟨C0, hC0_nn, hKS_inv⟩ := integrable_inv_nu_sq_guoKSplit_le hd hγ₀ hγ₁ hb
  have hQM_M := hasQMDecay_sqrt_standardMaxwellian d
  have hM_coeff : ∀ q : Fin d → ℕ, ∃ CM : ℝ, 0 ≤ CM ∧ ∀ v,
      |velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w)) v| ≤
        CM * qM d v := fun q ↦
    (hQM_M.velOnlyMultiDeriv q).2 0 |>.imp fun C ⟨hC, hbd⟩ ↦
      ⟨hC, fun v ↦ by simpa [velOnlyMultiDeriv_zero] using hbd v⟩
  choose C_M hCM_nn hCM_bd using hM_coeff
  let C_comm : ℝ := (L_K.length : ℝ) * (L_K.length : ℝ) *
    (∑ t ∈ L_K.toFinset, C0 * (C_M t.1 * C_M t.2.1) ^ 2 + 1)
  have hC_comm_nn : 0 ≤ C_comm := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hC0_nn (sq_nonneg _)) zero_le_one)
  refine ⟨L_K, C_comm, hL_K_lt, hC_comm_nn, fun α {H} hH_sm hH_fin hH_nu ↦ ?_⟩
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoCollisionFreq_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have h_pt : ∀ x v, phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v =
      guoLinearK d γ b (phasePartialDeriv α β H x) v +
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H x) v).sum := fun x v ↦ by
    rw [phasePartialDeriv_guoLinearK_vel_eq hd hγ₀ hγ₁ hb α β hH_sm hH_fin x v]
    have hK_split : guoLinearK d γ b (phasePartialDeriv α 0 H x) =
        guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α 0 H x) := by
      ext w; exact (guoKSplit_sqrt_maxwellian d γ b (phasePartialDeriv α 0 H x) w).symm
    have hbd_α0 : HasBoundedVelDerivs d (phasePartialDeriv α 0 H x) :=
      hasBoundedVelDerivs_phasePartialDeriv hH_sm hH_fin α 0 x
    have hvel_eq : ∀ (q : Fin d → ℕ) (w : EuclideanSpace ℝ (Fin d)),
        velOnlyMultiDeriv q (phasePartialDeriv α 0 H x) w = phasePartialDeriv α q H x w := by
      intro q w
      have hcomp := phasePartialDeriv_comp_phasePartialDeriv 0 q α 0
        ((hH_sm).of_infty (k := ∑ i, (0 : Fin d → ℕ) i + ∑ i, q i +
          (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1))
      simp only [zero_add, add_zero] at hcomp
      rw [velOnlyMultiDeriv_eq_phasePartialDeriv q _ x w, hcomp]
    rw [hK_split, hL_K_eq hQM_M hQM_M hbd_α0 v, guoKSplit_sqrt_maxwellian]
    have hmain_eq : phasePartialDeriv α β H x =
        velOnlyMultiDeriv β (phasePartialDeriv α 0 H x) := by
      ext w; exact (hvel_eq β w).symm
    rw [← hmain_eq]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    have ht_eq : phasePartialDeriv α t.2.2 H x =
        velOnlyMultiDeriv t.2.2 (phasePartialDeriv α 0 H x) := by
      ext w; exact (hvel_eq t.2.2 w).symm
    rw [ht_eq]
  refine ⟨h_pt, ?_⟩
  let rem : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
    (L_K.map fun t ↦ guoKSplit d γ b
      (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
      (phasePartialDeriv α t.2.2 H x) v).sum
  have hrem_eq : rem = fun x v ↦
      phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (H y) w) x v -
        guoLinearK d γ b (phasePartialDeriv α β H x) v := by
    ext x v; linarith [h_pt x v]
  have hrem_cont : Continuous (Function.uncurry rem) := by
    rw [hrem_eq]
    have h1 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
      (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hH_sm hH_fin).of_infty).continuous
    have hαβ_bd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α β H) :=
      (hasPhaseBoundedDerivs_of_infty hH_sm hH_fin _).phasePartialDeriv_bdd α β
    have h2 := (isPhaseSmooth_guoLinearK hd hγ₀ hγ₁ hb 0 hαβ_bd).continuous
    exact h1.sub h2
  have hterm_nu : ∀ t ∈ L_K, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2)
      (volume.prod volume) := fun t ht ↦ by
    refine hH_nu (α, t.2.2) (mem_phaseMultiIndices.mpr ?_)
    have hlt := hL_K_lt t ht; dsimp only; omega
  have hterm_inv : ∀ t ∈ L_K,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ *
          (guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) (volume.prod volume) ∧
      (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ *
          (guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) ≤
        (C0 * (C_M t.1 * C_M t.2.1) ^ 2) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 *
              (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2 := fun t _ ↦ by
    have hf1_c := ((hQM_M.velOnlyMultiDeriv t.1).1).continuous
    have hf2_c := ((hQM_M.velOnlyMultiDeriv t.2.1).1).continuous
    have hαt_bd : HasPhaseBoundedDerivs d 0 (phasePartialDeriv α t.2.2 H) :=
      (hasPhaseBoundedDerivs_of_infty hH_sm hH_fin _).phasePartialDeriv_bdd α t.2.2
    have hop_c : Continuous (Function.uncurry fun x v ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H x) v) :=
      continuous_guoKSplit_phase hd hγ₀ hγ₁ hb
        (hQM_M.velOnlyMultiDeriv t.1) (hQM_M.velOnlyMultiDeriv t.2.1) hαt_bd
        (fun x ↦ hasBoundedVelDerivs_phasePartialDeriv hH_sm hH_fin α t.2.2 x)
    exact phase_l2_lift_of_vel_inv_nu hd hγ₀ hγ₁ hb hop_c.aestronglyMeasurable
      (hterm_nu t ‹_›) (mul_nonneg hC0_nn (sq_nonneg _)) fun x hx_int ↦ by
        have hx_nu : guoNuMem d γ b (phasePartialDeriv α t.2.2 H x) :=
          ⟨(hαt_bd.1.continuous.comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
            hx_int⟩
        obtain ⟨_, hIx, hBx⟩ := hKS_inv (hCM_nn t.1) (hCM_nn t.2.1)
          hf1_c.measurable hf2_c.measurable (hCM_bd t.1) (hCM_bd t.2.1) hx_nu
        exact ⟨hIx, hBx⟩
  have hrem_sq_le : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2 ≤
        (L_K.length : ℝ) * (L_K.map fun t ↦
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum := fun q ↦ by
    have hsq := sq_list_sum_le_length_mul_sum_sq
      (L_K.map fun t ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 H q.1) q.2)
    rw [List.length_map, List.map_map] at hsq
    calc (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2
        ≤ (guoCollisionFreq d γ b q.2)⁻¹ *
            ((L_K.length : ℝ) * (L_K.map fun t ↦
              (guoKSplit d γ b
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (hν_pos q.2).le)
      _ = (L_K.length : ℝ) * (L_K.map fun t ↦
            (guoCollisionFreq d γ b q.2)⁻¹ *
              (guoKSplit d γ b
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum := by
          rw [← mul_assoc, mul_comm ((guoCollisionFreq d γ b q.2)⁻¹) (L_K.length : ℝ),
            mul_assoc, List.sum_map_mul_left]
  have hsum_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (L_K.length : ℝ) * (L_K.map fun t ↦
        (guoCollisionFreq d γ b q.2)⁻¹ *
          (guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) (volume.prod volume) := by
    refine Integrable.const_mul ?_ _
    have hL_int : ∀ (M : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ M, Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) (volume.prod volume)) →
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (M.map fun t ↦
            (guoCollisionFreq d γ b q.2)⁻¹ *
              (guoKSplit d γ b
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) (volume.prod volume) := by
      intro M hM
      induction M with
      | nil => simp only [List.map_nil, List.sum_nil]; exact integrable_zero _ _ _
      | cons hdM tlM ihM =>
        simp only [List.map_cons, List.sum_cons]
        exact (hM hdM (List.mem_cons_self ..)).add
          (ihM fun t ht ↦ hM t (List.mem_cons_of_mem _ ht))
    exact hL_int L_K fun t ht ↦ (hterm_inv t ht).1
  have hrem_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2) (volume.prod volume) :=
      (((hν_cont.comp continuous_snd).inv₀ fun q ↦ (hν_pos q.2).ne').mul
        (hrem_cont.pow 2)).aestronglyMeasurable
    refine hsum_int.mono' hm (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos q.2).le) (sq_nonneg _))]
    exact hrem_sq_le q
  refine ⟨hrem_int, ?_⟩
  have h1 := integral_mono hrem_int hsum_int hrem_sq_le
  rw [← Measure.volume_eq_prod] at h1
  rw [integral_const_mul] at h1
  have hint_sum_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (L_K.map fun t ↦
        (guoCollisionFreq d γ b q.2)⁻¹ *
          (guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) =
      (L_K.map fun t ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ *
          (guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum := by
    have hL_eq_int : ∀ (M : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ M, Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2) volume) →
        (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (M.map fun t ↦
            (guoCollisionFreq d γ b q.2)⁻¹ *
              (guoKSplit d γ b
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) =
        (M.map fun t ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b q.2)⁻¹ *
            (guoKSplit d γ b
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons hdM tlM ihM =>
        simp only [List.map_cons, List.sum_cons]
        have hsum_tl : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (tlM.map fun t ↦
              (guoCollisionFreq d γ b q.2)⁻¹ *
                (guoKSplit d γ b
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum) volume := by
          clear ihM
          induction tlM with
          | nil => simp only [List.map_nil, List.sum_nil]; exact integrable_zero _ _ _
          | cons hdt tlt iht =>
            simp only [List.map_cons, List.sum_cons]
            exact (hM hdt (List.mem_cons_of_mem _ (List.mem_cons_self ..))).add
              (iht fun t ht ↦ hM t (by
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht')))
        rw [integral_add (hM hdM (List.mem_cons_self ..)) hsum_tl,
          ihM fun t ht ↦ hM t (List.mem_cons_of_mem _ ht)]
    have hvol : (volume.prod volume : Measure
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) =
        volume := (Measure.volume_eq_prod (α := UnitAddTorus (Fin d))
          (β := EuclideanSpace ℝ (Fin d))).symm
    exact hL_eq_int L_K fun t ht ↦ hvol ▸ (hterm_inv t ht).1
  rw [hint_sum_eq] at h1
  have hlist_le : (L_K.map fun t ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ *
        (guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 H q.1) q.2) ^ 2).sum ≤
      (L_K.map fun t ↦ (C0 * (C_M t.1 * C_M t.2.1) ^ 2) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2).sum := by
    refine List.sum_le_sum fun t ht ↦ ?_
    simpa [Measure.volume_eq_prod] using (hterm_inv t ht).2
  let C_fac : ℝ := ∑ t ∈ L_K.toFinset, C0 * (C_M t.1 * C_M t.2.1) ^ 2 + 1
  let S_int : ℝ := ∑ t ∈ L_K.toFinset,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2
  let g_term : ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)) → ℝ := fun t ↦
    (C0 * (C_M t.1 * C_M t.2.1) ^ 2) *
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2
  have hfin_le : (L_K.map g_term).sum ≤ (L_K.length : ℝ) * (C_fac * S_int) := by
    have hbd_each : ∀ x ∈ L_K.map g_term, x ≤ C_fac * S_int := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have ht_fin : t ∈ L_K.toFinset := List.mem_toFinset.mpr ht
      have h1_le : C0 * (C_M t.1 * C_M t.2.1) ^ 2 ≤ C_fac := by
        dsimp only [C_fac]
        exact (Finset.single_le_sum (s := L_K.toFinset)
          (f := fun u ↦ C0 * (C_M u.1 * C_M u.2.1) ^ 2)
          (fun u _ ↦ mul_nonneg hC0_nn (sq_nonneg _)) ht_fin).trans
          (le_add_of_nonneg_right zero_le_one)
      have h2_le : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 * (phasePartialDeriv α t.2.2 H q.1 q.2) ^ 2) ≤ S_int :=
        Finset.single_le_sum (s := L_K.toFinset)
          (f := fun u ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b q.2 * (phasePartialDeriv α u.2.2 H q.1 q.2) ^ 2)
          (fun u _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _)) ht_fin
      exact mul_le_mul h1_le h2_le
        (integral_nonneg fun q ↦ mul_nonneg (hν_pos q.2).le (sq_nonneg _))
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hC0_nn (sq_nonneg _)) zero_le_one)
    calc (L_K.map g_term).sum
        ≤ (L_K.map g_term).length • (C_fac * S_int) := List.sum_le_length_nsmul _ _ hbd_each
      _ = (L_K.length : ℝ) * (C_fac * S_int) := by rw [List.length_map, nsmul_eq_mul]
  change (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2) ≤ C_comm * S_int
  calc (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b q.2)⁻¹ * (rem q.1 q.2) ^ 2)
      ≤ (L_K.length : ℝ) * _ := by simpa [Measure.volume_eq_prod] using h1
    _ ≤ (L_K.length : ℝ) * ((L_K.length : ℝ) * (C_fac * S_int)) :=
        mul_le_mul_of_nonneg_left (hlist_le.trans hfin_le) (Nat.cast_nonneg _)
    _ = C_comm * S_int := by dsimp only [C_comm, C_fac]; ring

end LinearKPhaseLift

end MeasureTheory
