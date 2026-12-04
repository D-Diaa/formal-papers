/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPicard
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDuhamelDeriv

/-!
# Local Picard Operator Bounds and Derivative Helpers

Provides scaling identities, FTC differentiation on closed intervals, derivative bounds for
$K$ and $\Gamma_R$, and bounded-function linearity of $K$ used by `GuoLocal`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section LocalBounds

lemma tendsto_finset_sum_loc {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_finset_sum_loc {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma phaseSobolevENorm_sub_lt_top_loc {d : ℕ} (k : ℕ)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : IsPhaseSmooth d ∞ g) (hg_fin : ∀ j : ℕ, phaseSobolevENorm j g < ⊤)
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ j : ℕ, phaseSobolevENorm j h < ⊤) :
    phaseSobolevENorm k (fun x v ↦ g x v - h x v) < ⊤ := by
  have hsub_fn : (fun x v ↦ g x v - h x v) = g - h := rfl
  rw [hsub_fn]
  refine phaseSobolevENorm_lt_top_of_l2 (hg_sm.sub hh_sm).of_infty fun p hp ↦ ?_
  have hord := mem_phaseMultiIndices.mp hp
  have hg2 := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
    (hg_sm.of_infty (k := k)) (hg_fin k) hord
  have hh2 := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
    (hh_sm.of_infty (k := k)) (hh_fin k) hord
  have hsm_p := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
    (hg_sm.sub hh_sm).of_infty
  refine ((hg2.add hh2).const_mul 2).mono'
    (hsm_p.continuous.pow 2).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hpt := congrFun (congrFun (phasePartialDeriv_sub p.1 p.2 hg_sm.of_infty hh_sm.of_infty)
    q.1) q.2
  rw [Real.norm_of_nonneg (sq_nonneg _), hpt]
  dsimp only [Pi.sub_apply, Pi.add_apply]
  nlinarith [sq_nonneg (phasePartialDeriv p.1 p.2 g q.1 q.2 +
    phasePartialDeriv p.1 p.2 h q.1 q.2)]

lemma isPhaseSmooth_guoGammaWith_infty {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_meas : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ m : ℕ, HasPhaseBoundedDerivs d m g)
    (hh : ∀ m : ℕ, HasPhaseBoundedDerivs d m h) :
    IsPhaseSmooth d ∞ (fun x v ↦ guoGammaWith d γ b θ (g x) (h x) v) := fun x₀ ↦
  contDiff_infty.mpr fun k ↦
    isPhaseSmooth_guoGammaWith hd hγ₀ hγ₁ hb hθ_meas hθ_bd k (hg (2 * k)) (hh (2 * k)) x₀

lemma guoGammaRawWith_smul_left (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaRawWith d γ b θ (fun w ↦ c * g w) h v = c * guoGammaRawWith d γ b θ g h v := by
  rw [guoGammaRawWith_def, guoGammaRawWith_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun uω ↦ ?_)
  ring

lemma guoGammaRawWith_smul_right (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaRawWith d γ b θ g (fun w ↦ c * h w) v = c * guoGammaRawWith d γ b θ g h v := by
  rw [guoGammaRawWith_def, guoGammaRawWith_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun uω ↦ ?_)
  ring

lemma guoGammaWith_smul_left (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ (fun w ↦ c * g w) h v = c * guoGammaWith d γ b θ g h v := by
  simp only [guoGammaWith_def, guoGammaRawWith_smul_left, guoGammaRawWith_smul_right]
  ring

lemma guoGammaWith_smul_right (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaWith d γ b θ g (fun w ↦ c * h w) v = c * guoGammaWith d γ b θ g h v := by
  simp only [guoGammaWith_def, guoGammaRawWith_smul_left, guoGammaRawWith_smul_right]
  ring

lemma hasDerivWithinAt_Icc_of_FTC_cont {a b : ℝ} (hab : a < b)
    {F F' : ℝ → ℝ} (hF_eq : ∀ t ∈ Set.Icc a b, F t - F a = ∫ s in a..t, F' s)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt F (F' t) (Set.Icc a b) t := by
  let F_ext : ℝ → ℝ := fun r ↦ F' (Set.projIcc a b hab.le r)
  have hF_ext_cont : Continuous F_ext :=
    hF'_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (Set.projIcc a b hab.le r).2
  have hF_fun : ∀ s ∈ Set.Icc a b, F s = F a + ∫ r in a..s, F_ext r := by
    intro s hs
    have hint : ∫ r in a..s, F' r = ∫ r in a..s, F_ext r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hrIcc : r ∈ Set.Icc a b :=
        Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hab.le) hs hr
      dsimp only [F_ext]
      rw [Set.projIcc_of_mem hab.le hrIcc]
    linarith [hF_eq s hs, hint]
  have hder_int : HasDerivWithinAt (fun s ↦ ∫ r in a..s, F_ext r) (F_ext t) (Set.Icc a b) t :=
    (intervalIntegral.integral_hasDerivAt_right (hF_ext_cont.intervalIntegrable a t)
      hF_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hF_ext_cont.continuousAt).hasDerivWithinAt
  have hder_add := (hder_int.const_add (F a)).congr (fun s hs ↦ hF_fun s hs) (hF_fun t ht)
  have hFt : F_ext t = F' t := by dsimp only [F_ext]; rw [Set.projIcc_of_mem hab.le ht]
  rwa [hFt] at hder_add

lemma isPhaseSmooth_transportOp_infty {d : ℕ}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d ∞ f) : IsPhaseSmooth d ∞ (transportOp f) := fun x₀ ↦
  contDiff_infty.mpr fun n ↦ (hf.of_infty (k := n + 1)).transportOp_smooth x₀

lemma hasDerivWithinAt_picard_step_rhs {d : ℕ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ}
    {R Δt : ℝ} (hΔt : 0 ≤ Δt)
    {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_sm : IsPhaseSmooth d ∞ φ₀)
    {g : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsDuhamelForcing d Δt (picardForcing d γ b R g))
    (α β : Fin d → ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) Δt)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    let uNext := picardStep d γ b R φ₀ g
    HasDerivWithinAt (fun s ↦ phasePartialDeriv α β (uNext s) x v)
      (phasePartialDeriv α β (fun y w ↦
        -(transportOp (uNext t) y w) - guoCollisionFreq d γ b w * uNext t y w +
          picardForcing d γ b R g t y w) x v)
      (Set.Icc (0 : ℝ) Δt) t := by
  intro uNext
  have hS := (hasDerivAt_phasePartialDeriv_guoS hγ₀ hγ₁ b hφ_sm α β t x v).hasDerivWithinAt
    (s := Set.Icc (0 : ℝ) Δt)
  have hD := hasDerivWithinAt_phasePartialDeriv_guoDuhamel hγ₀ hγ₁ b hΔt hg α β ht x v
  have hS_sm : IsPhaseSmooth d ∞ (guoS d γ b t φ₀) :=
    isPhaseSmooth_guoS hγ₀ hγ₁ b t hφ_sm
  have hD_sm : IsPhaseSmooth d ∞ (guoDuhamel d γ b (picardForcing d γ b R g) t) :=
    isPhaseSmooth_guoDuhamel hγ₀ hγ₁ b hg ht
  have hν_sm : IsPhaseSmooth d ∞ (fun (_ : UnitAddTorus (Fin d)) w ↦
      guoCollisionFreq d γ b w) :=
    fun _ ↦ (contDiff_guoCollisionFreq hγ₀ hγ₁ b).comp contDiff_snd
  have hS_rhs_sm : IsPhaseSmooth d ∞ (fun y w ↦
      -(transportOp (guoS d γ b t φ₀) y w) -
        guoCollisionFreq d γ b w * guoS d γ b t φ₀ y w) :=
    ((isPhaseSmooth_transportOp_infty hS_sm).neg).sub (hν_sm.mul hS_sm)
  have hD_rhs_sm : IsPhaseSmooth d ∞ (fun y w ↦
      -(transportOp (guoDuhamel d γ b (picardForcing d γ b R g) t) y w) -
        guoCollisionFreq d γ b w * guoDuhamel d γ b (picardForcing d γ b R g) t y w +
        picardForcing d γ b R g t y w) :=
    (((isPhaseSmooth_transportOp_infty hD_sm).neg).sub (hν_sm.mul hD_sm)).add (hg.smooth t ht)
  have hder_eq : phasePartialDeriv α β (fun y w ↦
        -(transportOp (guoS d γ b t φ₀) y w) -
          guoCollisionFreq d γ b w * guoS d γ b t φ₀ y w) x v +
      phasePartialDeriv α β (fun y w ↦
        -(transportOp (guoDuhamel d γ b (picardForcing d γ b R g) t) y w) -
          guoCollisionFreq d γ b w * guoDuhamel d γ b (picardForcing d γ b R g) t y w +
          picardForcing d γ b R g t y w) x v =
      phasePartialDeriv α β (fun y w ↦
        -(transportOp (uNext t) y w) - guoCollisionFreq d γ b w * uNext t y w +
          picardForcing d γ b R g t y w) x v := by
    have hadd := congrFun (congrFun
      (phasePartialDeriv_add α β hS_rhs_sm.of_infty hD_rhs_sm.of_infty) x) v
    refine hadd.symm.trans ?_
    have hfun : (fun y w ↦
          -(transportOp (guoS d γ b t φ₀) y w) -
            guoCollisionFreq d γ b w * guoS d γ b t φ₀ y w) +
        (fun y w ↦
          -(transportOp (guoDuhamel d γ b (picardForcing d γ b R g) t) y w) -
            guoCollisionFreq d γ b w * guoDuhamel d γ b (picardForcing d γ b R g) t y w +
            picardForcing d γ b R g t y w) =
        fun y w ↦
          -(transportOp (uNext t) y w) - guoCollisionFreq d γ b w * uNext t y w +
            picardForcing d γ b R g t y w := by
      ext y w
      have htr : transportOp (uNext t) y w =
          transportOp (guoS d γ b t φ₀) y w +
            transportOp (guoDuhamel d γ b (picardForcing d γ b R g) t) y w := by
        have hu_eq : uNext t = guoS d γ b t φ₀ +
            guoDuhamel d γ b (picardForcing d γ b R g) t := rfl
        rw [hu_eq]
        simp only [transportOp_def,
          torusDeriv_add (hS_sm.of_infty (k := 1)) (hD_sm.of_infty (k := 1)),
          Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hu_pt : uNext t y w = guoS d γ b t φ₀ y w +
          guoDuhamel d γ b (picardForcing d γ b R g) t y w := rfl
      dsimp only [Pi.add_apply]
      rw [htr, hu_pt]; ring
    rw [← hfun]
  rw [← hder_eq]
  refine (hS.add hD).congr (fun s hs ↦ ?_) ?_
  · have hSs := isPhaseSmooth_guoS hγ₀ hγ₁ b s hφ_sm
    have hDs := isPhaseSmooth_guoDuhamel hγ₀ hγ₁ b hg hs
    have hu_eq : uNext s = guoS d γ b s φ₀ +
        guoDuhamel d γ b (picardForcing d γ b R g) s := rfl
    rw [hu_eq]
    simpa only [Pi.add_apply] using
      congrFun (congrFun (phasePartialDeriv_add α β hSs.of_infty hDs.of_infty) x) v
  · have hu_eq : uNext t = guoS d γ b t φ₀ +
        guoDuhamel d γ b (picardForcing d γ b R g) t := rfl
    rw [hu_eq]
    simpa only [Pi.add_apply] using
      congrFun (congrFun (phasePartialDeriv_add α β hS_sm.of_infty hD_sm.of_infty) x) v

lemma abs_phasePartialDeriv_guoLinearK_const_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α β : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧
      ∀ {D : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ D → (∀ k : ℕ, phaseSobolevENorm k D < ⊤) →
        ∀ {ε : ℝ}, 0 ≤ ε →
          ∀ {x : UnitAddTorus (Fin d)},
            (∀ β' : Fin d → ℕ, ∑ i, β' i ≤ ∑ i, β i →
              ∀ w, |phasePartialDeriv α β' D x w| ≤ ε) →
            |phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (D y) w) x v| ≤ ε * C_v := by
  obtain ⟨L_K, hLK_lt, hLK_eq⟩ := exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β
  choose C_f hCf_nn hCf_bd using fun q : Fin d → ℕ ↦
    exists_velOnlyMultiDeriv_sqrtM_f2_maj (d := d) q
  have hCf_qM : ∀ q w,
      |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
        C_f q * qM d w := fun q w ↦ by
    refine (hCf_bd q w).trans (mul_le_mul_of_nonneg_left ?_ (hCf_nn q))
    have hpos : (1 : ℝ) ≤ 1 + ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    calc (1 + ‖w‖ ^ 2)⁻¹ * qM d w ≤ 1 * qM d w :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (qM_pos w).le
      _ = qM d w := one_mul _
  let f₂₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
  let E1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let K2G1 := guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ E1 v
  let K2S1 := guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ E1 v
  let K1S1 := guoK1Split d γ b (qM d) f₂₀ E1 v
  have hK_nn : 0 ≤ K2G1 + K2S1 + K1S1 := by
    have h1 : 0 ≤ K2G1 := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (symCutoffProfile_nonneg b _)) (qM_pos _).le)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) zero_le_one
    have h2 : 0 ≤ K2S1 := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (symCutoffProfile_nonneg b _)) (qM_pos _).le)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) zero_le_one
    have h3 : 0 ≤ K1S1 := mul_nonneg (mul_nonneg (gradCutoffConst_pos hd hb).le (qM_pos v).le)
      (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) zero_le_one)
    linarith
  let C_K : ℝ := C_f 0 * C_f 0 + (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum
  have hCK_nn : 0 ≤ C_K :=
    add_nonneg (mul_nonneg (hCf_nn 0) (hCf_nn 0))
      (List.sum_nonneg fun _ hx ↦ by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        exact mul_nonneg (hCf_nn t.1) (hCf_nn t.2.1))
  refine ⟨C_K * (K2G1 + K2S1 + K1S1), mul_nonneg hCK_nn hK_nn,
    fun {D} hD_sm hD_fin {ε} hε {x} hDx ↦ ?_⟩
  rw [phasePartialDeriv_guoLinearK_vel_eq hd hγ₀ hγ₁ hb α β hD_sm hD_fin x v]
  have hD_bdd : ∀ m, HasPhaseBoundedDerivs d m D :=
    fun m ↦ hasPhaseBoundedDerivs_of_infty hD_sm hD_fin m
  have hg_bd : ∀ β' : Fin d → ℕ, ∑ i, β' i ≤ ∑ i, β i →
      HasBoundedVelDerivs d (phasePartialDeriv α β' D x) ∧
      Measurable (phasePartialDeriv α β' D x) ∧
      (∀ w, |phasePartialDeriv α β' D x w| ≤ ε) := fun β' hβ' ↦ by
    have hb' : HasBoundedVelDerivs d (phasePartialDeriv α β' D x) := by
      refine ⟨contDiff_infty.mpr fun n ↦ ?_, fun q ↦ ?_⟩
      · have hsm' := IsPhaseSmooth.phasePartialDeriv_smooth (k := n) α β' hD_sm.of_infty
        have h0 : phasePartialDeriv α β' D x =
            fun w ↦ phasePartialDeriv α β' D (x + toUnitAddTorus 0) w := by ext w; simp
        rw [h0]
        exact (hsm' x).comp (contDiff_const.prodMk contDiff_id)
      · obtain ⟨C, hC_nn, hC⟩ :=
          (hD_bdd (∑ i, α i + ∑ i, β' i + ∑ i, q i)).2 α (q + β') (by
            simp only [Finset.sum_add_distrib, Pi.add_apply]; omega)
        refine ⟨C, hC_nn, fun w ↦ ?_⟩
        rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
          phasePartialDeriv_comp_phasePartialDeriv 0 q α β' hD_sm.of_infty, zero_add]
        exact hC x w
    exact ⟨hb', hb'.1.continuous.measurable, hDx β' hβ'⟩
  have hK_eq0 := hLK_eq (hasQMDecay_sqrt_standardMaxwellian d)
    (hasQMDecay_sqrt_standardMaxwellian d) (hg_bd 0 (by simp)).1 v
  have hKS_0 : guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α 0 D x) =
      guoLinearK d γ b (phasePartialDeriv α 0 D x) := by
    ext w; exact guoKSplit_sqrt_maxwellian d γ b (phasePartialDeriv α 0 D x) w
  have hrew1 : velOnlyMultiDeriv β (phasePartialDeriv α 0 D x) = phasePartialDeriv α β D x := by
    ext w; rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
      phasePartialDeriv_comp_phasePartialDeriv 0 β α 0 hD_sm.of_infty, zero_add, add_zero]
  have hrew2 : ∀ t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ),
      velOnlyMultiDeriv t.2.2 (phasePartialDeriv α 0 D x) = phasePartialDeriv α t.2.2 D x :=
    fun t ↦ by
      ext w; rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
        phasePartialDeriv_comp_phasePartialDeriv 0 t.2.2 α 0 hD_sm.of_infty, zero_add, add_zero]
  have hK_split : velOnlyMultiDeriv β (guoLinearK d γ b (phasePartialDeriv α 0 D x)) v =
      guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α β D x) v +
      (L_K.map fun t ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 D x) v).sum := by
    rw [hKS_0] at hK_eq0
    simpa only [hrew1, hrew2] using hK_eq0
  have h_sqrt_meas : ∀ q : Fin d → ℕ,
      Measurable (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w))) := fun q ↦
    (contDiff_velOnlyMultiDeriv (k := 0) q
      ((contDiff_sqrt_standardMaxwellian d).of_le (by simp))).continuous.measurable
  let Eε : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ ε
  have hK2G_ε : guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ Eε v = ε * K2G1 := by
    simp only [guoK2GainSplit_def, K2G1, Eε, E1, mul_one]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
    have hin : (∫ uω, ‖v - vStar‖ ^ γ *
          symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          qM d vStar * f₂₀ (elasticPostVelStar v vStar uω) * ε ∂sphereSurfaceMeasure d) =
        ε * ∫ uω, ‖v - vStar‖ ^ γ *
          symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          qM d vStar * f₂₀ (elasticPostVelStar v vStar uω) ∂sphereSurfaceMeasure d := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun uω ↦ ?_); ring
    dsimp only; rw [hin]
  have hK2S_ε : guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ Eε v = ε * K2S1 := by
    simp only [guoK2StarSplit_def, K2S1, Eε, E1, mul_one]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun vStar ↦ ?_)
    have hin : (∫ uω, ‖v - vStar‖ ^ γ *
          symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          qM d vStar * f₂₀ (elasticPostVel v vStar uω) * ε ∂sphereSurfaceMeasure d) =
        ε * ∫ uω, ‖v - vStar‖ ^ γ *
          symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          qM d vStar * f₂₀ (elasticPostVel v vStar uω) ∂sphereSurfaceMeasure d := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun uω ↦ ?_); ring
    dsimp only; rw [hin]
  have hK1S_ε : guoK1Split d γ b (qM d) f₂₀ Eε v = ε * K1S1 := by
    simp only [guoK1Split_def, K1S1, Eε, E1, mul_one]
    have heq : (∫ vStar, ‖v - vStar‖ ^ γ * f₂₀ vStar * ε) =
        ε * ∫ vStar, ‖v - vStar‖ ^ γ * f₂₀ vStar := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun vStar ↦ ?_); ring
    rw [heq]; ring
  have hKsum_ε : guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ Eε v +
      guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ Eε v +
      guoK1Split d γ b (qM d) f₂₀ Eε v = ε * (K2G1 + K2S1 + K1S1) := by
    rw [hK2G_ε, hK2S_ε, hK1S_ε]; ring
  have hmain : |guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α β D x) v| ≤
      (C_f 0 * C_f 0) * (ε * (K2G1 + K2S1 + K1S1)) := by
    rw [← hKsum_ε]
    simpa only [velOnlyMultiDeriv_zero] using
      abs_guoKSplit_le hd hγ₀ hγ₁ hb (hCf_nn 0) (hCf_nn 0) hε
        (h_sqrt_meas 0) (h_sqrt_meas 0) (hg_bd β le_rfl).2.1 measurable_const
        (hCf_qM 0) (hCf_bd 0) (fun _ ↦ hε) (fun _ ↦ le_rfl) (hg_bd β le_rfl).2.2 v
  have hrem : |(L_K.map fun t ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv α t.2.2 D x) v).sum| ≤
      (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum * (ε * (K2G1 + K2S1 + K1S1)) := by
    have hlist : ∀ L' : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)),
        (∀ t ∈ L', ∑ i, t.2.2 i < ∑ i, β i) →
        |(L'.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 D x) v).sum| ≤
        (L'.map fun t ↦ C_f t.1 * C_f t.2.1).sum * (ε * (K2G1 + K2S1 + K1S1)) := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        have ht_bd := hg_bd t.2.2 (hL' t (by simp)).le
        have ht := abs_guoKSplit_le hd hγ₀ hγ₁ hb (hCf_nn t.1) (hCf_nn t.2.1) hε
          (h_sqrt_meas t.1) (h_sqrt_meas t.2.1) ht_bd.2.1 measurable_const
          (hCf_qM t.1) (hCf_bd t.2.1) (fun _ ↦ hε) (fun _ ↦ le_rfl) ht_bd.2.2 v
        dsimp only at ht
        dsimp only [Eε] at hKsum_ε
        rw [hKsum_ε] at ht
        exact (abs_add_le _ _).trans (add_le_add ht (ih fun u hu ↦ hL' u (by simp [hu])))
    exact hlist L_K hLK_lt
  rw [hK_split]
  calc |guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α β D x) v +
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 D x) v).sum|
      ≤ C_K * (ε * (K2G1 + K2S1 + K1S1)) := (abs_add_le _ _).trans (by
          dsimp only [C_K]; linarith [hmain, hrem])
    _ = ε * (C_K * (K2G1 + K2S1 + K1S1)) := by ring

lemma abs_phasePartialDeriv_guoGammaWith_const_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) (α β : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ A → (∀ k : ℕ, phaseSobolevENorm k A < ⊤) →
        IsPhaseSmooth d ∞ B → (∀ k : ℕ, phaseSobolevENorm k B < ⊤) →
        ∀ {ε M : ℝ}, 0 < ε → 0 ≤ M →
          (∀ α' β' : Fin d → ℕ,
            ∑ i, α' i + ∑ i, β' i ≤ ∑ i, α i + ∑ i, β i →
            ∀ x w, |phasePartialDeriv α' β' A x w| ≤ ε ∧
              |phasePartialDeriv α' β' B x w| ≤ M) →
          ∀ x,
            |phasePartialDeriv α β (fun y w ↦
              guoGammaWith d γ b (thetaR γ R) (A y) (B y) w) x v| ≤
              ε * M * C_v := by
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  choose C_f hCf_nn hCf_bd using fun q : Fin d → ℕ ↦
    exists_velOnlyMultiDeriv_sqrtM_f2_maj (d := d) q
  have hCf_qM : ∀ q w,
      |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
        C_f q * qM d w := fun q w ↦ by
    refine (hCf_bd q w).trans (mul_le_mul_of_nonneg_left ?_ (hCf_nn q))
    have hpos : (1 : ℝ) ≤ 1 + ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    calc (1 + ‖w‖ ^ 2)⁻¹ * qM d w ≤ 1 * qM d w :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (qM_pos w).le
      _ = qM d w := one_mul _
  let Econst : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let G_gain1 := guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
    (gainShiftA d) (gainShiftB d) (qM d) Econst Econst 0 v
  let G_loss1 := guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
    (lossShiftA d) (lossShiftB d) (qM d) Econst Econst 0 v
  have hGg_nn : 0 ≤ G_gain1 := integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (thetaR_nonneg γ R _))
      (mul_nonneg (mul_nonneg (qM_pos _).le zero_le_one) zero_le_one)
  have hGl_nn : 0 ≤ G_loss1 := integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (thetaR_nonneg γ R _))
      (mul_nonneg (mul_nonneg (qM_pos _).le zero_le_one) zero_le_one)
  have hL_gam_ex : ∀ (hm : 1 ≤ ∑ i, α i + ∑ i, β i),
      ∃ L_g : List ((Fin d → ℕ) ×
          ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ L_g, t.2.1.1 + t.2.2.1 = α ∧ t.1 + t.2.1.2 + t.2.2.2 = β ∧
          ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
          ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) ∧
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) g →
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) h →
          ∀ x v,
            phasePartialDeriv α β
                (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) x v =
              guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β g x) (h x) v +
              guoGammaWith d γ b (thetaR γ R) (g x) (phasePartialDeriv α β h x) v +
              (1 / 2 : ℝ) * ((L_g.map fun t ↦
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v).sum +
              (L_g.map fun t ↦
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 h)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 g) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 h)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 g) x v).sum) := fun hm ↦ by
    obtain ⟨L_g, hLg1, hLg2⟩ := exists_phasePartialDeriv_guoGammaWith (d := d) α β hm
    exact ⟨L_g, hLg1, fun hg hh_b x v ↦ hLg2 hd hγ₀ hγ₁ hb hth_m hth_bd hg hh_b x v⟩
  let L_gam : List ((Fin d → ℕ) ×
      ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) :=
    if hm : 1 ≤ ∑ i, α i + ∑ i, β i then (hL_gam_ex hm).choose else []
  let C_gam : ℝ := 2 + (L_gam.map fun t ↦ C_f t.1).sum
  have hC_gam_nn : 0 ≤ C_gam :=
    add_nonneg (by norm_num) (List.sum_nonneg fun _ hx ↦ by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact hCf_nn t.1)
  have h_sqrt_meas : ∀ q : Fin d → ℕ,
      Measurable (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w))) := fun q ↦
    (contDiff_velOnlyMultiDeriv (k := 0) q
      ((contDiff_sqrt_standardMaxwellian d).of_le (by simp))).continuous.measurable
  refine ⟨C_gam * (G_gain1 + G_loss1), mul_nonneg hC_gam_nn (add_nonneg hGg_nn hGl_nn),
    fun {A B} hA_sm hA_fin hB_sm hB_fin {ε M} hε hM hAB x ↦ ?_⟩
  by_cases hM0 : M = 0
  · subst hM0
    have hB0 : ∀ y w, B y w = 0 := fun y w ↦ by
      have hb0 := (hAB 0 0 (by simp) y w).2
      rw [phasePartialDeriv_zero_zero] at hb0
      exact abs_nonpos_iff.mp hb0
    have hgam0 : (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (A y) (B y) w) =
        fun _ _ ↦ (0 : ℝ) := by
      ext y w
      have hBy : B y = fun _ ↦ (0 : ℝ) := funext (hB0 y)
      rw [hBy, guoGammaWith_def, guoGammaRawWith_def, guoGammaRawWith_def]
      simp [integral_zero]
    rw [hgam0]
    have hpd0 : phasePartialDeriv α β (fun _ _ ↦ (0 : ℝ)) x v = 0 := by
      have hpt := congrFun (congrFun (phasePartialDeriv_neg α β
        (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ))) x) v
      change phasePartialDeriv α β (fun _ _ ↦ -(0 : ℝ)) x v =
        -phasePartialDeriv α β (fun _ _ ↦ (0 : ℝ)) x v at hpt
      rw [neg_zero] at hpt; linarith
    rw [hpd0, abs_zero, mul_zero, zero_mul]
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  let A' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y w ↦ ε⁻¹ * A y w
  let B' : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y w ↦ M⁻¹ * B y w
  have hA'_sm : IsPhaseSmooth d ∞ A' := hA_sm.const_mul ε⁻¹
  have hB'_sm : IsPhaseSmooth d ∞ B' := hB_sm.const_mul M⁻¹
  have hA'_bdd : ∀ m, HasPhaseBoundedDerivs d m A' := fun m ↦
    hasPhaseBoundedDerivs_of_infty hA'_sm (fun k ↦ by
      have hfin := hA_fin k
      exact phaseSobolevENorm_lt_top_of_l2 hA'_sm.of_infty fun p hp ↦ by
        have hp_l2 := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top hA_sm.of_infty
          hfin (mem_phaseMultiIndices.mp hp)
        have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 A' q.1 q.2) ^ 2) =
            fun q ↦ (ε⁻¹) ^ 2 * (phasePartialDeriv p.1 p.2 A q.1 q.2) ^ 2 := by
          ext q
          have hpd := congrFun (congrFun (phasePartialDeriv_const_mul ε⁻¹ p.1 p.2 A) q.1) q.2
          change (phasePartialDeriv p.1 p.2 (ε⁻¹ • A) q.1 q.2) ^ 2 = _
          rw [hpd]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [heq]; exact hp_l2.const_mul _) m
  have hB'_bdd : ∀ m, HasPhaseBoundedDerivs d m B' := fun m ↦
    hasPhaseBoundedDerivs_of_infty hB'_sm (fun k ↦ by
      have hfin := hB_fin k
      exact phaseSobolevENorm_lt_top_of_l2 hB'_sm.of_infty fun p hp ↦ by
        have hp_l2 := integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top hB_sm.of_infty
          hfin (mem_phaseMultiIndices.mp hp)
        have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 B' q.1 q.2) ^ 2) =
            fun q ↦ (M⁻¹) ^ 2 * (phasePartialDeriv p.1 p.2 B q.1 q.2) ^ 2 := by
          ext q
          have hpd := congrFun (congrFun (phasePartialDeriv_const_mul M⁻¹ p.1 p.2 B) q.1) q.2
          change (phasePartialDeriv p.1 p.2 (M⁻¹ • B) q.1 q.2) ^ 2 = _
          rw [hpd]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [heq]; exact hp_l2.const_mul _) m
  have hAB_gam_smul : (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (A y) (B y) w) =
      fun y w ↦ (ε * M) * guoGammaWith d γ b (thetaR γ R) (A' y) (B' y) w := by
    ext y w
    have h1 : A y = fun u ↦ ε * A' y u := by ext u; simp only [A']; field_simp
    have h2 : B y = fun u ↦ M * B' y u := by ext u; simp only [B']; field_simp
    rw [h1, h2, guoGammaWith_smul_left, guoGammaWith_smul_right]; ring
  have hpd_scale : phasePartialDeriv α β
      (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (A y) (B y) w) x v =
      (ε * M) * phasePartialDeriv α β
        (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (A' y) (B' y) w) x v := by
    rw [hAB_gam_smul]
    exact congrFun (congrFun (phasePartialDeriv_const_mul (ε * M) α β
      (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (A' y) (B' y) w)) x) v
  have hA'_bd : ∀ α' β' : Fin d → ℕ,
      ∑ i, α' i + ∑ i, β' i ≤ ∑ i, α i + ∑ i, β i →
      Measurable (phasePartialDeriv α' β' A' x) ∧
      (∀ w, |phasePartialDeriv α' β' A' x w| ≤ 1) := fun α' β' hord ↦ by
    have hm : Measurable (phasePartialDeriv α' β' A' x) :=
      ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α' β'
        hA'_sm.of_infty).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    refine ⟨hm, fun w ↦ ?_⟩
    have hpd := congrFun (congrFun (phasePartialDeriv_const_mul ε⁻¹ α' β' A) x) w
    change |phasePartialDeriv α' β' (ε⁻¹ • A) x w| ≤ 1
    rw [hpd]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    rw [inv_mul_le_iff₀ hε, mul_one]; exact (hAB α' β' hord x w).1
  have hB'_bd : ∀ α' β' : Fin d → ℕ,
      ∑ i, α' i + ∑ i, β' i ≤ ∑ i, α i + ∑ i, β i →
      Measurable (phasePartialDeriv α' β' B' x) ∧
      (∀ w, |phasePartialDeriv α' β' B' x w| ≤ 1) := fun α' β' hord ↦ by
    have hm : Measurable (phasePartialDeriv α' β' B' x) :=
      ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α' β'
        hB'_sm.of_infty).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    refine ⟨hm, fun w ↦ ?_⟩
    have hpd := congrFun (congrFun (phasePartialDeriv_const_mul M⁻¹ α' β' B) x) w
    change |phasePartialDeriv α' β' (M⁻¹ • B) x w| ≤ 1
    rw [hpd]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact (hAB α' β' hord x w).2
  have hmain_bd : |phasePartialDeriv α β
      (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (A' y) (B' y) w) x v| ≤
      C_gam * (G_gain1 + G_loss1) := by
    by_cases hm : 1 ≤ ∑ i, α i + ∑ i, β i
    · have hLg_spec := (hL_gam_ex hm).choose_spec
      have hLg_eq : L_gam = (hL_gam_ex hm).choose := by dsimp only [L_gam]; split_ifs; rfl
      have heq := hLg_spec.2 (hA'_bdd _) (hB'_bdd _) x v
      rw [← hLg_eq] at heq hLg_spec
      rw [heq]
      have h1 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR zero_le_one measurable_const
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        (hA'_bd α β le_rfl).1 (hB'_bd 0 0 (by simp)).1
        (hA'_bd α β le_rfl).2
        (by simpa only [phasePartialDeriv_zero_zero] using (hB'_bd 0 0 (by simp)).2) v
      have h2 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR zero_le_one measurable_const
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        (hA'_bd 0 0 (by simp)).1 (hB'_bd α β le_rfl).1
        (by simpa only [phasePartialDeriv_zero_zero] using (hA'_bd 0 0 (by simp)).2)
        (hB'_bd α β le_rfl).2 v
      have hsum_bd : ∀ {U V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ α' β' : Fin d → ℕ,
            ∑ i, α' i + ∑ i, β' i ≤ ∑ i, α i + ∑ i, β i →
            Measurable (phasePartialDeriv α' β' U x) ∧
            (∀ w, |phasePartialDeriv α' β' U x w| ≤ 1)) →
          (∀ α' β' : Fin d → ℕ,
            ∑ i, α' i + ∑ i, β' i ≤ ∑ i, α i + ∑ i, β i →
            Measurable (phasePartialDeriv α' β' V x) ∧
            (∀ w, |phasePartialDeriv α' β' V x w| ≤ 1)) →
          |(L_gam.map fun t ↦
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d)
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv t.2.1.1 t.2.1.2 U)
              (phasePartialDeriv t.2.2.1 t.2.2.2 V) x v -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (lossShiftA d) (lossShiftB d)
              (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (phasePartialDeriv t.2.1.1 t.2.1.2 U)
              (phasePartialDeriv t.2.2.1 t.2.2.2 V) x v).sum| ≤
            (L_gam.map fun t ↦ C_f t.1).sum * (G_gain1 + G_loss1) := by
        intro U V hU hV
        have hlist : ∀ L' : List ((Fin d → ℕ) ×
              ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
            (∀ t ∈ L', ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
              ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) →
            |(L'.map fun t ↦
              guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                (gainShiftA d) (gainShiftB d)
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv t.2.1.1 t.2.1.2 U)
                (phasePartialDeriv t.2.2.1 t.2.2.2 V) x v -
              guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                (lossShiftA d) (lossShiftB d)
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv t.2.1.1 t.2.1.2 U)
                (phasePartialDeriv t.2.2.1 t.2.2.2 V) x v).sum| ≤
            (L'.map fun t ↦ C_f t.1).sum * (G_gain1 + G_loss1) := by
          intro L' hL'
          induction L' with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            have ht := hL' t (by simp)
            have hgU := hU t.2.1.1 t.2.1.2 ht.1.le
            have hgV := hV t.2.2.1 t.2.2.2 ht.2.le
            have htg := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
              (continuous_gainShiftA d) (continuous_gainShiftB d) (hCf_nn t.1)
              (h_sqrt_meas t.1) (hCf_qM t.1) zero_le_one measurable_const
              (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hgU.1 hgV.1 hgU.2 hgV.2 v
            have htl := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
              (continuous_lossShiftA d) (continuous_lossShiftB d) (hCf_nn t.1)
              (h_sqrt_meas t.1) (hCf_qM t.1) zero_le_one measurable_const
              (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hgU.1 hgV.1 hgU.2 hgV.2 v
            have hdiff : |guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 U)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 V) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 U)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 V) x v| ≤
                C_f t.1 * (G_gain1 + G_loss1) :=
              (abs_sub _ _).trans (by linarith [htg, htl])
            exact (abs_add_le _ _).trans
              (add_le_add hdiff (ih fun u hu ↦ hL' u (by simp [hu])))
        exact hlist L_gam fun t ht ↦ ⟨(hLg_spec.1 t ht).2.2.1, (hLg_spec.1 t ht).2.2.2⟩
      rw [phasePartialDeriv_zero_zero] at h1 h2
      have h12 := (abs_add_le _ _).trans (add_le_add h1 h2)
      have hsum2 := (abs_add_le _ _).trans (add_le_add
        (hsum_bd hA'_bd hB'_bd) (hsum_bd hB'_bd hA'_bd))
      have h3 := (abs_mul (1 / 2 : ℝ) _).trans_le
        (mul_le_mul_of_nonneg_left hsum2 (abs_nonneg (1 / 2 : ℝ)))
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
      have htri := (abs_add_le _ _).trans (add_le_add h12 h3)
      dsimp only [C_gam]; linarith [htri]
    · have hα0 : α = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_univ i)
      have hβ0 : β = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_univ i)
      subst hα0; subst hβ0
      rw [phasePartialDeriv_zero_zero]
      have h00 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR zero_le_one measurable_const
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        (hA'_bd 0 0 le_rfl).1 (hB'_bd 0 0 le_rfl).1
        (by simpa only [phasePartialDeriv_zero_zero] using (hA'_bd 0 0 le_rfl).2)
        (by simpa only [phasePartialDeriv_zero_zero] using (hB'_bd 0 0 le_rfl).2) v
      simp only [phasePartialDeriv_zero_zero] at h00
      have hL0 : L_gam = [] := by
        dsimp only [L_gam]; exact dite_eq_right fun h' ↦ absurd h' hm
      have hC2 : C_gam = 2 := by dsimp only [C_gam]; rw [hL0]; simp
      rw [hC2]
      have hg_nn : 0 ≤ G_gain1 + G_loss1 := add_nonneg hGg_nn hGl_nn
      linarith [h00]
  rw [hpd_scale, abs_mul, abs_of_pos (mul_pos hε hM_pos)]
  exact mul_le_mul_of_nonneg_left hmain_bd (mul_pos hε hM_pos).le

lemma guoLinearK_sub_of_bounded {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {G H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : HasPhaseBoundedDerivs d 0 G) (hH : HasPhaseBoundedDerivs d 0 H)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK d γ b (fun w ↦ G x w - H x w) v =
      guoLinearK d γ b (G x) v - guoLinearK d γ b (H x) v := by
  obtain ⟨Mg, hMg_nn, hMg⟩ := hG.2 0 0 (by simp)
  obtain ⟨Mh, hMh_nn, hMh⟩ := hH.2 0 0 (by simp)
  simp only [phasePartialDeriv_zero_zero] at hMg hMh
  obtain ⟨C0, hC0_nn, hC0_bd⟩ := exists_velOnlyMultiDeriv_sqrtM_f2_maj (d := d) 0
  have hsqm_m : Measurable (fun w ↦ Real.sqrt (standardMaxwellian d w)) :=
    (contDiff_sqrt_standardMaxwellian d).continuous.measurable
  have hsqm_bd : ∀ w, |Real.sqrt (standardMaxwellian d w)| ≤ C0 * qM d w := fun w ↦ by
    have h0 := hC0_bd w
    rw [velOnlyMultiDeriv_zero] at h0
    have hpos : (1 : ℝ) ≤ 1 + ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    exact h0.trans (mul_le_mul_of_nonneg_left
      (by simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (qM_pos w).le)
      hC0_nn)
  have hD_m : Measurable (fun w ↦ G x w - H x w) :=
    ((hG.1.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (hH.1.continuous.comp (continuous_const.prodMk continuous_id))).measurable
  have hG_m : Measurable (G x) :=
    (hG.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hH_m : Measurable (H x) :=
    (hH.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hD_bd : ∀ w, |G x w - H x w| ≤ Mg + Mh := fun w ↦
    (abs_sub _ _).trans (add_le_add (hMg x w) (hMh x w))
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hsplit_int : ∀ {F0 G0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      (Continuous fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ F0 r.1 r.2.1 r.2.2) →
      (Continuous fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ G0 r.1 r.2.1 r.2.2) →
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg' : ℝ}, 0 ≤ Mg' → Measurable g →
      (∀ w, |g w| ≤ Mg') →
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (F0 v p.1 p.2)) * g (G0 v p.1 p.2))
        (volume.prod (sphereSurfaceMeasure d)) := fun {F0 G0} hF0 hG0 {g} {Mg'} hMg' hg_m hg_bd ↦
    integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
      (symCutoffProfile_integrableOn hb) hF0 hG0 hC0_nn hC0_nn hMg' hsqm_m hsqm_m hg_m
      hsqm_bd hsqm_bd hg_bd v
  have hK1_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg' : ℝ},
      0 ≤ Mg' → Measurable g → (∀ w, |g w| ≤ Mg') →
      Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
        ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * g vStar) volume := by
    intro g Mg' hMg' hg_m hg_bd
    have hm : AEStronglyMeasurable (fun vStar ↦
        ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * g vStar) volume :=
      ((((continuous_norm.comp (continuous_const.sub continuous_id)).rpow_const
        (fun _ ↦ Or.inr hγ₀)).measurable.mul hsqm_m).aestronglyMeasurable.mul
        hg_m.aestronglyMeasurable)
    refine ((integrable_poly_mul_qM d 1).const_mul ((1 + ‖v‖) ^ γ * C0 * Mg')).mono' hm
      (.of_forall fun vStar ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hsub : ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ 1 := by
      have h1 := norm_sub_rpow_le_one_add hγ₀ v vStar
      have h2 : (1 + ‖vStar‖) ^ γ ≤ (1 + ‖vStar‖) ^ (1 : ℕ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg vStar]) hγ₁).trans
          (by rw [Real.rpow_one, pow_one])
      exact h1.trans (mul_le_mul_of_nonneg_left h2
        (Real.rpow_nonneg (by linarith [norm_nonneg v]) _))
    have hnn_lhs : 0 ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ 1) * (C0 * qM d vStar) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg v]) _)
        (by linarith [norm_nonneg vStar])) (mul_nonneg hC0_nn (qM_pos _).le)
    calc ‖v - vStar‖ ^ γ * |Real.sqrt (standardMaxwellian d vStar)| * |g vStar|
        ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ 1) * (C0 * qM d vStar) * Mg' :=
          mul_le_mul (mul_le_mul hsub (hsqm_bd vStar) (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg v]) _)
              (by linarith [norm_nonneg vStar])))
            (hg_bd vStar) (abs_nonneg _) hnn_lhs
      _ = (1 + ‖v‖) ^ γ * C0 * Mg' * ((1 + ‖vStar‖) ^ 1 * qM d vStar) := by ring
  have h2g_sub : guoK2GainSplit d γ (symCutoffProfile b)
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ G x w - H x w) v =
      guoK2GainSplit d γ (symCutoffProfile b) (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (G x) v -
      guoK2GainSplit d γ (symCutoffProfile b) (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (H x) v := by
    have hiD := hsplit_int hcontG hcontF (add_nonneg hMg_nn hMh_nn) hD_m hD_bd
    have hiG := hsplit_int hcontG hcontF hMg_nn hG_m (hMg x)
    have hiH := hsplit_int hcontG hcontF hMh_nn hH_m (hMh x)
    simp only [guoK2GainSplit_def]
    rw [← integral_prod _ hiD, ← integral_prod _ hiG,
      ← integral_prod _ hiH, ← integral_sub hiG hiH]
    congr 1; ext p; ring
  have h2s_sub : guoK2StarSplit d γ (symCutoffProfile b)
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ G x w - H x w) v =
      guoK2StarSplit d γ (symCutoffProfile b) (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (G x) v -
      guoK2StarSplit d γ (symCutoffProfile b) (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (H x) v := by
    have hiD := hsplit_int hcontF hcontG (add_nonneg hMg_nn hMh_nn) hD_m hD_bd
    have hiG := hsplit_int hcontF hcontG hMg_nn hG_m (hMg x)
    have hiH := hsplit_int hcontF hcontG hMh_nn hH_m (hMh x)
    simp only [guoK2StarSplit_def]
    rw [← integral_prod _ hiD, ← integral_prod _ hiG,
      ← integral_prod _ hiH, ← integral_sub hiG hiH]
    congr 1; ext p; ring
  have h1_sub : guoK1Split d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) (fun w ↦ G x w - H x w) v =
      guoK1Split d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (G x) v -
      guoK1Split d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (H x) v := by
    have hiG := hK1_int hMg_nn hG_m (hMg x)
    have hiH := hK1_int hMh_nn hH_m (hMh x)
    simp only [guoK1Split_def]
    have heq : (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) *
          (G x vStar - H x vStar)) =
        (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * G x vStar) -
        (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * H x vStar) := by
      rw [← integral_sub hiG hiH]; congr 1; ext w; ring
    rw [heq]; ring
  change guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) (fun w ↦ G x w - H x w) v =
    guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) (G x) v -
    guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) (H x) v
  simp only [guoKSplit_def, h2g_sub, h2s_sub, h1_sub]; ring

end LocalBounds

end MeasureTheory
