module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoSobolev

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Phase-Space Integration by Parts

Integration by parts on $\mathbb{T}^d \times \mathbb{R}^d$ for `torusDeriv`, `velDeriv`,
and `transportOp`.

## Main results

* `MeasureTheory.integral_torusDeriv_eq_zero`: the phase-space integral of `torusDeriv i h`
  vanishes for $C^1$ functions with integrable derivative.
* `MeasureTheory.integral_velDeriv_eq_zero`: the phase-space integral of `velDeriv i h`
  vanishes for integrable $C^1$ functions with integrable derivative.
* `MeasureTheory.integral_torusDeriv_mul_eq_neg` and `MeasureTheory.integral_velDeriv_mul_eq_neg`:
  integration-by-parts identities for `torusDeriv` and `velDeriv`.
* `MeasureTheory.integral_transportOp_mul_self_eq_zero`: skew-symmetry identity
  $\iint (v \cdot \nabla_x h) \, h = 0$ for `transportOp`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Integration by Parts on $\mathbb{T}^d \times \mathbb{R}^d$ -/

section PhaseIntegrationByParts

variable {d : ℕ}

lemma integral_torusDeriv_eq_zero {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h) (i : Fin d)
    (hint_d : Integrable (Function.uncurry (torusDeriv i h)) (volume.prod volume)) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), torusDeriv i h p.1 p.2) = 0 := by
  have hint_slice : ∀ v : EuclideanSpace ℝ (Fin d),
      (∫ x : UnitAddTorus (Fin d), torusDeriv i h x v) = 0 := fun v ↦ by
    let F : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
      h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v
    let F' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
      torusDeriv i h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v
    have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ
        (Set.univ : Set (UnitAddTorus (Fin d)))) :=
      (isCompact_closedBall 0 1).prod isCompact_univ
    have hK_ne : (Metric.closedBall (0 : ℝ) 1 ×ˢ
        (Set.univ : Set (UnitAddTorus (Fin d)))).Nonempty := ⟨(0, 0), by simp⟩
    have hF'_cont : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦ F' q.1 q.2) := by
      have ht_cont : Continuous (Function.uncurry (torusDeriv i h)) :=
        (hh.torusDeriv_smooth i).continuous
      have harg : Continuous (fun q : ℝ × UnitAddTorus (Fin d) ↦
          (q.2 + toUnitAddTorus (q.1 • EuclideanSpace.single i (1 : ℝ)), v)) :=
        ((continuous_snd.add (continuous_toUnitAddTorus.comp
          (continuous_fst.smul continuous_const))).prodMk continuous_const)
      exact ht_cont.comp harg
    obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume :=
      .of_forall fun s ↦ by
        have hc : Continuous (F s) := hh.continuous.comp
          ((continuous_id.add continuous_const).prodMk continuous_const)
        exact hc.aestronglyMeasurable
    have hF_int : Integrable (F 0) volume := by
      have hc : Continuous (F 0) := hh.continuous.comp
        ((continuous_id.add continuous_const).prodMk continuous_const)
      exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
      have hc : Continuous (F' 0) := (hh.torusDeriv_smooth i).continuous.comp
        ((continuous_id.add continuous_const).prodMk continuous_const)
      exact hc.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1, ‖F' s x‖ ≤ C :=
      .of_forall fun x s hs ↦ hC (s, x) ⟨hs, Set.mem_univ x⟩
    have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.closedBall (0 : ℝ) 1,
        HasDerivAt (F · x) (F' s x) s :=
      .of_forall fun x s _ ↦ hh.hasDerivAt_torus i x v s
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds 0 one_pos) hF_meas hF_int hF'_meas hbound
      (integrable_const C) hdiff).2
    have hconst : (fun s : ℝ ↦ ∫ x : UnitAddTorus (Fin d), F s x) =
        fun _ ↦ ∫ x : UnitAddTorus (Fin d), h x v := funext fun s ↦
      integral_add_right_eq_self (fun x ↦ h x v) (toUnitAddTorus (s • EuclideanSpace.single i 1))
    rw [hconst] at hderiv
    have h0 := hderiv.deriv
    rw [deriv_const] at h0
    simpa [F'] using h0.symm
  change (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      Function.uncurry (torusDeriv i h) p ∂(volume.prod volume)) = 0
  rw [integral_prod_symm _ hint_d]
  simp_rw [Function.uncurry_apply_pair, hint_slice, integral_zero]

lemma integral_velDeriv_eq_zero {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h) (i : Fin d)
    (hint : Integrable (Function.uncurry h) (volume.prod volume))
    (hint_d : Integrable (Function.uncurry (velDeriv i h)) (volume.prod volume)) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), velDeriv i h p.1 p.2) = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ m =>
    let eV : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i)
    let eFull : UnitAddTorus (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ
        UnitAddTorus (Fin (m + 1)) × (ℝ × (Fin m → ℝ)) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) eV
    have hmpV : MeasurePreserving eV volume (volume.prod volume) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
    have hmp_full : MeasurePreserving eFull (volume.prod volume)
        (volume.prod (volume.prod volume)) :=
      (MeasurePreserving.id volume).prod hmpV
    have hsymm_eq : ∀ (x : UnitAddTorus (Fin (m + 1))) (w : Fin m → ℝ) (s : ℝ),
        eFull.symm (x, (s, w)) =
          (x, WithLp.toLp 2 (Fin.insertNth i 0 w) + s • EuclideanSpace.single i 1) := by
      intro x w s
      have h_snd : (eFull.symm (x, (s, w))).2 = WithLp.toLp 2 (Fin.insertNth i s w) := rfl
      refine Prod.ext rfl ?_
      rw [h_snd]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.succAbove_ne]
    let G : UnitAddTorus (Fin (m + 1)) × (ℝ × (Fin m → ℝ)) → ℝ :=
      fun q ↦ h (eFull.symm q).1 (eFull.symm q).2
    let G' : UnitAddTorus (Fin (m + 1)) × (ℝ × (Fin m → ℝ)) → ℝ :=
      fun q ↦ velDeriv i h (eFull.symm q).1 (eFull.symm q).2
    have hG_int : Integrable G (volume.prod (volume.prod volume)) :=
      (hmp_full.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr hint
    have hG'_int : Integrable G' (volume.prod (volume.prod volume)) :=
      (hmp_full.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr hint_d
    have hslice_x : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin (m + 1)))),
        (∫ q : ℝ × (Fin m → ℝ), G' (x, q)) = 0 := by
      filter_upwards [hG_int.prod_right_ae, hG'_int.prod_right_ae] with x hx hx'
      have hslice_w : ∀ᵐ w ∂(volume : Measure (Fin m → ℝ)),
          (∫ s : ℝ, G' (x, (s, w))) = 0 := by
        filter_upwards [hx.prod_left_ae, hx'.prod_left_ae] with w h1 h2
        have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ G (x, (r, w))) (G' (x, (s, w))) s := by
          intro s
          have h1' : (fun r : ℝ ↦ G (x, (r, w))) = fun r ↦
              h x (WithLp.toLp 2 (Fin.insertNth i 0 w) + r • EuclideanSpace.single i 1) := by
            ext r; simp only [G, hsymm_eq]
          have h2' : G' (x, (s, w)) = velDeriv i h x
              (WithLp.toLp 2 (Fin.insertNth i 0 w) + s • EuclideanSpace.single i 1) := by
            simp only [G', hsymm_eq]
          rw [h1', h2']
          exact hh.hasDerivAt_vel i x (WithLp.toLp 2 (Fin.insertNth i 0 w)) s
        exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv h2 h1
      rw [Measure.volume_eq_prod, integral_prod_symm _ hx']
      exact integral_eq_zero_of_ae hslice_w
    rw [Measure.volume_eq_prod, ← hmp_full.symm.integral_comp']
    change (∫ q : UnitAddTorus (Fin (m + 1)) × (ℝ × (Fin m → ℝ)), G' q) = 0
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := ℝ), integral_prod _ hG'_int]
    exact integral_eq_zero_of_ae hslice_x

lemma integral_torusDeriv_mul_eq_neg
    {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d)
    (hfdg : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      torusDeriv i f p.1 p.2 * g p.1 p.2) (volume.prod volume))
    (hfgd : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2 * torusDeriv i g p.1 p.2) (volume.prod volume)) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), torusDeriv i f p.1 p.2 * g p.1 p.2) =
      - ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        f p.1 p.2 * torusDeriv i g p.1 p.2 := by
  have h0 := integral_torusDeriv_eq_zero (hf.mul hg) i
    (by rw [torusDeriv_mul hf hg i]; exact hfdg.add hfgd)
  rw [torusDeriv_mul hf hg i] at h0
  dsimp only at h0
  rw [Measure.volume_eq_prod, integral_add hfdg hfgd] at h0
  rw [Measure.volume_eq_prod]; linarith

lemma integral_velDeriv_mul_eq_neg
    {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d)
    (hfg : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2 * g p.1 p.2) (volume.prod volume))
    (hfdg : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      velDeriv i f p.1 p.2 * g p.1 p.2) (volume.prod volume))
    (hfgd : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.1 p.2 * velDeriv i g p.1 p.2) (volume.prod volume)) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), velDeriv i f p.1 p.2 * g p.1 p.2) =
      - ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        f p.1 p.2 * velDeriv i g p.1 p.2 := by
  have h0 := integral_velDeriv_eq_zero (hf.mul hg) i hfg
    (by rw [velDeriv_mul hf hg i]; exact hfdg.add hfgd)
  rw [velDeriv_mul hf hg i] at h0
  dsimp only at h0
  rw [Measure.volume_eq_prod, integral_add hfdg hfgd] at h0
  rw [Measure.volume_eq_prod]; linarith

private lemma integral_finset_sum_fun {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      clear ih
      suffices h : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
          Integrable (fun x ↦ ∑ i ∈ t, f i x) μ from h s hs_int
      intro t ht
      induction t using Finset.induction with
      | empty => simp
      | @insert b t' hb ih' =>
        have hb' := ht b (Finset.mem_insert_self b t')
        have ht' := ih' (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
        have hsum_eq : (fun x ↦ ∑ i ∈ insert b t', f i x) = fun x ↦ f b x + ∑ i ∈ t', f i x := by
          ext x; exact Finset.sum_insert hb
        rw [hsum_eq]
        exact hb'.add ht'
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

lemma integral_transportOp_mul_self_eq_zero
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h)
    (hint : ∀ i : Fin d, Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 i * (h p.1 p.2 * torusDeriv i h p.1 p.2)) (volume.prod volume)) :
    (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), transportOp h p.1 p.2 * h p.1 p.2) =
      0 := by
  have hterm_eq : ∀ i : Fin d,
      torusDeriv i (fun x v ↦ v i * ((1 / 2 : ℝ) * (h x v * h x v))) =
        fun x v ↦ v i * (h x v * torusDeriv i h x v) := fun i ↦ by
    have h0 : torusDeriv i (fun _ (v : EuclideanSpace ℝ (Fin d)) ↦ v i) = 0 := by
      ext x v; simp [torusDeriv_def]
    rw [torusDeriv_mul (IsPhaseSmooth.coord_proj i) ((hh.mul hh).const_mul (1 / 2 : ℝ)) i,
      h0, torusDeriv_const_mul, torusDeriv_mul hh hh i]
    ext x v; simp only [Pi.zero_apply]; ring
  have hterm_zero : ∀ i : Fin d,
      (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        p.2 i * (h p.1 p.2 * torusDeriv i h p.1 p.2)) = 0 := fun i ↦ by
    have hsm : IsPhaseSmooth d 1 (fun x v ↦ v i * ((1 / 2 : ℝ) * (h x v * h x v))) :=
      (IsPhaseSmooth.coord_proj i).mul ((hh.mul hh).const_mul (1 / 2 : ℝ))
    have h0 := integral_torusDeriv_eq_zero hsm i (by rw [hterm_eq i]; exact hint i)
    rwa [hterm_eq i] at h0
  have hsum_eq : (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        transportOp h p.1 p.2 * h p.1 p.2) =
      fun p ↦ ∑ i : Fin d, p.2 i * (h p.1 p.2 * torusDeriv i h p.1 p.2) := by
    ext p
    rw [transportOp_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Measure.volume_eq_prod, hsum_eq, integral_finset_sum_fun Finset.univ fun i _ ↦ hint i]
  exact Finset.sum_eq_zero fun i _ ↦ by simpa [Measure.volume_eq_prod] using hterm_zero i

end PhaseIntegrationByParts

end MeasureTheory
