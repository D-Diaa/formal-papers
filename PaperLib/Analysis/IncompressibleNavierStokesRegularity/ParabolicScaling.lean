module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling

/-!
# Parabolic Rescaling and Translation Invariances for Scaled Functionals

Building on `PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling`, this
module proves space-time translation and positive parabolic Navier–Stokes dilation
($(x, t) \mapsto (\lambda x, \lambda^2 t)$, $\lambda > 0$) invariances of `HasSliceL2BoundOn`,
`scaledEnergyA`, `scaledL3VelC`, `scaledPressureD`, and `scaledDirichletE`, together with the
componentwise cube-integral scaling law
`setIntegral_unitParabolicCyl_abs_rescaleVel_coord_pow_three`.

## Main declarations
* `HasSliceL2BoundOn.translate`, `hasSliceL2BoundOn_translate_iff`,
  `hasSliceL2BoundOn_rescaleVel_iff`
* `scaledEnergyA_translate`, `scaledEnergyA_rescaleVel`
* `scaledL3VelC_translate`, `scaledL3VelC_rescaleVel`,
  `setIntegral_unitParabolicCyl_abs_rescaleVel_coord_pow_three`
* `scaledPressureD_translate`, `scaledPressureD_rescalePress`
* `scaledDirichletE_translate`, `scaledDirichletE_rescaleVel`

## Source correspondence
* `sec:ins-parabolic-scaling` — module overview.
* `prop:ins-scaling-and-monotonicity` — `HasSliceL2BoundOn.translate`,
  `hasSliceL2BoundOn_translate_iff`, `scaledEnergyA_translate`, `hasSliceL2BoundOn_rescaleVel_iff`,
  `scaledEnergyA_rescaleVel`, `scaledL3VelC_translate`, `scaledL3VelC_rescaleVel`,
  `setIntegral_unitParabolicCyl_abs_rescaleVel_coord_pow_three`, `scaledPressureD_translate`,
  `scaledPressureD_rescalePress`, `scaledDirichletE_translate`, `scaledDirichletE_rescaleVel`.
-/

@[expose] public section
noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter
open scoped ENNReal

/-! ### Private measure-theoretic and set-integral transformation helpers -/

private lemma measurePreserving_restrict_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (hmap : Measure.map e μ = ν) {S : Set α} {T : Set β} (hT : MeasurableSet T)
    (hpre : e ⁻¹' T = S) : MeasurePreserving e (μ.restrict S) (ν.restrict T) :=
  ⟨e.measurable, Measure.ext fun E hE ↦ by
    rw [Measure.map_apply e.measurable hE, Measure.restrict_apply (e.measurable hE),
      Measure.restrict_apply hE, ← hmap, Measure.map_apply e.measurable (hE.inter hT), ← hpre,
      preimage_inter]⟩

private lemma quasiMeasurePreserving_restrict_preimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) {c : ℝ≥0∞}
    (hmap : Measure.map e μ = c • ν) {S : Set α} {T : Set β} (hT : MeasurableSet T)
    (hpre : e ⁻¹' T = S) : QuasiMeasurePreserving e (μ.restrict S) (ν.restrict T) :=
  ⟨e.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hνE ↦ by
    rw [Measure.restrict_apply hE] at hνE
    rw [Measure.map_apply e.measurable hE, Measure.restrict_apply (e.measurable hE), ← hpre,
      ← preimage_inter, ← Measure.map_apply e.measurable (hE.inter hT), hmap, smul_apply,
      smul_eq_mul, hνE, mul_zero]⟩

private lemma memLp_of_quasiMeasurePreserving_smul {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : β → E}
    {p : ℝ≥0∞} (e : α ≃ᵐ β) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hmap : Measure.map e μ = c • ν)
    {S : Set α} {T : Set β} (hT : MeasurableSet T) (hpre : e ⁻¹' T = S)
    (hf : MemLp f p (ν.restrict T)) : MemLp (f ∘ e) p (μ.restrict S) := by
  have heq : Measure.map e (μ.restrict S) = c • (ν.restrict T) := Measure.ext fun A hA ↦ by
    rw [Measure.map_apply e.measurable hA, Measure.restrict_apply (e.measurable hA), ← hpre,
      ← preimage_inter, ← Measure.map_apply e.measurable (hA.inter hT), hmap, smul_apply,
      smul_apply, Measure.restrict_apply hA]
  have hf_smul : MemLp f p (c • (ν.restrict T)) := hf.smul_measure hc
  rw [← heq] at hf_smul
  exact (memLp_map_measure_iff hf_smul.aestronglyMeasurable e.measurable.aemeasurable).mp hf_smul

private lemma preimage_smul_euclidBall {μ : ℝ} (hμ : 0 < μ) (x₀ : Vec3) (ρ : ℝ) :
    (fun x : Vec3 ↦ μ • x) ⁻¹' euclidBall (μ • x₀) (μ * ρ) = euclidBall x₀ ρ := by
  ext x
  simp only [mem_preimage, mem_euclidBall_iff, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hμ.le]
  exact ⟨fun h1 ↦ lt_of_mul_lt_mul_left h1 hμ.le, fun h1 ↦ mul_lt_mul_of_pos_left h1 hμ⟩

private lemma preimage_inv_smul_euclidBall {μ : ℝ} (hμ : 0 < μ) (x₀ : Vec3) (ρ : ℝ) :
    (fun y : Vec3 ↦ μ⁻¹ • y) ⁻¹' euclidBall x₀ ρ = euclidBall (μ • x₀) (μ * ρ) := by
  have h := preimage_smul_euclidBall (inv_pos.mpr hμ) (μ • x₀) (μ * ρ)
  rwa [inv_smul_smul₀ hμ.ne', inv_mul_cancel_left₀ hμ.ne'] at h

private lemma setIntegral_euclidBall_translate {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x₀ y₀ : Vec3) (r : ℝ) (f : Vec3 → F) :
    ∫ x in euclidBall y₀ r, f (x + x₀) = ∫ y in euclidBall (y₀ + x₀) r, f y := by
  let e := (Homeomorph.addRight x₀).toMeasurableEquiv
  have hmap : Measure.map e volume = volume := map_add_right_eq_self volume x₀
  have hpre : e ⁻¹' euclidBall (y₀ + x₀) r = euclidBall y₀ r := by
    ext x; simp [e, mem_euclidBall_iff]
  have heq := setIntegral_map_equiv (μ := volume) e f (euclidBall (y₀ + x₀) r)
  rw [hmap, hpre] at heq
  exact heq.symm

private lemma setIntegral_euclidBall_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Vec3) (r : ℝ) (f : Vec3 → F) :
    ∫ x in euclidBall x₀ r, f (lam • x) =
      (lam ^ 3)⁻¹ • ∫ y in euclidBall (lam • x₀) (lam * r), f y := by
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
  have hpre : ex ⁻¹' euclidBall (lam • x₀) (lam * r) = euclidBall x₀ r :=
    preimage_smul_euclidBall hlam x₀ r
  have heq := setIntegral_map_equiv (μ := volume) ex f (euclidBall (lam • x₀) (lam * r))
  rw [map_smul_vec3_volume hlam, hpre, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at heq
  exact heq.symm

private lemma setIntegral_Ioo_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t₀ a b : ℝ) (g : ℝ → F) :
    ∫ t in Ioo a b, g (t + t₀) = ∫ s in Ioo (a + t₀) (b + t₀), g s := by
  let e := (Homeomorph.addRight t₀).toMeasurableEquiv
  have hmap : Measure.map e volume = volume := map_add_right_eq_self volume t₀
  have hpre : e ⁻¹' Ioo (a + t₀) (b + t₀) = Ioo a b := by ext t; simp [e]
  have heq := setIntegral_map_equiv (μ := volume) e g (Ioo (a + t₀) (b + t₀))
  rw [hmap, hpre] at heq
  exact heq.symm

private lemma setIntegral_Ioo_mul_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (a b : ℝ) (g : ℝ → F) :
    ∫ t in Ioo a b, g (c * t) = c⁻¹ • ∫ s in Ioo (c * a) (c * b), g s := by
  let et : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hpre : et ⁻¹' Ioo (c * a) (c * b) = Ioo a b := by
    ext t
    have het_t : et t = c * t := rfl
    simp only [mem_preimage, het_t, mem_Ioo, mul_lt_mul_iff_right₀ hc]
  have heq := setIntegral_map_equiv (μ := volume) et g (Ioo (c * a) (c * b))
  rw [map_mul_real_volume hc, hpre, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)] at heq
  exact heq.symm

/-! ### Slice $L^2$ bound and `scaledEnergyA` invariances -/

private lemma translate_slice_l2_aux (z₀ w₀ : Spacetime3) (r : ℝ) {u : Spacetime3 → Vec3}
    {B : ℝ}
    (hae : ∀ᵐ t ∂volume.restrict
        (Ioo ((translateSpacetime z₀ w₀).2 - r ^ 2) (translateSpacetime z₀ w₀).2),
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall (w₀.1 + z₀.1) r)) ∧
        (∫ x in euclidBall (w₀.1 + z₀.1) r, ‖u (x, t)‖ ^ 2) ≤ B) :
    ∀ᵐ t ∂volume.restrict (Ioo (w₀.2 - r ^ 2) w₀.2),
      MemLp (fun x ↦ u (translateSpacetime z₀ (x, t))) 2 (volume.restrict (euclidBall w₀.1 r)) ∧
        (∫ x in euclidBall w₀.1 r, ‖u (translateSpacetime z₀ (x, t))‖ ^ 2) ≤ B := by
  let et := (Homeomorph.addRight z₀.2).toMeasurableEquiv
  have hmp_t : MeasurePreserving et (volume.restrict (Ioo (w₀.2 - r ^ 2) w₀.2))
      (volume.restrict
        (Ioo ((translateSpacetime z₀ w₀).2 - r ^ 2) (translateSpacetime z₀ w₀).2)) :=
    measurePreserving_restrict_preimage et (map_add_right_eq_self volume z₀.2) measurableSet_Ioo
      (by
        ext t
        have het_t : et t = t + z₀.2 := rfl
        simp only [mem_preimage, het_t, snd_translateSpacetime, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩)
  let ex := (Homeomorph.addRight z₀.1).toMeasurableEquiv
  have hmp_x : MeasurePreserving ex (volume.restrict (euclidBall w₀.1 r))
      (volume.restrict (euclidBall (w₀.1 + z₀.1) r)) :=
    measurePreserving_restrict_preimage ex (map_add_right_eq_self volume z₀.1)
      (isOpen_euclidBall _ _).measurableSet (by ext x; simp [ex, mem_euclidBall_iff])
  refine (hmp_t.quasiMeasurePreserving.ae hae).mono fun t ⟨hlp, hle⟩ ↦
    ⟨hlp.comp_measurePreserving hmp_x, ?_⟩
  simp_rw [translateSpacetime_def]
  rw [setIntegral_euclidBall_translate z₀.1 w₀.1 r fun x ↦ ‖u (x, t + z₀.2)‖ ^ 2]
  exact hle

/-- Forward space-time translation implication for `HasSliceL2BoundOn`: if $u$ has a slice $L^2$
bound on $Q(\tau_{z_0}(w_0), r)$, then $u \circ \tau_{z_0}$ has a slice $L^2$ bound on
$Q(w_0, r)$. -/
theorem HasSliceL2BoundOn.translate {u : Spacetime3 → Vec3} {z₀ w₀ : Spacetime3} {r : ℝ}
    (h : HasSliceL2BoundOn u (translateSpacetime z₀ w₀) r) :
    HasSliceL2BoundOn (fun z ↦ u (translateSpacetime z₀ z)) w₀ r := by
  obtain ⟨B, hB_nn, hae⟩ := hasSliceL2BoundOn_iff.mp h
  rw [fst_translateSpacetime] at hae
  exact hasSliceL2BoundOn_iff.mpr ⟨B, hB_nn, translate_slice_l2_aux z₀ w₀ r hae⟩

/-- Two-sided space-time translation invariance of `HasSliceL2BoundOn`: $u \circ \tau_{z_0}$ has a
slice $L^2$ bound on $Q(w_0, r)$ if and only if $u$ does on $Q(\tau_{z_0}(w_0), r)$. -/
theorem hasSliceL2BoundOn_translate_iff (u : Spacetime3 → Vec3) (z₀ w₀ : Spacetime3) (r : ℝ) :
    HasSliceL2BoundOn (fun z ↦ u (translateSpacetime z₀ z)) w₀ r ↔
      HasSliceL2BoundOn u (translateSpacetime z₀ w₀) r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.translate⟩
  have hneg : translateSpacetime (-z₀) (translateSpacetime z₀ w₀) = w₀ := by simp
  have htr := HasSliceL2BoundOn.translate (u := fun z ↦ u (translateSpacetime z₀ z))
    (z₀ := -z₀) (w₀ := translateSpacetime z₀ w₀) (r := r) (by rwa [hneg])
  have hfn : (fun z ↦ u (translateSpacetime z₀ (translateSpacetime (-z₀) z))) = u := by
    ext z; simp
  rwa [hfn] at htr

/-- Space-time translation invariance of `scaledEnergyA`:
$A(u \circ \tau_{z_0}; w_0, r) = A(u; \tau_{z_0}(w_0), r)$. -/
theorem scaledEnergyA_translate (u : Spacetime3 → Vec3) (z₀ w₀ : Spacetime3) (r : ℝ) :
    scaledEnergyA (fun z ↦ u (translateSpacetime z₀ z)) w₀ r =
      scaledEnergyA u (translateSpacetime z₀ w₀) r := by
  rw [scaledEnergyA_def, scaledEnergyA_def]
  congr 2
  ext B
  refine and_congr_right fun _ ↦ ⟨fun hae ↦ ?_, fun hae ↦ ?_⟩
  · have hneg : translateSpacetime (-z₀) (translateSpacetime z₀ w₀) = w₀ := by simp
    have h1 := translate_slice_l2_aux (-z₀) (translateSpacetime z₀ w₀) r
      (u := fun z ↦ u (translateSpacetime z₀ z)) (B := B)
    have heq_b : (translateSpacetime z₀ w₀).1 + (-z₀).1 = w₀.1 := by simp
    rw [hneg, heq_b] at h1
    refine (h1 hae).mono fun s ⟨hlp, hle⟩ ↦ ?_
    have hfn : (fun x ↦ u (translateSpacetime z₀ (translateSpacetime (-z₀) (x, s)))) =
        fun x ↦ u (x, s) := funext fun x ↦ by simp
    have hfn_n : (fun x ↦ ‖u (translateSpacetime z₀ (translateSpacetime (-z₀) (x, s)))‖ ^ 2) =
        fun x ↦ ‖u (x, s)‖ ^ 2 :=
      funext fun x ↦ congr_arg (fun v : Vec3 ↦ ‖v‖ ^ 2) (congr_fun hfn x)
    rw [hfn] at hlp
    rw [hfn_n] at hle
    exact ⟨hlp, hle⟩
  · rw [fst_translateSpacetime] at hae
    exact translate_slice_l2_aux z₀ w₀ r hae

private lemma rescale_slice_l2_aux {μ : ℝ} (hμ : 0 < μ) (v : Spacetime3 → Vec3)
    (w₀ : Spacetime3) (ρ : ℝ) {B : ℝ}
    (hae : ∀ᵐ s ∂volume.restrict
        (Ioo ((parabolicPointScale μ w₀).2 - (μ * ρ) ^ 2) (parabolicPointScale μ w₀).2),
      MemLp (fun y ↦ v (y, s)) 2 (volume.restrict (euclidBall (μ • w₀.1) (μ * ρ))) ∧
        (∫ y in euclidBall (μ • w₀.1) (μ * ρ), ‖v (y, s)‖ ^ 2) ≤ B) :
    ∀ᵐ t ∂volume.restrict (Ioo (w₀.2 - ρ ^ 2) w₀.2),
      MemLp (fun x ↦ rescaleVel μ v (x, t)) 2 (volume.restrict (euclidBall w₀.1 ρ)) ∧
        (∫ x in euclidBall w₀.1 ρ, ‖rescaleVel μ v (x, t)‖ ^ 2) ≤ μ⁻¹ * B := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  let et : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (μ ^ 2) hμ2.ne').toMeasurableEquiv
  have hqm_t : QuasiMeasurePreserving et
      (volume.restrict (Ioo (w₀.2 - ρ ^ 2) w₀.2))
      (volume.restrict
        (Ioo ((parabolicPointScale μ w₀).2 - (μ * ρ) ^ 2) (parabolicPointScale μ w₀).2)) :=
    quasiMeasurePreserving_restrict_preimage et (map_mul_real_volume hμ2) measurableSet_Ioo (by
      ext t
      have het_t : et t = μ ^ 2 * t := rfl
      simp only [mem_preimage, het_t, snd_parabolicPointScale, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, lt_of_mul_lt_mul_left h2 hμ2.le⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, mul_lt_mul_of_pos_left h2 hμ2⟩⟩)
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 μ hμ.ne')).toMeasurableEquiv
  refine (hqm_t.ae hae).mono fun t ⟨hlp, hle⟩ ↦
    ⟨(memLp_of_quasiMeasurePreserving_smul ex ENNReal.ofReal_ne_top (map_smul_vec3_volume hμ)
      (isOpen_euclidBall _ _).measurableSet (preimage_smul_euclidBall hμ w₀.1 ρ) hlp).const_smul μ,
      ?_⟩
  have hpt : (fun x ↦ ‖rescaleVel μ v (x, t)‖ ^ 2) =
      fun x ↦ μ ^ 2 * ‖v (μ • x, μ ^ 2 * t)‖ ^ 2 := funext fun x ↦ by
    simp [rescaleVel_apply, parabolicPointScale_def, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
  rw [hpt, integral_const_mul,
    setIntegral_euclidBall_smul hμ w₀.1 ρ fun y ↦ ‖v (y, μ ^ 2 * t)‖ ^ 2, smul_eq_mul]
  have heq_f : μ ^ 2 * ((μ ^ 3)⁻¹ *
      ∫ y in euclidBall (μ • w₀.1) (μ * ρ), ‖v (y, μ ^ 2 * t)‖ ^ 2) =
      μ⁻¹ * ∫ y in euclidBall (μ • w₀.1) (μ * ρ), ‖v (y, μ ^ 2 * t)‖ ^ 2 := by
    field_simp [hμ.ne']
  rw [heq_f]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hμ.le)

/-- Positive parabolic dilation invariance of `HasSliceL2BoundOn` ($\lambda > 0$): $u_\lambda$ has a
slice $L^2$ bound on $Q(z_0, r)$ if and only if $u$ does on $Q(S_\lambda(z_0), \lambda r)$. -/
theorem hasSliceL2BoundOn_rescaleVel_iff {lam : ℝ} (hlam : 0 < lam)
    (u : Spacetime3 → Vec3) (z₀ : Spacetime3) (r : ℝ) :
    HasSliceL2BoundOn (rescaleVel lam u) z₀ r ↔
      HasSliceL2BoundOn u (parabolicPointScale lam z₀) (lam * r) := by
  constructor
  · intro h
    obtain ⟨B, hB_nn, hae⟩ := hasSliceL2BoundOn_iff.mp h
    have hinv := rescale_slice_l2_aux (inv_pos.mpr hlam) (rescaleVel lam u)
      (parabolicPointScale lam z₀) (lam * r) (B := B)
    have hz_id : parabolicPointScale lam⁻¹ (parabolicPointScale lam z₀) = z₀ := by
      simp [hlam.ne']
    have hr_id : lam⁻¹ * (lam * r) = r := inv_mul_cancel_left₀ hlam.ne' r
    have hv_id : rescaleVel lam⁻¹ (rescaleVel lam u) = u := by
      rw [rescaleVel_rescaleVel, mul_inv_cancel₀ hlam.ne', rescaleVel_one]
    have hx_id : lam⁻¹ • (parabolicPointScale lam z₀).1 = z₀.1 := by simp [hlam.ne']
    rw [hz_id, hr_id, hv_id, hx_id] at hinv
    exact hasSliceL2BoundOn_iff.mpr ⟨(lam⁻¹)⁻¹ * B, by positivity, hinv hae⟩
  · intro h
    obtain ⟨B, hB_nn, hae⟩ := hasSliceL2BoundOn_iff.mp h
    rw [fst_parabolicPointScale] at hae
    exact hasSliceL2BoundOn_iff.mpr ⟨lam⁻¹ * B, by positivity, rescale_slice_l2_aux hlam u z₀ r hae⟩

private lemma scaledEnergyA_rescaleVel_le {μ : ℝ} (hμ : 0 < μ) (v : Spacetime3 → Vec3)
    (w₀ : Spacetime3) {ρ : ℝ} (hρ : 0 < ρ)
    (hbdd : HasSliceL2BoundOn v (parabolicPointScale μ w₀) (μ * ρ)) :
    scaledEnergyA (rescaleVel μ v) w₀ ρ ≤
      scaledEnergyA v (parabolicPointScale μ w₀) (μ * ρ) := by
  have hbdd_l := (hasSliceL2BoundOn_rescaleVel_iff hμ v w₀ ρ).mpr hbdd
  rw [scaledEnergyA_le_iff hρ hbdd_l]
  refine ⟨scaledEnergyA_nonneg _ _ (mul_pos hμ hρ).le, ?_⟩
  have hae0 := ae_setIntegral_ball_norm_sq_le_scaledEnergyA (mul_pos hμ hρ) hbdd
  rw [fst_parabolicPointScale] at hae0
  refine (rescale_slice_l2_aux hμ v w₀ ρ hae0).mono fun t ⟨_, hle⟩ ↦ ?_
  calc ρ⁻¹ * ∫ x in euclidBall w₀.1 ρ, ‖rescaleVel μ v (x, t)‖ ^ 2
      ≤ ρ⁻¹ * (μ⁻¹ * ((μ * ρ) * scaledEnergyA v (parabolicPointScale μ w₀) (μ * ρ))) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ.le)
    _ = scaledEnergyA v (parabolicPointScale μ w₀) (μ * ρ) := by
        field_simp [hμ.ne', hρ.ne']

private lemma scaledEnergyA_eq_zero_of_not_hasSliceL2BoundOn {v : Spacetime3 → Vec3}
    {w₀ : Spacetime3} {ρ : ℝ} (hnb : ¬ HasSliceL2BoundOn v w₀ ρ) :
    scaledEnergyA v w₀ ρ = 0 := by
  have hem : {B : ℝ | 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (w₀.2 - ρ ^ 2) w₀.2),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall w₀.1 ρ)) ∧
        (∫ x in euclidBall w₀.1 ρ, ‖v (x, t)‖ ^ 2) ≤ B} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun B hB ↦ hnb (hasSliceL2BoundOn_iff.mpr ⟨B, hB⟩)
  rw [scaledEnergyA_def, hem, Real.sInf_empty, mul_zero]

private lemma scaledEnergyA_eq_zero_of_nonpos {v : Spacetime3 → Vec3} {w₀ : Spacetime3}
    {ρ : ℝ} (hρ : ρ ≤ 0) : scaledEnergyA v w₀ ρ = 0 := by
  have hB_emp : euclidBall w₀.1 ρ = ∅ := by rwa [euclidBall_def, ball_eq_empty]
  let S_emp : Set ℝ := {B : ℝ | 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (w₀.2 - ρ ^ 2) w₀.2),
    MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall w₀.1 ρ)) ∧
      (∫ x in euclidBall w₀.1 ρ, ‖v (x, t)‖ ^ 2) ≤ B}
  have h0_mem : (0 : ℝ) ∈ S_emp := ⟨le_rfl, Eventually.of_forall fun t ↦ by
    rw [hB_emp]
    have hlp0 : MemLp (fun x ↦ v (x, t)) 2 (0 : Measure Vec3) :=
      MemLp.of_bound (aestronglyMeasurable_zero_measure _) 0 (by simp)
    exact ⟨by rwa [Measure.restrict_empty], by rw [setIntegral_empty]⟩⟩
  have hs0 : sInf S_emp = 0 :=
    le_antisymm (csInf_le ⟨0, fun _ hB ↦ hB.1⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ fun _ hB ↦ hB.1)
  rw [scaledEnergyA_def]
  dsimp only [S_emp] at hs0
  rw [hs0, mul_zero]

/-- Parabolic Navier–Stokes scaling invariance of `scaledEnergyA` ($\lambda > 0$):
$A(u_\lambda; z_0, r) = A(u; S_\lambda(z_0), \lambda r)$. -/
theorem scaledEnergyA_rescaleVel {lam : ℝ} (hlam : 0 < lam)
    (u : Spacetime3 → Vec3) (z₀ : Spacetime3) (r : ℝ) :
    scaledEnergyA (rescaleVel lam u) z₀ r =
      scaledEnergyA u (parabolicPointScale lam z₀) (lam * r) := by
  by_cases hr : 0 < r
  · by_cases hbdd : HasSliceL2BoundOn u (parabolicPointScale lam z₀) (lam * r)
    · refine le_antisymm (scaledEnergyA_rescaleVel_le hlam u z₀ hr hbdd) ?_
      have hbdd_l := (hasSliceL2BoundOn_rescaleVel_iff hlam u z₀ r).mpr hbdd
      have hz_id : parabolicPointScale lam⁻¹ (parabolicPointScale lam z₀) = z₀ := by
        simp [hlam.ne']
      have hr_id : lam⁻¹ * (lam * r) = r := inv_mul_cancel_left₀ hlam.ne' r
      have hv_id : rescaleVel lam⁻¹ (rescaleVel lam u) = u := by
        rw [rescaleVel_rescaleVel, mul_inv_cancel₀ hlam.ne', rescaleVel_one]
      have hbdd' : HasSliceL2BoundOn (rescaleVel lam u)
          (parabolicPointScale lam⁻¹ (parabolicPointScale lam z₀))
          (lam⁻¹ * (lam * r)) := by rwa [hz_id, hr_id]
      have hrev := scaledEnergyA_rescaleVel_le (inv_pos.mpr hlam) (rescaleVel lam u)
        (parabolicPointScale lam z₀) (mul_pos hlam hr) hbdd'
      rwa [hz_id, hr_id, hv_id] at hrev
    · have hnbdd_l : ¬ HasSliceL2BoundOn (rescaleVel lam u) z₀ r :=
        mt (hasSliceL2BoundOn_rescaleVel_iff hlam u z₀ r).mp hbdd
      rw [scaledEnergyA_eq_zero_of_not_hasSliceL2BoundOn hnbdd_l,
        scaledEnergyA_eq_zero_of_not_hasSliceL2BoundOn hbdd]
  · rw [scaledEnergyA_eq_zero_of_nonpos (not_lt.mp hr),
      scaledEnergyA_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hlam.le (not_lt.mp hr))]

/-! ### `scaledL3VelC`, coordinate cube-integral, and `scaledPressureD` invariances -/

/-- Space-time translation invariance of `scaledL3VelC`:
$C(u \circ \tau_{z_0}; w_0, r) = C(u; \tau_{z_0}(w_0), r)$. -/
theorem scaledL3VelC_translate (u : Spacetime3 → Vec3) (z₀ w₀ : Spacetime3) (r : ℝ) :
    scaledL3VelC (fun z ↦ u (translateSpacetime z₀ z)) w₀ r =
      scaledL3VelC u (translateSpacetime z₀ w₀) r := by
  rw [scaledL3VelC_apply, scaledL3VelC_apply, ← preimage_translateSpacetime_parabolicCyl z₀ w₀ r,
    setIntegral_translateSpacetime z₀ _ fun w ↦ ‖u w‖ ^ 3]

/-- Parabolic Navier–Stokes scaling invariance of `scaledL3VelC` ($\lambda > 0$):
$C(u_\lambda; z_0, r) = C(u; S_\lambda(z_0), \lambda r)$. -/
theorem scaledL3VelC_rescaleVel {lam : ℝ} (hlam : 0 < lam)
    (u : Spacetime3 → Vec3) (z₀ : Spacetime3) (r : ℝ) :
    scaledL3VelC (rescaleVel lam u) z₀ r =
      scaledL3VelC u (parabolicPointScale lam z₀) (lam * r) := by
  rw [scaledL3VelC_apply, scaledL3VelC_apply]
  have hpt : (fun z ↦ ‖rescaleVel lam u z‖ ^ 3) =
      fun z ↦ lam ^ 3 * ‖u (parabolicPointScale lam z)‖ ^ 3 := funext fun z ↦ by
    simp [rescaleVel_apply, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
  rw [hpt, integral_const_mul, ← preimage_parabolicPointScale_parabolicCyl hlam z₀ r,
    setIntegral_parabolicPointScale hlam _ fun w ↦ ‖u w‖ ^ 3, smul_eq_mul]
  by_cases hr : r = 0
  · subst hr; simp
  · field_simp [hlam.ne', hr]

/-- Componentwise cube-integral scaling law on $Q_1$ ($\lambda > 0$, $i \in \{0, 1, 2\}$):
$\iint_{Q_1} |u_{\lambda, i}(z)|^3\,dz = \lambda^{-2} \iint_{Q_\lambda} |u_i(w)|^3\,dw$. -/
theorem setIntegral_unitParabolicCyl_abs_rescaleVel_coord_pow_three {lam : ℝ} (hlam : 0 < lam)
    (u : Spacetime3 → Vec3) (i : Fin 3) :
    (∫ z in unitParabolicCyl 1, |rescaleVel lam u z i| ^ 3) =
      (lam ^ 2)⁻¹ * ∫ w in unitParabolicCyl lam, |u w i| ^ 3 := by
  have hpt : (fun z ↦ |rescaleVel lam u z i| ^ 3) =
      fun z ↦ lam ^ 3 * |u (parabolicPointScale lam z) i| ^ 3 := funext fun z ↦ by
    simp [rescaleVel_apply, abs_mul, abs_of_pos hlam, mul_pow]
  have hpre : parabolicPointScale lam ⁻¹' unitParabolicCyl lam = unitParabolicCyl 1 := by
    have h0 : parabolicPointScale lam (0, 0) = (0, 0) := by ext <;> simp [parabolicPointScale_def]
    have h1 := preimage_parabolicPointScale_parabolicCyl hlam (0, 0) 1
    rwa [h0, mul_one, ← unitParabolicCyl_def, ← unitParabolicCyl_def] at h1
  rw [hpt, integral_const_mul, ← hpre,
    setIntegral_parabolicPointScale hlam _ fun w ↦ |u w i| ^ 3, smul_eq_mul]
  field_simp [hlam.ne']

/-- Space-time translation invariance of `scaledPressureD`:
$D(\pi \circ \tau_{z_0}; w_0, r) = D(\pi; \tau_{z_0}(w_0), r)$. -/
theorem scaledPressureD_translate (π : Spacetime3 → ℝ) (z₀ w₀ : Spacetime3) (r : ℝ) :
    scaledPressureD (fun z ↦ π (translateSpacetime z₀ z)) w₀ r =
      scaledPressureD π (translateSpacetime z₀ w₀) r := by
  rw [scaledPressureD_apply, scaledPressureD_apply,
    ← preimage_translateSpacetime_parabolicCyl z₀ w₀ r,
    setIntegral_translateSpacetime z₀ _ fun w ↦ |π w| ^ (3 / 2 : ℝ)]

/-- Parabolic Navier–Stokes scaling invariance of `scaledPressureD` ($\lambda > 0$):
$D(\pi_\lambda; z_0, r) = D(\pi; S_\lambda(z_0), \lambda r)$. -/
theorem scaledPressureD_rescalePress {lam : ℝ} (hlam : 0 < lam)
    (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    scaledPressureD (rescalePress lam π) z₀ r =
      scaledPressureD π (parabolicPointScale lam z₀) (lam * r) := by
  rw [scaledPressureD_apply, scaledPressureD_apply]
  have hpt : (fun z ↦ |rescalePress lam π z| ^ (3 / 2 : ℝ)) =
      fun z ↦ lam ^ 3 * |π (parabolicPointScale lam z)| ^ (3 / 2 : ℝ) := funext fun z ↦ by
    rw [rescalePress_apply, abs_mul, abs_of_pos (sq_pos_of_pos hlam),
      Real.mul_rpow (sq_nonneg lam) (abs_nonneg _), ← Real.rpow_natCast lam 2,
      ← Real.rpow_mul hlam.le]
    have hexp : (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hpt, integral_const_mul, ← preimage_parabolicPointScale_parabolicCyl hlam z₀ r,
    setIntegral_parabolicPointScale hlam _ fun w ↦ |π w| ^ (3 / 2 : ℝ), smul_eq_mul]
  by_cases hr : r = 0
  · subst hr; simp
  · field_simp [hlam.ne', hr]

/-! ### `scaledDirichletE` translation and scaling invariances -/

private lemma sliceDirichletIntegral_eq_zero_of_not_exists {Ω : Set Vec3} {w : Vec3 → Vec3}
    (hnex : ¬ ∃ G : Vec3 → VelGrad3,
      (∀ i j : Fin 3, MemLp (fun x ↦ G x i j) 2 (volume.restrict Ω)) ∧ HasWeakVelGradOn Ω w G) :
    sliceDirichletIntegral Ω w = 0 := by
  classical
  rw [sliceDirichletIntegral_def]
  exact dite_eq_right_iff.mpr fun h ↦ (hnex h).elim

private lemma sliceDirichletIntegral_translate (w : Vec3 → Vec3) (x₀ y₀ : Vec3) (r : ℝ) :
    sliceDirichletIntegral (euclidBall y₀ r) (fun x ↦ w (x + x₀)) =
      sliceDirichletIntegral (euclidBall (y₀ + x₀) r) w := by
  have hB1 : IsOpen (euclidBall y₀ r) := isOpen_euclidBall y₀ r
  have hB2 : IsOpen (euclidBall (y₀ + x₀) r) := isOpen_euclidBall (y₀ + x₀) r
  have hpre1 : (fun x ↦ x + -x₀) ⁻¹' euclidBall y₀ r = euclidBall (y₀ + x₀) r := by
    ext y; simp [mem_euclidBall_iff, dist_eq_norm, sub_eq_add_neg, add_assoc]
  have hpre2 : (fun x ↦ x + x₀) ⁻¹' euclidBall (y₀ + x₀) r = euclidBall y₀ r := by
    ext x; simp [mem_euclidBall_iff]
  by_cases hex : ∃ G : Vec3 → VelGrad3,
      (∀ i j : Fin 3, MemLp (fun y ↦ G y i j) 2 (volume.restrict (euclidBall (y₀ + x₀) r))) ∧
      HasWeakVelGradOn (euclidBall (y₀ + x₀) r) w G
  · obtain ⟨G, hG_lp, hw⟩ := hex
    have hw_tr : HasWeakVelGradOn (euclidBall y₀ r) (fun x ↦ w (x + x₀)) (fun x ↦ G (x + x₀)) := by
      have h := hasWeakVelGradOn_comp_translate hB1 (-x₀) (by rwa [hpre1])
      simpa only [sub_neg_eq_add] using h
    let ex := (Homeomorph.addRight x₀).toMeasurableEquiv
    have hmp := measurePreserving_restrict_preimage ex (map_add_right_eq_self volume x₀)
      hB2.measurableSet hpre2
    have hG_tr_lp : ∀ i j : Fin 3,
        MemLp (fun x ↦ G (x + x₀) i j) 2 (volume.restrict (euclidBall y₀ r)) :=
      fun i j ↦ (hG_lp i j).comp_measurePreserving hmp
    rw [sliceDirichletIntegral_eq_of_hasWeakVelGradOn hB1 hG_tr_lp hw_tr,
      sliceDirichletIntegral_eq_of_hasWeakVelGradOn hB2 hG_lp hw,
      setIntegral_euclidBall_translate x₀ y₀ r fun y ↦ velGradNormSq (G y)]
  · have hnex_tr : ¬ ∃ G' : Vec3 → VelGrad3,
        (∀ i j : Fin 3, MemLp (fun x ↦ G' x i j) 2 (volume.restrict (euclidBall y₀ r))) ∧
        HasWeakVelGradOn (euclidBall y₀ r) (fun x ↦ w (x + x₀)) G' := by
      rintro ⟨G', hG'_lp, hw'⟩
      let ex := (Homeomorph.subRight x₀).toMeasurableEquiv
      have hmap0 : Measure.map ex volume = volume := by
        simpa [ex, sub_eq_add_neg] using map_add_right_eq_self volume (-x₀)
      have hmp := measurePreserving_restrict_preimage ex hmap0 hB1.measurableSet
        (by simpa [ex, sub_eq_add_neg] using hpre1)
      refine hex ⟨fun y ↦ G' (y - x₀), fun i j ↦ (hG'_lp i j).comp_measurePreserving hmp, ?_⟩
      have h := hasWeakVelGradOn_comp_translate hB2 x₀ (by rwa [hpre2])
      have hfn : (fun y ↦ w (y - x₀ + x₀)) = w := funext fun y ↦ by rw [sub_add_cancel]
      rwa [hfn] at h
    rw [sliceDirichletIntegral_eq_zero_of_not_exists hnex_tr,
      sliceDirichletIntegral_eq_zero_of_not_exists hex]

/-- Space-time translation invariance of `scaledDirichletE`:
$E(u \circ \tau_{z_0}; w_0, r) = E(u; \tau_{z_0}(w_0), r)$. -/
theorem scaledDirichletE_translate (u : Spacetime3 → Vec3) (z₀ w₀ : Spacetime3) (r : ℝ) :
    scaledDirichletE (fun z ↦ u (translateSpacetime z₀ z)) w₀ r =
      scaledDirichletE u (translateSpacetime z₀ w₀) r := by
  rw [scaledDirichletE_apply, scaledDirichletE_apply]
  congr 1
  have hslice_eq : ∀ t : ℝ,
      sliceDirichletIntegral (euclidBall w₀.1 r) (fun x ↦ u (x + z₀.1, t + z₀.2)) =
        sliceDirichletIntegral (euclidBall (w₀.1 + z₀.1) r) (fun y ↦ u (y, t + z₀.2)) :=
    fun t ↦ sliceDirichletIntegral_translate (fun y ↦ u (y, t + z₀.2)) z₀.1 w₀.1 r
  simp_rw [fst_translateSpacetime, snd_translateSpacetime, translateSpacetime_def, hslice_eq]
  have hI : Ioo (w₀.2 + z₀.2 - r ^ 2) (w₀.2 + z₀.2) = Ioo (w₀.2 - r ^ 2 + z₀.2) (w₀.2 + z₀.2) := by
    ring_nf
  rw [hI]
  exact setIntegral_Ioo_translate z₀.2 (w₀.2 - r ^ 2) w₀.2
    fun s ↦ sliceDirichletIntegral (euclidBall (w₀.1 + z₀.1) r) (fun y ↦ u (y, s))

private lemma sliceDirichletIntegral_rescale {lam : ℝ} (hlam : 0 < lam)
    (w : Vec3 → Vec3) (x₀ : Vec3) (r : ℝ) :
    sliceDirichletIntegral (euclidBall x₀ r) (fun x ↦ lam • w (lam • x)) =
      lam * sliceDirichletIntegral (euclidBall (lam • x₀) (lam * r)) w := by
  have hB1 : IsOpen (euclidBall x₀ r) := isOpen_euclidBall x₀ r
  have hB2 : IsOpen (euclidBall (lam • x₀) (lam * r)) := isOpen_euclidBall (lam • x₀) (lam * r)
  have hpre1 := preimage_inv_smul_euclidBall hlam x₀ r
  have hpre2 := preimage_smul_euclidBall hlam x₀ r
  by_cases hex : ∃ G : Vec3 → VelGrad3,
      (∀ i j : Fin 3,
        MemLp (fun y ↦ G y i j) 2 (volume.restrict (euclidBall (lam • x₀) (lam * r)))) ∧
      HasWeakVelGradOn (euclidBall (lam • x₀) (lam * r)) w G
  · obtain ⟨G, hG_lp, hw⟩ := hex
    have hw_sc : HasWeakVelGradOn (euclidBall x₀ r) (fun x ↦ lam • w (lam • x))
        (fun x i j ↦ lam ^ 2 * G (lam • x) i j) :=
      hasWeakVelGradOn_comp_scale hB1 hlam (by rwa [hpre1])
    let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
    have hG_sc_lp : ∀ i j : Fin 3,
        MemLp (fun x ↦ lam ^ 2 * G (lam • x) i j) 2 (volume.restrict (euclidBall x₀ r)) :=
      fun i j ↦ (memLp_of_quasiMeasurePreserving_smul ex ENNReal.ofReal_ne_top
        (map_smul_vec3_volume hlam) hB2.measurableSet hpre2 (hG_lp i j)).const_mul (lam ^ 2)
    rw [sliceDirichletIntegral_eq_of_hasWeakVelGradOn hB1 hG_sc_lp hw_sc,
      sliceDirichletIntegral_eq_of_hasWeakVelGradOn hB2 hG_lp hw]
    have hpt : (fun x ↦ velGradNormSq (fun i j ↦ lam ^ 2 * G (lam • x) i j)) =
        fun x ↦ lam ^ 4 * velGradNormSq (G (lam • x)) := funext fun x ↦ by
      simp only [velGradNormSq_apply, mul_pow, ← Finset.mul_sum]
      congr 1; ring
    rw [hpt, integral_const_mul,
      setIntegral_euclidBall_smul hlam x₀ r fun y ↦ velGradNormSq (G y), smul_eq_mul]
    field_simp [hlam.ne']
  · have hnex_sc : ¬ ∃ G' : Vec3 → VelGrad3,
        (∀ i j : Fin 3, MemLp (fun x ↦ G' x i j) 2 (volume.restrict (euclidBall x₀ r))) ∧
        HasWeakVelGradOn (euclidBall x₀ r) (fun x ↦ lam • w (lam • x)) G' := by
      rintro ⟨G', hG'_lp, hw'⟩
      let ex : Vec3 ≃ᵐ Vec3 :=
        (Homeomorph.smul (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne'))).toMeasurableEquiv
      have hG''_lp : ∀ i j : Fin 3,
          MemLp (fun y ↦ (lam⁻¹) ^ 2 * G' (lam⁻¹ • y) i j) 2
            (volume.restrict (euclidBall (lam • x₀) (lam * r))) := fun i j ↦
        (memLp_of_quasiMeasurePreserving_smul ex ENNReal.ofReal_ne_top
          (map_smul_vec3_volume (inv_pos.mpr hlam)) hB1.measurableSet hpre1
          (hG'_lp i j)).const_mul ((lam⁻¹) ^ 2)
      have hw'' : HasWeakVelGradOn (euclidBall (lam • x₀) (lam * r)) w
          (fun y i j ↦ (lam⁻¹) ^ 2 * G' (lam⁻¹ • y) i j) := by
        have hp2' : (fun x ↦ (lam⁻¹)⁻¹ • x) ⁻¹' euclidBall (lam • x₀) (lam * r) =
            euclidBall x₀ r := by simp only [inv_inv]; exact hpre2
        have h := hasWeakVelGradOn_comp_scale hB2 (inv_pos.mpr hlam) (by rwa [hp2'])
        refine h.congr_ae (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
        simp [smul_inv_smul₀ hlam.ne', inv_smul_smul₀ hlam.ne']
      exact hex ⟨_, hG''_lp, hw''⟩
    rw [sliceDirichletIntegral_eq_zero_of_not_exists hnex_sc,
      sliceDirichletIntegral_eq_zero_of_not_exists hex, mul_zero]

/-- Parabolic Navier–Stokes scaling invariance of `scaledDirichletE` ($\lambda > 0$):
$E(u_\lambda; z_0, r) = E(u; S_\lambda(z_0), \lambda r)$. -/
theorem scaledDirichletE_rescaleVel {lam : ℝ} (hlam : 0 < lam)
    (u : Spacetime3 → Vec3) (z₀ : Spacetime3) (r : ℝ) :
    scaledDirichletE (rescaleVel lam u) z₀ r =
      scaledDirichletE u (parabolicPointScale lam z₀) (lam * r) := by
  rw [scaledDirichletE_apply, scaledDirichletE_apply]
  have hslice_sc : ∀ t : ℝ,
      sliceDirichletIntegral (euclidBall z₀.1 r) (fun x ↦ rescaleVel lam u (x, t)) =
        lam * sliceDirichletIntegral (euclidBall (lam • z₀.1) (lam * r))
          (fun y ↦ u (y, lam ^ 2 * t)) := fun t ↦ by
    simp only [rescaleVel_apply, parabolicPointScale_def]
    exact sliceDirichletIntegral_rescale hlam (fun y ↦ u (y, lam ^ 2 * t)) z₀.1 r
  simp_rw [hslice_sc, fst_parabolicPointScale, snd_parabolicPointScale]
  rw [integral_const_mul,
    setIntegral_Ioo_mul_pos (sq_pos_of_pos hlam) (z₀.2 - r ^ 2) z₀.2
      fun s ↦ sliceDirichletIntegral (euclidBall (lam • z₀.1) (lam * r)) (fun y ↦ u (y, s)),
    smul_eq_mul]
  have hI : Ioo (lam ^ 2 * (z₀.2 - r ^ 2)) (lam ^ 2 * z₀.2) =
      Ioo (lam ^ 2 * z₀.2 - (lam * r) ^ 2) (lam ^ 2 * z₀.2) := by ring_nf
  rw [hI]
  by_cases hr : r = 0
  · subst hr; simp
  · field_simp [hlam.ne', hr]

end IncompressibleNavierStokes
end
