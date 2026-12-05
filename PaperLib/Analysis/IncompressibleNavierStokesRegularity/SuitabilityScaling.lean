module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Parabolic Rescaling and Translation Invariances for Suitable Weak Solutions

Building on `PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs`, this module
establishes measure-scaling formulas for space-time translations and positive parabolic
Navier–Stokes dilations $(x, t) \mapsto (\lambda x, \lambda^2 t)$ ($\lambda > 0$), together with
the resulting invariances of weak spatial velocity gradients, distributional momentum identities,
Caffarelli–Kohn–Nirenberg local energy inequalities, `IsSuitableWeakSolutionOn`, and
`IsRegularPointAt`.

## Main declarations
* `map_smul_vec3_volume`, `map_mul_real_volume`, `parabolicPointScaleMeasurableEquiv`,
  `map_parabolicPointScale_volume`, `map_addRight_spacetime_volume`,
  `setIntegral_parabolicPointScale`, `setIntegral_translateSpacetime`
* `hasWeakVelGradOn_comp_translate`, `hasWeakVelGradOn_comp_scale`
* `IsSuitableWeakSolutionOn.translate`, `IsSuitableWeakSolutionOn.rescale`
* `isRegularPointAt_translate_iff`, `isRegularPointAt_rescaleVel_iff`

## Source correspondence
* `sec:ins-parabolic-scaling` — module overview and measure-scaling formulas.
* `prop:ins-scaling-and-monotonicity` — `IsSuitableWeakSolutionOn.translate`,
  `IsSuitableWeakSolutionOn.rescale`, `isRegularPointAt_translate_iff`,
  `isRegularPointAt_rescaleVel_iff`.
-/

@[expose] public section
noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter InnerProductSpace
open scoped ContDiff ENNReal Gradient Laplacian Pointwise RealInnerProductSpace Topology

/-! ### Measure-theoretic transformation helpers -/

private lemma integrable_of_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : β → E}
    {g : α → β} (hf : Integrable f ν) (hg : MeasurePreserving g μ ν) : Integrable (f ∘ g) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hg)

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

private lemma integrable_of_quasiMeasurePreserving_smul {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {f : β → E}
    (e : α ≃ᵐ β) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hmap : Measure.map e μ = c • ν)
    {S : Set α} {T : Set β} (hT : MeasurableSet T) (hpre : e ⁻¹' T = S)
    (hf : Integrable f (ν.restrict T)) : Integrable (f ∘ e) (μ.restrict S) :=
  memLp_one_iff_integrable.mp
    (memLp_of_quasiMeasurePreserving_smul e hc hmap hT hpre (memLp_one_iff_integrable.mpr hf))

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

/-! ### Parabolic dilation and translation measure-scaling formulas -/

/-- Pushforward of three-dimensional Lebesgue measure under positive dilation $x \mapsto \mu x$
scales `volume` by $\mu^{-3}$. -/
theorem map_smul_vec3_volume {μ : ℝ} (hμ : 0 < μ) :
    Measure.map ((Homeomorph.smul (Units.mk0 μ hμ.ne')).toMeasurableEquiv : Vec3 ≃ᵐ Vec3) volume =
      ENNReal.ofReal ((μ ^ 3)⁻¹) • volume := by
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 μ hμ.ne')).toMeasurableEquiv
  ext S hS
  have hp : ex ⁻¹' S = μ⁻¹ • S := by
    ext x; simp [ex, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hμ.ne')]
  rw [Measure.map_apply ex.measurable hS, smul_apply, smul_eq_mul, hp,
    Measure.addHaar_smul volume (μ⁻¹) S, finrank_euclideanSpace, Fintype.card_fin, abs_pow,
    abs_of_pos (inv_pos.mpr hμ), inv_pow]

/-- Pushforward of one-dimensional Lebesgue measure under positive dilation $t \mapsto c t$
scales `volume` by $c^{-1}$. -/
theorem map_mul_real_volume {c : ℝ} (hc : 0 < c) :
    Measure.map ((Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv : ℝ ≃ᵐ ℝ) volume =
      ENNReal.ofReal (c⁻¹) • volume := by
  let et : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  ext S hS
  have hp : et ⁻¹' S = c⁻¹ • S := by
    ext t; simp [et, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), smul_eq_mul]
  rw [Measure.map_apply et.measurable hS, smul_apply, smul_eq_mul, hp,
    Measure.addHaar_smul volume (c⁻¹) S, Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr hc)]

/-- Measurable equivalence on $\mathbb{R}^3 \times \mathbb{R}$ induced by positive parabolic
dilation $(x, t) \mapsto (\lambda x, \lambda^2 t)$ ($\lambda > 0$). -/
def parabolicPointScaleMeasurableEquiv {lam : ℝ} (hlam : 0 < lam) :
    MeasurableEquiv Spacetime3 Spacetime3 :=
  (Homeomorph.prodCongr (Homeomorph.smul (Units.mk0 lam hlam.ne'))
    (Homeomorph.mulLeft₀ (lam ^ 2) (sq_pos_of_pos hlam).ne')).toMeasurableEquiv

@[simp, grind =]
lemma parabolicPointScaleMeasurableEquiv_apply {lam : ℝ} (hlam : 0 < lam) (z : Spacetime3) :
    parabolicPointScaleMeasurableEquiv hlam z = parabolicPointScale lam z := by
  ext <;> simp [parabolicPointScaleMeasurableEquiv]

lemma parabolicPointScaleMeasurableEquiv_def {lam : ℝ} (hlam : 0 < lam) :
    parabolicPointScaleMeasurableEquiv hlam =
      (Homeomorph.prodCongr (Homeomorph.smul (Units.mk0 lam hlam.ne'))
        (Homeomorph.mulLeft₀ (lam ^ 2) (sq_pos_of_pos hlam).ne')).toMeasurableEquiv := rfl

/-- Pushforward of space-time Lebesgue measure on $\mathbb{R}^3 \times \mathbb{R}$ under positive
parabolic dilation $(x, t) \mapsto (\lambda x, \lambda^2 t)$ scales `volume` by $\lambda^{-5}$. -/
theorem map_parabolicPointScale_volume {lam : ℝ} (hlam : 0 < lam) :
    Measure.map (parabolicPointScale lam) volume = ENNReal.ofReal ((lam ^ 5)⁻¹) • volume := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
  let et : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (lam ^ 2) hlam2.ne').toMeasurableEquiv
  have hm_ps : Measurable (parabolicPointScale lam) :=
    (ex.measurable.comp measurable_fst).prodMk (et.measurable.comp measurable_snd)
  ext S hS
  rw [Measure.map_apply hm_ps hS, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_apply (hm_ps hS), Measure.prod_apply hS]
  have hfib : ∀ x : Vec3, (volume : Measure ℝ) (Prod.mk x ⁻¹' (parabolicPointScale lam ⁻¹' S)) =
      ENNReal.ofReal ((lam ^ 2)⁻¹) * (volume : Measure ℝ) (Prod.mk (ex x) ⁻¹' S) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' (parabolicPointScale lam ⁻¹' S) = et ⁻¹' (Prod.mk (ex x) ⁻¹' S) := rfl
    rw [hpre, ← Measure.map_apply et.measurable (measurable_prodMk_left hS),
      map_mul_real_volume hlam2, smul_apply, smul_eq_mul]
  simp_rw [hfib]
  let fm : Vec3 → ℝ≥0∞ := fun y ↦ (volume : Measure ℝ) (Prod.mk y ⁻¹' S)
  have hfm : Measurable fm := measurable_measure_prodMk_left hS
  have hl1 := lintegral_const_mul (μ := volume) (ENNReal.ofReal ((lam ^ 2)⁻¹))
    (hfm.comp ex.measurable)
  dsimp only [fm, Function.comp_def] at hl1
  rw [hl1, ← lintegral_map hfm ex.measurable, map_smul_vec3_volume hlam, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_inv, ← pow_add]

/-- Space-time Lebesgue measure on $\mathbb{R}^3 \times \mathbb{R}$ is invariant under
right translation by any $z_0 \in \mathbb{R}^3 \times \mathbb{R}$. -/
theorem map_addRight_spacetime_volume (z₀ : Spacetime3) :
    Measure.map ((Homeomorph.addRight z₀).toMeasurableEquiv : Spacetime3 ≃ᵐ _) volume = volume := by
  let ex := (Homeomorph.addRight z₀.1).toMeasurableEquiv
  let et := (Homeomorph.addRight z₀.2).toMeasurableEquiv
  have hfn : ((Homeomorph.addRight z₀).toMeasurableEquiv : Spacetime3 → Spacetime3) =
      Prod.map ex et := rfl
  have hx : Measure.map ex volume = volume := map_add_right_eq_self volume z₀.1
  have ht : Measure.map et volume = volume := map_add_right_eq_self volume z₀.2
  rw [hfn, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ ex.measurable et.measurable, hx, ht]

/-- Change-of-variables formula for Bochner set integrals on $\mathbb{R}^3 \times \mathbb{R}$ under
positive parabolic dilation $(x, t) \mapsto (\lambda x, \lambda^2 t)$ ($\lambda > 0$). -/
theorem setIntegral_parabolicPointScale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam : ℝ} (hlam : 0 < lam) (S : Set Spacetime3) (f : Spacetime3 → F) :
    ∫ z in parabolicPointScale lam ⁻¹' S, f (parabolicPointScale lam z) =
      (lam ^ 5)⁻¹ • ∫ w in S, f w := by
  let e := parabolicPointScaleMeasurableEquiv hlam
  have hfn : (e : Spacetime3 → Spacetime3) = parabolicPointScale lam :=
    funext (parabolicPointScaleMeasurableEquiv_apply hlam)
  have heq := setIntegral_map_equiv (μ := volume) e f S
  rw [hfn, map_parabolicPointScale_volume hlam, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at heq
  exact heq.symm

/-- Change-of-variables formula for Bochner set integrals on $\mathbb{R}^3 \times \mathbb{R}$ under
space-time translation $z \mapsto z + z_0$. -/
theorem setIntegral_translateSpacetime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z₀ : Spacetime3) (S : Set Spacetime3) (f : Spacetime3 → F) :
    ∫ z in translateSpacetime z₀ ⁻¹' S, f (translateSpacetime z₀ z) = ∫ w in S, f w := by
  let e := (Homeomorph.addRight z₀).toMeasurableEquiv
  have hfn : (e : Spacetime3 → Spacetime3) = translateSpacetime z₀ := rfl
  have heq := setIntegral_map_equiv (μ := volume) e f S
  rw [map_addRight_spacetime_volume z₀, hfn] at heq
  exact heq.symm

/-! ### Private spatial and temporal transformation helpers -/

private lemma setIntegral_addRight_vec3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : Vec3) (S : Set Vec3) (f : Vec3 → F) :
    ∫ x in (fun x ↦ x + x₀) ⁻¹' S, f (x + x₀) = ∫ y in S, f y := by
  let e := (Homeomorph.addRight x₀).toMeasurableEquiv
  have hmap : Measure.map e volume = volume := map_add_right_eq_self volume x₀
  have heq := setIntegral_map_equiv (μ := volume) e f S
  rw [hmap] at heq; exact heq.symm

private lemma setIntegral_smul_vec3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam : ℝ} (hlam : 0 < lam) (S : Set Vec3) (f : Vec3 → F) :
    ∫ x in (fun x ↦ lam • x) ⁻¹' S, f (lam • x) = (lam ^ 3)⁻¹ • ∫ y in S, f y := by
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
  have heq := setIntegral_map_equiv (μ := volume) ex f S
  rw [map_smul_vec3_volume hlam, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)] at heq
  exact heq.symm

private lemma locallyIntegrableOn_comp_addRight {E : Type*} [NormedAddCommGroup E]
    {Ω : Set Vec3} (hΩ : IsOpen Ω) (x₀ : Vec3) {v : Vec3 → E}
    (hv : LocallyIntegrableOn v Ω volume) :
    LocallyIntegrableOn (fun x ↦ v (x + x₀)) ((fun x ↦ x + x₀) ⁻¹' Ω) volume := by
  let ex := (Homeomorph.addRight x₀).toMeasurableEquiv
  have hΩ' : IsOpen ((fun x ↦ x + x₀) ⁻¹' Ω) := hΩ.preimage (continuous_id.add continuous_const)
  rw [locallyIntegrableOn_iff hΩ'.isLocallyClosed]; intro K hKΩ' hKc
  have hK_img : (ex : Vec3 → Vec3) '' K ⊆ Ω := by rintro _ ⟨x, hx, rfl⟩; exact hKΩ' hx
  have hKc_img : IsCompact ((ex : Vec3 → Vec3) '' K) :=
    hKc.image (continuous_id.add continuous_const)
  exact integrable_of_measurePreserving (hv.integrableOn_compact_subset hK_img hKc_img)
    (measurePreserving_restrict_preimage ex (map_add_right_eq_self volume x₀)
      hKc_img.isClosed.measurableSet (ex.toEquiv.preimage_image K))

private lemma locallyIntegrableOn_comp_smul {E : Type*} [NormedAddCommGroup E]
    {Ω : Set Vec3} (hΩ : IsOpen Ω) {lam : ℝ} (hlam : 0 < lam) {v : Vec3 → E}
    (hv : LocallyIntegrableOn v Ω volume) :
    LocallyIntegrableOn (fun x ↦ v (lam • x)) ((fun x ↦ lam • x) ⁻¹' Ω) volume := by
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
  have hΩ' : IsOpen ((fun x ↦ lam • x) ⁻¹' Ω) := hΩ.preimage (continuous_id.const_smul lam)
  rw [locallyIntegrableOn_iff hΩ'.isLocallyClosed]; intro K hKΩ' hKc
  have hK_img : (fun x : Vec3 ↦ lam • x) '' K ⊆ Ω := by rintro _ ⟨x, hx, rfl⟩; exact hKΩ' hx
  have hKc_img : IsCompact ((fun x : Vec3 ↦ lam • x) '' K) :=
    hKc.image (continuous_id.const_smul lam)
  exact integrable_of_quasiMeasurePreserving_smul ex ENNReal.ofReal_ne_top
    (map_smul_vec3_volume hlam) hKc_img.isClosed.measurableSet
    ((Homeomorph.smul (Units.mk0 lam hlam.ne')).toEquiv.preimage_image K)
    (hv.integrableOn_compact_subset hK_img hKc_img)

private lemma testFun_subRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Vec3} (x₀ : Vec3) {f : Vec3 → E} (hf : ContDiff ℝ ∞ f)
    (hf_cs : HasCompactSupport f) (hf_sub : tsupport f ⊆ (fun x ↦ x + x₀) ⁻¹' Ω) :
    ContDiff ℝ ∞ (fun y ↦ f (y - x₀)) ∧ HasCompactSupport (fun y ↦ f (y - x₀)) ∧
      tsupport (fun y ↦ f (y - x₀)) ⊆ Ω :=
  ⟨hf.comp (contDiff_id.sub contDiff_const), hf_cs.comp_homeomorph (Homeomorph.subRight x₀),
    (tsupport_comp_subset_preimage f (continuous_id.sub continuous_const)).trans fun y hy ↦ by
      simpa using hf_sub hy⟩

private lemma testFun_invSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set Vec3} {lam : ℝ} (hlam : 0 < lam) {f : Vec3 → E} (hf : ContDiff ℝ ∞ f)
    (hf_cs : HasCompactSupport f) (hf_sub : tsupport f ⊆ (fun x ↦ lam • x) ⁻¹' Ω) :
    ContDiff ℝ ∞ (fun y ↦ f (lam⁻¹ • y)) ∧ HasCompactSupport (fun y ↦ f (lam⁻¹ • y)) ∧
      tsupport (fun y ↦ f (lam⁻¹ • y)) ⊆ Ω :=
  ⟨hf.comp (contDiff_id.const_smul lam⁻¹),
    hf_cs.comp_homeomorph (Homeomorph.smul (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne'))),
    (tsupport_comp_subset_preimage f (continuous_id.const_smul lam⁻¹)).trans fun y hy ↦ by
      simpa [smul_inv_smul₀ hlam.ne'] using hf_sub hy⟩

private lemma contDiff_slice_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hf : ContDiff ℝ ∞ f) (t : ℝ) : ContDiff ℝ ∞ (fun x ↦ f (x, t)) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_slice_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hf : ContDiff ℝ ∞ f) (x : Vec3) : ContDiff ℝ ∞ (fun s ↦ f (x, s)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_slice_coord {ψ : Spacetime3 → Vec3} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ)
    (i : Fin 3) : ContDiff ℝ ∞ (fun x ↦ ψ (x, t) i) :=
  (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp (contDiff_slice_x hψ t)

private lemma gradient_comp_add_right (x₀ : Vec3) {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Vec3) : ∇ (fun y ↦ f (y + x₀)) x = ∇ f (x + x₀) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, gradient, toDual_symm_apply, toDual_symm_apply]
  have hd : HasFDerivAt (fun y ↦ f (y + x₀))
      ((fderiv ℝ f (x + x₀)).comp (ContinuousLinearMap.id ℝ Vec3)) x :=
    ((hf.differentiable one_ne_zero (x + x₀)).hasFDerivAt).comp x ((hasFDerivAt_id x).add_const x₀)
  rw [hd.fderiv, ContinuousLinearMap.comp_id]

private lemma gradient_comp_smul (c : ℝ) {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f) (x : Vec3) :
    ∇ (fun y ↦ f (c • y)) x = c • ∇ f (c • x) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, gradient, toDual_symm_apply, inner_smul_left, RCLike.conj_to_real,
    ← inner_smul_right, toDual_symm_apply]
  let Lc : Vec3 →L[ℝ] Vec3 := c • ContinuousLinearMap.id ℝ Vec3
  have hd : HasFDerivAt (fun y ↦ f (c • y)) ((fderiv ℝ f (c • x)).comp Lc) x :=
    ((hf.differentiable one_ne_zero (c • x)).hasFDerivAt).comp x Lc.hasFDerivAt
  rw [hd.fderiv]; rfl

private lemma deriv_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t a : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ f (s - a)) (t + a) = deriv f t := by
  have h1 : HasDerivAt f (deriv f t) ((t + a) - a) :=
    (add_sub_cancel_right t a).symm ▸ hf.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ s - a) 1 (t + a) := by
    simpa using (hasDerivAt_id (t + a)).sub_const a
  change deriv (f ∘ fun s ↦ s - a) (t + a) = deriv f t
  simpa using (HasDerivAt.scomp (t + a) h1 h2).deriv

private lemma deriv_comp_inv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t c : ℝ} (hc : c ≠ 0) (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ f (c⁻¹ * s)) (c * t) = c⁻¹ • deriv f t := by
  have h1 : HasDerivAt f (deriv f t) (c⁻¹ * (c * t)) :=
    (inv_mul_cancel_left₀ hc t).symm ▸ hf.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ c⁻¹ * s) c⁻¹ (c * t) := by
    simpa using (hasDerivAt_id (c * t)).const_mul c⁻¹
  exact (HasDerivAt.scomp (c * t) h1 h2).deriv

private lemma preimage_addRight_Ioo (a b t₀ : ℝ) :
    (fun t : ℝ ↦ t + t₀) ⁻¹' Ioo a b = Ioo (a - t₀) (b - t₀) := by
  ext t; simp [sub_lt_iff_lt_add, lt_sub_iff_add_lt]

private lemma preimage_addRight_Ioc (a b t₀ : ℝ) :
    (fun t : ℝ ↦ t + t₀) ⁻¹' Ioc a b = Ioc (a - t₀) (b - t₀) := by
  ext t; simp [sub_lt_iff_lt_add, le_sub_iff_add_le]

private lemma preimage_mul_pos_Ioo {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (fun t : ℝ ↦ c * t) ⁻¹' Ioo a b = Ioo (c⁻¹ * a) (c⁻¹ * b) := by
  ext t; simp only [mem_preimage, mem_Ioo, inv_mul_lt_iff₀ hc, lt_inv_mul_iff₀ hc]

private lemma preimage_mul_pos_Ioc {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (fun t : ℝ ↦ c * t) ⁻¹' Ioc a b = Ioc (c⁻¹ * a) (c⁻¹ * b) := by
  ext t; simp only [mem_preimage, mem_Ioc, inv_mul_lt_iff₀ hc, le_inv_mul_iff₀ hc]

private lemma preimage_translateSpacetime_prod_Ioo (Ω : Set Vec3) (a b : ℝ) (z₀ : Spacetime3) :
    translateSpacetime z₀ ⁻¹' (Ω ×ˢ Ioo a b) =
      ((fun x ↦ x + z₀.1) ⁻¹' Ω) ×ˢ Ioo (a - z₀.2) (b - z₀.2) := by
  ext z; simp [sub_lt_iff_lt_add, lt_sub_iff_add_lt]

private lemma preimage_parabolicPointScale_prod_Ioo {Ω : Set Vec3} {lam a b : ℝ} (hlam : 0 < lam) :
    parabolicPointScale lam ⁻¹' (Ω ×ˢ Ioo a b) =
      ((fun x ↦ lam • x) ⁻¹' Ω) ×ˢ Ioo ((lam ^ 2)⁻¹ * a) ((lam ^ 2)⁻¹ * b) := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  ext z; simp only [mem_preimage, mem_prod, mem_Ioo, fst_parabolicPointScale,
    snd_parabolicPointScale, inv_mul_lt_iff₀ hlam2, lt_inv_mul_iff₀ hlam2]

private def invParabolicHomeomorph {lam : ℝ} (hlam : 0 < lam) : Spacetime3 ≃ₜ Spacetime3 :=
  Homeomorph.prodCongr (Homeomorph.smul (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne')))
    (Homeomorph.mulLeft₀ (lam ^ 2)⁻¹ (inv_ne_zero (sq_pos_of_pos hlam).ne'))

private abbrev localEnergyRHS (u : Spacetime3 → Vec3) (π φ : Spacetime3 → ℝ) (z : Spacetime3) :
    ℝ :=
  ‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
    ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)

private abbrev LocalEnergyIneqOn (Ω : Set Vec3) (t₁ t₂ : ℝ) (u : Spacetime3 → Vec3)
    (G : Spacetime3 → VelGrad3) (π : Spacetime3 → ℝ) : Prop :=
  ∀ φ, IsLocalEnergyCutoffOn Ω t₁ φ → ∀ᵐ t ∂volume.restrict (Ioc t₁ t₂),
    (∫ x in Ω, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
      2 * (∫ z in Ω ×ˢ Ioo t₁ t, velGradNormSq (G z) * φ z) ≤
      ∫ z in Ω ×ˢ Ioo t₁ t, localEnergyRHS u π φ z

/-! ### Weak spatial velocity gradient translation and scaling -/

/-- Translation invariance of `HasWeakVelGradOn`: shifting the domain and functions by $x_0$
preserves weak spatial velocity gradients on open sets $\Omega \subseteq \mathbb{R}^3$. -/
theorem hasWeakVelGradOn_comp_translate {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (x₀ : Vec3)
    (hw : HasWeakVelGradOn ((fun x ↦ x + x₀) ⁻¹' Ω) w G) :
    HasWeakVelGradOn Ω (fun y ↦ w (y - x₀)) (fun y ↦ G (y - x₀)) := by
  obtain ⟨hw_loc, hG_loc, hibp⟩ := hasWeakVelGradOn_iff.mp hw
  have hΩ_pre : IsOpen ((fun x ↦ x + x₀) ⁻¹' Ω) := hΩ.preimage (continuous_id.add continuous_const)
  have hpre_inv : (fun y ↦ y + -x₀) ⁻¹' ((fun x ↦ x + x₀) ⁻¹' Ω) = Ω := by ext y; simp [add_assoc]
  refine hasWeakVelGradOn_iff.mpr ⟨?_, fun i j ↦ ?_, fun i φ hφ hφ_cs hφ_sub ↦ ?_⟩
  · have h1 := locallyIntegrableOn_comp_addRight hΩ_pre (-x₀) hw_loc
    rw [hpre_inv] at h1; simpa only [← sub_eq_add_neg] using h1
  · have h1 := locallyIntegrableOn_comp_addRight hΩ_pre (-x₀) (hG_loc i j)
    rw [hpre_inv] at h1; simpa only [← sub_eq_add_neg] using h1
  · let ψ : Vec3 → ℝ := fun x ↦ φ (x + x₀)
    have hψ_sub : tsupport ψ ⊆ (fun x ↦ x + x₀) ⁻¹' Ω :=
      (tsupport_comp_subset_preimage φ (continuous_id.add continuous_const)).trans
        (preimage_mono hφ_sub)
    have h1 := setIntegral_addRight_vec3 (-x₀) ((fun x ↦ x + x₀) ⁻¹' Ω) (fun x ↦ w x i • ∇ ψ x)
    have h2 := setIntegral_addRight_vec3 (-x₀) ((fun x ↦ x + x₀) ⁻¹' Ω)
      (fun x ↦ ψ x • WithLp.toLp 2 (G x i))
    rw [hpre_inv] at h1 h2
    have hl : (∫ y in Ω, w (y - x₀) i • ∇ φ y) =
        ∫ x in (fun x ↦ x + x₀) ⁻¹' Ω, w x i • ∇ ψ x :=
      (setIntegral_congr_fun hΩ.measurableSet fun y _ ↦ by
        rw [sub_eq_add_neg, gradient_comp_add_right x₀ (hφ.of_le (by simp)) (y + -x₀),
          neg_add_cancel_right]).trans h1
    have hr : (∫ y in Ω, φ y • WithLp.toLp 2 (G (y - x₀) i)) =
        ∫ x in (fun x ↦ x + x₀) ⁻¹' Ω, ψ x • WithLp.toLp 2 (G x i) :=
      (setIntegral_congr_fun hΩ.measurableSet fun y _ ↦ by simp [ψ, sub_eq_add_neg]).trans h2
    rw [hl, hr, hibp i ψ (hφ.comp (contDiff_id.add contDiff_const))
      (hφ_cs.comp_homeomorph (Homeomorph.addRight x₀)) hψ_sub]

/-- Positive parabolic spatial scaling invariance of `HasWeakVelGradOn` ($\lambda > 0$):
if $G$ is a weak spatial velocity gradient of $w$ on $\lambda \Omega$, then
$x \mapsto \lambda^2 G(\lambda x)$ is a weak spatial velocity gradient of
$x \mapsto \lambda w(\lambda x)$ on $\Omega$. -/
theorem hasWeakVelGradOn_comp_scale {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {lam : ℝ} (hlam : 0 < lam) {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn ((fun x ↦ lam⁻¹ • x) ⁻¹' Ω) w G) :
    HasWeakVelGradOn Ω (fun x ↦ lam • w (lam • x))
      (fun x i j ↦ lam ^ 2 * G (lam • x) i j) := by
  obtain ⟨hw_loc, hG_loc, hibp⟩ := hasWeakVelGradOn_iff.mp hw
  have hΩ_pre : IsOpen ((fun x ↦ lam⁻¹ • x) ⁻¹' Ω) := hΩ.preimage (continuous_id.const_smul lam⁻¹)
  have hpre : (fun x ↦ lam • x) ⁻¹' ((fun x ↦ lam⁻¹ • x) ⁻¹' Ω) = Ω := by ext x; simp [hlam.ne']
  refine hasWeakVelGradOn_iff.mpr ⟨?_, fun i j ↦ ?_, fun i φ hφ hφ_cs hφ_sub ↦ ?_⟩
  · have hloc := locallyIntegrableOn_comp_smul hΩ_pre hlam hw_loc
    rw [hpre] at hloc; exact hloc.smul lam
  · have hloc := locallyIntegrableOn_comp_smul hΩ_pre hlam (hG_loc i j)
    rw [hpre] at hloc; exact hloc.smul (lam ^ 2)
  · let ψ : Vec3 → ℝ := fun y ↦ φ (lam⁻¹ • y)
    have hψ_sub : tsupport ψ ⊆ (fun x ↦ lam⁻¹ • x) ⁻¹' Ω :=
      (tsupport_comp_subset_preimage φ (continuous_id.const_smul lam⁻¹)).trans
        (preimage_mono hφ_sub)
    have h1 := setIntegral_smul_vec3 hlam ((fun x ↦ lam⁻¹ • x) ⁻¹' Ω) (fun y ↦ w y i • ∇ ψ y)
    have h2 := setIntegral_smul_vec3 hlam ((fun x ↦ lam⁻¹ • x) ⁻¹' Ω)
      (fun y ↦ ψ y • WithLp.toLp 2 (G y i))
    rw [hpre] at h1 h2
    have hpt_u : ∀ x : Vec3, (lam • w (lam • x)) i • ∇ φ x =
        (lam ^ 2) • (w (lam • x) i • ∇ ψ (lam • x)) := fun x ↦ by
      rw [gradient_comp_smul lam⁻¹ (hφ.of_le (by simp)) (lam • x), inv_smul_smul₀ hlam.ne',
        PiLp.smul_apply, smul_eq_mul, smul_smul, smul_smul]; congr 1; field_simp [hlam.ne']
    have hpt_g : ∀ x : Vec3, φ x • WithLp.toLp 2 (fun j ↦ lam ^ 2 * G (lam • x) i j) =
        (lam ^ 2) • (ψ (lam • x) • WithLp.toLp 2 (G (lam • x) i)) := fun x ↦ by
      ext j; simp only [PiLp.smul_apply, smul_eq_mul, ψ, inv_smul_smul₀ hlam.ne']; ring
    rw [funext hpt_u, funext hpt_g, integral_smul, integral_smul, h1, h2,
      hibp i ψ (hφ.comp (contDiff_id.const_smul lam⁻¹))
        (hφ_cs.comp_homeomorph (Homeomorph.smul (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne')))) hψ_sub,
      smul_neg, smul_neg]

/-! ### Suitable weak solution translation and positive parabolic dilation invariances -/

private lemma isDistributionalMomentumOn_translate {Ω : Set Vec3} {t₁ t₂ : ℝ} (hΩ : IsOpen Ω)
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ} (z₀ : Spacetime3)
    (hmom : IsDistributionalMomentumOn Ω t₁ t₂ u G π) :
    IsDistributionalMomentumOn ((fun x ↦ x + z₀.1) ⁻¹' Ω) (t₁ - z₀.2) (t₂ - z₀.2)
      (fun z ↦ u (translateSpacetime z₀ z)) (fun z ↦ G (translateSpacetime z₀ z))
      (fun z ↦ π (translateSpacetime z₀ z)) := by
  let Ω' : Set Vec3 := (fun x ↦ x + z₀.1) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.add continuous_const)
  let e_st := (Homeomorph.addRight z₀).toMeasurableEquiv
  have hmp_Q := measurePreserving_restrict_preimage e_st (map_addRight_spacetime_volume z₀)
    (hΩ.measurableSet.prod measurableSet_Ioo) (preimage_translateSpacetime_prod_Ioo Ω t₁ t₂ z₀)
  rw [isDistributionalMomentumOn_iff]; intro ψ hψ hψ_cs hψ_sub
  let ψ' : Spacetime3 → Vec3 := fun w ↦ ψ (w.1 - z₀.1, w.2 - z₀.2)
  have hψ'_sub : tsupport ψ' ⊆ Ω ×ˢ Ioo t₁ t₂ :=
    (tsupport_comp_subset_preimage ψ ((continuous_fst.sub continuous_const).prodMk
      (continuous_snd.sub continuous_const))).trans fun w hw ↦ by
      rcases hψ_sub hw with ⟨hx1, ht1, ht2⟩; dsimp only [Pi.sub_apply] at hx1 ht1 ht2
      exact ⟨by simpa [Ω'] using hx1, by linarith, by linarith⟩
  let F : Spacetime3 → ℝ := fun w ↦
    -⟪u w, timeDerivSpacetime ψ' w⟫ + velGradPairing (G w) (spatialVelGrad ψ' w) -
      convPairing (u w) (spatialVelGrad ψ' w) - π w * spatialDiv (fun x ↦ ψ' (x, w.2)) w.1
  obtain ⟨hm0_int, hm0⟩ := (isDistributionalMomentumOn_iff.mp hmom) ψ'
    (hψ.comp (contDiff_id.sub contDiff_const)) (hψ_cs.comp_homeomorph (Homeomorph.subRight z₀))
    hψ'_sub
  have hpt : ∀ z : Spacetime3,
      (-⟪u (translateSpacetime z₀ z), timeDerivSpacetime ψ z⟫ +
        velGradPairing (G (translateSpacetime z₀ z)) (spatialVelGrad ψ z) -
        convPairing (u (translateSpacetime z₀ z)) (spatialVelGrad ψ z) -
        π (translateSpacetime z₀ z) * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
      F (translateSpacetime z₀ z) := fun z ↦ by
    have hdt : timeDerivSpacetime ψ' (translateSpacetime z₀ z) = timeDerivSpacetime ψ z := by
      rw [timeDerivSpacetime_apply, timeDerivSpacetime_apply,
        show (fun s ↦ ψ' ((translateSpacetime z₀ z).1, s)) = fun s ↦ ψ (z.1, s - z₀.2) from
          funext fun s ↦ by simp [ψ', translateSpacetime_def], snd_translateSpacetime]
      exact deriv_comp_sub_const ((contDiff_slice_t hψ z.1).differentiable (by simp) z.2)
    have hsg : spatialVelGrad ψ' (translateSpacetime z₀ z) = spatialVelGrad ψ z := by
      ext i j; rw [spatialVelGrad_apply, spatialVelGrad_apply]
      simpa [ψ', translateSpacetime_def, sub_eq_add_neg] using congr_arg (fun v : Vec3 ↦ v j)
        (gradient_comp_add_right (-z₀.1) ((contDiff_slice_coord hψ z.2 i).of_le (by simp))
          (z.1 + z₀.1))
    have hdiv_ψ : spatialDiv (fun x ↦ ψ' (x, (translateSpacetime z₀ z).2))
        (translateSpacetime z₀ z).1 = spatialDiv (fun x ↦ ψ (x, z.2)) z.1 := by
      rw [spatialDiv_apply, spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : HasFDerivAt (fun x ↦ ψ (x, z.2) i) (fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1)
          ((z.1 + z₀.1) - z₀.1) := (add_sub_cancel_right z.1 z₀.1).symm ▸
        ((contDiff_slice_coord hψ z.2 i).differentiable (by simp) z.1).hasFDerivAt
      rw [show (fun x ↦ ψ' (x, (translateSpacetime z₀ z).2) i) =
          (fun x ↦ ψ (x, z.2) i) ∘ fun x ↦ id x - z₀.1 from
        funext fun x ↦ by simp [ψ', translateSpacetime_def], fst_translateSpacetime,
        (h1.comp (z.1 + z₀.1) ((hasFDerivAt_id (z.1 + z₀.1)).sub_const z₀.1)).fderiv,
        ContinuousLinearMap.comp_id]
    dsimp only [F]; rw [hdt, hsg, hdiv_ψ]
  have hcov := setIntegral_translateSpacetime z₀ (Ω ×ˢ Ioo t₁ t₂) F
  rw [preimage_translateSpacetime_prod_Ioo, hm0] at hcov
  refine ⟨(integrable_of_measurePreserving (f := F) hm0_int hmp_Q).congr
    (Eventually.of_forall fun z ↦ (hpt z).symm), ?_⟩
  rw [← hcov]
  exact setIntegral_congr_fun (hΩ'.measurableSet.prod measurableSet_Ioo) fun z _ ↦ hpt z

private lemma localEnergy_translate {Ω : Set Vec3} {t₁ t₂ : ℝ} (hΩ : IsOpen Ω)
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ} (z₀ : Spacetime3)
    (hlocE : LocalEnergyIneqOn Ω t₁ t₂ u G π) :
    LocalEnergyIneqOn ((fun x ↦ x + z₀.1) ⁻¹' Ω) (t₁ - z₀.2) (t₂ - z₀.2)
      (fun z ↦ u (translateSpacetime z₀ z)) (fun z ↦ G (translateSpacetime z₀ z))
      (fun z ↦ π (translateSpacetime z₀ z)) := by
  let Ω' : Set Vec3 := (fun x ↦ x + z₀.1) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.add continuous_const)
  let et := (Homeomorph.addRight z₀.2).toMeasurableEquiv
  have hmp_Ioc := measurePreserving_restrict_preimage et (map_add_right_eq_self volume z₀.2)
    measurableSet_Ioc (preimage_addRight_Ioc t₁ t₂ z₀.2)
  intro φ hφ; obtain ⟨hφ_cd, hφ_cs, hφ_sub, hφ_nn⟩ := isLocalEnergyCutoffOn_iff.mp hφ
  let φ' : Spacetime3 → ℝ := fun w ↦ φ (w.1 - z₀.1, w.2 - z₀.2)
  have hφ'_cut : IsLocalEnergyCutoffOn Ω t₁ φ' :=
    isLocalEnergyCutoffOn_iff.mpr
      ⟨hφ_cd.comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)),
        hφ_cs.comp_homeomorph (Homeomorph.subRight z₀),
        (tsupport_comp_subset_preimage φ ((continuous_fst.sub continuous_const).prodMk
          (continuous_snd.sub continuous_const))).trans fun w hw ↦ by
          rcases hφ_sub hw with ⟨hx1, ht1⟩
          dsimp only [Pi.sub_apply] at hx1 ht1; simp only [mem_preimage, mem_Ioi] at hx1 ht1
          exact ⟨by simpa [Ω'] using hx1, mem_Ioi.mpr (by linarith)⟩, fun _ ↦ hφ_nn _⟩
  refine (hmp_Ioc.quasiMeasurePreserving.ae (hlocE φ' hφ'_cut)).mono fun t hineq ↦ ?_
  have hcov_fn : ∀ f : Spacetime3 → ℝ,
      ∫ z in Ω' ×ˢ Ioo (t₁ - z₀.2) t, f (translateSpacetime z₀ z) =
        ∫ w in Ω ×ˢ Ioo t₁ (t + z₀.2), f w := fun f ↦ by
    have h := setIntegral_translateSpacetime z₀ (Ω ×ˢ Ioo t₁ (t + z₀.2)) f
    rwa [preimage_translateSpacetime_prod_Ioo, add_sub_cancel_right] at h
  have hl1 : (∫ x in Ω', ‖u (translateSpacetime z₀ (x, t))‖ ^ 2 * φ (x, t)) =
      ∫ y in Ω, ‖u (y, t + z₀.2)‖ ^ 2 * φ' (y, t + z₀.2) :=
    (setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦ by simp [φ', translateSpacetime_def]).trans
      (setIntegral_addRight_vec3 z₀.1 Ω fun y ↦ ‖u (y, t + z₀.2)‖ ^ 2 * φ' (y, t + z₀.2))
  have hl2 : (∫ z in Ω' ×ˢ Ioo (t₁ - z₀.2) t,
        velGradNormSq (G (translateSpacetime z₀ z)) * φ z) =
      ∫ w in Ω ×ˢ Ioo t₁ (t + z₀.2), velGradNormSq (G w) * φ' w :=
    (setIntegral_congr_fun (hΩ'.measurableSet.prod measurableSet_Ioo) fun z _ ↦ by
      simp [φ', translateSpacetime_def]).trans (hcov_fn fun w ↦ velGradNormSq (G w) * φ' w)
  have hr1 : (∫ z in Ω' ×ˢ Ioo (t₁ - z₀.2) t,
        localEnergyRHS (fun z ↦ u (translateSpacetime z₀ z))
          (fun z ↦ π (translateSpacetime z₀ z)) φ z) =
      ∫ w in Ω ×ˢ Ioo t₁ (t + z₀.2), localEnergyRHS u π φ' w := by
    rw [← hcov_fn (localEnergyRHS u π φ')]
    refine setIntegral_congr_fun (hΩ'.measurableSet.prod measurableSet_Ioo) fun z _ ↦ ?_
    have hdt : deriv (fun s ↦ φ' ((translateSpacetime z₀ z).1, s)) (translateSpacetime z₀ z).2 =
        deriv (fun s ↦ φ (z.1, s)) z.2 := by
      rw [show (fun s ↦ φ' ((translateSpacetime z₀ z).1, s)) = fun s ↦ φ (z.1, s - z₀.2) from
          funext fun s ↦ by simp [φ', translateSpacetime_def], snd_translateSpacetime]
      exact deriv_comp_sub_const ((contDiff_slice_t hφ_cd z.1).differentiable (by simp) z.2)
    have hlap : Δ (fun x ↦ φ' (x, (translateSpacetime z₀ z).2)) (translateSpacetime z₀ z).1 =
        Δ (fun x ↦ φ (x, z.2)) z.1 := by
      rw [show (fun x ↦ φ' (x, (translateSpacetime z₀ z).2)) = fun x ↦ φ (x + -z₀.1, z.2) from
          funext fun x ↦ by simp [φ', translateSpacetime_def, sub_eq_add_neg],
        TauCeti.laplacian_comp_add_right (fun y ↦ φ (y, z.2)) (-z₀.1)]
      simp [translateSpacetime_def]
    have hgr : ∇ (fun x ↦ φ' (x, (translateSpacetime z₀ z).2)) (translateSpacetime z₀ z).1 =
        ∇ (fun x ↦ φ (x, z.2)) z.1 := by
      simpa [φ', translateSpacetime_def, sub_eq_add_neg] using
        gradient_comp_add_right (-z₀.1) ((contDiff_slice_x hφ_cd z.2).of_le (by simp)) (z.1 + z₀.1)
    dsimp only [localEnergyRHS]; rw [hdt, hlap, hgr]
  rwa [hl1, hl2, hr1]

/-- Space-time translation invariance of `IsSuitableWeakSolutionOn`: if $(u, \pi)$ is a suitable
weak solution on $\Omega \times (t_1, t_2)$, then $(z \mapsto u(z + z_0), z \mapsto \pi(z + z_0))$
is a suitable weak solution on $\{x \mid x + x_0 \in \Omega\} \times (t_1 - t_0, t_2 - t_0)$. -/
theorem IsSuitableWeakSolutionOn.translate {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (h : IsSuitableWeakSolutionOn Ω t₁ t₂ u π) (z₀ : Spacetime3) :
    IsSuitableWeakSolutionOn ((fun x ↦ x + z₀.1) ⁻¹' Ω) (t₁ - z₀.2) (t₂ - z₀.2)
      (fun z ↦ u (translateSpacetime z₀ z)) (fun z ↦ π (translateSpacetime z₀ z)) := by
  obtain ⟨hΩ, ht₁₂, hu_m, hπ_m, hπ_int, hu_loc, hu_cont, hdiv, E₀, G, hE₀, hslice, hG_m, hG_int,
    hmom, hlocE⟩ := isSuitableWeakSolutionOn_iff.mp h
  let Ω' : Set Vec3 := (fun x ↦ x + z₀.1) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.add continuous_const)
  let e_st := (Homeomorph.addRight z₀).toMeasurableEquiv
  have hmp_Q := measurePreserving_restrict_preimage e_st (map_addRight_spacetime_volume z₀)
    (hΩ.measurableSet.prod measurableSet_Ioo) (preimage_translateSpacetime_prod_Ioo Ω t₁ t₂ z₀)
  let ex := (Homeomorph.addRight z₀.1).toMeasurableEquiv
  have hmp_Ω := measurePreserving_restrict_preimage ex (map_add_right_eq_self volume z₀.1)
    hΩ.measurableSet (rfl : ex ⁻¹' Ω = Ω')
  let et := (Homeomorph.addRight z₀.2).toMeasurableEquiv
  have hmp_Ioo := measurePreserving_restrict_preimage et (map_add_right_eq_self volume z₀.2)
    measurableSet_Ioo (preimage_addRight_Ioo t₁ t₂ z₀.2)
  refine isSuitableWeakSolutionOn_iff.mpr
    ⟨hΩ', by linarith, hu_m.comp_quasiMeasurePreserving hmp_Q.quasiMeasurePreserving,
      hπ_m.comp_quasiMeasurePreserving hmp_Q.quasiMeasurePreserving,
      integrable_of_measurePreserving (f := fun z ↦ |π z| ^ (3 / 2 : ℝ)) hπ_int hmp_Q,
      fun t ht ↦ locallyIntegrableOn_comp_addRight hΩ z₀.1
        (hu_loc (t + z₀.2) ⟨by linarith [ht.1], by linarith [ht.2]⟩), ?_, ?_,
      E₀, fun z ↦ G (translateSpacetime z₀ z), hE₀, ?_,
      hG_m.comp_quasiMeasurePreserving hmp_Q.quasiMeasurePreserving,
      integrable_of_measurePreserving (f := fun z ↦ velGradNormSq (G z)) hG_int hmp_Q,
      isDistributionalMomentumOn_translate hΩ z₀ hmom, localEnergy_translate hΩ z₀ hlocE⟩
  · intro ψ hψ hψ_cs hψ_sub
    obtain ⟨hψ'_cd, hψ'_cs, hψ'_sub⟩ := testFun_subRight z₀.1 hψ hψ_cs hψ_sub
    have hmap_t : MapsTo (fun t : ℝ ↦ t + z₀.2) (Ioc (t₁ - z₀.2) (t₂ - z₀.2)) (Ioc t₁ t₂) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ((hu_cont _ hψ'_cd hψ'_cs hψ'_sub).comp
      (continuousOn_id.add continuousOn_const) hmap_t).congr fun t _ ↦
      (setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦ by
        simp [translateSpacetime_def]).trans
        (setIntegral_addRight_vec3 z₀.1 Ω fun y ↦ ⟪u (y, t + z₀.2), ψ (y - z₀.1)⟫)
  · refine (hmp_Ioo.quasiMeasurePreserving.ae hdiv).mono fun t hd ↦ ?_
    obtain ⟨hd_loc, hd_eq⟩ := isDistributionalDivFreeOn_iff.mp hd
    refine isDistributionalDivFreeOn_iff.mpr
      ⟨locallyIntegrableOn_comp_addRight hΩ z₀.1 hd_loc, fun φ hφ hφ_cs hφ_sub ↦ ?_⟩
    obtain ⟨hφ'_cd, hφ'_cs, hφ'_sub⟩ := testFun_subRight z₀.1 hφ hφ_cs hφ_sub
    have hd0 : ∫ y in Ω, ⟪u (y, t + z₀.2), ∇ (fun y ↦ φ (y - z₀.1)) y⟫ = 0 :=
      hd_eq _ hφ'_cd hφ'_cs hφ'_sub
    have hcov := (setIntegral_addRight_vec3 z₀.1 Ω
      fun y ↦ ⟪u (y, t + z₀.2), ∇ (fun y ↦ φ (y - z₀.1)) y⟫).trans hd0
    refine (setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦ ?_).trans hcov
    have hg : ∇ (fun y ↦ φ (y - z₀.1)) (x + z₀.1) = ∇ φ x := by
      simpa [sub_eq_add_neg] using
        gradient_comp_add_right (-z₀.1) (hφ.of_le (by simp)) (x + z₀.1)
    simp [translateSpacetime_def, hg]
  · refine (hmp_Ioo.quasiMeasurePreserving.ae hslice).mono fun t ⟨hlp, hle, hw⟩ ↦
      ⟨hlp.comp_measurePreserving hmp_Ω,
        (setIntegral_addRight_vec3 z₀.1 Ω fun y ↦ ‖u (y, t + z₀.2)‖ ^ 2).trans_le hle, ?_⟩
    have hp : (fun x ↦ x + -z₀.1) ⁻¹' Ω' = Ω := by ext y; simp [Ω']
    simpa [sub_neg_eq_add, et, translateSpacetime_def] using
      hasWeakVelGradOn_comp_translate hΩ' (-z₀.1)
        (w := fun y ↦ u (y, t + z₀.2)) (G := fun y ↦ G (y, t + z₀.2)) (by rwa [hp])

private lemma isDistributionalMomentumOn_rescale {Ω : Set Vec3} {t₁ t₂ lam : ℝ} (hΩ : IsOpen Ω)
    (hlam : 0 < lam) {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hmom : IsDistributionalMomentumOn Ω t₁ t₂ u G π) :
    IsDistributionalMomentumOn ((fun x ↦ lam • x) ⁻¹' Ω) ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂)
      (rescaleVel lam u) (rescaleVelGrad lam G) (rescalePress lam π) := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  let Ω' : Set Vec3 := (fun x ↦ lam • x) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.const_smul lam)
  let e_st := parabolicPointScaleMeasurableEquiv hlam
  have he_st_fn : (e_st : Spacetime3 → Spacetime3) = parabolicPointScale lam :=
    funext (parabolicPointScaleMeasurableEquiv_apply hlam)
  have hmap_est : Measure.map e_st volume = ENNReal.ofReal ((lam ^ 5)⁻¹) • volume := by
    rw [he_st_fn]; exact map_parabolicPointScale_volume hlam
  have hpre_Q' : e_st ⁻¹' (Ω ×ˢ Ioo t₁ t₂) = Ω' ×ˢ Ioo ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂) := by
    rw [he_st_fn]; exact preimage_parabolicPointScale_prod_Ioo hlam
  rw [isDistributionalMomentumOn_iff]; intro ψ hψ hψ_cs hψ_sub
  let ψ' : Spacetime3 → Vec3 := fun w ↦ ψ (lam⁻¹ • w.1, (lam ^ 2)⁻¹ * w.2)
  have hψ'_sub : tsupport ψ' ⊆ Ω ×ˢ Ioo t₁ t₂ :=
    (tsupport_comp_subset_preimage ψ ((continuous_fst.const_smul lam⁻¹).prodMk
      (continuous_snd.const_mul (lam ^ 2)⁻¹))).trans fun w hw ↦ by
      rcases hψ_sub hw with ⟨hx1, ht1, ht2⟩
      exact ⟨by simpa [Ω', smul_inv_smul₀ hlam.ne'] using hx1,
        (mul_lt_mul_iff_right₀ (inv_pos.mpr hlam2)).mp ht1,
        (mul_lt_mul_iff_right₀ (inv_pos.mpr hlam2)).mp ht2⟩
  let F : Spacetime3 → ℝ := fun w ↦
    -⟪u w, timeDerivSpacetime ψ' w⟫ + velGradPairing (G w) (spatialVelGrad ψ' w) -
      convPairing (u w) (spatialVelGrad ψ' w) - π w * spatialDiv (fun x ↦ ψ' (x, w.2)) w.1
  obtain ⟨hm0_int, hm0⟩ := (isDistributionalMomentumOn_iff.mp hmom) ψ'
    (hψ.comp ((contDiff_fst.const_smul lam⁻¹).prodMk (contDiff_snd.const_smul (lam ^ 2)⁻¹)))
    (hψ_cs.comp_homeomorph (invParabolicHomeomorph hlam)) hψ'_sub
  have hcov := setIntegral_parabolicPointScale hlam (Ω ×ˢ Ioo t₁ t₂) F
  rw [preimage_parabolicPointScale_prod_Ioo hlam, hm0, smul_zero] at hcov
  have hpt : ∀ z : Spacetime3,
      (-⟪rescaleVel lam u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (rescaleVelGrad lam G z) (spatialVelGrad ψ z) -
        convPairing (rescaleVel lam u z) (spatialVelGrad ψ z) -
        rescalePress lam π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
      lam ^ 3 * F (parabolicPointScale lam z) := fun z ↦ by
    have hdt : timeDerivSpacetime ψ' (parabolicPointScale lam z) =
        (lam ^ 2)⁻¹ • timeDerivSpacetime ψ z := by
      rw [timeDerivSpacetime_apply, timeDerivSpacetime_apply,
        show (fun s ↦ ψ' ((parabolicPointScale lam z).1, s)) = fun s ↦ ψ (z.1, (lam ^ 2)⁻¹ * s)
          from funext fun s ↦ by simp [ψ', parabolicPointScale_def, inv_smul_smul₀ hlam.ne'],
        snd_parabolicPointScale]
      exact deriv_comp_inv_mul hlam2.ne' ((contDiff_slice_t hψ z.1).differentiable (by simp) z.2)
    have hsg : spatialVelGrad ψ' (parabolicPointScale lam z) =
        fun i j ↦ lam⁻¹ * spatialVelGrad ψ z i j := by
      ext i j; rw [spatialVelGrad_apply, spatialVelGrad_apply,
        show (fun x ↦ ψ' (x, (parabolicPointScale lam z).2) i) = fun x ↦ ψ (lam⁻¹ • x, z.2) i
          from funext fun x ↦ by simp [ψ', parabolicPointScale_def, inv_mul_cancel_left₀ hlam2.ne'],
        fst_parabolicPointScale,
        gradient_comp_smul lam⁻¹ ((contDiff_slice_coord hψ z.2 i).of_le (by simp)),
        inv_smul_smul₀ hlam.ne', PiLp.smul_apply, smul_eq_mul]
    have hdiv_ψ : spatialDiv (fun x ↦ ψ' (x, (parabolicPointScale lam z).2))
        (parabolicPointScale lam z).1 = lam⁻¹ * spatialDiv (fun x ↦ ψ (x, z.2)) z.1 := by
      rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let Linv : Vec3 →L[ℝ] Vec3 := lam⁻¹ • ContinuousLinearMap.id ℝ Vec3
      have h1 : HasFDerivAt (fun x ↦ ψ (x, z.2) i) (fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1)
          (Linv (lam • z.1)) := by
        rw [show Linv (lam • z.1) = z.1 from inv_smul_smul₀ hlam.ne' z.1]
        exact ((contDiff_slice_coord hψ z.2 i).differentiable (by simp) z.1).hasFDerivAt
      rw [show (fun x ↦ ψ' (x, (parabolicPointScale lam z).2) i) = (fun x ↦ ψ (x, z.2) i) ∘ Linv
          from funext fun x ↦ by
            simp [ψ', Linv, parabolicPointScale_def, inv_mul_cancel_left₀ hlam2.ne'],
        fst_parabolicPointScale, (HasFDerivAt.comp (lam • z.1) h1 Linv.hasFDerivAt).fderiv]
      simp [Linv, smul_eq_mul]
    have hvg_eq : velGradPairing (rescaleVelGrad lam G z) (spatialVelGrad ψ z) =
        lam ^ 3 * velGradPairing (G (parabolicPointScale lam z))
          (spatialVelGrad ψ' (parabolicPointScale lam z)) := by
      rw [hsg, velGradPairing_apply, velGradPairing_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [rescaleVelGrad_apply]; field_simp [hlam.ne']
    have hcv_eq : convPairing (rescaleVel lam u z) (spatialVelGrad ψ z) =
        lam ^ 3 * convPairing (u (parabolicPointScale lam z))
          (spatialVelGrad ψ' (parabolicPointScale lam z)) := by
      rw [hsg, convPairing_apply, convPairing_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [rescaleVel_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
          field_simp [hlam.ne']
    dsimp only [F]
    rw [hdt, hdiv_ψ, hvg_eq, hcv_eq, rescaleVel_apply, rescalePress_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]; field_simp [hlam.ne']
  refine ⟨((integrable_of_quasiMeasurePreserving_smul e_st ENNReal.ofReal_ne_top hmap_est
      (hΩ.measurableSet.prod measurableSet_Ioo) hpre_Q' hm0_int).const_mul (lam ^ 3)).congr
    (Eventually.of_forall fun z ↦ by dsimp only [Function.comp_def]; rw [he_st_fn, ← hpt z]), ?_⟩
  rw [setIntegral_congr_fun (hΩ'.measurableSet.prod measurableSet_Ioo) fun z _ ↦ hpt z,
    integral_const_mul, hcov, mul_zero]

private lemma localEnergy_rhs_pointwise {lam : ℝ} (hlam : 0 < lam)
    (u : Spacetime3 → Vec3) (π φ : Spacetime3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : Spacetime3) :
    localEnergyRHS (rescaleVel lam u) (rescalePress lam π) φ z =
      lam ^ 4 * localEnergyRHS u π (fun w ↦ φ (lam⁻¹ • w.1, (lam ^ 2)⁻¹ * w.2))
        (parabolicPointScale lam z) := by
  let φ' : Spacetime3 → ℝ := fun w ↦ φ (lam⁻¹ • w.1, (lam ^ 2)⁻¹ * w.2)
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hfn_x : (fun x ↦ φ' (x, (parabolicPointScale lam z).2)) = fun x ↦ φ (lam⁻¹ • x, z.2) :=
    funext fun x ↦ by simp [φ', parabolicPointScale_def, inv_mul_cancel_left₀ hlam2.ne']
  have hdt : deriv (fun s ↦ φ' ((parabolicPointScale lam z).1, s)) (parabolicPointScale lam z).2 =
      (lam ^ 2)⁻¹ * deriv (fun s ↦ φ (z.1, s)) z.2 := by
    rw [show (fun s ↦ φ' ((parabolicPointScale lam z).1, s)) = fun s ↦ φ (z.1, (lam ^ 2)⁻¹ * s)
        from funext fun s ↦ by simp [φ', parabolicPointScale_def, inv_smul_smul₀ hlam.ne'],
      snd_parabolicPointScale]
    simpa [smul_eq_mul] using deriv_comp_inv_mul hlam2.ne'
      ((contDiff_slice_t hφ z.1).differentiable (by simp) z.2)
  have hlap : Δ (fun x ↦ φ' (x, (parabolicPointScale lam z).2)) (parabolicPointScale lam z).1 =
      (lam ^ 2)⁻¹ * Δ (fun x ↦ φ (x, z.2)) z.1 := by
    rw [hfn_x, TauCeti.laplacian_comp_smul_right lam⁻¹ (fun y ↦ φ (y, z.2))]
    simp [parabolicPointScale_def, inv_smul_smul₀ hlam.ne', inv_pow]
  have hgr : ∇ (fun x ↦ φ' (x, (parabolicPointScale lam z).2)) (parabolicPointScale lam z).1 =
      lam⁻¹ • ∇ (fun x ↦ φ (x, z.2)) z.1 := by
    rw [hfn_x, fst_parabolicPointScale,
      gradient_comp_smul lam⁻¹ ((contDiff_slice_x hφ z.2).of_le (by simp)), inv_smul_smul₀ hlam.ne']
  dsimp only [localEnergyRHS]; rw [hdt, hlap, hgr, rescaleVel_apply, rescalePress_apply, norm_smul,
    Real.norm_of_nonneg hlam.le, mul_pow, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  field_simp [hlam.ne']

private lemma localEnergy_rescale {Ω : Set Vec3} {t₁ t₂ lam : ℝ} (hΩ : IsOpen Ω)
    (hlam : 0 < lam) {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hlocE : LocalEnergyIneqOn Ω t₁ t₂ u G π) :
    LocalEnergyIneqOn ((fun x ↦ lam • x) ⁻¹' Ω) ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂)
      (rescaleVel lam u) (rescaleVelGrad lam G) (rescalePress lam π) := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  let Ω' : Set Vec3 := (fun x ↦ lam • x) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.const_smul lam)
  let et : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (lam ^ 2) hlam2.ne').toMeasurableEquiv
  have hqm_Ioc := quasiMeasurePreserving_restrict_preimage et (map_mul_real_volume hlam2)
    measurableSet_Ioc (preimage_mul_pos_Ioc hlam2 t₁ t₂)
  intro φ hφ; obtain ⟨hφ_cd, hφ_cs, hφ_sub, hφ_nn⟩ := isLocalEnergyCutoffOn_iff.mp hφ
  let φ' : Spacetime3 → ℝ := fun w ↦ φ (lam⁻¹ • w.1, (lam ^ 2)⁻¹ * w.2)
  have hφ'_cut : IsLocalEnergyCutoffOn Ω t₁ φ' :=
    isLocalEnergyCutoffOn_iff.mpr
      ⟨hφ_cd.comp ((contDiff_fst.const_smul lam⁻¹).prodMk (contDiff_snd.const_smul (lam ^ 2)⁻¹)),
        hφ_cs.comp_homeomorph (invParabolicHomeomorph hlam),
        (tsupport_comp_subset_preimage φ ((continuous_fst.const_smul lam⁻¹).prodMk
          (continuous_snd.const_mul (lam ^ 2)⁻¹))).trans fun w hw ↦ by
          rcases hφ_sub hw with ⟨hx1, ht1⟩; simp only [mem_preimage, mem_Ioi] at hx1 ht1
          exact ⟨by simpa [Ω', smul_inv_smul₀ hlam.ne'] using hx1,
            (mul_lt_mul_iff_right₀ (inv_pos.mpr hlam2)).mp ht1⟩, fun _ ↦ hφ_nn _⟩
  refine (hqm_Ioc.ae (hlocE φ' hφ'_cut)).mono fun t hineq ↦ ?_
  have hcov_fn : ∀ f : Spacetime3 → ℝ,
      ∫ z in Ω' ×ˢ Ioo ((lam ^ 2)⁻¹ * t₁) t, f (parabolicPointScale lam z) =
        (lam ^ 5)⁻¹ * ∫ w in Ω ×ˢ Ioo t₁ (lam ^ 2 * t), f w := fun f ↦ by
    have h := setIntegral_parabolicPointScale hlam (Ω ×ˢ Ioo t₁ (lam ^ 2 * t)) f
    rwa [preimage_parabolicPointScale_prod_Ioo hlam, inv_mul_cancel_left₀ hlam2.ne',
      smul_eq_mul] at h
  have hl1 : (∫ x in Ω', ‖rescaleVel lam u (x, t)‖ ^ 2 * φ (x, t)) =
      lam⁻¹ * ∫ y in Ω, ‖u (y, lam ^ 2 * t)‖ ^ 2 * φ' (y, lam ^ 2 * t) := by
    rw [setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦
        show ‖rescaleVel lam u (x, t)‖ ^ 2 * φ (x, t) =
            lam ^ 2 * (‖u (lam • x, lam ^ 2 * t)‖ ^ 2 * φ' (lam • x, lam ^ 2 * t)) by
          simp only [rescaleVel_apply, parabolicPointScale_def, φ', inv_smul_smul₀ hlam.ne',
            inv_mul_cancel_left₀ hlam2.ne', norm_smul, Real.norm_of_nonneg hlam.le, mul_pow,
            mul_assoc],
      integral_const_mul,
      setIntegral_smul_vec3 hlam Ω fun y ↦ ‖u (y, lam ^ 2 * t)‖ ^ 2 * φ' (y, lam ^ 2 * t),
      smul_eq_mul]; field_simp [hlam.ne']
  have hl2 : (∫ z in Ω' ×ˢ Ioo ((lam ^ 2)⁻¹ * t₁) t,
        velGradNormSq (rescaleVelGrad lam G z) * φ z) =
      lam⁻¹ * ∫ w in Ω ×ˢ Ioo t₁ (lam ^ 2 * t), velGradNormSq (G w) * φ' w := by
    rw [setIntegral_congr_fun (hΩ'.measurableSet.prod measurableSet_Ioo) fun z _ ↦
        show velGradNormSq (rescaleVelGrad lam G z) * φ z =
            lam ^ 4 * (velGradNormSq (G (parabolicPointScale lam z)) *
              φ' (parabolicPointScale lam z)) by
          rw [show φ z = φ' (parabolicPointScale lam z) by
            simp [φ', parabolicPointScale_def, inv_smul_smul₀ hlam.ne',
              inv_mul_cancel_left₀ hlam2.ne']]
          simp only [velGradNormSq_apply, rescaleVelGrad_apply, mul_pow, ← Finset.mul_sum]; ring,
      integral_const_mul, hcov_fn (fun w ↦ velGradNormSq (G w) * φ' w)]; field_simp [hlam.ne']
  have hr1 : (∫ z in Ω' ×ˢ Ioo ((lam ^ 2)⁻¹ * t₁) t,
        localEnergyRHS (rescaleVel lam u) (rescalePress lam π) φ z) =
      lam⁻¹ * ∫ w in Ω ×ˢ Ioo t₁ (lam ^ 2 * t), localEnergyRHS u π φ' w := by
    rw [setIntegral_congr_fun (hΩ'.measurableSet.prod measurableSet_Ioo)
        fun z _ ↦ localEnergy_rhs_pointwise hlam u π φ hφ_cd z,
      integral_const_mul, hcov_fn (localEnergyRHS u π φ')]; field_simp [hlam.ne']
  have het_t : et t = lam ^ 2 * t := rfl
  rw [het_t] at hineq; rw [hl1, hl2, hr1]
  linarith [mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hlam.le)]

/-- Parabolic Navier–Stokes rescaling invariance of `IsSuitableWeakSolutionOn` ($\lambda > 0$):
if $(u, \pi)$ is a suitable weak solution on $\Omega \times (t_1, t_2)$, then
$(u_\lambda, \pi_\lambda)$ is a suitable weak solution on
$\{x \mid \lambda x \in \Omega\} \times (\lambda^{-2} t_1, \lambda^{-2} t_2)$. -/
theorem IsSuitableWeakSolutionOn.rescale {Ω : Set Vec3} {t₁ t₂ lam : ℝ} (hlam : 0 < lam)
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (h : IsSuitableWeakSolutionOn Ω t₁ t₂ u π) :
    IsSuitableWeakSolutionOn ((fun x ↦ lam • x) ⁻¹' Ω) ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂)
      (rescaleVel lam u) (rescalePress lam π) := by
  obtain ⟨hΩ, ht₁₂, hu_m, hπ_m, hπ_int, hu_loc, hu_cont, hdiv, E₀, G, hE₀, hslice, hG_m, hG_int,
    hmom, hlocE⟩ := isSuitableWeakSolutionOn_iff.mp h
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  let Ω' : Set Vec3 := (fun x ↦ lam • x) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.const_smul lam)
  let e_st := parabolicPointScaleMeasurableEquiv hlam
  have he_st_fn : (e_st : Spacetime3 → Spacetime3) = parabolicPointScale lam :=
    funext (parabolicPointScaleMeasurableEquiv_apply hlam)
  have hmap_est : Measure.map e_st volume = ENNReal.ofReal ((lam ^ 5)⁻¹) • volume := by
    rw [he_st_fn]; exact map_parabolicPointScale_volume hlam
  have hpre_Q' : e_st ⁻¹' (Ω ×ˢ Ioo t₁ t₂) = Ω' ×ˢ Ioo ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂) := by
    rw [he_st_fn]; exact preimage_parabolicPointScale_prod_Ioo hlam
  have hqm_Q := quasiMeasurePreserving_restrict_preimage e_st
    hmap_est (hΩ.measurableSet.prod measurableSet_Ioo) hpre_Q'
  let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
  let et : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (lam ^ 2) hlam2.ne').toMeasurableEquiv
  have hqm_Ioo := quasiMeasurePreserving_restrict_preimage et (map_mul_real_volume hlam2)
    measurableSet_Ioo (preimage_mul_pos_Ioo hlam2 t₁ t₂)
  refine isSuitableWeakSolutionOn_iff.mpr
    ⟨hΩ', mul_lt_mul_of_pos_left ht₁₂ (inv_pos.mpr hlam2),
      (hu_m.comp_quasiMeasurePreserving hqm_Q).const_smul lam,
      (hπ_m.comp_quasiMeasurePreserving hqm_Q).const_mul (lam ^ 2), ?_,
      fun t ht ↦ (locallyIntegrableOn_comp_smul hΩ hlam (hu_loc (lam ^ 2 * t)
        ⟨(inv_mul_lt_iff₀ hlam2).mp ht.1, (le_inv_mul_iff₀ hlam2).mp ht.2⟩)).smul lam,
      ?_, ?_, lam⁻¹ * E₀, rescaleVelGrad lam G, by positivity, ?_,
      (hG_m.comp_quasiMeasurePreserving hqm_Q).const_smul (lam ^ 2), ?_,
      isDistributionalMomentumOn_rescale hΩ hlam hmom, localEnergy_rescale hΩ hlam hlocE⟩
  · have hc := (integrable_of_quasiMeasurePreserving_smul e_st ENNReal.ofReal_ne_top hmap_est
      (hΩ.measurableSet.prod measurableSet_Ioo) hpre_Q' hπ_int).const_mul (lam ^ 3)
    refine hc.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_def]
    rw [he_st_fn, rescalePress_apply, abs_mul, abs_of_pos hlam2,
      Real.mul_rpow hlam2.le (abs_nonneg _), ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le,
      show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  · intro ψ hψ hψ_cs hψ_sub
    obtain ⟨hψ'_cd, hψ'_cs, hψ'_sub⟩ := testFun_invSmul hlam hψ hψ_cs hψ_sub
    have hmaps : MapsTo (fun t : ℝ ↦ lam ^ 2 * t)
        (Ioc ((lam ^ 2)⁻¹ * t₁) ((lam ^ 2)⁻¹ * t₂)) (Ioc t₁ t₂) :=
      fun t ht ↦ ⟨(inv_mul_lt_iff₀ hlam2).mp ht.1, (le_inv_mul_iff₀ hlam2).mp ht.2⟩
    refine (((hu_cont _ hψ'_cd hψ'_cs hψ'_sub).comp
      (continuous_const.mul continuous_id).continuousOn hmaps).const_smul
      (lam * (lam ^ 3)⁻¹)).congr fun t _ ↦ ?_
    refine (setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦
      show ⟪rescaleVel lam u (x, t), ψ x⟫ =
          lam * ⟪u (lam • x, lam ^ 2 * t), ψ (lam⁻¹ • (lam • x))⟫ by
        simp only [rescaleVel_apply, parabolicPointScale_def, inv_smul_smul₀ hlam.ne',
          inner_smul_left, RCLike.conj_to_real]).trans ?_
    dsimp only [Function.comp_def, Pi.smul_apply, Pi.mul_apply, id_eq, smul_eq_mul]
    rw [integral_const_mul, setIntegral_smul_vec3 hlam Ω
      fun y ↦ ⟪u (y, lam ^ 2 * t), ψ (lam⁻¹ • y)⟫, smul_eq_mul, mul_assoc]
  · refine (hqm_Ioo.ae hdiv).mono fun t hd ↦ ?_
    obtain ⟨hd_loc, hd_eq⟩ := isDistributionalDivFreeOn_iff.mp hd
    refine isDistributionalDivFreeOn_iff.mpr
      ⟨(locallyIntegrableOn_comp_smul hΩ hlam hd_loc).smul lam, fun φ hφ hφ_cs hφ_sub ↦ ?_⟩
    obtain ⟨hφ'_cd, hφ'_cs, hφ'_sub⟩ := testFun_invSmul hlam hφ hφ_cs hφ_sub
    have hcov := setIntegral_smul_vec3 hlam Ω
      fun y ↦ ⟪u (y, lam ^ 2 * t), ∇ (fun y ↦ φ (lam⁻¹ • y)) y⟫
    rw [show ∫ y in Ω, ⟪u (y, lam ^ 2 * t), ∇ (fun y ↦ φ (lam⁻¹ • y)) y⟫ = 0 from
      hd_eq _ hφ'_cd hφ'_cs hφ'_sub, smul_zero] at hcov
    rw [setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦ show ⟪rescaleVel lam u (x, t), ∇ φ x⟫ =
        lam ^ 2 * ⟪u (lam • x, lam ^ 2 * t), ∇ (fun y ↦ φ (lam⁻¹ • y)) (lam • x)⟫ by
          have hg : ∇ (fun y ↦ φ (lam⁻¹ • y)) (lam • x) = lam⁻¹ • ∇ φ x := by
            simpa [inv_smul_smul₀ hlam.ne'] using
              gradient_comp_smul lam⁻¹ (hφ.of_le (by simp)) (lam • x)
          simp only [rescaleVel_apply, parabolicPointScale_def, hg, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real]; field_simp [hlam.ne'],
      integral_const_mul, hcov, mul_zero]
  · refine (hqm_Ioo.ae hslice).mono fun t ⟨hlp, hle, hw⟩ ↦
      ⟨(memLp_of_quasiMeasurePreserving_smul ex ENNReal.ofReal_ne_top (map_smul_vec3_volume hlam)
        hΩ.measurableSet (rfl : ex ⁻¹' Ω = Ω') hlp).const_smul lam, ?_, ?_⟩
    · have hle' : (∫ y in Ω, ‖u (y, lam ^ 2 * t)‖ ^ 2) ≤ E₀ := hle
      rw [setIntegral_congr_fun hΩ'.measurableSet fun x _ ↦
          show ‖rescaleVel lam u (x, t)‖ ^ 2 = lam ^ 2 * ‖u (lam • x, lam ^ 2 * t)‖ ^ 2 by
            simp only [rescaleVel_apply, parabolicPointScale_def, norm_smul,
              Real.norm_of_nonneg hlam.le, mul_pow],
        integral_const_mul, setIntegral_smul_vec3 hlam Ω fun y ↦ ‖u (y, lam ^ 2 * t)‖ ^ 2,
        smul_eq_mul, show lam ^ 2 * ((lam ^ 3)⁻¹ * ∫ y in Ω, ‖u (y, lam ^ 2 * t)‖ ^ 2) =
          lam⁻¹ * ∫ y in Ω, ‖u (y, lam ^ 2 * t)‖ ^ 2 by field_simp [hlam.ne']]
      exact mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hlam.le)
    · have hp : (fun x ↦ lam⁻¹ • x) ⁻¹' Ω' = Ω := by ext y; simp [Ω', smul_inv_smul₀ hlam.ne']
      exact hasWeakVelGradOn_comp_scale hΩ' hlam (by rwa [hp])
  · exact ((integrable_of_quasiMeasurePreserving_smul e_st ENNReal.ofReal_ne_top hmap_est
      (hΩ.measurableSet.prod measurableSet_Ioo) hpre_Q' hG_int).const_mul (lam ^ 4)).congr
      (Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_def]; rw [he_st_fn]
        simp only [velGradNormSq_apply, rescaleVelGrad_apply, mul_pow, ← Finset.mul_sum]
        congr 1; ring)

/-! ### Regular point translation and positive parabolic dilation equivalences -/

private lemma preimage_translateSpacetime_closedTopParabolicCyl (z₀ w₀ : Spacetime3) (δ : ℝ) :
    translateSpacetime z₀ ⁻¹' closedTopParabolicCyl (translateSpacetime z₀ w₀) δ =
      closedTopParabolicCyl w₀ δ := by
  ext z; simp only [mem_preimage, mem_closedTopParabolicCyl_iff, fst_translateSpacetime,
    snd_translateSpacetime, dist_add_right]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma preimage_parabolicPointScale_closedTopParabolicCyl {lam : ℝ} (hlam : 0 < lam)
    (z₀ : Spacetime3) (δ : ℝ) :
    parabolicPointScale lam ⁻¹' closedTopParabolicCyl (parabolicPointScale lam z₀) (lam * δ) =
      closedTopParabolicCyl z₀ δ := by
  ext z; have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  simp only [mem_preimage, mem_closedTopParabolicCyl_iff, fst_parabolicPointScale,
    snd_parabolicPointScale, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨lt_of_mul_lt_mul_left h1 hlam.le, by nlinarith,
      le_of_mul_le_mul_left h3 hlam2⟩, fun ⟨h1, h2, h3⟩ ↦
    ⟨mul_lt_mul_of_pos_left h1 hlam, by nlinarith, mul_le_mul_of_nonneg_left h3 hlam2.le⟩⟩

private lemma isRegularPointAt_translate_of {u : Spacetime3 → Vec3} {z₀ w₀ : Spacetime3}
    (h : IsRegularPointAt u (translateSpacetime z₀ w₀)) :
    IsRegularPointAt (fun z ↦ u (translateSpacetime z₀ z)) w₀ := by
  obtain ⟨δ, U, hδ, hU_cont, hU_cd, hU_der, hu_ae, hslice_ae⟩ := isRegularPointAt_iff.mp h
  let U' : Spacetime3 → Vec3 := fun z ↦ U (translateSpacetime z₀ z)
  have hcont_tr : Continuous (translateSpacetime z₀) :=
    (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
  have hmaps_Q : MapsTo (translateSpacetime z₀) (closedTopParabolicCyl w₀ δ)
      (closedTopParabolicCyl (translateSpacetime z₀ w₀) δ) := fun _ hz ↦
    mem_preimage.mp ((preimage_translateSpacetime_closedTopParabolicCyl z₀ w₀ δ).symm ▸ hz)
  refine isRegularPointAt_iff.mpr ⟨δ, U', hδ, hU_cont.comp hcont_tr.continuousOn hmaps_Q,
    fun t ht ↦ (hU_cd (t + z₀.2) ⟨by simp only [snd_translateSpacetime]; linarith [ht.1],
      by simp only [snd_translateSpacetime]; linarith [ht.2]⟩).comp
      (contDiff_id.add contDiff_const).contDiffOn (fun x hx ↦ by
        simpa only [mem_euclidBall_iff, fst_translateSpacetime, dist_add_right] using hx),
    ?_, (measurePreserving_restrict_preimage (Homeomorph.addRight z₀).toMeasurableEquiv
      (map_addRight_spacetime_volume z₀) (measurableSet_closedTopParabolicCyl _ _)
      (preimage_translateSpacetime_closedTopParabolicCyl z₀ w₀ δ)).quasiMeasurePreserving.ae hu_ae,
    fun t ht ↦ (measurePreserving_restrict_preimage (Homeomorph.addRight z₀.1).toMeasurableEquiv
      (map_add_right_eq_self volume z₀.1) (isOpen_euclidBall _ _).measurableSet
      (by ext x; simp [euclidBall_def, fst_translateSpacetime])).quasiMeasurePreserving.ae
      (hslice_ae (t + z₀.2) ⟨by simp only [snd_translateSpacetime]; linarith [ht.1],
        by simp only [snd_translateSpacetime]; linarith [ht.2]⟩)⟩
  intro k; obtain ⟨hk_cont, B, hB⟩ := hU_der k
  have hder_eq : ∀ z : Spacetime3, iteratedFDeriv ℝ k (fun x ↦ U' (x, z.2)) z.1 =
      iteratedFDeriv ℝ k (fun y ↦ U (y, (translateSpacetime z₀ z).2))
        (translateSpacetime z₀ z).1 := fun z ↦ by
    simpa only [U', translateSpacetime_def] using
      iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun y ↦ U (y, z.2 + z₀.2)) k z₀.1 z.1
  exact ⟨(hk_cont.comp hcont_tr.continuousOn hmaps_Q).congr fun z _ ↦ hder_eq z,
    B, fun z hz ↦ by rw [hder_eq]; exact hB _ (hmaps_Q hz)⟩

/-- Space-time translation invariance of `IsRegularPointAt`: $w_0$ is a regular point of
$u \circ \tau_{z_0}$ if and only if $\tau_{z_0}(w_0)$ is a regular point of $u$. -/
theorem isRegularPointAt_translate_iff (u : Spacetime3 → Vec3) (z₀ w₀ : Spacetime3) :
    IsRegularPointAt (fun z ↦ u (translateSpacetime z₀ z)) w₀ ↔
      IsRegularPointAt u (translateSpacetime z₀ w₀) := by
  refine ⟨fun h ↦ ?_, isRegularPointAt_translate_of⟩
  have htr := isRegularPointAt_translate_of (u := fun z ↦ u (translateSpacetime z₀ z))
    (z₀ := -z₀) (w₀ := translateSpacetime z₀ w₀) (by simpa using h)
  rwa [show (fun z ↦ u (translateSpacetime z₀ (translateSpacetime (-z₀) z))) = u by ext z; simp]
    at htr

private lemma iteratedFDeriv_const_smul_comp_smul {lam : ℝ} (hlam : 0 < lam)
    {f : Vec3 → Vec3} {x : Vec3} {k : ℕ} (hf : ContDiffAt ℝ k f (lam • x)) :
    iteratedFDeriv ℝ k (fun y ↦ lam • f (lam • y)) x =
      lam ^ (k + 1) • iteratedFDeriv ℝ k f (lam • x) := by
  let l : Vec3 ≃L[ℝ] Vec3 := ContinuousLinearEquiv.smulLeft (Units.mk0 lam hlam.ne')
  have hright : iteratedFDeriv ℝ k (f ∘ l) x = lam ^ k • iteratedFDeriv ℝ k f (lam • x) := by
    have hr := l.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (l x)) k
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hr
    refine ContinuousMultilinearMap.ext fun v ↦ ?_
    rw [hr, ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
    change iteratedFDeriv ℝ k f (lam • x) (fun i ↦ lam • v i) =
      lam ^ k • iteratedFDeriv ℝ k f (lam • x) v
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ k f (lam • x)).map_smul_univ (fun _ : Fin k ↦ lam) v
  exact (iteratedFDeriv_const_smul_apply (a := lam)
    (hf.comp x (contDiff_id.const_smul lam).contDiffAt)).trans
    (by rw [show f ∘ HSMul.hSMul lam = f ∘ l from rfl, hright, smul_smul, ← pow_succ'])

private lemma isRegularPointAt_rescaleVel_of {lam : ℝ} (hlam : 0 < lam)
    {u : Spacetime3 → Vec3} {z₀ : Spacetime3}
    (h : IsRegularPointAt u (parabolicPointScale lam z₀)) :
    IsRegularPointAt (rescaleVel lam u) z₀ := by
  obtain ⟨δ, U, hδ, hU_cont, hU_cd, hU_der, hu_ae, hslice_ae⟩ := isRegularPointAt_iff.mp h
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  let δ' : ℝ := lam⁻¹ * δ
  have hlamδ' : lam * δ' = δ := mul_inv_cancel_left₀ hlam.ne' δ
  have hpre_Q : parabolicPointScale lam ⁻¹' closedTopParabolicCyl (parabolicPointScale lam z₀) δ =
      closedTopParabolicCyl z₀ δ' := by
    simpa only [hlamδ'] using preimage_parabolicPointScale_closedTopParabolicCyl hlam z₀ δ'
  have hpre_B : (fun x : Vec3 ↦ lam • x) ⁻¹' euclidBall (parabolicPointScale lam z₀).1 δ =
      euclidBall z₀.1 δ' := by
    ext x; simp only [mem_preimage, mem_euclidBall_iff, fst_parabolicPointScale, dist_eq_norm,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, δ']
    exact ⟨fun h1 ↦ (lt_inv_mul_iff₀ hlam).mpr h1, fun h1 ↦ (lt_inv_mul_iff₀ hlam).mp h1⟩
  have hcont_sc : Continuous (parabolicPointScale lam) :=
    (continuous_fst.const_smul lam).prodMk (continuous_snd.const_mul (lam ^ 2))
  have hmaps_Q : MapsTo (parabolicPointScale lam) (closedTopParabolicCyl z₀ δ')
      (closedTopParabolicCyl (parabolicPointScale lam z₀) δ) := fun _ hz ↦
    mem_preimage.mp (hpre_Q.symm ▸ hz)
  have hmaps_t : ∀ t ∈ Ioc (z₀.2 - δ' ^ 2) z₀.2,
      lam ^ 2 * t ∈ Ioc ((parabolicPointScale lam z₀).2 - δ ^ 2) (parabolicPointScale lam z₀).2 :=
    fun t ht ↦ by
      have hsq : lam ^ 2 * δ' ^ 2 = δ ^ 2 := by rw [← mul_pow, hlamδ']
      refine ⟨?_, mul_le_mul_of_nonneg_left ht.2 hlam2.le⟩
      simp only [snd_parabolicPointScale]; nlinarith [mul_lt_mul_of_pos_left ht.1 hlam2]
  refine isRegularPointAt_iff.mpr ⟨δ', rescaleVel lam U, by positivity,
    (hU_cont.comp hcont_sc.continuousOn hmaps_Q).const_smul lam,
    fun t ht ↦ ((hU_cd (lam ^ 2 * t) (hmaps_t t ht)).comp (contDiff_id.const_smul lam).contDiffOn
      fun _ hx ↦ mem_preimage.mp (hpre_B.symm ▸ hx)).const_smul lam, ?_, ?_, ?_⟩
  · intro k; obtain ⟨hk_cont, B, hB⟩ := hU_der k
    have hder_eq : ∀ z ∈ closedTopParabolicCyl z₀ δ',
        iteratedFDeriv ℝ k (fun x ↦ rescaleVel lam U (x, z.2)) z.1 =
          lam ^ (k + 1) • iteratedFDeriv ℝ k (fun y ↦ U (y, (parabolicPointScale lam z).2))
            (parabolicPointScale lam z).1 := fun z hz ↦ by
      have hz' := hmaps_Q hz; rw [mem_closedTopParabolicCyl_iff] at hz'
      have hcd_at : ContDiffAt ℝ k (fun y ↦ U (y, (parabolicPointScale lam z).2)) (lam • z.1) :=
        ((hU_cd _ ⟨hz'.2.1, hz'.2.2⟩).contDiffAt
          ((isOpen_euclidBall _ _).mem_nhds hz'.1)).of_le (by simp)
      simpa only [rescaleVel_apply, parabolicPointScale_def] using
        iteratedFDeriv_const_smul_comp_smul hlam hcd_at
    refine ⟨((hk_cont.comp hcont_sc.continuousOn hmaps_Q).const_smul (lam ^ (k + 1))).congr
      hder_eq, lam ^ (k + 1) * max B 0, fun z hz ↦ ?_⟩
    rw [hder_eq z hz, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hB _ (hmaps_Q hz)).trans (le_max_left B 0)) (by positivity)
  · let e_st := parabolicPointScaleMeasurableEquiv hlam
    have he_st_fn : (e_st : Spacetime3 → Spacetime3) = parabolicPointScale lam :=
      funext (parabolicPointScaleMeasurableEquiv_apply hlam)
    exact ((quasiMeasurePreserving_restrict_preimage e_st
      (by rw [he_st_fn]; exact map_parabolicPointScale_volume hlam)
      (measurableSet_closedTopParabolicCyl _ _) (by rw [he_st_fn]; exact hpre_Q)).ae hu_ae).mono
      fun z hz ↦ by simp only [rescaleVel_apply, ← he_st_fn]; exact congr_arg (lam • ·) hz
  · intro t ht
    let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
    exact ((quasiMeasurePreserving_restrict_preimage ex (map_smul_vec3_volume hlam)
        (isOpen_euclidBall _ _).measurableSet hpre_B).ae
      (hslice_ae (lam ^ 2 * t) (hmaps_t t ht))).mono fun x hx ↦ by
        simp only [rescaleVel_apply, parabolicPointScale_def]; exact congr_arg (lam • ·) hx

/-- Positive parabolic dilation invariance of `IsRegularPointAt` ($\lambda > 0$):
$z_0$ is regular for $u_\lambda$ if and only if $S_\lambda(z_0)$ is regular for $u$. -/
theorem isRegularPointAt_rescaleVel_iff {lam : ℝ} (hlam : 0 < lam)
    (u : Spacetime3 → Vec3) (z₀ : Spacetime3) :
    IsRegularPointAt (rescaleVel lam u) z₀ ↔
      IsRegularPointAt u (parabolicPointScale lam z₀) := by
  refine ⟨fun h ↦ ?_, isRegularPointAt_rescaleVel_of hlam⟩
  have hrev := isRegularPointAt_rescaleVel_of (inv_pos.mpr hlam)
    (u := rescaleVel lam u) (z₀ := parabolicPointScale lam z₀) (by simpa [hlam.ne'] using h)
  rwa [rescaleVel_rescaleVel, mul_inv_cancel₀ hlam.ne', rescaleVel_one] at hrev

end IncompressibleNavierStokes
end
