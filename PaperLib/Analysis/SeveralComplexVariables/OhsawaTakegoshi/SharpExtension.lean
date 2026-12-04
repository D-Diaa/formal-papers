module

public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.SubdomainExtension

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Sharp Ohsawa–Takegoshi–Błocki `L²` Extension on Finite-Dimensional Inner Product Spaces

This module transfers the sharp-constant $\pi$ Ohsawa–Takegoshi–Błocki $L^2$ extension theorem
on unit-slice pseudoconvex domains in `Fin (n + 1) → ℂ`
(`PaperLib.SeveralComplexVariables.exists_l2_extension_fin_unit`) to arbitrary finite-dimensional
complex inner product spaces `E` equipped with any additive Haar measure `μ` and arbitrary slice
radius `R > 0`.

## Main results

* `PaperLib.SeveralComplexVariables.ohsawa_takegoshi_l2_extension_proof`: sharp-constant
  $\pi R^2$ Ohsawa–Takegoshi–Błocki $L^2$ extension theorem on `ℂ × E` with product measure
  `volume.prod μ`.

## References

* T. Ohsawa and K. Takegoshi, *On the extension of $L^2$ holomorphic functions*, Math. Z. **195**
  (1987), 197–204.
* Z. Błocki, *Suita conjecture and the Ohsawa–Takegoshi extension theorem*, Invent. Math. **193**
  (2013), 149–158.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ENNReal NNReal

namespace PaperLib.SeveralComplexVariables

private lemma prod_smul_right_of_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν] {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    μ.prod (a • ν) = a • μ.prod ν := by
  have : SigmaFinite (a • ν) :=
    ⟨⟨⟨spanningSets ν, fun _ ↦ trivial, fun n ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ha.lt_top (measure_spanningSets_lt_top ν n),
      iUnion_spanningSets ν⟩⟩⟩
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.prod_prod,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Ohsawa–Takegoshi–Błocki $L^2$ Extension Theorem** on a finite-dimensional complex inner
product space `E` with additive Haar measure `μ` and slice radius `R > 0`. -/
theorem ohsawa_takegoshi_l2_extension_proof {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set (ℂ × E)} (hΩ : Complex.IsPseudoconvex Ω) {R : ℝ} (hR : 0 < R)
    (hΩ_slice : ∀ z ∈ Ω, ‖z.1‖ < R)
    {φ : ℂ × E → ℝ} (hφ_cont : ContinuousOn φ Ω)
    (hφ_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Ω)
    {f : E → ℂ} (hf_holo : DifferentiableOn ℂ f {z' : E | ((0 : ℂ), z') ∈ Ω})
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (0, z')))
      {z' : E | ((0 : ℂ), z') ∈ Ω} μ) :
    ∃ F : ℂ × E → ℂ,
      DifferentiableOn ℂ F Ω ∧
      (∀ z' : E, ((0 : ℂ), z') ∈ Ω → F (0, z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω (volume.prod μ) ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂(volume.prod μ) ≤
        Real.pi * R ^ 2 *
          ∫ z' in {z' : E | ((0 : ℂ), z') ∈ Ω}, ‖f z'‖ ^ 2 * Real.exp (-φ (0, z')) ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let n : ℕ := Module.finrank ℂ E
  let b : OrthonormalBasis (Fin n) ℂ E := stdOrthonormalBasis ℂ E
  let Φ_E : (Fin n → ℂ) ≃L[ℂ] E :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.trans b.repr.symm.toContinuousLinearEquiv
  let e_split : (Fin (n + 1) → ℂ) ≃L[ℂ] ℂ × (Fin n → ℂ) :=
    { toFun := fun z ↦ (z 0, Fin.tail z)
      invFun := fun p ↦ Fin.cons (α := fun _ ↦ ℂ) p.1 p.2
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      left_inv := fun z ↦ by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨w, z'⟩ ↦ by
        ext
        · rfl
        · rfl
      continuous_toFun :=
        (continuous_apply (0 : Fin (n + 1))).prodMk
          (continuous_pi fun j ↦ continuous_apply j.succ)
      continuous_invFun := continuous_pi fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd }
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let scale_R : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun w ↦ (R : ℂ) * w
      invFun := fun w ↦ (R : ℂ)⁻¹ * w
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun w ↦ by field_simp [hR_ne]
      right_inv := fun w ↦ by field_simp [hR_ne]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let Ψ : (Fin (n + 1) → ℂ) ≃L[ℂ] ℂ × E := e_split.trans (scale_R.prodCongr Φ_E)
  have hΨ_apply (z : Fin (n + 1) → ℂ) : Ψ z = ((R : ℂ) * z 0, Φ_E (Fin.tail z)) := rfl
  have hΨ_cons0 (z' : Fin n → ℂ) : Ψ (Fin.cons (0 : ℂ) z') = ((0 : ℂ), Φ_E z') := by
    rw [hΨ_apply]
    simp only [Fin.cons_zero, mul_zero, Fin.tail_cons]
  -- Haar measure transfer via `Φ_E.symm` and `Ψ.symm`.
  let μ_fin : Measure (Fin n → ℂ) := μ.map Φ_E.symm
  have hμ_fin_haar : μ_fin.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map μ Φ_E.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom
      Φ_E.symm.continuous Φ_E.symm.surjective
      (by
        rw [← Φ_E.symm.toHomeomorph.comap_cocompact]
        exact Filter.tendsto_comap)
  let c : ℝ≥0 := μ_fin.addHaarScalarFactor (volume : Measure (Fin n → ℂ))
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ_fin volume
  have hc_pos_real : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc_pos
  have hc_ne_zero : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hc_ne_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hμ_fin_eq : μ_fin = (c : ℝ≥0∞) • (volume : Measure (Fin n → ℂ)) :=
    Measure.isAddLeftInvariant_eq_smul μ_fin (volume : Measure (Fin n → ℂ))
  have hscale_map : (volume : Measure ℂ).map scale_R.symm =
      ENNReal.ofReal (R ^ 2) • (volume : Measure ℂ) := by
    ext s hs
    rw [Measure.map_apply scale_R.symm.continuous.measurable hs,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hpre : (scale_R.symm : ℂ → ℂ) ⁻¹' s = (fun w : ℂ ↦ R⁻¹ • w) ⁻¹' s := by
      ext w
      change (R : ℂ)⁻¹ * w ∈ s ↔ R⁻¹ • w ∈ s
      simp [Complex.real_smul, Complex.ofReal_inv]
    rw [hpre, Measure.addHaar_preimage_smul volume (inv_ne_zero hR.ne') s,
      Complex.finrank_real_complex]
    congr 1
    rw [inv_pow, inv_inv, abs_of_nonneg (sq_nonneg R)]
  have hΨ_map : (volume.prod μ).map Ψ.symm =
      (ENNReal.ofReal (R ^ 2) * (c : ℝ≥0∞)) • (volume : Measure (Fin (n + 1) → ℂ)) := by
    have hfun : (Ψ.symm : ℂ × E → Fin (n + 1) → ℂ) =
        (e_split.symm : ℂ × (Fin n → ℂ) → Fin (n + 1) → ℂ) ∘
          Prod.map (scale_R.symm : ℂ → ℂ) (Φ_E.symm : E → Fin n → ℂ) := by
      ext ⟨w, x⟩ i; rfl
    rw [hfun, ← Measure.map_map e_split.symm.continuous.measurable
      (scale_R.symm.continuous.measurable.prodMap Φ_E.symm.continuous.measurable),
      ← Measure.map_prod_map volume μ scale_R.symm.continuous.measurable
        Φ_E.symm.continuous.measurable,
      hscale_map, show μ.map Φ_E.symm = (c : ℝ≥0∞) • volume from hμ_fin_eq,
      Measure.prod_smul_left, prod_smul_right_of_ne_top _ _ hc_ne_top, ← mul_smul,
      Measure.map_smul _ e_split.symm.continuous.measurable.aemeasurable]
    congr 1
    let e_me := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
    have hmp_e := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ ℂ) 0).symm
    have he_eq : (e_split.symm : ℂ × (Fin n → ℂ) → Fin (n + 1) → ℂ) = e_me.symm := by
      ext ⟨w, z'⟩ i
      change Fin.cons (α := fun _ ↦ ℂ) w z' i = e_me.symm (w, z') i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e_me]
    rw [he_eq]
    exact hmp_e.map_eq
  have hmp_Φ : MeasurePreserving Φ_E.symm μ ((c : ℝ≥0∞) • (volume : Measure (Fin n → ℂ))) :=
    ⟨Φ_E.symm.continuous.measurable, hμ_fin_eq⟩
  have hmp_Ψ : MeasurePreserving Ψ.symm (volume.prod μ)
      ((ENNReal.ofReal (R ^ 2) * (c : ℝ≥0∞)) • (volume : Measure (Fin (n + 1) → ℂ))) :=
    ⟨Ψ.symm.continuous.measurable, hΨ_map⟩
  -- Pull back domain, weight, and slice function to `Fin (n + 1) → ℂ`.
  let Ω₁ : Set (Fin (n + 1) → ℂ) := Ψ ⁻¹' Ω
  let Ω' : Set E := {z' : E | ((0 : ℂ), z') ∈ Ω}
  let Ω₁' : Set (Fin n → ℂ) := {z' : Fin n → ℂ | Fin.cons (0 : ℂ) z' ∈ Ω₁}
  have hΩ₁'_eq : Ω₁' = Φ_E ⁻¹' Ω' := by
    ext z'
    simp only [Ω₁', Ω₁, Ω', Set.mem_ofPred_eq, Set.mem_preimage, hΨ_cons0]
  have hpre_Ω₁ : Ψ.symm ⁻¹' Ω₁ = Ω := by
    ext y; simp [Ω₁]
  have hpre_Ω₁' : Φ_E.symm ⁻¹' Ω₁' = Ω' := by
    ext x; simp [hΩ₁'_eq]
  obtain ⟨hΩ_open, ψ_exh, hψ_cont, hψ_psh, hψ_cpt⟩ := hΩ
  have hΩ₁_psc : Complex.IsPseudoconvex Ω₁ := by
    refine ⟨hΩ_open.preimage Ψ.continuous, ψ_exh ∘ Ψ,
      hψ_cont.comp Ψ.continuous.continuousOn fun _ hz ↦ hz,
      hψ_psh.comp_continuousLinearMap Ψ.toContinuousLinearMap, fun r ↦ ?_⟩
    have himg : {z ∈ Ω₁ | (ψ_exh ∘ Ψ) z ≤ r} = Ψ.symm '' {y ∈ Ω | ψ_exh y ≤ r} := by
      ext z
      simp only [Ω₁, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Set.mem_image]
      refine ⟨fun h ↦ ⟨Ψ z, h, Ψ.symm_apply_apply z⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      simpa using hy
    rw [himg]
    exact (hψ_cpt r).image Ψ.symm.continuous
  have hΩ₁_slice : ∀ z ∈ Ω₁, ‖z 0‖ < 1 := fun z hz ↦ by
    have hlt := hΩ_slice (Ψ z) hz
    rw [hΨ_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at hlt
    nlinarith
  let φ₁ : (Fin (n + 1) → ℂ) → ℝ := φ ∘ Ψ
  have hφ₁_cont : ContinuousOn φ₁ Ω₁ := hφ_cont.comp Ψ.continuous.continuousOn fun _ hz ↦ hz
  have hφ₁_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (φ₁ z : EReal)) Ω₁ :=
    hφ_psh.comp_continuousLinearMap Ψ.toContinuousLinearMap
  let f₁ : (Fin n → ℂ) → ℂ := f ∘ Φ_E
  have hf₁_holo : DifferentiableOn ℂ f₁ Ω₁' :=
    hf_holo.comp Φ_E.differentiable.differentiableOn fun _ hz' ↦ by rwa [hΩ₁'_eq] at hz'
  have hf₁_int :
      IntegrableOn (fun z' ↦ ‖f₁ z'‖ ^ 2 * Real.exp (-φ₁ (Fin.cons 0 z'))) Ω₁' volume := by
    have h1 : IntegrableOn (fun z' ↦ ‖f₁ z'‖ ^ 2 * Real.exp (-φ₁ (Fin.cons 0 z')))
        Ω₁' ((c : ℝ≥0∞) • volume) := by
      rw [← hmp_Φ.integrableOn_comp_preimage Φ_E.symm.toHomeomorph.measurableEmbedding, hpre_Ω₁']
      exact hf_int.congr_fun (fun x _ ↦ by
        simp [Function.comp_apply, f₁, φ₁, hΨ_cons0])
        (hΩ_open.preimage (continuous_const.prodMk continuous_id)).measurableSet
    rw [IntegrableOn, Measure.restrict_smul] at h1
    exact (integrable_smul_measure hc_ne_zero hc_ne_top).mp h1
  -- Apply the unit-slice theorem on `Fin (n + 1) → ℂ`.
  obtain ⟨F₁, hF₁_holo, hF₁_slice, hF₁_int, hF₁_le⟩ :=
    exists_l2_extension_fin_unit hΩ₁_psc hΩ₁_slice hφ₁_cont hφ₁_psh hf₁_holo hf₁_int
  -- Push forward the holomorphic extension `F := F₁ ∘ Ψ.symm`.
  let F : ℂ × E → ℂ := F₁ ∘ Ψ.symm
  have hF_holo : DifferentiableOn ℂ F Ω :=
    hF₁_holo.comp Ψ.symm.differentiable.differentiableOn fun y hy ↦ by
      change Ψ (Ψ.symm y) ∈ Ω; simpa using hy
  have hF_slice : ∀ z' : E, ((0 : ℂ), z') ∈ Ω → F (0, z') = f z' := fun z' hz' ↦ by
    have hz₁ : Fin.cons (0 : ℂ) (Φ_E.symm z') ∈ Ω₁ := by
      change Ψ (Fin.cons 0 (Φ_E.symm z')) ∈ Ω
      simpa [hΨ_cons0] using hz'
    have hsymm0 : Ψ.symm ((0 : ℂ), z') = Fin.cons (0 : ℂ) (Φ_E.symm z') :=
      Ψ.injective (by simp [hΨ_cons0])
    dsimp only [F, Function.comp_apply]
    rw [hsymm0, hF₁_slice (Φ_E.symm z') hz₁]
    simp [f₁]
  have hRc_ne_top : ENNReal.ofReal (R ^ 2) * (c : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc_ne_top
  have hF_int : IntegrableOn (fun y ↦ ‖F y‖ ^ 2 * Real.exp (-φ y)) Ω (volume.prod μ) := by
    have hsm : IntegrableOn (fun z ↦ ‖F₁ z‖ ^ 2 * Real.exp (-φ₁ z))
        Ω₁ ((ENNReal.ofReal (R ^ 2) * (c : ℝ≥0∞)) • volume) := by
      rw [IntegrableOn, Measure.restrict_smul]
      exact hF₁_int.smul_measure hRc_ne_top
    have hcomp := (hmp_Ψ.integrableOn_comp_preimage Ψ.symm.toHomeomorph.measurableEmbedding).mpr hsm
    rw [hpre_Ω₁] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by simp [Function.comp_apply, F, φ₁]) hΩ_open.measurableSet
  have hF_le : ∫ y in Ω, ‖F y‖ ^ 2 * Real.exp (-φ y) ∂(volume.prod μ) ≤
      Real.pi * R ^ 2 * ∫ z' in Ω', ‖f z'‖ ^ 2 * Real.exp (-φ (0, z')) ∂μ := by
    have hlhs : ∫ y in Ω, ‖F y‖ ^ 2 * Real.exp (-φ y) ∂(volume.prod μ) =
        (R ^ 2 * (c : ℝ)) * ∫ z in Ω₁, ‖F₁ z‖ ^ 2 * Real.exp (-φ₁ z) ∂volume := by
      have heq := hmp_Ψ.setIntegral_preimage_emb Ψ.symm.toHomeomorph.measurableEmbedding
        (fun z ↦ ‖F₁ z‖ ^ 2 * Real.exp (-φ₁ z)) Ω₁
      rw [hpre_Ω₁, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg R), ENNReal.coe_toReal] at heq
      rw [← heq]
      exact setIntegral_congr_fun hΩ_open.measurableSet fun y _ ↦ by simp [F, φ₁]
    have hrhs : ∫ z' in Ω', ‖f z'‖ ^ 2 * Real.exp (-φ (0, z')) ∂μ =
        (c : ℝ) * ∫ z' in Ω₁', ‖f₁ z'‖ ^ 2 * Real.exp (-φ₁ (Fin.cons 0 z')) ∂volume := by
      have heq := hmp_Φ.setIntegral_preimage_emb Φ_E.symm.toHomeomorph.measurableEmbedding
        (fun z' ↦ ‖f₁ z'‖ ^ 2 * Real.exp (-φ₁ (Fin.cons 0 z'))) Ω₁'
      rw [hpre_Ω₁', Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
        ENNReal.coe_toReal] at heq
      rw [← heq]
      exact setIntegral_congr_fun
        (hΩ_open.preimage (continuous_const.prodMk continuous_id)).measurableSet fun x _ ↦ by
        simp [f₁, φ₁, hΨ_cons0]
    rw [hlhs, hrhs]
    have hmul := mul_le_mul_of_nonneg_left hF₁_le (mul_nonneg (sq_nonneg R) hc_pos_real.le)
    linarith
  exact ⟨F, hF_holo, hF_slice, hF_int, hF_le⟩

end PaperLib.SeveralComplexVariables
