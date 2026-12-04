module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicUniformization
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzStructure
public import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Unimodularity of `SO⁺(n, 1)` and Reference Sphere Measure on `∂∞ ℍⁿ`

This module establishes:

1. **Continuous boundary action, unimodularity, and inversion invariance**:
   - `instContinuousSMulOrthochronousLorentzSphere`
   - `instLocallyCompactSpaceSpecialOrthochronousLorentz`
   - `isMulRightInvariant_specialLorentzHaarMeasure` (unconditional for `1 ≤ Module.finrank ℝ E`)
   - `isInvInvariant_specialLorentzHaarMeasure`
2. **Reference `SO(n)`-invariant probability measure `sphereMeasure` on `S = ∂∞ ℍⁿ`**:
   - `exists_specialLorentzBaseStabilizer_smul_sphere_eq_prod`
   - `sphereMeasure`, `instIsProbabilityMeasureSphereMeasure`,
     `instSMulInvariantMeasureKSphereMeasure`
   - `sphereMeasure_eq_of_smulInvariant`, `isOpenPosMeasure_sphereMeasure`,
     `sphereMeasure_singleton`
   - `sphereMeasure_eq_zero_iff_haar_preimage_sphereInfinity`
   - `sphereMeasure_preimage_smul_eq_zero_iff` (`O⁺(n, 1)`-quasi-invariance)
   - `sphereMeasure_eq_zero_iff_haar_preimage_sphereZero`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace
open Filter Function MeasureTheory Set TopologicalSpace

namespace TauCeti

/-! ### 1. Continuous Boundary Action, Unimodularity, and Inversion Invariance -/

section Unimodularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))
local notation "K" => specialLorentzBaseStabilizer (WithLp 2 (E × ℝ))
local notation "S" => Metric.sphere (0 : WithLp 2 (E × ℝ)) 1

instance instContinuousSMulOrthochronousLorentzSphere :
    ContinuousSMul (OrthochronousLorentz V) S := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  have hclm : Continuous (fun g : OrthochronousLorentz V ↦ g.toCLM) :=
    OrthochronousLorentz.continuous_toCLM
  have hpair : Continuous (fun p : OrthochronousLorentz V × S ↦ p.1 (1, (p.2 : V))) :=
    (hclm.comp continuous_fst).clm_apply
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hne : ∀ p : OrthochronousLorentz V × S, (p.1 (1, (p.2 : V))).1 ≠ 0 := fun p ↦
    (p.1.lightlike_time_pos p.2).ne'
  exact ((continuous_fst.comp hpair).inv₀ hne).smul (continuous_snd.comp hpair)

instance instLocallyCompactSpaceSpecialOrthochronousLorentz : LocallyCompactSpace G :=
  (specialLorentzHomeomorphUpperHalfSpaceProdK (E := E)).isOpenEmbedding.locallyCompactSpace

instance instSigmaCompactSpaceSpecialOrthochronousLorentz : SigmaCompactSpace G :=
  inferInstance

/-- The modular character `Measure.modularCharacter` on any locally compact `T2` group with
regular Haar measure is continuous. -/
private theorem continuous_modularCharacter_of_regular {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [FirstCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    Continuous (Measure.modularCharacter : H →* ℝ≥0) := by
  obtain ⟨f, hf_comp, hf_nonneg, hf1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hf_int_pos : 0 < ∫ x, f x ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nonneg hf1
  have hf_int_ne : ∫ x, f x ∂μ ≠ 0 := hf_int_pos.ne'
  have hval : ∀ g : H, ((Measure.modularCharacter : H →* ℝ≥0) g : ℝ) =
      (∫ x, f (x * g) ∂μ) / (∫ x, f x ∂μ) := fun g ↦ by
    change (Measure.modularCharacterFun g : ℝ) = _
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ g]
    have _ : (Measure.map (· * g) μ).IsHaarMeasure := inferInstance
    rw [Measure.haarScalarFactor_eq_integral_div _ _ f.continuous hf_comp hf_int_ne,
      integral_map (measurable_mul_const g).aemeasurable f.continuous.aestronglyMeasurable]
  refine continuous_induced_rng.mpr ?_
  change Continuous fun g : H ↦ ((Measure.modularCharacter : H →* ℝ≥0) g : ℝ)
  have hfun_eq : (fun g : H ↦ ((Measure.modularCharacter : H →* ℝ≥0) g : ℝ)) =
      fun g : H ↦ (∫ x, f (x * g) ∂μ) / (∫ x, f x ∂μ) := funext hval
  rw [hfun_eq, continuous_iff_continuousAt]
  intro g₀
  refine ContinuousAt.div_const ?_ _
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds g₀
  let C : Set H := tsupport f * W⁻¹
  have hC_comp : IsCompact C := hf_comp.mul hW_comp.inv
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  obtain ⟨M, hM⟩ := hf_comp.exists_bound_of_continuousOn f.continuous.continuousOn
  have hM_nonneg : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM 1 (subset_tsupport _ (mem_support.mpr hf1)))
  let bound : H → ℝ := C.indicator (fun _ ↦ M)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const hC_comp.measure_lt_top.ne).integrable_indicator hC_meas
  refine continuousAt_of_dominated (F := fun g x ↦ f (x * g)) (bound := bound) ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun g ↦
      (f.continuous.comp (continuous_mul_const g)).aestronglyMeasurable
  · filter_upwards [hW_nhds] with g hg
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x * g ∈ tsupport f
    · have hxC : x ∈ C := ⟨x * g, hx, g⁻¹, Set.inv_mem_inv.mpr hg, by group⟩
      simpa [bound, Set.indicator_of_mem hxC] using hM (x * g) hx
    · have hf0 : f (x * g) = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hf0, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hM_nonneg) x
  · exact Filter.Eventually.of_forall fun x ↦
      (f.continuous.comp (continuous_const.mul continuous_id)).continuousAt

/-- **Unimodularity of `SO⁺(n, 1)`**: for `1 ≤ Module.finrank ℝ E`, `specialLorentzHaarMeasure` is
both left- and right-invariant. -/
theorem isMulRightInvariant_specialLorentzHaarMeasure
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    (specialLorentzHaarMeasure (E' := E)).IsMulRightInvariant := by
  let μG := specialLorentzHaarMeasure (E' := E)
  let Δ : G →* ℝ≥0 := Measure.modularCharacter
  have hΔ_cont : Continuous Δ := continuous_modularCharacter_of_regular μG
  have hker_closed : IsClosed (Δ.ker : Set G) := isClosed_singleton.preimage hΔ_cont
  have hΔ_conj : ∀ (a u : G), Δ (a * u * a⁻¹) = Δ u := fun a u ↦ by
    have hinv : Δ a * Δ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc Δ (a * u * a⁻¹) = Δ a * Δ u * Δ a⁻¹ := by rw [map_mul, map_mul]
      _ = Δ u * (Δ a * Δ a⁻¹) := by ring
      _ = Δ u := by rw [hinv, mul_one]
  let a : G := lorentzBoostSO (E := E) 1
  have hfwd : Dynamics.forwardHorosphericalSubgroup a ≤ Δ.ker := fun u hu ↦ by
    change Δ u = 1
    have hu' := Dynamics.mem_forwardHorosphericalSubgroup_iff.mp hu
    have ht : Tendsto (fun n : ℕ ↦ Δ (a ^ n * u * (a ^ n)⁻¹)) atTop (𝓝 (Δ 1)) :=
      (hΔ_cont.tendsto 1).comp hu'
    have hconst : (fun n : ℕ ↦ Δ (a ^ n * u * (a ^ n)⁻¹)) = fun _ ↦ Δ u :=
      funext fun n ↦ hΔ_conj (a ^ n) u
    rw [hconst, map_one] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hbwd : Dynamics.backwardHorosphericalSubgroup a ≤ Δ.ker := fun u hu ↦ by
    change Δ u = 1
    have hu' := Dynamics.mem_backwardHorosphericalSubgroup_iff.mp hu
    have ht : Tendsto (fun n : ℕ ↦ Δ ((a ^ n)⁻¹ * u * a ^ n)) atTop (𝓝 (Δ 1)) :=
      (hΔ_cont.tendsto 1).comp hu'
    have hconst : (fun n : ℕ ↦ Δ ((a ^ n)⁻¹ * u * a ^ n)) = fun _ ↦ Δ u :=
      funext fun n ↦ by simpa only [inv_inv] using hΔ_conj (a ^ n)⁻¹ u
    rw [hconst, map_one] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have htop : Δ.ker = ⊤ := eq_top_iff.mpr <| by
    rw [← mautnerSubgroup_lorentzBoostSO_eq_top (E := E) hdim, Dynamics.mautnerSubgroup_def]
    exact Subgroup.topologicalClosure_minimal _ (sup_le hfwd hbwd) hker_closed
  refine ⟨fun g ↦ ?_⟩
  have hΔg : Measure.modularCharacterFun g = 1 := by
    have hg : g ∈ Δ.ker := htop.symm ▸ Subgroup.mem_top g
    exact hg
  change Measure.map (· * g) μG = μG
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul μG g, hΔg]
  simp

/-- **Inversion invariance of `specialLorentzHaarMeasure`**. -/
theorem isInvInvariant_specialLorentzHaarMeasure
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    (specialLorentzHaarMeasure (E' := E)).IsInvInvariant := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  have _ : μG.inv.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    rw [Measure.inv_def, Measure.map_map (measurable_const_mul g) measurable_inv]
    have heq : (fun x : G ↦ g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : G ↦ x * g⁻¹) :=
      funext fun x ↦ by simp [mul_inv_rev]
    rw [heq, ← Measure.map_map measurable_inv (measurable_mul_const g⁻¹),
      map_mul_right_eq_self μG g⁻¹]
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hC_inv_lt : μG.inv C ≠ ⊤ := by
    rw [Measure.inv_def, Measure.map_apply measurable_inv hC_comp.isClosed.measurableSet]
    exact hC_comp.inv.measure_lt_top.ne
  have _ : μG.inv.Regular := Measure.regular_of_isMulLeftInvariant hC_comp
    ⟨1, mem_interior_iff_mem_nhds.mpr hC_nhds⟩ hC_inv_lt
  let c : ℝ≥0∞ := Measure.haarScalarFactor μG.inv μG
  have hc : μG.inv = c • μG := Measure.isMulLeftInvariant_eq_smul_of_regular μG.inv μG
  have h2 : Measure.map Inv.inv (Measure.map Inv.inv μG) = c ^ 2 • μG := by
    rw [← Measure.inv_def μG, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μG, hc,
      smul_smul, pow_two]
  have hμeq : μG = c ^ 2 • μG := by
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at h2
    have hid : (Inv.inv ∘ Inv.inv : G → G) = id := funext inv_inv
    rw [hid, Measure.map_id] at h2
    exact h2
  have hC_pos : 0 < μG C :=
    Measure.measure_pos_of_nonempty_interior μG ⟨1, mem_interior_iff_mem_nhds.mpr hC_nhds⟩
  have hce : c ^ 2 * μG C = 1 ^ 2 * μG C := by
    conv_rhs => rw [hμeq]
    simp
  have hc2 : c ^ 2 = 1 ^ 2 := (ENNReal.mul_left_inj hC_pos.ne' hC_comp.measure_lt_top.ne).mp hce
  have hc1 : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective hc2
  exact ⟨by rw [hc, hc1, one_smul]⟩

end Unimodularity

/-! ### 2. `K`-Invariant Reference Probability Measure `sphereMeasure` on `S = ∂∞ ℍⁿ` -/

section SphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))
local notation "K" => specialLorentzBaseStabilizer (WithLp 2 (E × ℝ))
local notation "S" => Metric.sphere (0 : WithLp 2 (E × ℝ)) 1

/-- Transitivity of `K = specialLorentzBaseStabilizer V` on the unit sphere `S` when `dim E ≥ 1`. -/
theorem exists_specialLorentzBaseStabilizer_smul_sphere_eq_prod (hdim : 1 ≤ Module.finrank ℝ E)
    (θ₁ θ₂ : S) :
    ∃ k : K, k.1.1 • θ₁ = θ₂ := by
  have hdimV : 2 ≤ Module.finrank ℝ V := by
    have hfr : Module.finrank ℝ V = Module.finrank ℝ E + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  have hnorm : ‖(θ₁ : V)‖ = ‖(θ₂ : V)‖ := by
    rw [mem_sphere_zero_iff_norm.mp θ₁.2, mem_sphere_zero_iff_norm.mp θ₂.2]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq hnorm
  rcases OrthochronousLorentz.det_eq_one_or_neg_one (lorentzOfLinearIsometryEquiv R) with h1 | hm1
  · exact ⟨⟨⟨lorentzOfLinearIsometryEquiv R, mem_specialOrthochronousLorentzSubgroup.mpr h1⟩,
        lorentzOfLinearIsometryEquiv_mem_baseStabilizer R⟩,
      Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere, hR])⟩
  · have hθ₂_ne : (θ₂ : V) ≠ 0 := fun h0 ↦ by
      have hn : ‖(θ₂ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.2
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hperp_pos : 0 < Module.finrank ℝ (ℝ ∙ (θ₂ : V))ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (θ₂ : V))
      have h1 : Module.finrank ℝ (ℝ ∙ (θ₂ : V)) = 1 := finrank_span_singleton hθ₂_ne
      omega
    have _ : Nontrivial (ℝ ∙ (θ₂ : V))ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) hperp_pos
    obtain ⟨u, hu⟩ := exists_ne (0 : (ℝ ∙ (θ₂ : V))ᗮ)
    have hu_ne : (u : V) ≠ 0 := fun h0 ↦ hu (Subtype.ext h0)
    let Refl : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (u : V))ᗮ.reflection
    have hRefl_θ₂ : Refl (θ₂ : V) = (θ₂ : V) := Submodule.reflection_mem_subspace_eq_self <|
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2)
    have hRefl_det : Refl.toLinearMap.det = -1 := by
      have hdet := Submodule.det_reflection (ℝ ∙ (u : V))ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hu_ne, pow_one] at hdet
      exact hdet
    let R' : V ≃ₗᵢ[ℝ] V := R.trans Refl
    have hR'_det : (OrthochronousLorentz.detHom (lorentzOfLinearIsometryEquiv R') : ℝ) = 1 := by
      rw [detHom_lorentzOfLinearIsometryEquiv] at hm1 ⊢
      change (Refl.toLinearMap.comp R.toLinearMap).det = 1
      rw [LinearMap.det_comp, hRefl_det, hm1]; ring
    exact ⟨⟨⟨lorentzOfLinearIsometryEquiv R', mem_specialOrthochronousLorentzSubgroup.mpr hR'_det⟩,
        lorentzOfLinearIsometryEquiv_mem_baseStabilizer R'⟩,
      Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere, R', hR, hRefl_θ₂])⟩

/-- Left action of `K` on `S` via the ambient `OrthochronousLorentz V` action. -/
instance instMulActionKSphere : MulAction K S where
  smul k θ := k.1.1 • θ
  one_smul θ := one_smul _ θ
  mul_smul k₁ k₂ θ := mul_smul k₁.1.1 k₂.1.1 θ

instance instContinuousSMulKSphere : ContinuousSMul K S := by
  have hval : Continuous (fun k : K ↦ k.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hact : Continuous (fun p : OrthochronousLorentz V × S ↦ p.1 • p.2) := continuous_smul
  exact ⟨hact.comp (hval.prodMap continuous_id)⟩

variable (E) in
/-- The **unique `SO(n)`-invariant Borel probability measure on `S = ∂∞ ℍⁿ`**, defined as the
pushforward of normalized Haar measure on `K = specialLorentzBaseStabilizer V` under
`k ↦ k • sphereInfinity`. -/
def sphereMeasure [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] :
    Measure S :=
  Measure.map (fun k : K ↦ k • (sphereInfinity (E := E)))
    (Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E)))

omit [FiniteDimensional ℝ E] in
private theorem continuous_k_smul_sphere (θ : S) : Continuous (fun k : K ↦ k • θ) :=
  continuous_smul.comp (continuous_id.prodMk continuous_const)

instance instIsProbabilityMeasureSphereMeasure [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S] : IsProbabilityMeasure (sphereMeasure E) := by
  let μK := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E))
  have _ : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  exact ⟨by
    change Measure.map (fun k : K ↦ k • sphereInfinity) μK Set.univ = 1
    rw [Measure.map_apply (continuous_k_smul_sphere _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

instance instSMulInvariantMeasureKSphereMeasure [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S] : SMulInvariantMeasure K S (sphereMeasure E) := by
  let μK := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E))
  refine ⟨fun k B hB ↦ ?_⟩
  change Measure.map (fun x : K ↦ x • sphereInfinity) μK ((k • ·) ⁻¹' B) =
    Measure.map (fun x : K ↦ x • sphereInfinity) μK B
  rw [Measure.map_apply (continuous_k_smul_sphere _).measurable
      (hB.preimage (continuous_const_smul k).measurable),
    Measure.map_apply (continuous_k_smul_sphere _).measurable hB]
  have hpre : (fun x : K ↦ x • sphereInfinity) ⁻¹' ((k • ·) ⁻¹' B) =
      (k * ·) ⁻¹' ((fun x : K ↦ x • sphereInfinity) ⁻¹' B) := by
    ext x; simp [mul_smul]
  rw [hpre, measure_preimage_mul]

/-- Averaging `1_B(k • θ)` over `K` gives `sphereMeasure E B` for every `θ ∈ S`. -/
theorem lintegral_indicator_k_smul_eq_sphereMeasure [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S] (hdim : 1 ≤ Module.finrank ℝ E)
    {B : Set S} (hB : MeasurableSet B) (θ : S) :
    ∫⁻ k : K, B.indicator (1 : S → ℝ≥0∞) (k • θ)
      ∂(Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E))) =
      sphereMeasure E B := by
  let μK := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E))
  have _ : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  have _ : μK.IsMulRightInvariant := ⟨fun g ↦ by
    have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul μK g
    have h1 := congrArg (fun m : Measure K ↦ m Set.univ) hmap
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
      smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    have hg1 : Measure.modularCharacterFun g = 1 := ENNReal.coe_eq_one.mp h1.symm
    rw [hmap, hg1, one_smul]⟩
  obtain ⟨k₀, hk₀⟩ := exists_specialLorentzBaseStabilizer_smul_sphere_eq_prod hdim sphereInfinity θ
  have hk₀' : k₀ • sphereInfinity = θ := hk₀
  have hfun : (fun k : K ↦ B.indicator (1 : S → ℝ≥0∞) (k • θ)) =
      fun k : K ↦ B.indicator (1 : S → ℝ≥0∞) ((k * k₀) • sphereInfinity) := by
    ext k; rw [mul_smul, hk₀']
  rw [hfun]
  change ∫⁻ k : K, B.indicator (1 : S → ℝ≥0∞) ((k * k₀) • sphereInfinity) ∂μK = sphereMeasure E B
  have hright : ∫⁻ k : K, B.indicator (1 : S → ℝ≥0∞) ((k * k₀) • sphereInfinity) ∂μK =
      ∫⁻ k : K, B.indicator (1 : S → ℝ≥0∞) (k • sphereInfinity) ∂μK :=
    (measurePreserving_mul_right μK k₀).lintegral_comp
      ((measurable_one.indicator hB).comp
        (continuous_k_smul_sphere (sphereInfinity (E := E))).measurable)
  rw [hright]
  have h1 := lintegral_map (measurable_one.indicator hB)
    (continuous_k_smul_sphere (sphereInfinity (E := E))).measurable (μ := μK)
  rw [← h1, lintegral_indicator_one hB]
  rfl

/-- **Uniqueness of the `SO(n)`-invariant probability measure on `S`**. -/
theorem sphereMeasure_eq_of_smulInvariant [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S] (hdim : 1 ≤ Module.finrank ℝ E)
    (ν : Measure S) [IsProbabilityMeasure ν] [SMulInvariantMeasure K S ν] :
    ν = sphereMeasure E := by
  let μK := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E))
  have _ : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  ext B hB
  have hf_meas : Measurable (fun p : K × S ↦ B.indicator (1 : S → ℝ≥0∞) (p.1 • p.2)) :=
    (measurable_one.indicator hB).comp continuous_smul.measurable
  have h1 : ∫⁻ k : K, (∫⁻ θ : S, B.indicator (1 : S → ℝ≥0∞) (k • θ) ∂ν) ∂μK = ν B := by
    have hinner : ∀ k : K, ∫⁻ θ : S, B.indicator (1 : S → ℝ≥0∞) (k • θ) ∂ν = ν B := fun k ↦ by
      rw [(measurePreserving_smul k ν).lintegral_comp (measurable_one.indicator hB),
        lintegral_indicator_one hB]
    simp [hinner]
  have h2 : ∫⁻ θ : S, (∫⁻ k : K, B.indicator (1 : S → ℝ≥0∞) (k • θ) ∂μK) ∂ν =
      sphereMeasure E B := by
    have hinner : ∀ θ : S, ∫⁻ k : K, B.indicator (1 : S → ℝ≥0∞) (k • θ) ∂μK =
        sphereMeasure E B := fun θ ↦ lintegral_indicator_k_smul_eq_sphereMeasure hdim hB θ
    simp [hinner]
  rw [← h1, lintegral_lintegral_swap hf_meas.aemeasurable, h2]

/-- `sphereMeasure E` assigns positive mass to every nonempty open subset of `S`. -/
theorem isOpenPosMeasure_sphereMeasure [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S] (hdim : 1 ≤ Module.finrank ℝ E) :
    (sphereMeasure E).IsOpenPosMeasure := by
  let μK := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E))
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := hne
  obtain ⟨k, hk⟩ := exists_specialLorentzBaseStabilizer_smul_sphere_eq_prod hdim sphereInfinity θ
  change (Measure.map (fun x : K ↦ x • sphereInfinity) μK) U ≠ 0
  rw [Measure.map_apply (continuous_k_smul_sphere _).measurable hU.measurableSet]
  have hk_mem : k ∈ (fun x : K ↦ x • sphereInfinity) ⁻¹' U := by
    change k.1.1 • sphereInfinity ∈ U
    rwa [hk]
  exact ((hU.preimage (continuous_k_smul_sphere _)).measure_pos μK ⟨k, hk_mem⟩).ne'

/-- Every singleton on `S` has `sphereMeasure`-measure `0` when `1 ≤ Module.finrank ℝ E`. -/
theorem sphereMeasure_singleton [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S] (hdim : 1 ≤ Module.finrank ℝ E) (θ : S) :
    sphereMeasure E {θ} = 0 := by
  have _ : Infinite S := by
    have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    have hE_inf : Infinite E := Infinite.of_injective (fun t : ℝ ↦ t • v₀)
      (fun a b hab ↦ smul_left_injective ℝ hv₀ hab)
    exact Infinite.of_injective (stereoToSphere (E := E)) stereoToSphere_injective
  by_contra hpos
  have hconst : ∀ ξ : S, sphereMeasure E {ξ} = sphereMeasure E {θ} := fun ξ ↦ by
    obtain ⟨k, hk⟩ := exists_specialLorentzBaseStabilizer_smul_sphere_eq_prod hdim ξ θ
    have hpre : (k • ·) ⁻¹' ({θ} : Set S) = {ξ} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun hx ↦ (MulAction.injective k) (hx.trans hk.symm), fun hx ↦ hx ▸ hk⟩
    rw [← hpre, measure_preimage_smul]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (sphereMeasure E {θ}).toReal)
  have htoReal_pos : 0 < (sphereMeasure E {θ}).toReal :=
    ENNReal.toReal_pos hpos (measure_ne_top _ _)
  obtain ⟨s, hs_card⟩ := Infinite.exists_subset_card_eq S n
  have hsum : sphereMeasure E (s : Set S) = ∑ ξ ∈ s, sphereMeasure E {ξ} := by
    have hs_eq : (s : Set S) = ⋃ ξ ∈ s, ({ξ} : Set S) := by
      ext x
      exact ⟨fun hx ↦ mem_iUnion₂.mpr ⟨x, hx, rfl⟩,
        fun hx ↦ by obtain ⟨ξ, hξ, rfl⟩ := mem_iUnion₂.mp hx; exact hξ⟩
    rw [hs_eq, measure_biUnion_finset]
    · intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab
    · intro a _; exact measurableSet_singleton a
  have hle : sphereMeasure E (s : Set S) ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq measure_univ
  rw [hsum, Finset.sum_congr rfl (fun ξ _ ↦ hconst ξ), Finset.sum_const, hs_card, nsmul_eq_mul]
    at hle
  have hle_real : (n : ℝ) * (sphereMeasure E {θ}).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
  have hgt_real : 1 < (n : ℝ) * (sphereMeasure E {θ}).toReal := by
    rwa [div_lt_iff₀ htoReal_pos] at hn
  linarith

/-- **Null-set equivalence between `sphereMeasure` and `specialLorentzHaarMeasure`** under
`g ↦ g • sphereInfinity`. -/
theorem sphereMeasure_eq_zero_iff_haar_preimage_sphereInfinity
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] [BorelSpace S]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set S} (hB : MeasurableSet B) :
    sphereMeasure E B = 0 ↔
      specialLorentzHaarMeasure (E' := E) {g : G | g.1 • sphereInfinity ∈ B} = 0 := by
  let μK := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E))
  have _ : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  let μG := specialLorentzHaarMeasure (E' := E)
  let π : G → S := fun g ↦ g.1 • sphereInfinity
  have hπ_cont : Continuous π :=
    continuous_smul.comp (continuous_subtype_val.prodMk continuous_const)
  have hπ_meas : Measurable π := hπ_cont.measurable
  have hKc : IsCompact (K : Set G) := isCompact_specialLorentzBaseStabilizer
  have hK_mul_inv : ∀ (C : Set G) (k : K), (k.1 * ·) ⁻¹' ((K : Set G) * C) = (K : Set G) * C :=
    fun C k ↦ by
      ext g
      simp only [mem_preimage, Set.mem_mul]
      constructor
      · rintro ⟨u, huK, v, hvC, huv⟩
        refine ⟨k.1⁻¹ * u, Subgroup.mul_mem _ (Subgroup.inv_mem _ k.2) huK, v, hvC, ?_⟩
        rw [mul_assoc, huv, inv_mul_cancel_left]
      · rintro ⟨u, huK, v, hvC, rfl⟩
        exact ⟨k.1 * u, Subgroup.mul_mem _ k.2 huK, v, hvC, mul_assoc _ _ _⟩
  have hfub : ∀ (W : Set G), MeasurableSet W → μG W ≠ ⊤ → (∀ k : K, (k.1 * ·) ⁻¹' W = W) →
      μG (π ⁻¹' B ∩ W) = μG W * sphereMeasure E B := fun W hW hW_lt hW_inv ↦ by
    have _ : IsFiniteMeasure (μG.restrict W) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hW_lt.lt_top⟩
    let f : K × G → ℝ≥0∞ := fun p ↦ B.indicator (1 : S → ℝ≥0∞) (p.1 • π p.2)
    have hf_meas : Measurable f :=
      (measurable_const.indicator hB).comp
        (continuous_smul.comp (continuous_fst.prodMk (hπ_cont.comp continuous_snd))).measurable
    have h1 : ∫⁻ g : G, (∫⁻ k : K, f (k, g) ∂μK) ∂(μG.restrict W) =
        μG W * sphereMeasure E B := by
      have hinner : ∀ g : G, ∫⁻ k : K, f (k, g) ∂μK = sphereMeasure E B := fun g ↦
        lintegral_indicator_k_smul_eq_sphereMeasure hdim hB (π g)
      simp_rw [hinner]
      rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
    have h2 : ∫⁻ k : K, (∫⁻ g : G, f (k, g) ∂(μG.restrict W)) ∂μK = μG (π ⁻¹' B ∩ W) := by
      have hinner : ∀ k : K, ∫⁻ g : G, f (k, g) ∂(μG.restrict W) = μG (π ⁻¹' B ∩ W) := fun k ↦ by
        have hcomp : (fun g : G ↦ f (k, g)) =
            ((k.1 * ·) ⁻¹' (π ⁻¹' B)).indicator (1 : G → ℝ≥0∞) := by
          ext g
          simp only [f, Set.indicator, mem_preimage, π, Pi.one_apply]
          have : k • (g.1 • (sphereInfinity (E := E))) = (k.1 * g).1 • sphereInfinity := by
            change k.1.1 • (g.1 • (sphereInfinity (E := E))) = (k.1.1 * g.1) • sphereInfinity
            rw [mul_smul]
          rw [this]
          rfl
        have hset : MeasurableSet ((k.1 * ·) ⁻¹' (π ⁻¹' B)) :=
          (hB.preimage hπ_meas).preimage (measurable_const_mul k.1)
        rw [hcomp, lintegral_indicator_one hset, Measure.restrict_apply hset]
        calc μG ((k.1 * ·) ⁻¹' (π ⁻¹' B) ∩ W)
            = μG ((k.1 * ·) ⁻¹' (π ⁻¹' B) ∩ (k.1 * ·) ⁻¹' W) := by rw [hW_inv k]
          _ = μG ((k.1 * ·) ⁻¹' (π ⁻¹' B ∩ W)) := by rw [← preimage_inter]
          _ = μG (π ⁻¹' B ∩ W) := measure_preimage_mul μG k.1 _
      simp_rw [hinner]
      rw [lintegral_const, measure_univ, mul_one]
    rw [← h2, lintegral_lintegral_swap hf_meas.aemeasurable, h1]
  constructor
  · intro hB0
    have hcov : ⋃ n : ℕ, (K : Set G) * compactCovering G n = Set.univ := by
      ext g
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_compactCovering G ▸ mem_univ g)
      exact ⟨n, 1, Subgroup.one_mem _, g, hn, one_mul g⟩
    have hpre_eq : π ⁻¹' B = ⋃ n : ℕ, π ⁻¹' B ∩ ((K : Set G) * compactCovering G n) := by
      rw [← inter_iUnion, hcov, inter_univ]
    change μG (π ⁻¹' B) = 0
    rw [hpre_eq]
    refine measure_iUnion_null fun n ↦ ?_
    have hWn_comp : IsCompact ((K : Set G) * compactCovering G n) :=
      hKc.mul (isCompact_compactCovering G n)
    rw [hfub _ hWn_comp.isClosed.measurableSet hWn_comp.measure_lt_top.ne (hK_mul_inv _), hB0,
      mul_zero]
  · intro hG0
    obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : G)
    let W : Set G := (K : Set G) * C
    have hW_comp : IsCompact W := hKc.mul hC_comp
    have hW_pos : 0 < μG W := by
      have hsub : C ⊆ W := fun x hx ↦ ⟨1, Subgroup.one_mem _, x, hx, one_mul x⟩
      exact lt_of_lt_of_le
        (Measure.measure_pos_of_nonempty_interior μG ⟨1, mem_interior_iff_mem_nhds.mpr hC_nhds⟩)
        (measure_mono hsub)
    have hmul0 : μG W * sphereMeasure E B = 0 := by
      rw [← hfub W hW_comp.isClosed.measurableSet hW_comp.measure_lt_top.ne (hK_mul_inv C)]
      exact measure_mono_null inter_subset_left hG0
    exact (mul_eq_zero.mp hmul0).resolve_left hW_pos.ne'

/-- **`O⁺(n, 1)`-quasi-invariance of `sphereMeasure`**: every `g : OrthochronousLorentz V`
preserves `sphereMeasure`-null sets. -/
theorem sphereMeasure_preimage_smul_eq_zero_iff
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] [BorelSpace S]
    (hdim : 1 ≤ Module.finrank ℝ E) (g : OrthochronousLorentz V)
    {B : Set S} (hB : MeasurableSet B) :
    sphereMeasure E ((g • ·) ⁻¹' B) = 0 ↔ sphereMeasure E B = 0 := by
  have hSO_case : ∀ h : G, ∀ {A : Set S}, MeasurableSet A →
      (sphereMeasure E ((h.1 • ·) ⁻¹' A) = 0 ↔ sphereMeasure E A = 0) := fun h {A} hA ↦ by
    rw [sphereMeasure_eq_zero_iff_haar_preimage_sphereInfinity hdim
        (hA.preimage (continuous_const_smul h.1).measurable),
      sphereMeasure_eq_zero_iff_haar_preimage_sphereInfinity hdim hA]
    have hpre : {x : G | x.1 • sphereInfinity ∈ (h.1 • ·) ⁻¹' A} =
        (h * ·) ⁻¹' {x : G | x.1 • sphereInfinity ∈ A} := by
      ext x; simp [mul_smul]
    rw [hpre, measure_preimage_mul]
  by_cases hgSO : g ∈ specialOrthochronousLorentzSubgroup V
  · exact hSO_case ⟨g, hgSO⟩ hB
  · let J : OrthochronousLorentz V := lorentzUnitInversion (E := E)
    have hJ_det : (OrthochronousLorentz.detHom J : ℝ) = -1 := by
      let R : V ≃ₗᵢ[ℝ] V :=
        { toFun := fun v ↦ WithLp.toLp 2 (v.fst, -v.snd)
          invFun := fun v ↦ WithLp.toLp 2 (v.fst, -v.snd)
          left_inv := fun v ↦ (WithLp.ext_iff 2).mpr (Prod.ext rfl (neg_neg _))
          right_inv := fun v ↦ (WithLp.ext_iff 2).mpr (Prod.ext rfl (neg_neg _))
          map_add' := fun u v ↦ (WithLp.ext_iff 2).mpr (Prod.ext rfl (neg_add _ _))
          map_smul' := fun c v ↦ (WithLp.ext_iff 2).mpr (Prod.ext rfl (by simp))
          norm_map' := fun v ↦ by
            have hsq : ‖WithLp.toLp 2 (v.fst, -v.snd)‖ ^ 2 = ‖v‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                WithLp.prod_inner_apply, WithLp.prod_inner_apply]
              simp
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
      have hJR : J = lorentzOfLinearIsometryEquiv R := OrthochronousLorentz.ext fun _ ↦ rfl
      rw [hJR, detHom_lorentzOfLinearIsometryEquiv]
      let eV : V := WithLp.toLp 2 (0, 1)
      have heV_ne : eV ≠ 0 := fun h0 ↦ by
        have := congrArg (fun x : V ↦ x.snd) h0
        simp [eV] at this
      have hR_refl : R = (ℝ ∙ eV)ᗮ.reflection := by
        apply LinearIsometryEquiv.ext
        intro v
        let u : V := WithLp.toLp 2 (v.fst, 0)
        have hu_mem : u ∈ (ℝ ∙ eV)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, WithLp.prod_inner_apply]
          simp [u, eV]
        have hv_eq : v = u + v.snd • eV :=
          (WithLp.ext_iff 2).mpr (Prod.ext (by simp [u, eV]) (by simp [u, eV]))
        conv_lhs => rw [hv_eq]
        conv_rhs => rw [hv_eq]
        rw [map_add, map_add, map_smul, map_smul,
          Submodule.reflection_mem_subspace_eq_self hu_mem,
          Submodule.reflection_orthogonalComplement_singleton_eq_neg eV]
        exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp [R, u, eV]) (by simp [R, u, eV]))
      rw [hR_refl]
      have hdet := Submodule.det_reflection (ℝ ∙ eV)ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton heV_ne, pow_one] at hdet
      exact hdet
    have hJ_pres : Measure.map (J • ·) (sphereMeasure E) = sphereMeasure E := by
      have _ : IsProbabilityMeasure (Measure.map (J • ·) (sphereMeasure E)) :=
        ⟨by rw [Measure.map_apply (continuous_const_smul J).measurable MeasurableSet.univ,
              preimage_univ, measure_univ]⟩
      have _ : SMulInvariantMeasure K S (Measure.map (J • ·) (sphereMeasure E)) := by
        refine ⟨fun k A hA ↦ ?_⟩
        have hkJ : J * k.1.1 * J ∈ specialOrthochronousLorentzSubgroup V := by
          rw [mem_specialOrthochronousLorentzSubgroup, map_mul, map_mul, Units.val_mul,
            Units.val_mul, mem_specialOrthochronousLorentzSubgroup.mp k.1.2, hJ_det]
          norm_num
        have hkJ_base : J * k.1.1 * J ∈ lorentzBaseStabilizer V := by
          rw [mem_lorentzBaseStabilizer_iff]
          have hk1 : k.1.1 (1, 0) = (1, 0) := mem_lorentzBaseStabilizer_iff.mp k.2
          have hJ1 : J (1, 0) = (1, 0) :=
            Prod.ext rfl ((WithLp.ext_iff 2).mpr
              (Prod.ext rfl (by simp [J, lorentzUnitInversion_apply])))
          simp [OrthochronousLorentz.mul_apply, hJ1, hk1]
        let k' : K := ⟨⟨J * k.1.1 * J, hkJ⟩, hkJ_base⟩
        rw [Measure.map_apply (continuous_const_smul J).measurable
            (hA.preimage (continuous_const_smul k).measurable),
          Measure.map_apply (continuous_const_smul J).measurable hA]
        have hpre : (J • ·) ⁻¹' ((k • ·) ⁻¹' A) = (k' • ·) ⁻¹' ((J • ·) ⁻¹' A) := by
          ext θ
          simp only [mem_preimage]
          change k.1.1 • (J • θ) ∈ A ↔ J • ((J * k.1.1 * J) • θ) ∈ A
          rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc,
            show J * J = 1 from lorentzUnitInversion_mul_self, one_mul]
        rw [hpre, measure_preimage_smul]
      exact sphereMeasure_eq_of_smulInvariant hdim _
    have hg_det : (OrthochronousLorentz.detHom g : ℝ) = -1 := by
      rcases OrthochronousLorentz.det_eq_one_or_neg_one g with h1 | hm1
      · exact absurd (mem_specialOrthochronousLorentzSubgroup.mpr h1) hgSO
      · exact hm1
    have hgJ_SO : g * J ∈ specialOrthochronousLorentzSubgroup V := by
      rw [mem_specialOrthochronousLorentzSubgroup, map_mul, Units.val_mul, hg_det, hJ_det]
      norm_num
    have hpre_split : (g • ·) ⁻¹' B = (J • ·) ⁻¹' (((g * J) • ·) ⁻¹' B) := by
      ext θ
      simp only [mem_preimage, ← mul_smul, mul_assoc,
        show J * J = 1 from lorentzUnitInversion_mul_self, mul_one]
    rw [hpre_split, ← Measure.map_apply (continuous_const_smul J).measurable
      (hB.preimage (continuous_const_smul (g * J)).measurable), hJ_pres]
    exact hSO_case ⟨g * J, hgJ_SO⟩ hB

/-- **Null-set equivalence between `sphereMeasure` and `specialLorentzHaarMeasure`** under
`g ↦ g • sphereZero`. -/
theorem sphereMeasure_eq_zero_iff_haar_preimage_sphereZero
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] [BorelSpace S]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set S} (hB : MeasurableSet B) :
    sphereMeasure E B = 0 ↔
      specialLorentzHaarMeasure (E' := E) {g : G | g.1 • sphereZero ∈ B} = 0 := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  obtain ⟨k₀, hk₀⟩ :=
    exists_specialLorentzBaseStabilizer_smul_sphere_eq_prod hdim sphereInfinity sphereZero
  rw [sphereMeasure_eq_zero_iff_haar_preimage_sphereInfinity hdim hB]
  have hpre : {g : G | g.1 • sphereZero ∈ B} =
      (· * k₀.1) ⁻¹' {g : G | g.1 • sphereInfinity ∈ B} := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, Subgroup.coe_mul, mul_smul, hk₀]
  rw [hpre, measure_preimage_mul_right]

end SphereMeasure

end TauCeti
