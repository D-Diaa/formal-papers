/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_5.NormOneGroup
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Induced Haar Measure on `C_K¹` and Weil Unfolding

For a number field `K`, this module builds the quotient Haar measure `μ₁` on the compact norm-one
idele class group `C_K¹ = GL₁(𝔸_K)¹ / Kˣ` induced by a Haar measure `μ` on `GL₁(𝔸_K)¹` and counting
measure on `Kˣ`, via the explicit relatively compact Borel fundamental domain `E_K¹` from
`PaperLib.NumberTheory.AdelicTheta.Sec2_2_5.NormOneGroup`.

## Main declarations

* `NumberField.AdelicTheta.isFundamentalDomain_ideleNormOneFundamentalDomain`: `E_K¹` is a
  `MeasureTheory.IsFundamentalDomain` for `Kˣ` acting on `GL₁(𝔸_K)¹`.
* `NumberField.AdelicTheta.inducedNormOneClassMeasure`: the pushforward of `μ.restrict E_K¹` to
  `C_K¹`.
* `NumberField.AdelicTheta.isHaarMeasure_inducedNormOneClassMeasure`: the induced measure on `C_K¹`
  is a finite Haar measure.
* `NumberField.AdelicTheta.haarMeasure_normOne_eq_of_univ_eq`: two Haar measures on `C_K¹` coincide
  iff they assign the same total volume to `C_K¹` (independence of any section to the idelic norm).
* `NumberField.AdelicTheta.existsUnique_haarMeasure_inducedNormOneClassMeasure_eq`: bijection
  between Haar measures on `GL₁(𝔸_K)¹` and Haar measures on `C_K¹`.
* `NumberField.AdelicTheta.lintegral_inducedNormOneClassMeasure` and
  `NumberField.AdelicTheta.integral_inducedNormOneClassMeasure`: quotient integration over `C_K¹`
  equals integration over `E_K¹`.
* `NumberField.AdelicTheta.lintegral_ideleNormOne_eq_lintegral_inducedNormOneClassMeasure` and
  `NumberField.AdelicTheta.integral_ideleNormOne_eq_integral_inducedNormOneClassMeasure`:
  Weil unfolding formulas between `GL₁(𝔸_K)¹` and `C_K¹`.
* `NumberField.AdelicTheta.fundamentalDomainDomination`,
  `NumberField.AdelicTheta.integrable_fundamentalDomainDomination`,
  `NumberField.AdelicTheta.norm_le_fundamentalDomainDomination`: measurable integrable majorant on
  `GL₁(𝔸_K)¹` from a summable bound on `Kˣ`.
* `NumberField.AdelicTheta.canonicalNormOneHaar`: the Haar measure on `GL₁(𝔸_K)¹` normalized so
  that the induced Haar measure on `C_K¹` is a probability measure.
-/

public section
noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields MeasureTheory Filter Topology Set
open scoped NNReal ENNReal Pointwise

namespace NumberField.AdelicTheta

variable (K : Type*) [Field K] [NumberField K]
variable [MeasurableSpace (ideleNormOne K)] [BorelSpace (ideleNormOne K)]

/-- `E_K¹` is a `MeasureTheory.IsFundamentalDomain` for `Kˣ` acting on `GL₁(𝔸_K)¹` via
`unitEmbeddingNormOne K`. -/
theorem isFundamentalDomain_ideleNormOneFundamentalDomain (μ : Measure (ideleNormOne K)) :
    let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
    IsFundamentalDomain Kˣ (ideleNormOneFundamentalDomain K) μ := by
  let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
  refine IsFundamentalDomain.mk' (measurableSet_ideleNormOneFundamentalDomain K).nullMeasurableSet
    fun h ↦ ?_
  simpa only [mulActionUnitsIdeleNormOne_smul] using
    existsUnique_unitEmbeddingNormOne_mul_mem_fundamentalDomain K h

variable [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)]

/-- The **induced Haar measure** on `C_K¹` associated to a measure `μ` on `GL₁(𝔸_K)¹` and counting
measure on `Kˣ`: the pushforward of `μ.restrict E_K¹` along `GL₁(𝔸_K)¹ → C_K¹`. -/
def inducedNormOneClassMeasure (μ : Measure (ideleNormOne K)) :
    Measure (IdeleClassGroup.normOne K) :=
  (μ.restrict (ideleNormOneFundamentalDomain K)).map (normOneQuotientHom K)

/-- `normOneQuotientHom K` is Borel measurable. -/
private theorem measurable_normOneQuotientHom :
    Measurable (fun h : ideleNormOne K ↦ normOneQuotientHom K h) :=
  (normOneQuotientHom K).continuous.measurable

/-- The total volume of `C_K¹` under the induced measure equals `μ (E_K¹)`. -/
@[simp]
theorem inducedNormOneClassMeasure_univ (μ : Measure (ideleNormOne K)) :
    inducedNormOneClassMeasure K μ Set.univ = μ (ideleNormOneFundamentalDomain K) := by
  rw [inducedNormOneClassMeasure,
    Measure.map_apply (measurable_normOneQuotientHom K) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- The left multiplication action of `Kˣ` on `GL₁(𝔸_K)¹` is measurably constant and preserves
any left-invariant measure `μ`. -/
private theorem isFundamentalDomain_unitsIdeleNormOne (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] :
    let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
    MeasurableConstSMul Kˣ (ideleNormOne K) ∧
      SMulInvariantMeasure Kˣ (ideleNormOne K) μ ∧
      IsFundamentalDomain Kˣ (ideleNormOneFundamentalDomain K) μ := by
  let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
  refine ⟨⟨fun ξ ↦ ?_⟩, ⟨fun ξ s _ ↦ ?_⟩, isFundamentalDomain_ideleNormOneFundamentalDomain K μ⟩
  · have heq : (fun h : ideleNormOne K ↦ ξ • h) = (unitEmbeddingNormOne K ξ * ·) :=
      funext fun h ↦ mulActionUnitsIdeleNormOne_smul K ξ h
    rw [heq]
    exact (continuous_const.mul continuous_id).measurable
  · have heq : (fun h : ideleNormOne K ↦ ξ • h) = (unitEmbeddingNormOne K ξ * ·) :=
      funext fun h ↦ mulActionUnitsIdeleNormOne_smul K ξ h
    rw [heq]
    exact measure_preimage_mul μ (unitEmbeddingNormOne K ξ) s

/-- The induced measure on `C_K¹` is left-invariant whenever `μ` is left-invariant on
`GL₁(𝔸_K)¹`. -/
private theorem isMulLeftInvariant_inducedNormOneClassMeasure (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] :
    (inducedNormOneClassMeasure K μ).IsMulLeftInvariant := by
  let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
  obtain ⟨_, _, hFD⟩ := isFundamentalDomain_unitsIdeleNormOne K μ
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨g, rfl⟩ := normOneQuotientHom_surjective K c
  ext s hs
  have hmul_meas : Measurable (fun x : IdeleClassGroup.normOne K ↦ normOneQuotientHom K g * x) :=
    continuous_const.mul continuous_id |>.measurable
  rw [Measure.map_apply hmul_meas hs, inducedNormOneClassMeasure,
    Measure.map_apply (measurable_normOneQuotientHom K) (hmul_meas hs),
    Measure.map_apply (measurable_normOneQuotientHom K) hs,
    Measure.restrict_apply ((measurable_normOneQuotientHom K) (hmul_meas hs)),
    Measure.restrict_apply ((measurable_normOneQuotientHom K) hs)]
  let A : Set (ideleNormOne K) := (normOneQuotientHom K) ⁻¹' s
  have hA_meas : MeasurableSet A := (measurable_normOneQuotientHom K) hs
  have hA_inv : ∀ ξ : Kˣ, (fun x : ideleNormOne K ↦ ξ • x) ⁻¹' A = A := by
    intro ξ
    ext h
    simp only [Set.mem_preimage, mulActionUnitsIdeleNormOne_smul, A]
    have hker_ξ : normOneQuotientHom K (unitEmbeddingNormOne K ξ) = 1 := by
      change (normOneQuotientHom K).toMonoidHom (unitEmbeddingNormOne K ξ) = 1
      rw [← MonoidHom.mem_ker, ker_normOneQuotientHom K, mem_principalNormOneSubgroup_iff]
      exact ⟨ξ, (coe_unitEmbeddingNormOne ξ).symm⟩
    rw [map_mul, hker_ξ, one_mul]
  have hpre : (normOneQuotientHom K) ⁻¹' ((normOneQuotientHom K g * ·) ⁻¹' s) ∩
      ideleNormOneFundamentalDomain K =
      (g * ·) ⁻¹' (A ∩ ((g * ·) '' ideleNormOneFundamentalDomain K)) := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, A, map_mul]
    constructor
    · rintro ⟨hh, hE⟩
      exact ⟨hh, h, hE, rfl⟩
    · rintro ⟨hh, h', h'E, h'eq⟩
      exact ⟨hh, (mul_left_cancel h'eq) ▸ h'E⟩
  rw [hpre, measure_preimage_mul μ g]
  have hFD_g : IsFundamentalDomain Kˣ ((g * ·) '' ideleNormOneFundamentalDomain K) μ := by
    refine IsFundamentalDomain.mk'
      ((Homeomorph.mulLeft g).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_ideleNormOneFundamentalDomain K)).nullMeasurableSet ?_
    intro h
    obtain ⟨ξ, hξ, huniq⟩ :=
      existsUnique_unitEmbeddingNormOne_mul_mem_fundamentalDomain K (g⁻¹ * h)
    refine ⟨ξ, ⟨unitEmbeddingNormOne K ξ * (g⁻¹ * h), hξ, ?_⟩, ?_⟩
    · rw [mulActionUnitsIdeleNormOne_smul]
      dsimp only
      rw [mul_left_comm g (unitEmbeddingNormOne K ξ), ← mul_assoc g, mul_inv_cancel, one_mul]
    · rintro η ⟨e, he, heq⟩
      apply huniq η
      have heq' : g * e = unitEmbeddingNormOne K η * h := by
        simpa only [mulActionUnitsIdeleNormOne_smul] using heq
      have hmul : unitEmbeddingNormOne K η * (g⁻¹ * h) = e := by
        have : g * (unitEmbeddingNormOne K η * (g⁻¹ * h)) = g * e := by
          calc g * (unitEmbeddingNormOne K η * (g⁻¹ * h))
              = unitEmbeddingNormOne K η * (g * (g⁻¹ * h)) := mul_left_comm _ _ _
            _ = unitEmbeddingNormOne K η * h := by rw [mul_inv_cancel_left]
            _ = g * e := heq'.symm
        exact mul_left_cancel this
      rwa [hmul]
  have hset := hFD_g.measure_set_eq hFD hA_meas hA_inv
  simpa only [Set.inter_comm] using hset

/-- The induced measure on `C_K¹` is a finite measure whenever `μ` is finite on compacts. -/
theorem isFiniteMeasure_inducedNormOneClassMeasure (μ : Measure (ideleNormOne K))
    [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasure (inducedNormOneClassMeasure K μ) :=
  ⟨by
    rw [inducedNormOneClassMeasure_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure)
      (isCompact_closure_ideleNormOneFundamentalDomain K).measure_lt_top⟩

/-- The induced measure on `C_K¹` is a finite Haar measure whenever `μ` is a Haar measure on
`GL₁(𝔸_K)¹`. -/
theorem isHaarMeasure_inducedNormOneClassMeasure (μ : Measure (ideleNormOne K))
    [μ.IsHaarMeasure] :
    (inducedNormOneClassMeasure K μ).IsHaarMeasure := by
  have _ : (inducedNormOneClassMeasure K μ).IsMulLeftInvariant :=
    isMulLeftInvariant_inducedNormOneClassMeasure K μ
  have _ : IsFiniteMeasure (inducedNormOneClassMeasure K μ) :=
    isFiniteMeasure_inducedNormOneClassMeasure K μ
  have hpos : 0 < inducedNormOneClassMeasure K μ Set.univ := by
    rw [inducedNormOneClassMeasure_univ]
    by_contra h0
    have hzero : μ (ideleNormOneFundamentalDomain K) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
    obtain ⟨_, _, hFD⟩ := isFundamentalDomain_unitsIdeleNormOne K μ
    have huniv : μ Set.univ = 0 := by
      rw [← measure_congr hFD.iUnion_smul_ae_eq]
      exact measure_iUnion_null fun ξ ↦ by rw [measure_smul]; exact hzero
    exact IsOpen.measure_ne_zero μ isOpen_univ Set.univ_nonempty huniv
  have hopen : Measure.IsOpenPosMeasure (inducedNormOneClassMeasure K μ) := ⟨by
    intro U hU ⟨u, hu⟩ hU0
    have hcover : (Set.univ : Set (IdeleClassGroup.normOne K)) ⊆
        ⋃ c : IdeleClassGroup.normOne K, (c * ·) '' U := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x * u⁻¹, u, hu, by dsimp only; rw [mul_assoc, inv_mul_cancel, mul_one]⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun c : IdeleClassGroup.normOne K ↦ (c * ·) '' U)
      (fun c ↦ (Homeomorph.mulLeft c).isOpenMap _ hU) hcover
    have huniv0 : inducedNormOneClassMeasure K μ Set.univ = 0 := by
      refine le_antisymm ?_ (bot_le)
      calc inducedNormOneClassMeasure K μ Set.univ
          ≤ inducedNormOneClassMeasure K μ (⋃ c ∈ s, (c * ·) '' U) := measure_mono hs
        _ ≤ ∑ c ∈ s, inducedNormOneClassMeasure K μ ((c * ·) '' U) := measure_biUnion_finset_le _ _
        _ = ∑ c ∈ s, inducedNormOneClassMeasure K μ U := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have himg : (c * ·) '' U = (c⁻¹ * ·) ⁻¹' U := by
              ext x
              simp only [Set.mem_image, Set.mem_preimage]
              exact ⟨fun ⟨y, hy, hcy⟩ ↦ by rwa [← hcy, inv_mul_cancel_left],
                fun hx ↦ ⟨c⁻¹ * x, hx, mul_inv_cancel_left c x⟩⟩
            rw [himg, measure_preimage_mul]
        _ = 0 := by simp [hU0]
    exact hpos.ne' huniv0⟩
  exact ⟨⟩

omit [MeasurableSpace (ideleNormOne K)] [BorelSpace (ideleNormOne K)] in
variable {K} in
/-- **Volume uniqueness of Haar measure on `C_K¹`**: two Haar measures on the compact group
`C_K¹` coincide if and only if they assign the same total volume to `C_K¹`. In particular, the
Haar measure on `C_K¹` does not depend on any choice of section to the idelic norm. -/
theorem haarMeasure_normOne_eq_of_univ_eq
    {ν₁ ν₂ : Measure (IdeleClassGroup.normOne K)} [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]
    (h : ν₁ Set.univ = ν₂ Set.univ) : ν₁ = ν₂ := by
  have heq := Measure.isMulInvariant_eq_smul_of_compactSpace ν₁ ν₂
  have huniv : ν₁ Set.univ = (Measure.haarScalarFactor ν₁ ν₂ : ℝ≥0∞) * ν₂ Set.univ := by
    conv_lhs => rw [heq]
    simp
  rw [h] at huniv
  have hne0 : ν₂ Set.univ ≠ 0 := IsOpen.measure_ne_zero ν₂ isOpen_univ Set.univ_nonempty
  have hne_top : ν₂ Set.univ ≠ ⊤ := measure_ne_top ν₂ Set.univ
  have hfac : (Measure.haarScalarFactor ν₁ ν₂ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hne0 hne_top).mp (by rw [one_mul, ← huniv])
  rw [heq, show Measure.haarScalarFactor ν₁ ν₂ = 1 from by exact_mod_cast hfac, one_smul]

/-- **Quotient bijection of Haar measures**: for every Haar measure `ν` on `C_K¹`, there exists a
unique Haar measure `μ` on `GL₁(𝔸_K)¹` whose induced measure on `C_K¹` equals `ν`. -/
theorem existsUnique_haarMeasure_inducedNormOneClassMeasure_eq
    (ν : Measure (IdeleClassGroup.normOne K)) [ν.IsHaarMeasure] :
    ∃! μ : Measure (ideleNormOne K),
      μ.IsHaarMeasure ∧ inducedNormOneClassMeasure K μ = ν := by
  let μ₀ : Measure (ideleNormOne K) := Measure.haar
  have _ : (inducedNormOneClassMeasure K μ₀).IsHaarMeasure :=
    isHaarMeasure_inducedNormOneClassMeasure K μ₀
  let c : ℝ≥0 := Measure.haarScalarFactor ν (inducedNormOneClassMeasure K μ₀)
  have hc_pos : 0 < c :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure ν (inducedNormOneClassMeasure K μ₀)
  have hscale : ∀ (r : ℝ≥0), inducedNormOneClassMeasure K (r • μ₀) =
      r • inducedNormOneClassMeasure K μ₀ := fun r ↦ by
    rw [inducedNormOneClassMeasure, inducedNormOneClassMeasure, Measure.restrict_smul,
      Measure.map_smul r (measurable_normOneQuotientHom K).aemeasurable]
  refine ⟨c • μ₀, ⟨?_, ?_⟩, ?_⟩
  · exact Measure.IsHaarMeasure.smul μ₀ (by exact_mod_cast hc_pos.ne') ENNReal.coe_ne_top
  · rw [hscale c]
    exact (Measure.isMulInvariant_eq_smul_of_compactSpace ν
      (inducedNormOneClassMeasure K μ₀)).symm
  · rintro μ ⟨hμ_haar, hμ_eq⟩
    have _ := hμ_haar
    have hμ_smul := Measure.isMulLeftInvariant_eq_smul μ μ₀
    have hμ_ind : inducedNormOneClassMeasure K μ =
        Measure.haarScalarFactor μ μ₀ • inducedNormOneClassMeasure K μ₀ := by
      conv_lhs => rw [hμ_smul]
      exact hscale (Measure.haarScalarFactor μ μ₀)
    rw [hμ_eq] at hμ_ind
    have hν_smul := Measure.isMulInvariant_eq_smul_of_compactSpace ν
      (inducedNormOneClassMeasure K μ₀)
    have huniv_eq : (Measure.haarScalarFactor μ μ₀ : ℝ≥0∞) *
        inducedNormOneClassMeasure K μ₀ Set.univ =
        (c : ℝ≥0∞) * inducedNormOneClassMeasure K μ₀ Set.univ := by
      have h1 := congrArg (fun m : Measure (IdeleClassGroup.normOne K) ↦ m Set.univ) hμ_ind
      have h2 := congrArg (fun m : Measure (IdeleClassGroup.normOne K) ↦ m Set.univ) hν_smul
      simpa [c] using h1.symm.trans h2
    have hne0 : inducedNormOneClassMeasure K μ₀ Set.univ ≠ 0 :=
      IsOpen.measure_ne_zero _ isOpen_univ Set.univ_nonempty
    have hne_top : inducedNormOneClassMeasure K μ₀ Set.univ ≠ ⊤ :=
      measure_ne_top _ Set.univ
    have hfac : (Measure.haarScalarFactor μ μ₀ : ℝ≥0∞) = (c : ℝ≥0∞) :=
      (ENNReal.mul_left_inj hne0 hne_top).mp huniv_eq
    rw [hμ_smul, show Measure.haarScalarFactor μ μ₀ = c from by exact_mod_cast hfac]

/-- **Quotient Lebesgue integration formula**: integrating a measurable `ℝ≥0∞`-valued function over
`C_K¹` against the induced Haar measure equals integrating its pullback over `E_K¹`. -/
theorem lintegral_inducedNormOneClassMeasure (μ : Measure (ideleNormOne K))
    {k : IdeleClassGroup.normOne K → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ c, k c ∂(inducedNormOneClassMeasure K μ) =
      ∫⁻ h in ideleNormOneFundamentalDomain K, k (normOneQuotientHom K h) ∂μ := by
  rw [inducedNormOneClassMeasure, lintegral_map hk (measurable_normOneQuotientHom K)]

/-- **Quotient integrability criterion**: a function on `C_K¹` is integrable against the induced
Haar measure iff its pullback is integrable on `E_K¹`. -/
theorem integrable_inducedNormOneClassMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (ideleNormOne K)) {k : IdeleClassGroup.normOne K → E}
    (hk : AEStronglyMeasurable k (inducedNormOneClassMeasure K μ)) :
    Integrable k (inducedNormOneClassMeasure K μ) ↔
      IntegrableOn (fun h ↦ k (normOneQuotientHom K h)) (ideleNormOneFundamentalDomain K) μ := by
  rw [inducedNormOneClassMeasure,
    integrable_map_measure hk (measurable_normOneQuotientHom K).aemeasurable]
  rfl

/-- **Quotient Bochner integration formula**: integrating a Bochner-measurable function over `C_K¹`
against the induced Haar measure equals integrating its pullback over `E_K¹`. -/
theorem integral_inducedNormOneClassMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (ideleNormOne K)) {k : IdeleClassGroup.normOne K → E}
    (hk : AEStronglyMeasurable k (inducedNormOneClassMeasure K μ)) :
    ∫ c, k c ∂(inducedNormOneClassMeasure K μ) =
      ∫ h in ideleNormOneFundamentalDomain K, k (normOneQuotientHom K h) ∂μ := by
  rw [inducedNormOneClassMeasure,
    integral_map (measurable_normOneQuotientHom K).aemeasurable hk]

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- **Tonelli unfolding over `E_K¹`**: for any measurable `F : GL₁(𝔸_K)¹ → ℝ≥0∞` and left-invariant
measure `μ`, the integral of `F` over `GL₁(𝔸_K)¹` equals the integral over `E_K¹` of
`∑' ξ : Kˣ, F (ξ · h)`. -/
theorem lintegral_ideleNormOne_eq_lintegral_tsum (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] {F : ideleNormOne K → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂μ =
      ∫⁻ h in ideleNormOneFundamentalDomain K,
        ∑' ξ : Kˣ, F (unitEmbeddingNormOne K ξ * h) ∂μ := by
  let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
  obtain ⟨_, _, hFD⟩ := isFundamentalDomain_unitsIdeleNormOne K μ
  rw [hFD.lintegral_eq_tsum'' F]
  simp_rw [mulActionUnitsIdeleNormOne_smul]
  have hmeas : ∀ ξ : Kˣ, AEMeasurable (fun h : ideleNormOne K ↦ F (unitEmbeddingNormOne K ξ * h))
      (μ.restrict (ideleNormOneFundamentalDomain K)) := fun ξ ↦
    (hF.comp (continuous_const.mul continuous_id).measurable).aemeasurable
  rw [← lintegral_tsum hmeas]

/-- **Weil unfolding formula for `ℝ≥0∞`-valued functions**: if `k (normOneQuotientHom K h) =
∑' ξ : Kˣ, F (ξ · h)` for all `h ∈ GL₁(𝔸_K)¹`, then the Lebesgue integral of `F` on `GL₁(𝔸_K)¹`
equals the integral of `k` on `C_K¹` against the induced Haar measure. -/
theorem lintegral_ideleNormOne_eq_lintegral_inducedNormOneClassMeasure
    (μ : Measure (ideleNormOne K)) [μ.IsMulLeftInvariant]
    {F : ideleNormOne K → ℝ≥0∞} (hF : Measurable F)
    {k : IdeleClassGroup.normOne K → ℝ≥0∞} (hk : Measurable k)
    (hsum : ∀ h : ideleNormOne K,
      k (normOneQuotientHom K h) = ∑' ξ : Kˣ, F (unitEmbeddingNormOne K ξ * h)) :
    ∫⁻ h, F h ∂μ = ∫⁻ c, k c ∂(inducedNormOneClassMeasure K μ) := by
  rw [lintegral_ideleNormOne_eq_lintegral_tsum K μ hF,
    lintegral_inducedNormOneClassMeasure K μ hk]
  exact setLIntegral_congr_fun (measurableSet_ideleNormOneFundamentalDomain K)
    fun h _ ↦ (hsum h).symm

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- **Integrability on `GL₁(𝔸_K)¹` from finite `Kˣ`-sum over `E_K¹`**: a strongly measurable
function `F` on `GL₁(𝔸_K)¹` is integrable whenever the integral over `E_K¹` of
`∑' ξ : Kˣ, ‖F (ξ · h)‖ₑ` is finite. -/
theorem integrable_ideleNormOne_of_lintegral_tsum_lt_top {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (ideleNormOne K)) [μ.IsMulLeftInvariant]
    {F : ideleNormOne K → E} (hF_meas : AEStronglyMeasurable F μ)
    (hfin : ∫⁻ h in ideleNormOneFundamentalDomain K,
      ∑' ξ : Kˣ, ‖F (unitEmbeddingNormOne K ξ * h)‖ₑ ∂μ < ⊤) :
    Integrable F μ := by
  refine ⟨hF_meas, ?_⟩
  rw [HasFiniteIntegral]
  let G : ideleNormOne K → E := hF_meas.mk F
  have hG_meas : StronglyMeasurable G := hF_meas.stronglyMeasurable_mk
  have hFG : F =ᵐ[μ] G := hF_meas.ae_eq_mk
  have hlen : ∫⁻ h, ‖F h‖ₑ ∂μ = ∫⁻ h, ‖G h‖ₑ ∂μ :=
    lintegral_congr_ae (hFG.mono fun _ hh ↦ congrArg (‖·‖ₑ) hh)
  rw [hlen, lintegral_ideleNormOne_eq_lintegral_tsum K μ hG_meas.eNorm]
  have hae_all : ∀ᵐ h ∂μ, ∀ ξ : Kˣ,
      ‖G (unitEmbeddingNormOne K ξ * h)‖ₑ = ‖F (unitEmbeddingNormOne K ξ * h)‖ₑ := by
    rw [ae_all_iff]
    intro ξ
    have hshift :=
      (measurePreserving_mul_left μ (unitEmbeddingNormOne K ξ)).quasiMeasurePreserving.ae_eq_comp
        hFG
    exact hshift.mono fun h hh ↦ congrArg (‖·‖ₑ) hh.symm
  have hEq : ∫⁻ h in ideleNormOneFundamentalDomain K,
        ∑' ξ : Kˣ, ‖G (unitEmbeddingNormOne K ξ * h)‖ₑ ∂μ =
      ∫⁻ h in ideleNormOneFundamentalDomain K,
        ∑' ξ : Kˣ, ‖F (unitEmbeddingNormOne K ξ * h)‖ₑ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_all] with h hh
    exact tsum_congr hh
  rwa [hEq]

/-- **Weil unfolding formula for Bochner integrals**: for an integrable `F : GL₁(𝔸_K)¹ → E` and a
Bochner-measurable `Φ : C_K¹ → E` satisfying `HasSum (fun ξ : Kˣ ↦ F (ξ · h)) (Φ (q h))` for every
`h`, we have `∫ h, F h ∂μ = ∫ c, Φ c ∂(inducedNormOneClassMeasure K μ)`. -/
theorem integral_ideleNormOne_eq_integral_inducedNormOneClassMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (ideleNormOne K)) [μ.IsMulLeftInvariant]
    {F : ideleNormOne K → E} (hF : Integrable F μ)
    {Φ : IdeleClassGroup.normOne K → E}
    (hΦ_meas : AEStronglyMeasurable Φ (inducedNormOneClassMeasure K μ))
    (hsum : ∀ h : ideleNormOne K,
      HasSum (fun ξ : Kˣ ↦ F (unitEmbeddingNormOne K ξ * h)) (Φ (normOneQuotientHom K h))) :
    ∫ h, F h ∂μ = ∫ c, Φ c ∂(inducedNormOneClassMeasure K μ) := by
  let _ : MulAction Kˣ (ideleNormOne K) := mulActionUnitsIdeleNormOne K
  obtain ⟨_, _, hFD⟩ := isFundamentalDomain_unitsIdeleNormOne K μ
  rw [hFD.integral_eq_tsum'' F hF, integral_inducedNormOneClassMeasure K μ hΦ_meas]
  simp_rw [mulActionUnitsIdeleNormOne_smul]
  have hmeas_ξ : ∀ ξ : Kˣ,
      AEStronglyMeasurable (fun h ↦ F (unitEmbeddingNormOne K ξ * h))
        (μ.restrict (ideleNormOneFundamentalDomain K)) := fun ξ ↦
    (hF.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_mul_left μ (unitEmbeddingNormOne K ξ))).restrict
  have hsum_enorm :
      ∑' ξ : Kˣ, ∫⁻ h in ideleNormOneFundamentalDomain K,
        ‖F (unitEmbeddingNormOne K ξ * h)‖ₑ ∂μ ≠ ⊤ := by
    have hlt := hF.hasFiniteIntegral
    rw [HasFiniteIntegral, hFD.lintegral_eq_tsum'' (fun h ↦ ‖F h‖ₑ)] at hlt
    simp_rw [mulActionUnitsIdeleNormOne_smul] at hlt
    exact hlt.ne
  rw [← integral_tsum hmeas_ξ hsum_enorm]
  refine setIntegral_congr_fun (measurableSet_ideleNormOneFundamentalDomain K) fun h _ ↦ ?_
  exact (hsum h).tsum_eq

/-- Given a majorant `M : Kˣ → ℝ`, `fundamentalDomainDomination K M` is the function on
`GL₁(𝔸_K)¹` equal to `M ξ` on the translate `ξ · E_K¹`. -/
def fundamentalDomainDomination (M : Kˣ → ℝ) (h : ideleNormOne K) : ℝ :=
  ∑' ξ : Kˣ, (unitEmbeddingNormOne K ξ • ideleNormOneFundamentalDomain K).indicator
    (fun _ ↦ M ξ) h

omit [MeasurableSpace (ideleNormOne K)] [BorelSpace (ideleNormOne K)]
  [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- On the translate `ξ · e` (`e ∈ E_K¹`), `fundamentalDomainDomination K M` evaluates to `M ξ`. -/
theorem fundamentalDomainDomination_unitEmbeddingNormOne_mul (M : Kˣ → ℝ) (ξ : Kˣ)
    {e : ideleNormOne K} (he : e ∈ ideleNormOneFundamentalDomain K) :
    fundamentalDomainDomination K M (unitEmbeddingNormOne K ξ * e) = M ξ := by
  rw [fundamentalDomainDomination, tsum_eq_single ξ]
  · rw [Set.indicator_of_mem]
    exact ⟨e, he, rfl⟩
  · intro η hη
    rw [Set.indicator_of_notMem]
    rintro ⟨e', he', heq⟩
    have h1 : unitEmbeddingNormOne K η⁻¹ * (unitEmbeddingNormOne K ξ * e) = e' := by
      have : unitEmbeddingNormOne K η * e' = unitEmbeddingNormOne K ξ * e := heq
      rw [← this, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have h2 : unitEmbeddingNormOne K (η⁻¹ * ξ) * e ∈ ideleNormOneFundamentalDomain K := by
      rw [map_mul, mul_assoc]
      exact h1 ▸ he'
    have hinv : η⁻¹ * ξ = 1 :=
      (existsUnique_unitEmbeddingNormOne_mul_mem_fundamentalDomain K e).unique h2
        (by simpa using he)
    exact hη (inv_mul_eq_one.mp hinv)

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- `fundamentalDomainDomination K M` is Borel measurable for any `M : Kˣ → ℝ`. -/
theorem measurable_fundamentalDomainDomination (M : Kˣ → ℝ) :
    Measurable (fundamentalDomainDomination K M) := by
  refine Measurable.tsum fun ξ ↦ ?_
  have hset : MeasurableSet (unitEmbeddingNormOne K ξ • ideleNormOneFundamentalDomain K) := by
    have : unitEmbeddingNormOne K ξ • ideleNormOneFundamentalDomain K =
        (unitEmbeddingNormOne K ξ * ·) '' ideleNormOneFundamentalDomain K := rfl
    rw [this]
    exact ((Homeomorph.mulLeft (unitEmbeddingNormOne K ξ)).measurableEmbedding
      |>.measurableSet_image).mpr (measurableSet_ideleNormOneFundamentalDomain K)
  exact measurable_const.indicator hset

omit [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- **Integrability of `fundamentalDomainDomination`**: if `M : Kˣ → ℝ` is summable and nonnegative,
and `μ` is a left-invariant measure finite on compacts, then `fundamentalDomainDomination K M` is
integrable on `GL₁(𝔸_K)¹`. -/
theorem integrable_fundamentalDomainDomination (μ : Measure (ideleNormOne K))
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {M : Kˣ → ℝ} (hM_nonneg : ∀ ξ, 0 ≤ M ξ) (hM_sum : Summable M) :
    Integrable (fundamentalDomainDomination K M) μ := by
  refine integrable_ideleNormOne_of_lintegral_tsum_lt_top K μ
    (measurable_fundamentalDomainDomination K M).aestronglyMeasurable ?_
  have hcongr : ∫⁻ h in ideleNormOneFundamentalDomain K,
        ∑' ξ : Kˣ, ‖fundamentalDomainDomination K M (unitEmbeddingNormOne K ξ * h)‖ₑ ∂μ =
      ∫⁻ _ in ideleNormOneFundamentalDomain K, ∑' ξ : Kˣ, ENNReal.ofReal (M ξ) ∂μ := by
    refine setLIntegral_congr_fun (measurableSet_ideleNormOneFundamentalDomain K) fun h hh ↦ ?_
    refine tsum_congr fun ξ ↦ ?_
    rw [fundamentalDomainDomination_unitEmbeddingNormOne_mul K M ξ hh,
      Real.eNorm_eq_ofReal (hM_nonneg ξ)]
  rw [hcongr, setLIntegral_const]
  have hsum_lt : (∑' ξ : Kˣ, ENNReal.ofReal (M ξ)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hM_nonneg hM_sum]
    exact ENNReal.ofReal_lt_top
  have hvol_lt : μ (ideleNormOneFundamentalDomain K) < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure)
      (isCompact_closure_ideleNormOneFundamentalDomain K).measure_lt_top
  exact ENNReal.mul_lt_top hsum_lt hvol_lt

omit [MeasurableSpace (ideleNormOne K)] [BorelSpace (ideleNormOne K)]
  [MeasurableSpace (IdeleClassGroup.normOne K)] [BorelSpace (IdeleClassGroup.normOne K)] in
/-- **Pointwise domination on `GL₁(𝔸_K)¹` from a fundamental-domain bound**: if
`‖F (ξ · e)‖ ≤ M ξ` for all `ξ ∈ Kˣ` and `e ∈ E_K¹`, then
`‖F h‖ ≤ fundamentalDomainDomination K M h` for every `h ∈ GL₁(𝔸_K)¹`. -/
theorem norm_le_fundamentalDomainDomination {E : Type*} [NormedAddCommGroup E]
    {F : ideleNormOne K → E} {M : Kˣ → ℝ}
    (hbound : ∀ ξ : Kˣ, ∀ e ∈ ideleNormOneFundamentalDomain K,
      ‖F (unitEmbeddingNormOne K ξ * e)‖ ≤ M ξ) (h : ideleNormOne K) :
    ‖F h‖ ≤ fundamentalDomainDomination K M h := by
  obtain ⟨ξ, hξ, _⟩ := existsUnique_unitEmbeddingNormOne_mul_mem_fundamentalDomain K h
  let e : ideleNormOne K := unitEmbeddingNormOne K ξ * h
  have hh : h = unitEmbeddingNormOne K ξ⁻¹ * e := by simp [e, ← mul_assoc]
  rw [hh, fundamentalDomainDomination_unitEmbeddingNormOne_mul K M ξ⁻¹ hξ]
  exact hbound ξ⁻¹ e hξ

/-- The probability Haar measure on the compact group `C_K¹`. -/
private def probNormOneClassHaar : Measure (IdeleClassGroup.normOne K) :=
  (Measure.haar (G := IdeleClassGroup.normOne K) Set.univ)⁻¹ •
    Measure.haar (G := IdeleClassGroup.normOne K)

private instance isHaarMeasure_probNormOneClassHaar :
    (probNormOneClassHaar K).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (IsOpen.measure_ne_zero _ isOpen_univ Set.univ_nonempty))

/-- **Canonical normalized Haar measure on `GL₁(𝔸_K)¹`**: the unique Haar measure on `GL₁(𝔸_K)¹`
whose induced Haar measure on `C_K¹` is the probability Haar measure (`μ₁(C_K¹) = 1`). -/
def canonicalNormOneHaar : Measure (ideleNormOne K) :=
  Classical.choose
    (existsUnique_haarMeasure_inducedNormOneClassMeasure_eq K (probNormOneClassHaar K))

/-- `canonicalNormOneHaar K` is a Haar measure on `GL₁(𝔸_K)¹`. -/
instance isHaarMeasure_canonicalNormOneHaar :
    (canonicalNormOneHaar K).IsHaarMeasure :=
  (Classical.choose_spec
    (existsUnique_haarMeasure_inducedNormOneClassMeasure_eq K (probNormOneClassHaar K))).1.1

/-- The induced Haar measure of `canonicalNormOneHaar K` on `C_K¹` has total volume `1`. -/
theorem inducedNormOneClassMeasure_canonicalNormOneHaar_univ :
    inducedNormOneClassMeasure K (canonicalNormOneHaar K) Set.univ = 1 := by
  have hspec :=
    (Classical.choose_spec
      (existsUnique_haarMeasure_inducedNormOneClassMeasure_eq K (probNormOneClassHaar K))).1.2
  rw [canonicalNormOneHaar, hspec, probNormOneClassHaar]
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (IsOpen.measure_ne_zero _ isOpen_univ Set.univ_nonempty)
    (measure_ne_top _ _)

end NumberField.AdelicTheta
