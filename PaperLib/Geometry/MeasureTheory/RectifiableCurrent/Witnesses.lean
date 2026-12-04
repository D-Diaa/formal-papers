module

public import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Basic
public import TauCeti.Analysis.Distribution.Mass.Normal

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic
import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Mass
import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Non-Vacuity and Strict Hierarchy Witnesses for Rectifiable Currents on `ℝ²`

Explicit `[Nontrivial]` and strict hierarchy separation witnesses on `EuclideanSpace ℝ (Fin 2)`
for rectifiable, integer-multiplicity rectifiable, integral, and normal currents:

1. `Distribution.exists_ne_zero_isIntegralCurrentOn_fin_two`: the global top-degree integration
   `2`-current `⟦ℝ², e₀ ∧ e₁, 1⟧` on `⊤` is a nonzero integral `2`-current.
2. `Distribution.exists_isRectifiableCurrentOn_and_not_isIntegerRectifiableCurrentOn_fin_two`: the
   half-weighted `2`-current `(1 / 2) • ⟦ℝ², e₀ ∧ e₁, 1⟧` on `⊤` is rectifiable, but neither
   integer-multiplicity rectifiable nor integral.
3. `Distribution.exists_isNormal_and_not_isRectifiableCurrentOn_fin_two`: Lebesgue integration of
   test `0`-forms on the open unit ball `B(0, 1) ⊆ ℝ²` is a normal `0`-current that is not
   `0`-rectifiable.

## Main declarations

- `Distribution.exists_ne_zero_isIntegralCurrentOn_fin_two`
- `Distribution.exists_isRectifiableCurrentOn_and_not_isIntegerRectifiableCurrentOn_fin_two`
- `Distribution.exists_isNormal_and_not_isRectifiableCurrentOn_fin_two`
-/

@[expose] public section

open Set Filter Metric Module Topology TopologicalSpace MeasureTheory Measure
  TestFunction InnerProductSpace
open scoped ENNReal NNReal Distributions RealInnerProductSpace

namespace Distribution

section Witnesses

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: the global top-degree integration
`2`-current on `⊤` is a nonzero integral `2`-current (hence also integer-rectifiable and
rectifiable). -/
theorem exists_ne_zero_isIntegralCurrentOn_fin_two :
    ∃ T : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
        EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ,
      T ≠ 0 ∧ IsIntegralCurrentOn (k := 2) ⊤ T := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let ξ : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ exteriorPower.ιMulti ℝ 2 b
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let T := rectifiableIntegrationCurrent (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) univ ξ θ
  have hθ_loc : LocallyIntegrableOn θ
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (μHE[2].restrict univ) := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.restrict_univ]
    exact (locallyIntegrable_const 1).locallyIntegrableOn _
  have hξ_orth : ∀ᵐ x ∂μHE[2],
      x ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩ univ →
        ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
          Orthonormal ℝ v ∧ ξ x = exteriorPower.ιMulti ℝ 2 v :=
    Eventually.of_forall fun _ _ ↦ ⟨b, b.orthonormal, rfl⟩
  have hloc : LocallyIntegrableOn (fun x ↦ θ x • ξ x)
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (μHE[2].restrict univ) :=
    locallyIntegrableOn_smul_of_ae_orthonormal .univ measurable_const hξ_orth hθ_loc
  have hT_int_rect : IsIntegerRectifiableCurrentOn 2 ⊤ T :=
    ⟨univ, ξ, θ, .univ, subset_univ _,
      (MeasureTheory.IsCountableLipschitzImage.euclidean univ).countablyRectifiable,
      measurable_const, MeasureTheory.isSimpleUnitOrientationOn_univ_fin_two, measurable_const,
      hloc, Eventually.of_forall fun _ _ ↦ ⟨1, by simp [θ]⟩, rfl⟩
  have hT_eq_orient : T = (b.toBasis.orientation).integrationCurrent ⊤ := by
    ext ω; change rectifiableIntegrationCurrent ⊤ univ ξ θ ω = _
    rw [Orientation.integrationCurrent_apply_eq_integral_volume _ b rfl,
      rectifiableIntegrationCurrent_apply hloc, Opens.coe_top, univ_inter,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume, setIntegral_univ]
    simp [ξ, θ, exteriorPower.formDualEquiv_ιMulti_apply]
  have hbdry : T ∘L extDerivCLM = 0 := by
    rw [hT_eq_orient, Orientation.integrationCurrent_comp_extDerivCLM]
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hm := mass_rectifiableIntegrationCurrent (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      .univ (ξ := ξ) (θ := θ) measurable_const hξ_orth hθ_loc
    rw [show mass (rectifiableIntegrationCurrent ⊤ univ ξ θ) = 0 by change mass T = 0; simp [h0],
      Opens.coe_top, univ_inter, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hm
    have hball : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
        ∫⁻ x in (univ : Set (EuclideanSpace ℝ (Fin 2))), ‖θ x‖ₑ ∂volume := by
      simp only [θ, eNorm_one, setLIntegral_one]; exact measure_mono (subset_univ _)
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
      (nonpos_iff_eq_zero.mp (hball.trans hm.symm.le))
  exact ⟨T, hT_ne, isIntegralCurrentOn_succ_iff.mpr
    ⟨hT_int_rect, hbdry ▸ isIntegerRectifiableCurrentOn_zero 1 ⊤⟩⟩

/-- Negative `[Nontrivial]` witness separating `IsRectifiableCurrentOn` from
`IsIntegerRectifiableCurrentOn` (and `IsIntegralCurrentOn`) on `EuclideanSpace ℝ (Fin 2)`: the
half-weighted `2`-current `(1 / 2) • ⟦ℝ², e₀ ∧ e₁, 1⟧` is rectifiable on `⊤`, but neither
integer-multiplicity rectifiable nor integral. -/
theorem exists_isRectifiableCurrentOn_and_not_isIntegerRectifiableCurrentOn_fin_two :
    ∃ T : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
        EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ,
      IsRectifiableCurrentOn 2 ⊤ T ∧ ¬ IsIntegerRectifiableCurrentOn 2 ⊤ T ∧
        ¬ IsIntegralCurrentOn (k := 2) ⊤ T := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let ξ₀ : EuclideanSpace ℝ (Fin 2) → ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ exteriorPower.ιMulti ℝ 2 b
  let θ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
  let T := rectifiableIntegrationCurrent (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) univ ξ₀ θ₀
  have hθ₀_loc : LocallyIntegrableOn θ₀
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (μHE[2].restrict univ) := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.restrict_univ]
    exact (locallyIntegrable_const _).locallyIntegrableOn _
  have hξ₀_orth : ∀ᵐ x ∂μHE[2],
      x ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩ univ →
        ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
          Orthonormal ℝ v ∧ ξ₀ x = exteriorPower.ιMulti ℝ 2 v :=
    Eventually.of_forall fun _ _ ↦ ⟨b, b.orthonormal, rfl⟩
  have hrect : IsRectifiableCurrentOn 2 ⊤ T :=
    ⟨univ, ξ₀, θ₀, .univ, subset_univ _,
      (MeasureTheory.IsCountableLipschitzImage.euclidean univ).countablyRectifiable,
      measurable_const, MeasureTheory.isSimpleUnitOrientationOn_univ_fin_two, measurable_const,
      locallyIntegrableOn_smul_of_ae_orthonormal .univ measurable_const hξ₀_orth hθ₀_loc, rfl⟩
  have hnot_int : ¬ IsIntegerRectifiableCurrentOn 2 ⊤ T := by
    rintro ⟨M, ξ, θ, hMm, _, _, hξm, hξo, hθm, hloc, hint, hTeq⟩
    have hmap₀ := map_massMeasure_rectifiableIntegrationCurrent
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) .univ measurable_const hξ₀_orth hθ₀_loc
    have hmap₁ := map_massMeasure_rectifiableIntegrationCurrent
      (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) hMm hξm
      (hξo.2.mono fun _ hx hxΩM ↦ let ⟨_, v, _, hv, _, hξx⟩ := hx hxΩM; ⟨v, hv, hξx⟩)
      (locallyIntegrableOn_of_locallyIntegrableOn_smul hMm hξo hθm hloc)
    change Measure.map Subtype.val (massMeasure T) = _ at hmap₀; rw [hTeq] at hmap₀
    have hmeas_eq := hmap₀.symm.trans hmap₁
    rw [Opens.coe_top, univ_inter, univ_inter, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      Measure.restrict_univ] at hmeas_eq
    let B := ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    have hBm : MeasurableSet B := isOpen_ball.measurableSet
    have hhalf : ‖(1 / 2 : ℝ)‖ₑ = 1 / 2 := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hnull {S : Set (EuclideanSpace ℝ (Fin 2))} (hSm : MeasurableSet S)
        (h0 : ∫⁻ x in S ∩ M, ‖θ x‖ₑ ∂volume = 0) : volume S = 0 := by
      have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ S) hmeas_eq
      dsimp only [θ₀] at h1
      rw [withDensity_apply _ hSm, withDensity_apply _ hSm, Measure.restrict_restrict hSm, h0,
        setLIntegral_const, hhalf] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    have hBM_zero : volume (B \ M) = 0 := hnull (hBm.diff hMm)
      (by rw [show (B \ M) ∩ M = ∅ by ext x; simp, Measure.restrict_empty, lintegral_zero_measure])
    let Z : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ (M ∩ {x | θ x = 0})
    have hZm : MeasurableSet Z := hBm.inter (hMm.inter (hθm (measurableSet_singleton 0)))
    have hZ_zero : volume Z = 0 := hnull hZm (nonpos_iff_eq_zero.mp
      ((setLIntegral_mono' (hZm.inter hMm) fun x hx ↦ by
        simp [show θ x = 0 from hx.1.2.2]).trans_eq lintegral_zero))
    let Pset : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ (M ∩ {x | θ x ≠ 0})
    have hPm : MeasurableSet Pset := hBm.inter (hMm.inter (hθm (measurableSet_singleton 0)).compl)
    have hcov : B ⊆ (B \ M) ∪ Z ∪ Pset := fun x hxB ↦ by
      by_cases hxM : x ∈ M
      · by_cases hx0 : θ x = 0
        · exact Or.inl (Or.inr ⟨hxB, hxM, hx0⟩)
        · exact Or.inr ⟨hxB, hxM, hx0⟩
      · exact Or.inl (Or.inl ⟨hxB, hxM⟩)
    have hB_le_P : volume B ≤ volume Pset := calc
      volume B ≤ volume ((B \ M) ∪ Z) + volume Pset :=
        (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ (volume (B \ M) + volume Z) + volume Pset := add_le_add (measure_union_le _ _) le_rfl
      _ = volume Pset := by rw [hBM_zero, hZ_zero, zero_add, zero_add]
    have hae_ge_one : ∀ᵐ x ∂(volume.restrict (B ∩ M)), x ∈ Pset → (1 : ℝ≥0∞) ≤ ‖θ x‖ₑ := by
      rw [ae_restrict_iff' (hBm.inter hMm)]
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hint
      filter_upwards [hint] with x hx _ hxP
      obtain ⟨z, hz⟩ := hx hxP.2.1
      have hz0 : z ≠ 0 := by intro rfl; exact hxP.2.2 (by simpa using hz)
      have h1 : (1 : ℝ) ≤ |θ x| := by rw [hz, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.one_le_ofReal]
    have h_eval_B := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ B) hmeas_eq
    dsimp only [θ₀] at h_eval_B
    rw [withDensity_apply _ hBm, withDensity_apply _ hBm, Measure.restrict_restrict hBm,
      setLIntegral_const, hhalf] at h_eval_B
    have hsub : Pset ⊆ B ∩ M := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
    have hge : volume B ≤ ∫⁻ x in B ∩ M, ‖θ x‖ₑ ∂volume := calc
      volume B ≤ volume Pset := hB_le_P
      _ = ∫⁻ x in B ∩ M, Pset.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume := by
          rw [lintegral_indicator hPm, Measure.restrict_restrict hPm, inter_eq_left.mpr hsub,
            lintegral_one, Measure.restrict_apply .univ, univ_inter]
      _ ≤ ∫⁻ x in B ∩ M, ‖θ x‖ₑ ∂volume := lintegral_mono_ae (hae_ge_one.mono fun x hx ↦ by
          by_cases hxP : x ∈ Pset <;> simp [hxP, hx])
    rw [← h_eval_B] at hge
    have hbad : (1 : ℝ≥0∞) ≤ 1 / 2 :=
      (ENNReal.mul_le_mul_iff_left
        (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
        measure_ball_lt_top.ne).mp (by simpa only [one_mul] using hge)
    norm_num at hbad
  exact ⟨T, hrect, hnot_int, fun hint ↦ hnot_int hint.isIntegerRectifiableCurrentOn⟩

/-- Negative `[Nontrivial]` witness separating normal `0`-currents from `IsRectifiableCurrentOn` on
`EuclideanSpace ℝ (Fin 2)`: integrating test `0`-forms against `volume` on the open unit ball gives
a normal `0`-current that is not `0`-rectifiable. -/
theorem exists_isNormal_and_not_isRectifiableCurrentOn_fin_two :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ T : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ,
      IsNormal T ∧ ¬ IsRectifiableCurrentOn 0 Ω T := by
  intro Ω
  let B_pair : (EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.mul ℝ ℝ ∘L ContinuousAlternatingMap.apply ℝ _ ℝ ![]
  let T : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    integralAgainstBilinCLM B_pair volume (fun _ ↦ (1 : ℝ))
  have hT_apply (ω : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ)) :
      T ω = ∫ x, ω x ![] ∂volume := by
    rw [integralAgainstBilinCLM_eq_integral ((locallyIntegrable_const 1).locallyIntegrableOn _)]
    simp [B_pair]
  have hlocal_le (U : Set (EuclideanSpace ℝ (Fin 2))) : localMass T U ≤ volume U := by
    refine localMass_le_iff.mpr fun ω hωU hω1 ↦ ?_
    rw [hT_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hωU h)]]
    calc ‖∫ x in U, ω x ![] ∂volume‖ₑ
        ≤ ∫⁻ x in U, ‖ω x ![]‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in U, 1 ∂volume := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact ((ω x).le_opNorm ![]).trans (by simpa using hω1 x)
      _ = volume U := by simp
  have hT_normal : IsNormal T := by
    have hle : mass T ≤ volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [← localMass_eq_mass_of_subset (Subset.rfl : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ _)]
      exact hlocal_le _
    exact isNormal_finZero_iff.mpr (ne_top_of_le_ne_top measure_ball_lt_top.ne hle)
  refine ⟨T, hT_normal, ?_⟩
  rintro ⟨M, ξ, θ, hMm, _, hMr, hξm, hξo, hθm, hloc, hTeq⟩
  have hvolM : volume M = 0 := volume_eq_zero_of_countablyRectifiable_of_lt_finrank
    (by rw [finrank_euclideanSpace_fin]; decide) hMr
  have hfin : HasLocallyFiniteMass T := hT_normal.isLocallyNormal.hasLocallyFiniteMass
  have hmap := map_massMeasure_rectifiableIntegrationCurrent Ω hMm hξm
    (hξo.2.mono fun _ hx hxΩM ↦ let ⟨_, v, _, hv, _, hξx⟩ := hx hxΩM; ⟨v, hv, hξx⟩)
    (locallyIntegrableOn_of_locallyIntegrableOn_smul hMm hξo hθm hloc)
  rw [← hTeq] at hmap
  have hMc_zero : massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' Mᶜ) = 0 := by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Mᶜ) hmap
    rw [Measure.map_apply measurable_subtype_coe hMm.compl, withDensity_apply _ hMm.compl,
      Measure.restrict_restrict hMm.compl] at h1
    simpa [show Mᶜ ∩ ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ M) = ∅ by ext x; simp; tauto] using h1
  let B := ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let K₀ := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  have hK₀c : IsCompact K₀ := isCompact_closedBall 0 _
  have hK₀_pos : 0 < volume K₀ := measure_closedBall_pos volume 0 (by norm_num)
  have hK₀_le_localMass : volume K₀ ≤ localMass T B := by
    obtain ⟨ψ, hψ01, hψ1, hψB⟩ := exists_cutoff_tsupport_subset (Ω := Ω) (n := ⊤)
      hK₀c isOpen_ball (closedBall_subset_ball (by norm_num)) Subset.rfl
    let c₀ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 0) 1
    let ω : 𝓓(Ω, EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ) :=
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ c₀) ψ
    have hωB : tsupport ω ⊆ B := by
      rw [show (ω : EuclideanSpace ℝ (Fin 2) → _) = fun x ↦ ψ x • c₀ from rfl]
      exact (tsupport_smul_subset_left _ _).trans hψB
    have hω1 (x : EuclideanSpace ℝ (Fin 2)) : ‖ω x‖ ≤ 1 := by
      change ‖ψ x • c₀‖ ≤ 1; rw [norm_smul, Real.norm_of_nonneg (hψ01 x).1]
      exact (mul_le_mul (hψ01 x).2 (c₀.opNorm_le_bound zero_le_one fun _ ↦ by simp [c₀])
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hTω_ge : volume.real K₀ ≤ T ω := by
      rw [hT_apply]; simp_rw [show ∀ x, ω x ![] = ψ x by intro x; simp [ω, c₀]]
      calc volume.real K₀ = ∫ x, K₀.indicator (fun _ ↦ (1 : ℝ)) x ∂volume := by
              rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const,
                smul_eq_mul, mul_one]
        _ ≤ ∫ x, ψ x ∂volume := integral_mono
              ((integrableOn_const hK₀c.measure_lt_top.ne).integrable_indicator
                isClosed_closedBall.measurableSet)
              (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport) fun x ↦ by
              by_cases hxK : x ∈ K₀
              · rw [indicator_of_mem hxK, hψ1.self_of_nhdsSet x hxK]
              · rw [indicator_of_notMem hxK]; exact (hψ01 x).1
    have hle_enorm : ENNReal.ofReal (T ω) ≤ ‖T ω‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [(ENNReal.ofReal_toReal hK₀c.measure_lt_top.ne).symm]
    exact (ENNReal.ofReal_le_ofReal hTω_ge).trans (hle_enorm.trans (enorm_le_localMass hωB hω1))
  have h_univ_eq : massMeasure T univ =
      massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' M) := by
    have hadd := measure_add_measure_compl (μ := massMeasure T)
      (hMm.preimage measurable_subtype_coe)
    rw [show ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' M)ᶜ =
      (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' Mᶜ from rfl, hMc_zero, add_zero] at hadd
    exact hadd.symm
  have : (volume : Measure (EuclideanSpace ℝ (Fin 2))).OuterRegular := inferInstance
  obtain ⟨U₀, hMU₀, hU₀_open, hU₀_lt⟩ := M.exists_isOpen_lt_of_lt (volume K₀ / 2)
    (by rw [hvolM]; exact ENNReal.div_pos hK₀_pos.ne' (by norm_num))
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := U₀ ∩ B
  have hcontra : volume K₀ < volume K₀ / 2 := calc
    volume K₀ ≤ localMass T B := hK₀_le_localMass
    _ = massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' B) :=
        (massMeasure_preimage_coe hfin isOpen_ball).symm
    _ = massMeasure T univ := by congr 1; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    _ = massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' M) := h_univ_eq
    _ ≤ massMeasure T ((Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) ⁻¹' U₁) :=
        measure_mono fun x hx ↦ ⟨hMU₀ hx, x.2⟩
    _ = localMass T U₁ := massMeasure_preimage_coe hfin (hU₀_open.inter isOpen_ball)
    _ ≤ volume U₁ := hlocal_le U₁
    _ ≤ volume U₀ := measure_mono inter_subset_left
    _ < volume K₀ / 2 := hU₀_lt
  exact (ENNReal.half_lt_self hK₀_pos.ne' hK₀c.measure_lt_top.ne).not_gt hcontra

end Witnesses

end Distribution
