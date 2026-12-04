module

public import PaperLib.Dynamics.Flow.SpecialSemiflow
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyMonodromy
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzySymplectic
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Iteration
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.RauzyClass

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CanonicalMeasure
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.MasurVeechProof
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.OseledetsFiltration
import PaperLib.Dynamics.Teichmuller.ParabolicEquidistribution
import PaperLib.MeasureTheory.Constructions.OpenSection
import PaperLib.Meta.Megatheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Eskin–Mirzakhani–Mohammadi, Masur–Veech, and Forni–Avila–Viana Rigidity Corollaries

Topological helpers on `Dynamics.unitAreaLocus A`, companion EMM orbit-closure countability and
canonical-measure corollaries on `Dynamics.IsAbelianStratum`, genus-$1$ base/sharpness witnesses,
Masur–Veech geodesic strong mixing, the canonical forward Rauzy–Veech suspension semiflow and
Kontsevich–Zorich cocycle on `Dynamics.ietSymplecticSpace π`, and the Forni–Avila–Viana
Kontsevich–Zorich simplicity theorem under standard Lean axioms.

## Main declarations

- `PaperLib.Dynamics.continuousSMul_unitAreaLocus`, `locallyCompactSpace_unitAreaLocus`,
  `polishSpace_unitAreaLocus`: topological helpers on `Dynamics.unitAreaLocus A`.
- `PaperLib.Dynamics.eskinMirzakhaniMohammadi_countable_orbitClosures`,
  `eskinMirzakhaniMohammadi_uniqueCanonicalMeasure`, `masurVeech_geodesicFlow_strongMixing`:
  EMM orbit-closure countability, canonical measure uniqueness/ergodicity, and geodesic mixing.
- `PaperLib.Dynamics.countable_orbitClosures_unitAreaTorusStratum`,
  `not_countable_orbitClosures_torusPeriodCone`: genus-$1$ base/sharpness witnesses.
- `PaperLib.Dynamics.rvStepRoof`, `rvStepCount`, `rvSuspensionSemiflow`,
  `rvKontsevichZorichEquiv`, `rvKontsevichZorichMap`: canonical forward Rauzy–Veech suspension
  semiflow and Kontsevich–Zorich symplectic cocycle.
- `PaperLib.Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum`: Forni–Avila–Viana
  Kontsevich–Zorich simplicity along `rvKontsevichZorichMap` and return monodromies.

## References

- Eskin–Mirzakhani–Mohammadi, *Ann. of Math.* (2) **182** (2015), 673–721,
  `doi:10.4007/annals.2015.182.2.7`.
- Eskin–Mirzakhani, *Publ. Math. Inst. Hautes Études Sci.* **127** (2018), 95–324,
  `doi:10.1007/s10240-018-0099-2`.
- Masur, *Ann. of Math.* (2) **115** (1982), 169–200; Veech, *Ann. of Math.* (2) **115** (1982),
  201–242 & **124** (1986), 441–530.
- Forni, *Ann. of Math.* (2) **155** (2002), 1–103, `doi:10.2307/3062150`; Avila–Viana, *Acta Math.*
  **198** (2007), 1–56, `doi:10.1007/s11511-007-0012-1`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology _root_.Dynamics
open scoped _root_.Dynamics ENNReal MatrixGroups

namespace PaperLib.Dynamics

/-! ### 1. Topological helpers on `unitAreaLocus A` (under standard Lean axioms) -/

section StratumHelpers

/-- Continuity of the $\mathrm{SL}_2(\mathbb{R})$ action on `Dynamics.unitAreaLocus A` induced by
a continuous `A`-invariant $\mathrm{SL}_2(\mathbb{R})$ action on `X`. -/
theorem continuousSMul_unitAreaLocus {X : Type*} [TopologicalSpace X]
    [MulAction SL(2, ℝ) X] [ContinuousSMul SL(2, ℝ) X]
    (A : X → ℝ) (hA_inv : ∀ (B : SL(2, ℝ)) (x : X), A (B • x) = A x) :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) := unitAreaSpecialLinearAct A hA_inv
    ContinuousSMul SL(2, ℝ) (unitAreaLocus A) := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) := unitAreaSpecialLinearAct A hA_inv
  exact ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- Local compactness of `Dynamics.unitAreaLocus A` when `A : X → ℝ` is continuous on a locally
compact space `X`. -/
theorem locallyCompactSpace_unitAreaLocus {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (A : X → ℝ) (hA_cont : Continuous A) :
    LocallyCompactSpace (unitAreaLocus A) :=
  (isClosed_singleton.preimage hA_cont).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- Polish space structure on `Dynamics.unitAreaLocus A` when `A : X → ℝ` is continuous on a
locally compact, Hausdorff, second-countable space `X`. -/
theorem polishSpace_unitAreaLocus {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (A : X → ℝ) (hA_cont : Continuous A) :
    PolishSpace (unitAreaLocus A) := by
  have _ : LocallyCompactSpace (unitAreaLocus A) := locallyCompactSpace_unitAreaLocus A hA_cont
  exact TopologicalSpace.polishSpace_of_locallyCompact_secondCountable (unitAreaLocus A)

end StratumHelpers

section OrbitClosureCountabilityHelpers

private def glIntVecEquiv {d : ℕ} (γ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun v := (γ.map (Int.castRingHom ℝ)).1.mulVec v
  invFun v := (γ⁻¹.map (Int.castRingHom ℝ)).1.mulVec v
  left_inv v := by
    have h := congrArg Units.val (map_mul (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)) γ⁻¹ γ)
    rw [inv_mul_cancel, map_one, Units.val_mul, Units.val_one] at h
    dsimp only; rw [Matrix.mulVec_mulVec, ← h, Matrix.one_mulVec]
  right_inv v := by
    have h := congrArg Units.val (map_mul (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)) γ γ⁻¹)
    rw [mul_inv_cancel, map_one, Units.val_mul, Units.val_one] at h
    dsimp only; rw [Matrix.mulVec_mulVec, ← h, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _

private lemma finrank_lt_of_proper_orbitClosure {d : ℕ} {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {x : unitAreaLocus A} {N : Set (unitAreaLocus A)} {ν : Measure (unitAreaLocus A)}
    (hN : IsAffineInvariantSubmanifold d A N) (hν : IsAffineInvariantMeasure d A ν)
    (hsupp : let _ := unitAreaSpecialLinearAct A hpm.area_sl2_invariant
      ν.support = closure (MulAction.orbit SL(2, ℝ) x))
    (hssub : N ⊂ ν.support) {mN mν : ℕ}
    (hN_charts : ∀ q ∈ radialConeMap A '' (Set.univ ×ˢ N),
      ∃ e ∈ atlas (PeriodSpace d) X, q ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = mN) ∧ IsOpen U ∧ q ∈ U ∧ U ⊆ e.source ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ N)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)))
    (hν_charts : ∀ q ∈ radialConeMap A '' (Set.univ ×ˢ ν.support),
      ∃ e ∈ atlas (PeriodSpace d) X, q ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X) (c : Fin k → ℝ≥0∞)
          (μV : (j : Fin k) → Measure (complexifiedSubspace (V j))),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = mν) ∧ IsOpen U ∧ q ∈ U ∧ U ⊆ e.source ∧
          (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν.support)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) ∧
          Measure.map e ((homogeneousConeMeasure A mν ν).restrict U) =
            ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) :
    mN < mν := by
  let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hνN0 :=
    measure_eq_zero_of_isAffineInvariantSubmanifold_ssubset_orbitClosure hN hν hsupp hssub
  let CN : Set X := radialConeMap A '' (Set.univ ×ˢ N)
  let CM : Set X := radialConeMap A '' (Set.univ ×ˢ ν.support)
  have hCN_sub_CM : CN ⊆ CM := Set.image_mono (Set.prod_mono_right hssub.subset)
  have hCN_meas : MeasurableSet CN := ((isClosed_univ.prod hN.2.1).preimage
    (radialConeHomeomorph A).symm.continuous).measurableSet.congr
    ((radialConeHomeomorph A).toEquiv.image_eq_preimage_symm (Set.univ ×ˢ N)).symm
  have hconeN0 : homogeneousConeMeasure A mν ν CN = 0 := by
    have hmeas : Measurable (radialConeMap A) := (radialConeHomeomorph A).continuous.measurable
    rw [homogeneousConeMeasure_def, Measure.map_apply hmeas hCN_meas,
      show radialConeMap A ⁻¹' CN = Set.univ ×ˢ N from
        Set.preimage_image_eq _ (radialConeHomeomorph A).injective,
      Measure.prod_prod, hνN0, mul_zero]
  obtain ⟨y₀, hy₀N⟩ := hN.1
  have hy₀CN : (y₀ : X) ∈ CN := ⟨(1, y₀), ⟨trivial, hy₀N⟩, by rw [radialConeMap_apply, one_smul]⟩
  obtain ⟨e₁, he₁, hy₀e₁, k₁, V₁, U₁, _, hV₁dim, hU₁open, hy₀U₁, hU₁sub, hEq₁⟩ := hN_charts _ hy₀CN
  obtain ⟨e₂, he₂, hy₀e₂, k₂, V₂, U₂, c₂, μV₂, _, hV₂dim, hU₂open, hy₀U₂, hU₂sub, hc₂, hEq₂,
    hmeas₂⟩ := hν_charts _ (hCN_sub_CM hy₀CN)
  obtain ⟨Utr, γ, hUtr_open, hy₀Utr, _, hγ_eq⟩ :=
    hpm.integral_transitions e₁ e₂ he₁ he₂ (y₀ : X) ⟨hy₀e₁, hy₀e₂⟩
  let W : Set X := U₁ ∩ U₂ ∩ Utr
  have hW_open : IsOpen W := (hU₁open.inter hU₂open).inter hUtr_open
  have hW_sube₂ : W ⊆ e₂.source := fun _ hp ↦ hU₂sub hp.1.2
  let V₁' : Fin k₁ → Submodule ℝ (Fin d → ℝ) := fun j ↦ (V₁ j).map (glIntVecEquiv γ).toLinearMap
  have hV₁'dim : ∀ j, Module.finrank ℝ (V₁' j) = mN :=
    fun j ↦ (LinearEquiv.finrank_map_eq _ _).trans (hV₁dim j)
  have hEqW₁ : e₂ '' (W ∩ CN) =
      e₂ '' W ∩ ⋃ j : Fin k₁, (complexifiedSubspace (V₁' j) : Set (PeriodSpace d)) := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨hpW, hpCN⟩, rfl⟩
      have hep₁ : e₁ p ∈ e₁ '' (U₁ ∩ CN) := ⟨p, ⟨hpW.1.1, hpCN⟩, rfl⟩
      rw [hEq₁] at hep₁; rcases mem_iUnion.mp hep₁.2 with ⟨j, hj⟩
      refine ⟨⟨p, hpW, rfl⟩, mem_iUnion.mpr ⟨j, ?_⟩⟩
      rw [hγ_eq p hpW.2]; exact ⟨⟨_, hj.1, rfl⟩, ⟨_, hj.2, rfl⟩⟩
    · rintro ⟨⟨p, hpW, rfl⟩, hzU⟩
      rcases mem_iUnion.mp hzU with ⟨j, hj⟩; rw [hγ_eq p hpW.2] at hj
      have hep₁ : e₁ p ∈ e₁ '' (U₁ ∩ CN) := by
        rw [hEq₁]; exact ⟨⟨p, hpW.1.1, rfl⟩, mem_iUnion.mpr ⟨j,
          (let ⟨_, hv, he⟩ := hj.1; (glIntVecEquiv γ).injective he ▸ hv),
          (let ⟨_, hv, he⟩ := hj.2; (glIntVecEquiv γ).injective he ▸ hv)⟩⟩
      rcases hep₁ with ⟨p', ⟨hp'U₁, hp'CN⟩, hpeq⟩
      exact ⟨p, ⟨hpW, e₁.injOn (hU₁sub hp'U₁) (hU₁sub hpW.1.1) hpeq ▸ hp'CN⟩, rfl⟩
  have hEqW₂ : e₂ '' (W ∩ CM) =
      e₂ '' W ∩ ⋃ j : Fin k₂, (complexifiedSubspace (V₂ j) : Set (PeriodSpace d)) := by
    ext z; constructor
    · rintro ⟨p, ⟨hpW, hpCM⟩, rfl⟩
      have h2 : e₂ p ∈ e₂ '' (U₂ ∩ CM) := ⟨p, ⟨hpW.1.2, hpCM⟩, rfl⟩
      rw [hEq₂] at h2; exact ⟨⟨p, hpW, rfl⟩, h2.2⟩
    · rintro ⟨⟨p, hpW, rfl⟩, hzU⟩
      have h2 : e₂ p ∈ e₂ '' (U₂ ∩ CM) := by rw [hEq₂]; exact ⟨⟨p, hpW.1.2, rfl⟩, hzU⟩
      rcases h2 with ⟨p', ⟨hp'U₂, hp'CM⟩, hpeq⟩
      exact ⟨p, ⟨hpW, e₂.injOn (hU₂sub hp'U₂) (hU₂sub hpW.1.2) hpeq ▸ hp'CM⟩, rfl⟩
  have hO_open : IsOpen (e₂ '' W) := (e₂.isOpen_image_iff_of_subset_source hW_sube₂).mpr hW_open
  have hy₀_img : e₂ (y₀ : X) ∈ e₂ '' (W ∩ CN) := ⟨y₀, ⟨⟨⟨hy₀U₁, hy₀U₂⟩, hy₀Utr⟩, hy₀CN⟩, rfl⟩
  rw [hEqW₁] at hy₀_img; rcases mem_iUnion.mp hy₀_img.2 with ⟨j₁, hj₁⟩
  let E₁ := complexifiedSubspace (V₁' j₁)
  have hO₁_sub : (Subtype.val ⁻¹' (e₂ '' W) : Set E₁) ⊆ ⋃ j₂ : Fin k₂,
      ((complexifiedSubspace (V₂ j₂)).comap E₁.subtype : Set E₁) := fun u hu ↦ by
    have hu1 : (u : PeriodSpace d) ∈ e₂ '' (W ∩ CN) := by
      rw [hEqW₁]; exact ⟨hu, mem_iUnion.mpr ⟨j₁, u.2⟩⟩
    have hu2 := Set.image_mono (Set.inter_subset_inter_right W hCN_sub_CM) hu1
    rw [hEqW₂] at hu2; rcases mem_iUnion.mp hu2.2 with ⟨j₂, hj₂⟩; exact mem_iUnion.mpr ⟨j₂, hj₂⟩
  obtain ⟨j₂, hj₂_top⟩ : ∃ j₂ : Fin k₂, (complexifiedSubspace (V₂ j₂)).comap E₁.subtype = ⊤ := by
    by_contra hall; push Not at hall
    exact ((hO_open.preimage continuous_subtype_val).measure_pos (Measure.addHaar : Measure E₁)
      ⟨⟨e₂ (y₀ : X), hj₁⟩, hy₀_img.1⟩).ne' (measure_mono_null hO₁_sub
      (measure_iUnion_null fun j₂ ↦ Measure.addHaar_submodule Measure.addHaar _ (hall j₂)))
  have hle : V₁' j₁ ≤ V₂ j₂ := fun v hv ↦
    (hj₂_top ▸ (Submodule.mem_top : (⟨(v, 0), hv, (V₁' j₁).zero_mem⟩ : E₁) ∈ ⊤)).1
  refine lt_of_le_of_ne
    (by rw [← hV₁'dim j₁, ← hV₂dim j₂]; exact Submodule.finrank_mono hle) fun hmeq ↦ ?_
  have hVeq : V₁' j₁ = V₂ j₂ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hV₁'dim j₁, hV₂dim j₂, hmeq])
  let S : Set (PeriodSpace d) := e₂ '' (W ∩ CN)
  have hS_meas : MeasurableSet S := by
    rw [show S = _ from hEqW₁]; exact hO_open.measurableSet.inter (MeasurableSet.iUnion fun j ↦
      (Submodule.isClosed_of_finiteDimensional (complexifiedSubspace (V₁' j))).measurableSet)
  have hmap_zero : Measure.map e₂ ((homogeneousConeMeasure A mν ν).restrict U₂) S = 0 := by
    rw [Measure.map_apply_of_aemeasurable ((e₂.continuousOn.mono hU₂sub).aemeasurable
      hU₂open.measurableSet) hS_meas, Measure.restrict_apply' hU₂open.measurableSet]
    exact measure_mono_null (fun p ⟨⟨p', ⟨hp'W, hp'CN⟩, hpeq⟩, hpU₂⟩ ↦
      (e₂.injOn (hW_sube₂ hp'W) (hU₂sub hpU₂) hpeq) ▸ hp'CN) hconeN0
  rw [hmeas₂, sum_apply] at hmap_zero
  have hμ_zero := (mul_eq_zero.mp <| by
    simpa [smul_apply, smul_eq_mul] using
      (Finset.sum_eq_zero_iff.mp hmap_zero) j₂ (Finset.mem_univ j₂)).resolve_left (hc₂ j₂).1
  rw [Measure.restrict_apply hS_meas, Measure.map_apply continuous_subtype_val.measurable
      (hS_meas.inter ((e₂.isOpen_image_iff_of_subset_source hU₂sub).mpr hU₂open).measurableSet)]
    at hμ_zero
  have _ : (μV₂ j₂).IsAddHaarMeasure := (hc₂ j₂).2.2
  refine ((hO_open.preimage continuous_subtype_val).measure_pos (μV₂ j₂)
    ⟨⟨e₂ (y₀ : X), hVeq ▸ hj₁⟩, hy₀_img.1⟩).ne' (measure_mono_null (fun u hu ↦ ?_) hμ_zero)
  refine ⟨?_, Set.image_mono (show W ⊆ U₂ from fun _ hp ↦ hp.1.2) hu⟩
  change (u : PeriodSpace d) ∈ e₂ '' (W ∩ CN)
  rw [hEqW₁]; exact ⟨hu, mem_iUnion.mpr ⟨j₁, hVeq.symm ▸ u.2⟩⟩

private lemma sl2_orbit_closure_smul_mem {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y]
    [ContinuousSMul SL(2, ℝ) Y] {z w : Y} (hw : w ∈ closure (MulAction.orbit SL(2, ℝ) z))
    (g' : SL(2, ℝ)) : g' • w ∈ closure (MulAction.orbit SL(2, ℝ) z) :=
  closure_minimal (by rintro _ ⟨h', rfl⟩; exact subset_closure ⟨g' * h', mul_smul g' h' z⟩)
    (isClosed_closure.preimage (continuous_const_smul g')) hw

private lemma parabolicOrbitAverage_eq_zero_of_invariant {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [MulAction SL(2, ℝ) Y]
    {N : Set Y} (hN_inv : ∀ (g : SL(2, ℝ)) (z : Y), z ∈ N → g • z ∈ N)
    {ψ : Y →ᵇ ℝ} (hψ_zero : ∀ z ∈ N, ψ z = 0) {z : Y} (hz : z ∈ N) (S₀ T : ℝ) :
    parabolicOrbitAverage z S₀ T ψ = 0 := by
  have hz0 : ∀ x s : ℝ, ψ ((sl2Geodesic x * sl2UpperHorocycle s) • z) = 0 :=
    fun x s ↦ hψ_zero _ (hN_inv _ z hz)
  rw [parabolicOrbitAverage_eq]; simp [hz0]

end OrbitClosureCountabilityHelpers

/-! ### 2. Companion EMM, torus base/sharpness, and Masur–Veech corollaries -/

section CompanionEMMCorollaries

variable (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
  (A : X → ℝ) [hS : IsAbelianStratum g κ A]

/-- **EMM Countability of Orbit Closures** (A. Eskin, M. Mirzakhani, and A. Mohammadi,
*Isolation, equidistribution, and orbit closures for the $\mathrm{SL}(2, \mathbb{R})$ action on
moduli space*, Ann. of Math. (2) **182** (2015), no. 2, 673–721,
`doi:10.4007/annals.2015.182.2.7`, Theorem 2.3): on any canonical Abelian differential stratum
`Dynamics.IsAbelianStratum g κ A`, there are at most countably many distinct
$\mathrm{SL}_2(\mathbb{R})$-orbit closures in `Dynamics.unitAreaLocus A`.
Deduced from `eskinMirzakhaniMohammadi_uniformParabolicEquidistribution` and Masur–Veech
$\mathrm{SL}_2(\mathbb{R})$-ergodicity. -/
@[megatheorem_corollary]
theorem eskinMirzakhaniMohammadi_countable_orbitClosures :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ({M : Set (unitAreaLocus A) | ∃ x : unitAreaLocus A,
      M = closure (MulAction.orbit SL(2, ℝ) x)}).Countable := by
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    continuousSMul_unitAreaLocus A hS.periodManifold.area_sl2_invariant
  have _ : LocallyCompactSpace (unitAreaLocus A) :=
    locallyCompactSpace_unitAreaLocus A hS.periodManifold.isQuadraticConeScaling.continuous_area
  have _ : PolishSpace (unitAreaLocus A) :=
    polishSpace_unitAreaLocus A hS.periodManifold.isQuadraticConeScaling.continuous_area
  by_cases hne : Nonempty (unitAreaLocus A)
  · have _ : Nonempty (unitAreaLocus A) := hne
    obtain ⟨ψ, hsep⟩ : ∃ ψ : ℕ × ℕ → (unitAreaLocus A →ᵇ ℝ),
        ∀ (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
          {N : Set (unitAreaLocus A)}, IsClosed N → N ⊂ ν.support →
          ∃ p : ℕ × ℕ, 0 < ∫ z, ψ p z ∂ν ∧ ∀ z ∈ N, ψ p z = 0 := by
      let _ : MetricSpace (unitAreaLocus A) := TopologicalSpace.metrizableSpaceMetric _
      obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq (unitAreaLocus A)
      have h01 : ∀ (p : ℕ × ℕ) (z : unitAreaLocus A),
          0 ≤ max (0 : ℝ) (1 - ((p.2 : ℝ) + 1) * dist z (u p.1)) ∧
          max (0 : ℝ) (1 - ((p.2 : ℝ) + 1) * dist z (u p.1)) ≤ 1 := fun p z ↦
        ⟨le_max_left _ _,
          max_le zero_le_one (by nlinarith [dist_nonneg (x := z) (y := u p.1)])⟩
      let ψ : ℕ × ℕ → (unitAreaLocus A →ᵇ ℝ) := fun p ↦ BoundedContinuousFunction.mkOfBound
        ⟨fun z ↦ max 0 (1 - ((p.2 : ℝ) + 1) * dist z (u p.1)), continuous_const.max
          (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))⟩
        1 fun z₁ z₂ ↦ by
          rw [Real.dist_eq]
          change |max 0 (1 - ((p.2 : ℝ) + 1) * dist z₁ (u p.1)) -
            max 0 (1 - ((p.2 : ℝ) + 1) * dist z₂ (u p.1))| ≤ 1
          exact abs_sub_le_iff.mpr
            ⟨by linarith [h01 p z₁, h01 p z₂], by linarith [h01 p z₁, h01 p z₂]⟩
      refine ⟨ψ, fun ν _ N hN_closed hN_ssub ↦ ?_⟩
      obtain ⟨w, hw_supp, hw_notN⟩ := Set.exists_of_ssubset hN_ssub
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hN_closed.isOpen_compl w hw_notN
      obtain ⟨q, hq⟩ := exists_nat_gt (2 / δ); have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hr_lt : 2 * (((q : ℝ) + 1)⁻¹) < δ := by
        rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hq_pos]
        linarith [(div_lt_iff₀ hδ_pos).mp (lt_trans hq (lt_add_one (q : ℝ)))]
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hu_dense w ((q : ℝ) + 1)⁻¹ (inv_pos.mpr hq_pos)
      refine ⟨(n, q), ?_, fun z hzN ↦ max_eq_left ?_⟩
      · have hψw_pos : 0 < ψ (n, q) w := lt_max_of_lt_right <| by
          have h1 := mul_lt_mul_of_pos_left hn hq_pos; rw [mul_inv_cancel₀ hq_pos.ne'] at h1
          linarith
        let c0 := ψ (n, q) w / 2; let V := {z : unitAreaLocus A | c0 < ψ (n, q) z}
        have hV_open : IsOpen V := isOpen_lt continuous_const (ψ (n, q)).continuous
        have hνV_pos : 0 < ν V :=
          (Measure.mem_support_iff_forall w).mp hw_supp V (hV_open.mem_nhds (half_lt_self hψw_pos))
        refine lt_of_lt_of_le (mul_pos (half_pos hψw_pos)
          (ENNReal.toReal_pos hνV_pos.ne' (measure_ne_top ν V))) ?_
        calc c0 * (ν V).toReal = ∫ _ in V, c0 ∂ν := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
          _ ≤ ∫ z in V, ψ (n, q) z ∂ν := setIntegral_mono_on
              (integrableOn_const (hs := measure_ne_top ν V))
              ((ψ (n, q)).integrable ν).integrableOn hV_open.measurableSet fun _ hz ↦ le_of_lt hz
          _ ≤ ∫ z, ψ (n, q) z ∂ν := setIntegral_le_integral ((ψ (n, q)).integrable ν)
              (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _)
      · have hzw : δ ≤ dist z w := by by_contra hlt; exact hball_sub (not_le.mp hlt) hzN
        have hzu : ((q : ℝ) + 1)⁻¹ ≤ dist z (u n) := by
          have htri := dist_triangle z (u n) w; rw [dist_comm (u n) w] at htri; linarith
        have h1 := mul_le_mul_of_nonneg_left hzu hq_pos.le
        rw [mul_inv_cancel₀ hq_pos.ne'] at h1; linarith
    have hind : ∀ k : ℕ, ∀ x₀ : unitAreaLocus A,
        (∃ (ν : Measure (unitAreaLocus A)) (mν : ℕ),
          IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
          ν.support = closure (MulAction.orbit SL(2, ℝ) x₀) ∧ mν ≤ k ∧
          ∀ q ∈ radialConeMap A '' (Set.univ ×ˢ ν.support),
            ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, q ∈ e.source ∧
              ∃ (l : ℕ) (V : Fin l → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (U : Set X)
                (c : Fin l → ℝ≥0∞) (μV : (j : Fin l) → Measure (complexifiedSubspace (V j))),
                0 < l ∧ (∀ j, Module.finrank ℝ (V j) = mν) ∧ IsOpen U ∧ q ∈ U ∧ U ⊆ e.source ∧
                (∀ j, c j ≠ 0 ∧ c j ≠ ⊤ ∧ (μV j).IsAddHaarMeasure) ∧
                e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ ν.support)) = e '' U ∩ ⋃ j : Fin l,
                    (complexifiedSubspace (V j) : Set (PeriodSpace (abelianPeriodDim g m))) ∧
                Measure.map e ((homogeneousConeMeasure A mν ν).restrict U) =
                  ∑ j : Fin l, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) →
        ({M : Set (unitAreaLocus A) | (∃ z : unitAreaLocus A,
          M = closure (MulAction.orbit SL(2, ℝ) z)) ∧
          M ⊆ closure (MulAction.orbit SL(2, ℝ) x₀)}).Countable := by
      intro k; induction k with
      | zero =>
        intro x₀ ⟨ν, mν, hν_aff, hν_supp, hmν0, hν_charts⟩
        refine (Set.countable_singleton (closure (MulAction.orbit SL(2, ℝ) x₀))).mono ?_
        rintro M ⟨⟨z, rfl⟩, hsub⟩; by_contra hneM
        have hz_oc := eskinMirzakhaniMohammadi_orbitClosure g κ A z
        obtain ⟨_, _, _, mN, _, _, hN_charts⟩ := hz_oc.2.1
        have := finrank_lt_of_proper_orbitClosure hz_oc.2.1 hν_aff hν_supp
          (hν_supp.symm ▸ ssubset_iff_subset_ne.mpr ⟨hsub, hneM⟩) hN_charts hν_charts; omega
      | succ k ih =>
        intro x₀ ⟨ν₀, mν₀, hν₀_aff, hν₀_supp, hmν₀, hν₀_charts⟩
        obtain ⟨ν, hν_aff, hν_suppP, hunif⟩ :=
          eskinMirzakhaniMohammadi_uniformParabolicEquidistribution g κ A x₀
        have _ : IsProbabilityMeasure ν := hν_aff.isProbabilityMeasure
        have hPeq := (eskinMirzakhaniMohammadi_orbitClosure g κ A x₀).1
        have hν_supp : ν.support = closure (MulAction.orbit SL(2, ℝ) x₀) := hν_suppP.trans hPeq
        let I := {t : ℕ × (ℕ × ℕ) // 0 < ∫ z, ψ t.2 z ∂ν}
        choose l y hproper hbound using fun t : I ↦
          hunif ((isCompact_compactCovering (unitAreaLocus A) t.1.1).inter_right
            Measure.isClosed_support) Set.inter_subset_right zero_lt_one (ψ t.1.2) (half_pos t.2)
        let piece : (t : I) → Fin (l t) → Set (Set (unitAreaLocus A)) := fun t i ↦
          {M : Set (unitAreaLocus A) | (∃ z : unitAreaLocus A,
            M = closure (MulAction.orbit SL(2, ℝ) z)) ∧
            M ⊆ closure (MulAction.orbit SL(2, ℝ) (y t i))}
        have hpiece_cnt : ∀ (t : I) (i : Fin (l t)), (piece t i).Countable := fun t i ↦ by
          obtain ⟨hPi_eq, hsub_i, νi, hνi_aff, hνi_supp⟩ :=
            eskinMirzakhaniMohammadi_orbitClosure g κ A (y t i)
          obtain ⟨_, _, _, _, mνi, _, _, hνi_charts⟩ :=
            (isAffineInvariantMeasure_iff (d := abelianPeriodDim g m)).mp hνi_aff
          have := finrank_lt_of_proper_orbitClosure hsub_i hν₀_aff hν₀_supp
            (by rw [hν₀_supp, ← hPeq, ← hν_suppP, ← hPi_eq]; exact hproper t i)
            (fun q hq ↦ by
              obtain ⟨e, he, hqe, l', V, U, _, _, hl', hVdim, hUo, hqU, hUs, _, hEq, _⟩ :=
                hνi_charts q (hνi_supp ▸ hq)
              exact ⟨e, he, hqe, l', V, U, hl', hVdim, hUo, hqU, hUs, by rwa [← hνi_supp]⟩)
            hν₀_charts
          exact ih (y t i) ⟨νi, mνi, hνi_aff, hνi_supp, by omega, hνi_charts⟩
        have hcov : {M : Set (unitAreaLocus A) | (∃ z : unitAreaLocus A,
            M = closure (MulAction.orbit SL(2, ℝ) z)) ∧
            M ⊆ closure (MulAction.orbit SL(2, ℝ) x₀)} ⊆
            {closure (MulAction.orbit SL(2, ℝ) x₀)} ∪ ⋃ t : I, ⋃ i : Fin (l t), piece t i := by
          rintro M ⟨⟨z, rfl⟩, hsub⟩
          by_cases heq : closure (MulAction.orbit SL(2, ℝ) z) =
              closure (MulAction.orbit SL(2, ℝ) x₀)
          · exact Or.inl heq
          · right
            have hssub : closure (MulAction.orbit SL(2, ℝ) z) ⊂ ν.support :=
              hν_supp ▸ ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
            obtain ⟨p, hp_pos, hp_zero⟩ := hsep ν isClosed_closure hssub
            obtain ⟨r, hr⟩ :=
              mem_iUnion.mp (iUnion_compactCovering (unitAreaLocus A) ▸ Set.mem_univ z)
            let t : I := ⟨(r, p), hp_pos⟩
            have hz_in : z ∈ ⋃ i : Fin (l t),
                closure (MulAction.orbit upperParabolicSubgroup (y t i)) := by
              by_contra hz_not
              obtain ⟨T₀, hT₀⟩ := hbound t isClosed_singleton.isOpen_compl
                (Set.subset_compl_singleton_iff.mpr hz_not)
              have hbd := hT₀ z ⟨⟨hr, hssub.subset (subset_closure ⟨1, one_smul _ z⟩)⟩,
                fun hzz ↦ hzz rfl⟩ (max T₀ 1) (le_max_left T₀ 1)
              have havg0 := parabolicOrbitAverage_eq_zero_of_invariant
                (fun g' w hw ↦ sl2_orbit_closure_smul_mem hw g') hp_zero
                (subset_closure ⟨1, one_smul _ z⟩) 1 (max T₀ 1)
              change |parabolicOrbitAverage z 1 (max T₀ 1) (ψ p) - ∫ w, ψ p w ∂ν| <
                (∫ w, ψ p w ∂ν) / 2 at hbd
              rw [havg0, zero_sub, abs_neg, abs_of_pos hp_pos] at hbd; linarith
            rcases mem_iUnion.mp hz_in with ⟨i, hi⟩
            refine mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨i, ⟨z, rfl⟩, closure_minimal ?_
              isClosed_closure⟩⟩
            have hi' : z ∈ closure (MulAction.orbit SL(2, ℝ) (y t i)) := by
              rwa [← (eskinMirzakhaniMohammadi_orbitClosure g κ A (y t i)).1]
            rintro _ ⟨g', rfl⟩; exact sl2_orbit_closure_smul_mem hi' g'
        exact ((Set.countable_singleton _).union
          (Set.countable_iUnion fun t ↦ Set.countable_iUnion fun i ↦ hpiece_cnt t i)).mono hcov
    obtain ⟨νMV, hνMV_aff, hνMV_supp⟩ := hS.exists_masurVeechMeasure
    have _ : IsProbabilityMeasure νMV := hνMV_aff.isProbabilityMeasure
    obtain ⟨x_top, hx_top⟩ := exists_closure_orbit_eq_support_of_ergodic
      (ergodicSMul_sl2_masurVeech g κ A νMV hνMV_aff hνMV_supp)
    obtain ⟨_, _, _, _, mMV, _, _, hMV_charts⟩ :=
      (isAffineInvariantMeasure_iff (d := abelianPeriodDim g m)).mp hνMV_aff
    refine (hind mMV x_top ⟨νMV, mMV, hνMV_aff, hx_top.symm, le_rfl, hMV_charts⟩).mono ?_
    rintro M ⟨z, rfl⟩; exact ⟨⟨z, rfl⟩, (hx_top.trans hνMV_supp) ▸ Set.subset_univ _⟩
  · exact Set.countable_empty.mono fun M ⟨x, _⟩ ↦ False.elim (hne ⟨x⟩)

/-- **EMM Unique Canonical Affine Measure Theorem** (Eskin–Mirzakhani–Mohammadi 2015, *Ann. of
Math.* (2) **182**, no. 2, 673–721, `doi:10.4007/annals.2015.182.2.7`, Theorem 2.2): on any
canonical Abelian differential stratum `Dynamics.IsAbelianStratum g κ A`, for every
`x : Dynamics.unitAreaLocus A`, there exists a unique affine invariant probability measure `ν` with
topological support `closure (MulAction.orbit SL(2, ℝ) x)`, and this canonical measure is
$\mathrm{SL}_2(\mathbb{R})$-ergodic. -/
@[megatheorem_corollary]
theorem eskinMirzakhaniMohammadi_uniqueCanonicalMeasure (x : unitAreaLocus A) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    (∃! ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
        ν.support = closure (MulAction.orbit SL(2, ℝ) x)) ∧
    ∀ ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν →
      ν.support = closure (MulAction.orbit SL(2, ℝ) x) →
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν :=
  eskinMirzakhaniMohammadi_uniqueCanonicalMeasure_proof g κ A
    (eskinMirzakhaniMohammadi_countable_orbitClosures g κ A) x

/-- **Masur–Veech Geodesic Strong Mixing Theorem** (Masur 1982, *Ann. of Math.* (2) **115**,
169–200; Veech 1982, *Ann. of Math.* (2) **115**, 201–242; Veech 1986, *Ann. of Math.* (2)
**124**, 441–530): on any canonical Abelian differential stratum `Dynamics.IsAbelianStratum g κ A`,
for every full-support Masur–Veech affine invariant probability measure `ν`, the Teichmüller
geodesic flow `fun t y ↦ sl2Geodesic t • y` is strongly mixing (`Dynamics.IsStrongMixingFlow`). -/
theorem masurVeech_geodesicFlow_strongMixing (ν : Measure (unitAreaLocus A)) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    IsAffineInvariantMeasure (abelianPeriodDim g m) A ν →
    ν.support = Set.univ →
    IsStrongMixingFlow (fun t (y : unitAreaLocus A) ↦ sl2Geodesic t • y) ν :=
  masurVeech_geodesicFlow_strongMixing_proof g κ A ν

end CompanionEMMCorollaries

section TorusOrbitClosureWitnesses

/-- **Genus-$1$ base case for orbit-closure countability**: on `Dynamics.UnitAreaTorusStratum`,
every $\mathrm{SL}_2(\mathbb{R})$-orbit is dense via
`Dynamics.dense_orbit_upperParabolicSubgroup_unitAreaTorusStratum`, so the family of orbit closures
collapses to `{Set.univ}` and is countable. -/
theorem countable_orbitClosures_unitAreaTorusStratum :
    ({M : Set UnitAreaTorusStratum |
      ∃ x : UnitAreaTorusStratum, M = closure (MulAction.orbit SL(2, ℝ) x)}).Countable := by
  refine (Set.countable_singleton (Set.univ : Set UnitAreaTorusStratum)).mono ?_
  rintro M ⟨x, rfl⟩; exact (dense_orbit_upperParabolicSubgroup_unitAreaTorusStratum x).2.1

/-- **Sharpness of the unit-area locus restriction in EMM orbit-closure countability**: dropping
the `Dynamics.unitAreaLocus A` normalization on the torus period cone `Dynamics.TorusPeriodCone`
yields uncountably many distinct $\mathrm{SL}_2(\mathbb{R})$-orbit closures indexed by
`Set.Ioi (0 : ℝ)` via `Dynamics.torusConeArea`-invariance. -/
theorem not_countable_orbitClosures_torusPeriodCone :
    ¬ ({M : Set TorusPeriodCone |
      ∃ x : TorusPeriodCone, M = closure (MulAction.orbit SL(2, ℝ) x)}).Countable := by
  intro hcnt
  let p : Set.Ioi (0 : ℝ) → TorusPeriodCone := fun r ↦ ⟨(![(r : ℝ), 0], ![0, 1]), by
    change 0 < (r : ℝ) * 1 - 0 * 0; rw [mul_one, mul_zero, sub_zero]; exact r.2⟩
  have hp_area : ∀ r : Set.Ioi (0 : ℝ), torusConeArea (p r) = r :=
    fun r ↦ by change (r : ℝ) * 1 - 0 * 0 = r; ring
  have harea_orb : ∀ (r : Set.Ioi (0 : ℝ)) (y : TorusPeriodCone),
      y ∈ closure (MulAction.orbit SL(2, ℝ) (p r)) → torusConeArea y = r := fun r y hy ↦ by
    refine Set.mem_singleton_iff.mp (closure_minimal (fun _ hg ↦ ?_)
      (isClosed_singleton.preimage
        isIntegralPeriodManifold_torusPeriodCone.isQuadraticConeScaling.continuous_area) hy)
    rcases hg with ⟨g, rfl⟩; change torusConeArea (g • p r) = r
    rw [isIntegralPeriodManifold_torusPeriodCone.area_sl2_invariant g (p r), hp_area r]
  let S : Set (Set TorusPeriodCone) :=
    {M : Set TorusPeriodCone | ∃ x : TorusPeriodCone, M = closure (MulAction.orbit SL(2, ℝ) x)}
  have hf_inj : Function.Injective (fun r : Set.Ioi (0 : ℝ) ↦
      (⟨closure (MulAction.orbit SL(2, ℝ) (p r)), p r, rfl⟩ : S)) := fun r₁ r₂ h ↦
    Subtype.ext <| (hp_area r₁).symm.trans <| harea_orb r₂ (p r₁) <| by
      have heq := congrArg Subtype.val h; change closure _ = closure _ at heq
      rw [← heq]; exact subset_closure (MulAction.mem_orbit_self _)
  have _ : Countable S := hcnt.to_subtype
  have hvol : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 0 := ((Set.countable_coe_iff.mp
    hf_inj.countable).mono (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0)).measure_zero
    volume
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hvol; exact one_ne_zero hvol

end TorusOrbitClosureWitnesses

section RealNormHelpers

private lemma hodgeNorm_le_ratio {N₁ N₂ a₁ a₂ c C K M : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hN₁ : c * a₁ ≤ N₁) (hN₂ : N₂ ≤ C * a₂) (ha : a₂ ≤ K * a₁) (hM : (C / c) * K ≤ M)
    (h1 : 0 ≤ N₁) : N₂ ≤ M * N₁ :=
  (hN₂.trans (mul_le_mul_of_nonneg_left ha hC)).trans <| (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((inv_mul_cancel_left₀ hc.ne' _).symm.le.trans
      (mul_le_mul_of_nonneg_left hN₁ (inv_nonneg.mpr hc.le))) hK) hC).trans <|
    (show C * (K * (c⁻¹ * N₁)) = ((C / c) * K) * N₁ by ring).le.trans
      (mul_le_mul_of_nonneg_right hM h1)

private lemma inv_mul_log_hodgeNorm_diff_le {t N₁ N₂ a₁ a₂ c₁ C₁ c₂ C₂ K E : ℝ}
    (ht : 0 < t) (ha₁ : 0 < a₁) (hK : 0 ≤ K) (hE : 0 < E) (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hc₂ : 0 < c₂) (hC₂ : 0 ≤ C₂) (h₁ : c₁ * a₁ ≤ N₁ ∧ N₁ ≤ C₁ * a₁)
    (h₂ : c₂ * a₂ ≤ N₂ ∧ N₂ ≤ C₂ * a₂) (ha₂₁ : a₂ ≤ K * a₁) (ha₁₂ : a₁ ≤ K * a₂)
    (hE₁ : (C₁ / c₂) * K ≤ E) (hE₂ : (C₂ / c₁) * K ≤ E) :
    -(Real.log E / t) ≤ t⁻¹ * Real.log N₂ - t⁻¹ * Real.log N₁ ∧
    t⁻¹ * Real.log N₂ - t⁻¹ * Real.log N₁ ≤ Real.log E / t := by
  have ha₂ := pos_of_mul_pos_right (lt_of_lt_of_le ha₁ ha₁₂) hK
  have h1 := lt_of_lt_of_le (mul_pos hc₁ ha₁) h₁.1
  have h2 := lt_of_lt_of_le (mul_pos hc₂ ha₂) h₂.1
  have hL1 := Real.log_le_log h1 (hodgeNorm_le_ratio hc₂ hC₁ hK h₂.1 h₁.2 ha₁₂ hE₁ h2.le)
  have hL2 := Real.log_le_log h2 (hodgeNorm_le_ratio hc₁ hC₂ hK h₁.1 h₂.2 ha₂₁ hE₂ h1.le)
  rw [Real.log_mul hE.ne' h2.ne'] at hL1; rw [Real.log_mul hE.ne' h1.ne'] at hL2
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← sub_div, ← neg_div]
  exact ⟨div_le_div_of_nonneg_right (by linarith) ht.le,
    div_le_div_of_nonneg_right (by linarith) ht.le⟩

end RealNormHelpers

/-! ### 3. Canonical Rauzy–Veech suspension semiflow, Kontsevich–Zorich cocycle, and
Forni–Avila–Viana simplicity -/

section RauzyVeechSymplectic

open scoped InnerProductSpace Matrix

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

section CanonicalSuspensionAndCocycle

/-- Logarithmic total-length contraction `log (|ℓ| / |ℓ'|)` of one Rauzy–Veech step, serving
as the canonical Teichmüller suspension roof over `Dynamics.rvNormStep`. -/
@[expose] def rvStepRoof (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : ℝ :=
  Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechStep π ℓ).2)

/-- Definitional formula for `PaperLib.Dynamics.rvStepRoof`. -/
lemma rvStepRoof_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvStepRoof π ℓ = Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechStep π ℓ).2) := rfl

/-- Positivity of `rvStepRoof π ℓ` on any non-tied positive length vector. -/
theorem rvStepRoof_pos {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) : 0 < rvStepRoof π ℓ := by
  have hmin : 0 < min (ℓ (topRightLabel π)) (ℓ (botRightLabel π)) := lt_min (hℓ _) (hℓ _)
  exact Real.log_pos ((one_lt_div (isPosLengthVec_rauzyVeechStep hℓ hne).ietTotalLength_pos).mpr
    (by rw [ietTotalLength_rauzyVeechStep hne]; linarith))

/-- Scale invariance of `rvStepRoof π` under positive scalar multiplication. -/
@[simp] lemma rvStepRoof_smul (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) :
    rvStepRoof π (c • ℓ) = rvStepRoof π ℓ := by
  rw [rvStepRoof_def, rvStepRoof_def, rauzyVeechStep_smul π ℓ hc, ietTotalLength_smul,
    ietTotalLength_smul, mul_div_mul_left _ _ hc.ne']

/-- Exact telescoping of Birkhoff sums of `rvStepRoof` under `Dynamics.rvNormStep` along any
infinitely Rauzy–Veech inducible orbit. -/
theorem birkhoffSum_rvNormStep_rvStepRoof {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    birkhoffSum rvNormStep (fun q : PermPair 𝒜 × (𝒜 → ℝ) ↦ rvStepRoof q.1 q.2) n (π, rvProj ℓ) =
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ)) := by
  induction n with
  | zero => simp [rauzyVeechLenIter_zero]
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ih, rvNormStep_iterate_of_isInfinitelyRauzyInducible hπ hm hinf n]
    have hpos_n := (hinf.isPosLengthVec hπ hm n).ietTotalLength_pos
    dsimp only; rw [rvProj_def, rvStepRoof_smul _ _ (inv_pos.mpr hpos_n), rvStepRoof_def,
      show (rauzyVeechStep (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ)).2 =
        rauzyVeechLenIter (n + 1) π ℓ from rauzyVeechLenIter_succ n π ℓ,
      ← Real.log_mul (div_pos hinf.1.ietTotalLength_pos hpos_n).ne' (div_pos hpos_n
        (hinf.isPosLengthVec hπ hm (n + 1)).ietTotalLength_pos).ne', div_mul_div_cancel₀ hpos_n.ne']

/-- Unbounded divergence to `+∞` of the Rauzy–Veech suspension Birkhoff sums along every
infinitely Rauzy–Veech inducible orbit. -/
theorem tendsto_birkhoffSum_rvNormStep_rvStepRoof {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) :
    Tendsto (fun n : ℕ ↦ birkhoffSum rvNormStep
        (fun q : PermPair 𝒜 × (𝒜 → ℝ) ↦ rvStepRoof q.1 q.2) n (π, rvProj ℓ)) atTop atTop := by
  simp_rw [birkhoffSum_rvNormStep_rvStepRoof hπ hm hinf]
  exact Real.tendsto_log_atTop.comp <| by
    simpa only [div_eq_mul_inv, Function.comp_apply] using (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_ietTotalLength_rauzyVeechLenIter_zero hπ hm hinf) (Eventually.of_forall fun n ↦
          (hinf.isPosLengthVec hπ hm n).ietTotalLength_pos))).const_mul_atTop
      hinf.1.ietTotalLength_pos

/-- Number of normalized Rauzy–Veech steps taken up to Teichmüller suspension time `t`
starting from `(π, rvProj ℓ)`. -/
@[expose] def rvStepCount (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (t : ℝ) : ℕ :=
  lapCount rvNormStep (fun q : PermPair 𝒜 × (𝒜 → ℝ) ↦ rvStepRoof q.1 q.2) (π, rvProj ℓ) t

/-- Definitional formula for `PaperLib.Dynamics.rvStepCount`. -/
lemma rvStepCount_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (t : ℝ) : rvStepCount π ℓ t =
    lapCount rvNormStep (fun q : PermPair 𝒜 × (𝒜 → ℝ) ↦ rvStepRoof q.1 q.2) (π, rvProj ℓ) t := rfl

/-- Canonical continuous-time forward Rauzy–Veech / Teichmüller suspension semiflow on
`(PermPair 𝒜 × (𝒜 → ℝ)) × ℝ` over normalized Rauzy–Veech induction `Dynamics.rvNormStep`
with roof `PaperLib.Dynamics.rvStepRoof`. -/
@[expose] def rvSuspensionSemiflow (t : ℝ) (p : (PermPair 𝒜 × (𝒜 → ℝ)) × ℝ) :
    (PermPair 𝒜 × (𝒜 → ℝ)) × ℝ :=
  specialSemiflow rvNormStep (fun q : PermPair 𝒜 × (𝒜 → ℝ) ↦ rvStepRoof q.1 q.2) t p

/-- Definitional formula for `PaperLib.Dynamics.rvSuspensionSemiflow`. -/
lemma rvSuspensionSemiflow_def (t : ℝ) (p : (PermPair 𝒜 × (𝒜 → ℝ)) × ℝ) : rvSuspensionSemiflow t p =
    specialSemiflow rvNormStep (fun q : PermPair 𝒜 × (𝒜 → ℝ) ↦ rvStepRoof q.1 q.2) t p := rfl

/-- Exact Birkhoff-sum bracket characterization of `PaperLib.Dynamics.rvStepCount` for `0 ≤ t`
along any infinitely Rauzy–Veech inducible orbit. -/
theorem rvStepCount_eq_iff {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    rvStepCount π ℓ t = n ↔
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ)) ≤ t ∧
      t < Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (n + 1) π ℓ)) := by
  classical
  let f : PermPair 𝒜 × (𝒜 → ℝ) → ℝ := fun q ↦ rvStepRoof q.1 q.2
  have hmono : StrictMono (fun k : ℕ ↦ birkhoffSum rvNormStep f k (π, rvProj ℓ)) := by
    simpa only [f, birkhoffSum_rvNormStep_rvStepRoof hπ hm hinf] using
      log_ietTotalLength_ratio_strictMono hπ hm hinf
  obtain ⟨m, hm_ge⟩ :=
    ((tendsto_birkhoffSum_rvNormStep_rvStepRoof hπ hm hinf).eventually_gt_atTop t).exists
  have hbr : birkhoffSum rvNormStep f (rvStepCount π ℓ t) (π, rvProj ℓ) ≤ t ∧
      t < birkhoffSum rvNormStep f (rvStepCount π ℓ t + 1) (π, rvProj ℓ) := by
    rw [rvStepCount_def, lapCount_def]; split_ifs with hex'
    · refine ⟨?_, Nat.find_spec hex'⟩
      cases h0 : Nat.find hex' with
      | zero => simp only [birkhoffSum_zero, Pi.zero_apply]; exact ht
      | succ k => exact not_lt.mp (Nat.find_min hex' (h0 ▸ Nat.lt_succ_self k))
    · exact absurd ⟨m, lt_trans hm_ge (hmono (Nat.lt_succ_self m))⟩ hex'
  simp_rw [← birkhoffSum_rvNormStep_rvStepRoof hπ hm hinf]
  refine ⟨fun h ↦ h ▸ hbr, fun ⟨hle, hlt⟩ ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with _ | _
  · have := hmono.monotone (show rvStepCount π ℓ t + 1 ≤ n by omega); linarith [hbr.2]
  · have := hmono.monotone (show n + 1 ≤ rvStepCount π ℓ t by omega); linarith [hbr.1]

/-- At the `n`-th logarithmic return time `log (|ℓ| / |ℓ^{(n)}|)`, `rvStepCount` equals `n`. -/
theorem rvStepCount_log_len_ratio {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    rvStepCount π ℓ (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ))) =
      n := by
  have hmono := log_ietTotalLength_ratio_strictMono hπ hm hinf
  have hlog0 : Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter 0 π ℓ)) = 0 := by
    rw [rauzyVeechLenIter_zero, div_self hinf.1.ietTotalLength_pos.ne', Real.log_one]
  exact (rvStepCount_eq_iff hπ hm hinf (hlog0 ▸ hmono.monotone (Nat.zero_le n)) n).mpr
    ⟨le_rfl, hmono (Nat.lt_succ_self n)⟩

/-- Time-zero identity for `PaperLib.Dynamics.rvSuspensionSemiflow` along infinitely inducible
orbits. -/
theorem rvSuspensionSemiflow_zero {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) :
    rvSuspensionSemiflow 0 ((π, rvProj ℓ), 0) = ((π, rvProj ℓ), 0) := by
  refine specialSemiflow_zero_of_mem rvNormStep ⟨le_rfl, ?_⟩
  dsimp only; rw [rvProj_def, rvStepRoof_smul π ℓ (inv_pos.mpr hinf.1.ietTotalLength_pos)]
  exact rvStepRoof_pos hinf.1 (hinf.2 0)

private lemma isInfinitelyRauzyInducible_shift {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ) (m : ℕ) :
    IsInfinitelyRauzyInducible (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) :=
  ⟨hinf.isPosLengthVec hπ hm m, fun k ↦ by
    rw [show rauzyVeechPermIter k (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
        rauzyVeechPermIter (m + k) π ℓ from
        by rw [rauzyVeechPermIter_def, ← rauzyVeechIter_add]; rfl,
      show rauzyVeechLenIter k (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
        rauzyVeechLenIter (m + k) π ℓ from
        by rw [rauzyVeechLenIter_def, ← rauzyVeechIter_add]; rfl]
    exact hinf.2 (m + k)⟩

private lemma rvStepCount_add_shift {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let m := rvStepCount π ℓ t
    let πm := rauzyVeechPermIter m π ℓ; let ℓm := rauzyVeechLenIter m π ℓ
    let rem := t - Real.log (ietTotalLength ℓ / ietTotalLength ℓm)
    let k := rvStepCount πm ℓm (rem + s)
    rvStepCount π ℓ (s + t) = m + k ∧
    Real.log (ietTotalLength ℓ / ietTotalLength ℓm) +
      Real.log (ietTotalLength ℓm / ietTotalLength (rauzyVeechLenIter k πm ℓm)) =
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (m + k) π ℓ)) := by
  intro m πm ℓm rem k
  have hπm := hinf.isIrreduciblePermPair hπ hm m
  have hinf_m := isInfinitelyRauzyInducible_shift hπ hm hinf m
  have hbr_s := (rvStepCount_eq_iff hπm hm hinf_m
    (add_nonneg (sub_nonneg.mpr ((rvStepCount_eq_iff hπ hm hinf ht m).mp rfl).1) hs) k).mp rfl
  have hlog : ∀ j : ℕ, Real.log (ietTotalLength ℓ / ietTotalLength ℓm) +
      Real.log (ietTotalLength ℓm / ietTotalLength (rauzyVeechLenIter j πm ℓm)) =
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (m + j) π ℓ)) := fun j ↦ by
    rw [show rauzyVeechLenIter j πm ℓm = rauzyVeechLenIter (m + j) π ℓ from
        by rw [rauzyVeechLenIter_def, ← rauzyVeechIter_add]; rfl,
      ← Real.log_mul (div_pos hinf.1.ietTotalLength_pos hinf_m.1.ietTotalLength_pos).ne'
        (div_pos hinf_m.1.ietTotalLength_pos
          (hinf.isPosLengthVec hπ hm (m + j)).ietTotalLength_pos).ne',
      div_mul_div_cancel₀ hinf_m.1.ietTotalLength_pos.ne']
  exact ⟨(rvStepCount_eq_iff hπ hm hinf (add_nonneg hs ht) (m + k)).mpr
    ⟨by rw [← hlog k]; linarith [hbr_s.1],
     by rw [Nat.add_assoc, ← hlog (k + 1)]; linarith [hbr_s.2]⟩, hlog k⟩

/-- Semigroup flow law `Φ^{s + t} = Φ^s ∘ Φ^t` (`0 ≤ s, 0 ≤ t`) for
`PaperLib.Dynamics.rvSuspensionSemiflow` along infinitely Rauzy–Veech inducible orbits. -/
theorem rvSuspensionSemiflow_add {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rvSuspensionSemiflow (s + t) ((π, rvProj ℓ), 0) =
      rvSuspensionSemiflow s (rvSuspensionSemiflow t ((π, rvProj ℓ), 0)) := by
  let m := rvStepCount π ℓ t; let πm := rauzyVeechPermIter m π ℓ; let ℓm := rauzyVeechLenIter m π ℓ
  let rem := t - Real.log (ietTotalLength ℓ / ietTotalLength ℓm)
  let k := rvStepCount πm ℓm (rem + s)
  obtain ⟨hcount_eq, hlog_add_k⟩ := rvStepCount_add_shift hπ hm hinf hs ht
  rw [show rvSuspensionSemiflow t ((π, rvProj ℓ), 0) = ((πm, rvProj ℓm), rem) by
    dsimp only [rvSuspensionSemiflow, specialSemiflow, rem]
    rw [zero_add, ← rvStepCount_def, rvNormStep_iterate_of_isInfinitelyRauzyInducible hπ hm hinf m,
      birkhoffSum_rvNormStep_rvStepRoof hπ hm hinf m]]
  dsimp only [rvSuspensionSemiflow, specialSemiflow]; ext1
  · dsimp only; rw [zero_add, ← rvStepCount_def, hcount_eq, Nat.add_comm (rvStepCount π ℓ t) _,
      Function.iterate_add_apply, rvNormStep_iterate_of_isInfinitelyRauzyInducible hπ hm hinf m]
    rfl
  · dsimp only; rw [zero_add, ← rvStepCount_def, hcount_eq,
      birkhoffSum_rvNormStep_rvStepRoof hπ hm hinf, birkhoffSum_rvNormStep_rvStepRoof
        (hinf.isIrreduciblePermPair hπ hm m) hm (isInfinitelyRauzyInducible_shift hπ hm hinf m)]
    change s + t - Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (m + k) π ℓ)) =
      rem + s - Real.log (ietTotalLength ℓm / ietTotalLength (rauzyVeechLenIter k πm ℓm))
    rw [← hlog_add_k]; dsimp only [rem]; ring

/-- Canonical continuous-time Rauzy–Veech / Kontsevich–Zorich symplectic isomorphism along
the forward Teichmüller suspension orbit of `(π, ℓ)` up to time `t`. -/
@[expose] def rvKontsevichZorichEquiv {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) (t : ℝ) :
    ietSymplecticSpace π ≃ₗ[ℝ]
      ietSymplecticSpace (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π) :=
  rvPathEquiv hπ hm (rvOrbitWord π ℓ (rvStepCount π ℓ t))

/-- Canonical continuous-time Rauzy–Veech / Kontsevich–Zorich symplectic cocycle map along
the forward Teichmüller suspension orbit of `(π, ℓ)` up to time `t`. -/
@[expose] def rvKontsevichZorichMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) (t : ℝ) :
    ietSymplecticSpace π →ₗ[ℝ]
      ietSymplecticSpace (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π) :=
  rvPathMap hπ hm (rvOrbitWord π ℓ (rvStepCount π ℓ t))

/-- Definitional formula for `PaperLib.Dynamics.rvKontsevichZorichEquiv`. -/
lemma rvKontsevichZorichEquiv_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) (t : ℝ) :
    rvKontsevichZorichEquiv hπ hm ℓ t =
      rvPathEquiv hπ hm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) := rfl

/-- Definitional formula for `PaperLib.Dynamics.rvKontsevichZorichMap`. -/
lemma rvKontsevichZorichMap_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) (t : ℝ) :
    rvKontsevichZorichMap hπ hm ℓ t =
      rvPathMap hπ hm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) := rfl

/-- Symplectic form preservation of `PaperLib.Dynamics.rvKontsevichZorichMap`. -/
theorem ietSymplecticForm_rvKontsevichZorichMap {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) (t : ℝ)
    (u v : ietSymplecticSpace π) :
    ietSymplecticForm (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π)
        (rvKontsevichZorichMap hπ hm ℓ t u) (rvKontsevichZorichMap hπ hm ℓ t v) =
      ietSymplecticForm π u v :=
  ietSymplecticForm_rvPathMap hπ hm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) u v

omit [Nonempty 𝒜] in
private lemma map_intCast_mul_mat_trc (M N : Matrix 𝒜 𝒜 ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma rvOrbitWord_add' (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (m k : ℕ) :
    rvOrbitWord π ℓ (m + k) = rvOrbitWord π ℓ m ++
      rvOrbitWord (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) k := by
  induction k with
  | zero => simp [rvOrbitWord]
  | succ k ih =>
    rw [← Nat.add_assoc, rvOrbitWord, rvOrbitWord, ih, List.append_assoc,
      show rauzyVeechPermIter (m + k) π ℓ = rauzyVeechPermIter k (rauzyVeechPermIter m π ℓ)
        (rauzyVeechLenIter m π ℓ) from by rw [rauzyVeechPermIter_def, rauzyVeechIter_add]; rfl,
      show rauzyVeechLenIter (m + k) π ℓ = rauzyVeechLenIter k (rauzyVeechPermIter m π ℓ)
        (rauzyVeechLenIter m π ℓ) from by rw [rauzyVeechLenIter_def, rauzyVeechIter_add]; rfl]

/-- Semiflow cocycle identity for `PaperLib.Dynamics.rvKontsevichZorichMap` (`0 ≤ s, 0 ≤ t`)
along any infinitely Rauzy–Veech inducible orbit. -/
theorem rvKontsevichZorichMap_add {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : ietSymplecticSpace π) :
    let m := rvStepCount π ℓ t
    let p₁ := rvSuspensionSemiflow t ((π, rvProj ℓ), 0)
    let v₁ : ietSymplecticSpace (rauzyVeechPermIter m π ℓ) :=
      ⟨(rvKontsevichZorichMap hπ hm ℓ t v : 𝒜 → ℝ),
        (rvOrbitWord_perm_mat hinf m).1 ▸ (rvKontsevichZorichMap hπ hm ℓ t v).2⟩
    ((rvKontsevichZorichMap hπ hm ℓ (s + t) v : _) : 𝒜 → ℝ) =
      ((rvKontsevichZorichMap (hinf.isIrreduciblePermPair hπ hm m) hm
        (rauzyVeechLenIter m π ℓ) (p₁.2 + s) v₁ : _) : 𝒜 → ℝ) := by
  classical
  intro m p₁ v₁
  have hp1_2 : p₁.2 = t - Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter m π ℓ)) :=
    by dsimp only [p₁, rvSuspensionSemiflow, specialSemiflow]
       rw [zero_add, ← rvStepCount_def, birkhoffSum_rvNormStep_rvStepRoof hπ hm hinf m]
  obtain ⟨hcount, _⟩ := rvStepCount_add_shift hπ hm hinf hs ht; rw [← hp1_2] at hcount
  simp only [rvKontsevichZorichMap_def, rvPathMap_apply, hcount, rvOrbitWord_add']
  rw [rvPathMatReal_def, fvPathMat_append, (rvOrbitWord_perm_mat hinf m).1,
    map_intCast_mul_mat_trc, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]; rfl

/-- Agreement of `PaperLib.Dynamics.rvKontsevichZorichMap` with the canonical Rauzy–Veech return
monodromy `Dynamics.rauzyVeechReturnEnd` at every return time `n` (`rauzyVeechPermIter n π ℓ = π`)
and logarithmic return time `log (|ℓ| / |ℓ^{(n)}|)`. -/
theorem rvKontsevichZorichMap_return_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hret : rauzyVeechPermIter n π ℓ = π) (v : ietSymplecticSpace π) :
    ((rvKontsevichZorichMap hπ hm ℓ
        (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ))) v : _) :
        𝒜 → ℝ) = ((rauzyVeechReturnEnd hπ hm hinf hret v : ietSymplecticSpace π) : 𝒜 → ℝ) := by
  rw [rvKontsevichZorichMap_def, rvStepCount_log_len_ratio hπ hm hinf n, rvPathMap_apply,
    rauzyVeechReturnEnd_apply, rvPathMatReal_def, (rvOrbitWord_perm_mat hinf n).2]

/-- Unconditional existence of a family of compatible Hodge structures `(J σ)` across the entire
Rauzy class `Dynamics.rauzyClass π`. -/
theorem exists_isCompatibleHodge_rauzyClass {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hdim : Module.finrank ℝ (ietSymplecticSpace π) = 2 * g) :
    ∃ J : ∀ σ : PermPair 𝒜, Module.End ℝ (ietSymplecticSpace σ),
      ∀ σ ∈ rauzyClass π, IsCompatibleHodge (ietSymplecticForm σ) (J σ) := by
  classical
  have hmem_ex : ∀ σ ∈ rauzyClass π, ∃ Jσ : Module.End ℝ (ietSymplecticSpace σ),
      IsCompatibleHodge (ietSymplecticForm σ) Jσ := by
    rintro σ ⟨η, rfl⟩
    exact exists_isCompatibleHodge (fun u v ↦ ietSymplecticForm_skew (fvPathPerm η π) v u)
      (nondegenerate_ietSymplecticForm (fvPathPerm η π))
      ((LinearEquiv.finrank_eq (rvPathEquiv hπ hm η)).symm.trans hdim)
  exact ⟨fun σ ↦ if h : σ ∈ rauzyClass π then (hmem_ex σ h).choose else 0,
    fun σ hσ ↦ by simp only [hσ, ↓reduceDIte]; exact (hmem_ex σ hσ).choose_spec⟩

end CanonicalSuspensionAndCocycle

section ContinuousSimpleLyapunov

omit [Nonempty 𝒜] in
private lemma hodgeNorm_equiv_ambient {σ : PermPair 𝒜} {Jσ : Module.End ℝ (ietSymplecticSpace σ)}
    (hJσ : IsCompatibleHodge (ietSymplecticForm σ) Jσ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : ietSymplecticSpace σ,
      c * ‖(v : 𝒜 → ℝ)‖ ≤ hodgeNorm (ietSymplecticForm σ) Jσ v ∧
      hodgeNorm (ietSymplecticForm σ) Jσ v ≤ C * ‖(v : 𝒜 → ℝ)‖ := by
  by_cases hnt : Nontrivial (ietSymplecticSpace σ)
  · let b := Module.finBasis ℝ (ietSymplecticSpace σ)
    have hcs : ∀ {n : ℕ} (f : Fin n → ietSymplecticSpace σ → ℝ),
        (∀ k, Continuous (f k)) → Continuous fun v ↦ ∑ k, f k v := by
      intro n; induction n with
      | zero => exact fun _ _ ↦ by simpa using continuous_const
      | succ n ih =>
        intro f hf; rw [show (fun v ↦ ∑ k : Fin (n + 1), f k v) =
          (f 0 + fun v ↦ ∑ k : Fin n, f k.succ v) from funext fun v ↦ Fin.sum_univ_succ _]
        exact (hf 0).add (ih _ fun k ↦ hf k.succ)
    have hcont : Continuous (hodgeNorm (ietSymplecticForm σ) Jσ) := by
      have hsum : ∀ v : ietSymplecticSpace σ, hodgeInner (ietSymplecticForm σ) Jσ v v =
          ∑ i, ∑ j, b.repr v i *
            (b.repr v j * hodgeInner (ietSymplecticForm σ) Jσ (b i) (b j)) := fun v ↦ by
        conv_lhs => rw [hodgeInner_def, ← b.sum_repr v]
        rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul, hodgeInner_def]
      change Continuous fun v ↦ hodgeNorm (ietSymplecticForm σ) Jσ v
      simp only [hodgeNorm_def, hsum]
      exact Continuous.sqrt <| hcs _ fun i ↦ hcs _ fun j ↦
        (b.coord i).continuous_of_finiteDimensional.mul
          ((b.coord j).continuous_of_finiteDimensional.mul continuous_const)
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : ietSymplecticSpace σ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
    obtain ⟨u₁, hu₁, hmax⟩ := (isCompact_sphere (0 : ietSymplecticSpace σ) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
    refine ⟨hodgeNorm (ietSymplecticForm σ) Jσ u₀, hodgeNorm (ietSymplecticForm σ) Jσ u₁,
      hodgeNorm_pos_of_ne_zero hJσ (fun h ↦ by simp [h] at hu₀),
      hodgeNorm_pos_of_ne_zero hJσ (fun h ↦ by simp [h] at hu₁), fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hus : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : ietSymplecticSpace σ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have hN := (hodgeNorm_smul (ietSymplecticForm σ) Jσ (‖v‖⁻¹) v).trans
        (by rw [abs_of_pos (inv_pos.mpr hnv)])
      have hsc : (‖v‖⁻¹ * hodgeNorm (ietSymplecticForm σ) Jσ v) * ‖v‖ =
          hodgeNorm (ietSymplecticForm σ) Jσ v := by
        rw [mul_right_comm, inv_mul_cancel₀ hnv.ne', one_mul]
      exact ⟨(mul_le_mul_of_nonneg_right ((hmin hus).trans_eq hN) hnv.le).trans_eq hsc,
        hsc.symm.trans_le (mul_le_mul_of_nonneg_right (hN.symm.trans_le (hmax hus)) hnv.le)⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, 1, one_pos, one_pos, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩

private lemma exists_uniform_hodgeNorm_bounds_rauzyClass (π : PermPair 𝒜)
    (J : ∀ σ : PermPair 𝒜, Module.End ℝ (ietSymplecticSpace σ))
    (hJ : ∀ σ ∈ rauzyClass π, IsCompatibleHodge (ietSymplecticForm σ) (J σ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ σ ∈ rauzyClass π, ∀ v : ietSymplecticSpace σ,
      c * ‖(v : 𝒜 → ℝ)‖ ≤ hodgeNorm (ietSymplecticForm σ) (J σ) v ∧
      hodgeNorm (ietSymplecticForm σ) (J σ) v ≤ C * ‖(v : 𝒜 → ℝ)‖ := by
  classical
  let S : Finset (PermPair 𝒜) := (finite_rauzyClass π).toFinset
  have hπS : π ∈ S := (finite_rauzyClass π).mem_toFinset.mpr ⟨[], rfl⟩
  choose c C hc hC hbd using fun σ : S ↦
    hodgeNorm_equiv_ambient (hJ σ.1 ((finite_rauzyClass π).mem_toFinset.mp σ.2))
  exact ⟨S.attach.inf' ⟨⟨π, hπS⟩, Finset.mem_attach _ _⟩ c,
    S.attach.sup' ⟨⟨π, hπS⟩, Finset.mem_attach _ _⟩ C,
    (Finset.lt_inf'_iff _).mpr fun σ _ ↦ hc σ, (Finset.lt_sup'_iff _).mpr ⟨_, Finset.mem_attach _ _,
      hC ⟨π, hπS⟩⟩, fun σ hσ v ↦
      let hσS := (finite_rauzyClass π).mem_toFinset.mpr hσ
      ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_attach S ⟨σ, hσS⟩))
          (norm_nonneg _)).trans (hbd ⟨σ, hσS⟩ v).1,
        (hbd ⟨σ, hσS⟩ v).2.trans (mul_le_mul_of_nonneg_right
          (Finset.le_sup' C (Finset.mem_attach S ⟨σ, hσS⟩)) (norm_nonneg _))⟩⟩

private lemma returnEnd_ne_zero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    {n : ℕ} (hret : rauzyVeechPermIter n π ℓ = π) {v : ietSymplecticSpace π} (hv : v ≠ 0) :
    rauzyVeechReturnEnd hπ hm hinf hret v ≠ 0 := fun h0 ↦
  hv ((bijective_of_preserves_nondegenerate (nondegenerate_ietSymplecticForm π)
    (ietSymplecticForm_rauzyVeechReturnEnd hπ hm hinf hret)).injective (by simpa using h0))

omit [Nonempty 𝒜] in
private lemma norm_transpose_mulVec_le_of_entry_bound (M : Matrix 𝒜 𝒜 ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ α β : 𝒜, |M α β| ≤ B) (v : 𝒜 → ℝ) :
    ‖Mᵀ *ᵥ v‖ ≤ (Fintype.card 𝒜 : ℝ) * B * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α ↦ ?_
  rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ β : 𝒜, Mᵀ α β * v β| ≤ ∑ β : 𝒜, |Mᵀ α β * v β| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ β : 𝒜, |M β α| * |v β| := by simp_rw [Matrix.transpose_apply, abs_mul]
    _ ≤ ∑ _β : 𝒜, B * ‖v‖ :=
        Finset.sum_le_sum fun β _ ↦ mul_le_mul (hM β α) (norm_le_pi_norm v β) (abs_nonneg _) hB
    _ = (Fintype.card 𝒜 : ℝ) * B * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma norm_rvPathMap_ratio_bound {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (u : List Bool) (w : ietSymplecticSpace π) :
    let d := Fintype.card 𝒜; let K : ℝ := (d : ℝ) * ((d.factorial : ℝ) * (fvMaxCS π u : ℝ) ^ d)
    ‖((rvPathMap hπ hm u w : _) : 𝒜 → ℝ)‖ ≤ K * ‖(w : 𝒜 → ℝ)‖ ∧
      ‖(w : 𝒜 → ℝ)‖ ≤ K * ‖((rvPathMap hπ hm u w : _) : 𝒜 → ℝ)‖ := by
  intro d K
  have hd1 : 1 ≤ (fvMaxCS π u : ℝ) := by exact_mod_cast rvMaxColSum_pos hπ hm u
  have hM_le : ∀ α β : 𝒜, |rvPathMatReal u π α β| ≤ (d.factorial : ℝ) * (fvMaxCS π u : ℝ) ^ d :=
    fun α β ↦ by
      rw [abs_of_nonneg (rvPathMatReal_entry_nonneg u π α β)]
      exact (rvPathMatReal_le_rvMaxColSum π u α β).trans <| (one_mul _).symm.trans_le <|
        mul_le_mul (by exact_mod_cast Nat.factorial_pos d)
          (le_self_pow₀ hd1 Fintype.card_pos.ne') (by positivity) (by positivity)
  have hw_eq : (w : 𝒜 → ℝ) = (rvPathMatRealInv u π)ᵀ *ᵥ ((rvPathMap hπ hm u w : _) : 𝒜 → ℝ) :=
    (congrArg Subtype.val ((rvPathEquiv hπ hm u).symm_apply_apply w)).symm
  refine ⟨by rw [rvPathMap_apply]; simpa only [K, mul_assoc] using
      norm_transpose_mulVec_le_of_entry_bound (rvPathMatReal u π) (by positivity) hM_le (w : 𝒜 → ℝ),
    by conv_lhs => rw [hw_eq]
       simpa only [K, mul_assoc] using norm_transpose_mulVec_le_of_entry_bound
         (rvPathMatRealInv u π) (by positivity) (abs_rvPathMatRealInv_le hπ hm u)
         ((rvPathMap hπ hm u w : _) : 𝒜 → ℝ)⟩

private def HasContControls (π : PermPair 𝒜) (γ₀ : List Bool) (τ : ℝ) (y : 𝒜 → ℝ) : Prop :=
  (∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀)) ∧
  Tendsto (fun n : ℕ ↦ birkhoffSum (rvInducedMap π γ₀) (rvInducedRoof π γ₀) n y / (n : ℝ))
    atTop (𝓝 τ) ∧
  Tendsto (fun n : ℕ ↦
    Real.log (fvMaxCS π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) : ℝ) / (n : ℝ))
    atTop (𝓝 0)

private lemma ae_hasContControls_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ y ∂(rvInvMeasure π γ₀),
      HasContControls π γ₀ (∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)) y := by
  have hcy_ref : ∀ᵐ y ∂(rvRefMeasure π γ₀),
      ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀) := by
    rw [ae_all_iff]; intro n
    have hae : ∀ᵐ y ∂(rvRefMeasure π γ₀), y ∉ rvSimplexCyl π γ₀ \
        ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀) :=
      ae_iff.mpr (by
        convert (show rvRefMeasure π γ₀ (rvSimplexCyl π γ₀ \
          ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀)) = 0 by
            rw [rvRefMeasure_def, smul_apply,
              Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀),
              Set.inter_eq_left.mpr Set.sdiff_subset,
              rvSimplexMeasure_firstReturnList_sdiff hπ hm hunb n, smul_zero]) using 2
        ext x; simp)
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀, hae] with y hy hny
    by_contra hnone; exact hny ⟨hy, fun hU ↦ hnone (Set.mem_iUnion.mp hU)⟩
  have hinv_ac : rvInvMeasure π γ₀ ≪ rvRefMeasure π γ₀ := (Measure.absolutelyContinuous_of_le
    (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  filter_upwards [hinv_ac.ae_le hcy_ref,
    ae_birkhoff_controls_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb] with y hcy
    ⟨hroof, _, hcol⟩; exact ⟨hcy, hroof, hcol⟩

private lemma orbit_return_words_of_mem {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) {y : 𝒜 → ℝ}
    (hcy : ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀)) :
    let W := fun n ↦ ((rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val).flatten
    let R := fun n ↦ (W n).length
    IsInfinitelyRauzyInducible π y ∧ StrictMono R ∧
    (∀ n, W (n + 1) = W n ++ rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) ∧
    (∀ n, rvOrbitWord π y (R n) = W n) ∧ (∀ n, rauzyVeechPermIter (R n) π y = π) ∧
    (∀ n, birkhoffSum (rvInducedMap π γ₀) (rvInducedRoof π γ₀) n y =
      Real.log (ietTotalLength y / ietTotalLength (rauzyVeechLenIter (R n) π y))) := by
  intro W R
  have hW_cyl : ∀ n, y ∈ rvSimplexCyl π (W n ++ γ₀) := fun n ↦ by
    obtain ⟨ws, hws⟩ := hcy n
    have hlift : ∀ l₀ : List (List Bool), (∀ w ∈ l₀, IsFirstReturnWord π γ₀ w) →
        ∃ l : List (FirstReturnWord π γ₀), l.map Subtype.val = l₀ := fun l₀ ↦ by
      induction l₀ with
      | nil => exact fun _ ↦ ⟨[], rfl⟩
      | cons a as ih => exact fun h ↦ let ⟨ls, hls⟩ := ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
          ⟨⟨a, h a List.mem_cons_self⟩ :: ls, by simp [hls]⟩
    obtain ⟨l, hl_map⟩ := hlift ws.1 ws.2.2
    have heq := rvOrbitFRList_of_mem_rvSimplexCyl hπ hm hγ₀_loop hunb l (by rwa [hl_map])
    rw [show l.length = n by rw [← List.length_map (f := Subtype.val), hl_map, ws.2.1]] at heq
    dsimp only [W]; rwa [heq, hl_map]
  have hW_succ : ∀ n, W (n + 1) = W n ++ rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y) :=
    fun n ↦ by dsimp only [W]; rw [rvOrbitFRList_add hγ₀_loop hunb n 1 y, rvOrbitFRList_one,
      List.map_append, List.flatten_append]; simp
  have hR_mono : StrictMono R := strictMono_nat_of_lt_succ fun n ↦ by
    have := (isFirstReturnWord_rvInducedWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[n] y)).1.length_le
    have := List.length_pos_of_ne_nil hunb.1; dsimp only [R]
    rw [hW_succ n, List.length_append]; omega
  have hinf : IsInfinitelyRauzyInducible π y := ⟨by
    obtain ⟨x, hx, hyeq⟩ := (hW_cyl 0).2; dsimp only at hyeq; rw [← hyeq]
    exact (rvIter_of_mulVec_rvPathMat hπ hm (W 0 ++ γ₀) hx).1, fun n ↦ by
    obtain ⟨x, hx, hyeq⟩ := (hW_cyl (n + 1)).2; have h1 : n + 1 ≤ R (n + 1) := hR_mono.id_le _
    exact rvCylinder_no_tie hπ hm ⟨x, hx, hyeq⟩ (by simp [R] at h1 ⊢; omega)⟩
  have horb : ∀ n, rvOrbitWord π y (R n) = W n := fun n ↦ by
    obtain ⟨x, hx, hyeq⟩ := (hW_cyl n).2; dsimp only at hyeq
    have hiter := rvIter_of_mulVec_rvPathMat hπ hm (W n ++ γ₀) hx; dsimp only at hiter
    rw [hyeq] at hiter
    have htake := rvOrbitWord_take π y (k := R n) (n := (W n ++ γ₀).length) (by simp [R])
    rw [hiter.2.2.2.2] at htake; rw [← htake, List.take_left' rfl]
  have hret : ∀ n, rauzyVeechPermIter (R n) π y = π := fun n ↦ by
    rw [← (rvOrbitWord_perm_mat hinf (R n)).1, horb n]
    exact rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y)
  have hmem_ind : ∀ n, (rvInducedMap π γ₀)^[n] y ∈
      rvSimplexCyl π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y) ++ γ₀) := fun n ↦ by
    have hy_succ := hW_cyl (n + 1)
    rw [hW_succ n, List.append_assoc, rvSimplexCyl_append_eq_projAction hπ hm
      (rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y))] at hy_succ
    obtain ⟨z, hz, hz_eq⟩ := hy_succ
    have hz0 : z ∈ rvSimplexCyl π γ₀ := rvSimplexCyl_firstReturnList_subset hπ hm
      ⟨[rvInducedWord π γ₀ _], rfl, fun w hw ↦ (List.mem_singleton.mp hw) ▸
        isFirstReturnWord_rvInducedWord hγ₀_loop hunb _⟩ (by simpa using hz)
    have hiter := rvInducedMap_iterate_projAction hπ hm hunb.1 n
      ⟨(rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val, by simp [rvOrbitFRList_length],
        fun w hw ↦ by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact u.2⟩ hz0
    dsimp only [W] at hiter; rw [hz_eq] at hiter; rw [hiter] at hz; rwa [hiter]
  have hbirk : ∀ n, (rvInducedMap π γ₀)^[n] y = rvProj (rauzyVeechLenIter (R n) π y) ∧
      birkhoffSum (rvInducedMap π γ₀) (rvInducedRoof π γ₀) n y =
        Real.log (ietTotalLength y / ietTotalLength (rauzyVeechLenIter (R n) π y)) := fun n ↦ by
    induction n with
    | zero =>
      rw [show R 0 = 0 by simp [R, W], rauzyVeechLenIter_zero, Function.iterate_zero_apply,
        birkhoffSum_zero]
      exact ⟨(rvProj_eq_self (hW_cyl 0).1).symm,
        by rw [div_self hinf.1.ietTotalLength_pos.ne', Real.log_one]; rfl⟩
    | succ n ih =>
      let z := rauzyVeechLenIter (R n) π y; let yn := (rvInducedMap π γ₀)^[n] y
      let η := rvInducedWord π γ₀ yn
      have hz_tot := (hinf.isPosLengthVec hπ hm (R n)).ietTotalLength_pos
      have hc : 0 < (ietTotalLength z)⁻¹ := inv_pos.mpr hz_tot
      have hyn_eq : yn = (ietTotalLength z)⁻¹ • z := by dsimp only [yn]; rw [ih.1, rvProj_def]
      obtain ⟨hF_eq, hroof_eq⟩ := rvInducedMap_eq_proj_lenIter hπ hm hunb.1
        (isFirstReturnWord_rvInducedWord hγ₀_loop hunb yn) (hmem_ind n)
      have hlen_yn : rauzyVeechLenIter η.length π yn =
          (ietTotalLength z)⁻¹ • rauzyVeechLenIter (R (n + 1)) π y := by
        rw [hyn_eq, rauzyVeechLenIter_smul hc]; congr 1
        rw [show R (n + 1) = R n + η.length by dsimp only [R]; rw [hW_succ n, List.length_append]]
        simp_rw [rauzyVeechLenIter_def]; rw [rauzyVeechIter_add, hret n]
      dsimp only [yn] at hyn_eq
      exact ⟨by rw [Function.iterate_succ_apply', hF_eq, hlen_yn, rvProj_smul hc],
        by rw [birkhoffSum_succ_apply, ih.2, hroof_eq, hlen_yn, hyn_eq, ietTotalLength_smul,
          ietTotalLength_smul, mul_div_mul_left _ _ hc.ne', ← Real.log_mul (div_pos
            hinf.1.ietTotalLength_pos hz_tot).ne' (div_pos hz_tot
            (hinf.isPosLengthVec hπ hm (R (n + 1))).ietTotalLength_pos).ne',
          div_mul_div_cancel₀ hz_tot.ne']⟩
  exact ⟨hinf, hR_mono, hW_succ, horb, hret, fun n ↦ (hbirk n).2⟩

private lemma ae_hasDiscreteSimpleFlag_and_controls_volume {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    let τ := ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)
    let lyap := fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb i / τ
    ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
      HasDiscreteSimpleFlag hπ hm lyap (sympHodgeStar e) ℓ ∧
      ∃ (γ : List Bool) (c : ℝ) (y : 𝒜 → ℝ),
        fvPathPerm γ π = π ∧ 0 < c ∧ ℓ = rvPathMatReal γ π *ᵥ (c • y) ∧
        y ∈ rvSimplexCyl π γ₀ ∧ HasContControls π γ₀ τ y := by
  classical
  intro τ lyap
  have href_ac : rvRefMeasure π γ₀ ≪ rvInvMeasure π γ₀ := fun s hs ↦ by
    have hle := smul_rvRefMeasure_le_rvInvMeasure hπ hm hγ₀_pos hunb s
    rw [smul_apply, smul_eq_mul, hs, nonpos_iff_eq_zero] at hle
    exact (mul_eq_zero.mp hle).resolve_left
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (rvDistConst_pos hπ hm γ₀))).ne'
  let B₀ : Set (𝒜 → ℝ) := toMeasurable (rvRefMeasure π γ₀)
    {y | y ∈ rvSimplexCyl π γ₀ ∧ ¬ HasContControls π γ₀ τ y} ∩ rvSimplexCyl π γ₀
  have hB₀_meas : MeasurableSet B₀ :=
    (measurableSet_toMeasurable _ _).inter (measurableSet_rvSimplexCyl hπ hm γ₀)
  have hB₀_ref_zero : rvRefMeasure π γ₀ B₀ = 0 := measure_mono_null Set.inter_subset_left
    (by rw [measure_toMeasurable]; exact measure_mono_null (fun _ hy ↦ hy.2) (ae_iff.mp
      (href_ac.ae_le (ae_hasContControls_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb))))
  have hB₀_simp_zero : rvSimplexMeasure 𝒜 B₀ = 0 := by
    rw [rvRefMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hB₀_meas,
      Set.inter_eq_left.mpr Set.inter_subset_right] at hB₀_ref_zero
    exact (mul_eq_zero.mp hB₀_ref_zero).resolve_left
      (by rw [rvSimplexMeasure_rvSimplexCyl hπ hm γ₀]; exact ENNReal.inv_ne_zero.mpr (by simp))
  have hcone_vol_zero : volume (rvConeOver B₀) = 0 := by
    have hres := volume_restrict_posLengthSet_ac_rvConeMeasure
      (by rw [← rvSimplexMeasure_apply hB₀_meas, hB₀_simp_zero])
    rwa [Measure.restrict_apply (measurableSet_rvConeOver hB₀_meas),
      Set.inter_eq_left.mpr (fun _ hx ↦ (mem_rvConeOver_iff.mp hx).2)] at hres
  have hnotN : ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
      ℓ ∉ ⋃ γ : List Bool, (fun x ↦ rvPathMatReal γ π *ᵥ x) '' rvConeOver B₀ := by
    have hN_vol : volume (⋃ γ : List Bool,
        (fun x ↦ rvPathMatReal γ π *ᵥ x) '' rvConeOver B₀) = 0 := measure_iUnion_null fun γ ↦ by
      change volume (((rvPathMatReal γ π).mulVecLin : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) '' rvConeOver B₀) = 0
      rw [Measure.addHaar_image_linearMap volume _ (rvConeOver B₀), hcone_vol_zero, mul_zero]
    rw [ae_iff]; convert nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans hN_vol.le)
      using 2; ext x; simp [and_assoc]
  filter_upwards [ae_hasDiscreteSimpleFlag_volume hπ hm hg e he hγ₀_loop hγ₀_pos hunb,
    ae_infinitely_often_rvCylinder_volume hπ hm γ₀, hnotN] with ℓ hdisc hhit hℓnotN
  refine ⟨hdisc, ?_⟩; rcases hdisc with ⟨hinf, -⟩; obtain ⟨n, -, hret, hmem⟩ := hhit 0
  let ℓ' := rauzyVeechLenIter n π ℓ; let γ := rvOrbitWord π ℓ n
  have hℓ_eq : ℓ = rvPathMatReal γ π *ᵥ ℓ' := by
    rw [rvPathMatReal_def, (rvOrbitWord_perm_mat hinf n).2]
    exact ((hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le n)).trans
      (rauzyVeechLenIter_zero π ℓ)).symm
  have hℓ'_cone : ℓ' ∈ rvConeOver (rvSimplexCyl π γ₀) := by rwa [rvConeOver_rvSimplexCyl hπ hm γ₀]
  have htot' : 0 < ietTotalLength ℓ' := ietTotalLength_pos_of_pos hℓ'_cone.2
  refine ⟨γ, ietTotalLength ℓ', rvProj ℓ', (rvOrbitWord_perm_mat hinf n).1.trans hret, htot',
    by rw [rvProj_def, smul_smul, mul_inv_cancel₀ htot'.ne', one_smul]; exact hℓ_eq, hℓ'_cone.1,
    by by_contra hbad; exact hℓnotN (Set.mem_iUnion.mpr ⟨γ, ℓ',
      ⟨⟨subset_toMeasurable _ _ ⟨hℓ'_cone.1, hbad⟩, hℓ'_cone.1⟩, hℓ'_cone.2⟩, hℓ_eq.symm⟩)⟩

private lemma rvOrbitWord_smul (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c) (m : ℕ) :
    rvOrbitWord π (c • ℓ) m = rvOrbitWord π ℓ m := by
  induction m with | zero => rfl | succ m ih =>
    simp only [rvOrbitWord, ih, rauzyVeechPermIter_smul hc, rauzyVeechLenIter_smul hc,
      Pi.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hc]

private lemma cont_lim_of_discrete_factor {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (hunb : IsUnbordered γ₀) {ℓ : 𝒜 → ℝ} {hinf : IsInfinitelyRauzyInducible π ℓ} {r : ℕ → ℕ}
    {F : Fin (2 * g + 1) → Submodule ℝ (ietSymplecticSpace π)} (hr_mono : StrictMono r)
    (hr_iff : ∀ n : ℕ, rauzyVeechPermIter n π ℓ = π ↔ ∃ k, r k = n)
    (ht_top : Tendsto (fun k : ℕ ↦
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ))) atTop atTop)
    (hF_lim : ∀ (i : Fin (2 * g)) (v : ietSymplecticSpace π), v ∈ F i.castSucc → v ∉ F i.succ →
      ∀ (hret_fn : ∀ k, rauzyVeechPermIter (r k) π ℓ = π), Tendsto (fun k ↦
        (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))⁻¹ *
        Real.log (hodgeNorm (ietSymplecticForm π) (sympHodgeStar e)
          (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v))) atTop
        (𝓝 (rvLyap hπ hm e he hγ₀_loop hunb i /
          ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀))))
    {γ : List Bool} (hloop : fvPathPerm γ π = π) {c : ℝ} (hc : 0 < c) {y : 𝒜 → ℝ}
    (hℓ_eq : ℓ = rvPathMatReal γ π *ᵥ (c • y))
    (hctrl : HasContControls π γ₀ (∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)) y) :
    let lyap := fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb i /
      ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)
    ∀ (J : ∀ σ : PermPair 𝒜, Module.End ℝ (ietSymplecticSpace σ)),
      (∀ σ ∈ rauzyClass π, IsCompatibleHodge (ietSymplecticForm σ) (J σ)) →
      ∀ (i : Fin (2 * g)) (v : ietSymplecticSpace π), v ∈ F i.castSucc → v ∉ F i.succ →
        Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm
          (ietSymplecticForm (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π))
          (J (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π))
          (rvKontsevichZorichMap hπ hm ℓ t v))) atTop (𝓝 (lyap i)) ∧
        ∀ (hret_fn : ∀ k : ℕ, rauzyVeechPermIter (r k) π ℓ = π), Tendsto (fun k : ℕ ↦
          (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))⁻¹ *
          Real.log (hodgeNorm (ietSymplecticForm π) (J π)
            (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v))) atTop (𝓝 (lyap i)) := by
  classical
  intro lyap J hJ i v hvin hvout; rcases hctrl with ⟨hcy, hroof, hcol⟩
  let τ : ℝ := ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)
  have hτ_pos := integral_rvInducedRoof_rvInvMeasure_pos hπ hm hγ₀_loop hγ₀_pos hunb
  obtain ⟨c0, C0, hc0, hC0, hbd0⟩ := hodgeNorm_equiv_ambient (isCompatibleHodge_sympHodgeStar e he)
  obtain ⟨cJ, CJ, hcJ, hCJ, hbdJ⟩ := exists_uniform_hodgeNorm_bounds_rauzyClass π J hJ
  have hJπ := hbdJ π ⟨[], rfl⟩; have hv_ne : v ≠ 0 := fun h0 ↦ hvout (h0 ▸ Submodule.zero_mem _)
  let W := fun n ↦ ((rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val).flatten
  let R := fun n ↦ (W n).length
  obtain ⟨hinf_y, hR_mono, hW_succ, horb, hret_R, hbirk⟩ :=
    orbit_return_words_of_mem hπ hm hγ₀_loop hunb hcy
  let ℓ' := c • y; have hℓ'_pos : IsPosLengthVec ℓ' := fun α ↦ mul_pos hc (hinf_y.1 α)
  have hiterL := rvIter_of_mulVec_rvPathMat hπ hm γ hℓ'_pos; dsimp only at hiterL
  rw [show (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ ℓ' = ℓ from
    by rw [← rvPathMatReal_def, hℓ_eq]] at hiterL
  let L := γ.length; have hpermL : rauzyVeechPermIter L π ℓ = π := hiterL.2.1.trans hloop
  have hlenL : rauzyVeechLenIter L π ℓ = ℓ' := hiterL.2.2.1; have horbL := hiterL.2.2.2.2
  let s₀ := Real.log (ietTotalLength ℓ / ietTotalLength ℓ')
  let t_ℓ := fun m ↦ Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter m π ℓ))
  let t_y := fun k ↦ Real.log (ietTotalLength y / ietTotalLength (rauzyVeechLenIter k π y))
  have hiter_shift : ∀ k, rauzyVeechPermIter (L + k) π ℓ = rauzyVeechPermIter k π y ∧
      rauzyVeechLenIter (L + k) π ℓ = c • rauzyVeechLenIter k π y := fun k ↦ by
    rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, rauzyVeechIter_add L k π ℓ,
      hpermL, hlenL, fvRauzyIter_smul hc]; exact ⟨rfl, rfl⟩
  have htime_shift : ∀ k, t_ℓ (L + k) = s₀ + t_y k := fun k ↦ by
    have htot_y := hinf_y.1.ietTotalLength_pos; dsimp only [t_ℓ, t_y, s₀]
    rw [(hiter_shift k).2, ietTotalLength_smul, ← Real.log_mul
      (div_pos hinf.1.ietTotalLength_pos hℓ'_pos.ietTotalLength_pos).ne'
      (div_pos htot_y (hinf_y.isPosLengthVec hπ hm k).ietTotalLength_pos).ne']
    congr 1; dsimp only [ℓ']; rw [ietTotalLength_smul]; field_simp [hc.ne', htot_y.ne']
  have hret_LR : ∀ n, rauzyVeechPermIter (L + R n) π ℓ = π :=
    fun n ↦ (hiter_shift (R n)).1.trans (hret_R n)
  let kOf : ℕ → ℕ := fun n ↦ Classical.choose ((hr_iff (L + R n)).mp (hret_LR n))
  have hkOf_eq : ∀ n, r (kOf n) = L + R n :=
    fun n ↦ Classical.choose_spec ((hr_iff (L + R n)).mp (hret_LR n))
  have hkOf_atTop : Tendsto kOf atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨r N, fun n hn ↦
    hr_mono.le_iff_le.mp <|
      (hkOf_eq n).symm ▸ hn.trans ((hR_mono.id_le n).trans (Nat.le_add_left _ _))⟩
  have hret_fn : ∀ k, rauzyVeechPermIter (r k) π ℓ = π := fun k ↦ (hr_iff (r k)).mpr ⟨k, rfl⟩
  have hlim_disc0 := hF_lim i v hvin hvout hret_fn
  refine ⟨?_, fun hret_fn' ↦ ?_⟩
  · have ht_y_mono := log_ietTotalLength_ratio_strictMono hπ hm hinf_y
    have ht_R : Tendsto (fun n ↦ t_y (R n) / (n : ℝ)) atTop (𝓝 τ) :=
      hroof.congr fun n ↦ by dsimp only [t_y]; rw [hbirk n]
    have ht_R_succ : Tendsto (fun n ↦ t_y (R (n + 1)) / (n : ℝ)) atTop (𝓝 τ) := by
      have hr1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) :=
        (add_zero (1 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl
      refine (one_mul τ ▸ hr1.mul (ht_R.comp (tendsto_add_atTop_nat 1))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Pi.mul_apply, Function.comp_apply]; push_cast; field_simp [h0, h1]
    have hnb_ex : ∀ t', ∃ n, rvStepCount π y t' < R n :=
      fun t' ↦ ⟨rvStepCount π y t' + 1, lt_of_lt_of_le (Nat.lt_succ_self _) (hR_mono.id_le _)⟩
    let nb : ℝ → ℕ := fun t' ↦ Nat.find (hnb_ex t') - 1
    have hnb_spec : ∀ t', R 1 ≤ rvStepCount π y t' →
        R (nb t') ≤ rvStepCount π y t' ∧ rvStepCount π y t' < R (nb t' + 1) ∧ 1 ≤ nb t' := by
      intro t' hm1
      have hm2 : 2 ≤ Nat.find (hnb_ex t') := by
        by_contra hlt; have hle := hR_mono.monotone (show Nat.find (hnb_ex t') ≤ 1 by omega)
        exact (lt_of_le_of_lt hm1 (lt_of_lt_of_le (Nat.find_spec (hnb_ex t')) hle)).ne rfl
      refine ⟨not_lt.mp (Nat.find_min (hnb_ex t') (by dsimp only [nb]; omega)), ?_,
        by dsimp only [nb]; omega⟩
      simpa only [show nb t' + 1 = Nat.find (hnb_ex t') by dsimp only [nb]; omega] using
        Nat.find_spec (hnb_ex t')
    have hm_y_atTop : Tendsto (fun t ↦ rvStepCount π y (t - s₀)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨s₀ + max (t_y N) 0, fun t ht ↦ by
        have hbr := (rvStepCount_eq_iff hπ hm hinf_y (by linarith [le_max_right (t_y N) 0])
          (rvStepCount π y (t - s₀))).mp rfl
        have := ht_y_mono.lt_iff_lt.mp (show t_y N < t_y (rvStepCount π y (t - s₀) + 1) by
          dsimp only [t_y]; linarith [le_max_left (t_y N) 0, hbr.2]); omega⟩
    have hnt_atTop : Tendsto (fun t ↦ nb (t - s₀)) atTop atTop := tendsto_atTop_atTop.mpr fun N ↦
      eventually_atTop.mp <| by
        filter_upwards [hm_y_atTop.eventually_ge_atTop (max (R 1) (R N))] with t ht
        have := hR_mono.lt_iff_lt.mp (lt_of_le_of_lt (le_trans (le_max_right _ _) ht)
          (hnb_spec (t - s₀) (le_trans (le_max_left _ _) ht)).2.1); omega
    have hsub_div : Tendsto (fun t ↦ (t - s₀) / (nb (t - s₀) : ℝ)) atTop (𝓝 τ) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht_R.comp hnt_atTop) (ht_R_succ.comp hnt_atTop)
        (by filter_upwards [eventually_ge_atTop s₀, hm_y_atTop.eventually_ge_atTop (R 1)] with t hs
              hm1; exact div_le_div_of_nonneg_right ((ht_y_mono.monotone (hnb_spec _ hm1).1).trans
                ((rvStepCount_eq_iff hπ hm hinf_y (sub_nonneg.mpr hs) _).mp rfl).1)
              (Nat.cast_nonneg _))
        (by filter_upwards [eventually_ge_atTop s₀, hm_y_atTop.eventually_ge_atTop (R 1)] with t hs
              hm1; exact div_le_div_of_nonneg_right (((rvStepCount_eq_iff hπ hm hinf_y
                (sub_nonneg.mpr hs) _).mp rfl).2.le.trans (ht_y_mono.monotone (hnb_spec _ hm1).2.1))
              (Nat.cast_nonneg _))
    have hs0_div : Tendsto (fun t ↦ s₀ / (nb (t - s₀) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hnt_atTop
    have ht_div : Tendsto (fun t ↦ t / (nb (t - s₀) : ℝ)) atTop (𝓝 τ) :=
      (add_zero τ ▸ hsub_div.add hs0_div).congr fun _ ↦ by ring
    have ht_ratio_ℓ : Tendsto (fun t ↦ t_ℓ (r (kOf (nb (t - s₀)))) / t) atTop (𝓝 1) := by
      have htℓ : Tendsto (fun t ↦ t_ℓ (r (kOf (nb (t - s₀)))) / (nb (t - s₀) : ℝ)) atTop (𝓝 τ) :=
        (zero_add τ ▸ hs0_div.add (ht_R.comp hnt_atTop)).congr fun t ↦ by
          dsimp only [Function.comp_apply]; rw [hkOf_eq, htime_shift, add_div]
      refine (div_self hτ_pos.ne' ▸ htℓ.div ht_div hτ_pos.ne').congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hnt_atTop.eventually_ge_atTop 1] with t ht0 hnb1
      have : (nb (t - s₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Pi.div_apply]; field_simp [this, ht0.ne']
    let fCont : ℝ → ℝ := fun t ↦ t⁻¹ * Real.log (hodgeNorm
      (ietSymplecticForm (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π))
      (J (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π)) (rvKontsevichZorichMap hπ hm ℓ t v))
    let gCont : ℝ → ℝ := fun t ↦ t⁻¹ * Real.log (hodgeNorm (ietSymplecticForm π) (sympHodgeStar e)
      (rauzyVeechReturnEnd hπ hm hinf (hret_fn (kOf (nb (t - s₀)))) v))
    have hmain_term : Tendsto gCont atTop (𝓝 (lyap i)) := by
      refine (one_mul (lyap i) ▸
        ht_ratio_ℓ.mul (hlim_disc0.comp (hkOf_atTop.comp hnt_atTop))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hnt_atTop.eventually_ge_atTop 1] with t ht0 hnb1
      have htℓ_pos : 0 < t_ℓ (r (kOf (nb (t - s₀)))) := by
        rw [← show t_ℓ 0 = 0 by dsimp only [t_ℓ]; rw [rauzyVeechLenIter_zero,
          div_self hinf.1.ietTotalLength_pos.ne', Real.log_one]]
        refine log_ietTotalLength_ratio_strictMono hπ hm hinf ?_
        rw [hkOf_eq]; exact lt_of_lt_of_le hnb1 ((hR_mono.id_le _).trans (Nat.le_add_left _ _))
      dsimp only [Pi.mul_apply, Function.comp_apply, gCont, t_ℓ] at htℓ_pos ⊢
      field_simp [ht0.ne', htℓ_pos.ne']
    let d := Fintype.card 𝒜; let DF : ℝ := (d : ℝ) * (d.factorial : ℝ)
    let C_m := max (max ((CJ / c0) * DF) ((C0 / cJ) * DF)) 1
    have hC_m_pos : 0 < C_m := lt_of_lt_of_le one_pos (le_max_right _ _)
    let errBd : ℕ → ℝ := fun n ↦ Real.log C_m +
      (d : ℝ) * Real.log (fvMaxCS π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) : ℝ)
    have herr_tendsto : Tendsto (fun t ↦ errBd (nb (t - s₀)) / t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ errBd n / (n : ℝ)) atTop (𝓝 0) :=
        (zero_add (0 : ℝ) ▸ ((tendsto_const_nhds (x := Real.log C_m)).div_atTop
          tendsto_natCast_atTop_atTop).add (mul_zero (d : ℝ) ▸ (tendsto_const_nhds
            (x := (d : ℝ))).mul hcol)).congr fun n ↦ by dsimp only [errBd, Pi.mul_apply]; ring
      refine (zero_div τ ▸ (h1.comp hnt_atTop).div ht_div hτ_pos.ne').congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hnt_atTop.eventually_ge_atTop 1] with t ht0 hnb1
      have : (nb (t - s₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Pi.div_apply, Function.comp_apply]; field_simp [this, ht0.ne']
    have hbd_cont : ∀ᶠ t : ℝ in atTop, -(errBd (nb (t - s₀)) / t) ≤ fCont t - gCont t ∧
        fCont t - gCont t ≤ errBd (nb (t - s₀)) / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop s₀,
        hm_y_atTop.eventually_ge_atTop (R 1)] with t ht0 hts hm1
      let n := nb (t - s₀); have hsp := hnb_spec (t - s₀) hm1; let m_y := rvStepCount π y (t - s₀)
      have hm_eq : rvStepCount π ℓ t = L + m_y := by
        have hbr := (rvStepCount_eq_iff hπ hm hinf_y (sub_nonneg.mpr hts) m_y).mp rfl
        exact (rvStepCount_eq_iff hπ hm hinf ht0.le (L + m_y)).mpr
          ⟨by change t_ℓ (L + m_y) ≤ t; rw [htime_shift m_y]; linarith [hbr.1],
           by change t < t_ℓ (L + m_y + 1); rw [Nat.add_assoc, htime_shift]; linarith [hbr.2]⟩
      let η := rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y); let u := η.take (m_y - R n)
      have horb_y : rvOrbitWord π y m_y = W n ++ u := by
        have h1 := rvOrbitWord_take π y hsp.2.1.le; rw [horb (n + 1), hW_succ n] at h1
        rw [← h1, List.take_append, List.take_of_length_le (show (W n).length ≤ m_y from hsp.1)]
      have horb_ℓ : rvOrbitWord π ℓ (rvStepCount π ℓ t) = (γ ++ W n) ++ u := by
        rw [hm_eq, rvOrbitWord_add', horbL, hpermL, hlenL, rvOrbitWord_smul π y hc m_y,
          horb_y, List.append_assoc]
      have hret_perm : fvPathPerm (γ ++ W n) π = π := by
        rw [fvPathPerm_append, hloop]
        exact rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y)
      let w₀ := rauzyVeechReturnEnd hπ hm hinf (hret_fn (kOf n)) v
      have hw₀_amb_pos : 0 < ‖(w₀ : 𝒜 → ℝ)‖ := norm_pos_iff.mpr fun h0 ↦
        returnEnd_ne_zero hπ hm hinf (hret_fn (kOf n)) hv_ne (Subtype.ext h0)
      have hKZ_val : ((rvKontsevichZorichMap hπ hm ℓ t v : _) : 𝒜 → ℝ) =
          ((rvPathMap hπ hm u w₀ : _) : 𝒜 → ℝ) := by
        simp only [rvKontsevichZorichMap_def, horb_ℓ, rvPathMap_apply, rvPathMatReal_def,
          fvPathMat_append, hret_perm, map_intCast_mul_mat_trc, Matrix.transpose_mul,
          ← Matrix.mulVec_mulVec]; congr 1
        simp only [w₀, rauzyVeechReturnEnd_apply]
        rw [← (rvOrbitWord_perm_mat hinf (r (kOf n))).2, hkOf_eq n, rvOrbitWord_add', horbL,
          hpermL, hlenL, rvOrbitWord_smul π y hc (R n), horb n, fvPathMat_append,
          map_intCast_mul_mat_trc, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have hKZ_norm_eq := congrArg norm hKZ_val
      have hKZ_amb := norm_rvPathMap_ratio_bound hπ hm u w₀
      have hmax_pos : (0 : ℝ) < (fvMaxCS π η : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm η)
      let K := DF * (fvMaxCS π η : ℝ) ^ d; have hK_pos : 0 ≤ K := by positivity
      have hK_le : (d : ℝ) * ((d.factorial : ℝ) * (fvMaxCS π u : ℝ) ^ d) ≤ K :=
        (mul_assoc (d : ℝ) (d.factorial : ℝ) _).symm.trans_le <| mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (fvMaxCS π u : ℝ))
            (Nat.cast_le.mpr (rvMaxColSum_le_of_prefix hπ hm (List.take_prefix _ _))) d)
          (by positivity)
      have hE_log : Real.log (C_m * (fvMaxCS π η : ℝ) ^ d) = errBd n := by
        dsimp only [errBd]; rw [Real.log_mul hC_m_pos.ne' (pow_pos hmax_pos d).ne', Real.log_pow]
      dsimp only [fCont, gCont]; rw [← hE_log]
      exact inv_mul_log_hodgeNorm_diff_le ht0 hw₀_amb_pos hK_pos
        (mul_pos hC_m_pos (pow_pos hmax_pos d)) hc0 hC0.le hcJ hCJ.le (hbd0 w₀)
        (hbdJ (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π)
          ⟨rvOrbitWord π ℓ (rvStepCount π ℓ t), rfl⟩ (rvKontsevichZorichMap hπ hm ℓ t v))
        (hKZ_norm_eq ▸ hKZ_amb.1.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)))
        (hKZ_norm_eq ▸ hKZ_amb.2.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)))
        ((mul_assoc _ _ _).symm.trans_le <| mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (pow_nonneg hmax_pos.le d))
        ((mul_assoc _ _ _).symm.trans_le <| mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (pow_nonneg hmax_pos.le d))
    exact ((add_zero (lyap i) ▸ hmain_term.add (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((neg_zero : -(0 : ℝ) = 0) ▸ herr_tendsto.neg) herr_tendsto (hbd_cont.mono fun _ h ↦ h.1)
      (hbd_cont.mono fun _ h ↦ h.2))).congr fun t ↦ by dsimp only [fCont]; ring)
  · let M := max (max (C0 / cJ) (CJ / c0)) 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h_err : Tendsto (fun k ↦ Real.log M / t_ℓ (r k)) atTop (𝓝 0) :=
      (mul_zero (Real.log M) ▸ (tendsto_const_nhds (x := Real.log M)).mul
        (tendsto_inv_atTop_zero.comp ht_top)).congr fun _ ↦ (div_eq_mul_inv _ _).symm
    let fDisc : ℕ → ℝ := fun k ↦ (t_ℓ (r k))⁻¹ * Real.log (hodgeNorm (ietSymplecticForm π) (J π)
      (rauzyVeechReturnEnd hπ hm hinf (hret_fn' k) v))
    let gDisc : ℕ → ℝ := fun k ↦ (t_ℓ (r k))⁻¹ * Real.log (hodgeNorm (ietSymplecticForm π)
      (sympHodgeStar e) (rauzyVeechReturnEnd hπ hm hinf (hret_fn' k) v))
    have hbd_disc : ∀ᶠ k in atTop, -(Real.log M / t_ℓ (r k)) ≤ fDisc k - gDisc k ∧
        fDisc k - gDisc k ≤ Real.log M / t_ℓ (r k) := by
      filter_upwards [ht_top.eventually_gt_atTop 0] with k hk_pos
      let w := rauzyVeechReturnEnd hπ hm hinf (hret_fn' k) v
      have hw_amb : 0 < ‖(w : 𝒜 → ℝ)‖ :=
        norm_pos_iff.mpr fun h0 ↦ returnEnd_ne_zero hπ hm hinf (hret_fn' k) hv_ne (Subtype.ext h0)
      exact inv_mul_log_hodgeNorm_diff_le hk_pos hw_amb zero_le_one hM_pos hc0 hC0.le hcJ hCJ.le
        (hbd0 w) (hJπ w) (by rw [one_mul]) (by rw [one_mul])
        (by rw [mul_one]; exact (le_max_left _ _).trans (le_max_left _ _))
        (by rw [mul_one]; exact (le_max_right _ _).trans (le_max_left _ _))
    exact ((add_zero (lyap i) ▸ (hF_lim i v hvin hvout hret_fn').add
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' ((neg_zero : -(0 : ℝ) = 0) ▸ h_err.neg) h_err
        (hbd_disc.mono fun _ h ↦ h.1) (hbd_disc.mono fun _ h ↦ h.2))).congr
      fun _ ↦ by dsimp only [fDisc]; ring)

end ContinuousSimpleLyapunov

/-- **Forni–Avila–Viana Kontsevich–Zorich Simplicity Theorem** (G. Forni, *Ann. of Math.* (2)
**155** (2002), 1–103, `doi:10.2307/3062150`; A. Avila and M. Viana, *Acta Math.* **198** (2007),
1–56, `doi:10.1007/s11511-007-0012-1`): on the canonical $2g$-dimensional real symplectic
homology space `Dynamics.ietSymplecticSpace π` (`g ≥ 1`) of any irreducible IET permutation pair
`π` (`2 ≤ |𝒜|`), there exist strictly decreasing, symplectically symmetric Lyapunov exponents
`lyap 0 > ... > lyap (g - 1) > 0 > ... > lyap (2 * g - 1)` such that for Lebesgue-almost every
positive length vector `ℓ : 𝒜 → ℝ`, `(π, ℓ)` is infinitely Rauzy–Veech inducible with exhaustive
return times `0 = r 0 < r 1 < ...` (`t_{r_k} → +∞`, `t_{r_{k+1}} / t_{r_k} → 1`) and admits a
complete decreasing symplectic-orthogonal flag `F 0 = ⊤ > ... > F (2g) = ⊥` (`F k ⊥ F (2g - k)`)
along which, for every compatible Hodge family `J` on `Dynamics.rauzyClass π`, every `i`, and every
`v ∈ F i.castSucc \ F i.succ`, the exponential growth rate equals `lyap i` both along the
canonical continuous-time forward Rauzy–Veech suspension semiflow / Kontsevich–Zorich cocycle
`PaperLib.Dynamics.rvKontsevichZorichMap` as `t → +∞` and along all return monodromies
`Dynamics.rauzyVeechReturnEnd` as `k → ∞`. -/
theorem forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (hdim : Module.finrank ℝ (ietSymplecticSpace π) = 2 * g) :
    ∃ lyap : Fin (2 * g) → ℝ, StrictAnti lyap ∧ (∀ i : Fin (2 * g), lyap i.rev = -lyap i) ∧
      (∀ i : Fin (2 * g), i.1 < g → 0 < lyap i) ∧
      (∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
        ∃ (hinf : IsInfinitelyRauzyInducible π ℓ) (r : ℕ → ℕ)
          (F : Fin (2 * g + 1) → Submodule ℝ (ietSymplecticSpace π)),
          r 0 = 0 ∧ StrictMono r ∧ (∀ n : ℕ, rauzyVeechPermIter n π ℓ = π ↔ ∃ k, r k = n) ∧
          Tendsto (fun k : ℕ ↦
            Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))
            atTop atTop ∧
          Tendsto (fun k : ℕ ↦
            Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r (k + 1)) π ℓ)) /
            Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))
            atTop (𝓝 1) ∧
          F 0 = ⊤ ∧ F (Fin.last (2 * g)) = ⊥ ∧ Antitone F ∧
          (∀ k : Fin (2 * g + 1), Module.finrank ℝ (F k) = 2 * g - k.1) ∧
          (∀ (k : Fin (2 * g + 1)) (u v : ietSymplecticSpace π),
            u ∈ F k → v ∈ F ⟨2 * g - k.1, by omega⟩ → ietSymplecticForm π u v = 0) ∧
          (∀ (J : ∀ σ : PermPair 𝒜, Module.End ℝ (ietSymplecticSpace σ)),
            (∀ σ ∈ rauzyClass π, IsCompatibleHodge (ietSymplecticForm σ) (J σ)) →
            ∀ (i : Fin (2 * g)) (v : ietSymplecticSpace π), v ∈ F i.castSucc → v ∉ F i.succ →
              Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm
                (ietSymplecticForm (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π))
                (J (fvPathPerm (rvOrbitWord π ℓ (rvStepCount π ℓ t)) π))
                (rvKontsevichZorichMap hπ hm ℓ t v))) atTop (𝓝 (lyap i)) ∧
              ∀ (hret_fn : ∀ k : ℕ, rauzyVeechPermIter (r k) π ℓ = π), Tendsto (fun k : ℕ ↦
                (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))⁻¹ *
                Real.log (hodgeNorm (ietSymplecticForm π) (J π)
                  (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v))) atTop (𝓝 (lyap i)))) := by
  classical
  obtain ⟨e, he⟩ := exists_symplectic_equiv_std (fun u v ↦ ietSymplecticForm_skew π v u)
    (nondegenerate_ietSymplecticForm π) hdim
  obtain ⟨γ₀, hunb, hγ₀_loop, hγ₀_ge⟩ := exists_neat_pos_rvLoop hπ hm
  have hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β :=
    fun α β ↦ lt_of_lt_of_le zero_lt_one (hγ₀_ge α β)
  let τ : ℝ := ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)
  have hτ_pos := integral_rvInducedRoof_rvInvMeasure_pos hπ hm hγ₀_loop hγ₀_pos hunb
  let lyap : Fin (2 * g) → ℝ := fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb i / τ
  have hanti : StrictAnti lyap := fun i j hij ↦
    div_lt_div_of_pos_right (strictAnti_rvLyap hπ hm e he hγ₀_loop hγ₀_pos hunb hij) hτ_pos
  have hsym : ∀ i : Fin (2 * g), lyap i.rev = -lyap i := fun i ↦ by
    dsimp only [lyap]; rw [rvLyap_rev hπ hm e he hγ₀_loop hunb i, neg_div]
  refine ⟨lyap, hanti, hsym, fun i hi ↦
    div_pos (rvLyap_pos_of_lt hπ hm e he hγ₀_loop hγ₀_pos hunb hi) hτ_pos, ?_⟩
  filter_upwards [ae_hasDiscreteSimpleFlag_and_controls_volume hπ hm hg e he hγ₀_loop hγ₀_pos hunb]
    with ℓ ⟨⟨hinf, r, F, hr0, hr_mono, hr_iff, ht_top, ht_ratio, hF0, hFlast, hF_anti, hF_dim,
      hF_lim⟩, γ, c, y, hloop, hc, hℓ_eq, _, hctrl⟩
  have hret0 : ∀ k : ℕ, rauzyVeechPermIter (r k) π ℓ = π := fun k ↦ (hr_iff (r k)).mpr ⟨k, rfl⟩
  exact ⟨hinf, r, F, hr0, hr_mono, hr_iff, ht_top, ht_ratio, hF0, hFlast, hF_anti, hF_dim,
    symplectic_flag_orthogonal_of_lyap (isCompatibleHodge_sympHodgeStar e he) hanti hsym
      (fun k u v ↦ ietSymplecticForm_rauzyVeechReturnEnd hπ hm hinf (hret0 k) u v) ht_top hFlast
      (fun i v hvin hvout ↦ hF_lim i v hvin hvout hret0),
    cont_lim_of_discrete_factor hπ hm e he hγ₀_loop hγ₀_pos hunb hr_mono hr_iff ht_top hF_lim
      hloop hc hℓ_eq hctrl⟩

end RauzyVeechSymplectic

end PaperLib.Dynamics
end
