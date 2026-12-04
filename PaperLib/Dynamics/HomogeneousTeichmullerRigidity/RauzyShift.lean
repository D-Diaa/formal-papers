module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyFwdLimit
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Backward Natural Extension of the Induced Rauzy–Veech Map

This module constructs the backward natural extension `(RvNatExt π γ₀, rvNatExtShift,
rvNatExtMeasure)` of the induced first-return Rauzy–Veech map `(Δ₀, F, ν₀)` via Ionescu–Tulcea
(`ProbabilityTheory.Kernel.trajMeasure`):

1. **Backward weight regularity (`BackWeightReg`)**: continuity of `rvBackMap` and `rvBackWeight`,
   and uniform bounded distortion of `wordWeight` for `(rvBackMap, rvBackWeight)`.
2. **Natural extension (`NatExt`)**: `RvNatExtSpace`, `RvNatExt`, `rvInvMeasureCyl`, Markov kernel
   `rvBackKernel`, trajectory measure `rvNatExtMeasure`, exact finite-dimensional cylinder formula,
   forward shift `rvNatExtShift`, and `measurePreserving_rvNatExtShift`. -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction Matrix
  ProbabilityTheory
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function
  ProbabilityTheory

namespace Dynamics

/-! ### 1. Continuity and Distortion of Backward Weights -/

section BackWeightReg

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

lemma continuous_rvBackMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (η : FirstReturnWord π γ₀) :
    Continuous (rvBackMap hπ hm hγ₀_pos η) := by
  classical
  have hlin : Continuous fun y : RvCylCompact π γ₀ ↦ rvPathMatReal η.1 π *ᵥ y.1 :=
    (Matrix.toLin' (rvPathMatReal η.1 π)).continuous_of_finiteDimensional.comp
      continuous_subtype_val
  have htot : Continuous fun y : RvCylCompact π γ₀ ↦
      ietTotalLength (rvPathMatReal η.1 π *ᵥ y.1) := by
    change Continuous fun y : RvCylCompact π γ₀ ↦ ∑ α : 𝒜, (rvPathMatReal η.1 π *ᵥ y.1) α
    fun_prop
  have hne : ∀ y : RvCylCompact π γ₀, ietTotalLength (rvPathMatReal η.1 π *ᵥ y.1) ≠ 0 := by
    intro y
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    have hdet : (rvPathMatReal η.1 π).det ≠ 0 := by
      rw [det_rvPathMatReal hπ hm η.1]; exact one_ne_zero
    exact (ietTotalLength_pos_of_pos (isPosLengthVec_mulVec_of_nonneg_det_ne_zero
      (rvPathMatReal_entry_nonneg η.1 π) hdet hyS.1)).ne'
  have hval : Continuous fun y : RvCylCompact π γ₀ ↦ (rvBackMap hπ hm hγ₀_pos η y).1 := by
    have heq : (fun y : RvCylCompact π γ₀ ↦ (rvBackMap hπ hm hγ₀_pos η y).1) =
        fun y : RvCylCompact π γ₀ ↦
          (ietTotalLength (rvPathMatReal η.1 π *ᵥ y.1))⁻¹ • (rvPathMatReal η.1 π *ᵥ y.1) := by
      funext y
      rw [rvBackMap_val, rvProjAction_def, rvProj_def]
    rw [heq]
    exact (htot.inv₀ hne).smul hlin
  exact hval.subtype_mk _

lemma continuous_rvInvDensity_cyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Continuous fun y : RvCylCompact π γ₀ ↦ rvInvDensity π γ₀ y.1 := by
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hL_nn : 0 ≤ rvJacLipConst π γ₀ * rvDistConst π γ₀ :=
    mul_nonneg (rvJacLipConst_pos hπ hm γ₀).le (rvDistConst_pos hπ hm γ₀).le
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
  refine ⟨ε / (rvJacLipConst π γ₀ * rvDistConst π γ₀ + 1), by positivity, fun x hxy ↦ ?_⟩
  rw [Real.dist_eq]
  have hlip := hspec.2.2.2.1 x.1 x.2 y.1 y.2
  have hnorm : ‖x.1 - y.1‖ = dist x y := (dist_eq_norm x.1 y.1).symm
  rw [hnorm] at hlip
  calc |rvInvDensity π γ₀ x.1 - rvInvDensity π γ₀ y.1|
      ≤ rvJacLipConst π γ₀ * rvDistConst π γ₀ * dist x y := hlip
    _ ≤ (rvJacLipConst π γ₀ * rvDistConst π γ₀ + 1) * dist x y := by
        gcongr; linarith
    _ < (rvJacLipConst π γ₀ * rvDistConst π γ₀ + 1) *
          (ε / (rvJacLipConst π γ₀ * rvDistConst π γ₀ + 1)) := by
        exact mul_lt_mul_of_pos_left hxy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

lemma continuous_rvBackWeight {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (η : FirstReturnWord π γ₀) :
    Continuous (rvBackWeight π γ₀ η) := by
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hD_pos := rvDistConst_pos hπ hm γ₀
  have hjac_cont : Continuous fun y : RvCylCompact π γ₀ ↦ rvJac π η.1 y.1 := by
    refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    have hL_pos : 0 < rvJacLipConst π γ₀ * rvJac π η.1 y.1 :=
      mul_pos (rvJacLipConst_pos hπ hm γ₀) (rvJac_pos hπ hm η.1 hyS.1)
    refine ⟨ε / (rvJacLipConst π γ₀ * rvJac π η.1 y.1), div_pos hε hL_pos, fun x hxy ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip := abs_rvJac_sub_le hπ hm hγ₀_pos η.1 x.2 y.2
    rw [← dist_eq_norm x.1 y.1] at hlip
    calc |rvJac π η.1 x.1 - rvJac π η.1 y.1|
        ≤ rvJacLipConst π γ₀ * rvJac π η.1 y.1 * dist x y := hlip
      _ < rvJacLipConst π γ₀ * rvJac π η.1 y.1 *
            (ε / (rvJacLipConst π γ₀ * rvJac π η.1 y.1)) :=
          mul_lt_mul_of_pos_left hxy hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hρ_cont := continuous_rvInvDensity_cyl hπ hm hγ₀_pos hunb
  have hρ_comp : Continuous fun y : RvCylCompact π γ₀ ↦
      rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1) :=
    hρ_cont.comp (continuous_rvBackMap hπ hm hγ₀_pos η)
  have hρ_ne : ∀ y : RvCylCompact π γ₀, rvInvDensity π γ₀ y.1 ≠ 0 := fun y ↦
    (lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 y.1 y.2).1).ne'
  have heq : rvBackWeight π γ₀ η = fun y : RvCylCompact π γ₀ ↦
      rvJac π η.1 y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1) /
        rvInvDensity π γ₀ y.1 := funext fun y ↦ rvBackWeight_def π γ₀ η y
  rw [heq]
  exact (hjac_cont.mul hρ_comp).div hρ_cont hρ_ne

lemma wordWeight_rvBackWeight_distortion {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (l : List (FirstReturnWord π γ₀)) (x y : RvCylCompact π γ₀) :
    wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l x ≤
      (rvDistConst π γ₀) ^ 5 *
        wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l y := by
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  set D₀ : ℝ := rvDistConst π γ₀
  have hD₀_pos : 0 < D₀ := rvDistConst_pos hπ hm γ₀
  rw [wordWeight_rvBackWeight_eq hπ hm hγ₀_pos hunb l x,
    wordWeight_rvBackWeight_eq hπ hm hγ₀_pos hunb l y]
  have hTx : rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) x.1 ∈
      closure (rvSimplexCyl π γ₀) := by
    rw [← wordMap_rvBackMap_val hπ hm hγ₀_pos l x]
    exact (wordMap (rvBackMap hπ hm hγ₀_pos) l x).2
  have hTy : rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) y.1 ∈
      closure (rvSimplexCyl π γ₀) := by
    rw [← wordMap_rvBackMap_val hπ hm hγ₀_pos l y]
    exact (wordMap (rvBackMap hπ hm hγ₀_pos) l y).2
  have hjac_le := rvJac_le_dist_mul hπ hm hγ₀_pos (l.reverse.map Subtype.val).flatten x.2 y.2
  have hjac_y_nn : 0 ≤ rvJac π (l.reverse.map Subtype.val).flatten y.1 :=
    (rvJac_pos hπ hm _ (closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2).1).le
  have hρx := hspec.2.1 x.1 x.2
  have hρy := hspec.2.1 y.1 y.2
  have hρTx := hspec.2.1 _ hTx
  have hρTy := hspec.2.1 _ hTy
  have hρx_pos : 0 < rvInvDensity π γ₀ x.1 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hρx.1
  have hρy_pos : 0 < rvInvDensity π γ₀ y.1 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hρy.1
  have hρTy_pos : 0 < rvInvDensity π γ₀
      (rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) y.1) :=
    lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hρTy.1
  have h1 : rvJac π (l.reverse.map Subtype.val).flatten x.1 *
        rvInvDensity π γ₀
          (rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) x.1) /
        rvInvDensity π γ₀ x.1 ≤
      (D₀ * rvJac π (l.reverse.map Subtype.val).flatten y.1) * D₀ / D₀⁻¹ := by
    refine div_le_div₀ (by positivity) ?_ (inv_pos.mpr hD₀_pos) hρx.1
    exact mul_le_mul hjac_le hρTx.2 (le_trans (inv_nonneg.mpr hD₀_pos.le) hρTx.1)
      (mul_nonneg hD₀_pos.le hjac_y_nn)
  have h2 : rvJac π (l.reverse.map Subtype.val).flatten y.1 * D₀⁻¹ / D₀ ≤
      rvJac π (l.reverse.map Subtype.val).flatten y.1 *
        rvInvDensity π γ₀
          (rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) y.1) /
        rvInvDensity π γ₀ y.1 := by
    refine div_le_div₀ (by positivity) ?_ hρy_pos hρy.2
    exact mul_le_mul_of_nonneg_left hρTy.1 hjac_y_nn
  calc rvJac π (l.reverse.map Subtype.val).flatten x.1 *
          rvInvDensity π γ₀
            (rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) x.1) /
          rvInvDensity π γ₀ x.1
      ≤ (D₀ * rvJac π (l.reverse.map Subtype.val).flatten y.1) * D₀ / D₀⁻¹ := h1
    _ = D₀ ^ 5 * (rvJac π (l.reverse.map Subtype.val).flatten y.1 * D₀⁻¹ / D₀) := by
        field_simp [hD₀_pos.ne']
    _ ≤ D₀ ^ 5 * (rvJac π (l.reverse.map Subtype.val).flatten y.1 *
          rvInvDensity π γ₀
            (rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) y.1) /
          rvInvDensity π γ₀ y.1) := mul_le_mul_of_nonneg_left h2 (by positivity)

end BackWeightReg

/-! ### 2. Backward Natural Extension via Ionescu–Tulcea -/

universe u

section NatExt

variable {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]

/-- Universe-lifted discrete first-return word space matching `RvCylCompact π γ₀`. -/
abbrev RvWordAtom (π : PermPair 𝒜) (γ₀ : List Bool) : Type u :=
  RvDiscrete (ULift.{u} (FirstReturnWord π γ₀))

/-- Coordinate spaces of the backward natural extension: `0 ↦ RvCylCompact π γ₀`,
`n + 1 ↦ RvWordAtom π γ₀`. -/
abbrev RvNatExtSpace (π : PermPair 𝒜) (γ₀ : List Bool) : ℕ → Type u
  | 0 => RvCylCompact π γ₀
  | _ + 1 => RvWordAtom π γ₀

instance instMeasurableSpaceRvNatExtSpace (π : PermPair 𝒜) (γ₀ : List Bool) :
    ∀ n : ℕ, MeasurableSpace (RvNatExtSpace π γ₀ n)
  | 0 => inferInstance
  | _ + 1 => inferInstance

/-- Backward natural extension space `Π n : ℕ, RvNatExtSpace π γ₀ n`. -/
abbrev RvNatExt (π : PermPair 𝒜) (γ₀ : List Bool) : Type u :=
  ∀ n : ℕ, RvNatExtSpace π γ₀ n

/-- Restriction of `rvInvMeasure π γ₀` to the compact cylinder closure `RvCylCompact π γ₀`. -/
noncomputable def rvInvMeasureCyl (π : PermPair 𝒜) (γ₀ : List Bool) :
    Measure (RvCylCompact π γ₀) :=
  (rvInvMeasure π γ₀).comap Subtype.val

lemma rvInvMeasureCyl_def (π : PermPair 𝒜) (γ₀ : List Bool) :
    rvInvMeasureCyl π γ₀ = (rvInvMeasure π γ₀).comap Subtype.val := rfl

lemma rvInvMeasureCyl_apply {π : PermPair 𝒜} {γ₀ : List Bool}
    (E : Set (RvCylCompact π γ₀)) :
    rvInvMeasureCyl π γ₀ E = rvInvMeasure π γ₀ (Subtype.val '' E) := by
  rw [rvInvMeasureCyl_def]
  exact (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).comap_apply _ _

lemma map_val_rvInvMeasureCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    (rvInvMeasureCyl π γ₀).map Subtype.val = rvInvMeasure π γ₀ := by
  have hinv_ac : rvInvMeasure π γ₀ ≪ rvRefMeasure π γ₀ :=
    (Measure.absolutelyContinuous_of_le
      (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hnull : rvInvMeasure π γ₀ (closure (rvSimplexCyl π γ₀))ᶜ = 0 := by
    have href : rvRefMeasure π γ₀ (rvSimplexCyl π γ₀)ᶜ = 0 :=
      ae_iff.mp (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)
    exact hinv_ac (measure_mono_null (Set.compl_subset_compl.mpr subset_closure) href)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe hS,
    rvInvMeasureCyl_apply, Subtype.image_preimage_coe, Set.inter_comm,
    ← Set.sdiff_compl, measure_sdiff_null hnull]

lemma isProbabilityMeasure_rvInvMeasureCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    IsProbabilityMeasure (rvInvMeasureCyl π γ₀) := by
  have hprob := isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  refine ⟨?_⟩
  have hmap := congrArg (fun ν : Measure (𝒜 → ℝ) ↦ ν Set.univ)
    (map_val_rvInvMeasureCyl hπ hm hγ₀_pos hunb)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    hprob.measure_univ] at hmap
  exact hmap

lemma ae_mem_rvSimplexCyl_rvInvMeasureCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ y ∂(rvInvMeasureCyl π γ₀), y.1 ∈ rvSimplexCyl π γ₀ := by
  have hinv_ac : rvInvMeasure π γ₀ ≪ rvRefMeasure π γ₀ :=
    (Measure.absolutelyContinuous_of_le
      (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hae : ∀ᵐ y ∂(rvInvMeasure π γ₀), y ∈ rvSimplexCyl π γ₀ :=
    hinv_ac.ae_le (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)
  have hmp : MeasurePreserving (Subtype.val : RvCylCompact π γ₀ → 𝒜 → ℝ)
      (rvInvMeasureCyl π γ₀) (rvInvMeasure π γ₀) :=
    ⟨measurable_subtype_coe, map_val_rvInvMeasureCyl hπ hm hγ₀_pos hunb⟩
  exact hmp.quasiMeasurePreserving.ae hae

/-- Extract the length-`n` past word list `[u 1, ..., u n]` from an initial prefix
`u : Π i : Iic n, RvNatExtSpace π γ₀ i`. -/
def rvBackTuple {π : PermPair 𝒜} {γ₀ : List Bool} (n : ℕ)
    (u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) : List (FirstReturnWord π γ₀) :=
  List.ofFn fun j : Fin n ↦ (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down

lemma rvBackTuple_def {π : PermPair 𝒜} {γ₀ : List Bool} (n : ℕ)
    (u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) :
    rvBackTuple n u =
      List.ofFn fun j : Fin n ↦ (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down := rfl

/-- Backward state `T_{u_n} ∘ ⋯ ∘ T_{u_1} (u_0) ∈ RvCylCompact π γ₀` along a length-`n` prefix. -/
noncomputable def rvBackState {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (n : ℕ)
    (u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) : RvCylCompact π γ₀ :=
  wordMap (rvBackMap hπ hm hγ₀_pos) (rvBackTuple n u) (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)

lemma rvBackState_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (n : ℕ)
    (u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) :
    rvBackState hπ hm hγ₀_pos n u =
      wordMap (rvBackMap hπ hm hγ₀_pos) (rvBackTuple n u)
        (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩) := rfl

lemma measurable_rvBackState {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (n : ℕ) :
    Measurable (rvBackState hπ hm hγ₀_pos n) := by
  intro S hS
  have hsplit : rvBackState hπ hm hγ₀_pos n ⁻¹' S =
      ⋃ w : Fin n → FirstReturnWord π γ₀,
        (⋂ j : Fin n, { u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i |
            (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down = w j }) ∩
          { u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i |
            wordMap (rvBackMap hπ hm hγ₀_pos) (List.ofFn w)
              (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩) ∈ S } := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred, rvBackState_def, rvBackTuple_def]
    constructor
    · intro hu
      refine ⟨fun j ↦ (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down, fun _ ↦ rfl, hu⟩
    · rintro ⟨w, hw, hS'⟩
      have hfn :
          (fun j : Fin n ↦ (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down) = w :=
        funext hw
      rwa [hfn]
  rw [hsplit]
  refine MeasurableSet.iUnion fun w ↦ ?_
  have hword_cont : Continuous (wordMap (rvBackMap hπ hm hγ₀_pos) (List.ofFn w)) := by
    induction (List.ofFn w) with
    | nil => exact continuous_id
    | cons η rest ih =>
      exact ih.comp (continuous_rvBackMap hπ hm hγ₀_pos η)
  refine (MeasurableSet.iInter fun j ↦ ?_).inter ?_
  · have hpre : { u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i |
        (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down = w j } =
        (fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
          u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩) ⁻¹'
          ({⟨ULift.up (w j)⟩} : Set (RvWordAtom π γ₀)) := by
      ext u
      simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; apply RvDiscrete.ext; exact ULift.ext h
      · intro h; exact congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) h
    rw [hpre]
    exact (measurable_pi_apply (⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩ : Finset.Iic n))
      (show MeasurableSet ({⟨ULift.up (w j)⟩} : Set (RvWordAtom π γ₀)) from trivial)
  · exact (hword_cont.measurable.comp
      (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Finset.Iic n))) hS

/-- Step-`n` backward Markov transition kernel for the natural extension. -/
noncomputable def rvBackKernel {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) (n : ℕ) :
    Kernel (∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) (RvNatExtSpace π γ₀ (n + 1)) :=
  ⟨fun u ↦ Measure.sum fun η : FirstReturnWord π γ₀ ↦
      ENNReal.ofReal (rvBackWeight π γ₀ η (rvBackState hπ hm hγ₀_pos n u)) •
        Measure.dirac (⟨ULift.up η⟩ : RvWordAtom π γ₀), by
    classical
    refine Measure.measurable_of_measurable_coe _ fun S _ ↦ ?_
    have heq : (fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
        (Measure.sum fun η : FirstReturnWord π γ₀ ↦
          ENNReal.ofReal (rvBackWeight π γ₀ η (rvBackState hπ hm hγ₀_pos n u)) •
            Measure.dirac (⟨ULift.up η⟩ : RvWordAtom π γ₀)) S) =
        fun u ↦ ∑' η : FirstReturnWord π γ₀,
          if (⟨ULift.up η⟩ : RvWordAtom π γ₀) ∈ S then
            ENNReal.ofReal (rvBackWeight π γ₀ η (rvBackState hπ hm hγ₀_pos n u))
          else 0 := by
      funext u
      rw [Measure.sum_apply _ (show MeasurableSet S from trivial)]
      refine tsum_congr fun η ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (show MeasurableSet S from trivial)]
      by_cases hη : (⟨ULift.up η⟩ : RvWordAtom π γ₀) ∈ S <;> simp [hη]
    rw [heq]
    refine Measurable.tsum fun η ↦ ?_
    by_cases hη : (⟨ULift.up η⟩ : RvWordAtom π γ₀) ∈ S
    · simp only [hη, ↓reduceIte]
      exact ENNReal.measurable_ofReal.comp
        ((continuous_rvBackWeight hπ hm hγ₀_pos hunb η).measurable.comp
          (measurable_rvBackState hπ hm hγ₀_pos n))
    · simp only [hη, ↓reduceIte]; exact measurable_const⟩

lemma rvBackKernel_apply {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) (n : ℕ)
    (u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) (S : Set (RvWordAtom π γ₀)) :
    rvBackKernel hπ hm hγ₀_pos hunb n u S =
      ∑' η : FirstReturnWord π γ₀,
        let := Classical.propDecidable
        if (⟨ULift.up η⟩ : RvWordAtom π γ₀) ∈ S then
          ENNReal.ofReal (rvBackWeight π γ₀ η (rvBackState hπ hm hγ₀_pos n u))
        else 0 := by
  classical
  change (Measure.sum fun η : FirstReturnWord π γ₀ ↦
      ENNReal.ofReal (rvBackWeight π γ₀ η (rvBackState hπ hm hγ₀_pos n u)) •
        Measure.dirac (⟨ULift.up η⟩ : RvWordAtom π γ₀)) S = _
  rw [Measure.sum_apply _ (show MeasurableSet S from trivial)]
  refine tsum_congr fun η ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (show MeasurableSet S from trivial)]
  by_cases hη : (⟨ULift.up η⟩ : RvWordAtom π γ₀) ∈ S <;> simp [hη]

lemma rvBackKernel_singleton {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) (n : ℕ)
    (u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) (η : FirstReturnWord π γ₀) :
    rvBackKernel hπ hm hγ₀_pos hunb n u ({⟨ULift.up η⟩} : Set (RvWordAtom π γ₀)) =
      ENNReal.ofReal (rvBackWeight π γ₀ η (rvBackState hπ hm hγ₀_pos n u)) := by
  rw [rvBackKernel_apply]
  rw [tsum_eq_single η]
  · simp
  · intro η' hne
    have hneq : (⟨ULift.up η'⟩ : RvWordAtom π γ₀) ≠ ⟨ULift.up η⟩ :=
      fun h ↦ hne (congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) h)
    simp [hneq]

lemma isMarkovKernel_rvBackKernel {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) (n : ℕ) :
    IsMarkovKernel (rvBackKernel hπ hm hγ₀_pos hunb n) := by
  refine ⟨fun u ↦ ⟨?_⟩⟩
  rw [rvBackKernel_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  have hhs := rvBackWeight_hasSum hπ hm hγ₀_pos hunb (rvBackState hπ hm hγ₀_pos n u)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun η ↦ (rvBackWeight_pos hπ hm hγ₀_pos hunb η _).le)
    hhs.summable, hhs.tsum_eq, ENNReal.ofReal_one]

/-- Natural extension probability measure `ν̂` on `RvNatExt π γ₀` via Ionescu–Tulcea. -/
noncomputable def rvNatExtMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    Measure (RvNatExt π γ₀) :=
  @Kernel.trajMeasure (RvNatExtSpace π γ₀) _ (rvInvMeasureCyl π γ₀)
    (rvBackKernel hπ hm hγ₀_pos hunb) (isMarkovKernel_rvBackKernel hπ hm hγ₀_pos hunb)

lemma rvNatExtMeasure_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    rvNatExtMeasure hπ hm hγ₀_pos hunb =
      @Kernel.trajMeasure (RvNatExtSpace π γ₀) _ (rvInvMeasureCyl π γ₀)
        (rvBackKernel hπ hm hγ₀_pos hunb) (isMarkovKernel_rvBackKernel hπ hm hγ₀_pos hunb) := rfl

lemma isProbabilityMeasure_rvNatExtMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    IsProbabilityMeasure (rvNatExtMeasure hπ hm hγ₀_pos hunb) := by
  have _ : IsProbabilityMeasure (rvInvMeasureCyl π γ₀) :=
    isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have _ : ∀ n, IsMarkovKernel (rvBackKernel hπ hm hγ₀_pos hunb n) :=
    isMarkovKernel_rvBackKernel hπ hm hγ₀_pos hunb
  rw [rvNatExtMeasure_def]
  infer_instance

/-- Finite-dimensional cylinder `{ x | x 0 ∈ E ∧ ∀ j : Fin n, (x (j+1)).val.down = w j }`. -/
def rvNatExtCyl {π : PermPair 𝒜} {γ₀ : List Bool} (n : ℕ)
    (E : Set (RvCylCompact π γ₀)) (w : Fin n → FirstReturnWord π γ₀) :
    Set (RvNatExt π γ₀) :=
  { x | x 0 ∈ E ∧ ∀ j : Fin n, (x (j.1 + 1)).val.down = w j }

lemma rvNatExtCyl_def {π : PermPair 𝒜} {γ₀ : List Bool} (n : ℕ)
    (E : Set (RvCylCompact π γ₀)) (w : Fin n → FirstReturnWord π γ₀) :
    rvNatExtCyl n E w = { x | x 0 ∈ E ∧ ∀ j : Fin n, (x (j.1 + 1)).val.down = w j } := rfl

lemma measurableSet_rvNatExtCyl {π : PermPair 𝒜} {γ₀ : List Bool} (n : ℕ)
    {E : Set (RvCylCompact π γ₀)} (hE : MeasurableSet E) (w : Fin n → FirstReturnWord π γ₀) :
    MeasurableSet (rvNatExtCyl n E w) := by
  have heq : rvNatExtCyl n E w =
      ((fun x : RvNatExt π γ₀ ↦ x 0) ⁻¹' E) ∩
        ⋂ j : Fin n, (fun x : RvNatExt π γ₀ ↦ x (j.1 + 1)) ⁻¹'
          ({⟨ULift.up (w j)⟩} : Set (RvWordAtom π γ₀)) := by
    ext x
    simp only [rvNatExtCyl_def, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · apply RvDiscrete.ext; exact ULift.ext h
    · exact congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) h
  rw [heq]
  exact ((measurable_pi_apply 0) hE).inter
    (MeasurableSet.iInter fun j ↦
      (measurable_pi_apply (j.1 + 1))
        (show MeasurableSet ({⟨ULift.up (w j)⟩} : Set (RvWordAtom π γ₀)) from trivial))

lemma rvNatExtMeasure_cyl_lintegral {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (n : ℕ) {E : Set (RvCylCompact π γ₀)} (hE : MeasurableSet E)
    (w : Fin n → FirstReturnWord π γ₀) :
    rvNatExtMeasure hπ hm hγ₀_pos hunb (rvNatExtCyl n E w) =
      ∫⁻ y in E,
        ENNReal.ofReal (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) (List.ofFn w) y)
        ∂(rvInvMeasureCyl π γ₀) := by
  have _ : IsProbabilityMeasure (rvInvMeasureCyl π γ₀) :=
    isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have _ : ∀ m, IsMarkovKernel (rvBackKernel hπ hm hγ₀_pos hunb m) :=
    isMarkovKernel_rvBackKernel hπ hm hγ₀_pos hunb
  let νh := rvNatExtMeasure hπ hm hγ₀_pos hunb
  have hstep : ∀ (m : ℕ) (S₀ : Set (∀ i : Finset.Iic m, RvNatExtSpace π γ₀ i)),
      MeasurableSet S₀ → ∀ (η : FirstReturnWord π γ₀),
        νh (Preorder.frestrictLe m ⁻¹' S₀ ∩
            { x : RvNatExt π γ₀ | x (m + 1) = (⟨ULift.up η⟩ : RvWordAtom π γ₀) }) =
          ∫⁻ u in S₀,
            ENNReal.ofReal (rvBackWeight π γ₀ η (rvBackState hπ hm hγ₀_pos m u))
            ∂(νh.map (Preorder.frestrictLe m)) := by
    intro m S₀ hS₀ η
    have hcomp := @Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (RvNatExtSpace π γ₀) _ (rvBackKernel hπ hm hγ₀_pos hunb)
      (isMarkovKernel_rvBackKernel hπ hm hγ₀_pos hunb) (rvInvMeasureCyl π γ₀) _ m
    have hsing : MeasurableSet ({⟨ULift.up η⟩} : Set (RvWordAtom π γ₀)) := trivial
    have hprod_meas : MeasurableSet (S₀ ×ˢ ({⟨ULift.up η⟩} : Set (RvWordAtom π γ₀))) :=
      hS₀.prod hsing
    have hpre : (fun x : RvNatExt π γ₀ ↦ (Preorder.frestrictLe m x, x (m + 1))) ⁻¹'
          (S₀ ×ˢ ({⟨ULift.up η⟩} : Set (RvWordAtom π γ₀))) =
        Preorder.frestrictLe m ⁻¹' S₀ ∩
          { x : RvNatExt π γ₀ | x (m + 1) = (⟨ULift.up η⟩ : RvWordAtom π γ₀) } := by
      ext x; simp
    have hm_pair : Measurable (fun x : RvNatExt π γ₀ ↦ (Preorder.frestrictLe m x, x (m + 1))) :=
      (Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
    have h1 := congrArg
      (fun μ : Measure _ ↦ μ (S₀ ×ˢ ({⟨ULift.up η⟩} : Set (RvWordAtom π γ₀)))) hcomp
    rw [Measure.map_apply hm_pair hprod_meas, hpre] at h1
    change _ = νh (Preorder.frestrictLe m ⁻¹' S₀ ∩
        { x : RvNatExt π γ₀ | x (m + 1) = (⟨ULift.up η⟩ : RvWordAtom π γ₀) }) at h1
    rw [← h1, ← setLIntegral_one (S₀ ×ˢ _),
      Measure.setLIntegral_compProd measurable_const hS₀ hsing]
    refine setLIntegral_congr_fun hS₀ fun u _ ↦ ?_
    rw [setLIntegral_one, rvBackKernel_singleton hπ hm hγ₀_pos hunb m u η]
  induction n generalizing E with
  | zero =>
    have hcyl0 : rvNatExtCyl 0 E w = Preorder.frestrictLe (0 : ℕ) ⁻¹'
        { u : ∀ i : Finset.Iic (0 : ℕ), RvNatExtSpace π γ₀ i |
          u (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (0 : ℕ)) ∈ E } := by
      ext x; simp [rvNatExtCyl_def]
    have h0_eq : νh.map (Preorder.frestrictLe (0 : ℕ)) =
        (rvInvMeasureCyl π γ₀).map (MeasurableEquiv.piUnique
          (fun i : Finset.Iic (0 : ℕ) ↦ RvNatExtSpace π γ₀ i)).symm := by
      rw [show νh = @Kernel.trajMeasure (RvNatExtSpace π γ₀) _ (rvInvMeasureCyl π γ₀)
            (rvBackKernel hπ hm hγ₀_pos hunb)
            (isMarkovKernel_rvBackKernel hπ hm hγ₀_pos hunb) from rfl,
        Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe (0 : ℕ)),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have hS0 : MeasurableSet { u : ∀ i : Finset.Iic (0 : ℕ), RvNatExtSpace π γ₀ i |
        u (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (0 : ℕ)) ∈ E } :=
      (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (0 : ℕ))) hE
    have hval : νh (rvNatExtCyl 0 E w) = rvInvMeasureCyl π γ₀ E := by
      rw [hcyl0, ← Measure.map_apply (Preorder.measurable_frestrictLe (0 : ℕ)) hS0, h0_eq,
        Measure.map_apply (MeasurableEquiv.piUnique
          (fun i : Finset.Iic (0 : ℕ) ↦ RvNatExtSpace π γ₀ i)).symm.measurable hS0]
      congr 1
    rw [hval]
    simp [List.ofFn_zero, wordWeight_nil, ENNReal.ofReal_one]
  | succ n ih =>
    let w_init : Fin n → FirstReturnWord π γ₀ := fun j ↦ w j.castSucc
    let η_last : FirstReturnWord π γ₀ := w (Fin.last n)
    let S₀ : Set (∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) :=
      { u | u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ ∈ E ∧
        ∀ j : Fin n, (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down = w_init j }
    have hS₀_meas : MeasurableSet S₀ := by
      have heq : S₀ = ((fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
            u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩) ⁻¹' E) ∩
          ⋂ j : Fin n, (fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
            u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩) ⁻¹'
            ({⟨ULift.up (w_init j)⟩} : Set (RvWordAtom π γ₀)) := by
        ext u
        simp only [S₀, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
          Set.mem_singleton_iff]
        refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · apply RvDiscrete.ext; exact ULift.ext h
        · exact congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) h
      rw [heq]
      refine ((measurable_pi_apply
          (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Finset.Iic n)) hE).inter ?_
      exact MeasurableSet.iInter fun j ↦
        (measurable_pi_apply (⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩ : Finset.Iic n))
          (show MeasurableSet ({⟨ULift.up (w_init j)⟩} : Set (RvWordAtom π γ₀)) from trivial)
    have hcyl_eq : rvNatExtCyl (n + 1) E w =
        Preorder.frestrictLe n ⁻¹' S₀ ∩
          { x : RvNatExt π γ₀ | x (n + 1) = (⟨ULift.up η_last⟩ : RvWordAtom π γ₀) } := by
      ext x
      simp only [rvNatExtCyl_def, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred, S₀,
        Preorder.frestrictLe_apply]
      constructor
      · rintro ⟨hx0, hxj⟩
        refine ⟨⟨hx0, fun j ↦ hxj j.castSucc⟩, ?_⟩
        apply RvDiscrete.ext; exact ULift.ext (hxj (Fin.last n))
      · rintro ⟨⟨hx0, hxj⟩, hxlast⟩
        refine ⟨hx0, fun j ↦ ?_⟩
        have hlast : (x (n + 1)).val.down = η_last :=
          congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) hxlast
        exact Fin.lastCases hlast (fun j' ↦ hxj j') j
    have hmap_S₀ : ∀ {f : RvCylCompact π γ₀ → ℝ≥0∞}, Measurable f →
        ∫⁻ u in S₀, f (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)
          ∂(νh.map (Preorder.frestrictLe n)) =
          ∫⁻ y in E, f y *
            ENNReal.ofReal (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀)
              (List.ofFn w_init) y) ∂(rvInvMeasureCyl π γ₀) := by
      intro f hf
      let μ₁ : Measure (RvCylCompact π γ₀) :=
        ((νh.map (Preorder.frestrictLe n)).restrict S₀).map
          (fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
            u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)
      let μ₂ : Measure (RvCylCompact π γ₀) :=
        ((rvInvMeasureCyl π γ₀).restrict E).withDensity fun y ↦
          ENNReal.ofReal (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀)
            (List.ofFn w_init) y)
      have hμ_eq : μ₁ = μ₂ := by
        refine Measure.ext fun A hA ↦ ?_
        have hEA : MeasurableSet (E ∩ A) := hE.inter hA
        have hpreA : Preorder.frestrictLe n ⁻¹'
              ((fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
                u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩) ⁻¹' A ∩ S₀) =
            rvNatExtCyl n (E ∩ A) w_init := by
          ext x
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred, S₀, rvNatExtCyl_def,
            Preorder.frestrictLe_apply]
          tauto
        rw [show μ₁ A = νh (rvNatExtCyl n (E ∩ A) w_init) by
          rw [Measure.map_apply
              (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Finset.Iic n)) hA,
            Measure.restrict_apply' hS₀_meas,
            Measure.map_apply (Preorder.measurable_frestrictLe n)
              (((measurable_pi_apply
                (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Finset.Iic n)) hA).inter hS₀_meas),
            hpreA]]
        rw [ih hEA w_init, show μ₂ A = ∫⁻ y in E ∩ A,
            ENNReal.ofReal (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀)
              (List.ofFn w_init) y) ∂(rvInvMeasureCyl π γ₀) by
          rw [withDensity_apply _ hA, Measure.restrict_restrict hA, Set.inter_comm]]
      have h1 : ∫⁻ u in S₀, f (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)
            ∂(νh.map (Preorder.frestrictLe n)) = ∫⁻ y, f y ∂μ₁ :=
        (lintegral_map hf
          (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Finset.Iic n))).symm
      rw [h1, hμ_eq, lintegral_withDensity_eq_lintegral_mul _ _ hf]
      · refine setLIntegral_congr_fun hE fun y _ ↦ mul_comm _ _
      · refine ENNReal.measurable_ofReal.comp ?_
        have hcont : Continuous (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀)
            (List.ofFn w_init)) := by
          induction (List.ofFn w_init) with
          | nil => exact continuous_const
          | cons η rest ihc =>
            have heq : wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) (η :: rest) =
                fun y ↦ rvBackWeight π γ₀ η y *
                  wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) rest
                    (rvBackMap hπ hm hγ₀_pos η y) := rfl
            rw [heq]
            exact (continuous_rvBackWeight hπ hm hγ₀_pos hunb η).mul
              (ihc.comp (continuous_rvBackMap hπ hm hγ₀_pos η))
        exact hcont.measurable
    rw [show rvNatExtMeasure hπ hm hγ₀_pos hunb (rvNatExtCyl (n + 1) E w) =
        νh (rvNatExtCyl (n + 1) E w) from rfl, hcyl_eq, hstep n S₀ hS₀_meas η_last]
    have hfun : ∀ u ∈ S₀,
        ENNReal.ofReal (rvBackWeight π γ₀ η_last (rvBackState hπ hm hγ₀_pos n u)) =
          ENNReal.ofReal (rvBackWeight π γ₀ η_last
            (wordMap (rvBackMap hπ hm hγ₀_pos) (List.ofFn w_init)
              (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩))) := fun u hu ↦ by
      congr 2
      rw [rvBackState_def, rvBackTuple_def]
      have hfn :
          (fun j : Fin n ↦ (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down) = w_init :=
        funext hu.2
      rw [hfn]
    rw [setLIntegral_congr_fun hS₀_meas hfun]
    have hf_meas : Measurable fun y : RvCylCompact π γ₀ ↦
        ENNReal.ofReal (rvBackWeight π γ₀ η_last
          (wordMap (rvBackMap hπ hm hγ₀_pos) (List.ofFn w_init) y)) := by
      have hwc : Continuous (wordMap (rvBackMap hπ hm hγ₀_pos) (List.ofFn w_init)) := by
        induction (List.ofFn w_init) with
        | nil => exact continuous_id
        | cons η rest ihc => exact ihc.comp (continuous_rvBackMap hπ hm hγ₀_pos η)
      exact ENNReal.measurable_ofReal.comp
        ((continuous_rvBackWeight hπ hm hγ₀_pos hunb η_last).comp hwc).measurable
    rw [hmap_S₀ hf_meas]
    refine setLIntegral_congr_fun hE fun y _ ↦ ?_
    have hww_nn : ∀ z : RvCylCompact π γ₀,
        0 ≤ wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) (List.ofFn w_init) z := by
      induction (List.ofFn w_init) with
      | nil => intro _; exact zero_le_one
      | cons η rest ihn =>
        intro z
        rw [wordWeight_cons]
        exact mul_nonneg (rvBackWeight_pos hπ hm hγ₀_pos hunb η z).le (ihn _)
    rw [mul_comm, ← ENNReal.ofReal_mul (hww_nn y)]
    congr 1
    have hofFn : List.ofFn w = List.ofFn w_init ++ [η_last] := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      rw [List.length_ofFn] at hi₁
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      by_cases hi : i < n
      · simp [hi, w_init]
      · have hieq : i = n := by omega
        subst hieq
        simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self, List.getElem_singleton]
        rfl
    rw [hofFn, wordWeight_append, wordWeight_cons, wordWeight_nil, mul_one]

private lemma rvProjAction_inv_self {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ω : List Bool) {y : 𝒜 → ℝ} (hyS : y ∈ rvSimplex 𝒜) :
    rvProjAction (rvPathMatRealInv ω π) (rvProjAction (rvPathMatReal ω π) y) = y := by
  classical
  have hdet : (rvPathMatReal ω π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ω]; exact one_ne_zero
  have hBy : IsPosLengthVec (rvPathMatReal ω π *ᵥ y) :=
    isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π) hdet hyS.1
  have hLpos : 0 < ietTotalLength (rvPathMatReal ω π *ᵥ y) := ietTotalLength_pos_of_pos hBy
  have hinv : rvPathMatRealInv ω π *ᵥ rvProjAction (rvPathMatReal ω π) y =
      (ietTotalLength (rvPathMatReal ω π *ᵥ y))⁻¹ • y := by
    change rvPathMatRealInv ω π *ᵥ
      ((ietTotalLength (rvPathMatReal ω π *ᵥ y))⁻¹ • (rvPathMatReal ω π *ᵥ y)) = _
    rw [Matrix.mulVec_smul, rvPathMatRealInv_mulVec hπ hm ω]
  have htot : ietTotalLength (rvPathMatRealInv ω π *ᵥ rvProjAction (rvPathMatReal ω π) y) =
      (ietTotalLength (rvPathMatReal ω π *ᵥ y))⁻¹ := by
    rw [hinv, ietTotalLength_smul, hyS.2, mul_one]
  change (ietTotalLength (rvPathMatRealInv ω π *ᵥ rvProjAction (rvPathMatReal ω π) y))⁻¹ •
    (rvPathMatRealInv ω π *ᵥ rvProjAction (rvPathMatReal ω π) y) = y
  rw [htot, inv_inv, hinv, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]

lemma rvNatExtMeasure_cyl_eq_rvInvMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (n : ℕ) {E : Set (RvCylCompact π γ₀)} (hE : MeasurableSet E)
    (w : Fin n → FirstReturnWord π γ₀) :
    let ω := ((List.ofFn w).reverse.map Subtype.val).flatten
    rvNatExtMeasure hπ hm hγ₀_pos hunb (rvNatExtCyl n E w) =
      rvInvMeasure π γ₀
        (rvSimplexCyl π (ω ++ γ₀) ∩
          rvProjAction (rvPathMatRealInv ω π) ⁻¹' (Subtype.val '' E)) := by
  classical
  intro ω
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hD_pos := rvDistConst_pos hπ hm γ₀
  have hE_val : MeasurableSet (Subtype.val '' E) :=
    (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image.mpr hE
  have hperm : fvPathPerm ω π = π := rvPathPerm_flatten_map_firstReturn (List.ofFn w).reverse
  let ws : FirstReturnList π γ₀ n :=
    ⟨(List.ofFn w).reverse.map Subtype.val, by simp, fun η hη ↦ by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hη; exact a.2⟩
  have hsub : rvSimplexCyl π (ω ++ γ₀) ⊆ rvSimplexCyl π γ₀ :=
    rvSimplexCyl_firstReturnList_subset hπ hm ws
  rw [rvNatExtMeasure_cyl_lintegral hπ hm hγ₀_pos hunb n hE w]
  have h1 : ∫⁻ y in E,
        ENNReal.ofReal (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) (List.ofFn w) y)
        ∂(rvInvMeasureCyl π γ₀) =
      ∫⁻ x in Subtype.val '' E,
        ENNReal.ofReal (rvJac π ω x) *
          ENNReal.ofReal (rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) x))
        ∂(rvRefMeasure π γ₀) := by
    let g : (𝒜 → ℝ) → ℝ≥0∞ := fun x ↦
      if hx : x ∈ closure (rvSimplexCyl π γ₀) then
        ENNReal.ofReal (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀)
          (List.ofFn w) ⟨x, hx⟩)
      else 0
    have hg_meas : Measurable g := by
      have hcont : Continuous (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀)
          (List.ofFn w)) := by
        induction (List.ofFn w) with
        | nil => exact continuous_const
        | cons η rest ihc =>
          have heq : wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) (η :: rest) =
              fun y ↦ rvBackWeight π γ₀ η y *
                wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) rest
                  (rvBackMap hπ hm hγ₀_pos η y) := rfl
          rw [heq]
          exact (continuous_rvBackWeight hπ hm hγ₀_pos hunb η).mul
            (ihc.comp (continuous_rvBackMap hπ hm hγ₀_pos η))
      have hemb := MeasurableEmbedding.subtype_coe
        (isClosed_closure (s := rvSimplexCyl π γ₀)).measurableSet
      intro s hs
      by_cases h0 : (0 : ℝ≥0∞) ∈ s
      · have hpre : g ⁻¹' s =
            (Subtype.val '' ((ENNReal.ofReal ∘ wordWeight (rvBackMap hπ hm hγ₀_pos)
              (rvBackWeight π γ₀) (List.ofFn w)) ⁻¹' s)) ∪ (closure (rvSimplexCyl π γ₀))ᶜ := by
          ext x
          by_cases hx : x ∈ closure (rvSimplexCyl π γ₀)
          · simp [g, hx]
          · simp [g, hx, h0]
        rw [hpre]
        exact (hemb.measurableSet_image.mpr
          ((ENNReal.measurable_ofReal.comp hcont.measurable) hs)).union
          isClosed_closure.measurableSet.compl
      · have hpre : g ⁻¹' s =
            Subtype.val '' ((ENNReal.ofReal ∘ wordWeight (rvBackMap hπ hm hγ₀_pos)
              (rvBackWeight π γ₀) (List.ofFn w)) ⁻¹' s) := by
          ext x
          by_cases hx : x ∈ closure (rvSimplexCyl π γ₀)
          · simp [g, hx]
          · simp [g, hx, h0]
        rw [hpre]
        exact hemb.measurableSet_image.mpr ((ENNReal.measurable_ofReal.comp hcont.measurable) hs)
    have hmap := setLIntegral_map hE_val hg_meas measurable_subtype_coe
      (μ := rvInvMeasureCyl π γ₀)
    rw [map_val_rvInvMeasureCyl hπ hm hγ₀_pos hunb,
      Set.preimage_image_eq _ Subtype.val_injective] at hmap
    have hlhs : ∫⁻ y in E,
          ENNReal.ofReal (wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) (List.ofFn w) y)
          ∂(rvInvMeasureCyl π γ₀) =
        ∫⁻ x in Subtype.val '' E, g x ∂(rvInvMeasure π γ₀) := by
      rw [hmap]
      refine setLIntegral_congr_fun hE fun y _ ↦ ?_
      simp [g, y.2]
    have hρ_meas0 : Measurable fun y ↦ ENNReal.ofReal (rvInvDensity π γ₀ y) :=
      ENNReal.measurable_ofReal.comp hspec.1
    rw [hlhs, rvInvMeasure_def,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_meas0 hg_meas hE_val]
    refine setLIntegral_congr_fun hE_val fun x hx ↦ ?_
    obtain ⟨y, _, rfl⟩ := hx
    have hρy_pos : 0 < rvInvDensity π γ₀ y.1 :=
      lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 y.1 y.2).1
    have hTy_mem : rvProjAction (rvPathMatReal ω π) y.1 ∈ closure (rvSimplexCyl π γ₀) := by
      rw [← wordMap_rvBackMap_val hπ hm hγ₀_pos (List.ofFn w) y]
      exact (wordMap (rvBackMap hπ hm hγ₀_pos) (List.ofFn w) y).2
    have hρTy_nn : 0 ≤ rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) y.1) :=
      le_trans (inv_nonneg.mpr hD_pos.le) (hspec.2.1 _ hTy_mem).1
    have hjac_nn : 0 ≤ rvJac π ω y.1 :=
      (rvJac_pos hπ hm ω (closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2).1).le
    have hww_eq := wordWeight_rvBackWeight_eq hπ hm hγ₀_pos hunb (List.ofFn w) y
    simp only [Pi.mul_apply, g, y.2, ↓reduceDIte, Subtype.coe_eta]
    rw [hww_eq, ← ENNReal.ofReal_mul hρy_pos.le, ← ENNReal.ofReal_mul hjac_nn]
    congr 1
    change rvInvDensity π γ₀ y.1 *
        (rvJac π ω y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) y.1) /
          rvInvDensity π γ₀ y.1) = _
    field_simp [hρy_pos.ne']
  rw [h1]
  let Tω : (𝒜 → ℝ) → (𝒜 → ℝ) := rvProjAction (rvPathMatReal ω π)
  let TωInv : (𝒜 → ℝ) → (𝒜 → ℝ) := rvProjAction (rvPathMatRealInv ω π)
  let A : Set (𝒜 → ℝ) := rvSimplexCyl π (ω ++ γ₀) ∩ TωInv ⁻¹' (Subtype.val '' E)
  have hTω_meas : Measurable Tω := measurable_rvProjAction _
  have hTωInv_meas : Measurable TωInv := measurable_rvProjAction _
  have hA_meas : MeasurableSet A :=
    (measurableSet_rvSimplexCyl hπ hm _).inter (hTωInv_meas hE_val)
  have hmap_jac := map_withDensity_rvJac_rvRefMeasure hπ hm hperm hsub
  have hpre_ae : (Tω ⁻¹' A) =ᵐ[(rvRefMeasure π γ₀).withDensity fun x ↦ ENNReal.ofReal (rvJac π ω x)]
      (Subtype.val '' E) := by
    have hae_ref : ∀ᵐ x ∂(rvRefMeasure π γ₀), x ∈ rvSimplexCyl π γ₀ :=
      ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀
    have hae_wd := (withDensity_absolutelyContinuous (rvRefMeasure π γ₀)
      (fun x ↦ ENNReal.ofReal (rvJac π ω x))).ae_le hae_ref
    filter_upwards [hae_wd] with x hx
    have hS : x ∈ rvSimplex 𝒜 := (rvSimplexCyl_def π γ₀ ▸ hx).1
    have hinv : TωInv (Tω x) = x := rvProjAction_inv_self hπ hm ω hS
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [A, hinv] using h.2
    · refine ⟨?_, ?_⟩
      · rw [rvSimplexCyl_append_eq_projAction hπ hm hperm]
        exact ⟨x, hx, rfl⟩
      · simpa [hinv] using h
  have hjac_meas : Measurable fun x ↦ ENNReal.ofReal (rvJac π ω x) :=
    ENNReal.measurable_ofReal.comp (measurable_rvJac π ω)
  have hρ_meas : Measurable fun x ↦ ENNReal.ofReal (rvInvDensity π γ₀ x) :=
    ENNReal.measurable_ofReal.comp hspec.1
  calc ∫⁻ x in Subtype.val '' E,
          ENNReal.ofReal (rvJac π ω x) * ENNReal.ofReal (rvInvDensity π γ₀ (Tω x))
          ∂(rvRefMeasure π γ₀)
      = ∫⁻ x in Subtype.val '' E, ENNReal.ofReal (rvInvDensity π γ₀ (Tω x))
          ∂((rvRefMeasure π γ₀).withDensity fun x ↦ ENNReal.ofReal (rvJac π ω x)) :=
        (setLIntegral_withDensity_eq_setLIntegral_mul _ hjac_meas (hρ_meas.comp hTω_meas)
          hE_val).symm
    _ = ∫⁻ x in Tω ⁻¹' A, ENNReal.ofReal (rvInvDensity π γ₀ (Tω x))
          ∂((rvRefMeasure π γ₀).withDensity fun x ↦ ENNReal.ofReal (rvJac π ω x)) :=
        (setLIntegral_congr hpre_ae).symm
    _ = ∫⁻ z in A, ENNReal.ofReal (rvInvDensity π γ₀ z)
          ∂(((rvRefMeasure π γ₀).withDensity fun x ↦ ENNReal.ofReal (rvJac π ω x)).map Tω) :=
        (setLIntegral_map hA_meas hρ_meas hTω_meas).symm
    _ = ∫⁻ z in A, ENNReal.ofReal (rvInvDensity π γ₀ z)
          ∂((rvRefMeasure π γ₀).restrict (rvSimplexCyl π (ω ++ γ₀))) := by
        rw [hmap_jac]
    _ = ∫⁻ z in A, ENNReal.ofReal (rvInvDensity π γ₀ z) ∂(rvRefMeasure π γ₀) := by
        rw [Measure.restrict_restrict hA_meas,
          Set.inter_eq_self_of_subset_left Set.inter_subset_left]
    _ = rvInvMeasure π γ₀ A := by
        rw [rvInvMeasure_def, withDensity_apply _ hA_meas]

/-- Auxiliary lemma: `rvInducedMap π γ₀` maps `rvSimplexCyl π γ₀` into itself. -/
lemma rvInducedMap_mem_rvSimplexCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ [])
    {x : 𝒜 → ℝ} (hx : x ∈ rvSimplexCyl π γ₀) :
    rvInducedMap π γ₀ x ∈ rvSimplexCyl π γ₀ := by
  classical
  by_cases h : ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀)
  · obtain ⟨η, hη, hxη⟩ := h
    rw [rvSimplexCyl_append_eq_projAction hπ hm hη.2.1] at hxη
    obtain ⟨y, hy, rfl⟩ := hxη
    rw [(rvInducedMap_projAction hπ hm hγ₀_ne hη hy).1]
    exact hy
  · change (if h' : ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀)
      then rvProjAction (rvPathMatRealInv (Classical.choose h') π) x else x) ∈ _
    simp [h, hx]

/-- Induced map restricted to the compact cylinder closure `RvCylCompact π γ₀`. -/
noncomputable def rvInducedMapCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ [])
    (y : RvCylCompact π γ₀) : RvCylCompact π γ₀ :=
  let := Classical.propDecidable
  if h : y.1 ∈ rvSimplexCyl π γ₀ then
    ⟨rvInducedMap π γ₀ y.1, subset_closure (rvInducedMap_mem_rvSimplexCyl hπ hm hγ₀_ne h)⟩
  else y

lemma rvInducedMapCyl_of_mem {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ [])
    {y : RvCylCompact π γ₀} (hy : y.1 ∈ rvSimplexCyl π γ₀) :
    (rvInducedMapCyl hπ hm hγ₀_ne y).1 = rvInducedMap π γ₀ y.1 := by
  classical
  change (if h : y.1 ∈ rvSimplexCyl π γ₀ then _ else _ : RvCylCompact π γ₀).1 = _
  simp [hy]

lemma measurable_rvInducedMapCyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ []) :
    Measurable (rvInducedMapCyl hπ hm hγ₀_ne) := by
  classical
  have hval : Measurable fun y : RvCylCompact π γ₀ ↦ (rvInducedMapCyl hπ hm hγ₀_ne y).1 := by
    have heq : (fun y : RvCylCompact π γ₀ ↦ (rvInducedMapCyl hπ hm hγ₀_ne y).1) =
        Set.piecewise (Subtype.val ⁻¹' rvSimplexCyl π γ₀)
          (fun y ↦ rvInducedMap π γ₀ y.1) Subtype.val := by
      funext y
      by_cases hy : y.1 ∈ rvSimplexCyl π γ₀
      · simp [rvInducedMapCyl_of_mem hπ hm hγ₀_ne hy, Set.piecewise, hy]
      · change (if h : y.1 ∈ rvSimplexCyl π γ₀ then _ else _ : RvCylCompact π γ₀).1 = _
        simp [hy, Set.piecewise]
    rw [heq]
    exact Measurable.piecewise (measurable_subtype_coe (measurableSet_rvSimplexCyl hπ hm γ₀))
      ((measurable_rvInducedMap hπ hm hγ₀_ne).comp measurable_subtype_coe) measurable_subtype_coe
  exact hval.subtype_mk

/-- Forward shift `F̂` on the backward natural extension `RvNatExt π γ₀`:
`0 ↦ F(x 0)`, `1 ↦ η(x 0)`, `k + 2 ↦ x (k + 1)`. -/
noncomputable def rvNatExtShift {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) (x : RvNatExt π γ₀) : RvNatExt π γ₀
  | 0 => rvInducedMapCyl hπ hm hunb.1 (x 0)
  | 1 => ⟨ULift.up (rvInducedFRWord hγ₀_loop hunb (x 0).1)⟩
  | k + 2 => x (k + 1)

@[simp]
lemma rvNatExtShift_zero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) (x : RvNatExt π γ₀) :
    rvNatExtShift hπ hm hγ₀_loop hunb x 0 = rvInducedMapCyl hπ hm hunb.1 (x 0) := rfl

@[simp]
lemma rvNatExtShift_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) (x : RvNatExt π γ₀) :
    rvNatExtShift hπ hm hγ₀_loop hunb x 1 =
      (⟨ULift.up (rvInducedFRWord hγ₀_loop hunb (x 0).1)⟩ : RvWordAtom π γ₀) := rfl

@[simp]
lemma rvNatExtShift_succ_succ {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) (x : RvNatExt π γ₀) (k : ℕ) :
    rvNatExtShift hπ hm hγ₀_loop hunb x (k + 2) = x (k + 1) := rfl

lemma measurable_rvNatExtShift {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) :
    Measurable (rvNatExtShift hπ hm hγ₀_loop hunb) := by
  refine Measurable.of_eval fun n ↦ ?_
  match n with
  | 0 =>
    exact (measurable_rvInducedMapCyl hπ hm hunb.1).comp (measurable_pi_apply 0)
  | 1 =>
    intro S _
    have hsplit : (fun x : RvNatExt π γ₀ ↦
          (⟨ULift.up (rvInducedFRWord hγ₀_loop hunb (x 0).1)⟩ : RvWordAtom π γ₀)) ⁻¹' S =
        (fun x : RvNatExt π γ₀ ↦ (x 0).1) ⁻¹'
          (rvInducedWord π γ₀ ⁻¹' { w : List Bool |
            ∃ η : FirstReturnWord π γ₀, η.1 = w ∧
              (⟨ULift.up η⟩ : RvWordAtom π γ₀) ∈ S }) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred]
      constructor
      · intro hx
        exact ⟨rvInducedFRWord hγ₀_loop hunb (x 0).1, rfl, hx⟩
      · rintro ⟨η, hη, hS⟩
        have heq : rvInducedFRWord hγ₀_loop hunb (x 0).1 = η := Subtype.ext hη.symm
        rwa [heq]
    change MeasurableSet ((fun x : RvNatExt π γ₀ ↦
      (⟨ULift.up (rvInducedFRWord hγ₀_loop hunb (x 0).1)⟩ : RvWordAtom π γ₀)) ⁻¹' S)
    rw [hsplit]
    exact (measurable_subtype_coe.comp (measurable_pi_apply 0))
      (measurableSet_preimage_rvInducedWord hπ hm hunb.1 _)
  | k + 2 =>
    exact measurable_pi_apply (k + 1)

private lemma rvProjAction_inv_comp_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ ω₁ ω₂ : List Bool} (hperm₁ : fvPathPerm ω₁ π = π)
    {z : 𝒜 → ℝ} (hz : z ∈ rvSimplexCyl π (ω₁ ++ ω₂ ++ γ₀)) :
    rvProjAction (rvPathMatRealInv ω₂ π) (rvProjAction (rvPathMatRealInv ω₁ π) z) =
      rvProjAction (rvPathMatRealInv (ω₁ ++ ω₂) π) z := by
  classical
  have hdet₁ : (rvPathMatReal ω₁ π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ω₁]; exact one_ne_zero
  have hmat : rvPathMatReal (ω₁ ++ ω₂) π = rvPathMatReal ω₁ π * rvPathMatReal ω₂ π := by
    rw [rvPathMatReal_append, hperm₁]
  have hinv_mat : rvPathMatRealInv (ω₁ ++ ω₂) π =
      rvPathMatRealInv ω₂ π * rvPathMatRealInv ω₁ π := by
    have hmul : (rvPathMatRealInv ω₂ π * rvPathMatRealInv ω₁ π) *
        rvPathMatReal (ω₁ ++ ω₂) π = 1 := by
      rw [hmat, Matrix.mul_assoc, ← Matrix.mul_assoc (rvPathMatRealInv ω₁ π),
        rvPathMatRealInv_mul hπ hm ω₁, Matrix.one_mul, rvPathMatRealInv_mul hπ hm ω₂]
    have hmul_r : rvPathMatReal (ω₁ ++ ω₂) π * rvPathMatRealInv (ω₁ ++ ω₂) π = 1 := by
      rw [rvPathMatRealInv_eq]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by
        rw [det_rvPathMatReal hπ hm _]; exact one_ne_zero))
    calc rvPathMatRealInv (ω₁ ++ ω₂) π
        = 1 * rvPathMatRealInv (ω₁ ++ ω₂) π := (Matrix.one_mul _).symm
      _ = ((rvPathMatRealInv ω₂ π * rvPathMatRealInv ω₁ π) * rvPathMatReal (ω₁ ++ ω₂) π) *
            rvPathMatRealInv (ω₁ ++ ω₂) π := by rw [hmul]
      _ = (rvPathMatRealInv ω₂ π * rvPathMatRealInv ω₁ π) *
            (rvPathMatReal (ω₁ ++ ω₂) π * rvPathMatRealInv (ω₁ ++ ω₂) π) := Matrix.mul_assoc _ _ _
      _ = rvPathMatRealInv ω₂ π * rvPathMatRealInv ω₁ π := by
          rw [hmul_r, Matrix.mul_one]
  rw [List.append_assoc, rvSimplexCyl_append_eq_projAction hπ hm hperm₁] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hyS : y ∈ rvSimplex 𝒜 := (rvSimplexCyl_def π _ ▸ hy).1
  have hBy : IsPosLengthVec (rvPathMatReal ω₁ π *ᵥ y) :=
    isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω₁ π) hdet₁ hyS.1
  have hLpos : 0 < ietTotalLength (rvPathMatReal ω₁ π *ᵥ y) := ietTotalLength_pos_of_pos hBy
  have hinv₁ : rvPathMatRealInv ω₁ π *ᵥ rvProjAction (rvPathMatReal ω₁ π) y =
      (ietTotalLength (rvPathMatReal ω₁ π *ᵥ y))⁻¹ • y := by
    change rvPathMatRealInv ω₁ π *ᵥ
      ((ietTotalLength (rvPathMatReal ω₁ π *ᵥ y))⁻¹ • (rvPathMatReal ω₁ π *ᵥ y)) = _
    rw [Matrix.mulVec_smul, rvPathMatRealInv_mulVec hπ hm ω₁]
  rw [rvProjAction_inv_self hπ hm ω₁ hyS, rvProjAction_def, rvProjAction_def, hinv_mat,
    ← Matrix.mulVec_mulVec, hinv₁, Matrix.mulVec_smul, rvProj_def, rvProj_def, ietTotalLength_smul,
    mul_inv, smul_smul, inv_inv]
  congr 1
  field_simp [hLpos.ne']

/-- The coordinate-0 projection `x ↦ x 0` is measure-preserving from `rvNatExtMeasure` to
`rvInvMeasureCyl`. -/
theorem measurePreserving_rvNatExt_proj0 {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (hunb : IsUnbordered γ₀) :
    MeasurePreserving (fun x : RvNatExt π γ₀ ↦ x 0)
      (rvNatExtMeasure hπ hm hγ₀_pos hunb) (rvInvMeasureCyl π γ₀) := by
  refine ⟨measurable_pi_apply 0, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply (measurable_pi_apply 0) hA]
  have hpreA : (fun x : RvNatExt π γ₀ ↦ x 0) ⁻¹' A = rvNatExtCyl 0 A Fin.elim0 := by
    ext x; simp [rvNatExtCyl_def]
  rw [hpreA, rvNatExtMeasure_cyl_lintegral hπ hm hγ₀_pos hunb 0 hA Fin.elim0]
  simp [List.ofFn_zero, wordWeight_nil, ENNReal.ofReal_one]

/-- The coordinate-0 value projection `x ↦ (x 0).1` is measure-preserving from `rvNatExtMeasure`
to `rvInvMeasure`. -/
theorem measurePreserving_rvNatExt_proj0_val {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (hunb : IsUnbordered γ₀) :
    MeasurePreserving (fun x : RvNatExt π γ₀ ↦ (x 0).1)
      (rvNatExtMeasure hπ hm hγ₀_pos hunb) (rvInvMeasure π γ₀) := by
  refine ⟨measurable_subtype_coe.comp (measurable_pi_apply 0), ?_⟩
  change Measure.map (Subtype.val ∘ fun x : RvNatExt π γ₀ ↦ x 0)
    (rvNatExtMeasure hπ hm hγ₀_pos hunb) = rvInvMeasure π γ₀
  rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply 0),
    (measurePreserving_rvNatExt_proj0 hπ hm hγ₀_pos hunb).map_eq,
    map_val_rvInvMeasureCyl hπ hm hγ₀_pos hunb]

/-- **Measure Preservation of the Natural Extension Forward Shift**: `rvNatExtShift` preserves
`rvNatExtMeasure`. -/
theorem measurePreserving_rvNatExtShift {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    MeasurePreserving (rvNatExtShift hπ hm hγ₀_loop hunb)
      (rvNatExtMeasure hπ hm hγ₀_pos hunb) (rvNatExtMeasure hπ hm hγ₀_pos hunb) := by
  classical
  have hF_meas := measurable_rvNatExtShift hπ hm hγ₀_loop hunb
  have _ : IsProbabilityMeasure (rvNatExtMeasure hπ hm hγ₀_pos hunb) :=
    isProbabilityMeasure_rvNatExtMeasure hπ hm hγ₀_pos hunb
  let νh := rvNatExtMeasure hπ hm hγ₀_pos hunb
  let Fh := rvNatExtShift hπ hm hγ₀_loop hunb
  refine ⟨hF_meas, ?_⟩
  let P : (I : Finset ℕ) → Measure (∀ i : I, RvNatExtSpace π γ₀ i) :=
    fun I ↦ νh.map (Finset.restrict I)
  have hP_proj : IsProjectiveMeasureFamily P := fun I J hJI ↦ by
    dsimp only [P]
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I)]
    rfl
  have hν_lim : IsProjectiveLimit νh P := fun _ ↦ rfl
  have hP_fin : ∀ I, IsFiniteMeasure (P I) := fun I ↦ by
    dsimp only [P]; infer_instance
  refine IsProjectiveLimit.unique (P := P) ?_ hν_lim
  rw [isProjectiveLimit_nat_iff hP_proj]
  intro n
  change (νh.map Fh).map (Preorder.frestrictLe n) = νh.map (Preorder.frestrictLe n)
  -- Two measures on `Π i : Iic n, RvNatExtSpace π γ₀ i` agree iff they agree on all cylinders
  refine Measure.ext fun S hS ↦ ?_
  let mkIic : RvCylCompact π γ₀ → (Fin n → FirstReturnWord π γ₀) →
      ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i := fun y w i ↦
    match hi : i.1 with
    | 0 => y
    | k + 1 => ⟨ULift.up (w ⟨k, by have := Finset.mem_Iic.mp i.2; omega⟩)⟩
  have hmk_meas : ∀ w, Measurable fun y : RvCylCompact π γ₀ ↦ mkIic y w := fun w ↦ by
    refine Measurable.of_eval fun i ↦ ?_
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => exact measurable_id
    | succ k => exact measurable_const
  let sliceE : (Fin n → FirstReturnWord π γ₀) → Set (RvCylCompact π γ₀) :=
    fun w ↦ (fun y ↦ mkIic y w) ⁻¹' S
  have hslice_meas : ∀ w, MeasurableSet (sliceE w) := fun w ↦ (hmk_meas w) hS
  let C : (Fin n → FirstReturnWord π γ₀) → Set (∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i) :=
    fun w ↦ { u | u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ ∈ sliceE w ∧
      ∀ j : Fin n, (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down = w j }
  have hC_meas : ∀ w, MeasurableSet (C w) := fun w ↦ by
    have heq : C w = ((fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
          u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩) ⁻¹' sliceE w) ∩
        ⋂ j : Fin n, (fun u : ∀ i : Finset.Iic n, RvNatExtSpace π γ₀ i ↦
          u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩) ⁻¹'
          ({⟨ULift.up (w j)⟩} : Set (RvWordAtom π γ₀)) := by
      ext u
      simp only [C, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Set.mem_singleton_iff]
      refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · apply RvDiscrete.ext; exact ULift.ext h
      · exact congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) h
    rw [heq]
    exact ((measurable_pi_apply (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Finset.Iic n))
        (hslice_meas w)).inter
      (MeasurableSet.iInter fun j ↦
        (measurable_pi_apply (⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩ : Finset.Iic n))
          (show MeasurableSet ({⟨ULift.up (w j)⟩} : Set (RvWordAtom π γ₀)) from trivial))
  have hC_disj : Pairwise fun w₁ w₂ ↦ Disjoint (C w₁) (C w₂) := fun w₁ w₂ hne ↦ by
    refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <| funext fun j ↦ ?_
    rw [← hu₁.2 j, hu₂.2 j]
  have hS_eq : S = ⋃ w : Fin n → FirstReturnWord π γ₀, C w := by
    ext u
    simp only [Set.mem_iUnion, C, Set.mem_ofPred, sliceE]
    constructor
    · intro hu
      refine ⟨fun j ↦ (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down, ?_, fun _ ↦ rfl⟩
      have hmk_eq : mkIic (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)
          (fun j ↦ (u ⟨j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩).val.down) = u := by
        funext i
        rcases i with ⟨idx, hidx⟩
        cases idx with
        | zero => rfl
        | succ k => rfl
      rwa [Set.mem_preimage, hmk_eq]
    · rintro ⟨w, hSu, hw⟩
      have hmk_eq : mkIic (u ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩) w = u := by
        funext i
        rcases i with ⟨idx, hidx⟩
        cases idx with
        | zero => rfl
        | succ k =>
          apply RvDiscrete.ext
          exact ULift.ext (hw ⟨k, by have := Finset.mem_Iic.mp hidx; omega⟩).symm
      rwa [Set.mem_preimage, hmk_eq] at hSu
  rw [hS_eq, measure_iUnion hC_disj hC_meas, measure_iUnion hC_disj hC_meas]
  refine tsum_congr fun w ↦ ?_
  have hpreC : Preorder.frestrictLe n ⁻¹' C w = rvNatExtCyl n (sliceE w) w := by
    ext x; simp [C, rvNatExtCyl_def]
  rw [Measure.map_apply (Preorder.measurable_frestrictLe n) (hC_meas w),
    Measure.map_apply (Preorder.measurable_frestrictLe n) (hC_meas w),
    hpreC, Measure.map_apply hF_meas (measurableSet_rvNatExtCyl n (hslice_meas w) w)]
  -- Show `νh (Fh ⁻¹' rvNatExtCyl n E w) = νh (rvNatExtCyl n E w)` for `E := sliceE w`
  set E := sliceE w
  have hE : MeasurableSet E := hslice_meas w
  have hmp0 := measurePreserving_rvNatExt_proj0 hπ hm hγ₀_pos hunb
  have hinv_ac : rvInvMeasure π γ₀ ≪ rvRefMeasure π γ₀ :=
    (Measure.absolutelyContinuous_of_le
      (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hae_cyl0 : ∀ᵐ x ∂νh, (x 0).1 ∈ rvSimplexCyl π γ₀ :=
    hmp0.quasiMeasurePreserving.ae (ae_mem_rvSimplexCyl_rvInvMeasureCyl hπ hm hγ₀_pos hunb)
  cases n with
  | zero =>
    have hE_val : MeasurableSet (Subtype.val '' E) :=
      (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image.mpr hE
    have hpre0 : Fh ⁻¹' rvNatExtCyl 0 E w =ᵐ[νh]
        rvNatExtCyl 0 (Subtype.val ⁻¹' (rvInducedMap π γ₀ ⁻¹' (Subtype.val '' E))) Fin.elim0 := by
      filter_upwards [hae_cyl0] with x hx
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · refine ⟨?_, fun j ↦ j.elim0⟩
        have h1 : (rvInducedMapCyl hπ hm hunb.1 (x 0)).1 ∈ Subtype.val '' E :=
          ⟨rvInducedMapCyl hπ hm hunb.1 (x 0), h.1, rfl⟩
        rw [rvInducedMapCyl_of_mem hπ hm hunb.1 hx] at h1
        exact h1
      · refine ⟨?_, fun j ↦ j.elim0⟩
        have h1 : (rvInducedMapCyl hπ hm hunb.1 (x 0)).1 ∈ Subtype.val '' E := by
          rw [rvInducedMapCyl_of_mem hπ hm hunb.1 hx]; exact h.1
        obtain ⟨y, hyE, hy_eq⟩ := h1
        have hsub : rvInducedMapCyl hπ hm hunb.1 (x 0) = y := Subtype.ext hy_eq.symm
        simpa [Fh, hsub] using hyE
    have hE'_meas : MeasurableSet
        (Subtype.val ⁻¹' (rvInducedMap π γ₀ ⁻¹' (Subtype.val '' E)) : Set (RvCylCompact π γ₀)) :=
      measurable_subtype_coe ((measurable_rvInducedMap hπ hm hunb.1) hE_val)
    rw [measure_congr hpre0,
      rvNatExtMeasure_cyl_lintegral hπ hm hγ₀_pos hunb 0 hE'_meas Fin.elim0,
      rvNatExtMeasure_cyl_lintegral hπ hm hγ₀_pos hunb 0 hE w]
    simp only [List.ofFn_zero, wordWeight_nil, ENNReal.ofReal_one, setLIntegral_one]
    rw [rvInvMeasureCyl_apply, rvInvMeasureCyl_apply, Subtype.image_preimage_coe]
    have hnull : rvInvMeasure π γ₀ (closure (rvSimplexCyl π γ₀))ᶜ = 0 :=
      hinv_ac (measure_mono_null (Set.compl_subset_compl.mpr subset_closure)
        (ae_iff.mp (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)))
    rw [Set.inter_comm, ← Set.sdiff_compl, measure_sdiff_null hnull,
      (measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb).measure_preimage
        hE_val.nullMeasurableSet]
  | succ m =>
    let η₀ : FirstReturnWord π γ₀ := w 0
    let w' : Fin m → FirstReturnWord π γ₀ := fun j ↦ w j.succ
    have hE_val : MeasurableSet (Subtype.val '' E) :=
      (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image.mpr hE
    let A₀ : Set (𝒜 → ℝ) :=
      rvSimplexCyl π (η₀.1 ++ γ₀) ∩ rvProjAction (rvPathMatRealInv η₀.1 π) ⁻¹' (Subtype.val '' E)
    have hA₀_meas : MeasurableSet A₀ :=
      (measurableSet_rvSimplexCyl hπ hm _).inter ((measurable_rvProjAction _) hE_val)
    let E' : Set (RvCylCompact π γ₀) := Subtype.val ⁻¹' A₀
    have hE'_meas : MeasurableSet E' := measurable_subtype_coe hA₀_meas
    have hae_ref_branch : ∀ᵐ y ∂(rvRefMeasure π γ₀),
        ∃ η : FirstReturnWord π γ₀, y ∈ rvSimplexCyl π (η.1 ++ γ₀) := by
      let U₁ : Set (𝒜 → ℝ) := ⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.1 ++ γ₀)
      have hsub : rvSimplexCyl π γ₀ \ U₁ ⊆
          rvSimplexCyl π γ₀ \
            ⋃ ws : FirstReturnList π γ₀ 1, rvSimplexCyl π (ws.1.flatten ++ γ₀) := by
        intro y ⟨hy0, hyU⟩
        refine ⟨hy0, fun hyW ↦ hyU ?_⟩
        rcases Set.mem_iUnion.mp hyW with ⟨ws, hws⟩
        rcases List.length_eq_one_iff.mp ws.2.1 with ⟨η, hη_eq⟩
        have hη_fr : IsFirstReturnWord π γ₀ η := ws.2.2 η (by simp [hη_eq])
        refine Set.mem_iUnion.mpr ⟨⟨η, hη_fr⟩, ?_⟩
        simpa [hη_eq] using hws
      rw [ae_iff, rvRefMeasure_def, smul_apply,
        Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
      have hset : { y | ¬ ∃ η : FirstReturnWord π γ₀, y ∈ rvSimplexCyl π (η.1 ++ γ₀) } ∩
          rvSimplexCyl π γ₀ = rvSimplexCyl π γ₀ \ U₁ := by
        ext y; simp [U₁, Set.mem_sdiff, Set.mem_iUnion, and_comm]
      rw [hset, measure_mono_null hsub (rvSimplexMeasure_firstReturnList_sdiff hπ hm hunb 1),
        smul_zero]
    have hmp_val : MeasurePreserving (Subtype.val : RvCylCompact π γ₀ → 𝒜 → ℝ)
        (rvInvMeasureCyl π γ₀) (rvInvMeasure π γ₀) :=
      ⟨measurable_subtype_coe, map_val_rvInvMeasureCyl hπ hm hγ₀_pos hunb⟩
    have hae_branch : ∀ᵐ x ∂νh,
        ∃ η : FirstReturnWord π γ₀, (x 0).1 ∈ rvSimplexCyl π (η.1 ++ γ₀) :=
      hmp0.quasiMeasurePreserving.ae
        (hmp_val.quasiMeasurePreserving.ae (hinv_ac.ae_le hae_ref_branch))
    have hpre_succ : Fh ⁻¹' rvNatExtCyl (m + 1) E w =ᵐ[νh] rvNatExtCyl m E' w' := by
      filter_upwards [hae_cyl0, hae_branch] with x hx hbr
      obtain ⟨ηx, hxηx⟩ := hbr
      have hW : rvInducedWord π γ₀ (x 0).1 = ηx.1 :=
        rvInducedWord_of_mem hπ hm hunb.1 ηx.2 hxηx
      have hFR : rvInducedFRWord hγ₀_loop hunb (x 0).1 = ηx := Subtype.ext hW
      have hF_eq : rvInducedMap π γ₀ (x 0).1 =
          rvProjAction (rvPathMatRealInv ηx.1 π) (x 0).1 := by
        have hxηx' := hxηx
        rw [rvSimplexCyl_append_eq_projAction hπ hm ηx.2.2.1] at hxηx'
        obtain ⟨y, hy, hy_eq⟩ := hxηx'
        rw [← hy_eq, (rvInducedMap_projAction hπ hm hunb.1 ηx.2 hy).1,
          rvProjAction_inv_self hπ hm ηx.1 (rvSimplexCyl_def π γ₀ ▸ hy).1]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hη_eq : ηx = η₀ := by
          have h0 : rvInducedFRWord hγ₀_loop hunb (x 0).1 = η₀ := h.2 0
          exact hFR.symm.trans h0
        subst hη_eq
        refine ⟨⟨hxηx, ?_⟩, fun j ↦ ?_⟩
        · have hxF : rvInducedMap π γ₀ (x 0).1 ∈ Subtype.val '' E := by
            rw [← rvInducedMapCyl_of_mem hπ hm hunb.1 hx]
            exact ⟨Fh x 0, h.1, rfl⟩
          change rvProjAction (rvPathMatRealInv η₀.1 π) (x 0).1 ∈ Subtype.val '' E
          rwa [← hF_eq]
        · exact h.2 j.succ
      · have hη_eq : ηx = η₀ := by
          have hW₀ : rvInducedWord π γ₀ (x 0).1 = η₀.1 :=
            rvInducedWord_of_mem hπ hm hunb.1 η₀.2 h.1.1
          exact Subtype.ext (hW.symm.trans hW₀)
        subst hη_eq
        refine ⟨?_, fun j ↦ ?_⟩
        · have h1 : (rvInducedMapCyl hπ hm hunb.1 (x 0)).1 ∈ Subtype.val '' E := by
            rw [rvInducedMapCyl_of_mem hπ hm hunb.1 hx, hF_eq]
            exact h.1.2
          obtain ⟨y, hyE, hy_eq⟩ := h1
          have hsub : rvInducedMapCyl hπ hm hunb.1 (x 0) = y := Subtype.ext hy_eq.symm
          simpa [Fh, hsub] using hyE
        · refine Fin.cases ?_ (fun j' ↦ h.2 j') j
          exact hFR
    rw [measure_congr hpre_succ,
      rvNatExtMeasure_cyl_eq_rvInvMeasure hπ hm hγ₀_pos hunb m hE'_meas w',
      rvNatExtMeasure_cyl_eq_rvInvMeasure hπ hm hγ₀_pos hunb (m + 1) hE w]
    set ω' := ((List.ofFn w').reverse.map Subtype.val).flatten
    set ω := ((List.ofFn w).reverse.map Subtype.val).flatten
    have hω_eq : ω = ω' ++ η₀.1 := by
      simp [ω, ω', η₀, w', List.ofFn_succ]
    have hperm' : fvPathPerm ω' π = π :=
      rvPathPerm_flatten_map_firstReturn (List.ofFn w').reverse
    have hE'_val : Subtype.val '' E' = A₀ := by
      rw [Subtype.image_preimage_coe]
      refine Set.inter_eq_right.mpr ?_
      have hsub₀ : rvSimplexCyl π (η₀.1 ++ γ₀) ⊆ rvSimplexCyl π γ₀ := by
        let ws₁ : FirstReturnList π γ₀ 1 :=
          ⟨[η₀.1], rfl, fun η hη ↦ by simp only [List.mem_singleton] at hη; exact hη ▸ η₀.2⟩
        simpa [ws₁] using rvSimplexCyl_firstReturnList_subset hπ hm ws₁
      exact Set.inter_subset_left.trans (hsub₀.trans subset_closure)
    rw [hE'_val, hω_eq]
    congr 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, A₀]
    constructor
    · rintro ⟨hzω', hzη, hzE⟩
      have hz_both : z ∈ rvSimplexCyl π ((ω' ++ η₀.1) ++ γ₀) := by
        rw [rvSimplexCyl_append_eq_projAction hπ hm hperm'] at hzω'
        obtain ⟨y, hy, rfl⟩ := hzω'
        rw [rvProjAction_inv_self hπ hm ω' (rvSimplexCyl_def π γ₀ ▸ hy).1] at hzη
        rw [List.append_assoc, rvSimplexCyl_append_eq_projAction hπ hm hperm']
        exact ⟨y, hzη, rfl⟩
      refine ⟨hz_both, ?_⟩
      rwa [← rvProjAction_inv_comp_eq hπ hm hperm' hz_both]
    · rintro ⟨hz_both, hzE⟩
      have hz_copy := hz_both
      rw [List.append_assoc, rvSimplexCyl_append_eq_projAction hπ hm hperm'] at hz_copy
      obtain ⟨y, hyη, rfl⟩ := hz_copy
      have hsub₀ : rvSimplexCyl π (η₀.1 ++ γ₀) ⊆ rvSimplexCyl π γ₀ := by
        let ws₁ : FirstReturnList π γ₀ 1 :=
          ⟨[η₀.1], rfl, fun η hη ↦ by simp only [List.mem_singleton] at hη; exact hη ▸ η₀.2⟩
        simpa [ws₁] using rvSimplexCyl_firstReturnList_subset hπ hm ws₁
      have hy0 : y ∈ rvSimplexCyl π γ₀ := hsub₀ hyη
      have hinv_y :
          rvProjAction (rvPathMatRealInv ω' π) (rvProjAction (rvPathMatReal ω' π) y) = y :=
        rvProjAction_inv_self hπ hm ω' (rvSimplexCyl_def π γ₀ ▸ hy0).1
      refine ⟨?_, ?_, ?_⟩
      · rw [rvSimplexCyl_append_eq_projAction hπ hm hperm']
        exact ⟨y, hy0, rfl⟩
      · rwa [hinv_y]
      · rwa [rvProjAction_inv_comp_eq hπ hm hperm' hz_both]

end NatExt

end Dynamics
