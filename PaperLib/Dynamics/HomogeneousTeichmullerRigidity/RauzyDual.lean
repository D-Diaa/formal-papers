module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyStationary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Veech Dual Simplex, Forward Stationary Projective Family, and Skew-Product Extension

This module constructs the Veech dual simplex extension of the induced first-return Rauzy–Veech
system `(Δ₀, F, ν₀)` together with the forward stationary projective family on every fundamental
symplectic representation `wedgeFund g k hkg` (`1 ≤ k ≤ g`):

1. **Dual simplex and Veech kernel (`RvClosedSimplex`, `rvDualMap`, `veechKernel`, `veechZ`,
   `rvDualWeight`)**: the compact closed dual simplex `RvClosedSimplex 𝒜`, the globally continuous
   transpose projective action `rvDualMap`, the Veech kernel `K(z, u) = (∑ α, z α * u α) ^ (-|𝒜|)`
   and normalizer `Z(z) = ∫ K(z, u) dμ₀`, the exact transformation identity under `rvProjAction`,
   the cylinder-integral representation `wordWeight_rvDualWeight_eq_integral`, existence of a
   stationary dual probability measure `ν^*` (`exists_rvDualMeasure`), and existence of a forward
   stationary projective family `μ^*_z` charging no proper projective subspace
   (`exists_rvFwdProjFamily`).
2. **Forward skew-product invariant measure (`rvFwdJointMeasure`, `rvFwdSkewMap`)**: the joint
   probability measure `dν̂_f = (K(z, y) / Z(z)) d(ν^* ⊗ μ₀)` on `RvClosedSimplex 𝒜 × (𝒜 → ℝ)`,
   exact invariance `measurePreserving_rvFwdSkewMap`, bounded equivalence of the `Prod.snd`
   marginal with `rvRefMeasure π γ₀` and `rvInvMeasure π γ₀`, and exact cylinder conditional
   expectation identities (`rvFwdJointMeasure_cyl_lintegral`, `rvFwdJointMeasure_cond_step`). -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction Matrix
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

/-! ### 1. Veech Dual Simplex, Kernel Identity, and Forward Stationary Family -/

section DualSimplex

/-- The compact closed unit simplex `{ z : 𝒜 → ℝ | (∀ α, 0 ≤ z α) ∧ ∑ α, z α = 1 }` carrying
the dual (transpose) projective Rauzy–Veech action. -/
abbrev RvClosedSimplex (𝒜 : Type*) [Fintype 𝒜] : Type _ :=
  { z : 𝒜 → ℝ // (∀ α, 0 ≤ z α) ∧ ietTotalLength z = 1 }

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

omit [Nonempty 𝒜] in
instance instCompactSpaceRvClosedSimplex : CompactSpace (RvClosedSimplex 𝒜) := by
  have hcomp : IsCompact { z : 𝒜 → ℝ | (∀ α, 0 ≤ z α) ∧ ietTotalLength z = 1 } := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have heq : { z : 𝒜 → ℝ | (∀ α, 0 ≤ z α) ∧ ietTotalLength z = 1 } =
          (⋂ α : 𝒜, { z : 𝒜 → ℝ | 0 ≤ z α }) ∩ { z : 𝒜 → ℝ | ietTotalLength z = 1 } := by
        ext z; simp
      rw [heq]
      refine (isClosed_iInter fun α ↦ isClosed_le continuous_const (continuous_apply α)).inter
        (isClosed_eq continuous_ietTotalLength continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : 𝒜 → ℝ)) (r := 1)).subset fun z hz ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro α
      rw [Real.norm_eq_abs, abs_of_nonneg (hz.1 α), ← hz.2, ietTotalLength_apply]
      exact Finset.single_le_sum (fun β _ ↦ hz.1 β) (Finset.mem_univ α)
  exact isCompact_iff_compactSpace.mp hcomp

instance instNonemptyRvClosedSimplex : Nonempty (RvClosedSimplex 𝒜) := by
  have hcard : (Fintype.card 𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨⟨fun _ ↦ (Fintype.card 𝒜 : ℝ)⁻¹, fun _ ↦ by positivity, ?_⟩⟩
  rw [ietTotalLength_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hcard]

lemma one_le_ietTotalLength_transpose_mulVec {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (ω : List Bool)
    (z : RvClosedSimplex 𝒜) :
    1 ≤ ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1) := by
  classical
  have hrow_ge : ∀ β : 𝒜, (1 : ℝ) ≤ ∑ α : 𝒜, rvPathMatReal ω π β α := by
    intro β
    have h1 : ∃ α, 1 ≤ fvPathMat ω π β α := by
      by_contra hall; push Not at hall
      have hrow : ∀ α, fvPathMat ω π β α = 0 := fun α ↦ by
        have hnn := rvPathMat_entry_nonneg ω π β α
        have hlt := hall α
        omega
      have hdet0 : (fvPathMat ω π).det = 0 := Matrix.det_eq_zero_of_row_eq_zero β hrow
      rw [det_fvPathMat hπ hm ω] at hdet0
      exact one_ne_zero hdet0
    obtain ⟨α, hα⟩ := h1
    have hαR : (1 : ℝ) ≤ rvPathMatReal ω π β α := by
      rw [rvPathMatReal_def, Matrix.map_apply]; exact_mod_cast hα
    exact le_trans hαR (Finset.single_le_sum
      (fun δ _ ↦ rvPathMatReal_entry_nonneg ω π β δ) (Finset.mem_univ α))
  have hsum : ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1) =
      ∑ β : 𝒜, z.1 β * ∑ α : 𝒜, rvPathMatReal ω π β α := by
    rw [ietTotalLength_apply]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hsum]
  calc (1 : ℝ) = ietTotalLength z.1 := z.2.2.symm
    _ = ∑ β : 𝒜, z.1 β := ietTotalLength_apply z.1
    _ ≤ ∑ β : 𝒜, z.1 β * ∑ α : 𝒜, rvPathMatReal ω π β α :=
        Finset.sum_le_sum fun β _ ↦ by
          calc z.1 β = z.1 β * 1 := (mul_one _).symm
            _ ≤ z.1 β * ∑ α : 𝒜, rvPathMatReal ω π β α :=
                mul_le_mul_of_nonneg_left (hrow_ge β) (z.2.1 β)

/-- Globally continuous transpose projective action `z ↦ rvProj (B_ωᵀ *ᵥ z)` on
`RvClosedSimplex 𝒜`. -/
noncomputable def rvDualMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ω : List Bool) (z : RvClosedSimplex 𝒜) :
    RvClosedSimplex 𝒜 :=
  ⟨rvProj ((rvPathMatReal ω π)ᵀ *ᵥ z.1), by
    have htot_pos : 0 < ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1) :=
      lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm ω z)
    refine ⟨fun α ↦ ?_, ?_⟩
    · rw [rvProj_def, Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr htot_pos.le) ?_
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun β _ ↦
        mul_nonneg (rvPathMatReal_entry_nonneg ω π β α) (z.2.1 β)
    · rw [rvProj_def, ietTotalLength_smul, inv_mul_cancel₀ htot_pos.ne']⟩

@[simp]
lemma rvDualMap_val {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ω : List Bool) (z : RvClosedSimplex 𝒜) :
    (rvDualMap hπ hm ω z).1 = rvProj ((rvPathMatReal ω π)ᵀ *ᵥ z.1) := rfl

lemma continuous_rvDualMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ω : List Bool) :
    Continuous (rvDualMap hπ hm ω) := by
  refine Continuous.subtype_mk ?_ _
  have hlin : Continuous (fun z : RvClosedSimplex 𝒜 ↦ (rvPathMatReal ω π)ᵀ *ᵥ z.1) :=
    (continuous_mulVec_real (rvPathMatReal ω π)ᵀ).comp continuous_subtype_val
  have htot : Continuous (fun z : RvClosedSimplex 𝒜 ↦
      ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1)) :=
    continuous_ietTotalLength.comp hlin
  have hne : ∀ z : RvClosedSimplex 𝒜, ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1) ≠ 0 :=
    fun z ↦ (lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm ω z)).ne'
  exact (htot.inv₀ hne).smul hlin

@[simp]
lemma rvDualMap_nil {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (z : RvClosedSimplex 𝒜) :
    rvDualMap hπ hm [] z = z := by
  classical
  apply Subtype.ext
  rw [rvDualMap_val, rvPathMatReal_nil, Matrix.transpose_one, Matrix.one_mulVec,
    rvProj_def, z.2.2, inv_one, one_smul]

lemma rvDualMap_append {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ω₁ ω₂ : List Bool} (hperm : fvPathPerm ω₁ π = π)
    (z : RvClosedSimplex 𝒜) :
    rvDualMap hπ hm (ω₁ ++ ω₂) z = rvDualMap hπ hm ω₂ (rvDualMap hπ hm ω₁ z) := by
  apply Subtype.ext
  have htot₁ : 0 < ietTotalLength ((rvPathMatReal ω₁ π)ᵀ *ᵥ z.1) :=
    lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm ω₁ z)
  have hmat : (rvPathMatReal (ω₁ ++ ω₂) π)ᵀ =
      (rvPathMatReal ω₂ π)ᵀ * (rvPathMatReal ω₁ π)ᵀ := by
    rw [rvPathMatReal_append, hperm, Matrix.transpose_mul]
  rw [rvDualMap_val, rvDualMap_val, rvDualMap_val, rvProj_def ((rvPathMatReal ω₁ π)ᵀ *ᵥ z.1),
    Matrix.mulVec_smul, rvProj_smul (inv_pos.mpr htot₁), Matrix.mulVec_mulVec, ← hmat]

lemma ietTotalLength_transpose_append {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ω₁ ω₂ : List Bool} (hperm : fvPathPerm ω₁ π = π)
    (z : RvClosedSimplex 𝒜) :
    ietTotalLength ((rvPathMatReal (ω₁ ++ ω₂) π)ᵀ *ᵥ z.1) =
      ietTotalLength ((rvPathMatReal ω₁ π)ᵀ *ᵥ z.1) *
        ietTotalLength ((rvPathMatReal ω₂ π)ᵀ *ᵥ (rvDualMap hπ hm ω₁ z).1) := by
  have htot₁ : 0 < ietTotalLength ((rvPathMatReal ω₁ π)ᵀ *ᵥ z.1) :=
    lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm ω₁ z)
  have hmat : (rvPathMatReal (ω₁ ++ ω₂) π)ᵀ =
      (rvPathMatReal ω₂ π)ᵀ * (rvPathMatReal ω₁ π)ᵀ := by
    rw [rvPathMatReal_append, hperm, Matrix.transpose_mul]
  rw [rvDualMap_val, rvProj_def ((rvPathMatReal ω₁ π)ᵀ *ᵥ z.1), Matrix.mulVec_smul,
    ietTotalLength_smul, Matrix.mulVec_mulVec, ← hmat, ← mul_assoc,
    mul_inv_cancel₀ htot₁.ne', one_mul]

lemma wordMap_rvDualMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (l : List (FirstReturnWord π γ₀)) (z : RvClosedSimplex 𝒜) :
    wordMap (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1) l z =
      rvDualMap hπ hm (l.map Subtype.val).flatten z := by
  induction l generalizing z with
  | nil => simp [wordMap_nil]
  | cons η rest ih =>
    rw [wordMap_cons, ih (rvDualMap hπ hm η.1 z)]
    have hfl : ((η :: rest).map Subtype.val).flatten =
        η.1 ++ (rest.map Subtype.val).flatten := by simp
    rw [hfl, rvDualMap_append hπ hm η.2.2.1 z]

/-- The Veech dual kernel `K(z, u) = (∑ α, z α * u α) ^ (-|𝒜|)` coupling the dual simplex
`RvClosedSimplex 𝒜` and the length simplex `rvSimplex 𝒜`. -/
noncomputable def veechKernel (z u : 𝒜 → ℝ) : ℝ :=
  ((∑ α : 𝒜, z α * u α) ^ Fintype.card 𝒜)⁻¹

omit [Nonempty 𝒜] in
lemma veechKernel_def (z u : 𝒜 → ℝ) :
    veechKernel z u = ((∑ α : 𝒜, z α * u α) ^ Fintype.card 𝒜)⁻¹ := rfl

omit [Nonempty 𝒜] in
lemma measurable_veechKernel :
    Measurable (fun p : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦ veechKernel p.1.1 p.2) := by
  have hdot : Measurable (fun p : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦ ∑ α : 𝒜, p.1.1 α * p.2 α) :=
    Finset.measurable_sum Finset.univ fun α _ ↦
      ((continuous_apply α).comp (continuous_subtype_val.comp continuous_fst)).measurable.mul
        ((continuous_apply α).comp continuous_snd).measurable
  exact (hdot.pow_const _).inv

lemma veechKernel_bounds {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (z : RvClosedSimplex 𝒜) {u : 𝒜 → ℝ} (hu : u ∈ closure (rvSimplexCyl π γ₀)) :
    1 ≤ veechKernel z.1 u ∧ veechKernel z.1 u ≤ rvDistConst π γ₀ := by
  have huS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hu
  have hM_pos : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
  have hu_ge := mem_closure_rvSimplexCyl_coord_ge hγ₀_pos hu
  have hu_le1 : ∀ α : 𝒜, u α ≤ 1 := fun α ↦ by
    rw [← huS.2, ietTotalLength_apply]
    exact Finset.single_le_sum (fun β _ ↦ (huS.1 β).le) (Finset.mem_univ α)
  have hdot_ge : (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ ∑ α : 𝒜, z.1 α * u α := by
    calc (fvMaxCS π γ₀ : ℝ)⁻¹
        = (∑ α : 𝒜, z.1 α) * (fvMaxCS π γ₀ : ℝ)⁻¹ := by
          rw [← ietTotalLength_apply, z.2.2, one_mul]
      _ = ∑ α : 𝒜, z.1 α * (fvMaxCS π γ₀ : ℝ)⁻¹ := Finset.sum_mul _ _ _
      _ ≤ ∑ α : 𝒜, z.1 α * u α :=
          Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hu_ge α) (z.2.1 α)
  have hdot_le : ∑ α : 𝒜, z.1 α * u α ≤ 1 := by
    calc ∑ α : 𝒜, z.1 α * u α
        ≤ ∑ α : 𝒜, z.1 α * 1 :=
          Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hu_le1 α) (z.2.1 α)
      _ = ∑ α : 𝒜, z.1 α := by simp
      _ = 1 := by rw [← ietTotalLength_apply, z.2.2]
  have hdot_pos : 0 < ∑ α : 𝒜, z.1 α * u α := lt_of_lt_of_le (inv_pos.mpr hM_pos) hdot_ge
  rw [veechKernel_def, rvDistConst_def]
  constructor
  · rw [one_le_inv₀ (pow_pos hdot_pos _)]
    exact pow_le_one₀ hdot_pos.le hdot_le
  · rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hdot_pos.le) ?_ _
    rw [inv_le_comm₀ hdot_pos hM_pos]
    exact hdot_ge

lemma abs_veechKernel_sub_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (z₁ z₂ : RvClosedSimplex 𝒜) {u : 𝒜 → ℝ} (hu : u ∈ closure (rvSimplexCyl π γ₀)) :
    |veechKernel z₁.1 u - veechKernel z₂.1 u| ≤ rvJacLipConst π γ₀ * dist z₁ z₂ := by
  have huS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hu
  have hM_pos : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
  have hM_ge1 : (1 : ℝ) ≤ (fvMaxCS π γ₀ : ℝ) :=
    Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm γ₀)
  have hu_ge := mem_closure_rvSimplexCyl_coord_ge hγ₀_pos hu
  have hu_le1 : ∀ α : 𝒜, u α ≤ 1 := fun α ↦ by
    rw [← huS.2, ietTotalLength_apply]
    exact Finset.single_le_sum (fun β _ ↦ (huS.1 β).le) (Finset.mem_univ α)
  set p₁ : ℝ := ∑ α : 𝒜, z₁.1 α * u α
  set p₂ : ℝ := ∑ α : 𝒜, z₂.1 α * u α
  have hp_ge : ∀ z : RvClosedSimplex 𝒜, (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ ∑ α : 𝒜, z.1 α * u α := by
    intro z
    calc (fvMaxCS π γ₀ : ℝ)⁻¹
        = (∑ α : 𝒜, z.1 α) * (fvMaxCS π γ₀ : ℝ)⁻¹ := by
          rw [← ietTotalLength_apply, z.2.2, one_mul]
      _ = ∑ α : 𝒜, z.1 α * (fvMaxCS π γ₀ : ℝ)⁻¹ := Finset.sum_mul _ _ _
      _ ≤ ∑ α : 𝒜, z.1 α * u α :=
          Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hu_ge α) (z.2.1 α)
  have hp₁_ge : (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ p₁ := hp_ge z₁
  have hp₂_ge : (fvMaxCS π γ₀ : ℝ)⁻¹ ≤ p₂ := hp_ge z₂
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le (inv_pos.mpr hM_pos) hp₁_ge
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le (inv_pos.mpr hM_pos) hp₂_ge
  have hp_diff : |p₁ - p₂| ≤ dist z₁ z₂ := by
    have hsub : p₁ - p₂ = ∑ α : 𝒜, (z₁.1 α - z₂.1 α) * u α := by
      simp only [p₁, p₂, ← Finset.sum_sub_distrib, sub_mul]
    rw [hsub, Subtype.dist_eq, dist_eq_norm]
    calc |∑ α : 𝒜, (z₁.1 α - z₂.1 α) * u α|
        ≤ ∑ α : 𝒜, |(z₁.1 α - z₂.1 α) * u α| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α : 𝒜, |z₁.1 α - z₂.1 α| * u α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [abs_mul, abs_of_pos (huS.1 α)]
      _ ≤ ∑ α : 𝒜, ‖z₁.1 - z₂.1‖ * u α := by
          refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right ?_ (huS.1 α).le
          simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁.1 - z₂.1) α
      _ = ‖z₁.1 - z₂.1‖ * ∑ α : 𝒜, u α := (Finset.mul_sum _ _ _).symm
      _ = ‖z₁.1 - z₂.1‖ := by rw [← ietTotalLength_apply, huS.2, mul_one]
  set a : ℝ := p₁⁻¹
  set b : ℝ := p₂⁻¹
  have ha_le : a ≤ (fvMaxCS π γ₀ : ℝ) := by
    rw [inv_le_comm₀ hp₁_pos hM_pos]; exact hp₁_ge
  have hb_le : b ≤ (fvMaxCS π γ₀ : ℝ) := by
    rw [inv_le_comm₀ hp₂_pos hM_pos]; exact hp₂_ge
  have hab_diff : |a - b| ≤ (fvMaxCS π γ₀ : ℝ) ^ 2 * dist z₁ z₂ := by
    have heq : a - b = (p₂ - p₁) / (p₁ * p₂) := by
      simp only [a, b]; field_simp [hp₁_pos.ne', hp₂_pos.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hp₁_pos hp₂_pos)]
    have hprod_ge : ((fvMaxCS π γ₀ : ℝ) ^ 2)⁻¹ ≤ p₁ * p₂ := by
      calc ((fvMaxCS π γ₀ : ℝ) ^ 2)⁻¹
          = (fvMaxCS π γ₀ : ℝ)⁻¹ * (fvMaxCS π γ₀ : ℝ)⁻¹ := by
            field_simp [hM_pos.ne']
        _ ≤ p₁ * p₂ := mul_le_mul hp₁_ge hp₂_ge (inv_nonneg.mpr hM_pos.le) hp₁_pos.le
    calc |p₁ - p₂| / (p₁ * p₂)
        ≤ dist z₁ z₂ / (p₁ * p₂) := div_le_div_of_nonneg_right hp_diff (mul_pos hp₁_pos hp₂_pos).le
      _ ≤ dist z₁ z₂ / ((fvMaxCS π γ₀ : ℝ) ^ 2)⁻¹ :=
          div_le_div_of_nonneg_left dist_nonneg (by positivity) hprod_ge
      _ = (fvMaxCS π γ₀ : ℝ) ^ 2 * dist z₁ z₂ := by field_simp [hM_pos.ne']
  rw [veechKernel_def, veechKernel_def, ← inv_pow, ← inv_pow]
  change |a ^ Fintype.card 𝒜 - b ^ Fintype.card 𝒜| ≤ rvJacLipConst π γ₀ * dist z₁ z₂
  rw [← geom_sum₂_mul a b (Fintype.card 𝒜), abs_mul]
  have hsum_le : |∑ i ∈ Finset.range (Fintype.card 𝒜), a ^ i * b ^ (Fintype.card 𝒜 - 1 - i)| ≤
      (Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1) := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (Fintype.card 𝒜), a ^ i * b ^ (Fintype.card 𝒜 - 1 - i) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    rw [abs_of_nonneg hnn]
    calc ∑ i ∈ Finset.range (Fintype.card 𝒜), a ^ i * b ^ (Fintype.card 𝒜 - 1 - i)
        ≤ ∑ _i ∈ Finset.range (Fintype.card 𝒜), (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < Fintype.card 𝒜 := Finset.mem_range.mp hi
          calc a ^ i * b ^ (Fintype.card 𝒜 - 1 - i)
              ≤ (fvMaxCS π γ₀ : ℝ) ^ i * (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp₁_pos.le) ha_le _)
                  (pow_le_pow_left₀ (inv_nonneg.mpr hp₂_pos.le) hb_le _) (by positivity)
                  (by positivity)
            _ = (fvMaxCS π γ₀ : ℝ) ^ (i + (Fintype.card 𝒜 - 1 - i)) := (pow_add _ _ _).symm
            _ = (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1) := by congr 1; omega
      _ = (Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hd_pos : 1 ≤ Fintype.card 𝒜 := Fintype.card_pos
  have hpow : (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1) * (fvMaxCS π γ₀ : ℝ) ^ 2 =
      (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [rvJacLipConst_def]
  calc |∑ i ∈ Finset.range (Fintype.card 𝒜), a ^ i * b ^ (Fintype.card 𝒜 - 1 - i)| * |a - b|
      ≤ ((Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1)) *
          ((fvMaxCS π γ₀ : ℝ) ^ 2 * dist z₁ z₂) :=
        mul_le_mul hsum_le hab_diff (abs_nonneg _) (by positivity)
    _ = (Fintype.card 𝒜 : ℝ) *
          ((fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 - 1) * (fvMaxCS π γ₀ : ℝ) ^ 2) *
          dist z₁ z₂ := by ring
    _ = (Fintype.card 𝒜 : ℝ) * (fvMaxCS π γ₀ : ℝ) ^ (Fintype.card 𝒜 + 1) * dist z₁ z₂ := by
        rw [hpow]

/-- Exact Veech kernel transformation identity:
`K(z, T_{B_ω} u) * rvJac π ω u = |B_ωᵀ z|^{-|𝒜|} * K(T^*_ω z, u)`. -/
lemma veechKernel_projAction_mul_rvJac {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ω : List Bool) (z : RvClosedSimplex 𝒜)
    {u : 𝒜 → ℝ} (hu : u ∈ rvSimplex 𝒜) :
    veechKernel z.1 (rvProjAction (rvPathMatReal ω π) u) * rvJac π ω u =
      ((ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜)⁻¹ *
        veechKernel (rvDualMap hπ hm ω z).1 u := by
  classical
  set B := rvPathMatReal ω π
  have hdet : B.det ≠ 0 := by rw [det_rvPathMatReal hπ hm ω]; exact one_ne_zero
  have hBu_pos : IsPosLengthVec (B *ᵥ u) :=
    isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg ω π) hdet hu.1
  set s : ℝ := ietTotalLength (B *ᵥ u)
  set t : ℝ := ietTotalLength (Bᵀ *ᵥ z.1)
  have hs_pos : 0 < s := ietTotalLength_pos_of_pos hBu_pos
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm ω z)
  have hdot : ∑ α : 𝒜, z.1 α * rvProjAction B u α =
      s⁻¹ * t * ∑ β : 𝒜, (rvDualMap hπ hm ω z).1 β * u β := by
    have h1 : ∑ α : 𝒜, z.1 α * rvProjAction B u α =
        s⁻¹ * ∑ α : 𝒜, z.1 α * (B *ᵥ u) α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change z.1 α * (s⁻¹ * (B *ᵥ u) α) = s⁻¹ * (z.1 α * (B *ᵥ u) α)
      ring
    have h2 : ∑ α : 𝒜, z.1 α * (B *ᵥ u) α = ∑ β : 𝒜, (Bᵀ *ᵥ z.1) β * u β := by
      simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    have h3 : ∑ β : 𝒜, (Bᵀ *ᵥ z.1) β * u β =
        t * ∑ β : 𝒜, (rvDualMap hπ hm ω z).1 β * u β := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change (Bᵀ *ᵥ z.1) β * u β = t * (t⁻¹ * (Bᵀ *ᵥ z.1) β * u β)
      field_simp [ht_pos.ne']
    rw [h1, h2, h3, mul_assoc]
  rw [veechKernel_def, rvJac_def, veechKernel_def, hdot]
  change ((s⁻¹ * t * ∑ β : 𝒜, (rvDualMap hπ hm ω z).1 β * u β) ^ Fintype.card 𝒜)⁻¹ *
      (s ^ Fintype.card 𝒜)⁻¹ =
    (t ^ Fintype.card 𝒜)⁻¹ * ((∑ β : 𝒜, (rvDualMap hπ hm ω z).1 β * u β) ^ Fintype.card 𝒜)⁻¹
  have hs_ne : s ^ Fintype.card 𝒜 ≠ 0 := pow_ne_zero _ hs_pos.ne'
  rw [mul_pow, mul_pow, inv_pow, mul_inv, mul_inv, inv_inv]
  field_simp [hs_ne]

/-- Veech kernel normalizing integral `Z(z) = ∫ K(z, u) dμ₀(u)` on `RvClosedSimplex 𝒜`. -/
noncomputable def veechZ (π : PermPair 𝒜) (γ₀ : List Bool) (z : RvClosedSimplex 𝒜) : ℝ :=
  ∫ u, veechKernel z.1 u ∂(rvRefMeasure π γ₀)

lemma veechZ_def (π : PermPair 𝒜) (γ₀ : List Bool) (z : RvClosedSimplex 𝒜) :
    veechZ π γ₀ z = ∫ u, veechKernel z.1 u ∂(rvRefMeasure π γ₀) := rfl

lemma integrable_veechKernel {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (z : RvClosedSimplex 𝒜) :
    Integrable (fun u ↦ veechKernel z.1 u) (rvRefMeasure π γ₀) := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hmeas : Measurable (fun u : 𝒜 → ℝ ↦ veechKernel z.1 u) :=
    measurable_veechKernel.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (rvDistConst π γ₀) ?_
  filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu
  have hb := veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one hb.1)]
  exact hb.2

lemma veechZ_bounds {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (z : RvClosedSimplex 𝒜) :
    1 ≤ veechZ π γ₀ z ∧ veechZ π γ₀ z ≤ rvDistConst π γ₀ := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hint := integrable_veechKernel hπ hm hγ₀_pos z
  rw [veechZ_def]
  constructor
  · calc (1 : ℝ) = ∫ _u, (1 : ℝ) ∂(rvRefMeasure π γ₀) := by simp
      _ ≤ ∫ u, veechKernel z.1 u ∂(rvRefMeasure π γ₀) := by
          refine integral_mono_ae (integrable_const 1) hint ?_
          filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu
          exact (veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hu)).1
  · calc ∫ u, veechKernel z.1 u ∂(rvRefMeasure π γ₀)
        ≤ ∫ _u, rvDistConst π γ₀ ∂(rvRefMeasure π γ₀) := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu
          exact (veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hu)).2
      _ = rvDistConst π γ₀ := by simp

lemma lintegral_veechKernel_eq_ofReal_integral {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (z : RvClosedSimplex 𝒜)
    {S : Set (𝒜 → ℝ)} :
    ∫⁻ u in S, ENNReal.ofReal (veechKernel z.1 u) ∂(rvRefMeasure π γ₀) =
      ENNReal.ofReal (∫ u in S, veechKernel z.1 u ∂(rvRefMeasure π γ₀)) := by
  have hint := (integrable_veechKernel hπ hm hγ₀_pos z).integrableOn (s := S)
  have hnn : 0 ≤ᵐ[(rvRefMeasure π γ₀).restrict S] fun u ↦ veechKernel z.1 u := by
    filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)] with u hu
    exact le_trans zero_le_one (veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hu)).1
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

lemma abs_setIntegral_veechKernel_sub_le {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (z₁ z₂ : RvClosedSimplex 𝒜) (S : Set (𝒜 → ℝ)) :
    |∫ u in S, veechKernel z₁.1 u ∂(rvRefMeasure π γ₀) -
      ∫ u in S, veechKernel z₂.1 u ∂(rvRefMeasure π γ₀)| ≤
      rvJacLipConst π γ₀ * dist z₁ z₂ *
        ∫ u in S, veechKernel z₁.1 u ∂(rvRefMeasure π γ₀) := by
  have h1 := (integrable_veechKernel hπ hm hγ₀_pos z₁).integrableOn (s := S)
  have h2 := (integrable_veechKernel hπ hm hγ₀_pos z₂).integrableOn (s := S)
  rw [← integral_sub h1 h2, ← Real.norm_eq_abs]
  calc ‖∫ u in S, (veechKernel z₁.1 u - veechKernel z₂.1 u) ∂(rvRefMeasure π γ₀)‖
      ≤ ∫ u in S, ‖veechKernel z₁.1 u - veechKernel z₂.1 u‖ ∂(rvRefMeasure π γ₀) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in S, rvJacLipConst π γ₀ * dist z₁ z₂ * veechKernel z₁.1 u
        ∂(rvRefMeasure π γ₀) := by
        refine integral_mono_ae (h1.sub h2).norm (h1.const_mul _) ?_
        filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)] with u hu
        have hb := veechKernel_bounds hπ hm hγ₀_pos z₁ (subset_closure hu)
        have hlip := abs_veechKernel_sub_le hπ hm hγ₀_pos z₁ z₂ (subset_closure hu)
        rw [Real.norm_eq_abs]
        calc |veechKernel z₁.1 u - veechKernel z₂.1 u|
            ≤ rvJacLipConst π γ₀ * dist z₁ z₂ := hlip
          _ = rvJacLipConst π γ₀ * dist z₁ z₂ * 1 := (mul_one _).symm
          _ ≤ rvJacLipConst π γ₀ * dist z₁ z₂ * veechKernel z₁.1 u :=
              mul_le_mul_of_nonneg_left hb.1
                (mul_nonneg (rvJacLipConst_pos hπ hm γ₀).le dist_nonneg)
    _ = rvJacLipConst π γ₀ * dist z₁ z₂ * ∫ u in S, veechKernel z₁.1 u ∂(rvRefMeasure π γ₀) :=
        integral_const_mul _ _

lemma continuous_veechZ {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) :
    Continuous (veechZ π γ₀) := by
  rw [Metric.continuous_iff]
  intro z₁ ε hε
  set C : ℝ := rvJacLipConst π γ₀ * rvDistConst π γ₀
  have hC_pos : 0 < C := mul_pos (rvJacLipConst_pos hπ hm γ₀) (rvDistConst_pos hπ hm γ₀)
  refine ⟨ε / C, div_pos hε hC_pos, fun z₂ hz₂ ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have h1 := abs_setIntegral_veechKernel_sub_le hπ hm hγ₀_pos z₁ z₂ Set.univ
  simp only [Measure.restrict_univ, ← veechZ_def] at h1
  have hb := (veechZ_bounds hπ hm hγ₀_pos z₁).2
  calc |veechZ π γ₀ z₁ - veechZ π γ₀ z₂|
      ≤ rvJacLipConst π γ₀ * dist z₁ z₂ * veechZ π γ₀ z₁ := h1
    _ ≤ rvJacLipConst π γ₀ * dist z₁ z₂ * rvDistConst π γ₀ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg (rvJacLipConst_pos hπ hm γ₀).le dist_nonneg)
    _ = C * dist z₂ z₁ := by rw [dist_comm]; simp only [C]; ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hz₂ hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Forward Veech dual transition weight
`w^*_η(z) = Z(T^*_η z) / (Z(z) * |B_ηᵀ z|^{|𝒜|})` on `RvClosedSimplex 𝒜`. -/
noncomputable def rvDualWeight {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool)
    (η : FirstReturnWord π γ₀) (z : RvClosedSimplex 𝒜) : ℝ :=
  veechZ π γ₀ (rvDualMap hπ hm η.1 z) /
    (veechZ π γ₀ z * (ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜)

lemma rvDualWeight_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool)
    (η : FirstReturnWord π γ₀) (z : RvClosedSimplex 𝒜) :
    rvDualWeight hπ hm γ₀ η z =
      veechZ π γ₀ (rvDualMap hπ hm η.1 z) /
        (veechZ π γ₀ z * (ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜) := rfl

lemma rvDualWeight_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (η : FirstReturnWord π γ₀) (z : RvClosedSimplex 𝒜) :
    0 < rvDualWeight hπ hm γ₀ η z := by
  have hz1 : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
  have hz2 : 0 < veechZ π γ₀ (rvDualMap hπ hm η.1 z) :=
    lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos _).1
  have ht : 0 < ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1) :=
    lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm η.1 z)
  rw [rvDualWeight_def]
  positivity

lemma continuous_rvDualWeight {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (η : FirstReturnWord π γ₀) :
    Continuous (rvDualWeight hπ hm γ₀ η) := by
  have hZ := continuous_veechZ hπ hm hγ₀_pos
  have hT := continuous_rvDualMap hπ hm η.1
  have htot : Continuous (fun z : RvClosedSimplex 𝒜 ↦
      (ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜) :=
    ((continuous_ietTotalLength.comp
      ((continuous_mulVec_real (rvPathMatReal η.1 π)ᵀ).comp continuous_subtype_val)).pow _)
  refine (hZ.comp hT).div (hZ.mul htot) fun z ↦ ?_
  have hz : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
  have ht : 0 < ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1) :=
    lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm η.1 z)
  exact (mul_pos hz (pow_pos ht _)).ne'

lemma lintegral_veechKernel_rvSimplexCyl {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ ω : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (hperm : fvPathPerm ω π = π) (hsub : rvSimplexCyl π (ω ++ γ₀) ⊆ rvSimplexCyl π γ₀)
    (z : RvClosedSimplex 𝒜) :
    ∫⁻ y in rvSimplexCyl π (ω ++ γ₀), ENNReal.ofReal (veechKernel z.1 y) ∂(rvRefMeasure π γ₀) =
      ENNReal.ofReal (((ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜)⁻¹ *
        veechZ π γ₀ (rvDualMap hπ hm ω z)) := by
  have hmap := map_withDensity_rvJac_rvRefMeasure hπ hm hperm hsub
  have hmeas_K : Measurable (fun y : 𝒜 → ℝ ↦ ENNReal.ofReal (veechKernel z.1 y)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_veechKernel.comp (measurable_const.prodMk measurable_id))
  have hmeas_jac : Measurable (fun y : 𝒜 → ℝ ↦ ENNReal.ofReal (rvJac π ω y)) :=
    ENNReal.measurable_ofReal.comp (measurable_rvJac π ω)
  have hmeas_KT : Measurable (fun u : 𝒜 → ℝ ↦
      ENNReal.ofReal (veechKernel z.1 (rvProjAction (rvPathMatReal ω π) u))) :=
    hmeas_K.comp (measurable_rvProjAction _)
  rw [← hmap, lintegral_map hmeas_K (measurable_rvProjAction _),
    lintegral_withDensity_eq_lintegral_mul _ hmeas_jac hmeas_KT]
  have hae : (fun u ↦ ENNReal.ofReal (rvJac π ω u) *
      ENNReal.ofReal (veechKernel z.1 (rvProjAction (rvPathMatReal ω π) u))) =ᵐ[rvRefMeasure π γ₀]
      fun u ↦ ENNReal.ofReal (((ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜)⁻¹) *
        ENNReal.ofReal (veechKernel (rvDualMap hπ hm ω z).1 u) := by
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu
    have huS := hu.1
    have hjac_nn : 0 ≤ rvJac π ω u := rvJac_nonneg ω huS.1
    have ht_pos : 0 < ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1) :=
      lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm ω z)
    rw [← ENNReal.ofReal_mul hjac_nn, mul_comm,
      veechKernel_projAction_mul_rvJac hπ hm ω z huS,
      ENNReal.ofReal_mul (by positivity)]
  have hmeas_K' : Measurable (fun u : 𝒜 → ℝ ↦
      ENNReal.ofReal (veechKernel (rvDualMap hπ hm ω z).1 u)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_veechKernel.comp (measurable_const.prodMk measurable_id))
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ hmeas_K']
  have hZ := lintegral_veechKernel_eq_ofReal_integral hπ hm hγ₀_pos
    (rvDualMap hπ hm ω z) (S := Set.univ)
  simp only [Measure.restrict_univ, ← veechZ_def] at hZ
  have ht_pos : 0 < ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1) :=
    lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm ω z)
  rw [hZ, ← ENNReal.ofReal_mul (by positivity)]

lemma integral_veechKernel_rvSimplexCyl {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ ω : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (hperm : fvPathPerm ω π = π) (hsub : rvSimplexCyl π (ω ++ γ₀) ⊆ rvSimplexCyl π γ₀)
    (z : RvClosedSimplex 𝒜) :
    ∫ y in rvSimplexCyl π (ω ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀) =
      ((ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜)⁻¹ *
        veechZ π γ₀ (rvDualMap hπ hm ω z) := by
  have hL := lintegral_veechKernel_rvSimplexCyl hπ hm hγ₀_pos hperm hsub z
  rw [lintegral_veechKernel_eq_ofReal_integral hπ hm hγ₀_pos z] at hL
  have h1 : 0 ≤ ∫ y in rvSimplexCyl π (ω ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀) := by
    refine setIntegral_nonneg_ae (measurableSet_rvSimplexCyl hπ hm _) ?_
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu _
    exact le_trans zero_le_one (veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hu)).1
  have h2 : 0 ≤ ((ietTotalLength ((rvPathMatReal ω π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜)⁻¹ *
      veechZ π γ₀ (rvDualMap hπ hm ω z) := by
    have ht := one_le_ietTotalLength_transpose_mulVec hπ hm ω z
    have hZ := (veechZ_bounds hπ hm hγ₀_pos (rvDualMap hπ hm ω z)).1
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hL

lemma wordWeight_rvDualWeight_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (l : List (FirstReturnWord π γ₀)) (z : RvClosedSimplex 𝒜) :
    wordWeight (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
        (rvDualWeight hπ hm γ₀) l z =
      veechZ π γ₀ (rvDualMap hπ hm (l.map Subtype.val).flatten z) /
        (veechZ π γ₀ z *
          (ietTotalLength ((rvPathMatReal (l.map Subtype.val).flatten π)ᵀ *ᵥ z.1)) ^
            Fintype.card 𝒜) := by
  classical
  induction l generalizing z with
  | nil =>
    have hz : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
    simp only [wordWeight_nil, List.map_nil, List.flatten_nil, rvDualMap_nil, rvPathMatReal_nil,
      Matrix.transpose_one, Matrix.one_mulVec, z.2.2, one_pow, mul_one, div_self hz.ne']
  | cons η rest ih =>
    set z₁ := rvDualMap hπ hm η.1 z
    have hz : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
    have hz₁ : 0 < veechZ π γ₀ z₁ := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z₁).1
    have ht₁ : 0 < ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1) :=
      lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm η.1 z)
    have ht₂ : 0 < ietTotalLength ((rvPathMatReal (rest.map Subtype.val).flatten π)ᵀ *ᵥ z₁.1) :=
      lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm _ z₁)
    have hfl : ((η :: rest).map Subtype.val).flatten =
        η.1 ++ (rest.map Subtype.val).flatten := by simp
    rw [wordWeight_cons, ih z₁, rvDualWeight_def, hfl,
      rvDualMap_append hπ hm η.2.2.1 z,
      ietTotalLength_transpose_append hπ hm η.2.2.1 z, mul_pow]
    have h1 : (ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜 ≠ 0 :=
      pow_ne_zero _ ht₁.ne'
    have h2 : (ietTotalLength ((rvPathMatReal (rest.map Subtype.val).flatten π)ᵀ *ᵥ z₁.1)) ^
        Fintype.card 𝒜 ≠ 0 := pow_ne_zero _ ht₂.ne'
    simp only [z₁] at hz₁ h2 ⊢
    field_simp [hz.ne', hz₁.ne', h1, h2]

lemma rvSimplexCyl_flatten_map_subset {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (l : List (FirstReturnWord π γ₀)) :
    rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀) ⊆ rvSimplexCyl π γ₀ := by
  let ws : FirstReturnList π γ₀ l.length :=
    ⟨l.map Subtype.val, List.length_map _, fun w hw ↦ by
      obtain ⟨η, -, rfl⟩ := List.mem_map.mp hw
      exact η.2⟩
  exact rvSimplexCyl_firstReturnList_subset hπ hm ws

/-- Exact integral formula for `n`-step dual weights:
`wordWeight rvDualMap rvDualWeight l z = (Z(z))⁻¹ * ∫_{Δ(ω ++ γ₀)} K(z, y) dμ₀(y)`. -/
lemma wordWeight_rvDualWeight_eq_integral {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (l : List (FirstReturnWord π γ₀)) (z : RvClosedSimplex 𝒜) :
    wordWeight (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
        (rvDualWeight hπ hm γ₀) l z =
      (veechZ π γ₀ z)⁻¹ *
        ∫ y in rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀),
          veechKernel z.1 y ∂(rvRefMeasure π γ₀) := by
  rw [wordWeight_rvDualWeight_eq hπ hm hγ₀_pos l z,
    integral_veechKernel_rvSimplexCyl hπ hm hγ₀_pos
      (rvPathPerm_flatten_map_firstReturn l) (rvSimplexCyl_flatten_map_subset hπ hm l) z]
  have hz : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
  have ht : 0 < ietTotalLength ((rvPathMatReal (l.map Subtype.val).flatten π)ᵀ *ᵥ z.1) :=
    lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm _ z)
  have ht_ne : (ietTotalLength ((rvPathMatReal (l.map Subtype.val).flatten π)ᵀ *ᵥ z.1)) ^
      Fintype.card 𝒜 ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp [hz.ne', ht_ne]

private lemma pairwise_disjoint_rvSimplexCyl_firstReturn {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_ne : γ₀ ≠ []) :
    Pairwise fun η₁ η₂ : FirstReturnWord π γ₀ ↦
      Disjoint (rvSimplexCyl π (η₁.1 ++ γ₀)) (rvSimplexCyl π (η₂.1 ++ γ₀)) :=
  fun η₁ η₂ hne ↦ rvSimplexCyl_firstReturn_disjoint hπ hm hγ₀_ne η₁.2 η₂.2
    (fun h ↦ hne (Subtype.ext h))

lemma rvRefMeasure_firstReturnWord_iUnion_compl {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hunb : IsUnbordered γ₀) :
    rvRefMeasure π γ₀ (⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.1 ++ γ₀))ᶜ = 0 := by
  have hprob := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hdisj := pairwise_disjoint_rvSimplexCyl_firstReturn hπ hm hunb.1
  have hmeas : ∀ η : FirstReturnWord π γ₀, MeasurableSet (rvSimplexCyl π (η.1 ++ γ₀)) :=
    fun η ↦ measurableSet_rvSimplexCyl hπ hm _
  let e1 : FirstReturnWord π γ₀ ≃ FirstReturnList π γ₀ 1 :=
    { toFun := fun η ↦ ⟨[η.1], rfl, fun w hw ↦ by
        rw [List.mem_singleton.mp hw]; exact η.2⟩
      invFun := fun ws ↦ ⟨ws.1.head (List.ne_nil_of_length_eq_add_one ws.2.1),
        ws.2.2 _ (List.head_mem _)⟩
      left_inv := fun η ↦ Subtype.ext rfl
      right_inv := fun ws ↦ by
        apply Subtype.ext
        rcases ws with ⟨ls, hlen, _⟩
        rcases ls with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen ⊢ }
  have hsum1 : ∑' η : FirstReturnWord π γ₀, rvRefMeasure π γ₀ (rvSimplexCyl π (η.1 ++ γ₀)) = 1 := by
    have h := rvRefMeasure_rvSimplexCyl_firstReturnList_sum hπ hm hunb 1
    rw [← e1.tsum_eq fun ws ↦ rvRefMeasure π γ₀ (rvSimplexCyl π (ws.1.flatten ++ γ₀))] at h
    simpa [e1] using h
  have hU_eq : rvRefMeasure π γ₀ (⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.1 ++ γ₀)) = 1 := by
    rw [measure_iUnion hdisj hmeas, hsum1]
  have htot := measure_add_measure_compl (μ := rvRefMeasure π γ₀) (MeasurableSet.iUnion hmeas)
  rw [hU_eq, hprob.measure_univ] at htot
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using htot)

lemma rvDualWeight_hasSum {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (z : RvClosedSimplex 𝒜) :
    HasSum (fun η : FirstReturnWord π γ₀ ↦ rvDualWeight hπ hm γ₀ η z) 1 := by
  have hz_pos : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
  have hdisj := pairwise_disjoint_rvSimplexCyl_firstReturn hπ hm hunb.1
  have hmeas : ∀ η : FirstReturnWord π γ₀, MeasurableSet (rvSimplexCyl π (η.1 ++ γ₀)) :=
    fun η ↦ measurableSet_rvSimplexCyl hπ hm _
  have hint : Integrable (fun u ↦ veechKernel z.1 u) (rvRefMeasure π γ₀) :=
    integrable_veechKernel hπ hm hγ₀_pos z
  have hhs_int : HasSum
      (fun η : FirstReturnWord π γ₀ ↦
        ∫ y in rvSimplexCyl π (η.1 ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀))
      (∫ y in ⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.1 ++ γ₀),
        veechKernel z.1 y ∂(rvRefMeasure π γ₀)) :=
    hasSum_integral_iUnion hmeas hdisj hint.integrableOn
  have hfull : ∫ y in ⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.1 ++ γ₀),
      veechKernel z.1 y ∂(rvRefMeasure π γ₀) = veechZ π γ₀ z := by
    rw [veechZ_def]
    have hres : (rvRefMeasure π γ₀).restrict
        (⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.1 ++ γ₀)) = rvRefMeasure π γ₀ :=
      Measure.restrict_eq_self_of_ae_mem
        (mem_ae_iff.mpr (rvRefMeasure_firstReturnWord_iUnion_compl hπ hm hunb))
    rw [hres]
  rw [hfull] at hhs_int
  have hhs_mul := hhs_int.mul_left (veechZ π γ₀ z)⁻¹
  rw [inv_mul_cancel₀ hz_pos.ne'] at hhs_mul
  refine hhs_mul.congr_fun fun η ↦ ?_
  have h1 := wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos [η] z
  simpa [wordWeight_cons, wordWeight_nil] using h1

lemma rvDualWeight_le_dom {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (η : FirstReturnWord π γ₀) (z : RvClosedSimplex 𝒜) :
    rvDualWeight hπ hm γ₀ η z ≤
      rvDistConst π γ₀ * (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀)) := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have h1 := wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos [η] z
  simp only [wordWeight_cons, wordWeight_nil, mul_one, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil] at h1
  rw [h1]
  have hz_ge1 : 1 ≤ veechZ π γ₀ z := (veechZ_bounds hπ hm hγ₀_pos z).1
  have hinv_le1 : (veechZ π γ₀ z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz_ge1
  have hint_le : ∫ y in rvSimplexCyl π (η.1 ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀) ≤
      rvDistConst π γ₀ * (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀)) := by
    calc ∫ y in rvSimplexCyl π (η.1 ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀)
        ≤ ∫ _y in rvSimplexCyl π (η.1 ++ γ₀), rvDistConst π γ₀ ∂(rvRefMeasure π γ₀) := by
          refine integral_mono_ae (integrable_veechKernel hπ hm hγ₀_pos z).integrableOn
            (integrable_const _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)] with u hu
          exact (veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hu)).2
      _ = (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀)) * rvDistConst π γ₀ := by
          rw [setIntegral_const, smul_eq_mul]
      _ = rvDistConst π γ₀ * (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀)) := mul_comm _ _
  have hint_nn : 0 ≤ ∫ y in rvSimplexCyl π (η.1 ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀) := by
    refine setIntegral_nonneg_ae (measurableSet_rvSimplexCyl hπ hm _) ?_
    filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu _
    exact le_trans zero_le_one (veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hu)).1
  calc (veechZ π γ₀ z)⁻¹ *
          ∫ y in rvSimplexCyl π (η.1 ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀)
      ≤ 1 * ∫ y in rvSimplexCyl π (η.1 ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀) :=
        mul_le_mul_of_nonneg_right hinv_le1 hint_nn
    _ = ∫ y in rvSimplexCyl π (η.1 ++ γ₀), veechKernel z.1 y ∂(rvRefMeasure π γ₀) := one_mul _
    _ ≤ rvDistConst π γ₀ * (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀)) := hint_le

/-- **Existence of Stationary Dual Probability Measure**: there exists a Borel probability measure
`ν^*` on `RvClosedSimplex 𝒜` stationary for `(rvDualMap, rvDualWeight)`. -/
theorem exists_rvDualMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∃ ν : ProbabilityMeasure (RvClosedSimplex 𝒜),
      (ν : Measure (RvClosedSimplex 𝒜)) =
        baseStepMeasure (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
          (rvDualWeight hπ hm γ₀) (ν : Measure (RvClosedSimplex 𝒜)) := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hdisj := pairwise_disjoint_rvSimplexCyl_firstReturn hπ hm hunb.1
  have hmeas : ∀ η : FirstReturnWord π γ₀, MeasurableSet (rvSimplexCyl π (η.1 ++ γ₀)) :=
    fun η ↦ measurableSet_rvSimplexCyl hπ hm _
  have hsumm_meas : Summable (fun η : FirstReturnWord π γ₀ ↦
      (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀))) := by
    refine summable_of_sum_le (c := 1) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
    have hfin : ∑ η ∈ s, rvRefMeasure π γ₀ (rvSimplexCyl π (η.1 ++ γ₀)) ≤ 1 := by
      rw [← measure_biUnion_finset (fun i _ j _ hne ↦ hdisj hne) (fun i _ ↦ hmeas i)]
      exact prob_le_one
    have htoReal : ∑ η ∈ s, (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀)) =
        (∑ η ∈ s, rvRefMeasure π γ₀ (rvSimplexCyl π (η.1 ++ γ₀))).toReal := by
      rw [ENNReal.toReal_sum fun η _ ↦ measure_ne_top _ _]
      rfl
    rw [htoReal]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hfin).trans_eq ENNReal.toReal_one
  let T : FirstReturnWord π γ₀ → RvClosedSimplex 𝒜 → RvClosedSimplex 𝒜 :=
    fun η ↦ rvDualMap hπ hm η.1
  let w : FirstReturnWord π γ₀ → RvClosedSimplex 𝒜 → ℝ := rvDualWeight hπ hm γ₀
  let b : FirstReturnWord π γ₀ → ℝ :=
    fun η ↦ rvDistConst π γ₀ * (rvRefMeasure π γ₀).real (rvSimplexCyl π (η.1 ++ γ₀))
  have hT : ∀ η, Continuous (T η) := fun η ↦ continuous_rvDualMap hπ hm η.1
  have hw_cont : ∀ η, Continuous (w η) := fun η ↦ continuous_rvDualWeight hπ hm hγ₀_pos η
  have hw_nn : ∀ η z, 0 ≤ w η z := fun η z ↦ (rvDualWeight_pos hπ hm hγ₀_pos η z).le
  have hw_sum : ∀ z, HasSum (fun η ↦ w η z) 1 := fun z ↦ rvDualWeight_hasSum hπ hm hγ₀_pos hunb z
  have hb_sum : Summable b := hsumm_meas.mul_left (rvDistConst π γ₀)
  have hb_le : ∀ η z, w η z ≤ b η := fun η z ↦ rvDualWeight_le_dom hπ hm hγ₀_pos η z
  exact exists_stationary_baseMeasure (T := T) (w := w) (b := b)
    hT hw_cont hw_nn hw_sum hb_sum hb_le

/-- **Existence of Forward Stationary Projective Family**: for every `1 ≤ k ≤ g`, there exists a
stationary family `μ^* : RvClosedSimplex 𝒜 → ProbabilityMeasure (Proj1 (wedgeFund g k hkg))` for
`(rvDualMap, rvDualWeight, rvWordWedgeOpAdj)` with uniform bounded distortion, TV-Lipschitzness,
and zero mass on every proper projective subspace. -/
theorem exists_rvFwdProjFamily {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∃ (μ : RvClosedSimplex 𝒜 → ProbabilityMeasure (Proj1 (wedgeFund g k hkg))) (D L : ℝ),
      0 < D ∧ 0 ≤ L ∧
      (∀ z : RvClosedSimplex 𝒜,
        (μ z : Measure (Proj1 (wedgeFund g k hkg))) =
          projStepMeasure (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
            (rvDualWeight hπ hm γ₀) (rvWordWedgeOpAdj hπ hm hkg e he)
            (rvWordWedgeOpAdj_injective hπ hm hkg e he) μ z) ∧
      (∀ (z₁ z₂ : RvClosedSimplex 𝒜) (A : Set (Proj1 (wedgeFund g k hkg))), MeasurableSet A →
        (μ z₁ : Measure (Proj1 (wedgeFund g k hkg))).real A ≤
          D * (μ z₂ : Measure (Proj1 (wedgeFund g k hkg))).real A) ∧
      (∀ (z₁ z₂ : RvClosedSimplex 𝒜) (A : Set (Proj1 (wedgeFund g k hkg))), MeasurableSet A →
        |(μ z₁ : Measure (Proj1 (wedgeFund g k hkg))).real A -
          (μ z₂ : Measure (Proj1 (wedgeFund g k hkg))).real A| ≤ L * dist z₁ z₂) ∧
      (∀ (V : Submodule ℝ (wedgeFund g k hkg)), V ≠ ⊤ → ∀ z : RvClosedSimplex 𝒜,
        (μ z : Measure (Proj1 (wedgeFund g k hkg))) (fvProjSub V) = 0) := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  set D₀ : ℝ := rvDistConst π γ₀
  set L₀ : ℝ := rvJacLipConst π γ₀
  have hD₀_pos : 0 < D₀ := rvDistConst_pos hπ hm γ₀
  have hL₀_pos : 0 < L₀ := rvJacLipConst_pos hπ hm γ₀
  set D : ℝ := D₀ ^ 2
  set L : ℝ := (1 + D₀ ^ 2) * L₀
  have hD_pos : 0 < D := pow_pos hD₀_pos 2
  have hL_nn : 0 ≤ L := by positivity
  have hdist : ∀ (l : List (FirstReturnWord π γ₀)) (z₁ z₂ : RvClosedSimplex 𝒜),
      wordWeight (fun η ↦ rvDualMap hπ hm η.1) (rvDualWeight hπ hm γ₀) l z₁ ≤
        D * wordWeight (fun η ↦ rvDualMap hπ hm η.1) (rvDualWeight hπ hm γ₀) l z₂ := by
    intro l z₁ z₂
    rw [wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos l z₁,
      wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos l z₂]
    set S := rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)
    have hZ₁ := veechZ_bounds hπ hm hγ₀_pos z₁
    have hZ₂ := veechZ_bounds hπ hm hγ₀_pos z₂
    have hI₁_le : ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀) ≤
        D₀ * (rvRefMeasure π γ₀).real S := by
      calc ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀)
          ≤ ∫ _y in S, D₀ ∂(rvRefMeasure π γ₀) := by
            refine integral_mono_ae (integrable_veechKernel hπ hm hγ₀_pos z₁).integrableOn
              (integrable_const _).integrableOn ?_
            filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)] with u hu
            exact (veechKernel_bounds hπ hm hγ₀_pos z₁ (subset_closure hu)).2
        _ = D₀ * (rvRefMeasure π γ₀).real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hI₂_ge : (rvRefMeasure π γ₀).real S ≤
        ∫ y in S, veechKernel z₂.1 y ∂(rvRefMeasure π γ₀) := by
      calc (rvRefMeasure π γ₀).real S
          = ∫ _y in S, (1 : ℝ) ∂(rvRefMeasure π γ₀) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ y in S, veechKernel z₂.1 y ∂(rvRefMeasure π γ₀) := by
            refine integral_mono_ae (integrable_const _).integrableOn
              (integrable_veechKernel hπ hm hγ₀_pos z₂).integrableOn ?_
            filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)] with u hu
            exact (veechKernel_bounds hπ hm hγ₀_pos z₂ (subset_closure hu)).1
    have hI₁_nn : 0 ≤ ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀) := by
      refine setIntegral_nonneg_ae (measurableSet_rvSimplexCyl hπ hm _) ?_
      filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu _
      exact le_trans zero_le_one (veechKernel_bounds hπ hm hγ₀_pos z₁ (subset_closure hu)).1
    have hZ₂_inv : D₀⁻¹ ≤ (veechZ π γ₀ z₂)⁻¹ := by
      rw [inv_le_inv₀ hD₀_pos (lt_of_lt_of_le one_pos hZ₂.1)]
      exact hZ₂.2
    calc (veechZ π γ₀ z₁)⁻¹ * ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀)
        ≤ 1 * (D₀ * (rvRefMeasure π γ₀).real S) :=
          mul_le_mul (inv_le_one_of_one_le₀ hZ₁.1) hI₁_le hI₁_nn zero_le_one
      _ = D * (D₀⁻¹ * (rvRefMeasure π γ₀).real S) := by
          simp only [D]; field_simp [hD₀_pos.ne']
      _ ≤ D * ((veechZ π γ₀ z₂)⁻¹ * ∫ y in S, veechKernel z₂.1 y ∂(rvRefMeasure π γ₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ hD_pos.le
          exact mul_le_mul hZ₂_inv hI₂_ge measureReal_nonneg (inv_nonneg.mpr (by linarith [hZ₂.1]))
  have hlip : ∀ (l : List (FirstReturnWord π γ₀)) (z₁ z₂ : RvClosedSimplex 𝒜),
      |wordWeight (fun η ↦ rvDualMap hπ hm η.1) (rvDualWeight hπ hm γ₀) l z₁ -
        wordWeight (fun η ↦ rvDualMap hπ hm η.1) (rvDualWeight hπ hm γ₀) l z₂| ≤
        L * dist z₁ z₂ *
          wordWeight (fun η ↦ rvDualMap hπ hm η.1) (rvDualWeight hπ hm γ₀) l z₁ := by
    intro l z₁ z₂
    have hratio := hdist l z₂ z₁
    rw [wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos l z₁,
      wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos l z₂] at hratio ⊢
    set S := rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)
    set I₁ := ∫ y in S, veechKernel z₁.1 y ∂(rvRefMeasure π γ₀)
    set I₂ := ∫ y in S, veechKernel z₂.1 y ∂(rvRefMeasure π γ₀)
    set Z₁ := veechZ π γ₀ z₁
    set Z₂ := veechZ π γ₀ z₂
    have hZ₁_pos : 0 < Z₁ := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z₁).1
    have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z₂).1
    have hI₁_nn : 0 ≤ I₁ := by
      refine setIntegral_nonneg_ae (measurableSet_rvSimplexCyl hπ hm _) ?_
      filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu _
      exact le_trans zero_le_one (veechKernel_bounds hπ hm hγ₀_pos z₁ (subset_closure hu)).1
    have hI₂_nn : 0 ≤ I₂ := by
      refine setIntegral_nonneg_ae (measurableSet_rvSimplexCyl hπ hm _) ?_
      filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu _
      exact le_trans zero_le_one (veechKernel_bounds hπ hm hγ₀_pos z₂ (subset_closure hu)).1
    have hI_diff : |I₁ - I₂| ≤ L₀ * dist z₁ z₂ * I₁ :=
      abs_setIntegral_veechKernel_sub_le hπ hm hγ₀_pos z₁ z₂ S
    have hZ_diff : |Z₁ - Z₂| ≤ L₀ * dist z₁ z₂ * Z₁ := by
      have h := abs_setIntegral_veechKernel_sub_le hπ hm hγ₀_pos z₁ z₂ Set.univ
      simpa [Measure.restrict_univ, ← veechZ_def] using h
    have hsplit : Z₁⁻¹ * I₁ - Z₂⁻¹ * I₂ =
        Z₁⁻¹ * (I₁ - I₂) + (Z₂⁻¹ * I₂) * ((Z₂ - Z₁) / Z₁) := by
      field_simp [hZ₁_pos.ne', hZ₂_pos.ne']; ring
    rw [hsplit]
    have ht1 : |Z₁⁻¹ * (I₁ - I₂)| ≤ L₀ * dist z₁ z₂ * (Z₁⁻¹ * I₁) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hZ₁_pos)]
      calc Z₁⁻¹ * |I₁ - I₂| ≤ Z₁⁻¹ * (L₀ * dist z₁ z₂ * I₁) :=
            mul_le_mul_of_nonneg_left hI_diff (inv_nonneg.mpr hZ₁_pos.le)
        _ = L₀ * dist z₁ z₂ * (Z₁⁻¹ * I₁) := by ring
    have ht2 : |(Z₂⁻¹ * I₂) * ((Z₂ - Z₁) / Z₁)| ≤ D₀ ^ 2 * L₀ * dist z₁ z₂ * (Z₁⁻¹ * I₁) := by
      rw [abs_mul, abs_div, abs_sub_comm, abs_of_pos hZ₁_pos,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZ₂_pos.le) hI₂_nn)]
      have hfrac : |Z₁ - Z₂| / Z₁ ≤ L₀ * dist z₁ z₂ := by
        rw [div_le_iff₀ hZ₁_pos]; exact hZ_diff
      calc (Z₂⁻¹ * I₂) * (|Z₁ - Z₂| / Z₁)
          ≤ (D * (Z₁⁻¹ * I₁)) * (L₀ * dist z₁ z₂) :=
            mul_le_mul hratio hfrac (div_nonneg (abs_nonneg _) hZ₁_pos.le)
              (mul_nonneg hD_pos.le (mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) hI₁_nn))
        _ = D₀ ^ 2 * L₀ * dist z₁ z₂ * (Z₁⁻¹ * I₁) := by simp only [D]; ring
    calc |Z₁⁻¹ * (I₁ - I₂) + (Z₂⁻¹ * I₂) * ((Z₂ - Z₁) / Z₁)|
        ≤ |Z₁⁻¹ * (I₁ - I₂)| + |(Z₂⁻¹ * I₂) * ((Z₂ - Z₁) / Z₁)| := abs_add_le _ _
      _ ≤ L₀ * dist z₁ z₂ * (Z₁⁻¹ * I₁) + D₀ ^ 2 * L₀ * dist z₁ z₂ * (Z₁⁻¹ * I₁) :=
          add_le_add ht1 ht2
      _ = L * dist z₁ z₂ * (Z₁⁻¹ * I₁) := by simp only [L]; ring
  have hw_pos : ∀ η z, 0 < rvDualWeight hπ hm γ₀ η z :=
    fun η z ↦ rvDualWeight_pos hπ hm hγ₀_pos η z
  have hw_nn : ∀ η z, 0 ≤ rvDualWeight hπ hm γ₀ η z := fun η z ↦ (hw_pos η z).le
  have hw_sum : ∀ z, HasSum (fun η ↦ rvDualWeight hπ hm γ₀ η z) 1 :=
    fun z ↦ rvDualWeight_hasSum hπ hm hγ₀_pos hunb z
  obtain ⟨μ, hstat, hμ_dist, hμ_lip, -⟩ :=
    exists_stationary_projFamily hw_nn hw_sum (rvWordWedgeOpAdj_injective hπ hm hkg e he)
      hD_pos.le hL_nn hdist hlip
  refine ⟨μ, D, L, hD_pos, hL_nn, hstat, hμ_dist, hμ_lip, fun V hV z ↦ ?_⟩
  exact stationary_projFamily_null_of_stronglyIrreducible hw_pos hw_sum
    (rvWordWedgeOpAdj_injective hπ hm hkg e he)
    (stronglyIrreducible_rvWordWedgeOpAdj hπ hm hk1 hkg e he hunb hγ₀_loop)
    hD_pos hstat hμ_dist hμ_lip hV z

end DualSimplex

/-! ### 2. Forward Skew-Product Invariant Measure -/

section FwdSkewMeasure

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- The forward joint Veech measure `dν̂_f = (K(z, y) / Z(z)) d(ν^* ⊗ μ₀)` on
`RvClosedSimplex 𝒜 × (𝒜 → ℝ)`. -/
noncomputable def rvFwdJointMeasure (π : PermPair 𝒜) (γ₀ : List Bool)
    (ν : ProbabilityMeasure (RvClosedSimplex 𝒜)) :
    Measure (RvClosedSimplex 𝒜 × (𝒜 → ℝ)) :=
  ((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)).withDensity
    fun p ↦ ENNReal.ofReal (veechKernel p.1.1 p.2 / veechZ π γ₀ p.1)

lemma rvFwdJointMeasure_def (π : PermPair 𝒜) (γ₀ : List Bool)
    (ν : ProbabilityMeasure (RvClosedSimplex 𝒜)) :
    rvFwdJointMeasure π γ₀ ν =
      ((ν : Measure (RvClosedSimplex 𝒜)).prod (rvRefMeasure π γ₀)).withDensity
        fun p ↦ ENNReal.ofReal (veechKernel p.1.1 p.2 / veechZ π γ₀ p.1) := rfl

/-- The forward skew-product map `(z, y) ↦ (T^*_{η(y)} z, F y)` on
`RvClosedSimplex 𝒜 × (𝒜 → ℝ)`. -/
noncomputable def rvFwdSkewMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool)
    (p : RvClosedSimplex 𝒜 × (𝒜 → ℝ)) : RvClosedSimplex 𝒜 × (𝒜 → ℝ) :=
  (rvDualMap hπ hm (rvInducedWord π γ₀ p.2) p.1, rvInducedMap π γ₀ p.2)

@[simp]
lemma rvFwdSkewMap_fst {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) (p : RvClosedSimplex 𝒜 × (𝒜 → ℝ)) :
    (rvFwdSkewMap hπ hm γ₀ p).1 = rvDualMap hπ hm (rvInducedWord π γ₀ p.2) p.1 := rfl

@[simp]
lemma rvFwdSkewMap_snd {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) (p : RvClosedSimplex 𝒜 × (𝒜 → ℝ)) :
    (rvFwdSkewMap hπ hm γ₀ p).2 = rvInducedMap π γ₀ p.2 := rfl

lemma measurable_rvFwdSkewMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_ne : γ₀ ≠ []) :
    Measurable (rvFwdSkewMap hπ hm γ₀) := by
  refine Measurable.prodMk ?_ ((measurable_rvInducedMap hπ hm hγ₀_ne).comp measurable_snd)
  intro S hS
  have hsplit : (fun p : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦
        rvDualMap hπ hm (rvInducedWord π γ₀ p.2) p.1) ⁻¹' S =
      ⋃ w : List Bool,
        ((fun p : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦ rvDualMap hπ hm w p.1) ⁻¹' S) ∩
          (Prod.snd ⁻¹' (rvInducedWord π γ₀ ⁻¹' {w})) := by
    ext p; simp
  rw [hsplit]
  refine MeasurableSet.iUnion fun w ↦ ?_
  exact ((continuous_rvDualMap hπ hm w).measurable.comp measurable_fst hS).inter
    (measurable_snd (measurableSet_preimage_rvInducedWord hπ hm hγ₀_ne {w}))

private lemma measurable_veechDensity {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) :
    Measurable (fun p : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦
      ENNReal.ofReal (veechKernel p.1.1 p.2 / veechZ π γ₀ p.1)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_veechKernel.div ((continuous_veechZ hπ hm hγ₀_pos).measurable.comp measurable_fst))

lemma lintegral_rvFwdJointMeasure {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (ν : ProbabilityMeasure (RvClosedSimplex 𝒜))
    {f : RvClosedSimplex 𝒜 × (𝒜 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(rvFwdJointMeasure π γ₀ ν) =
      ∫⁻ z, ∫⁻ y, ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) * f (z, y)
        ∂(rvRefMeasure π γ₀) ∂(ν : Measure (RvClosedSimplex 𝒜)) := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  rw [rvFwdJointMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_veechDensity hπ hm hγ₀_pos) hf]
  exact lintegral_prod _ ((measurable_veechDensity hπ hm hγ₀_pos).mul hf).aemeasurable

lemma isProbabilityMeasure_rvFwdJointMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (ν : ProbabilityMeasure (RvClosedSimplex 𝒜)) :
    IsProbabilityMeasure (rvFwdJointMeasure π γ₀ ν) := by
  refine ⟨?_⟩
  have h1 : rvFwdJointMeasure π γ₀ ν Set.univ =
      ∫⁻ _p, (1 : ℝ≥0∞) ∂(rvFwdJointMeasure π γ₀ ν) := by simp
  rw [h1, lintegral_rvFwdJointMeasure hπ hm hγ₀_pos ν measurable_const]
  have hinner : ∀ z : RvClosedSimplex 𝒜,
      ∫⁻ y, ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) * 1 ∂(rvRefMeasure π γ₀) = 1 := by
    intro z
    have hZ_pos : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
    have hEq : (fun y ↦ ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) * 1) =
        fun y ↦ ENNReal.ofReal (veechZ π γ₀ z)⁻¹ * ENNReal.ofReal (veechKernel z.1 y) := by
      ext y
      rw [mul_one, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
    have hmeas_Kz : Measurable (fun y : 𝒜 → ℝ ↦ ENNReal.ofReal (veechKernel z.1 y)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_veechKernel.comp (measurable_const.prodMk measurable_id))
    rw [hEq, lintegral_const_mul _ hmeas_Kz]
    have hZ := lintegral_veechKernel_eq_ofReal_integral hπ hm hγ₀_pos z (S := Set.univ)
    simp only [Measure.restrict_univ, ← veechZ_def] at hZ
    rw [hZ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne',
      ENNReal.ofReal_one]
  simp_rw [hinner]
  simp

/-- **Invariance of the Forward Skew-Product Measure**: if `ν` is stationary for
`(rvDualMap, rvDualWeight)`, then `rvFwdSkewMap` preserves `rvFwdJointMeasure π γ₀ ν`. -/
theorem measurePreserving_rvFwdSkewMap {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {ν : ProbabilityMeasure (RvClosedSimplex 𝒜)}
    (hν_stat : (ν : Measure (RvClosedSimplex 𝒜)) =
      baseStepMeasure (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
        (rvDualWeight hπ hm γ₀) (ν : Measure (RvClosedSimplex 𝒜))) :
    MeasurePreserving (rvFwdSkewMap hπ hm γ₀)
      (rvFwdJointMeasure π γ₀ ν) (rvFwdJointMeasure π γ₀ ν) := by
  have _ : IsProbabilityMeasure (rvRefMeasure π γ₀) := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hS_meas := measurable_rvFwdSkewMap hπ hm hunb.1
  refine ⟨hS_meas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hS_meas hE]
  have hL : rvFwdJointMeasure π γ₀ ν (rvFwdSkewMap hπ hm γ₀ ⁻¹' E) =
      ∫⁻ p, (rvFwdSkewMap hπ hm γ₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
        ∂(rvFwdJointMeasure π γ₀ ν) := by
    rw [lintegral_indicator (hS_meas hE), setLIntegral_const, one_mul]
  have hR : rvFwdJointMeasure π γ₀ ν E =
      ∫⁻ p, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(rvFwdJointMeasure π γ₀ ν) := by
    rw [lintegral_indicator hE, setLIntegral_const, one_mul]
  rw [hL, hR,
    lintegral_rvFwdJointMeasure hπ hm hγ₀_pos ν (measurable_const.indicator (hS_meas hE)),
    lintegral_rvFwdJointMeasure hπ hm hγ₀_pos ν (measurable_const.indicator hE)]
  set g : RvClosedSimplex 𝒜 → ℝ≥0∞ := fun z ↦
    ∫⁻ u, ENNReal.ofReal (veechKernel z.1 u / veechZ π γ₀ z) *
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, u) ∂(rvRefMeasure π γ₀)
  have hg_meas : Measurable g :=
    ((measurable_veechDensity hπ hm hγ₀_pos).mul
      (measurable_const.indicator hE)).lintegral_prod_right'
  have hdisj := pairwise_disjoint_rvSimplexCyl_firstReturn hπ hm hunb.1
  have hmeas_cyl : ∀ η : FirstReturnWord π γ₀, MeasurableSet (rvSimplexCyl π (η.1 ++ γ₀)) :=
    fun η ↦ measurableSet_rvSimplexCyl hπ hm _
  have hres_full : (rvRefMeasure π γ₀).restrict
      (⋃ η : FirstReturnWord π γ₀, rvSimplexCyl π (η.1 ++ γ₀)) = rvRefMeasure π γ₀ :=
    Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (rvRefMeasure_firstReturnWord_iUnion_compl hπ hm hunb))
  have hinner : ∀ z : RvClosedSimplex 𝒜,
      ∫⁻ y, ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) *
        (rvFwdSkewMap hπ hm γ₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y)
        ∂(rvRefMeasure π γ₀) =
      ∑' η : FirstReturnWord π γ₀,
        ENNReal.ofReal (rvDualWeight hπ hm γ₀ η z) * g (rvDualMap hπ hm η.1 z) := by
    intro z
    have hZ_pos : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
    rw [← hres_full, lintegral_iUnion hmeas_cyl hdisj]
    refine tsum_congr fun η ↦ ?_
    have hZη_pos : 0 < veechZ π γ₀ (rvDualMap hπ hm η.1 z) :=
      lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos _).1
    have ht_pos : 0 < ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1) :=
      lt_of_lt_of_le one_pos (one_le_ietTotalLength_transpose_mulVec hπ hm η.1 z)
    have hmap := map_withDensity_rvJac_rvRefMeasure hπ hm η.2.2.1
      (rvSimplexCyl_flatten_map_subset hπ hm [η] |> fun h ↦ by simpa using h)
    have hmeas_y1 : Measurable (fun y : 𝒜 → ℝ ↦
        ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_veechKernel.comp
          ((measurable_const (a := z)).prodMk measurable_id)).div_const _)
    have hmeas_y2 : Measurable (fun y : 𝒜 → ℝ ↦
        (rvFwdSkewMap hπ hm γ₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y)) :=
      (measurable_const.indicator (hS_meas hE)).comp
        ((measurable_const (a := z)).prodMk measurable_id)
    have hmeas_y : Measurable (fun y : 𝒜 → ℝ ↦
        ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) *
          (rvFwdSkewMap hπ hm γ₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y)) :=
      hmeas_y1.mul hmeas_y2
    have hmeas_jac : Measurable (fun y : 𝒜 → ℝ ↦ ENNReal.ofReal (rvJac π η.1 y)) :=
      ENNReal.measurable_ofReal.comp (measurable_rvJac π η.1)
    have hmeas_yT : Measurable (fun u : 𝒜 → ℝ ↦
        ENNReal.ofReal (veechKernel z.1 (rvProjAction (rvPathMatReal η.1 π) u) / veechZ π γ₀ z) *
          (rvFwdSkewMap hπ hm γ₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (z, rvProjAction (rvPathMatReal η.1 π) u)) :=
      hmeas_y.comp (measurable_rvProjAction _)
    rw [← hmap, lintegral_map hmeas_y (measurable_rvProjAction _),
      lintegral_withDensity_eq_lintegral_mul _ hmeas_jac hmeas_yT]
    simp only [Pi.mul_apply]
    have hae : (fun u ↦ ENNReal.ofReal (rvJac π η.1 u) *
        (ENNReal.ofReal (veechKernel z.1 (rvProjAction (rvPathMatReal η.1 π) u) / veechZ π γ₀ z) *
          (rvFwdSkewMap hπ hm γ₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (z, rvProjAction (rvPathMatReal η.1 π) u))) =ᵐ[rvRefMeasure π γ₀]
        fun u ↦ ENNReal.ofReal (rvDualWeight hπ hm γ₀ η z) *
          (ENNReal.ofReal (veechKernel (rvDualMap hπ hm η.1 z).1 u /
              veechZ π γ₀ (rvDualMap hπ hm η.1 z)) *
            E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rvDualMap hπ hm η.1 z, u)) := by
      filter_upwards [ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀] with u hu
      obtain ⟨hF, hW⟩ := rvInducedMap_projAction hπ hm hunb.1 η.2 hu
      have hskew : rvFwdSkewMap hπ hm γ₀ (z, rvProjAction (rvPathMatReal η.1 π) u) =
          (rvDualMap hπ hm η.1 z, u) := by
        simp only [rvFwdSkewMap, hW, hF]
      have hind : (rvFwdSkewMap hπ hm γ₀ ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (z, rvProjAction (rvPathMatReal η.1 π) u) =
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rvDualMap hπ hm η.1 z, u) := by
        rw [← hskew]; rfl
      rw [hind, ← mul_assoc, ← mul_assoc]
      congr 1
      have hjac_nn : 0 ≤ rvJac π η.1 u := rvJac_nonneg η.1 hu.1.1
      have hw_nn : 0 ≤ rvDualWeight hπ hm γ₀ η z := (rvDualWeight_pos hπ hm hγ₀_pos η z).le
      rw [← ENNReal.ofReal_mul hjac_nn, ← ENNReal.ofReal_mul hw_nn]
      congr 1
      have hk := veechKernel_projAction_mul_rvJac hπ hm η.1 z hu.1
      rw [rvDualWeight_def]
      have ht_pow_ne : (ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜 ≠ 0 :=
        pow_ne_zero _ ht_pos.ne'
      calc rvJac π η.1 u * (veechKernel z.1 (rvProjAction (rvPathMatReal η.1 π) u) / veechZ π γ₀ z)
          = (veechKernel z.1 (rvProjAction (rvPathMatReal η.1 π) u) * rvJac π η.1 u) /
              veechZ π γ₀ z := by ring
        _ = (((ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜)⁻¹ *
              veechKernel (rvDualMap hπ hm η.1 z).1 u) / veechZ π γ₀ z := by rw [hk]
        _ = veechZ π γ₀ (rvDualMap hπ hm η.1 z) /
              (veechZ π γ₀ z * (ietTotalLength ((rvPathMatReal η.1 π)ᵀ *ᵥ z.1)) ^ Fintype.card 𝒜) *
            (veechKernel (rvDualMap hπ hm η.1 z).1 u /
              veechZ π γ₀ (rvDualMap hπ hm η.1 z)) := by
            field_simp [hZ_pos.ne', hZη_pos.ne', ht_pow_ne]
    have hmeas_g1 : Measurable (fun u : 𝒜 → ℝ ↦
        ENNReal.ofReal (veechKernel (rvDualMap hπ hm η.1 z).1 u /
          veechZ π γ₀ (rvDualMap hπ hm η.1 z))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_veechKernel.comp
          ((measurable_const (a := rvDualMap hπ hm η.1 z)).prodMk measurable_id)).div_const _)
    have hmeas_g2 : Measurable (fun u : 𝒜 → ℝ ↦
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rvDualMap hπ hm η.1 z, u)) :=
      (measurable_const.indicator hE).comp
        ((measurable_const (a := rvDualMap hπ hm η.1 z)).prodMk measurable_id)
    have hmeas_g : Measurable (fun u : 𝒜 → ℝ ↦
        ENNReal.ofReal (veechKernel (rvDualMap hπ hm η.1 z).1 u /
            veechZ π γ₀ (rvDualMap hπ hm η.1 z)) *
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rvDualMap hπ hm η.1 z, u)) :=
      hmeas_g1.mul hmeas_g2
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hmeas_g]
  simp_rw [hinner]
  have hmeas_term : ∀ η : FirstReturnWord π γ₀, Measurable (fun z : RvClosedSimplex 𝒜 ↦
      ENNReal.ofReal (rvDualWeight hπ hm γ₀ η z) * g (rvDualMap hπ hm η.1 z)) := fun η ↦
    (ENNReal.measurable_ofReal.comp
      (continuous_rvDualWeight hπ hm hγ₀_pos η).measurable).mul
      (hg_meas.comp (continuous_rvDualMap hπ hm η.1).measurable)
  rw [lintegral_tsum fun η ↦ (hmeas_term η).aemeasurable]
  let T : FirstReturnWord π γ₀ → RvClosedSimplex 𝒜 → RvClosedSimplex 𝒜 :=
    fun η ↦ rvDualMap hπ hm η.1
  let w : FirstReturnWord π γ₀ → RvClosedSimplex 𝒜 → ℝ := rvDualWeight hπ hm γ₀
  have hT : ∀ η, Continuous (T η) := fun η ↦ continuous_rvDualMap hπ hm η.1
  have hw_cont : ∀ η, Continuous (w η) := fun η ↦ continuous_rvDualWeight hπ hm hγ₀_pos η
  change ∑' η : FirstReturnWord π γ₀,
      ∫⁻ z, ENNReal.ofReal (w η z) * g (T η z) ∂(ν : Measure (RvClosedSimplex 𝒜)) =
    ∫⁻ z, g z ∂(ν : Measure (RvClosedSimplex 𝒜))
  conv_rhs => rw [hν_stat]
  exact (lintegral_baseStepMeasure (T := T) (w := w) hT hw_cont
    (ν : Measure (RvClosedSimplex 𝒜)) hg_meas).symm

lemma rvFwdJointMeasure_map_snd_bounds {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (ν : ProbabilityMeasure (RvClosedSimplex 𝒜)) :
    ENNReal.ofReal (rvDistConst π γ₀)⁻¹ • rvRefMeasure π γ₀ ≤
      (rvFwdJointMeasure π γ₀ ν).map Prod.snd ∧
    (rvFwdJointMeasure π γ₀ ν).map Prod.snd ≤
      ENNReal.ofReal (rvDistConst π γ₀) • rvRefMeasure π γ₀ := by
  have hD_pos : 0 < rvDistConst π γ₀ := rvDistConst_pos hπ hm γ₀
  constructor <;> refine Measure.le_iff.mpr fun S hS ↦ ?_
  · rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_snd hS]
    have hL : rvFwdJointMeasure π γ₀ ν (Prod.snd ⁻¹' S) =
        ∫⁻ p, (Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(rvFwdJointMeasure π γ₀ ν) := by
      rw [lintegral_indicator (measurable_snd hS), setLIntegral_const, one_mul]
    rw [hL, lintegral_rvFwdJointMeasure hπ hm hγ₀_pos ν
      (measurable_const.indicator (measurable_snd hS))]
    have hinner : ∀ z : RvClosedSimplex 𝒜,
        ENNReal.ofReal (rvDistConst π γ₀)⁻¹ * rvRefMeasure π γ₀ S ≤
          ∫⁻ y, ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) *
            (Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y) ∂(rvRefMeasure π γ₀) := by
      intro z
      have hZ := veechZ_bounds hπ hm hγ₀_pos z
      have hZ_pos : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos hZ.1
      have hEq : (fun y ↦ ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) *
            (Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y)) =
          S.indicator (fun y ↦ ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z)) := by
        ext y
        by_cases hy : y ∈ S <;> simp [hy]
      rw [hEq, lintegral_indicator hS]
      calc ENNReal.ofReal (rvDistConst π γ₀)⁻¹ * rvRefMeasure π γ₀ S
          = ∫⁻ _y in S, ENNReal.ofReal (rvDistConst π γ₀)⁻¹ ∂(rvRefMeasure π γ₀) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in S, ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) ∂(rvRefMeasure π γ₀) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)]
              with y hy
            refine ENNReal.ofReal_le_ofReal ?_
            have hK := (veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hy)).1
            calc (rvDistConst π γ₀)⁻¹ = 1 / rvDistConst π γ₀ := (one_div _).symm
              _ ≤ veechKernel z.1 y / rvDistConst π γ₀ :=
                  div_le_div_of_nonneg_right hK hD_pos.le
              _ ≤ veechKernel z.1 y / veechZ π γ₀ z :=
                  div_le_div_of_nonneg_left (le_trans zero_le_one hK) hZ_pos hZ.2
    calc ENNReal.ofReal (rvDistConst π γ₀)⁻¹ * rvRefMeasure π γ₀ S
        = ∫⁻ _z, ENNReal.ofReal (rvDistConst π γ₀)⁻¹ * rvRefMeasure π γ₀ S
            ∂(ν : Measure (RvClosedSimplex 𝒜)) := by simp
      _ ≤ _ := lintegral_mono hinner
  · rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_snd hS]
    have hL : rvFwdJointMeasure π γ₀ ν (Prod.snd ⁻¹' S) =
        ∫⁻ p, (Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(rvFwdJointMeasure π γ₀ ν) := by
      rw [lintegral_indicator (measurable_snd hS), setLIntegral_const, one_mul]
    rw [hL, lintegral_rvFwdJointMeasure hπ hm hγ₀_pos ν
      (measurable_const.indicator (measurable_snd hS))]
    have hinner : ∀ z : RvClosedSimplex 𝒜,
        ∫⁻ y, ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) *
          (Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y) ∂(rvRefMeasure π γ₀) ≤
          ENNReal.ofReal (rvDistConst π γ₀) * rvRefMeasure π γ₀ S := by
      intro z
      have hZ := veechZ_bounds hπ hm hγ₀_pos z
      have hZ_pos : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos hZ.1
      have hEq : (fun y ↦ ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) *
            (Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, y)) =
          S.indicator (fun y ↦ ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z)) := by
        ext y
        by_cases hy : y ∈ S <;> simp [hy]
      rw [hEq, lintegral_indicator hS]
      calc ∫⁻ y in S, ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) ∂(rvRefMeasure π γ₀)
          ≤ ∫⁻ _y in S, ENNReal.ofReal (rvDistConst π γ₀) ∂(rvRefMeasure π γ₀) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae (ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀)]
              with y hy
            refine ENNReal.ofReal_le_ofReal ?_
            have hK := veechKernel_bounds hπ hm hγ₀_pos z (subset_closure hy)
            calc veechKernel z.1 y / veechZ π γ₀ z
                ≤ veechKernel z.1 y / 1 :=
                  div_le_div_of_nonneg_left (le_trans zero_le_one hK.1) one_pos hZ.1
              _ = veechKernel z.1 y := div_one _
              _ ≤ rvDistConst π γ₀ := hK.2
        _ = ENNReal.ofReal (rvDistConst π γ₀) * rvRefMeasure π γ₀ S := by rw [setLIntegral_const]
    calc _ ≤ ∫⁻ _z, ENNReal.ofReal (rvDistConst π γ₀) * rvRefMeasure π γ₀ S
            ∂(ν : Measure (RvClosedSimplex 𝒜)) := lintegral_mono hinner
      _ = ENNReal.ofReal (rvDistConst π γ₀) * rvRefMeasure π γ₀ S := by simp

lemma rvFwdJointMeasure_cyl_lintegral {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (ν : ProbabilityMeasure (RvClosedSimplex 𝒜))
    (l : List (FirstReturnWord π γ₀)) {f : RvClosedSimplex 𝒜 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in Set.univ ×ˢ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀), f p.1
        ∂(rvFwdJointMeasure π γ₀ ν) =
      ∫⁻ z, f z * ENNReal.ofReal
        (wordWeight (fun η : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η.1)
          (rvDualWeight hπ hm γ₀) l z) ∂(ν : Measure (RvClosedSimplex 𝒜)) := by
  have hS : MeasurableSet (Set.univ ×ˢ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀) :
      Set (RvClosedSimplex 𝒜 × (𝒜 → ℝ))) :=
    MeasurableSet.univ.prod (measurableSet_rvSimplexCyl hπ hm _)
  have hmeas_ind : Measurable (fun p : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦
      (Set.univ ×ˢ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)).indicator
        (fun q : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦ f q.1) p) :=
    (hf.comp measurable_fst).indicator hS
  rw [← lintegral_indicator hS,
    lintegral_rvFwdJointMeasure hπ hm hγ₀_pos ν hmeas_ind]
  refine lintegral_congr fun z ↦ ?_
  have hZ_pos : 0 < veechZ π γ₀ z := lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1
  have hEq : (fun y ↦ ENNReal.ofReal (veechKernel z.1 y / veechZ π γ₀ z) *
        (Set.univ ×ˢ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)).indicator
          (fun p : RvClosedSimplex 𝒜 × (𝒜 → ℝ) ↦ f p.1) (z, y)) =
      (rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)).indicator
        (fun y ↦ (f z * ENNReal.ofReal (veechZ π γ₀ z)⁻¹) *
          ENNReal.ofReal (veechKernel z.1 y)) := by
    ext y
    by_cases hy : y ∈ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀)
    · simp only [Set.mem_prod, Set.mem_univ, true_and, hy, Set.indicator_of_mem, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
      ring
    · simp only [Set.mem_prod, Set.mem_univ, true_and, hy, not_false_eq_true,
        Set.indicator_of_notMem, mul_zero]
  have hmeas_Kz : Measurable (fun y : 𝒜 → ℝ ↦ ENNReal.ofReal (veechKernel z.1 y)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_veechKernel.comp (measurable_const.prodMk measurable_id))
  rw [hEq, lintegral_indicator (measurableSet_rvSimplexCyl hπ hm _),
    lintegral_const_mul _ hmeas_Kz,
    lintegral_veechKernel_eq_ofReal_integral hπ hm hγ₀_pos z,
    wordWeight_rvDualWeight_eq_integral hπ hm hγ₀_pos l z,
    ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), mul_assoc]

/-- Exact one-step conditional expectation identity along finite first-return cylinders for the
forward joint measure `rvFwdJointMeasure π γ₀ ν`. -/
theorem rvFwdJointMeasure_cond_step {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (ν : ProbabilityMeasure (RvClosedSimplex 𝒜))
    (l : List (FirstReturnWord π γ₀))
    {G : RvClosedSimplex 𝒜 → FirstReturnWord π γ₀ → ℝ≥0∞}
    (hG : ∀ η : FirstReturnWord π γ₀, Measurable fun z ↦ G z η) :
    ∑' η : FirstReturnWord π γ₀,
      ∫⁻ p in Set.univ ×ˢ rvSimplexCyl π ((l.map Subtype.val).flatten ++ η.1 ++ γ₀), G p.1 η
        ∂(rvFwdJointMeasure π γ₀ ν) =
    ∫⁻ p in Set.univ ×ˢ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀),
      (∑' η : FirstReturnWord π γ₀,
        ENNReal.ofReal (rvDualWeight hπ hm γ₀ η
          (wordMap (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1) l p.1)) * G p.1 η)
      ∂(rvFwdJointMeasure π γ₀ ν) := by
  have hL : ∀ η : FirstReturnWord π γ₀,
      ∫⁻ p in Set.univ ×ˢ rvSimplexCyl π ((l.map Subtype.val).flatten ++ η.1 ++ γ₀), G p.1 η
        ∂(rvFwdJointMeasure π γ₀ ν) =
      ∫⁻ z, G z η * ENNReal.ofReal
        (wordWeight (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1)
          (rvDualWeight hπ hm γ₀) (l ++ [η]) z) ∂(ν : Measure (RvClosedSimplex 𝒜)) := by
    intro η
    have hfl : ((l ++ [η]).map Subtype.val).flatten = (l.map Subtype.val).flatten ++ η.1 := by
      simp [List.map_append, List.flatten_append]
    rw [← hfl]
    exact rvFwdJointMeasure_cyl_lintegral hπ hm hγ₀_pos ν (l ++ [η]) (hG η)
  have hR_meas : Measurable (fun z : RvClosedSimplex 𝒜 ↦
      ∑' η : FirstReturnWord π γ₀,
        ENNReal.ofReal (rvDualWeight hπ hm γ₀ η
          (wordMap (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1) l z)) * G z η) := by
    refine Measurable.tsum fun η ↦ ?_
    have hw_meas : Measurable (fun z : RvClosedSimplex 𝒜 ↦
        wordMap (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1) l z) := by
      rw [funext (wordMap_rvDualMap hπ hm l)]
      exact (continuous_rvDualMap hπ hm _).measurable
    exact (ENNReal.measurable_ofReal.comp
      ((continuous_rvDualWeight hπ hm hγ₀_pos η).measurable.comp hw_meas)).mul (hG η)
  have hterm_meas : ∀ η : FirstReturnWord π γ₀, Measurable (fun z : RvClosedSimplex 𝒜 ↦
      G z η * ENNReal.ofReal
        (wordWeight (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1)
          (rvDualWeight hπ hm γ₀) (l ++ [η]) z)) := by
    intro η
    have hcont : Continuous (wordWeight
        (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1)
        (rvDualWeight hπ hm γ₀) (l ++ [η])) := by
      have h := wordWeight_rvDualWeight_eq hπ hm hγ₀_pos (l ++ [η])
      rw [funext h]
      have hZ := continuous_veechZ hπ hm hγ₀_pos
      have hT := continuous_rvDualMap hπ hm ((l ++ [η]).map Subtype.val).flatten
      have htot : Continuous (fun z : RvClosedSimplex 𝒜 ↦
          (ietTotalLength ((rvPathMatReal ((l ++ [η]).map Subtype.val).flatten π)ᵀ *ᵥ z.1)) ^
            Fintype.card 𝒜) :=
        ((continuous_ietTotalLength.comp
          ((continuous_mulVec_real _).comp continuous_subtype_val)).pow _)
      exact (hZ.comp hT).div (hZ.mul htot) fun z ↦
        (mul_pos (lt_of_lt_of_le one_pos (veechZ_bounds hπ hm hγ₀_pos z).1)
          (pow_pos (lt_of_lt_of_le one_pos
            (one_le_ietTotalLength_transpose_mulVec hπ hm _ z)) _)).ne'
    exact (hG η).mul (ENNReal.measurable_ofReal.comp hcont.measurable)
  simp_rw [hL]
  rw [rvFwdJointMeasure_cyl_lintegral hπ hm hγ₀_pos ν l hR_meas,
    ← lintegral_tsum fun η ↦ (hterm_meas η).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun η ↦ ?_
  have hmul : wordWeight (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1)
        (rvDualWeight hπ hm γ₀) (l ++ [η]) z =
      wordWeight (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1)
        (rvDualWeight hπ hm γ₀) l z *
      rvDualWeight hπ hm γ₀ η
        (wordMap (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1) l z) := by
    rw [wordWeight_append, wordWeight_cons, wordWeight_nil, mul_one]
  have hnn : 0 ≤ wordWeight (fun η' : FirstReturnWord π γ₀ ↦ rvDualMap hπ hm η'.1)
      (rvDualWeight hπ hm γ₀) l z :=
    wordWeight_nonneg (fun η' z' ↦ (rvDualWeight_pos hπ hm hγ₀_pos η' z').le) l z
  rw [hmul, ENNReal.ofReal_mul hnn]
  ring

end FwdSkewMeasure

end Dynamics
