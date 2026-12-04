module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Concrete Real Projective Space and Compact-Metric Regularity Lifting

This module defines the concrete real projective space `Proj1 E` and compact-metric measure
regularity lifting utilities used across the Furstenberg–Guivarc'h–Raugi stationary-measure
and Oseledets-simplicity development:

- **Concrete projective space (`Proj1 E`)**: real projective space modeled as rank-one orthogonal
  projections `InnerProductSpace.rankOne ℝ u u` (`‖u‖ = 1`) in `E →L[ℝ] E`, giving a compact
  metric Borel space without quotient boilerplate.
- **Projective actions (`projAct`, `projActOpt`)**: algebraic projective action of injective
  operators (`projAct`) and partial projective action of arbitrary operators (`projActOpt`),
  continuous off `ker L`, together with closed projective subspaces `fvProjSub` and the
  rank-one image criterion `range_eq_of_map_projActOpt_eq_dirac`.
- **Measure regularity lifting**: lifting integral distortion and total-variation Lipschitz
  bounds from bounded continuous functions to all Borel sets on a compact metric space via
  `thickenedIndicator` and inner regularity. -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace

namespace Dynamics

/-! ### 1. Concrete Real Projective Space `Proj1 E` -/

section ProjectiveSpace

/-- Concrete model of the real projective space `ℙ(E)` as the set of rank-one orthogonal
projections `x ↦ ⟪u, x⟫_ℝ • u` (`‖u‖ = 1`) in `E →L[ℝ] E`. -/
abbrev Proj1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  { P : E →L[ℝ] E // ∃ u : E, ‖u‖ = 1 ∧ P = rankOne ℝ u u }

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable instance : MeasurableSpace (Proj1 E) := borel (Proj1 E)

instance : BorelSpace (Proj1 E) := ⟨rfl⟩

/-- The rank-one orthogonal projection onto the line spanned by a nonzero vector `u`. -/
noncomputable def fvProjVec (u : E) (hu : u ≠ 0) : Proj1 E :=
  ⟨rankOne ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u),
    ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hu, rfl⟩⟩

lemma fvProjVec_val (u : E) (hu : u ≠ 0) :
    (fvProjVec u hu).1 = (‖u‖ ^ 2)⁻¹ • rankOne ℝ u u := by
  ext x
  simp only [fvProjVec, rankOne_apply, smul_apply, inner_smul_left, RCLike.conj_to_real,
    smul_smul]
  ring_nf

lemma projOfVec_unit (u : E) (hu : ‖u‖ = 1) :
    (fvProjVec u (fun h ↦ by simp [h] at hu)).1 = rankOne ℝ u u := by
  simp [fvProjVec, hu]

lemma projOfVec_smul {c : ℝ} (hc : c ≠ 0) {u : E} (hu : u ≠ 0) :
    fvProjVec (c • u) (smul_ne_zero hc hu) = fvProjVec u hu := by
  apply Subtype.ext
  rw [fvProjVec_val, fvProjVec_val]
  ext x
  simp only [rankOne_apply, smul_apply, inner_smul_left, RCLike.conj_to_real,
    norm_smul, Real.norm_eq_abs, smul_smul]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hsq : |c| ^ 2 = c ^ 2 := sq_abs c
  rw [mul_pow, hsq, mul_inv]
  field_simp

lemma fvProjVec_eq_iff {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    fvProjVec u hu = fvProjVec v hv ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro h
    have hval : (fvProjVec u hu).1 u = (fvProjVec v hv).1 u := congrArg (fun P ↦ P.1 u) h
    rw [fvProjVec_val, fvProjVec_val] at hval
    simp only [rankOne_apply, smul_apply, real_inner_self_eq_norm_sq, smul_smul] at hval
    have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [inv_mul_cancel₀ hnu, one_smul] at hval
    refine ⟨(‖v‖ ^ 2)⁻¹ * ⟪v, u⟫_ℝ, ?_, hval⟩
    intro hc0
    rw [hc0, zero_smul] at hval
    exact hu hval
  · rintro ⟨c, hc, rfl⟩
    exact projOfVec_smul hc hv

@[simp]
lemma proj1_norm_val (P : Proj1 E) : ‖P.1‖ = 1 := by
  rcases P.2 with ⟨u, hu, hP⟩
  rw [hP, norm_rankOne, hu, mul_one]

@[simp]
lemma proj1_idem (P : Proj1 E) : P.1 ∘L P.1 = P.1 := by
  rcases P.2 with ⟨u, hu, hP⟩
  rw [hP, rankOne_comp_rankOne, real_inner_self_eq_norm_sq, hu, one_pow, one_smul]

lemma proj1_val_ne_zero (P : Proj1 E) : P.1 ≠ 0 := by
  intro h
  have h1 := proj1_norm_val P
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

lemma proj1_eq_projOfVec {P : Proj1 E} {u : E} (hu : ‖u‖ = 1) (hP : P.1 = rankOne ℝ u u) :
    P = fvProjVec u (fun h ↦ by simp [h] at hu) :=
  Subtype.ext (hP.trans (projOfVec_unit u hu).symm)

instance [Nontrivial E] : Nonempty (Proj1 E) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  exact ⟨fvProjVec u hu⟩

lemma continuous_rankOne_self : Continuous (fun u : E ↦ rankOne ℝ u u) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let M : ℝ := 2 * ‖u‖ + 2
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun v hv ↦ ?_⟩
  have hv1 : dist v u < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : dist v u < ε / M := lt_of_lt_of_le hv (min_le_right _ _)
  rw [dist_eq_norm] at hv1 hv2 ⊢
  have hsplit : rankOne ℝ v v - rankOne ℝ u u =
      rankOne ℝ (v - u) v + rankOne ℝ u (v - u) := by
    ext x
    simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left, smul_sub, sub_smul]
    abel
  have hnv : ‖v‖ ≤ ‖u‖ + 1 := by
    have h := norm_sub_norm_le v u
    linarith
  calc ‖rankOne ℝ v v - rankOne ℝ u u‖
      = ‖rankOne ℝ (v - u) v + rankOne ℝ u (v - u)‖ := by rw [hsplit]
    _ ≤ ‖rankOne ℝ (v - u) v‖ + ‖rankOne ℝ u (v - u)‖ := norm_add_le _ _
    _ = ‖v - u‖ * ‖v‖ + ‖u‖ * ‖v - u‖ := by rw [norm_rankOne, norm_rankOne]
    _ = ‖v - u‖ * (‖v‖ + ‖u‖) := by ring
    _ ≤ ‖v - u‖ * M := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        dsimp only [M]
        linarith
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hv2 hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

instance [FiniteDimensional ℝ E] : CompactSpace (Proj1 E) := by
  have hcomp : IsCompact { P : E →L[ℝ] E | ∃ u : E, ‖u‖ = 1 ∧ P = rankOne ℝ u u } := by
    have heq : { P : E →L[ℝ] E | ∃ u : E, ‖u‖ = 1 ∧ P = rankOne ℝ u u } =
        (fun u : E ↦ rankOne ℝ u u) '' Metric.sphere (0 : E) 1 := by
      ext P
      simp [eq_comm]
    rw [heq]
    exact (isCompact_sphere (0 : E) 1).image continuous_rankOne_self
  exact isCompact_iff_compactSpace.mp hcomp

lemma comp_rankOne_comp_adjoint [CompleteSpace E] (M : E →L[ℝ] E) (u : E) :
    M ∘L rankOne ℝ u u ∘L M.adjoint = rankOne ℝ (M u) (M u) := by
  ext x
  simp [comp_apply, rankOne_apply, adjoint_inner_right]

private lemma norm_comp_proj1_comp_adjoint [CompleteSpace E] (M : E →L[ℝ] E) (u : E) :
    ‖M ∘L rankOne ℝ u u ∘L M.adjoint‖ = ‖M u‖ ^ 2 := by
  rw [comp_rankOne_comp_adjoint, norm_rankOne, sq]

lemma comp_proj1_eq_zero_iff (M : E →L[ℝ] E) {u : E} (hu : ‖u‖ = 1) :
    M ∘L rankOne ℝ u u = 0 ↔ M u = 0 := by
  rw [comp_rankOne, rankOne_eq_zero]
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  simp [hu0]

lemma comp_proj1_comp_adjoint_eq_zero_iff [CompleteSpace E] (M : E →L[ℝ] E) (P : Proj1 E) :
    M ∘L P.1 ∘L M.adjoint = 0 ↔ M ∘L P.1 = 0 := by
  rcases P.2 with ⟨u, hu, hP⟩
  rw [hP, comp_rankOne_comp_adjoint, rankOne_eq_zero, comp_proj1_eq_zero_iff M hu]
  simp

private lemma proj1_norm_comp_proj1 {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖rankOne ℝ u u ∘L rankOne ℝ v v‖ = |⟪u, v⟫_ℝ| := by
  rw [rankOne_comp_rankOne, norm_smul, Real.norm_eq_abs, norm_rankOne, hu, hv, mul_one, mul_one]

/-- Projective action of an injective continuous linear operator `M : E →L[ℝ] E` on `Proj1 E`. -/
noncomputable def projAct [CompleteSpace E] (M : E →L[ℝ] E) (hM : Function.Injective M)
    (P : Proj1 E) : Proj1 E :=
  ⟨‖M ∘L P.1 ∘L M.adjoint‖⁻¹ • (M ∘L P.1 ∘L M.adjoint), by
    rcases P.2 with ⟨u, hu, hP⟩
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hMu0 : M u ≠ 0 := fun h ↦ hu0 (hM (h.trans (map_zero M).symm))
    refine ⟨‖M u‖⁻¹ • M u, norm_smul_inv_norm hMu0, ?_⟩
    rw [hP, norm_comp_proj1_comp_adjoint M u, comp_rankOne_comp_adjoint]
    exact (fvProjVec_val (M u) hMu0).symm⟩

lemma projAct_val [CompleteSpace E] (M : E →L[ℝ] E) (hM : Function.Injective M) (P : Proj1 E) :
    (projAct M hM P).1 = ‖M ∘L P.1 ∘L M.adjoint‖⁻¹ • (M ∘L P.1 ∘L M.adjoint) := rfl

lemma projAct_projOfVec [CompleteSpace E] (M : E →L[ℝ] E) (hM : Function.Injective M)
    {u : E} (hu : u ≠ 0) :
    projAct M hM (fvProjVec u hu) =
      fvProjVec (M u) (fun h ↦ hu (hM (h.trans (map_zero M).symm))) := by
  have hMu : M u ≠ 0 := fun h ↦ hu (hM (h.trans (map_zero M).symm))
  have hc : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hu)
  have hMnu : M (‖u‖⁻¹ • u) ≠ 0 := by
    rw [map_smul]; exact smul_ne_zero hc hMu
  apply Subtype.ext
  rw [projAct_val]
  change ‖M ∘L rankOne ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) ∘L M.adjoint‖⁻¹ •
      (M ∘L rankOne ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) ∘L M.adjoint) =
    (fvProjVec (M u) hMu).1
  rw [norm_comp_proj1_comp_adjoint M (‖u‖⁻¹ • u), comp_rankOne_comp_adjoint,
    ← fvProjVec_val (M (‖u‖⁻¹ • u)) hMnu]
  have hsmul : fvProjVec (M (‖u‖⁻¹ • u)) hMnu = fvProjVec (‖u‖⁻¹ • M u) (smul_ne_zero hc hMu) := by
    apply Subtype.ext
    rw [fvProjVec_val, fvProjVec_val, map_smul]
  rw [hsmul, projOfVec_smul hc hMu]

lemma projAct_id [CompleteSpace E]
    (hid : Function.Injective (ContinuousLinearMap.id ℝ E)) :
    projAct (ContinuousLinearMap.id ℝ E) hid = id := by
  funext P
  apply Subtype.ext
  rw [projAct_val]
  have hP : ContinuousLinearMap.id ℝ E ∘L P.1 ∘L (ContinuousLinearMap.id ℝ E).adjoint = P.1 := by
    rw [adjoint_id, comp_id, id_comp]
  rw [hP, proj1_norm_val, inv_one, one_smul]
  rfl

lemma projAct_comp [CompleteSpace E] (M N : E →L[ℝ] E)
    (hM : Function.Injective M) (hN : Function.Injective N) (P : Proj1 E) :
    projAct (M ∘L N) (hM.comp hN) P = projAct M hM (projAct N hN P) := by
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hPeq : P = fvProjVec u hu0 := proj1_eq_projOfVec hu hP
  rw [hPeq, projAct_projOfVec (M ∘L N) (hM.comp hN) hu0,
    projAct_projOfVec N hN hu0, projAct_projOfVec M hM]
  rfl

lemma projAct_smul [CompleteSpace E] {c : ℝ} (hc : c ≠ 0) (M : E →L[ℝ] E)
    (hM : Function.Injective M) (hcM : Function.Injective (c • M)) :
    projAct (c • M) hcM = projAct M hM := by
  funext P
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hPeq : P = fvProjVec u hu0 := proj1_eq_projOfVec hu hP
  rw [hPeq, projAct_projOfVec (c • M) hcM hu0, projAct_projOfVec M hM hu0]
  have hMu : M u ≠ 0 := fun h ↦ hu0 (hM (h.trans (map_zero M).symm))
  exact projOfVec_smul hc hMu

lemma continuous_projAct [CompleteSpace E] (M : E →L[ℝ] E) (hM : Function.Injective M) :
    Continuous (projAct M hM) := by
  refine Continuous.subtype_mk ?_ _
  have hcomp : Continuous (fun P : Proj1 E ↦ M ∘L P.1 ∘L M.adjoint) := by
    have h1 : Continuous (fun P : Proj1 E ↦ P.1 ∘L M.adjoint) :=
      ((compL ℝ E E E).flip M.adjoint).continuous.comp continuous_subtype_val
    exact (compL ℝ E E E M).continuous.comp h1
  refine Continuous.smul (Continuous.inv₀ hcomp.norm fun P ↦ ?_) hcomp
  rw [ne_eq, norm_eq_zero, comp_proj1_comp_adjoint_eq_zero_iff]
  rcases P.2 with ⟨u, hu, hP⟩
  rw [hP, comp_proj1_eq_zero_iff M hu]
  intro hMu
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  exact hu0 (hM (hMu.trans (map_zero M).symm))

/-- Partial projective action of an arbitrary continuous linear operator `L : E →L[ℝ] E`,
acting as `projAct` when `L ∘L P.1 ≠ 0` and returning `P` on `ker L`. -/
noncomputable def projActOpt [CompleteSpace E] (L : E →L[ℝ] E) (P : Proj1 E) : Proj1 E := by
  classical
  exact if h : L ∘L P.1 = 0 then P else
    ⟨‖L ∘L P.1 ∘L L.adjoint‖⁻¹ • (L ∘L P.1 ∘L L.adjoint), by
      rcases P.2 with ⟨u, hu, hP⟩
      have hLu : L u ≠ 0 := by
        intro h0
        exact h (by rw [hP, comp_proj1_eq_zero_iff L hu]; exact h0)
      refine ⟨‖L u‖⁻¹ • L u, norm_smul_inv_norm hLu, ?_⟩
      rw [hP, norm_comp_proj1_comp_adjoint L u, comp_rankOne_comp_adjoint]
      exact (fvProjVec_val (L u) hLu).symm⟩

lemma projActOpt_val_of_ne_zero [CompleteSpace E] {L : E →L[ℝ] E} {P : Proj1 E}
    (h : L ∘L P.1 ≠ 0) :
    (projActOpt L P).1 = ‖L ∘L P.1 ∘L L.adjoint‖⁻¹ • (L ∘L P.1 ∘L L.adjoint) := by
  classical
  simp [projActOpt, h]

lemma projActOpt_eq_projAct [CompleteSpace E] (M : E →L[ℝ] E) (hM : Function.Injective M) :
    projActOpt M = projAct M hM := by
  funext P
  apply Subtype.ext
  have hne : M ∘L P.1 ≠ 0 := by
    rcases P.2 with ⟨u, hu, hP⟩
    rw [hP, ne_eq, comp_proj1_eq_zero_iff M hu]
    intro h0
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    exact hu0 (hM (h0.trans (map_zero M).symm))
  rw [projActOpt_val_of_ne_zero hne, projAct_val]

lemma projActOpt_projOfVec [CompleteSpace E] {L : E →L[ℝ] E} {u : E} (hu : u ≠ 0)
    (hLu : L u ≠ 0) :
    projActOpt L (fvProjVec u hu) = fvProjVec (L u) hLu := by
  have hnu : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu
  have hc : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hu)
  have hLnu : L (‖u‖⁻¹ • u) ≠ 0 := by
    rw [map_smul]; exact smul_ne_zero hc hLu
  have hne : L ∘L (fvProjVec u hu).1 ≠ 0 := by
    change L ∘L rankOne ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) ≠ 0
    rwa [ne_eq, comp_proj1_eq_zero_iff L hnu]
  apply Subtype.ext
  rw [projActOpt_val_of_ne_zero hne]
  change ‖L ∘L rankOne ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) ∘L L.adjoint‖⁻¹ •
      (L ∘L rankOne ℝ (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) ∘L L.adjoint) =
    (fvProjVec (L u) hLu).1
  rw [norm_comp_proj1_comp_adjoint L (‖u‖⁻¹ • u), comp_rankOne_comp_adjoint,
    ← fvProjVec_val _ hLnu]
  have hsmul : fvProjVec (L (‖u‖⁻¹ • u)) hLnu = fvProjVec (‖u‖⁻¹ • L u) (smul_ne_zero hc hLu) := by
    apply Subtype.ext
    rw [fvProjVec_val, fvProjVec_val, map_smul]
  rw [hsmul, projOfVec_smul hc hLu]

lemma tendsto_projAct_of_tendsto [CompleteSpace E] {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℝ] E} (hA_inj : ∀ i, Function.Injective (A i))
    {L : E →L[ℝ] E} (hAL : Tendsto A l (𝓝 L)) {P : Proj1 E} (hLP : L ∘L P.1 ≠ 0) :
    Tendsto (fun i ↦ projAct (A i) (hA_inj i) P) l (𝓝 (projActOpt L P)) := by
  rw [tendsto_subtype_rng, projActOpt_val_of_ne_zero hLP]
  have hAdj : Tendsto (fun i ↦ (A i).adjoint) l (𝓝 L.adjoint) :=
    ((ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] E)).continuous
      |>.continuousAt.tendsto).comp hAL
  have h1 : Tendsto (fun i ↦ P.1 ∘L (A i).adjoint) l (𝓝 (P.1 ∘L L.adjoint)) :=
    ((compL ℝ E E E P.1).continuous).continuousAt.tendsto.comp hAdj
  have h2 : Tendsto (fun i ↦ A i ∘L P.1 ∘L (A i).adjoint) l (𝓝 (L ∘L P.1 ∘L L.adjoint)) :=
    ((compL ℝ E E E).continuous₂).continuousAt.tendsto.comp (hAL.prodMk_nhds h1)
  have hne : ‖L ∘L P.1 ∘L L.adjoint‖ ≠ 0 := by
    rwa [ne_eq, norm_eq_zero, comp_proj1_comp_adjoint_eq_zero_iff]
  exact (h2.norm.inv₀ hne).smul h2

/-- The projective subspace `ℙ(V) ⊆ Proj1 E` corresponding to a linear subspace `V ≤ E`. -/
def fvProjSub (V : Submodule ℝ E) : Set (Proj1 E) :=
  { P : Proj1 E | ∀ x : E, P.1 x ∈ V }

lemma mem_projSubspace_iff (V : Submodule ℝ E) (P : Proj1 E) :
    P ∈ fvProjSub V ↔ ∀ x : E, P.1 x ∈ V := Iff.rfl

lemma fvProjVec_mem_sub_iff (V : Submodule ℝ E) {u : E} (hu : u ≠ 0) :
    fvProjVec u hu ∈ fvProjSub V ↔ u ∈ V := by
  rw [mem_projSubspace_iff]
  constructor
  · intro h
    have huV := h u
    rw [fvProjVec_val] at huV
    simp only [rankOne_apply, smul_apply, real_inner_self_eq_norm_sq, smul_smul] at huV
    have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rwa [inv_mul_cancel₀ hnu, one_smul] at huV
  · intro huV x
    rw [fvProjVec_val]
    simp only [rankOne_apply, smul_apply]
    exact V.smul_mem _ (V.smul_mem _ huV)

lemma isClosed_fvProjSub [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    IsClosed (fvProjSub V) := by
  have heq : fvProjSub V = ⋂ x : E, (fun P : Proj1 E ↦ P.1 x) ⁻¹' (V : Set E) := by
    ext P; simp [fvProjSub]
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  have hV : IsClosed (V : Set E) := Submodule.isClosed_of_finiteDimensional V
  exact hV.preimage ((ContinuousLinearMap.apply ℝ E x).continuous.comp continuous_subtype_val)

lemma measurableSet_projSubspace [FiniteDimensional ℝ E] (V : Submodule ℝ E) :
    MeasurableSet (fvProjSub V) :=
  (isClosed_fvProjSub V).measurableSet

lemma projSubspace_mono {V W : Submodule ℝ E} (h : V ≤ W) :
    fvProjSub V ⊆ fvProjSub W :=
  fun _ hP x ↦ h (hP x)

@[simp]
lemma fvProjSub_bot : fvProjSub (⊥ : Submodule ℝ E) = ∅ := by
  ext P
  simp only [mem_projSubspace_iff, Submodule.mem_bot, Set.mem_empty_iff_false, iff_false]
  intro h
  exact proj1_val_ne_zero P (ContinuousLinearMap.ext h)

@[simp]
lemma fvProjSub_top : fvProjSub (⊤ : Submodule ℝ E) = Set.univ := by
  ext P
  simp [fvProjSub]

lemma fvProjSub_inf (V W : Submodule ℝ E) :
    fvProjSub (V ⊓ W) = fvProjSub V ∩ fvProjSub W := by
  ext P
  simp [fvProjSub, forall_and]

lemma preimage_projAct_projSubspace [CompleteSpace E] (M : E →L[ℝ] E)
    (hM : Function.Injective M) (V : Submodule ℝ E) :
    projAct M hM ⁻¹' fvProjSub V = fvProjSub (V.comap M.toLinearMap) := by
  ext P
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hPeq : P = fvProjVec u hu0 := proj1_eq_projOfVec hu hP
  rw [hPeq, Set.mem_preimage, projAct_projOfVec M hM hu0,
    fvProjVec_mem_sub_iff, fvProjVec_mem_sub_iff]
  rfl

lemma not_mem_projSubspace_ker_iff (L : E →L[ℝ] E) (P : Proj1 E) :
    P ∉ fvProjSub (LinearMap.ker L.toLinearMap) ↔ L ∘L P.1 ≠ 0 := by
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hPeq : P = fvProjVec u hu0 := proj1_eq_projOfVec hu hP
  rw [hPeq, fvProjVec_mem_sub_iff, ← hPeq, hP, ne_eq, comp_proj1_eq_zero_iff L hu]
  rfl

lemma projActOpt_mem_projSubspace_range [CompleteSpace E] {L : E →L[ℝ] E} {P : Proj1 E}
    (hLP : L ∘L P.1 ≠ 0) :
    projActOpt L P ∈ fvProjSub (LinearMap.range L.toLinearMap) := by
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hLu : L u ≠ 0 := fun h0 ↦ hLP (by rw [hP, comp_proj1_eq_zero_iff L hu]; exact h0)
  have hPeq : P = fvProjVec u hu0 := proj1_eq_projOfVec hu hP
  rw [hPeq, projActOpt_projOfVec hu0 hLu, fvProjVec_mem_sub_iff]
  exact ⟨u, rfl⟩

lemma measurable_projActOpt [FiniteDimensional ℝ E] (L : E →L[ℝ] E) :
    Measurable (projActOpt L) := by
  classical
  let U : Set (Proj1 E) := { P : Proj1 E | L ∘L P.1 ≠ 0 }
  have hU_open : IsOpen U := by
    have hker := isClosed_fvProjSub (LinearMap.ker L.toLinearMap)
    convert hker.isOpen_compl using 1
    ext P
    exact (not_mem_projSubspace_ker_iff L P).symm
  have hcont_on : ContinuousOn (projActOpt L) U := by
    intro P hP
    have hcomp : Continuous (fun Q : Proj1 E ↦ L ∘L Q.1 ∘L L.adjoint) :=
      (compL ℝ E E E L).continuous.comp
        (((compL ℝ E E E).flip L.adjoint).continuous.comp continuous_subtype_val)
    have hne : ‖L ∘L P.1 ∘L L.adjoint‖ ≠ 0 := by
      rwa [ne_eq, norm_eq_zero, comp_proj1_comp_adjoint_eq_zero_iff]
    have hca : ContinuousAt (fun Q : Proj1 E ↦ ‖L ∘L Q.1 ∘L L.adjoint‖⁻¹ •
        (L ∘L Q.1 ∘L L.adjoint)) P :=
      (hcomp.norm.continuousAt.inv₀ hne).smul hcomp.continuousAt
    rw [ContinuousWithinAt, tendsto_subtype_rng]
    have hev : ∀ᶠ Q in 𝓝[U] P,
        (projActOpt L Q).1 = ‖L ∘L Q.1 ∘L L.adjoint‖⁻¹ • (L ∘L Q.1 ∘L L.adjoint) := by
      filter_upwards [self_mem_nhdsWithin] with Q hQ
      exact projActOpt_val_of_ne_zero hQ
    rw [projActOpt_val_of_ne_zero hP]
    exact (hca.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
  refine measurable_of_isOpen fun W hW ↦ ?_
  have hsplit : projActOpt L ⁻¹' W = (projActOpt L ⁻¹' W ∩ U) ∪ (W ∩ Uᶜ) := by
    ext P
    by_cases hP : P ∈ U
    · simp [hP]
    · have h0 : L ∘L P.1 = 0 := not_not.mp hP
      have hid : projActOpt L P = P := by simp [projActOpt, h0]
      simp [hP, hid]
  rw [hsplit]
  have hopen_inter : IsOpen (projActOpt L ⁻¹' W ∩ U) := by
    rw [Set.inter_comm]
    exact hcont_on.isOpen_inter_preimage hU_open hW
  exact hopen_inter.measurableSet.union (hW.measurableSet.inter hU_open.measurableSet.compl)

/-- If a nonzero operator `L` pushes forward a measure `μ` (that assigns zero mass to every
proper projective subspace) to a Dirac mass `δ_{P₀}`, then `range L = range P₀` (in particular,
`L` has rank one). -/
lemma range_eq_of_map_projActOpt_eq_dirac [FiniteDimensional ℝ E]
    {μ : ProbabilityMeasure (Proj1 E)}
    (hμ_null : ∀ V : Submodule ℝ E, V ≠ ⊤ → (μ : Measure (Proj1 E)) (fvProjSub V) = 0)
    {L : E →L[ℝ] E} (hL : L ≠ 0) {P₀ : Proj1 E}
    (hmap : (μ : Measure (Proj1 E)).map (projActOpt L) = Measure.dirac P₀) :
    LinearMap.range L.toLinearMap = LinearMap.range P₀.1.toLinearMap := by
  let U₀ : Submodule ℝ E := LinearMap.range P₀.1.toLinearMap
  have hker_ne : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro htop
    apply hL
    ext x
    have hx : x ∈ LinearMap.ker L.toLinearMap := by rw [htop]; trivial
    exact hx
  have hker0 : (μ : Measure (Proj1 E)) (fvProjSub (LinearMap.ker L.toLinearMap)) = 0 :=
    hμ_null _ hker_ne
  have hpre1 : (μ : Measure (Proj1 E)) (projActOpt L ⁻¹' ({P₀} : Set (Proj1 E))) = 1 := by
    have h1 := congrArg (fun m : Measure (Proj1 E) ↦ m ({P₀} : Set (Proj1 E))) hmap
    rw [Measure.map_apply (measurable_projActOpt L) (measurableSet_singleton P₀),
      Measure.dirac_apply' P₀ (measurableSet_singleton P₀)] at h1
    simpa using h1
  have hsub : projActOpt L ⁻¹' ({P₀} : Set (Proj1 E)) \
      fvProjSub (LinearMap.ker L.toLinearMap) ⊆
      fvProjSub (U₀.comap L.toLinearMap) := by
    rintro P ⟨hPP₀, hPker⟩
    have hLP : L ∘L P.1 ≠ 0 := (not_mem_projSubspace_ker_iff L P).mp hPker
    rcases P.2 with ⟨u, hu, hP⟩
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hLu : L u ≠ 0 := fun h0 ↦ hLP (by rw [hP, comp_proj1_eq_zero_iff L hu]; exact h0)
    have hPeq : P = fvProjVec u hu0 := proj1_eq_projOfVec hu hP
    have hact : fvProjVec (L u) hLu = P₀ := by
      have hmem : projActOpt L P = P₀ := hPP₀
      rwa [hPeq, projActOpt_projOfVec hu0 hLu] at hmem
    have hLu_mem : L u ∈ U₀ := by
      have hP₀_mem : P₀ ∈ fvProjSub U₀ := fun x ↦ ⟨x, rfl⟩
      rw [← hact, fvProjVec_mem_sub_iff] at hP₀_mem
      exact hP₀_mem
    rw [hPeq, fvProjVec_mem_sub_iff]
    exact hLu_mem
  have hpos : (μ : Measure (Proj1 E)) (fvProjSub (U₀.comap L.toLinearMap)) ≠ 0 := by
    have hdiff : (μ : Measure (Proj1 E))
        (projActOpt L ⁻¹' ({P₀} : Set (Proj1 E)) \
          fvProjSub (LinearMap.ker L.toLinearMap)) = 1 := by
      rw [measure_sdiff_null hker0, hpre1]
    intro h0
    have hle := measure_mono (μ := (μ : Measure (Proj1 E))) hsub
    rw [hdiff, h0] at hle
    exact one_ne_zero (le_antisymm hle bot_le)
  have hcomap_top : U₀.comap L.toLinearMap = ⊤ := by
    by_contra hne
    exact hpos (hμ_null _ hne)
  have hle : LinearMap.range L.toLinearMap ≤ U₀ := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ U₀.comap L.toLinearMap := by rw [hcomap_top]; trivial
    exact hx
  have hU₀_dim : Module.finrank ℝ (LinearMap.range P₀.1.toLinearMap) = 1 := by
    rcases P₀.2 with ⟨u₀, hu₀, hP₀⟩
    have hu₀0 : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀
    have hU₀_eq : LinearMap.range P₀.1.toLinearMap = Submodule.span ℝ {u₀} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change P₀.1 x ∈ Submodule.span ℝ {u₀}
        rw [hP₀, rankOne_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨u₀, ?_⟩
        change P₀.1 u₀ = u₀
        rw [hP₀, rankOne_apply, real_inner_self_eq_norm_sq, hu₀, one_pow, one_smul]
    rw [hU₀_eq, finrank_span_singleton hu₀0]
  have hL_pos : 0 < Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
    rw [Module.finrank_pos_iff]
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton, Submodule.subsingleton_iff_eq_bot,
      LinearMap.range_eq_bot] at hnt
    exact hL (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun hnt x)
  have hmono : Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range P₀.1.toLinearMap) := Submodule.finrank_mono hle
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

end ProjectiveSpace

/-! ### 2. Measure Regularity Lifting on Compact Metric Spaces -/

section RegularityLift

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

/-- A uniform multiplicative bound `∫ f ∂μ ≤ D * ∫ f ∂ν` over nonnegative bounded continuous
functions lifts to every measurable set `A` on a compact metric space. -/
lemma measure_real_le_mul_of_forall_integral_le {μ ν : ProbabilityMeasure Ω} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ f : Ω →ᵇ ℝ, (∀ z, 0 ≤ f z) →
      ∫ z, f z ∂(μ : Measure Ω) ≤ D * ∫ z, f z ∂(ν : Measure Ω))
    {A : Set Ω} (hA : MeasurableSet A) :
    (μ : Measure Ω).real A ≤ D * (ν : Measure Ω).real A := by
  have hclosed : ∀ F : Set Ω, IsClosed F →
      (μ : Measure Ω).real F ≤ D * (ν : Measure Ω).real F := by
    intro F hF
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hμ_lim := tendsto_integral_thickenedIndicator_of_isClosed
      (μ : Measure Ω) hF hδ_pos hδ_lim
    have hν_lim := (tendsto_integral_thickenedIndicator_of_isClosed
      (ν : Measure Ω) hF hδ_pos hδ_lim).const_mul D
    refine le_of_tendsto_of_tendsto hμ_lim hν_lim (Eventually.of_forall fun n ↦ ?_)
    let fn : Ω →ᵇ ℝ :=
      ⟨⟨fun z ↦ (thickenedIndicator (hδ_pos n) F z : ℝ),
        NNReal.continuous_coe.comp (thickenedIndicator (hδ_pos n) F).continuous⟩,
        1, fun x y ↦ by
          rw [Real.dist_eq, abs_le]
          have hx0 : (0 : ℝ) ≤ thickenedIndicator (hδ_pos n) F x := NNReal.coe_nonneg _
          have hy0 : (0 : ℝ) ≤ thickenedIndicator (hδ_pos n) F y := NNReal.coe_nonneg _
          have hx1 : (thickenedIndicator (hδ_pos n) F x : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one (hδ_pos n) F x
          have hy1 : (thickenedIndicator (hδ_pos n) F y : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one (hδ_pos n) F y
          constructor <;> linarith⟩
    exact h fn fun z ↦ NNReal.coe_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hμA : (μ : Measure Ω).real A ≤ ε
  · linarith [mul_nonneg hD (measureReal_nonneg (μ := (ν : Measure Ω)) (s := A))]
  · push Not at hμA
    have hr_lt : ENNReal.ofReal ((μ : Measure Ω).real A - ε) < (μ : Measure Ω) A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure Ω) A)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hε hμA)).mpr (by linarith)
    obtain ⟨K, hKA, hKcomp, hrK⟩ :=
      (Measure.InnerRegular.innerRegular (μ := (μ : Measure Ω))) hA _ hr_lt
    have hK_le : (μ : Measure Ω).real A - ε ≤ (μ : Measure Ω).real K := by
      have h1 := ENNReal.toReal_mono (measure_ne_top (μ : Measure Ω) K) hrK.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    have hK_bound : (μ : Measure Ω).real K ≤ D * (ν : Measure Ω).real K :=
      hclosed K hKcomp.isClosed
    have hν_mono : (ν : Measure Ω).real K ≤ (ν : Measure Ω).real A :=
      measureReal_mono hKA
    linarith [mul_le_mul_of_nonneg_left hν_mono hD]

/-- A uniform integral difference bound `|∫ f ∂μ - ∫ f ∂ν| ≤ C` over continuous functions
`0 ≤ f ≤ 1` lifts to every measurable set `A` on a compact metric space. -/
lemma abs_measure_real_sub_le_of_forall_integral_sub_le {μ ν : ProbabilityMeasure Ω} {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ f : Ω →ᵇ ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      |∫ z, f z ∂(μ : Measure Ω) - ∫ z, f z ∂(ν : Measure Ω)| ≤ C)
    {A : Set Ω} (hA : MeasurableSet A) :
    |(μ : Measure Ω).real A - (ν : Measure Ω).real A| ≤ C := by
  have hclosed : ∀ F : Set Ω, IsClosed F →
      |(μ : Measure Ω).real F - (ν : Measure Ω).real F| ≤ C := by
    intro F hF
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hμ_lim := tendsto_integral_thickenedIndicator_of_isClosed
      (μ : Measure Ω) hF hδ_pos hδ_lim
    have hν_lim := tendsto_integral_thickenedIndicator_of_isClosed
      (ν : Measure Ω) hF hδ_pos hδ_lim
    refine le_of_tendsto (hμ_lim.sub hν_lim).abs (Eventually.of_forall fun n ↦ ?_)
    let fn : Ω →ᵇ ℝ :=
      ⟨⟨fun z ↦ (thickenedIndicator (hδ_pos n) F z : ℝ),
        NNReal.continuous_coe.comp (thickenedIndicator (hδ_pos n) F).continuous⟩,
        1, fun x y ↦ by
          rw [Real.dist_eq, abs_le]
          have hx0 : (0 : ℝ) ≤ thickenedIndicator (hδ_pos n) F x := NNReal.coe_nonneg _
          have hy0 : (0 : ℝ) ≤ thickenedIndicator (hδ_pos n) F y := NNReal.coe_nonneg _
          have hx1 : (thickenedIndicator (hδ_pos n) F x : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one (hδ_pos n) F x
          have hy1 : (thickenedIndicator (hδ_pos n) F y : ℝ) ≤ 1 := by
            exact_mod_cast thickenedIndicator_le_one (hδ_pos n) F y
          constructor <;> linarith⟩
    refine h fn fun z ↦ ⟨NNReal.coe_nonneg _, ?_⟩
    exact_mod_cast thickenedIndicator_le_one (hδ_pos n) F z
  have hone : ∀ (μ₁ μ₂ : ProbabilityMeasure Ω),
      (∀ F : Set Ω, IsClosed F → (μ₁ : Measure Ω).real F - (μ₂ : Measure Ω).real F ≤ C) →
      (μ₁ : Measure Ω).real A - (μ₂ : Measure Ω).real A ≤ C := by
    intro μ₁ μ₂ hF_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hsmall : (μ₁ : Measure Ω).real A ≤ ε
    · linarith [measureReal_nonneg (μ := (μ₂ : Measure Ω)) (s := A)]
    · push Not at hsmall
      have hr_lt : ENNReal.ofReal ((μ₁ : Measure Ω).real A - ε) < (μ₁ : Measure Ω) A := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (μ₁ : Measure Ω) A)]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hε hsmall)).mpr (by linarith)
      obtain ⟨K, hKA, hKcomp, hrK⟩ :=
        (Measure.InnerRegular.innerRegular (μ := (μ₁ : Measure Ω))) hA _ hr_lt
      have hK_le : (μ₁ : Measure Ω).real A - ε ≤ (μ₁ : Measure Ω).real K := by
        have h1 := ENNReal.toReal_mono (measure_ne_top (μ₁ : Measure Ω) K) hrK.le
        rwa [ENNReal.toReal_ofReal (by linarith)] at h1
      have hK_sub := hF_le K hKcomp.isClosed
      have h2_mono : (μ₂ : Measure Ω).real K ≤ (μ₂ : Measure Ω).real A := measureReal_mono hKA
      linarith
  rw [abs_le]
  constructor
  · have h := hone ν μ fun F hF ↦ by
      have hab := abs_le.mp (hclosed F hF)
      linarith
    linarith
  · exact hone μ ν fun F hF ↦ (abs_le.mp (hclosed F hF)).2

end RegularityLift

end Dynamics
