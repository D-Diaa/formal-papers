module

public import PaperLib.Analysis.MetricGraph.SchrodingerStability
public import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.MeasureTheory.Integral.Circle.ContinuousMap

/-!
# Analytic Resolvent Perturbation and Spectral Cluster Projections on Metric Graphs

Building on `PaperLib.Analysis.MetricGraph.SchrodingerStability`, this module establishes the
real-analytic operator calculus for the shifted variational Schrödinger resolvent
`R_c(q) = (L_{D,α,q} + c)⁻¹` as a function of the edge potential `q ∈ L^2(Γ)`, together with
its first-order Fréchet derivative in quadratic-form pairing and real-analytic Dunford--Riesz
orthogonal projections onto isolated finite-multiplicity eigenvalue clusters.

## Main declarations

* `MetricGraph.FormDomain.mulToL2`, `MetricGraph.FormDomain.mulToL2Bilin`: continuous bilinear
  pointwise product `(u, w) ↦ u · w ∈ G.GraphL2` on `G.FormDomain D`.
* `MetricGraph.shiftedFormOp`, `MetricGraph.potentialFormOpCLM`,
  `MetricGraph.shiftedSolutionMap`, `MetricGraph.shiftedResolvent`: Riesz form operator,
  solution map, and unconditionally defined shifted resolvent `R_c(q) : G.GraphL2 →L[ℝ] G.GraphL2`.
* `MetricGraph.analyticAt_shiftedResolvent`, `MetricGraph.hasStrictFDerivAt_shiftedResolvent`,
  `MetricGraph.inner_shiftedResolventDeriv_apply`: real-analyticity of `q ↦ R_c(q)` and exact
  variational derivative pairing `⟪D R_c(q₀)[h] f, g⟫_ℝ = -⟪h, (S_c f) · (S_c g)⟫_ℝ`.
* `MetricGraph.mem_spectrum_complexify_shiftedResolvent_iff`: characterization of nonzero
  complexified spectral points of `R_c(q)` in terms of `(G.schrodingerEigval D α q n + c)⁻¹`.
* `MetricGraph.exists_analyticOnNhd_clusterProjection`: real-analytic self-adjoint idempotent
  spectral projection `P(q)` onto any isolated multiplicity-`r` eigenvalue cluster `[a, a + r)`.
* `MetricGraph.exists_segmentGraph_shiftedResolvent_witness`: concrete resolvent analyticity and
  first-variation witness on `segmentGraph L hL`.
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology InnerProductSpace
open scoped ENNReal InnerProductSpace

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomain'
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) :=
  Submodule.normedAddCommGroup (G.formDomainSubmodule D)

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomain'
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) :=
  Submodule.innerProductSpace (G.formDomainSubmodule D)

section MulToL2

variable {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {D : Set V}

/-- Pointwise product `(u · w) ∈ G.GraphL2` of two form-domain elements `u, w : G.FormDomain D`,
defined via their edgewise continuous representatives. -/
noncomputable def FormDomain.mulToL2 (u w : G.FormDomain D) : G.GraphL2 :=
  G.graphL2OfContinuousOn (fun e ↦ (FormDomain.continuousOn_edgeRep u e).mul
    (FormDomain.continuousOn_edgeRep w e))

lemma FormDomain.mulToL2_def (u w : G.FormDomain D) :
    FormDomain.mulToL2 u w = G.graphL2OfContinuousOn (fun e ↦
      (FormDomain.continuousOn_edgeRep u e).mul (FormDomain.continuousOn_edgeRep w e)) := by
  rfl

/-- Almost-everywhere evaluation of `FormDomain.mulToL2 u w` on each bounded edge. -/
theorem FormDomain.mulToL2_ae_eq (u w : G.FormDomain D) (e : BEdge) :
    (FormDomain.mulToL2 u w e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      fun x ↦ FormDomain.edgeRep u e x * FormDomain.edgeRep w e x :=
  G.graphL2OfContinuousOn_ae_eq _ e

@[simp, grind =]
theorem FormDomain.mulToL2_self (u : G.FormDomain D) :
    FormDomain.mulToL2 u u = FormDomain.sqToL2 u := by
  ext e
  filter_upwards [FormDomain.mulToL2_ae_eq u u e, FormDomain.sqToL2_ae_eq u e] with x h1 h2
  rw [h1, h2, sq]

theorem FormDomain.mulToL2_symm (u w : G.FormDomain D) :
    FormDomain.mulToL2 u w = FormDomain.mulToL2 w u := by
  ext e
  filter_upwards [FormDomain.mulToL2_ae_eq u w e, FormDomain.mulToL2_ae_eq w u e] with x h1 h2
  rw [h1, h2, mul_comm]

theorem FormDomain.mulToL2_smul_left (c : ℝ) (u w : G.FormDomain D) :
    FormDomain.mulToL2 (c • u) w = c • FormDomain.mulToL2 u w := by
  ext e
  filter_upwards [FormDomain.mulToL2_ae_eq (c • u) w e,
    Lp.coeFn_smul c (FormDomain.mulToL2 u w e),
    FormDomain.mulToL2_ae_eq u w e] with x h1 hsmul h2
  change FormDomain.mulToL2 (c • u) w e x = (c • FormDomain.mulToL2 u w e) x
  rw [h1, hsmul, Pi.smul_apply, smul_eq_mul, h2, FormDomain.edgeRep_smul, mul_assoc]

theorem FormDomain.mulToL2_add_left (u₁ u₂ w : G.FormDomain D) :
    FormDomain.mulToL2 (u₁ + u₂) w = FormDomain.mulToL2 u₁ w + FormDomain.mulToL2 u₂ w := by
  ext e
  filter_upwards [FormDomain.mulToL2_ae_eq (u₁ + u₂) w e,
    Lp.coeFn_add (FormDomain.mulToL2 u₁ w e) (FormDomain.mulToL2 u₂ w e),
    FormDomain.mulToL2_ae_eq u₁ w e, FormDomain.mulToL2_ae_eq u₂ w e] with x h1 hadd h2 h3
  change FormDomain.mulToL2 (u₁ + u₂) w e x =
    (FormDomain.mulToL2 u₁ w e + FormDomain.mulToL2 u₂ w e) x
  rw [h1, hadd, Pi.add_apply, h2, h3, FormDomain.edgeRep_add, add_mul]

end MulToL2

section ResolventAnalyticity

variable {V BEdge : Type*} [Fintype BEdge]

/-- Pairing `q ∈ G.GraphL2` with `FormDomain.mulToL2 u w` recovers the edgewise potential
integral `∑_e ∫ q_e u_e w_e`. -/
theorem FormDomain.inner_mulToL2_eq_sum {G : MetricGraph V BEdge Empty} {D : Set V}
    (q : G.GraphL2) (u w : G.FormDomain D) :
    ⟪q, FormDomain.mulToL2 u w⟫_ℝ =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x := by
  rw [G.inner_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ integral_congr_ae ?_
  filter_upwards [FormDomain.mulToL2_ae_eq u w e] with x hx
  rw [hx, mul_assoc]

/-- Norm bound for `FormDomain.mulToL2 u w` in terms of `G.FormDomain D` norms. -/
theorem FormDomain.norm_mulToL2_le {G : MetricGraph V BEdge Empty} {D : Set V}
    (u w : G.FormDomain D) :
    ‖FormDomain.mulToL2 u w‖ ≤
      Real.sqrt G.totalLen * (G.maxInvEdgeLen + 1) * ‖u‖ * ‖w‖ := by
  have hsu := FormDomain.supNorm_le_mul_norm u
  have hsw := FormDomain.supNorm_le_mul_norm w
  have hsq : Real.sqrt (G.maxInvEdgeLen + 1) * Real.sqrt (G.maxInvEdgeLen + 1) =
      G.maxInvEdgeLen + 1 :=
    Real.mul_self_sqrt (by linarith [G.maxInvEdgeLen_nonneg])
  have hsup : FormDomain.supNorm u * FormDomain.supNorm w ≤
      (G.maxInvEdgeLen + 1) * (‖u‖ * ‖w‖) :=
    (mul_le_mul hsu hsw (FormDomain.supNorm_nonneg w)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).trans_eq
      (by linear_combination (‖u‖ * ‖w‖) * hsq)
  have h1 : ‖FormDomain.mulToL2 u w‖ ≤
      Real.sqrt G.totalLen * (FormDomain.supNorm u * FormDomain.supNorm w) := by
    rw [FormDomain.mulToL2_def]
    refine G.norm_graphL2OfContinuousOn_le _
      (mul_nonneg (FormDomain.supNorm_nonneg u) (FormDomain.supNorm_nonneg w)) fun e x hx ↦ ?_
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (FormDomain.abs_edgeRep_le_supNorm u e hx)
      (FormDomain.abs_edgeRep_le_supNorm w e hx) (abs_nonneg _) (FormDomain.supNorm_nonneg u)
  exact (h1.trans (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Continuous bilinear map `(u, w) ↦ FormDomain.mulToL2 u w` from `G.FormDomain D` to `G.GraphL2`.
-/
noncomputable def FormDomain.mulToL2Bilin (G : MetricGraph V BEdge Empty) (D : Set V) :
    G.FormDomain D →L[ℝ] G.FormDomain D →L[ℝ] G.GraphL2 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (FormDomain.mulToL2 (G := G) (D := D))
      FormDomain.mulToL2_add_left
      FormDomain.mulToL2_smul_left
      (fun u w₁ w₂ ↦ by
        rw [FormDomain.mulToL2_symm u, FormDomain.mulToL2_add_left,
          FormDomain.mulToL2_symm w₁, FormDomain.mulToL2_symm w₂])
      (fun c u w ↦ by
        rw [FormDomain.mulToL2_symm u, FormDomain.mulToL2_smul_left, FormDomain.mulToL2_symm w]))
    (Real.sqrt G.totalLen * (G.maxInvEdgeLen + 1))
    FormDomain.norm_mulToL2_le

@[simp, grind =]
lemma FormDomain.mulToL2Bilin_apply {G : MetricGraph V BEdge Empty} {D : Set V}
    (u w : G.FormDomain D) :
    FormDomain.mulToL2Bilin G D u w = FormDomain.mulToL2 u w := by
  rfl

/-- Difference of two Schrödinger forms as the $L^2$ inner product with `FormDomain.mulToL2 u w`. -/
theorem schrodingerForm_sub_eq_inner_mulToL2 [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q₁ q₂ : G.GraphL2) (u w : G.FormDomain D) :
    G.schrodingerForm D α q₁ u w - G.schrodingerForm D α q₂ u w =
      ⟪q₁ - q₂, FormDomain.mulToL2 u w⟫_ℝ := by
  rw [G.schrodingerForm_sub D α q₁ q₂ u w, FormDomain.inner_mulToL2_eq_sum]

/-- Continuous linear map `q ↦ A_{q,c}` sending a potential `q` to the Riesz operator of
`G.shiftedSchrodingerForm D α q c` on `G.FormDomain D`. -/
noncomputable def shiftedFormOp [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q : G.GraphL2) :
    G.FormDomain D →L[ℝ] G.FormDomain D :=
  continuousLinearMapOfBilin (G.shiftedSchrodingerForm D α q c)

lemma shiftedFormOp_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q : G.GraphL2) :
    G.shiftedFormOp D α c q = continuousLinearMapOfBilin (G.shiftedSchrodingerForm D α q c) := by
  rfl

@[simp, grind =]
lemma inner_shiftedFormOp_apply [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q : G.GraphL2) (u w : G.FormDomain D) :
    ⟪G.shiftedFormOp D α c q u, w⟫_ℝ = G.shiftedSchrodingerForm D α q c u w :=
  continuousLinearMapOfBilin_apply (G.shiftedSchrodingerForm D α q c) u w

theorem isSelfAdjoint_shiftedFormOp [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q : G.GraphL2) :
    IsSelfAdjoint (G.shiftedFormOp D α c q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  change ⟪G.shiftedFormOp D α c q u, w⟫_ℝ = ⟪u, G.shiftedFormOp D α c q w⟫_ℝ
  rw [G.inner_shiftedFormOp_apply, real_inner_comm, G.inner_shiftedFormOp_apply,
    G.shiftedSchrodingerForm_symm]

private noncomputable def precompCLM {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R : E →L[ℝ] F) : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.comp R
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.add_comp T₁ T₂ R
      map_smul' := fun r T ↦ ContinuousLinearMap.smul_comp r T R }
    ‖R‖
    (fun T ↦ (T.opNorm_comp_le R).trans_eq (mul_comm _ _))

private noncomputable def postcompCLM {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ L.comp S
      map_add' := fun S₁ S₂ ↦ ContinuousLinearMap.comp_add L S₁ S₂
      map_smul' := fun r S ↦ ContinuousLinearMap.comp_smul L r S }
    ‖L‖
    (fun S ↦ L.opNorm_comp_le S)

private noncomputable def bilinToOpCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (H →L[ℝ] H →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] H) :=
  postcompCLM (toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma bilinToOpCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H →L[ℝ] H →L[ℝ] ℝ) :
    bilinToOpCLM B = continuousLinearMapOfBilin B :=
  rfl

/-- Continuous linear map representing the Riesz operator of the potential perturbation `h` on
`G.FormDomain D`. -/
noncomputable def potentialFormOpCLM [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) :
    G.GraphL2 →L[ℝ] (G.FormDomain D →L[ℝ] G.FormDomain D) :=
  bilinToOpCLM.comp (G.potentialFormCLM D α)

lemma potentialFormOpCLM_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (h : G.GraphL2) :
    G.potentialFormOpCLM D α h = continuousLinearMapOfBilin (G.potentialFormCLM D α h) := by
  rfl

@[simp, grind =]
lemma inner_potentialFormOpCLM_apply [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (h : G.GraphL2) (u w : G.FormDomain D) :
    ⟪G.potentialFormOpCLM D α h u, w⟫_ℝ = ⟪h, FormDomain.mulToL2 u w⟫_ℝ := by
  rw [G.potentialFormOpCLM_def, continuousLinearMapOfBilin_apply, G.potentialFormCLM_apply,
    G.schrodingerForm_sub_eq_inner_mulToL2 D α h 0 u w, sub_zero]

lemma shiftedFormOp_eq_add_potentialFormOpCLM [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (c : ℝ) (q₀ q : G.GraphL2) :
    G.shiftedFormOp D α c q =
      G.shiftedFormOp D α c q₀ + G.potentialFormOpCLM D α (q - q₀) := by
  ext1 u
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, inner_add_left, inner_shiftedFormOp_apply,
    inner_potentialFormOpCLM_apply, G.shiftedSchrodingerForm_apply]
  have h := G.schrodingerForm_sub_eq_inner_mulToL2 D α q q₀ u w
  linarith

/-- Totalized Lax--Milgram solution map `G.GraphL2 →L[ℝ] G.FormDomain D` for `(L(q) + c)⁻¹`. -/
noncomputable def shiftedSolutionMap [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q : G.GraphL2) :
    G.GraphL2 →L[ℝ] G.FormDomain D :=
  (Ring.inverse (G.shiftedFormOp D α c q)).comp (FormDomain.toL2 (G := G) (D := D)).adjoint

lemma shiftedSolutionMap_def [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q : G.GraphL2) :
    G.shiftedSolutionMap D α c q =
      (Ring.inverse (G.shiftedFormOp D α c q)).comp
        (FormDomain.toL2 (G := G) (D := D)).adjoint := by
  rfl

/-- Totalized shifted Schrödinger resolvent `(L(q) + c)⁻¹ : G.GraphL2 →L[ℝ] G.GraphL2`, defined for
all `c : ℝ` and `q : G.GraphL2` via `Ring.inverse` of the Riesz form operator on `G.FormDomain D`.
When `G.schrodingerShift D α q ≤ c`, it coincides with `G.schrodingerResolvent D α q hc`. -/
noncomputable def shiftedResolvent [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q : G.GraphL2) :
    G.GraphL2 →L[ℝ] G.GraphL2 :=
  (FormDomain.toL2 (G := G) (D := D)).comp (G.shiftedSolutionMap D α c q)

lemma shiftedResolvent_apply [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q f : G.GraphL2) :
    G.shiftedResolvent D α c q f = FormDomain.toL2 (G.shiftedSolutionMap D α c q f) := by
  rfl

/-- Coercivity implies that `shiftedFormOp` is an invertible unit in `G.FormDomain D →L[ℝ]
G.FormDomain D`. -/
theorem isUnit_shiftedFormOp_of_coercive [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) {c : ℝ} {q : G.GraphL2}
    (hcoerc : IsCoercive (G.shiftedSchrodingerForm D α q c)) :
    IsUnit (G.shiftedFormOp D α c q) := by
  let e := hcoerc.continuousLinearEquivOfBilin
  have he : (e : G.FormDomain D →L[ℝ] G.FormDomain D) = G.shiftedFormOp D α c q := by
    ext1 u
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearEquiv.coe_coe, hcoerc.continuousLinearEquivOfBilin_apply,
      G.inner_shiftedFormOp_apply]
  rw [← he]
  exact ⟨e.toUnit, rfl⟩

theorem isUnit_shiftedFormOp [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c) :
    IsUnit (G.shiftedFormOp D α c q) :=
  G.isUnit_shiftedFormOp_of_coercive D α (G.isCoercive_shiftedSchrodingerForm D α q hc)

/-- Whenever `G.shiftedSchrodingerForm D α q c` is coercive, `G.shiftedSolutionMap D α c q` agrees
with `IsCoercive.formSolutionMap FormDomain.toL2`. -/
theorem shiftedSolutionMap_eq_formSolutionMap [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) {c : ℝ} {q : G.GraphL2}
    (hB : IsCoercive (G.shiftedSchrodingerForm D α q c)) :
    G.shiftedSolutionMap D α c q = hB.formSolutionMap FormDomain.toL2 := by
  let e := hB.continuousLinearEquivOfBilin
  have he : G.shiftedFormOp D α c q = (e.toUnit : G.FormDomain D →L[ℝ] G.FormDomain D) := by
    ext1 u
    apply ext_inner_right ℝ
    intro w
    rw [G.inner_shiftedFormOp_apply]
    exact (hB.continuousLinearEquivOfBilin_apply u w).symm
  ext1 f
  refine hB.eq_formSolutionMap FormDomain.toL2 fun w ↦ ?_
  rw [shiftedSolutionMap_def, ContinuousLinearMap.comp_apply, he, Ring.inverse_unit]
  change G.shiftedSchrodingerForm D α q c
    (e.symm ((FormDomain.toL2 (G := G) (D := D)).adjoint f)) w = _
  rw [← hB.continuousLinearEquivOfBilin_apply, e.apply_symm_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Whenever `G.schrodingerShift D α q ≤ c`, the totalized `shiftedResolvent` agrees with
`G.schrodingerResolvent D α q hc`. -/
theorem shiftedResolvent_eq_schrodingerResolvent [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c) :
    G.shiftedResolvent D α c q = G.schrodingerResolvent D α q hc := by
  ext1 f
  rw [shiftedResolvent_apply, G.schrodingerResolvent_def D α q hc,
    (G.isCoercive_shiftedSchrodingerForm D α q hc).formSolutionOperator_apply,
    G.shiftedSolutionMap_eq_formSolutionMap D α (G.isCoercive_shiftedSchrodingerForm D α q hc)]

/-- Variational characterization of `shiftedSolutionMap` when `shiftedFormOp` is a unit. -/
theorem shiftedSchrodingerForm_shiftedSolutionMap [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) {c : ℝ} {q : G.GraphL2}
    (hunit : IsUnit (G.shiftedFormOp D α c q)) (f : G.GraphL2) (w : G.FormDomain D) :
    G.shiftedSchrodingerForm D α q c (G.shiftedSolutionMap D α c q f) w =
      ⟪f, FormDomain.toL2 w⟫_ℝ := by
  rw [← G.inner_shiftedFormOp_apply, shiftedSolutionMap_def, ContinuousLinearMap.comp_apply]
  have hmul : G.shiftedFormOp D α c q
      (Ring.inverse (G.shiftedFormOp D α c q)
        ((FormDomain.toL2 (G := G) (D := D)).adjoint f)) =
      (FormDomain.toL2 (G := G) (D := D)).adjoint f := by
    change (G.shiftedFormOp D α c q * Ring.inverse (G.shiftedFormOp D α c q)) _ = _
    rw [Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  rw [hmul, ContinuousLinearMap.adjoint_inner_left]

private lemma hasStrictFDerivAt_affine_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y₀ : Y) (L : X →L[ℝ] Y) (x₀ : X) :
    HasStrictFDerivAt (fun x ↦ y₀ + L (x - x₀)) L x₀ := by
  have hid : HasStrictFDerivAt (fun x : X ↦ x - x₀) (ContinuousLinearMap.id ℝ X) x₀ := by
    have h1 := (hasStrictFDerivAt_id (𝕜 := ℝ) x₀).sub (hasStrictFDerivAt_const (𝕜 := ℝ) x₀ x₀)
    rwa [sub_zero] at h1
  have hlin : HasStrictFDerivAt (fun x : X ↦ L (x - x₀)) L x₀ := by
    have h1 := L.hasStrictFDerivAt.comp x₀ hid
    rwa [ContinuousLinearMap.comp_id] at h1
  have hadd := (hasStrictFDerivAt_const (𝕜 := ℝ) y₀ x₀).add hlin
  rwa [zero_add] at hadd

private lemma analyticAt_affine_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y₀ : Y) (L : X →L[ℝ] Y) (x₀ : X) :
    AnalyticAt ℝ (fun x ↦ y₀ + L (x - x₀)) x₀ :=
  analyticAt_const.add (L.analyticAt _ |>.comp
    ((analyticAt_id (𝕜 := ℝ) (E := X) (z := x₀)).sub analyticAt_const))

private lemma analyticAt_ringInverse_clm_comp {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → E →L[ℝ] E} {x₀ : X} (hunit : IsUnit (F x₀)) (hF : AnalyticAt ℝ F x₀) :
    AnalyticAt ℝ (fun x ↦ Ring.inverse (F x)) x₀ := by
  obtain ⟨u, hu⟩ := hunit
  have hinv : AnalyticAt ℝ Ring.inverse (F x₀) := hu ▸ analyticAt_inverse u
  exact hinv.comp hF

/-- Strict Fréchet derivative of `q ↦ G.shiftedFormOp D α c q` at `q₀`. -/
theorem hasStrictFDerivAt_shiftedFormOp [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q₀ : G.GraphL2) :
    HasStrictFDerivAt (G.shiftedFormOp D α c) (G.potentialFormOpCLM D α) q₀ := by
  rw [funext (G.shiftedFormOp_eq_add_potentialFormOpCLM D α c q₀)]
  exact hasStrictFDerivAt_affine_clm (G.shiftedFormOp D α c q₀) (G.potentialFormOpCLM D α) q₀

/-- **Analyticity of `shiftedFormOp`**: `q ↦ G.shiftedFormOp D α c q` is affine, hence real-analytic
at every `q₀ ∈ G.GraphL2`. -/
theorem analyticAt_shiftedFormOp [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (c : ℝ) (q₀ : G.GraphL2) :
    AnalyticAt ℝ (G.shiftedFormOp D α c) q₀ := by
  rw [funext (G.shiftedFormOp_eq_add_potentialFormOpCLM D α c q₀)]
  exact analyticAt_affine_clm (G.shiftedFormOp D α c q₀) (G.potentialFormOpCLM D α) q₀

/-- **Analyticity of `shiftedSolutionMap`**: at any `q₀` where `G.shiftedFormOp D α c q₀` is a unit,
`q ↦ G.shiftedSolutionMap D α c q` is real-analytic (`AnalyticAt ℝ`). -/
theorem analyticAt_shiftedSolutionMap_of_isUnit [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) {c : ℝ} {q₀ : G.GraphL2}
    (hunit : IsUnit (G.shiftedFormOp D α c q₀)) :
    AnalyticAt ℝ (G.shiftedSolutionMap D α c) q₀ := by
  have heq : G.shiftedSolutionMap D α c =
      fun q ↦ precompCLM (FormDomain.toL2 (G := G) (D := D)).adjoint
        (Ring.inverse (G.shiftedFormOp D α c q)) := rfl
  rw [heq]
  exact (precompCLM (G := G.FormDomain D) (FormDomain.toL2 (G := G) (D := D)).adjoint).analyticAt
    _ |>.comp (analyticAt_ringInverse_clm_comp hunit (G.analyticAt_shiftedFormOp D α c q₀))

/-- **Analyticity of `shiftedResolvent`**: at any `q₀` where `G.shiftedFormOp D α c q₀` is a unit
(in particular whenever `G.schrodingerShift D α q₀ ≤ c`), `q ↦ G.shiftedResolvent D α c q` is
real-analytic (`AnalyticAt ℝ`). -/
theorem analyticAt_shiftedResolvent_of_isUnit [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) {c : ℝ} {q₀ : G.GraphL2}
    (hunit : IsUnit (G.shiftedFormOp D α c q₀)) :
    AnalyticAt ℝ (G.shiftedResolvent D α c) q₀ := by
  have heq : G.shiftedResolvent D α c =
      fun q ↦ postcompCLM (FormDomain.toL2 (G := G) (D := D)) (G.shiftedSolutionMap D α c q) := rfl
  rw [heq]
  exact (postcompCLM (E := G.GraphL2) (FormDomain.toL2 (G := G) (D := D))).analyticAt _ |>.comp
    (G.analyticAt_shiftedSolutionMap_of_isUnit D α hunit)

theorem analyticAt_shiftedResolvent [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q₀ ≤ c) :
    AnalyticAt ℝ (G.shiftedResolvent D α c) q₀ :=
  G.analyticAt_shiftedResolvent_of_isUnit D α (G.isUnit_shiftedFormOp D α q₀ hc)

private noncomputable def sandwichCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (R : F →L[ℝ] E) :
    (E →L[ℝ] E) →L[ℝ] (F →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ L.comp (T.comp R)
      map_add' := fun T₁ T₂ ↦ by rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun r T ↦ by
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
        rfl }
    (‖L‖ * ‖R‖)
    (fun T ↦ by
      change ‖L.comp (T.comp R)‖ ≤ _
      have h1 := L.opNorm_comp_le (T.comp R)
      have h2 := T.opNorm_comp_le R
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg L))).trans_eq (by ring))

private lemma sandwichCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (R : F →L[ℝ] E) (T : E →L[ℝ] E) :
    sandwichCLM L R T = L.comp (T.comp R) :=
  rfl

private noncomputable def negSandwichCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ -(A * T * A)
      map_add' := fun T₁ T₂ ↦ by rw [mul_add, add_mul, neg_add]
      map_smul' := fun r T ↦ by
        ext1 x
        simp }
    (‖A‖ * ‖A‖)
    (fun T ↦ by
      change ‖-(A * T * A)‖ ≤ _
      rw [norm_neg]
      have h1 := (A * T).opNorm_comp_le A
      have h2 := A.opNorm_comp_le T
      exact (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans_eq (by ring))

private lemma negSandwichCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A T : E →L[ℝ] E) :
    negSandwichCLM A T = -(A * T * A) :=
  rfl

private lemma hasStrictFDerivAt_ringInverse_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A₀ : E →L[ℝ] E} (hunit : IsUnit A₀) :
    HasStrictFDerivAt Ring.inverse (negSandwichCLM (Ring.inverse A₀)) A₀ := by
  obtain ⟨u, rfl⟩ := hunit
  have hinv_u := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (R := E →L[ℝ] E) u
  have hu_inv : ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = Ring.inverse (u : E →L[ℝ] E) :=
    (Ring.inverse_unit u).symm
  have hsand_eq : (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (↑u⁻¹) (↑u⁻¹)) =
      negSandwichCLM (Ring.inverse (u : E →L[ℝ] E)) := by
    ext1 T
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, negSandwichCLM_apply, hu_inv]
  rwa [hsand_eq] at hinv_u

/-- Explicit Fréchet derivative operator of `q ↦ G.shiftedResolvent D α c q` at `q₀` along `h`,
corresponding to `- R_c(q₀) M_h R_c(q₀)` in variational form. -/
noncomputable def shiftedResolventDeriv [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (c : ℝ) (q₀ : G.GraphL2) :
    G.GraphL2 →L[ℝ] (G.GraphL2 →L[ℝ] G.GraphL2) :=
  (sandwichCLM (FormDomain.toL2 (G := G) (D := D)) (FormDomain.toL2 (G := G) (D := D)).adjoint).comp
    ((negSandwichCLM (Ring.inverse (G.shiftedFormOp D α c q₀))).comp (G.potentialFormOpCLM D α))

lemma shiftedResolventDeriv_apply_apply [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (c : ℝ) (q₀ h f : G.GraphL2) :
    G.shiftedResolventDeriv D α c q₀ h f =
      -FormDomain.toL2 (Ring.inverse (G.shiftedFormOp D α c q₀)
        (G.potentialFormOpCLM D α h (G.shiftedSolutionMap D α c q₀ f))) := by
  dsimp only [shiftedResolventDeriv]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sandwichCLM_apply,
    negSandwichCLM_apply, G.shiftedSolutionMap_def]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, mul_apply_eq_comp, map_neg]

/-- **Strict Fréchet derivative of `shiftedResolvent`** (`D R_c(q₀)[h] = - R_c(q₀) M_h R_c(q₀)`). -/
theorem hasStrictFDerivAt_shiftedResolvent_of_isUnit [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) {c : ℝ} {q₀ : G.GraphL2}
    (hunit : IsUnit (G.shiftedFormOp D α c q₀)) :
    HasStrictFDerivAt (G.shiftedResolvent D α c)
      (G.shiftedResolventDeriv D α c q₀) q₀ := by
  have heq : G.shiftedResolvent D α c =
      fun q ↦ sandwichCLM (FormDomain.toL2 (G := G) (D := D))
        (FormDomain.toL2 (G := G) (D := D)).adjoint
        (Ring.inverse (G.shiftedFormOp D α c q)) := rfl
  rw [heq]
  exact (sandwichCLM (FormDomain.toL2 (G := G) (D := D))
    (FormDomain.toL2 (G := G) (D := D)).adjoint).hasStrictFDerivAt.comp q₀
    ((hasStrictFDerivAt_ringInverse_clm hunit).comp q₀ (G.hasStrictFDerivAt_shiftedFormOp D α c q₀))

theorem hasStrictFDerivAt_shiftedResolvent [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q₀ ≤ c) :
    HasStrictFDerivAt (G.shiftedResolvent D α c)
      (G.shiftedResolventDeriv D α c q₀) q₀ :=
  G.hasStrictFDerivAt_shiftedResolvent_of_isUnit D α (G.isUnit_shiftedFormOp D α q₀ hc)

theorem hasFDerivAt_shiftedResolvent [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q₀ ≤ c) :
    HasFDerivAt (G.shiftedResolvent D α c)
      (G.shiftedResolventDeriv D α c q₀) q₀ :=
  (G.hasStrictFDerivAt_shiftedResolvent D α q₀ hc).hasFDerivAt

/-- **Variational bilinear formula for `D R_c(q₀)[h]`**: for any `h, f, g ∈ G.GraphL2`,
`⟪D R_c(q₀)[h] f, g⟫_{L^2} = - ⟪h, (S_c f) · (S_c g)⟫_{L^2}`, which is the quadratic-form
realization of `- R_c(q₀) M_h R_c(q₀)` extending bounded-potential multiplication to arbitrary
`h ∈ L^2(Γ)`. -/
theorem inner_shiftedResolventDeriv_apply [Finite V] (G : MetricGraph V BEdge Empty)
    (D : Set V) (α : V → ℝ) (c : ℝ) (q₀ h f g : G.GraphL2) :
    ⟪G.shiftedResolventDeriv D α c q₀ h f, g⟫_ℝ =
      -⟪h, FormDomain.mulToL2
        (G.shiftedSolutionMap D α c q₀ f) (G.shiftedSolutionMap D α c q₀ g)⟫_ℝ := by
  rw [G.shiftedResolventDeriv_apply_apply, inner_neg_left, neg_inj,
    ← (FormDomain.toL2 (G := G) (D := D)).adjoint_inner_right,
    ← (Ring.inverse (G.shiftedFormOp D α c q₀)).adjoint_inner_right,
    ← ContinuousLinearMap.ringInverse_adjoint,
    (G.isSelfAdjoint_shiftedFormOp D α c q₀).adjoint_eq]
  have hsol : Ring.inverse (G.shiftedFormOp D α c q₀)
      ((FormDomain.toL2 (G := G) (D := D)).adjoint g) =
      G.shiftedSolutionMap D α c q₀ g := rfl
  rw [hsol, G.inner_potentialFormOpCLM_apply D α]

end ResolventAnalyticity

section ResolventSpectrum

variable {V BEdge : Type*} [Fintype BEdge]

/-- Continuity of the coupling weight `q ↦ G.schrodingerWeight D α q` on `G.GraphL2`. -/
theorem continuous_schrodingerWeight [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) :
    Continuous (G.schrodingerWeight D α) := by
  let _ := Fintype.ofFinite V
  have hfun : G.schrodingerWeight D α = fun q ↦
      (@Finset.sum V ℝ _ (Finset.univ.filter fun v ↦ @decide (v ∉ D) (Classical.dec _))
        fun v ↦ |α v|) + Real.sqrt G.totalLen * ‖q‖ :=
    funext (G.schrodingerWeight_def D α)
  rw [hfun]
  exact continuous_const.add (continuous_const.mul continuous_norm)

/-- Continuity of the explicit coercivity shift `q ↦ G.schrodingerShift D α q` on `G.GraphL2`. -/
theorem continuous_schrodingerShift [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) :
    Continuous (G.schrodingerShift D α) := by
  have hfun : G.schrodingerShift D α = fun q ↦
      G.schrodingerWeight D α q *
        (G.maxInvEdgeLen + 2 * (G.schrodingerWeight D α q + 1)) + 1 :=
    funext (G.schrodingerShift_def D α)
  rw [hfun]
  have hw := G.continuous_schrodingerWeight D α
  exact (hw.mul (continuous_const.add (continuous_const.mul (hw.add continuous_const)))).add
    continuous_const

/-- Action of `shiftedSolutionMap` on any variational eigenfunction `u` when `c ≥ schrodingerShift`:
`S_c(q) (J u) = (lam + c)⁻¹ • u`. -/
theorem shiftedSolutionMap_apply_eigvec [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c)
    {u : G.FormDomain D} {lam : ℝ}
    (hu : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q u w = lam * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ) :
    G.shiftedSolutionMap D α c q (FormDomain.toL2 u) = (lam + c)⁻¹ • u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hB := G.isCoercive_shiftedSchrodingerForm D α q hc
    have hcoerc := G.half_norm_sq_le_shiftedSchrodingerForm D α q hc u
    rw [G.shiftedSchrodingerForm_apply, hu u, real_inner_self_eq_norm_sq] at hcoerc
    have hpos_u : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hpos_j : 0 < ‖FormDomain.toL2 u‖ ^ 2 := G.norm_toL2_sq_pos hu0
    have hpos_lc : 0 < lam + c := by
      by_contra hle
      have hnonpos : (lam + c) * ‖FormDomain.toL2 u‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hpos_j.le
      linarith
    rw [G.shiftedSolutionMap_eq_formSolutionMap D α hB]
    refine (hB.eq_formSolutionMap FormDomain.toL2 fun w ↦ ?_).symm
    rw [map_smul, smul_apply, smul_eq_mul, G.shiftedSchrodingerForm_apply, hu w, ← add_mul,
      inv_mul_cancel_left₀ hpos_lc.ne']

/-- Action of `shiftedResolvent` on any variational eigenfunction `u` when `c ≥ schrodingerShift`:
`R_c(q) (J u) = (lam + c)⁻¹ • J u`. -/
theorem shiftedResolvent_apply_eigvec [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (α : V → ℝ) (q : G.GraphL2) {c : ℝ} (hc : G.schrodingerShift D α q ≤ c)
    {u : G.FormDomain D} {lam : ℝ}
    (hu : ∀ w : G.FormDomain D,
      G.schrodingerForm D α q u w = lam * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ) :
    G.shiftedResolvent D α c q (FormDomain.toL2 u) = (lam + c)⁻¹ • FormDomain.toL2 u := by
  rw [G.shiftedResolvent_eq_schrodingerResolvent D α q hc]
  exact G.schrodingerResolvent_apply_eigvec D α q hc hu

/-- Converse lifting from a nonzero resolvent eigenvector `R_c(q) v = μ • v` (`μ ≠ 0`) to a weak
eigenfunction `u = μ⁻¹ • S_c(q) v ∈ G.FormDomain D` with `J u = v` and eigenvalue `μ⁻¹ - c`. -/
theorem schrodingerForm_shiftedSolutionMap_of_eigenvector [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q ≤ c) {v : G.GraphL2} {μ : ℝ} (hμ : μ ≠ 0)
    (hv : G.shiftedResolvent D α c q v = μ • v) :
    FormDomain.toL2 (μ⁻¹ • G.shiftedSolutionMap D α c q v) = v ∧
      ∀ w : G.FormDomain D,
        G.schrodingerForm D α q (μ⁻¹ • G.shiftedSolutionMap D α c q v) w =
          (μ⁻¹ - c) * ⟪v, FormDomain.toL2 w⟫_ℝ := by
  have htoL2 : FormDomain.toL2 (μ⁻¹ • G.shiftedSolutionMap D α c q v) = v := by
    rw [map_smul, ← G.shiftedResolvent_apply, hv, inv_smul_smul₀ hμ]
  refine ⟨htoL2, fun w ↦ ?_⟩
  have hsol := G.shiftedSchrodingerForm_shiftedSolutionMap D α
    (G.isUnit_shiftedFormOp D α q hc) v w
  rw [G.shiftedSchrodingerForm_apply] at hsol
  have hsmul : G.schrodingerForm D α q (μ⁻¹ • G.shiftedSolutionMap D α c q v) w =
      μ⁻¹ * G.schrodingerForm D α q (G.shiftedSolutionMap D α c q v) w := by
    rw [map_smul, smul_apply, smul_eq_mul]
  have hJ : FormDomain.toL2 (G.shiftedSolutionMap D α c q v) = μ • v := by
    rw [← G.shiftedResolvent_apply, hv]
  rw [hJ, real_inner_smul_left] at hsol
  rw [hsmul]
  have h1 : G.schrodingerForm D α q (G.shiftedSolutionMap D α c q v) w =
      (1 - c * μ) * ⟪v, FormDomain.toL2 w⟫_ℝ := by linarith
  rw [h1, ← mul_assoc]
  congr 1
  field_simp [hμ]

/-- Coordinate diagonalization of `G.shiftedResolvent` in any eigenbasis `(basis, eigvec)`. -/
theorem repr_shiftedResolvent_apply [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q ≤ c)
    {basis : HilbertBasis ℕ ℝ G.GraphL2} {eigvec : ℕ → G.FormDomain D}
    (hJ : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (w : G.FormDomain D),
      G.schrodingerForm D α q (eigvec n) w =
        G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
    (v : G.GraphL2) (n : ℕ) :
    basis.repr (G.shiftedResolvent D α c q v) n =
      (G.schrodingerEigval D α q n + c)⁻¹ * basis.repr v n := by
  have hself : IsSelfAdjoint (G.shiftedResolvent D α c q) := by
    rw [G.shiftedResolvent_eq_schrodingerResolvent D α q hc]
    exact G.isSelfAdjoint_schrodingerResolvent D α q hc
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself
  have hbn : G.shiftedResolvent D α c q (basis n) =
      (G.schrodingerEigval D α q n + c)⁻¹ • basis n := by
    rw [← hJ n]
    exact G.shiftedResolvent_apply_eigvec D α q hc (heig n)
  rw [HilbertBasis.repr_apply_apply]
  have h1 : ⟪basis n, G.shiftedResolvent D α c q v⟫_ℝ =
      ⟪G.shiftedResolvent D α c q (basis n), v⟫_ℝ := (hsymm (basis n) v).symm
  rw [h1, hbn, real_inner_smul_left, ← HilbertBasis.repr_apply_apply]

/-- Every nonzero spectral point of `(G.shiftedResolvent D α c q).complexify`
(`c ≥ schrodingerShift`) has the form `(((G.schrodingerEigval D α q n + c)⁻¹ : ℝ) : ℂ)`. -/
theorem mem_spectrum_complexify_shiftedResolvent_iff [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q : G.GraphL2) {c : ℝ}
    (hc : G.schrodingerShift D α q ≤ c) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (G.shiftedResolvent D α c q).complexify ↔
      ∃ n : ℕ, z = (((G.schrodingerEigval D α q n + c)⁻¹ : ℝ) : ℂ) := by
  let T := G.shiftedResolvent D α c q
  have hTeq : T = G.schrodingerResolvent D α q hc :=
    G.shiftedResolvent_eq_schrodingerResolvent D α q hc
  have hcompact : IsCompactOperator T.complexify :=
    (hTeq ▸ G.isCompactOperator_schrodingerResolvent D α q hc).complexify
  have hself : IsSelfAdjoint T := hTeq ▸ G.isSelfAdjoint_schrodingerResolvent D α q hc
  have hsymm : T.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself
  obtain ⟨basis, eigvec, -, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis D α q
  constructor
  · intro hspec
    have heigC := (hcompact.hasEigenvalue_iff_mem_spectrum hz).mpr hspec
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp heigC)
    have hw_eq : T.complexify w = z • w := Module.End.mem_eigenspace_iff.mp hw_mem
    have hre : T w.re = z.re • w.re - z.im • w.im := by
      have := congrArg TauCeti.Complexification.re hw_eq
      simpa [TauCeti.Complexification.smul_re] using this
    have him : T w.im = z.im • w.re + z.re • w.im := by
      have := congrArg TauCeti.Complexification.im hw_eq
      simpa [TauCeti.Complexification.smul_im] using this
    have hw_sq_pos : 0 < ‖w.re‖ ^ 2 + ‖w.im‖ ^ 2 := by
      by_contra hle
      have hre0 : w.re = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by linarith [sq_nonneg ‖w.re‖, sq_nonneg ‖w.im‖]))
      have him0 : w.im = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by linarith [sq_nonneg ‖w.re‖, sq_nonneg ‖w.im‖]))
      exact hw_ne (TauCeti.Complexification.ext hre0 him0)
    have hz_im : z.im = 0 := by
      have h1 : ⟪T w.re, w.im⟫_ℝ = ⟪w.re, T w.im⟫_ℝ := hsymm w.re w.im
      rw [hre, him, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm w.im w.re] at h1
      have h2 : z.im * (‖w.re‖ ^ 2 + ‖w.im‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_right hw_sq_pos.ne'
    obtain ⟨v, hv_ne, hv_eig⟩ : ∃ v : G.GraphL2, v ≠ 0 ∧ T v = z.re • v := by
      rcases ne_or_eq w.re 0 with hre_ne | hre_eq
      · refine ⟨w.re, hre_ne, ?_⟩
        simpa [hz_im] using hre
      · refine ⟨w.im, fun him0 ↦ hw_ne (TauCeti.Complexification.ext hre_eq him0), ?_⟩
        simpa [hz_im] using him
    have hexists_n : ∃ n : ℕ, basis.repr v n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (basis.repr.injective (by ext n; simp [hall n]))
    obtain ⟨n, hn⟩ := hexists_n
    have hcoord := G.repr_shiftedResolvent_apply D α q hc hJ heig v n
    change basis.repr (T v) n = (G.schrodingerEigval D α q n + c)⁻¹ * basis.repr v n at hcoord
    rw [hv_eig, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    have hmu : z.re = (G.schrodingerEigval D α q n + c)⁻¹ :=
      mul_right_cancel₀ hn hcoord
    refine ⟨n, ?_⟩
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
    rw [hz_eq, hmu]
  · rintro ⟨n, rfl⟩
    rw [ContinuousLinearMap.ofReal_mem_spectrum_complexify_iff]
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    have hbn : (algebraMap ℝ (G.GraphL2 →L[ℝ] G.GraphL2)
        (G.schrodingerEigval D α q n + c)⁻¹ - T) (basis n) = 0 := by
      have h1 : T (basis n) = (G.schrodingerEigval D α q n + c)⁻¹ • basis n := by
        rw [← hJ n]
        exact G.shiftedResolvent_apply_eigvec D α q hc (heig n)
      simp [Algebra.algebraMap_eq_smul_one, h1]
    have hbn0 : basis n = 0 := by
      have h1 : (((u⁻¹ : (G.GraphL2 →L[ℝ] G.GraphL2)ˣ) : G.GraphL2 →L[ℝ] G.GraphL2) *
          (u : G.GraphL2 →L[ℝ] G.GraphL2)) (basis n) = basis n := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
      rw [mul_apply_eq_comp, hu, hbn, map_zero] at h1
      exact h1.symm
    have hn1 : ‖basis n‖ = 1 := basis.orthonormal.1 n
    rw [hbn0, norm_zero] at hn1
    norm_num at hn1

end ResolventSpectrum

section ClusterProjection

private lemma circleIntegral_inv_sub_eq_ite {c₀ w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hw : dist w c₀ ≠ ρ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(c₀, ρ), (z - w)⁻¹) =
      if dist w c₀ < ρ then 1 else 0 := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  split_ifs with hlt
  · rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball.mpr hlt),
      inv_mul_cancel₀ h2pi]
  · have hgt : ρ < dist w c₀ := lt_of_le_of_ne (not_lt.mp hlt) hw.symm
    have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ (z - w)⁻¹) (Metric.ball c₀ ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c₀ hρ.ne']
      intro z hz
      have hzw : z - w ≠ 0 := by
        intro h0
        have hzeq : z = w := sub_eq_zero.mp h0
        rw [hzeq, Metric.mem_closedBall] at hz
        linarith
      exact ((differentiableAt_id.sub (differentiableAt_const w)).inv hzw).differentiableWithinAt
    rw [hdiff.circleIntegral_eq_zero hρ.le, mul_zero]

private noncomputable def realPartEndoCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ (TauCeti.Complexification.reCLM E).comp
        ((B.restrictScalars ℝ).comp (TauCeti.Complexification.ofRealLI E).toContinuousLinearMap)
      map_add' := fun B₁ B₂ ↦ by ext1 x; simp
      map_smul' := fun r B ↦ by ext1 x; simp }
    1
    (fun B ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
      have heq : ((TauCeti.Complexification.reCLM E).comp
          ((B.restrictScalars ℝ).comp
            (TauCeti.Complexification.ofRealLI E).toContinuousLinearMap)) x =
          (B (TauCeti.Complexification.ofReal x)).re := by
        simp
      rw [LinearMap.coe_mk, AddHom.coe_mk, heq]
      calc ‖(B (TauCeti.Complexification.ofReal x)).re‖
        _ ≤ ‖B (TauCeti.Complexification.ofReal x)‖ := TauCeti.Complexification.norm_re_le _
        _ ≤ ‖B‖ * ‖TauCeti.Complexification.ofReal x‖ := B.le_opNorm _
        _ = ‖B‖ * ‖x‖ := by rw [TauCeti.Complexification.norm_ofReal])

private lemma realPartEndoCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) (x : E) :
    realPartEndoCLM E B x = (B (TauCeti.Complexification.ofReal x)).re := by
  simp [realPartEndoCLM]

/-- Abstract real-analytic circle Riesz projection operator map on `E →L[ℝ] E` around `(μ₀ : ℂ)` of
radius `ρ`, defined unconditionally via `Ring.inverse` on `C(sphere, End_ℂ E)`. -/
private noncomputable def realCircleRieszOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ ρ : ℝ) (T : E →L[ℝ] E) : E →L[ℝ] E :=
  let Sph := Metric.sphere (μ₀ : ℂ) |ρ|
  let EndC := TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E
  let zConst : C(Sph, EndC) :=
    { toFun := fun ζ ↦ (ζ.1 : ℂ) • (1 : EndC)
      continuous_toFun := continuous_subtype_val.smul continuous_const }
  let embedCLM : (E →L[ℝ] E) →L[ℝ] C(Sph, EndC) :=
    (ContinuousLinearMap.const (R := ℝ) Sph).comp
      (ContinuousLinearMap.complexifyₗᵢ E E).toContinuousLinearMap
  let intCLM : C(Sph, EndC) →L[ℝ] (E →L[ℝ] E) :=
    (realPartEndoCLM E).comp
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.circleIntegralCLM (E := EndC) (μ₀ : ℂ) ρ).restrictScalars ℝ)
  intCLM (Ring.inverse (zConst - embedCLM T))

private lemma analyticAt_realCircleRieszOp {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ₀ ρ : ℝ} {T : X → E →L[ℝ] E} {x₀ : X}
    (hT : AnalyticAt ℝ T x₀)
    (hspec : ∀ ζ : Metric.sphere (μ₀ : ℂ) |ρ|, ζ.1 ∉ spectrum ℂ (T x₀).complexify) :
    AnalyticAt ℝ (fun x ↦ realCircleRieszOp E μ₀ ρ (T x)) x₀ := by
  let Sph := Metric.sphere (μ₀ : ℂ) |ρ|
  let EndC := TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E
  let zConst : C(Sph, EndC) :=
    { toFun := fun ζ ↦ (ζ.1 : ℂ) • (1 : EndC)
      continuous_toFun := continuous_subtype_val.smul continuous_const }
  let embedCLM : (E →L[ℝ] E) →L[ℝ] C(Sph, EndC) :=
    (ContinuousLinearMap.const (R := ℝ) Sph).comp
      (ContinuousLinearMap.complexifyₗᵢ E E).toContinuousLinearMap
  let intCLM : C(Sph, EndC) →L[ℝ] (E →L[ℝ] E) :=
    (realPartEndoCLM E).comp
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.circleIntegralCLM (E := EndC) (μ₀ : ℂ) ρ).restrictScalars ℝ)
  let Φ : X → C(Sph, EndC) := fun x ↦ zConst - embedCLM (T x)
  have hunit : IsUnit (Φ x₀) := by
    rw [ContinuousMap.isUnit_iff_forall_isUnit]
    intro ζ
    have hΦ_eq : Φ x₀ ζ = algebraMap ℂ EndC ζ.1 - (T x₀).complexify := by
      simp [Φ, zConst, embedCLM, Algebra.algebraMap_eq_smul_one]
    rw [hΦ_eq]
    exact spectrum.notMem_iff.mp (hspec ζ)
  obtain ⟨u, hu⟩ := hunit
  have hinv : AnalyticAt ℝ Ring.inverse (Φ x₀) := hu ▸ analyticAt_inverse u
  have hΦ : AnalyticAt ℝ Φ x₀ := analyticAt_const.sub ((embedCLM.analyticAt _).comp hT)
  exact (intCLM.analyticAt _).comp (hinv.comp hΦ)

private lemma realCircleRieszOp_apply_eigenvector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ₀ ρ : ℝ} (hρ : 0 < ρ)
    {T : E →L[ℝ] E} (hspec : ∀ ζ : Metric.sphere (μ₀ : ℂ) |ρ|, ζ.1 ∉ spectrum ℂ T.complexify)
    {v : E} {μ : ℝ} (hv : T v = μ • v) (hdist : |μ - μ₀| ≠ ρ) :
    realCircleRieszOp E μ₀ ρ T v = if |μ - μ₀| < ρ then v else 0 := by
  let Sph := Metric.sphere (μ₀ : ℂ) |ρ|
  let EndC := TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E
  let zConst : C(Sph, EndC) :=
    { toFun := fun ζ ↦ (ζ.1 : ℂ) • (1 : EndC)
      continuous_toFun := continuous_subtype_val.smul continuous_const }
  let embedCLM : (E →L[ℝ] E) →L[ℝ] C(Sph, EndC) :=
    (ContinuousLinearMap.const (R := ℝ) Sph).comp
      (ContinuousLinearMap.complexifyₗᵢ E E).toContinuousLinearMap
  let Φ : C(Sph, EndC) := zConst - embedCLM T
  have hunit : IsUnit Φ := by
    rw [ContinuousMap.isUnit_iff_forall_isUnit]
    intro ζ
    have hΦ_eq : Φ ζ = algebraMap ℂ EndC ζ.1 - T.complexify := by
      simp [Φ, zConst, embedCLM, Algebra.algebraMap_eq_smul_one]
    rw [hΦ_eq]
    exact spectrum.notMem_iff.mp (hspec ζ)
  set xC : TauCeti.Complexification E := TauCeti.Complexification.ofReal v
  have hTx : T.complexify xC = (μ : ℂ) • xC := by
    dsimp only [xC]
    rw [ContinuousLinearMap.complexify_ofReal, hv]
    ext <;> simp
  obtain ⟨u, hu⟩ := hunit
  let uMap : C(Sph, EndCˣ) := ContinuousMap.unitsLift.symm u
  have hu_val (ζ : Sph) : (uMap ζ : EndC) = Φ ζ := by
    have h1 : (ContinuousMap.unitsLift uMap : C(Sph, EndC)) = Φ := by simp [uMap, hu]
    exact DFunLike.congr_fun h1 ζ
  have hinv_eval (ζ : Sph) :
      (Ring.inverse Φ ζ) xC = (ζ.1 - (μ : ℂ))⁻¹ • xC := by
    have hinv_eq : Ring.inverse Φ ζ = (((uMap ζ)⁻¹ : EndCˣ) : EndC) := by
      rw [← hu, Ring.inverse_unit]
      rfl
    have hζ_sub : ζ.1 - (μ : ℂ) ≠ 0 := by
      intro h0
      have heq_z : ζ.1 = (μ : ℂ) := sub_eq_zero.mp h0
      have hζ_s : dist ζ.1 (μ₀ : ℂ) = |ρ| := ζ.2
      rw [abs_of_pos hρ, heq_z, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hζ_s
      exact hdist hζ_s
    have hΦx : Φ ζ xC = (ζ.1 - (μ : ℂ)) • xC := by
      have hΦ_eq : Φ ζ = (ζ.1 : ℂ) • (1 : EndC) - T.complexify := by
        simp [Φ, zConst, embedCLM]
      rw [hΦ_eq, sub_apply, smul_apply, one_apply_eq_self, hTx, sub_smul]
    rw [hinv_eq]
    have hmul : (((uMap ζ)⁻¹ : EndCˣ) : EndC) ((uMap ζ : EndC) xC) = xC := by
      rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
    rw [hu_val ζ, hΦx, map_smul] at hmul
    refine (smul_right_injective (TauCeti.Complexification E) hζ_sub) ?_
    dsimp only
    rw [hmul, smul_inv_smul₀ hζ_sub]
  let evalXC : EndC →L[ℂ] TauCeti.Complexification E := ContinuousLinearMap.apply ℂ _ xC
  have hint_eval :
      (TauCeti.circleIntegralCLM (E := EndC) (μ₀ : ℂ) ρ (Ring.inverse Φ)) xC =
        ∮ z in C((μ₀ : ℂ), ρ), (z - (μ : ℂ))⁻¹ • xC := by
    have hint : IntervalIntegrable (fun θ ↦ deriv (circleMap (μ₀ : ℂ) ρ) θ •
        Ring.inverse Φ ⟨circleMap (μ₀ : ℂ) ρ θ, circleMap_mem_sphere' (μ₀ : ℂ) ρ θ⟩)
        volume 0 (2 * Real.pi) := by
      apply Continuous.intervalIntegrable
      simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 ρ).mul_const Complex.I).smul
        ((Ring.inverse Φ).continuous.comp
          ((continuous_circleMap (μ₀ : ℂ) ρ).subtype_mk _))
    have hcomm := evalXC.intervalIntegral_comp_comm hint
    change (TauCeti.circleIntegralCLM (E := EndC) (μ₀ : ℂ) ρ (Ring.inverse Φ)) xC =
      ∫ θ in 0..2 * Real.pi, deriv (circleMap (μ₀ : ℂ) ρ) θ •
        (circleMap (μ₀ : ℂ) ρ θ - (μ : ℂ))⁻¹ • xC
    rw [TauCeti.circleIntegralCLM_apply]
    change evalXC (∫ θ in 0..2 * Real.pi, deriv (circleMap (μ₀ : ℂ) ρ) θ •
      Ring.inverse Φ ⟨circleMap (μ₀ : ℂ) ρ θ, circleMap_mem_sphere' (μ₀ : ℂ) ρ θ⟩) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [map_smul]
    exact congrArg _ (hinv_eval ⟨circleMap (μ₀ : ℂ) ρ θ, circleMap_mem_sphere' (μ₀ : ℂ) ρ θ⟩)
  have hdistC : dist (μ : ℂ) (μ₀ : ℂ) = |μ - μ₀| := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdist_ne : dist (μ : ℂ) (μ₀ : ℂ) ≠ ρ := by rwa [hdistC]
  change (realPartEndoCLM E
    (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.circleIntegralCLM (E := EndC) (μ₀ : ℂ) ρ).restrictScalars ℝ
        (Ring.inverse Φ))) v = _
  rw [realPartEndoCLM_apply, ContinuousLinearMap.coe_restrictScalars', smul_apply, smul_apply]
  change ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    (TauCeti.circleIntegralCLM (E := EndC) (μ₀ : ℂ) ρ (Ring.inverse Φ)) xC).re = _
  rw [hint_eval, circleIntegral.integral_smul_const, smul_smul,
    circleIntegral_inv_sub_eq_ite hρ hdist_ne, hdistC]
  split_ifs <;> simp [xC]

variable {V BEdge : Type*} [Fintype BEdge]

/-- **Real-analytic spectral cluster projection**: if the nonempty eigenvalue block `[a, a + r)`
(`0 < r`) of `q₀` has common value `lam` strictly separated from `a - 1` (when `0 < a`) and
`a + r`, then for `c = G.schrodingerShift D α q₀ + 1` there exist an open neighborhood `U` of `q₀`
and a real-analytic projection family `P : G.GraphL2 → (G.GraphL2 →L[ℝ] G.GraphL2)` such that for
every `q ∈ U`, `P q` is the self-adjoint orthogonal projection onto the `r`-dimensional invariant
subspace spanned by `basis_q (a + i)` (`i < r`). -/
theorem exists_analyticOnNhd_clusterProjection [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2)
    {a r : ℕ} (hr : 0 < r) {lam : ℝ}
    (hcluster : ∀ i : Fin r, G.schrodingerEigval D α q₀ (a + i.1) = lam)
    (hgap_lo : a = 0 ∨ G.schrodingerEigval D α q₀ (a - 1) < lam)
    (hgap_hi : lam < G.schrodingerEigval D α q₀ (a + r)) :
    let c := G.schrodingerShift D α q₀ + 1
    ∃ (U : Set G.GraphL2) (P : G.GraphL2 → (G.GraphL2 →L[ℝ] G.GraphL2)),
      IsOpen U ∧ q₀ ∈ U ∧ AnalyticOnNhd ℝ P U ∧
      ∀ q ∈ U,
        G.schrodingerShift D α q < c ∧
        (a = 0 ∨ G.schrodingerEigval D α q (a - 1) < G.schrodingerEigval D α q a) ∧
        G.schrodingerEigval D α q (a + r - 1) < G.schrodingerEigval D α q (a + r) ∧
        IsSelfAdjoint (P q) ∧
        P q * P q = P q ∧
        P q * G.shiftedResolvent D α c q = G.shiftedResolvent D α c q * P q ∧
        ∀ (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D),
          (∀ n, FormDomain.toL2 (eigvec n) = basis n) →
          (∀ (n : ℕ) (w : G.FormDomain D),
            G.schrodingerForm D α q (eigvec n) w =
              G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ) →
          ∀ n : ℕ, P q (basis n) = if a ≤ n ∧ n < a + r then basis n else 0 := by
  intro c
  have hc₀_lt : G.schrodingerShift D α q₀ < c := by dsimp [c]; linarith
  have hc₀ : G.schrodingerShift D α q₀ ≤ c := hc₀_lt.le
  have hlam_a : G.schrodingerEigval D α q₀ a = lam := by
    simpa using hcluster ⟨0, hr⟩
  have hlam_pos : 0 < lam + c := by
    rw [← hlam_a]
    exact G.schrodingerEigval_add_shift_pos D α q₀ hc₀ a
  set μ₀ : ℝ := (lam + c)⁻¹
  have hμ₀_pos : 0 < μ₀ := inv_pos.mpr hlam_pos
  have hhi_pos : 0 < G.schrodingerEigval D α q₀ (a + r) + c :=
    G.schrodingerEigval_add_shift_pos D α q₀ hc₀ (a + r)
  have hμ_hi_lt : (G.schrodingerEigval D α q₀ (a + r) + c)⁻¹ < μ₀ :=
    inv_strictAnti₀ hlam_pos (by linarith)
  set δ_hi : ℝ := (μ₀ - (G.schrodingerEigval D α q₀ (a + r) + c)⁻¹) / 2
  have hδ_hi_pos : 0 < δ_hi := by dsimp [δ_hi]; linarith
  set δ_lo : ℝ := if a = 0 then μ₀ else
    ((G.schrodingerEigval D α q₀ (a - 1) + c)⁻¹ - μ₀) / 2
  have hδ_lo_pos : 0 < δ_lo := by
    dsimp [δ_lo]
    split_ifs with ha0
    · exact hμ₀_pos
    · have hlo_lt : G.schrodingerEigval D α q₀ (a - 1) < lam := hgap_lo.resolve_left ha0
      have hlo_pos : 0 < G.schrodingerEigval D α q₀ (a - 1) + c :=
        G.schrodingerEigval_add_shift_pos D α q₀ hc₀ (a - 1)
      have hinv_gt : μ₀ < (G.schrodingerEigval D α q₀ (a - 1) + c)⁻¹ :=
        inv_strictAnti₀ hlo_pos (by linarith)
      linarith
  set ρ : ℝ := min (μ₀ / 2) (min δ_hi δ_lo)
  have hρ_pos : 0 < ρ := lt_min (half_pos hμ₀_pos) (lt_min hδ_hi_pos hδ_lo_pos)
  have hρ_lt_μ₀ : ρ < μ₀ := (min_le_left _ _).trans_lt (half_lt_self hμ₀_pos)
  have hρ_le_hi : ρ ≤ δ_hi := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le_lo : ρ ≤ δ_lo := (min_le_right _ _).trans (min_le_right _ _)
  let μ_fn : G.GraphL2 → ℕ → ℝ := fun q n ↦ (G.schrodingerEigval D α q n + c)⁻¹
  have hcont_eig (n : ℕ) : Continuous (fun q ↦ G.schrodingerEigval D α q n) :=
    G.continuous_schrodingerEigval D α n
  let U_shift : Set G.GraphL2 := {q | G.schrodingerShift D α q < c}
  have hopen_shift : IsOpen U_shift :=
    isOpen_lt (G.continuous_schrodingerShift D α) continuous_const
  have hcontOn_μ (n : ℕ) : ContinuousOn (fun q ↦ μ_fn q n) U_shift := by
    refine ContinuousOn.inv₀ ((hcont_eig n).continuousOn.add continuousOn_const) fun q hq ↦ ?_
    exact (G.schrodingerEigval_add_shift_pos D α q (le_of_lt hq) n).ne'
  let U_in : Set G.GraphL2 := ⋂ i : Fin r, {q | |μ_fn q (a + i.1) - μ₀| < ρ}
  let U_hi : Set G.GraphL2 := {q | μ_fn q (a + r) < μ₀ - ρ}
  let U_lo : Set G.GraphL2 := {q | a = 0 ∨ μ₀ + ρ < μ_fn q (a - 1)}
  let U : Set G.GraphL2 := U_shift ∩ (U_in ∩ (U_hi ∩ U_lo))
  have hU_open : IsOpen U := by
    have h1 : IsOpen (U_shift ∩ U_in) := by
      rw [show U_shift ∩ U_in = ⋂ i : Fin r, U_shift ∩ {q | |μ_fn q (a + i.1) - μ₀| < ρ} by
        ext q; simp only [U_in, mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1, h2 i⟩, fun h ↦ ⟨(h ⟨0, hr⟩).1, fun i ↦ (h i).2⟩⟩]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      exact (continuous_abs.comp_continuousOn
        ((hcontOn_μ (a + i.1)).sub continuousOn_const)).isOpen_inter_preimage
        hopen_shift isOpen_Iio
    have h2 : IsOpen (U_shift ∩ U_hi) :=
      (hcontOn_μ (a + r)).isOpen_inter_preimage hopen_shift isOpen_Iio
    have h3 : IsOpen (U_shift ∩ U_lo) := by
      rcases eq_or_ne a 0 with rfl | ha0
      · convert hopen_shift using 1; ext q; simp [U_lo]
      · have heq : U_shift ∩ U_lo = U_shift ∩ {q | μ₀ + ρ < μ_fn q (a - 1)} := by
          ext q; simp [U_lo, ha0]
        rw [heq]
        exact (hcontOn_μ (a - 1)).isOpen_inter_preimage hopen_shift isOpen_Ioi
    convert (h1.inter (h2.inter h3)) using 1
    ext q; simp only [U, mem_inter_iff]; tauto
  have hq₀_mem : q₀ ∈ U := by
    refine ⟨hc₀_lt, ?_, ?_, ?_⟩
    · simp only [U_in, mem_iInter, Set.mem_ofPred_eq]
      intro i
      dsimp only [μ_fn, μ₀]
      rw [hcluster i, sub_self, abs_zero]
      exact hρ_pos
    · simp only [U_hi, Set.mem_ofPred_eq, μ_fn]
      dsimp only [δ_hi] at hρ_le_hi
      linarith
    · simp only [U_lo, Set.mem_ofPred_eq, μ_fn]
      rcases eq_or_ne a 0 with rfl | ha0
      · exact Or.inl rfl
      · right
        have hlo_eq : δ_lo = ((G.schrodingerEigval D α q₀ (a - 1) + c)⁻¹ - μ₀) / 2 := by
          simp [δ_lo, ha0]
        linarith
  let P : G.GraphL2 → (G.GraphL2 →L[ℝ] G.GraphL2) :=
    fun q ↦ realCircleRieszOp G.GraphL2 μ₀ ρ (G.shiftedResolvent D α c q)
  have hsep (q : G.GraphL2) (hq : q ∈ U) (n : ℕ) :
      (a ≤ n ∧ n < a + r → |μ_fn q n - μ₀| < ρ) ∧
      (¬ (a ≤ n ∧ n < a + r) → ρ < |μ_fn q n - μ₀|) := by
    have hmono := G.monotone_schrodingerEigval D α q
    have hpos_n (m : ℕ) : 0 < G.schrodingerEigval D α q m + c :=
      G.schrodingerEigval_add_shift_pos D α q hq.1.le m
    have hanti : Antitone (μ_fn q) := fun m₁ m₂ hm ↦
      inv_anti₀ (hpos_n m₁) (by linarith [hmono hm])
    constructor
    · rintro ⟨han, hnr⟩
      have hi : n - a < r := by omega
      have heq : a + (⟨n - a, hi⟩ : Fin r).1 = n := by dsimp; omega
      have hin := mem_iInter.mp hq.2.1 ⟨n - a, hi⟩
      rwa [heq] at hin
    · intro hnot
      rcases lt_or_ge n a with hna | han
      · have ha0 : a ≠ 0 := by omega
        have hlo : μ₀ + ρ < μ_fn q (a - 1) := hq.2.2.2.resolve_left ha0
        have hle : μ_fn q (a - 1) ≤ μ_fn q n := hanti (by omega)
        rw [abs_of_pos (by linarith)]
        linarith
      · have hge : a + r ≤ n := not_lt.mp fun hlt ↦ hnot ⟨han, hlt⟩
        have hhi : μ_fn q (a + r) < μ₀ - ρ := hq.2.2.1
        have hle : μ_fn q n ≤ μ_fn q (a + r) := hanti hge
        rw [abs_of_neg (by linarith)]
        linarith
  have hspec_avoid (q : G.GraphL2) (hq : q ∈ U)
      (ζ : Metric.sphere (μ₀ : ℂ) |ρ|) :
      ζ.1 ∉ spectrum ℂ (G.shiftedResolvent D α c q).complexify := by
    have hζ_sphere : dist (ζ : ℂ) (μ₀ : ℂ) = ρ :=
      (Metric.mem_sphere.mp ζ.2).trans (abs_of_pos hρ_pos)
    have hζ_ne0 : (ζ : ℂ) ≠ 0 := by
      intro h0
      rw [h0, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hμ₀_pos.le] at hζ_sphere
      linarith
    intro hspec
    obtain ⟨n, hn_eq⟩ := (G.mem_spectrum_complexify_shiftedResolvent_iff D α q hq.1.le hζ_ne0).mp
      hspec
    have hdist : |μ_fn q n - μ₀| = ρ := by
      rw [hn_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        at hζ_sphere
      exact hζ_sphere
    by_cases hin : a ≤ n ∧ n < a + r
    · exact absurd hdist ((hsep q hq n).1 hin).ne
    · exact absurd hdist ((hsep q hq n).2 hin).ne'
  have hP_analytic : AnalyticOnNhd ℝ P U := fun q hq ↦
    analyticAt_realCircleRieszOp (G.analyticAt_shiftedResolvent D α q hq.1.le)
      (hspec_avoid q hq)
  have hP_basis (q : G.GraphL2) (hq : q ∈ U)
      (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D)
      (hJ : ∀ n, FormDomain.toL2 (eigvec n) = basis n)
      (heig : ∀ (n : ℕ) (w : G.FormDomain D),
        G.schrodingerForm D α q (eigvec n) w =
          G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ)
      (n : ℕ) :
      P q (basis n) = if a ≤ n ∧ n < a + r then basis n else 0 := by
    have hbn : G.shiftedResolvent D α c q (basis n) = μ_fn q n • basis n := by
      rw [← hJ n]
      exact G.shiftedResolvent_apply_eigvec D α q hq.1.le (heig n)
    have hdist_ne : |μ_fn q n - μ₀| ≠ ρ := by
      by_cases hin : a ≤ n ∧ n < a + r
      · exact ((hsep q hq n).1 hin).ne
      · exact ((hsep q hq n).2 hin).ne'
    have hlt_iff : |μ_fn q n - μ₀| < ρ ↔ a ≤ n ∧ n < a + r :=
      ⟨fun hlt ↦ by by_contra hnot; linarith [(hsep q hq n).2 hnot],
        fun hin ↦ (hsep q hq n).1 hin⟩
    dsimp only [P]
    rw [realCircleRieszOp_apply_eigenvector hρ_pos (hspec_avoid q hq) hbn hdist_ne]
    simp only [hlt_iff]
  refine ⟨U, P, hU_open, hq₀_mem, hP_analytic, fun q hq ↦ ?_⟩
  obtain ⟨basis_q, eigvec_q, hmono_q, -, hJ_q, heig_q⟩ := G.exists_schrodinger_eigenbasis D α q
  have hPq_bn := hP_basis q hq basis_q eigvec_q hJ_q heig_q
  have hrepr_Pq (v : G.GraphL2) (n : ℕ) :
      basis_q.repr (P q v) n = if a ≤ n ∧ n < a + r then basis_q.repr v n else 0 := by
    have hv := basis_q.hasSum_repr v
    have hPv := (P q).hasSum hv
    have hinner := (innerSL ℝ (basis_q n)).hasSum hPv
    rw [HilbertBasis.repr_apply_apply, ← innerSL_apply_apply]
    refine hinner.unique ?_
    have hterm (m : ℕ) :
        (innerSL ℝ (basis_q n)) (P q (basis_q.repr v m • basis_q m)) =
          if m = n then (if a ≤ n ∧ n < a + r then basis_q.repr v n else 0) else 0 := by
      rw [map_smul, hPq_bn m, innerSL_apply_apply]
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte]
        split_ifs with hin
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, basis_q.orthonormal.1 m,
            one_pow, mul_one]
        · rw [smul_zero, inner_zero_right]
      · simp only [hmn, ↓reduceIte]
        split_ifs with hin
        · rw [real_inner_smul_right, basis_q.orthonormal.2 (Ne.symm hmn), mul_zero]
        · rw [smul_zero, inner_zero_right]
    simp_rw [hterm]
    simpa using hasSum_ite_eq n (if a ≤ n ∧ n < a + r then basis_q.repr v n else 0)
  have hgap_lo_q : a = 0 ∨ G.schrodingerEigval D α q (a - 1) < G.schrodingerEigval D α q a := by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact Or.inl rfl
    · right
      have hin_a : |μ_fn q a - μ₀| < ρ := (hsep q hq a).1 ⟨le_rfl, by omega⟩
      have hlo : μ₀ + ρ < μ_fn q (a - 1) := hq.2.2.2.resolve_left ha0
      have hlt_inv : μ_fn q a < μ_fn q (a - 1) := by linarith [(abs_lt.mp hin_a).2]
      by_contra hnot
      have hle : G.schrodingerEigval D α q a ≤ G.schrodingerEigval D α q (a - 1) := not_lt.mp hnot
      have hpos_a := G.schrodingerEigval_add_shift_pos D α q hq.1.le a
      have hge_inv : μ_fn q (a - 1) ≤ μ_fn q a := inv_anti₀ hpos_a (by linarith)
      linarith
  have hgap_hi_q : G.schrodingerEigval D α q (a + r - 1) < G.schrodingerEigval D α q (a + r) := by
    have hin_last : |μ_fn q (a + r - 1) - μ₀| < ρ :=
      (hsep q hq (a + r - 1)).1 ⟨by omega, by omega⟩
    have hhi : μ_fn q (a + r) < μ₀ - ρ := hq.2.2.1
    have hlt_inv : μ_fn q (a + r) < μ_fn q (a + r - 1) := by linarith [(abs_lt.mp hin_last).1]
    by_contra hnot
    have hle := not_lt.mp hnot
    have hpos_hi := G.schrodingerEigval_add_shift_pos D α q hq.1.le (a + r)
    have hge_inv : μ_fn q (a + r - 1) ≤ μ_fn q (a + r) := inv_anti₀ hpos_hi (by linarith)
    linarith
  have hself_P : IsSelfAdjoint (P q) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪P q x, y⟫_ℝ = ⟪x, P q y⟫_ℝ
    rw [← basis_q.repr.inner_map_map (P q x) y, ← basis_q.repr.inner_map_map x (P q y)]
    refine tsum_congr fun n ↦ ?_
    simp only [hrepr_Pq]
    split_ifs <;> simp [mul_comm]
  have hidem_P : P q * P q = P q := by
    ext1 v
    apply basis_q.repr.injective
    ext n
    rw [mul_apply_eq_comp, hrepr_Pq, hrepr_Pq]
    split_ifs <;> rfl
  have hcomm_P : P q * G.shiftedResolvent D α c q = G.shiftedResolvent D α c q * P q := by
    ext1 v
    apply basis_q.repr.injective
    ext n
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hrepr_Pq,
      G.repr_shiftedResolvent_apply D α q hq.1.le hJ_q heig_q,
      G.repr_shiftedResolvent_apply D α q hq.1.le hJ_q heig_q, hrepr_Pq]
    split_ifs <;> simp
  exact ⟨hq.1, hgap_lo_q, hgap_hi_q, hself_P, hidem_P, hcomm_P, hP_basis q hq⟩

end ClusterProjection

section Witnesses

/-- Concrete non-vacuity witness on `segmentGraph L hL` (`L > 0`): the shifted resolvent at
`c = G.schrodingerShift ∅ 0 0` is real-analytic at `q₀ = 0`, maps `constGraphL2 1` to
`c⁻¹ • constGraphL2 1`, and its Fréchet derivative along `constGraphL2 a` satisfies the
quadratic-form pairing `- a * L * c⁻²`. -/
theorem exists_segmentGraph_shiftedResolvent_witness (L : ℝ) (hL : 0 < L) (a : ℝ) :
    let G := segmentGraph L hL
    let c := G.schrodingerShift ∅ 0 0
    AnalyticAt ℝ (G.shiftedResolvent ∅ 0 c) 0 ∧
      0 < c ∧
      ⟪G.shiftedResolventDeriv ∅ 0 c 0 (G.constGraphL2 a) (G.constGraphL2 1),
          G.constGraphL2 1⟫_ℝ = - (a * L * (c⁻¹) ^ 2) := by
  let G := segmentGraph L hL
  let c := G.schrodingerShift ∅ 0 0
  have hc_pos : 0 < c := by
    have h0 := G.schrodingerEigval_add_shift_pos ∅ 0 0 le_rfl 0
    rwa [segmentGraph_schrodingerEigval_zero_eq_zero L hL, zero_add] at h0
  have hana : AnalyticAt ℝ (G.shiftedResolvent ∅ 0 c) 0 :=
    G.analyticAt_shiftedResolvent ∅ 0 0 le_rfl
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen ()), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen ())
  let c1 : G.GraphH1 := WithLp.toLp 2 fun _ ↦ TauCeti.W1p.const 1
  have htrace1 (v : Bool) (h : G.IncidHalfEdge v) : G.halfEdgeTraceL h c1 = 1 := by
    cases h with
    | outEdge e _ =>
        cases e
        rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
        change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos ())
          (TauCeti.W1p.const 1) _ = 1
        rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos ()) 1]
        rfl
    | inEdge e _ =>
        cases e
        rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def]
        change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos ())
          (TauCeti.W1p.const 1) _ = 1
        rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos ()) 1]
        rfl
    | ray r _ => exact r.elim
  let u₁ : G.FormDomain ∅ := ⟨c1, mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ (htrace1 v h₁).trans (htrace1 v h₂).symm, fun _ hv ↦ hv.elim⟩⟩
  have hderiv1 : FormDomain.toDerivL2 u₁ = 0 := by
    apply PiLp.ext; intro e; cases e
    rw [FormDomain.toDerivL2_apply, PiLp.zero_apply]
    exact TauCeti.W1p.gradient_const 1
  have hedge1 (x : ℝ) : FormDomain.edgeRep u₁ () x = 1 := by
    rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def]
    change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos ())
      (TauCeti.W1p.const 1) _ = 1
    rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos ()) 1]
    rfl
  have hJ1 : FormDomain.toL2 u₁ = G.constGraphL2 1 := by
    ext e; cases e
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep u₁ (), G.constGraphL2_ae_eq 1 ()] with x hx hc
    rw [hx, hedge1 x, hc]
  have hu₁_eig (w : G.FormDomain ∅) :
      G.schrodingerForm ∅ 0 0 u₁ w = (0 : ℝ) * ⟪FormDomain.toL2 u₁, FormDomain.toL2 w⟫_ℝ := by
    let _ := Fintype.ofFinite Bool
    classical
    rw [zero_mul, G.schrodingerForm_apply, hderiv1, inner_zero_left, zero_add]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hz : (fun x ↦ ((0 : G.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u₁ e x * FormDomain.edgeRep w e x) =ᵐ[volume.restrict
          (Ioo 0 (G.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
      rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  have hS1 : G.shiftedSolutionMap ∅ 0 c 0 (G.constGraphL2 1) = c⁻¹ • u₁ := by
    rw [← hJ1, G.shiftedSolutionMap_apply_eigvec ∅ 0 0 le_rfl hu₁_eig, zero_add]
  have hderiv_pair :
      ⟪G.shiftedResolventDeriv ∅ 0 c 0 (G.constGraphL2 a) (G.constGraphL2 1),
        G.constGraphL2 1⟫_ℝ = - (a * L * (c⁻¹) ^ 2) := by
    rw [G.inner_shiftedResolventDeriv_apply, hS1, FormDomain.mulToL2_smul_left,
      FormDomain.mulToL2_symm, FormDomain.mulToL2_smul_left, smul_smul, FormDomain.mulToL2_self,
      real_inner_smul_right, FormDomain.inner_sqToL2_eq_sum]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    have hint : ∫ x in Ioo 0 (G.edgeLen ()),
        G.constGraphL2 a () x * (FormDomain.edgeRep u₁ () x) ^ 2 =
        ∫ _ in Ioo 0 (G.edgeLen ()), a := by
      refine integral_congr_ae ?_
      filter_upwards [G.constGraphL2_ae_eq a ()] with x ha
      rw [ha, hedge1 x, one_pow, mul_one]
    rw [hint, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (G.edgeLen_nonneg ())]
    change - ((c⁻¹ * c⁻¹) * (L * a)) = - (a * L * (c⁻¹) ^ 2)
    ring
  exact ⟨hana, hc_pos, hderiv_pair⟩

end Witnesses

end MetricGraph
