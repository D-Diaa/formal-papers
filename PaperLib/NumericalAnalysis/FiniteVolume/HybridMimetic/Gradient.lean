module

public import PaperLib.NumericalAnalysis.FiniteVolume.HybridMimetic.Mesh
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Consistent and Stabilized HMM Discrete Gradients

Develops the hybrid discrete space $X_{\mathcal{D}} = \mathbb{R}^{\mathcal{M}} \times
\mathbb{R}^{\mathcal{E}}$, homogeneous Dirichlet subspace $X_{\mathcal{D},0}$, cellwise and
piecewise-constant consistent discrete gradients $\overline{\nabla}_K q$,
$\overline{\nabla}_{\mathcal{D}} q$, half-diamond stabilization $S_{K,\sigma}(q)$ and $S_K(q)$,
and the stabilized HMM discrete gradient $\nabla_{\mathcal{D}} q$ on general $d$-dimensional
polytopal meshes (`PaperLib.NumericalAnalysis.HybridMimetic.PolytopalMesh`), together with $L^2$
orthogonality of the stabilization against cellwise constants, symmetric diffusion tensor
splitting, and affine exactness.

## Main declarations

* `PaperLib.NumericalAnalysis.HybridMimetic.PolytopalMesh.DiscreteSpace`,
  `IsDiscreteZeroDir`, `zeroDirichletSubspace`, `mem_zeroDirichletSubspace_iff`.
* `PolytopalMesh.cellConsistentGrad`, `consistentGrad`, `inner_cellConsistentGrad`,
  `setIntegral_cell_consistentGrad_inner`, `setIntegral_cell_norm_sq_consistentGrad`,
  `setIntegral_domain_norm_sq_consistentGrad`.
* `PolytopalMesh.faceStab`, `cellStab`, `stabGrad`, `inner_faceStab_outNormal`, `norm_sq_faceStab`,
  `volume_real_halfDiamond_mul_norm_sq_faceStab`, `ae_restrict_halfDiamond_cellStab`,
  `setIntegral_cell_comp_cellStab`, `setIntegral_cell_inner_cellStab`,
  `setIntegral_cell_norm_sq_cellStab`.
* `PolytopalMesh.integral_cell_cellStab_inner_eq_zero`, `integral_cell_stabGrad_const`,
  `integral_cell_stabGrad_inner`, `integral_cell_symm_stabGrad_const`,
  `integral_cell_symm_stabGrad_inner`, `setIntegral_domain_norm_sq_stabGrad`.
* `PolytopalMesh.cellConsistentGrad_affine`, `faceStab_affine`, `cellStab_affine`,
  `stabGrad_affine`.
* `PaperLib.NumericalAnalysis.HybridMimetic.PolytopalMesh.exists_nontrivial_zeroDir_stabGrad_pos`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti
open scoped ENNReal RealInnerProductSpace


namespace PaperLib.NumericalAnalysis.HybridMimetic

namespace PolytopalMesh

/-! ### 1. Private Measure and Summation Helpers -/

section PrivateHelpers

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

private lemma cell_measure_lt_top (K : M.Cell) : volume (M.cell K) < ⊤ :=
  (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top

private lemma setIntegral_domain_eq_sum_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IntegrableOn f Ω) :
    ∫ x in Ω, f x = ∑ K : M.Cell, ∫ x in M.cell K, f x := by
  have hae := M.ae_eq_iUnion_cell
  rw [setIntegral_congr_set hae.symm,
    integral_iUnion M.measurableSet_cell M.cell_pairwise_disjoint (hf.congr_set_ae hae),
    tsum_fintype]

private lemma sum_cell_indicator_of_mem {E : Type*} [AddCommMonoid E]
    (f : M.Cell → EuclideanSpace ℝ (Fin d) → E) {K : M.Cell}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell K) :
    ∑ C : M.Cell, (M.cell C).indicator (f C) x = f K x := by
  classical
  rw [Finset.sum_eq_single K]
  · exact indicator_of_mem hx _
  · intro L _ hLK
    exact indicator_of_notMem (fun hxL ↦ (M.cell_pairwise_disjoint hLK).le_bot ⟨hxL, hx⟩) _
  · intro h; exact absurd (Finset.mem_univ K) h

private lemma sum_cell_indicator_of_not_mem {E : Type*} [AddCommMonoid E]
    (f : M.Cell → EuclideanSpace ℝ (Fin d) → E) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ K : M.Cell, x ∉ M.cell K) :
    ∑ C : M.Cell, (M.cell C).indicator (f C) x = 0 :=
  Finset.sum_eq_zero fun K _ ↦ indicator_of_notMem (hx K) _

private lemma setIntegral_cell_of_ae_halfDiamond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (K : M.Cell) {F : EuclideanSpace ℝ (Fin d) → E}
    {f : M.Face → E}
    (hF : ∀ σ ∈ M.cellFaces K, ∀ᵐ x ∂volume.restrict (M.halfDiamond K σ), F x = f σ) :
    IntegrableOn F (M.cell K) ∧
      ∫ x in M.cell K, F x = ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) • f σ := by
  classical
  have hmeas : ∀ σ, MeasurableSet (M.halfDiamond K σ) := fun σ ↦
    (M.isCompact_halfDiamond K σ).measurableSet
  have hint_hd : ∀ σ ∈ M.cellFaces K, IntegrableOn F (M.halfDiamond K σ) := fun σ hσ ↦
    (integrableOn_const (C := f σ) (M.isCompact_halfDiamond K σ).measure_lt_top.ne).congr_fun_ae
      ((hF σ hσ).mono fun _ hx ↦ hx.symm)
  have hint_union : IntegrableOn F (⋃ σ ∈ M.cellFaces K, M.halfDiamond K σ) :=
    integrableOn_finset_iUnion.2 fun σ hσ ↦ hint_hd σ hσ
  have hint_cell : IntegrableOn F (M.cell K) :=
    hint_union.congr_set_ae (M.ae_eq_iUnion_halfDiamond K)
  refine ⟨hint_cell, ?_⟩
  rw [setIntegral_congr_set (M.ae_eq_iUnion_halfDiamond K)]
  have hbi : ∀ s : Finset M.Face, (∀ σ ∈ s, σ ∈ M.cellFaces K) →
      ∫ x in ⋃ σ ∈ s, M.halfDiamond K σ, F x =
        ∑ σ ∈ s, ∫ x in M.halfDiamond K σ, F x := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have haK : a ∈ M.cellFaces K := hs a (Finset.mem_insert_self a s)
      have hsK : ∀ σ ∈ s, σ ∈ M.cellFaces K := fun σ hσ ↦ hs σ (Finset.mem_insert_of_mem hσ)
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, setIntegral_union₀ _ _
        (hint_hd a haK) (integrableOn_finset_iUnion.2 fun σ hσ ↦ hint_hd σ (hsK σ hσ)),
        ih hsK]
      · rw [AEDisjoint, inter_iUnion₂]
        exact (measure_biUnion_null_iff s.countable_toSet).2 fun σ hσ ↦
          M.volume_inter_halfDiamond_eq_zero haK (hsK σ hσ) fun h ↦ ha (h ▸ hσ)
      · exact (MeasurableSet.biUnion s.countable_toSet fun σ _ ↦ hmeas σ).nullMeasurableSet
  rw [hbi (M.cellFaces K) fun _ h ↦ h]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [integral_congr_ae (hF σ hσ), setIntegral_const]

private lemma sum_faceMeasure_inner_faceCenter_sub_center_mul_outNormal (K : M.Cell)
    (u φ : EuclideanSpace ℝ (Fin d)) :
    ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * ⟪u, M.faceCenter σ - M.center K⟫ *
      ⟪M.outNormal K σ, φ⟫ = M.cellMeasure K * ⟪u, φ⟫ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪u, x - M.center K⟫
  have hg : ContDiff ℝ 1 g :=
    (innerSL ℝ u).contDiff.comp (contDiff_id.sub contDiff_const)
  have hfd : ∀ x, fderiv ℝ g x = innerSL ℝ u := fun x ↦
    ((innerSL ℝ u).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (M.center K))).fderiv
  have hgg := M.setIntegral_cell_fderiv_apply K hg φ
  have hlhs : ∫ x in M.cell K, fderiv ℝ g x φ = M.cellMeasure K * ⟪u, φ⟫ := by
    simp_rw [hfd, innerSL_apply_apply]
    rw [setIntegral_const, smul_eq_mul, M.cellMeasure_def]
  rw [hlhs] at hgg
  rw [hgg]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [M.integral_face_inner_sub_center K σ u, real_inner_comm φ (M.outNormal K σ)]
  ring

end PrivateHelpers

/-! ### 2. Discrete Space and Homogeneous Dirichlet Subspace -/

section DiscreteSpaceAndDirichlet

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Hybrid discrete space $X_{\mathcal{D}} = \mathbb{R}^{\mathcal{M}} \times
\mathbb{R}^{\mathcal{E}}$ pairing cell unknowns `q.1 : M.Cell → ℝ` with face unknowns
`q.2 : M.Face → ℝ`. -/
abbrev DiscreteSpace := (M.Cell → ℝ) × (M.Face → ℝ)

/-- Homogeneous Dirichlet condition on `M.DiscreteSpace`: every exterior face value vanishes. -/
@[expose] def IsDiscreteZeroDir (q : M.DiscreteSpace) : Prop :=
  ∀ σ ∈ M.extFaces, q.2 σ = 0

theorem isDiscreteZeroDir_def (q : M.DiscreteSpace) :
    M.IsDiscreteZeroDir q = ∀ σ ∈ M.extFaces, q.2 σ = 0 := rfl

@[grind =] theorem isDiscreteZeroDir_iff {q : M.DiscreteSpace} :
    M.IsDiscreteZeroDir q ↔ ∀ σ ∈ M.extFaces, q.2 σ = 0 := Iff.rfl

/-- Homogeneous Dirichlet subspace
$X_{\mathcal{D}, 0} = \{q \in X_{\mathcal{D}} \mid \forall \sigma \in \mathcal{E}_{\mathrm{ext}},
\, q_\sigma = 0\}$. -/
@[expose] def zeroDirichletSubspace : Submodule ℝ M.DiscreteSpace where
  carrier := {q : M.DiscreteSpace | M.IsDiscreteZeroDir q}
  zero_mem' σ _ := rfl
  add_mem' {q v} hq hv σ hσ := by
    change q.2 σ + v.2 σ = 0
    rw [hq σ hσ, hv σ hσ, add_zero]
  smul_mem' c {q} hq σ hσ := by
    change c * q.2 σ = 0
    rw [hq σ hσ, mul_zero]

@[simp, grind =] theorem mem_zeroDirichletSubspace_iff {q : M.DiscreteSpace} :
    q ∈ M.zeroDirichletSubspace ↔ M.IsDiscreteZeroDir q := Iff.rfl

end DiscreteSpaceAndDirichlet

/-! ### 3. Consistent Discrete Gradient -/

section ConsistentGradient

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Cellwise consistent discrete gradient
$\overline{\nabla}_K q = \frac{1}{m_K} \sum_{\sigma \in \mathcal{E}_K}
  m_\sigma (q_\sigma - q_K) n_{K\sigma}$. -/
@[expose] def cellConsistentGrad (q : M.DiscreteSpace) (K : M.Cell) : EuclideanSpace ℝ (Fin d) :=
  (M.cellMeasure K)⁻¹ •
    ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ * (q.2 σ - q.1 K)) • M.outNormal K σ

theorem cellConsistentGrad_def (q : M.DiscreteSpace) (K : M.Cell) :
    M.cellConsistentGrad q K = (M.cellMeasure K)⁻¹ •
      ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ * (q.2 σ - q.1 K)) • M.outNormal K σ := rfl

@[simp] theorem cellConsistentGrad_zero (K : M.Cell) :
    M.cellConsistentGrad 0 K = 0 := by
  simp [cellConsistentGrad_def]

theorem cellConsistentGrad_add (q v : M.DiscreteSpace) (K : M.Cell) :
    M.cellConsistentGrad (q + v) K =
      M.cellConsistentGrad q K + M.cellConsistentGrad v K := by
  simp only [cellConsistentGrad_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← smul_add]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← add_smul]
  congr 1
  ring

theorem cellConsistentGrad_sub (q v : M.DiscreteSpace) (K : M.Cell) :
    M.cellConsistentGrad (q - v) K =
      M.cellConsistentGrad q K - M.cellConsistentGrad v K := by
  simp only [cellConsistentGrad_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, ← smul_sub]
  rw [← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← sub_smul]
  congr 1
  ring

theorem cellConsistentGrad_neg (q : M.DiscreteSpace) (K : M.Cell) :
    M.cellConsistentGrad (-q) K = -M.cellConsistentGrad q K := by
  simp only [cellConsistentGrad_def, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← neg_smul]
  congr 1
  ring

theorem cellConsistentGrad_smul (c : ℝ) (q : M.DiscreteSpace) (K : M.Cell) :
    M.cellConsistentGrad (c • q) K = c • M.cellConsistentGrad q K := by
  simp only [cellConsistentGrad_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [smul_comm c (M.cellMeasure K)⁻¹]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

/-- Inner product characterization of `M.cellConsistentGrad`:
$m_K \langle \overline{\nabla}_K q, \phi \rangle = \sum_{\sigma \in \mathcal{E}_K}
  m_\sigma (q_\sigma - q_K) \langle n_{K\sigma}, \phi \rangle$. -/
theorem inner_cellConsistentGrad (q : M.DiscreteSpace) (K : M.Cell)
    (φ : EuclideanSpace ℝ (Fin d)) :
    M.cellMeasure K * ⟪M.cellConsistentGrad q K, φ⟫ =
      ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * (q.2 σ - q.1 K) * ⟪M.outNormal K σ, φ⟫ := by
  rw [cellConsistentGrad_def, real_inner_smul_left, ← mul_assoc,
    mul_inv_cancel₀ (M.cellMeasure_pos K).ne', one_mul, sum_inner]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [real_inner_smul_left, mul_assoc]

/-- Piecewise-constant global consistent discrete gradient
$(\overline{\nabla}_{\mathcal{D}} q)(x) =
  \sum_{K \in \mathcal{M}} \mathbf{1}_K(x)\, \overline{\nabla}_K q$. -/
@[expose] def consistentGrad (q : M.DiscreteSpace) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ K : M.Cell, (M.cell K).indicator (fun _ ↦ M.cellConsistentGrad q K) x

theorem consistentGrad_def (q : M.DiscreteSpace) (x : EuclideanSpace ℝ (Fin d)) :
    M.consistentGrad q x =
      ∑ K : M.Cell, (M.cell K).indicator (fun _ ↦ M.cellConsistentGrad q K) x := rfl

theorem consistentGrad_apply_of_mem (q : M.DiscreteSpace) {K : M.Cell}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell K) :
    M.consistentGrad q x = M.cellConsistentGrad q K :=
  sum_cell_indicator_of_mem M (fun C _ ↦ M.cellConsistentGrad q C) hx

theorem consistentGrad_apply_of_not_mem (q : M.DiscreteSpace)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ K : M.Cell, x ∉ M.cell K) :
    M.consistentGrad q x = 0 :=
  sum_cell_indicator_of_not_mem M (fun C _ ↦ M.cellConsistentGrad q C) hx

@[simp] theorem consistentGrad_zero : M.consistentGrad 0 = 0 := by
  ext x; simp [consistentGrad_def]

theorem consistentGrad_add (q v : M.DiscreteSpace) :
    M.consistentGrad (q + v) = M.consistentGrad q + M.consistentGrad v := by
  funext x
  simp only [consistentGrad_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K <;> simp [hx, M.cellConsistentGrad_add]

theorem consistentGrad_sub (q v : M.DiscreteSpace) :
    M.consistentGrad (q - v) = M.consistentGrad q - M.consistentGrad v := by
  funext x
  simp only [consistentGrad_def, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K <;> simp [hx, M.cellConsistentGrad_sub]

theorem consistentGrad_neg (q : M.DiscreteSpace) :
    M.consistentGrad (-q) = -M.consistentGrad q := by
  funext x
  simp only [consistentGrad_def, Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K <;> simp [hx, M.cellConsistentGrad_neg]

theorem consistentGrad_smul (c : ℝ) (q : M.DiscreteSpace) :
    M.consistentGrad (c • q) = c • M.consistentGrad q := by
  funext x
  simp only [consistentGrad_def, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K <;> simp [hx, M.cellConsistentGrad_smul]

theorem measurable_consistentGrad (q : M.DiscreteSpace) : Measurable (M.consistentGrad q) :=
  Finset.measurable_sum _ fun K _ ↦ measurable_const.indicator (M.measurableSet_cell K)

theorem aestronglyMeasurable_consistentGrad (q : M.DiscreteSpace)
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := by volume_tac) :
    AEStronglyMeasurable (M.consistentGrad q) μ :=
  (M.measurable_consistentGrad q).aestronglyMeasurable

theorem memLp_consistentGrad (q : M.DiscreteSpace) (p : ℝ≥0∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≤ volume) :
    MemLp (M.consistentGrad q) p μ := by
  classical
  have hfn : M.consistentGrad q =
      ∑ K ∈ (Finset.univ : Finset M.Cell),
        (M.cell K).indicator (fun _ ↦ M.cellConsistentGrad q K) := by
    funext x; simp [consistentGrad_def]
  rw [hfn]
  refine Finset.induction_on (Finset.univ : Finset M.Cell) (by simp [MemLp.zero]) ?_
  intro K s hKs ih
  rw [Finset.sum_insert hKs]
  exact (memLp_indicator_const p (M.measurableSet_cell K).nullMeasurableSet
    (M.cellConsistentGrad q K) (Or.inr ((hμ (M.cell K)).trans_lt (cell_measure_lt_top M K)).ne)).add
    ih

theorem integrable_consistentGrad (q : M.DiscreteSpace) :
    Integrable (M.consistentGrad q) volume :=
  memLp_one_iff_integrable.1 (M.memLp_consistentGrad q 1 le_rfl)

theorem setIntegral_cell_consistentGrad_const (q : M.DiscreteSpace) (K : M.Cell)
    (φ : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.cell K, ⟪M.consistentGrad q x, φ⟫ =
      M.cellMeasure K * ⟪M.cellConsistentGrad q K, φ⟫ := by
  rw [setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
    rw [M.consistentGrad_apply_of_mem q hx], setIntegral_const, smul_eq_mul, M.cellMeasure_def]

theorem setIntegral_cell_consistentGrad_inner (q v : M.DiscreteSpace) (K : M.Cell) :
    ∫ x in M.cell K, ⟪M.consistentGrad q x, M.consistentGrad v x⟫ =
      M.cellMeasure K * ⟪M.cellConsistentGrad q K, M.cellConsistentGrad v K⟫ := by
  rw [setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
    rw [M.consistentGrad_apply_of_mem q hx, M.consistentGrad_apply_of_mem v hx],
    setIntegral_const, smul_eq_mul, M.cellMeasure_def]

theorem setIntegral_cell_norm_sq_consistentGrad (q : M.DiscreteSpace) (K : M.Cell) :
    ∫ x in M.cell K, ‖M.consistentGrad q x‖ ^ 2 =
      M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using M.setIntegral_cell_consistentGrad_inner q q K

theorem setIntegral_domain_consistentGrad_inner (q v : M.DiscreteSpace) :
    ∫ x in Ω, ⟪M.consistentGrad q x, M.consistentGrad v x⟫ =
      ∑ K : M.Cell, M.cellMeasure K * ⟪M.cellConsistentGrad q K, M.cellConsistentGrad v K⟫ := by
  have hmem_q := M.memLp_consistentGrad q 2 (Measure.restrict_le_self (s := Ω))
  have hmem_v := M.memLp_consistentGrad v 2 (Measure.restrict_le_self (s := Ω))
  have hint : IntegrableOn (fun x ↦ ⟪M.consistentGrad q x, M.consistentGrad v x⟫) Ω :=
    (hmem_q.norm.integrable_mul hmem_v.norm).mono'
      ((M.aestronglyMeasurable_consistentGrad q _).inner
        (M.aestronglyMeasurable_consistentGrad v _))
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  rw [setIntegral_domain_eq_sum_cell M hint]
  exact Finset.sum_congr rfl fun K _ ↦ M.setIntegral_cell_consistentGrad_inner q v K

theorem setIntegral_domain_norm_sq_consistentGrad (q : M.DiscreteSpace) :
    ∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2 =
      ∑ K : M.Cell, M.cellMeasure K * ‖M.cellConsistentGrad q K‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using M.setIntegral_domain_consistentGrad_inner q q

end ConsistentGradient

/-! ### 4. Half-Diamond Stabilization and Stabilized Gradient -/

section StabilizationAndStabilizedGradient

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Stabilization vector on half-diamond $\Delta_{K\sigma}$:
$S_{K,\sigma}(q) = \frac{\sqrt{d}}{d_{K\sigma}}
  [q_\sigma - q_K - \langle \overline{\nabla}_K q, \overline{x}_\sigma - x_K \rangle]
  n_{K\sigma}$. -/
@[expose] def faceStab (q : M.DiscreteSpace) (K : M.Cell) (σ : M.Face) : EuclideanSpace ℝ (Fin d) :=
  ((Real.sqrt (d : ℝ) / M.distCellFace K σ) *
    (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫)) •
      M.outNormal K σ

theorem faceStab_def (q : M.DiscreteSpace) (K : M.Cell) (σ : M.Face) :
    M.faceStab q K σ = ((Real.sqrt (d : ℝ) / M.distCellFace K σ) *
      (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫)) •
        M.outNormal K σ := rfl

@[simp] theorem faceStab_zero (K : M.Cell) (σ : M.Face) : M.faceStab 0 K σ = 0 := by
  simp [faceStab_def]

theorem faceStab_add (q v : M.DiscreteSpace) (K : M.Cell) (σ : M.Face) :
    M.faceStab (q + v) K σ = M.faceStab q K σ + M.faceStab v K σ := by
  simp only [faceStab_def, M.cellConsistentGrad_add, inner_add_left, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, ← add_smul]
  congr 1; ring

theorem faceStab_sub (q v : M.DiscreteSpace) (K : M.Cell) (σ : M.Face) :
    M.faceStab (q - v) K σ = M.faceStab q K σ - M.faceStab v K σ := by
  simp only [faceStab_def, M.cellConsistentGrad_sub, inner_sub_left, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, ← sub_smul]
  congr 1; ring

theorem faceStab_neg (q : M.DiscreteSpace) (K : M.Cell) (σ : M.Face) :
    M.faceStab (-q) K σ = -M.faceStab q K σ := by
  simp only [faceStab_def, M.cellConsistentGrad_neg, inner_neg_left, Prod.fst_neg, Prod.snd_neg,
    Pi.neg_apply, ← neg_smul]
  congr 1; ring

theorem faceStab_smul (c : ℝ) (q : M.DiscreteSpace) (K : M.Cell) (σ : M.Face) :
    M.faceStab (c • q) K σ = c • M.faceStab q K σ := by
  simp only [faceStab_def, M.cellConsistentGrad_smul, real_inner_smul_left, Prod.smul_fst,
    Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1; ring

theorem inner_faceStab_outNormal (q : M.DiscreteSpace) {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) :
    ⟪M.faceStab q K σ, M.outNormal K σ⟫ = (Real.sqrt (d : ℝ) / M.distCellFace K σ) *
      (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫) := by
  rw [faceStab_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
    M.outNormal_norm K σ hK, one_pow, mul_one]

theorem norm_sq_faceStab (q : M.DiscreteSpace) {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) :
    ‖M.faceStab q K σ‖ ^ 2 = ((d : ℝ) / M.distCellFace K σ ^ 2) *
      (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫) ^ 2 := by
  rw [faceStab_def, norm_smul, M.outNormal_norm K σ hK, mul_one, Real.norm_eq_abs, sq_abs,
    mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

theorem volume_real_halfDiamond_mul_norm_sq_faceStab (q : M.DiscreteSpace)
    {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    volume.real (M.halfDiamond K σ) * ‖M.faceStab q K σ‖ ^ 2 =
      (M.faceMeasure σ / M.distCellFace K σ) *
        (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫) ^ 2 := by
  rw [M.volume_real_halfDiamond hK, M.norm_sq_faceStab q hK]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.dim_pos.ne'
  have hdist : M.distCellFace K σ ≠ 0 := (M.distCellFace_pos hK).ne'
  field_simp

/-- Cellwise stabilization vector field
$S_K(q)(x) = \sum_{\sigma \in \mathcal{E}_K} \mathbf{1}_{\Delta_{K\sigma}}(x)\,
  S_{K,\sigma}(q)$. -/
@[expose] def cellStab (q : M.DiscreteSpace) (K : M.Cell) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ σ ∈ M.cellFaces K, (M.halfDiamond K σ).indicator (fun _ ↦ M.faceStab q K σ) x

theorem cellStab_def (q : M.DiscreteSpace) (K : M.Cell) (x : EuclideanSpace ℝ (Fin d)) :
    M.cellStab q K x =
      ∑ σ ∈ M.cellFaces K, (M.halfDiamond K σ).indicator (fun _ ↦ M.faceStab q K σ) x := rfl

@[simp] theorem cellStab_zero (K : M.Cell) : M.cellStab 0 K = 0 := by
  funext x; simp [cellStab_def]

theorem cellStab_add (q v : M.DiscreteSpace) (K : M.Cell) :
    M.cellStab (q + v) K = M.cellStab q K + M.cellStab v K := by
  funext x
  simp only [cellStab_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hx : x ∈ M.halfDiamond K σ <;> simp [hx, M.faceStab_add]

theorem cellStab_sub (q v : M.DiscreteSpace) (K : M.Cell) :
    M.cellStab (q - v) K = M.cellStab q K - M.cellStab v K := by
  funext x
  simp only [cellStab_def, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hx : x ∈ M.halfDiamond K σ <;> simp [hx, M.faceStab_sub]

theorem cellStab_neg (q : M.DiscreteSpace) (K : M.Cell) :
    M.cellStab (-q) K = -M.cellStab q K := by
  funext x
  simp only [cellStab_def, Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hx : x ∈ M.halfDiamond K σ <;> simp [hx, M.faceStab_neg]

theorem cellStab_smul (c : ℝ) (q : M.DiscreteSpace) (K : M.Cell) :
    M.cellStab (c • q) K = c • M.cellStab q K := by
  funext x
  simp only [cellStab_def, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hx : x ∈ M.halfDiamond K σ <;> simp [hx, M.faceStab_smul]

theorem measurable_cellStab (q : M.DiscreteSpace) (K : M.Cell) : Measurable (M.cellStab q K) :=
  Finset.measurable_sum _ fun σ _ ↦
    measurable_const.indicator (M.isCompact_halfDiamond K σ).measurableSet

theorem aestronglyMeasurable_cellStab (q : M.DiscreteSpace) (K : M.Cell)
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := by volume_tac) :
    AEStronglyMeasurable (M.cellStab q K) μ :=
  (M.measurable_cellStab q K).aestronglyMeasurable

theorem memLp_cellStab (q : M.DiscreteSpace) (K : M.Cell) (p : ℝ≥0∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≤ volume) :
    MemLp (M.cellStab q K) p μ := by
  classical
  have hfn : M.cellStab q K =
      ∑ σ ∈ M.cellFaces K, (M.halfDiamond K σ).indicator (fun _ ↦ M.faceStab q K σ) := by
    funext x; simp [cellStab_def]
  rw [hfn]
  refine Finset.induction_on (M.cellFaces K) (by simp [MemLp.zero]) ?_
  intro σ s hσs ih
  rw [Finset.sum_insert hσs]
  exact (memLp_indicator_const p (M.isCompact_halfDiamond K σ).measurableSet.nullMeasurableSet
    (M.faceStab q K σ) (Or.inr ((hμ (M.halfDiamond K σ)).trans_lt
      (M.isCompact_halfDiamond K σ).measure_lt_top).ne)).add ih

theorem integrableOn_cell_cellStab (q : M.DiscreteSpace) (K : M.Cell) :
    IntegrableOn (M.cellStab q K) (M.cell K) :=
  memLp_one_iff_integrable.1 (M.memLp_cellStab q K 1 Measure.restrict_le_self)

theorem ae_restrict_halfDiamond_cellStab (q : M.DiscreteSpace) {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) :
    ∀ᵐ x ∂volume.restrict (M.halfDiamond K σ), M.cellStab q K x = M.faceStab q K σ := by
  classical
  have hmeas : MeasurableSet (M.halfDiamond K σ) := (M.isCompact_halfDiamond K σ).measurableSet
  have hall : ∀ᵐ x ∂volume.restrict (M.halfDiamond K σ),
      ∀ τ ∈ M.cellFaces K, τ ≠ σ → x ∉ M.halfDiamond K τ :=
    (ae_ball_iff (M.cellFaces K).countable_toSet).2 fun τ hτ ↦ by
      by_cases hne : τ = σ
      · exact Eventually.of_forall fun _ h ↦ absurd hne h
      · rw [ae_restrict_iff' hmeas, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_)
          (M.volume_inter_halfDiamond_eq_zero hK hτ (Ne.symm hne))
        simp only [mem_ofPred_eq, not_imp, not_not] at hx
        exact ⟨hx.1, hx.2.2⟩
  filter_upwards [hall, ae_restrict_mem hmeas] with x hx hmem
  rw [cellStab_def, Finset.sum_eq_single σ]
  · exact indicator_of_mem hmem _
  · intro τ hτ hne; exact indicator_of_notMem (hx τ hτ hne) _
  · intro h; exact absurd hK h

theorem setIntegral_cell_comp_cellStab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (q : M.DiscreteSpace) (K : M.Cell) (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x in M.cell K, g (M.cellStab q K x) =
      ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) • g (M.faceStab q K σ) :=
  (setIntegral_cell_of_ae_halfDiamond M K (F := fun x ↦ g (M.cellStab q K x))
    (f := fun σ ↦ g (M.faceStab q K σ)) fun σ hσ ↦
      (M.ae_restrict_halfDiamond_cellStab q hσ).mono fun _ hx ↦ by rw [hx]).2

theorem setIntegral_cell_inner_cellStab (q v : M.DiscreteSpace) (K : M.Cell) :
    ∫ x in M.cell K, ⟪M.cellStab q K x, M.cellStab v K x⟫ =
      ∑ σ ∈ M.cellFaces K,
        volume.real (M.halfDiamond K σ) * ⟪M.faceStab q K σ, M.faceStab v K σ⟫ := by
  simpa only [smul_eq_mul] using
    (setIntegral_cell_of_ae_halfDiamond M K (F := fun x ↦ ⟪M.cellStab q K x, M.cellStab v K x⟫)
      (f := fun σ ↦ ⟪M.faceStab q K σ, M.faceStab v K σ⟫) fun σ hσ ↦ by
        filter_upwards [M.ae_restrict_halfDiamond_cellStab q hσ,
          M.ae_restrict_halfDiamond_cellStab v hσ] with x hqx hvx
        rw [hqx, hvx]).2

theorem setIntegral_cell_norm_sq_cellStab_halfDiamond (q : M.DiscreteSpace) (K : M.Cell) :
    ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 =
      ∑ σ ∈ M.cellFaces K, volume.real (M.halfDiamond K σ) * ‖M.faceStab q K σ‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using M.setIntegral_cell_inner_cellStab q q K

theorem setIntegral_cell_norm_sq_cellStab (q : M.DiscreteSpace) (K : M.Cell) :
    ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 =
      ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) *
        (q.2 σ - q.1 K - ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫) ^ 2 := by
  rw [M.setIntegral_cell_norm_sq_cellStab_halfDiamond q K]
  exact Finset.sum_congr rfl fun σ hσ ↦ M.volume_real_halfDiamond_mul_norm_sq_faceStab q hσ

/-- Global stabilized HMM discrete gradient
$(\nabla_{\mathcal{D}} q)(x) =
  \sum_{K \in \mathcal{M}} \mathbf{1}_K(x)\, (\overline{\nabla}_K q + S_K(q)(x))$. -/
@[expose] def stabGrad (q : M.DiscreteSpace) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ K : M.Cell, (M.cell K).indicator (fun _ ↦ M.cellConsistentGrad q K + M.cellStab q K x) x

theorem stabGrad_def (q : M.DiscreteSpace) (x : EuclideanSpace ℝ (Fin d)) :
    M.stabGrad q x =
      ∑ K : M.Cell, (M.cell K).indicator
        (fun _ ↦ M.cellConsistentGrad q K + M.cellStab q K x) x := rfl

theorem stabGrad_apply_of_mem (q : M.DiscreteSpace) {K : M.Cell}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell K) :
    M.stabGrad q x = M.cellConsistentGrad q K + M.cellStab q K x :=
  sum_cell_indicator_of_mem M (fun C y ↦ M.cellConsistentGrad q C + M.cellStab q C y) hx

theorem stabGrad_apply_of_not_mem (q : M.DiscreteSpace) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ K : M.Cell, x ∉ M.cell K) : M.stabGrad q x = 0 :=
  sum_cell_indicator_of_not_mem M (fun C y ↦ M.cellConsistentGrad q C + M.cellStab q C y) hx

@[simp] theorem stabGrad_zero : M.stabGrad 0 = 0 := by
  funext x; simp [stabGrad_def]

theorem stabGrad_add (q v : M.DiscreteSpace) :
    M.stabGrad (q + v) = M.stabGrad q + M.stabGrad v := by
  funext x
  simp only [stabGrad_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K
  · simp [hx, M.cellConsistentGrad_add, M.cellStab_add]; abel
  · simp [hx]

theorem stabGrad_sub (q v : M.DiscreteSpace) :
    M.stabGrad (q - v) = M.stabGrad q - M.stabGrad v := by
  funext x
  simp only [stabGrad_def, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K
  · simp [hx, M.cellConsistentGrad_sub, M.cellStab_sub]; abel
  · simp [hx]

theorem stabGrad_neg (q : M.DiscreteSpace) : M.stabGrad (-q) = -M.stabGrad q := by
  funext x
  simp only [stabGrad_def, Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K
  · simp [hx, M.cellConsistentGrad_neg, M.cellStab_neg]; abel
  · simp [hx]

theorem stabGrad_smul (c : ℝ) (q : M.DiscreteSpace) :
    M.stabGrad (c • q) = c • M.stabGrad q := by
  funext x
  simp only [stabGrad_def, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hx : x ∈ M.cell K
  · simp [hx, M.cellConsistentGrad_smul, M.cellStab_smul, smul_add]
  · simp [hx]

theorem measurable_stabGrad (q : M.DiscreteSpace) : Measurable (M.stabGrad q) := by
  change Measurable fun x ↦
    ∑ K : M.Cell, (M.cell K).indicator (fun y ↦ M.cellConsistentGrad q K + M.cellStab q K y) x
  exact Finset.measurable_sum _ fun K _ ↦
    (measurable_const.add (M.measurable_cellStab q K)).indicator (M.measurableSet_cell K)

theorem aestronglyMeasurable_stabGrad (q : M.DiscreteSpace)
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := by volume_tac) :
    AEStronglyMeasurable (M.stabGrad q) μ :=
  (M.measurable_stabGrad q).aestronglyMeasurable

theorem memLp_stabGrad (q : M.DiscreteSpace) (p : ℝ≥0∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≤ volume) :
    MemLp (M.stabGrad q) p μ := by
  classical
  have hfn : M.stabGrad q = ∑ K ∈ (Finset.univ : Finset M.Cell),
      (fun x ↦ (M.cell K).indicator (fun _ ↦ M.cellConsistentGrad q K) x +
        (M.cell K).indicator (M.cellStab q K) x) := by
    funext x
    simp only [stabGrad_def, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro K _
    by_cases hx : x ∈ M.cell K <;> simp [hx]
  rw [hfn]
  refine Finset.induction_on (Finset.univ : Finset M.Cell) (by simp [MemLp.zero]) ?_
  intro K s hKs ih
  rw [Finset.sum_insert hKs]
  have h1 : MemLp ((M.cell K).indicator (fun _ ↦ M.cellConsistentGrad q K)) p μ :=
    memLp_indicator_const p (M.measurableSet_cell K).nullMeasurableSet
      (M.cellConsistentGrad q K) (Or.inr ((hμ (M.cell K)).trans_lt (cell_measure_lt_top M K)).ne)
  have h2 : MemLp ((M.cell K).indicator (M.cellStab q K)) p μ :=
    (M.memLp_cellStab q K p hμ).indicator (M.measurableSet_cell K).nullMeasurableSet
  exact (h1.add h2).add ih

theorem integrable_stabGrad (q : M.DiscreteSpace) : Integrable (M.stabGrad q) volume :=
  memLp_one_iff_integrable.1 (M.memLp_stabGrad q 1 le_rfl)

end StabilizationAndStabilizedGradient

/-! ### 5. Orthogonality of Stabilization and Affine Exactness -/

section OrthogonalityAndAffineExactness

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Cellwise $L^2$-orthogonality of the stabilization field `M.cellStab q K` against any
constant vector `φ`: $\int_K \langle S_K(q)(x), \phi \rangle \, dx = 0$. -/
theorem integral_cell_cellStab_inner_eq_zero (q : M.DiscreteSpace) (K : M.Cell)
    (φ : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.cell K, ⟪M.cellStab q K x, φ⟫ = 0 := by
  rw [M.setIntegral_cell_comp_cellStab q K (fun w ↦ ⟪w, φ⟫)]
  have hsum : ∑ σ ∈ M.cellFaces K,
      volume.real (M.halfDiamond K σ) * ⟪M.faceStab q K σ, φ⟫ =
      (Real.sqrt (d : ℝ) / (d : ℝ)) *
        ((∑ σ ∈ M.cellFaces K,
            M.faceMeasure σ * (q.2 σ - q.1 K) * ⟪M.outNormal K σ, φ⟫) -
          ∑ σ ∈ M.cellFaces K,
            M.faceMeasure σ * ⟪M.cellConsistentGrad q K, M.faceCenter σ - M.center K⟫ *
              ⟪M.outNormal K σ, φ⟫) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [M.volume_real_halfDiamond hσ, faceStab_def, real_inner_smul_left]
    have hdist : M.distCellFace K σ ≠ 0 := (M.distCellFace_pos hσ).ne'
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M.dim_pos.ne'
    field_simp
  simpa only [smul_eq_mul] using hsum.trans <| by
    rw [← M.inner_cellConsistentGrad q K φ,
      sum_faceMeasure_inner_faceCenter_sub_center_mul_outNormal, sub_self, mul_zero]

/-- Testing `M.stabGrad q` against a constant vector `φ` on cell `K` recovers the consistent
gradient pairing `M.cellMeasure K * ⟪M.cellConsistentGrad q K, φ⟫`. -/
theorem integral_cell_stabGrad_const (q : M.DiscreteSpace) (K : M.Cell)
    (φ : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.cell K, ⟪M.stabGrad q x, φ⟫ = M.cellMeasure K * ⟪M.cellConsistentGrad q K, φ⟫ := by
  rw [setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
    rw [M.stabGrad_apply_of_mem q hx, inner_add_left]]
  have h1 : IntegrableOn (fun _ ↦ ⟪M.cellConsistentGrad q K, φ⟫) (M.cell K) :=
    integrableOn_const (cell_measure_lt_top M K).ne
  have h2 : IntegrableOn (fun x ↦ ⟪M.cellStab q K x, φ⟫) (M.cell K) := by
    have hcomp := (innerSL ℝ φ).integrable_comp (M.integrableOn_cell_cellStab q K)
    rw [IntegrableOn]
    simpa only [innerSL_apply_apply, real_inner_comm φ] using hcomp
  change (∫ x in M.cell K, ⟪M.cellConsistentGrad q K, φ⟫ + ⟪M.cellStab q K x, φ⟫) = _
  rw [integral_add h1 h2, setIntegral_const, smul_eq_mul, M.cellMeasure_def,
    M.integral_cell_cellStab_inner_eq_zero q K φ, add_zero]

/-- Symmetric linear map version of `M.integral_cell_stabGrad_const`:
$\int_K \langle \Lambda \nabla_{\mathcal{D}} q, \phi \rangle\, dx
  = m_K \langle \Lambda \overline{\nabla}_K q, \phi \rangle$. -/
theorem integral_cell_symm_stabGrad_const (q : M.DiscreteSpace) (K : M.Cell)
    {Λ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (hΛ : Λ.IsSymmetric)
    (φ : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.cell K, ⟪Λ (M.stabGrad q x), φ⟫ =
      M.cellMeasure K * ⟪Λ (M.cellConsistentGrad q K), φ⟫ := by
  simp_rw [hΛ _ φ]
  exact M.integral_cell_stabGrad_const q K (Λ φ)

/-- Symmetric diffusion tensor splitting on cell `K`:
$\int_K \langle \Lambda \nabla_{\mathcal{D}} q, \nabla_{\mathcal{D}} v \rangle\, dx
  = m_K \langle \Lambda \overline{\nabla}_K q, \overline{\nabla}_K v \rangle
    + \int_K \langle \Lambda S_K(q), S_K(v) \rangle\, dx$. -/
theorem integral_cell_symm_stabGrad_inner (q v : M.DiscreteSpace) (K : M.Cell)
    {Λ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (hΛ : Λ.IsSymmetric) :
    ∫ x in M.cell K, ⟪Λ (M.stabGrad q x), M.stabGrad v x⟫ =
      M.cellMeasure K * ⟪Λ (M.cellConsistentGrad q K), M.cellConsistentGrad v K⟫ +
        ∫ x in M.cell K, ⟪Λ (M.cellStab q K x), M.cellStab v K x⟫ := by
  have hint_c : IntegrableOn (fun x ↦ ⟪Λ (M.stabGrad q x), M.cellConsistentGrad v K⟫)
      (M.cell K) := by
    simp_rw [hΛ _ (M.cellConsistentGrad v K)]
    have hcomp := (innerSL ℝ (Λ (M.cellConsistentGrad v K))).integrable_comp
      ((M.integrable_stabGrad q).integrableOn (s := M.cell K))
    rw [IntegrableOn]
    simpa only [innerSL_apply_apply, real_inner_comm (Λ (M.cellConsistentGrad v K))] using hcomp
  have hint_cross : IntegrableOn (fun x ↦ ⟪Λ (M.cellConsistentGrad q K), M.cellStab v K x⟫)
      (M.cell K) := by
    have hcomp := (innerSL ℝ (Λ (M.cellConsistentGrad q K))).integrable_comp
      (M.integrableOn_cell_cellStab v K)
    rw [IntegrableOn]
    simpa only [innerSL_apply_apply] using hcomp
  have hss := setIntegral_cell_of_ae_halfDiamond M K
    (F := fun x ↦ ⟪Λ (M.cellStab q K x), M.cellStab v K x⟫)
    (f := fun σ ↦ ⟪Λ (M.faceStab q K σ), M.faceStab v K σ⟫) fun σ hσ ↦ by
      filter_upwards [M.ae_restrict_halfDiamond_cellStab q hσ,
        M.ae_restrict_halfDiamond_cellStab v hσ] with x hqx hvx
      rw [hqx, hvx]
  have hint_s : IntegrableOn (fun x ↦ ⟪Λ (M.stabGrad q x), M.cellStab v K x⟫) (M.cell K) := by
    refine (hint_cross.add hss.1).congr_fun (fun x hx ↦ ?_) (M.measurableSet_cell K)
    change ⟪Λ (M.cellConsistentGrad q K), M.cellStab v K x⟫ +
        ⟪Λ (M.cellStab q K x), M.cellStab v K x⟫ = _
    rw [M.stabGrad_apply_of_mem q hx, map_add, inner_add_left]
  rw [setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
      rw [M.stabGrad_apply_of_mem v hx, inner_add_right]]
  change (∫ x in M.cell K,
    ⟪Λ (M.stabGrad q x), M.cellConsistentGrad v K⟫ + ⟪Λ (M.stabGrad q x), M.cellStab v K x⟫) = _
  rw [integral_add hint_c hint_s, M.integral_cell_symm_stabGrad_const q K hΛ]
  congr 1
  rw [setIntegral_congr_fun (M.measurableSet_cell K) fun x hx ↦ by
    rw [M.stabGrad_apply_of_mem q hx, map_add, inner_add_left]]
  change (∫ x in M.cell K,
    ⟪Λ (M.cellConsistentGrad q K), M.cellStab v K x⟫ + ⟪Λ (M.cellStab q K x), M.cellStab v K x⟫) = _
  rw [integral_add hint_cross hss.1]
  have hzero : ∫ x in M.cell K, ⟪Λ (M.cellConsistentGrad q K), M.cellStab v K x⟫ = 0 := by
    rw [show (fun x ↦ ⟪Λ (M.cellConsistentGrad q K), M.cellStab v K x⟫) =
        fun x ↦ ⟪M.cellStab v K x, Λ (M.cellConsistentGrad q K)⟫ from
      funext fun x ↦ real_inner_comm _ _]
    exact M.integral_cell_cellStab_inner_eq_zero v K (Λ (M.cellConsistentGrad q K))
  rw [hzero, zero_add]

/-- Euclidean inner product splitting on cell `K`:
$\int_K \langle \nabla_{\mathcal{D}} q, \nabla_{\mathcal{D}} v \rangle\, dx
  = m_K \langle \overline{\nabla}_K q, \overline{\nabla}_K v \rangle
    + \int_K \langle S_K(q), S_K(v) \rangle\, dx$. -/
theorem integral_cell_stabGrad_inner (q v : M.DiscreteSpace) (K : M.Cell) :
    ∫ x in M.cell K, ⟪M.stabGrad q x, M.stabGrad v x⟫ =
      M.cellMeasure K * ⟪M.cellConsistentGrad q K, M.cellConsistentGrad v K⟫ +
        ∫ x in M.cell K, ⟪M.cellStab q K x, M.cellStab v K x⟫ :=
  M.integral_cell_symm_stabGrad_inner q v K LinearMap.IsSymmetric.id

/-- Global $L^2(\Omega)$ Pythagoras identity for the stabilized discrete gradient:
$\int_\Omega |\nabla_{\mathcal{D}} q(x)|^2\, dx
  = \int_\Omega |\overline{\nabla}_{\mathcal{D}} q(x)|^2\, dx
    + \sum_{K \in \mathcal{M}} \int_K |S_K(q)(x)|^2\, dx$. -/
theorem setIntegral_domain_norm_sq_stabGrad (q : M.DiscreteSpace) :
    ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 =
      (∫ x in Ω, ‖M.consistentGrad q x‖ ^ 2) +
        ∑ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 := by
  have hint : IntegrableOn (fun x ↦ ‖M.stabGrad q x‖ ^ 2) Ω :=
    (M.memLp_stabGrad q 2 (Measure.restrict_le_self (s := Ω))).norm.integrable_sq
  rw [setIntegral_domain_eq_sum_cell M hint]
  simp_rw [← real_inner_self_eq_norm_sq, M.integral_cell_stabGrad_inner q q,
    Finset.sum_add_distrib, real_inner_self_eq_norm_sq,
    M.setIntegral_domain_norm_sq_consistentGrad q]

/-- Affine exactness of `M.cellConsistentGrad` on any cell `K`: sampling
$A(x) = a_0 + \langle \xi, x \rangle$ at cell centers and face barycenters recovers
$\overline{\nabla}_K q = \xi$. -/
theorem cellConsistentGrad_affine (a₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (K : M.Cell) :
    M.cellConsistentGrad (fun C ↦ a₀ + ⟪ξ, M.center C⟫, fun σ ↦ a₀ + ⟪ξ, M.faceCenter σ⟫) K =
      ξ := by
  refine ext_inner_right ℝ fun φ ↦ ?_
  apply mul_left_cancel₀ (M.cellMeasure_pos K).ne'
  rw [M.inner_cellConsistentGrad]
  have hdiff : ∀ σ : M.Face,
      (a₀ + ⟪ξ, M.faceCenter σ⟫) - (a₀ + ⟪ξ, M.center K⟫) =
        ⟪ξ, M.faceCenter σ - M.center K⟫ := fun σ ↦ by
    rw [inner_sub_right]; ring
  simp_rw [hdiff]
  exact sum_faceMeasure_inner_faceCenter_sub_center_mul_outNormal M K ξ φ

/-- Affine exactness of `M.faceStab`: the stabilization vanishes on every face for affine data
$A(x) = a_0 + \langle \xi, x \rangle$. -/
theorem faceStab_affine (a₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (K : M.Cell) (σ : M.Face) :
    M.faceStab (fun C ↦ a₀ + ⟪ξ, M.center C⟫, fun τ ↦ a₀ + ⟪ξ, M.faceCenter τ⟫) K σ = 0 := by
  rw [faceStab_def, M.cellConsistentGrad_affine a₀ ξ K, inner_sub_right]
  have hzero :
      a₀ + ⟪ξ, M.faceCenter σ⟫ - (a₀ + ⟪ξ, M.center K⟫) -
        (⟪ξ, M.faceCenter σ⟫ - ⟪ξ, M.center K⟫) = 0 := by ring
  rw [hzero, mul_zero, zero_smul]

/-- Affine exactness of `M.cellStab`: the cellwise stabilization field vanishes everywhere for
affine data $A(x) = a_0 + \langle \xi, x \rangle$. -/
theorem cellStab_affine (a₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (K : M.Cell)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.cellStab (fun C ↦ a₀ + ⟪ξ, M.center C⟫, fun σ ↦ a₀ + ⟪ξ, M.faceCenter σ⟫) K x = 0 := by
  simp [cellStab_def, M.faceStab_affine a₀ ξ K]

/-- Affine exactness of `M.stabGrad` on every cell `K`: for $x \in K$,
$\nabla_{\mathcal{D}} q(x) = \xi$ when $q$ samples $A(x) = a_0 + \langle \xi, x \rangle$. -/
theorem stabGrad_affine (a₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) {K : M.Cell}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell K) :
    M.stabGrad (fun C ↦ a₀ + ⟪ξ, M.center C⟫, fun σ ↦ a₀ + ⟪ξ, M.faceCenter σ⟫) x = ξ := by
  rw [M.stabGrad_apply_of_mem _ hx, M.cellConsistentGrad_affine a₀ ξ K,
    M.cellStab_affine a₀ ξ K x, add_zero]

theorem stabGrad_affine_ae (a₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ x ∂volume.restrict Ω,
      M.stabGrad (fun C ↦ a₀ + ⟪ξ, M.center C⟫, fun σ ↦ a₀ + ⟪ξ, M.faceCenter σ⟫) x = ξ := by
  have hsub : {x | M.stabGrad (fun C ↦ a₀ + ⟪ξ, M.center C⟫,
      fun σ ↦ a₀ + ⟪ξ, M.faceCenter σ⟫) x ≠ ξ} ⊆ (⋃ K : M.Cell, M.cell K)ᶜ := by
    intro x hne hU
    obtain ⟨K, hxK⟩ := mem_iUnion.1 hU
    exact hne (M.stabGrad_affine a₀ ξ hxK)
  have hnull : (volume.restrict Ω) (⋃ K : M.Cell, M.cell K)ᶜ = 0 := by
    rw [Measure.restrict_apply (MeasurableSet.iUnion M.measurableSet_cell).compl, inter_comm]
    exact (ae_eq_set.1 M.ae_eq_iUnion_cell).2
  rw [ae_iff]
  exact measure_mono_null hsub hnull

end OrthogonalityAndAffineExactness

end PolytopalMesh

/-! ### 6. Non-Vacuity Witnesses on the 2D Non-Uniform Cartesian Mesh -/

section Witness

private def cartesianWitness2D : PolytopalMesh.{0, 0} 2 TPFA.cartesianWitness2D.domain :=
  toHybridPolytopalMesh TPFA.cartesianWitness2D

/-- Concrete affine exactness check on `cartesianWitness2D` for an arbitrary affine function
$A(x) = a_0 + \langle \xi, x \rangle$ evaluated at cell centers and face barycenters. -/
private theorem cartesianWitness2D_affine_exact (a₀ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (K : cartesianWitness2D.Cell) :
    cartesianWitness2D.cellConsistentGrad
        (fun C ↦ a₀ + ⟪ξ, cartesianWitness2D.center C⟫,
         fun σ ↦ a₀ + ⟪ξ, cartesianWitness2D.faceCenter σ⟫) K = ξ ∧
      (∀ σ : cartesianWitness2D.Face,
        cartesianWitness2D.faceStab
          (fun C ↦ a₀ + ⟪ξ, cartesianWitness2D.center C⟫,
           fun τ ↦ a₀ + ⟪ξ, cartesianWitness2D.faceCenter τ⟫) K σ = 0) ∧
      cartesianWitness2D.stabGrad
        (fun C ↦ a₀ + ⟪ξ, cartesianWitness2D.center C⟫,
         fun σ ↦ a₀ + ⟪ξ, cartesianWitness2D.faceCenter σ⟫)
        (cartesianWitness2D.center K) = ξ :=
  ⟨cartesianWitness2D.cellConsistentGrad_affine a₀ ξ K,
   cartesianWitness2D.faceStab_affine a₀ ξ K,
   cartesianWitness2D.stabGrad_affine a₀ ξ (cartesianWitness2D.center_mem K)⟩

/-- Non-vacuity witness on any `PolytopalMesh`: `(fun _ ↦ 1, fun _ ↦ 0)` is nontrivial, satisfies
homogeneous Dirichlet boundary conditions, has vanishing consistent gradient (by Gauss--Green on
the constant function `1`), and has strictly positive stabilized gradient $L^2$-norm. -/
theorem PolytopalMesh.exists_nontrivial_zeroDir_stabGrad_pos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) :
    ∃ q : M.DiscreteSpace,
      q ≠ 0 ∧ M.IsDiscreteZeroDir q ∧ 0 < ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 := by
  let q : M.DiscreteSpace := (fun _ ↦ 1, fun _ ↦ 0)
  obtain ⟨K₀⟩ := M.cellNonempty
  have hq_ne : q ≠ 0 := fun h ↦ by
    have hval := congrFun (congrArg Prod.fst h) K₀
    exact one_ne_zero hval
  have hq_dir : M.IsDiscreteZeroDir q := fun _ _ ↦ rfl
  have hcg_zero : ∀ K : M.Cell, M.cellConsistentGrad q K = 0 := fun K ↦ by
    refine ext_inner_right ℝ fun φ ↦ ?_
    apply mul_left_cancel₀ (M.cellMeasure_pos K).ne'
    rw [M.inner_cellConsistentGrad, inner_zero_left, mul_zero]
    have hgg := M.setIntegral_cell_fderiv_apply K (g := fun _ ↦ (1 : ℝ)) contDiff_const φ
    have hlhs : ∫ x in M.cell K, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x φ = 0 := by
      simp
    rw [hlhs] at hgg
    have hface : ∀ σ : M.Face, ∫ _ in M.face σ, (1 : ℝ) ∂μHE[d - 1] = M.faceMeasure σ := fun σ ↦ by
      rw [setIntegral_const, smul_eq_mul, mul_one, M.faceMeasure_def]
    simp_rw [hface] at hgg
    calc ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * (q.2 σ - q.1 K) * ⟪M.outNormal K σ, φ⟫
        = -(∑ σ ∈ M.cellFaces K, ⟪φ, M.outNormal K σ⟫ * M.faceMeasure σ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          dsimp [q]; rw [real_inner_comm φ (M.outNormal K σ)]; ring
      _ = 0 := by rw [← hgg, neg_zero]
  have hstab_pos : 0 < ∫ x in Ω, ‖M.stabGrad q x‖ ^ 2 := by
    rw [M.setIntegral_domain_norm_sq_stabGrad q]
    have hcell_pos : 0 < ∫ x in M.cell K₀, ‖M.cellStab q K₀ x‖ ^ 2 := by
      rw [M.setIntegral_cell_norm_sq_cellStab q K₀]
      obtain ⟨σ₀, hσ₀⟩ := M.cellFaces_nonempty K₀
      have hterm_pos : 0 < (M.faceMeasure σ₀ / M.distCellFace K₀ σ₀) *
          (q.2 σ₀ - q.1 K₀ -
            ⟪M.cellConsistentGrad q K₀, M.faceCenter σ₀ - M.center K₀⟫) ^ 2 := by
        rw [hcg_zero K₀, inner_zero_left]
        have h1 : (q.2 σ₀ - q.1 K₀ - 0) ^ 2 = 1 := by dsimp [q]; norm_num
        rw [h1, mul_one]
        exact div_pos (M.faceMeasure_pos σ₀) (M.distCellFace_pos hσ₀)
      refine hterm_pos.trans_le ?_
      exact Finset.single_le_sum (s := M.cellFaces K₀)
        (f := fun σ : M.Face ↦ (M.faceMeasure σ / M.distCellFace K₀ σ) *
          (q.2 σ - q.1 K₀ - ⟪M.cellConsistentGrad q K₀, M.faceCenter σ - M.center K₀⟫) ^ 2)
        (fun σ hσ ↦ mul_nonneg (div_nonneg (M.faceMeasure_pos σ).le
          (M.distCellFace_pos hσ).le) (sq_nonneg _)) hσ₀
    have hsum_pos : 0 < ∑ K : M.Cell, ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2 := by
      refine hcell_pos.trans_le ?_
      exact Finset.single_le_sum (s := (Finset.univ : Finset M.Cell))
        (f := fun K : M.Cell ↦ ∫ x in M.cell K, ‖M.cellStab q K x‖ ^ 2)
        (fun K _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ K₀)
    exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) hsum_pos
  exact ⟨q, hq_ne, hq_dir, hstab_pos⟩

/-- Non-vacuity witness on `cartesianWitness2D`: there exists a nontrivial discrete function `q`
satisfying homogeneous Dirichlet boundary conditions with strictly positive stabilized gradient
norm. -/
private theorem exists_nontrivial_zeroDir_stabGrad_pos_cartesianWitness2D :
    ∃ q : cartesianWitness2D.DiscreteSpace,
      q ≠ 0 ∧ cartesianWitness2D.IsDiscreteZeroDir q ∧
        0 < ∫ x in TPFA.cartesianWitness2D.domain, ‖cartesianWitness2D.stabGrad q x‖ ^ 2 :=
  cartesianWitness2D.exists_nontrivial_zeroDir_stabGrad_pos

end Witness

end PaperLib.NumericalAnalysis.HybridMimetic
