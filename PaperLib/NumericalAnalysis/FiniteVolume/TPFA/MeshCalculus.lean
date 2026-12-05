/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.Mesh

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Cellwise Gauss--Green, Subdomain Adaptation, and Discrete Summation by Parts

Develops the calculus and discrete algebraic identities on admissible TPFA polyhedral meshes
(`PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh`):

* Cellwise Gauss--Green divergence bridge for $C^1$ vector fields and scalar directional
  derivatives (`setIntegral_cell_trace_fderiv`, `setIntegral_cell_fderiv_apply`).
* Subdomain adaptation and weighted harmonic face permeabilities (`IsAdaptedToSubdomains`,
  `subIdx`, `subCells`, `interfaceFaces`, `subFaces`, `edgePerm`, `subPerm`,
  `edgePerm_subPerm_of_mem_subFaces`, `edgePerm_pos`).
* Discrete summation by parts for conservative fluxes (homogeneous and inhomogeneous Dirichlet
  traces) and the TPFA discrete energy identity (`sum_cell_flux_mul_eq_sum_face`,
  `sum_cell_flux_mul_eq_sum_face_inhomog`, `sum_cell_tpfa_flux_mul_eq_sum_face`).

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_cell_trace_fderiv`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_cell_fderiv_apply`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.IsAdaptedToSubdomains`, `AdmissibleMesh.subIdx`,
  `AdmissibleMesh.subCells`, `AdmissibleMesh.interfaceFaces`, `AdmissibleMesh.subFaces`,
  `AdmissibleMesh.edgePerm`, `AdmissibleMesh.subPerm`,
  `AdmissibleMesh.edgePerm_subPerm_of_mem_subFaces`, `AdmissibleMesh.edgePerm_pos`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.sum_cell_flux_mul_eq_sum_face`,
  `AdmissibleMesh.sum_cell_flux_mul_eq_sum_face_inhomog`,
  `AdmissibleMesh.sum_cell_tpfa_flux_mul_eq_sum_face`
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti
open scoped RealInnerProductSpace

namespace PaperLib.NumericalAnalysis.TPFA

namespace AdmissibleMesh

/-! ### 1. Cellwise Gauss--Green Divergence Bridge -/

section GaussGreen

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Cellwise Gauss--Green divergence theorem for vector fields `Φ ∈ C¹(ℝ^d; ℝ^d)`:
$\int_K \mathrm{div}\,\Phi(x)\,dx
  = \sum_{\sigma \in \mathcal{E}_K} \int_\sigma \langle \Phi(y), n_{K\sigma}\rangle\,
    d\mathcal{H}^{d-1}(y)$. -/
theorem setIntegral_cell_trace_fderiv (K : M.Cell)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in M.cell K, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
    ∑ σ ∈ M.cellFaces K, ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
  classical
  obtain ⟨ι, _, ν, c, hν, hdist, hcell⟩ := M.cell_polyhedral K
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv hν hdist c
    (hcell ▸ M.cell_isBounded K) hΦ
  rw [← hcell, finrank_euclideanSpace_fin] at hgg; rw [hgg]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
  choose fIdx hfIdx using fun σ (hK : σ ∈ M.cellFaces K) ↦
    M.exists_polyhedronFacet_of_mem_cellFaces hK hν hdist hcell
  let F_of (i : ι) := (M.cellFaces K).filter (fun σ ↦ M.outNormal K σ = ν i)
  have hfacet_ae (i : ι) :
      polyhedronFacet ν c i =ᵐ[μHE[d - 1]] ⋃ σ ∈ F_of i, M.face σ := by
    have hsub1 : (⋃ σ ∈ F_of i, M.face σ) ⊆ polyhedronFacet ν c i :=
      iUnion₂_subset fun σ hσ ↦ by
        rw [Finset.mem_filter] at hσ
        exact (by_contra fun hne ↦ hdist hne ((hfIdx σ hσ.1).1.symm.trans hσ.2) :
          fIdx σ hσ.1 = i) ▸ (hfIdx σ hσ.1).2
    refine ae_eq_set.2 ⟨measure_mono_null (t := polyhedronRidgeLocus ν c) (fun x hx ↦ ?_)
        (hdim ▸ euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c),
      by rw [sdiff_eq_empty.2 hsub1, measure_empty]⟩
    obtain ⟨σ, hσK, hxσ⟩ := mem_iUnion₂.1 (M.frontier_cell_eq K ▸ hcell ▸ hx.1.1)
    have hne : fIdx σ hσK ≠ i := fun heq ↦
      hx.2 (mem_biUnion (Finset.mem_filter.2 ⟨hσK, heq ▸ (hfIdx σ hσK).1⟩) hxσ)
    exact mem_polyhedronRidgeLocus_iff.2
      ⟨fIdx σ hσK, i, hne.symm, ⟨hx.1.1, ((hfIdx σ hσK).2 hxσ).2⟩, hx.1.2⟩
  have hsum_i (i : ι) : ∫ y in polyhedronFacet ν c i, ⟪Φ y, ν i⟫ ∂μHE[d - 1] =
      ∑ σ ∈ F_of i, ∫ y in M.face σ, ⟪Φ y, M.outNormal K σ⟫ ∂μHE[d - 1] := by
    rw [setIntegral_congr_set (hfacet_ae i)]
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪Φ y, ν i⟫ :=
      hΦ.continuous.inner continuous_const
    have hint (σ : M.Face) : IntegrableOn (fun y ↦ ⟪Φ y, ν i⟫) (M.face σ) μHE[d - 1] :=
      let ⟨_, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hcont.continuousOn
      Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
        hcont.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face σ)).mono hC)
    have hbi (s : Finset M.Face) :
        ∫ y in ⋃ σ ∈ s, M.face σ, ⟪Φ y, ν i⟫ ∂μHE[d - 1] =
          ∑ σ ∈ s, ∫ y in M.face σ, ⟪Φ y, ν i⟫ ∂μHE[d - 1] := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, setIntegral_union₀ _ _ (hint a)
          (integrableOn_finset_iUnion.2 fun σ _ ↦ hint σ), ih]
        · rw [AEDisjoint, inter_iUnion₂]
          exact (measure_biUnion_null_iff s.countable_toSet).2 fun σ hσ ↦
            M.face_pairwise_null fun h ↦ ha (h ▸ hσ)
        · exact (MeasurableSet.biUnion s.countable_toSet
            fun σ _ ↦ M.measurableSet_face σ).nullMeasurableSet
    rw [hbi]; exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.1 hσ).2]
  simp_rw [hsum_i]; obtain ⟨σ₀, hσ₀⟩ := M.cellFaces_nonempty K
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun σ ↦ if h : σ ∈ M.cellFaces K then fIdx σ h else fIdx σ₀ hσ₀)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr (by
    ext σ; simp only [F_of, Finset.mem_filter]
    refine ⟨fun ⟨hσK, hνeq⟩ ↦ ⟨hσK, ?_⟩,
      fun ⟨hσK, hfi⟩ ↦ ⟨hσK, (dite_eq_left hσK ▸ hfi) ▸ (hfIdx σ hσK).1⟩⟩
    rw [dite_eq_left hσK]
    exact by_contra fun hne ↦ hdist hne ((hfIdx σ hσK).1.symm.trans hνeq)) fun _ _ ↦ rfl

/-- Scalar directional cellwise Gauss--Green theorem for `g ∈ C¹(ℝ^d; ℝ)` and `v ∈ ℝ^d`:
$\int_K Dg(x)(v)\,dx
  = \sum_{\sigma \in \mathcal{E}_K} \langle v, n_{K\sigma}\rangle
    \int_\sigma g(y)\,d\mathcal{H}^{d-1}(y)$. -/
theorem setIntegral_cell_fderiv_apply (K : M.Cell) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x in M.cell K, fderiv ℝ g x v =
      ∑ σ ∈ M.cellFaces K,
        ⟪v, M.outNormal K σ⟫ * ∫ y in M.face σ, g y ∂μHE[d - 1] := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ g x • v
  have hdiv := M.setIntegral_cell_trace_fderiv K (Φ := Φ) (hg.smul contDiff_const)
  have hlhs (x) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      fderiv ℝ g x v := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    rw [((hg.differentiable one_ne_zero x).hasFDerivAt.smul_const v).fderiv,
      LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
    conv_rhs => rw [← b.sum_repr' v, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hlhs] at hdiv; rw [hdiv]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp_rw [Φ, real_inner_smul_left, mul_comm _ ⟪v, M.outNormal K σ⟫, integral_const_mul]

end GaussGreen

/-! ### 2. Subdomain Adaptation, Edge Permeabilities, and Summation by Parts -/

section SubdomainsAndSBP

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Mesh `M` is adapted to a family of subdomains `Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))`
if every cell lies in a unique subdomain. -/
@[expose]
def IsAdaptedToSubdomains {ι : Type*} (Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ K : M.Cell, ∃! i : ι, M.cell K ⊆ Ωsub i

@[grind =]
theorem isAdaptedToSubdomains_iff {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))} :
    M.IsAdaptedToSubdomains Ωsub ↔ ∀ K : M.Cell, ∃! i : ι, M.cell K ⊆ Ωsub i := Iff.rfl

/-- The unique subdomain index `i(K)` containing `M.cell K`. -/
@[expose]
def subIdx {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (K : M.Cell) : ι := (hadapt K).choose

theorem cell_subset_subIdx {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (K : M.Cell) :
    M.cell K ⊆ Ωsub (M.subIdx hadapt K) := (hadapt K).choose_spec.1

theorem subIdx_eq_of_subset {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) {K : M.Cell} {i : ι} (hsub : M.cell K ⊆ Ωsub i) :
    M.subIdx hadapt K = i := ((hadapt K).choose_spec.2 i hsub).symm

/-- Subdomain cells $\mathcal{T}_i = \{K \in \mathcal{T} \mid i(K) = i\}$. -/
@[expose]
def subCells {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (i : ι) : Finset M.Cell :=
  @Finset.filter M.Cell (fun K ↦ M.subIdx hadapt K = i) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_subCells_iff {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) {i : ι} {K : M.Cell} :
    K ∈ M.subCells hadapt i ↔ M.subIdx hadapt K = i := by
  simp [subCells]

/-- Interface faces $\mathcal{E}_\Gamma$: internal faces separating cells in different
subdomains. -/
@[expose]
def interfaceFaces {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) : Finset M.Face :=
  @Finset.filter M.Face (fun σ ↦ σ ∈ M.intFaces ∧ ∃ K L : M.Cell, σ ∈ M.cellFaces K ∧
      σ ∈ M.cellFaces L ∧ M.subIdx hadapt K ≠ M.subIdx hadapt L)
    (Classical.decPred _) Finset.univ

/-- Faces associated with subdomain `i` only:
$\mathcal{E}_i = \bigl(\bigcup_{K \in \mathcal{T}_i} \mathcal{E}_K\bigr)
\setminus \mathcal{E}_\Gamma$. -/
@[expose]
def subFaces {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (i : ι) : Finset M.Face := by
  classical exact (M.subCells hadapt i).biUnion M.cellFaces \ M.interfaceFaces hadapt

/-- Harmonic face permeability $\lambda_\sigma$:
equals $\frac{\lambda_K \lambda_L d_\sigma}{\lambda_K d_{L\sigma} + \lambda_L d_{K\sigma}}$
on internal faces `σ = K|L` and $\lambda_K$ on boundary faces. -/
@[expose]
def edgePerm (lam : M.Cell → ℝ) (σ : M.Face) : ℝ := by
  classical
  exact if h : σ ∈ M.intFaces then
    let K := (M.intFaces_spec σ h).choose
    let L := (M.intFaces_spec σ h).choose_spec.choose
    lam K * lam L * M.distFace σ / (lam K * M.distCellFace L σ + lam L * M.distCellFace K σ)
  else lam (M.faceCell σ)

/-- On an internal face `σ` separating `K ≠ L`, `M.edgePerm lam σ` equals the symmetric harmonic
average weighted by `(distCellFace K σ, distCellFace L σ)`. -/
theorem edgePerm_int (lam : M.Cell → ℝ) {σ : M.Face} (hσ : σ ∈ M.intFaces) {K L : M.Cell}
    (hKL : K ≠ L) (hK : σ ∈ M.cellFaces K) (hL : σ ∈ M.cellFaces L) :
    M.edgePerm lam σ =
      lam K * lam L * M.distFace σ /
        (lam K * M.distCellFace L σ + lam L * M.distCellFace K σ) := by
  classical
  unfold edgePerm; rw [dite_eq_left_of_eq_true (eq_true hσ)]
  set hspec := (M.intFaces_spec σ hσ).choose_spec.choose_spec
  rcases (hspec.2.1 K).1 hK with rfl | rfl <;> rcases (hspec.2.1 L).1 hL with rfl | rfl <;>
    first | exact absurd rfl hKL | rfl | ring

/-- On a boundary face `σ ∉ M.intFaces` of cell `K`, `M.edgePerm lam σ = lam K`. -/
theorem edgePerm_ext (lam : M.Cell → ℝ) {σ : M.Face} (hσ : σ ∉ M.intFaces) {K : M.Cell}
    (hK : σ ∈ M.cellFaces K) : M.edgePerm lam σ = lam K := by
  classical
  unfold edgePerm; rw [dite_eq_right_of_eq_false (eq_false hσ)]
  have hfc : M.faceCell σ = K :=
    Finset.mem_singleton.1 (M.incidentCells_ext hσ hK ▸ M.faceCell_mem_incidentCells σ)
  rw [hfc]

/-- Cell permeability lifted from subdomain permeabilities `lamSub : ι → ℝ`. -/
@[expose]
def subPerm {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (lamSub : ι → ℝ) (K : M.Cell) : ℝ :=
  lamSub (M.subIdx hadapt K)

theorem subPerm_def {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (lamSub : ι → ℝ) (K : M.Cell) :
    M.subPerm hadapt lamSub K = lamSub (M.subIdx hadapt K) := rfl

/-- For every non-interface face `σ ∈ M.subFaces hadapt i` and positive `lamSub i > 0`,
`M.edgePerm (M.subPerm hadapt lamSub) σ = lamSub i`. -/
theorem edgePerm_subPerm_of_mem_subFaces {ι : Type*}
    {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))} (hadapt : M.IsAdaptedToSubdomains Ωsub)
    (lamSub : ι → ℝ) {i : ι} {σ : M.Face} (hσ : σ ∈ M.subFaces hadapt i)
    (hpos : 0 < lamSub i) : M.edgePerm (M.subPerm hadapt lamSub) σ = lamSub i := by
  classical
  simp only [subFaces, Finset.mem_sdiff, Finset.mem_biUnion, subCells, Finset.mem_filter,
    Finset.mem_univ, true_and, interfaceFaces] at hσ
  obtain ⟨⟨K, hKi, hσK⟩, hnotI⟩ := hσ
  by_cases hint : σ ∈ M.intFaces
  · obtain ⟨L, hKL, hσL⟩ := M.otherCell_of_mem_intFaces hint hσK
    have hLi : M.subIdx hadapt L = i := by_contra fun hne ↦
      hnotI ⟨hint, K, L, hσK, hσL, hKi.symm ▸ Ne.symm hne⟩
    rw [M.edgePerm_int _ hint hKL hσK hσL, subPerm_def, subPerm_def, hKi, hLi,
      M.distFace_int_eq_add hint hKL hσK hσL]
    have : M.distCellFace K σ + M.distCellFace L σ ≠ 0 :=
      (add_pos (M.distCellFace_pos hσK) (M.distCellFace_pos hσL)).ne'
    have : lamSub i ≠ 0 := hpos.ne'
    rw [show lamSub i * M.distCellFace L σ + lamSub i * M.distCellFace K σ =
      lamSub i * (M.distCellFace K σ + M.distCellFace L σ) by ring]; field_simp
  · rw [M.edgePerm_ext _ hint hσK, subPerm_def, hKi]

/-- Every positive cell permeability yields positive harmonic face permeabilities. -/
theorem edgePerm_pos {lam : M.Cell → ℝ} (hpos : ∀ K, 0 < lam K) (σ : M.Face) :
    0 < M.edgePerm lam σ := by
  by_cases hint : σ ∈ M.intFaces
  · obtain ⟨K, L, hKL, hiff, -⟩ := M.intFaces_spec σ hint
    have hK := (hiff K).2 (Or.inl rfl); have hL := (hiff L).2 (Or.inr rfl)
    rw [M.edgePerm_int _ hint hKL hK hL]
    exact div_pos (mul_pos (mul_pos (hpos K) (hpos L)) (M.distFace_pos σ))
      (add_pos (mul_pos (hpos K) (M.distCellFace_pos hL))
        (mul_pos (hpos L) (M.distCellFace_pos hK)))
  · rw [M.edgePerm_ext _ hint (M.mem_cellFaces_faceCell σ)]; exact hpos _

/-- **Discrete summation by parts (homogeneous Dirichlet)** for conservative fluxes
`F K σ + F L σ = 0` on internal faces and `F K σ = 0` on Neumann faces. -/
theorem sum_cell_flux_mul_eq_sum_face (F : M.Cell → M.Face → ℝ) (v : M.Cell → ℝ)
    (hcons : ∀ σ ∈ M.intFaces, ∀ K L : M.Cell,
      K ≠ L → σ ∈ M.cellFaces K → σ ∈ M.cellFaces L → F K σ + F L σ = 0)
    (hneu : ∀ σ ∈ M.neuFaces, ∀ K : M.Cell, σ ∈ M.cellFaces K → F K σ = 0) :
    ∑ K : M.Cell, (∑ σ ∈ M.cellFaces K, F K σ) * v K =
      (∑ σ ∈ M.intFaces, F (M.faceCell σ) σ *
        (v (M.faceCell σ) - M.mirror v (fun _ ↦ 0) (M.faceCell σ) σ)) +
      ∑ σ ∈ M.dirFaces, F (M.faceCell σ) σ * v (M.faceCell σ) := by
  classical
  have huniv : (Finset.univ : Finset M.Face) = M.intFaces ∪ M.dirFaces ∪ M.neuFaces := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    exact (M.mem_int_or_dir_or_neu σ).elim (fun h ↦ Or.inl (Or.inl h))
      (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr)
  have hneu0 : ∑ σ ∈ M.neuFaces, ∑ K ∈ M.incidentCells σ, F K σ * v K = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ Finset.sum_eq_zero fun K hK ↦ by
      rw [hneu σ hσ K (M.mem_incidentCells_iff.1 hK), zero_mul]
  simp_rw [Finset.sum_mul]
  rw [M.sum_cell_face_comm (fun K σ ↦ F K σ * v K), huniv,
    Finset.sum_union (Finset.disjoint_union_left.2 ⟨M.disjoint_int_neu, M.disjoint_dir_neu⟩),
    Finset.sum_union M.disjoint_int_dir, hneu0, add_zero]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
    (Finset.sum_congr rfl fun σ hσ ↦ by
      rw [M.incidentCells_ext (M.not_mem_intFaces_of_dir_or_neu (Or.inl hσ))
        (M.mem_cellFaces_faceCell σ), Finset.sum_singleton])
  have hK := M.mem_cellFaces_faceCell σ
  obtain ⟨L, hne, hL⟩ := M.otherCell_of_mem_intFaces hσ hK
  rw [M.incidentCells_int hne hK hL hσ, Finset.sum_pair hne,
    M.mirror_int v (fun _ ↦ 0) hσ hne hK hL,
    eq_neg_of_add_eq_zero_right (hcons σ hσ _ _ hne hK hL)]
  ring

/-- **Discrete summation by parts (inhomogeneous Dirichlet)** with Dirichlet trace `vDir`. -/
theorem sum_cell_flux_mul_eq_sum_face_inhomog (F : M.Cell → M.Face → ℝ)
    (v : M.Cell → ℝ) (vDir : M.Face → ℝ)
    (hcons : ∀ σ ∈ M.intFaces, ∀ K L : M.Cell,
      K ≠ L → σ ∈ M.cellFaces K → σ ∈ M.cellFaces L → F K σ + F L σ = 0)
    (hneu : ∀ σ ∈ M.neuFaces, ∀ K : M.Cell, σ ∈ M.cellFaces K → F K σ = 0) :
    (∑ K : M.Cell, (∑ σ ∈ M.cellFaces K, F K σ) * v K) -
      ∑ σ ∈ M.dirFaces, F (M.faceCell σ) σ * vDir σ =
      (∑ σ ∈ M.intFaces, F (M.faceCell σ) σ *
        (v (M.faceCell σ) - M.mirror v vDir (M.faceCell σ) σ)) +
      ∑ σ ∈ M.dirFaces, F (M.faceCell σ) σ * (v (M.faceCell σ) - vDir σ) := by
  rw [M.sum_cell_flux_mul_eq_sum_face F v hcons hneu, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
    (Finset.sum_congr rfl fun σ _ ↦ by ring)
  have hK := M.mem_cellFaces_faceCell σ
  obtain ⟨L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ hK
  rw [M.mirror_int v _ hσ hKL hK hL, M.mirror_int v vDir hσ hKL hK hL]

/-- **TPFA discrete energy identity**: for symmetric face weights `c : M.Face → ℝ` and fields
`(uCell, uDir)`, `(vCell, vDir)`,
$\sum_K \bigl(\sum_{\sigma \in \mathcal{E}_K} c_\sigma (u_K - u_{K\sigma})\bigr) v_K
  - \sum_{\sigma \in \mathcal{E}^{\mathrm{D}}} c_\sigma (u_{K_\sigma} - u^{\mathrm{D}}_\sigma)
    v^{\mathrm{D}}_\sigma
  = \sum_{\sigma \in \mathcal{E}_{\mathrm{int}}}
    c_\sigma (u_{K_\sigma} - u_{K_\sigma,\sigma})(v_{K_\sigma} - v_{K_\sigma,\sigma})
    + \sum_{\sigma \in \mathcal{E}^{\mathrm{D}}}
    c_\sigma (u_{K_\sigma} - u^{\mathrm{D}}_\sigma)(v_{K_\sigma} - v^{\mathrm{D}}_\sigma)$. -/
theorem sum_cell_tpfa_flux_mul_eq_sum_face (c : M.Face → ℝ)
    (uCell vCell : M.Cell → ℝ) (uDir vDir : M.Face → ℝ) :
    (∑ K : M.Cell,
        (∑ σ ∈ M.cellFaces K, c σ * (uCell K - M.mirror uCell uDir K σ)) * vCell K) -
      ∑ σ ∈ M.dirFaces, c σ * (uCell (M.faceCell σ) - uDir σ) * vDir σ =
      (∑ σ ∈ M.intFaces,
        c σ * (uCell (M.faceCell σ) - M.mirror uCell uDir (M.faceCell σ) σ) *
          (vCell (M.faceCell σ) - M.mirror vCell vDir (M.faceCell σ) σ)) +
      ∑ σ ∈ M.dirFaces,
        c σ * (uCell (M.faceCell σ) - uDir σ) * (vCell (M.faceCell σ) - vDir σ) := by
  let F : M.Cell → M.Face → ℝ := fun K σ ↦ c σ * (uCell K - M.mirror uCell uDir K σ)
  have hsbp := M.sum_cell_flux_mul_eq_sum_face_inhomog F vCell vDir
    (fun σ hσ K L hKL hK hL ↦ by
      dsimp [F]
      rw [M.mirror_int uCell uDir hσ hKL hK hL, M.mirror_int uCell uDir hσ hKL.symm hL hK]; ring)
    (fun σ hσ K hK ↦ by simp [F, M.mirror_neu uCell uDir hσ hK])
  have hdir : ∀ w : M.Face → ℝ, ∑ σ ∈ M.dirFaces, F (M.faceCell σ) σ * w σ =
      ∑ σ ∈ M.dirFaces, c σ * (uCell (M.faceCell σ) - uDir σ) * w σ := fun w ↦
    Finset.sum_congr rfl fun σ hσ ↦ by simp [F, M.mirror_dir uCell uDir _ hσ]
  simpa [F, hdir vDir, hdir (fun σ ↦ vCell (M.faceCell σ) - vDir σ)] using hsbp

end SubdomainsAndSBP

end AdmissibleMesh

end PaperLib.NumericalAnalysis.TPFA
