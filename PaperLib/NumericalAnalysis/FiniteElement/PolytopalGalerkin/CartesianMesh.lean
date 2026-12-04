module

public import PaperLib.NumericalAnalysis.FiniteElement.PolytopalGalerkin.BrokenSpace
public import PaperLib.NumericalAnalysis.FiniteElement.PolytopalGalerkin.InverseEstimate

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniform Cartesian Hypercube Meshes, Voronoi Shape-Regularity, and Anisotropic Obstructions

Constructs the canonical uniform $d$-dimensional Cartesian hypercube partition of $(0, 1)^d$ into
$N^d$ congruent subcubes as a `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh`, proves its
mesh-size formula, interior face-adjacency connectivity, nonemptiness of boundary and interior face
sets, and degree- and refinement-uniform $(C_{\mathrm{inv}}(d), C_{\mathrm{tr}}(d))$-admissibility,
and establishes the Voronoi ball-containment diameter-to-inradius bound together with the
anisotropic aspect-ratio trace-inverse obstruction.

## Main definitions

* `PaperLib.PolytopalGalerkin.cartesianCubeMesh`: uniform $N^d$ Cartesian hypercube mesh on
  $(0, 1)^d$ as a `PaperLib.PolytopalGalerkin.GeometricPolytopicMesh`.
* `PaperLib.PolytopalGalerkin.anisotropicBox`: anisotropic rectangular box
  $(0, \varepsilon) \times (0, 1)^{d - 1}$ in `EuclideanSpace ℝ (Fin d)`.

## Main results

* `PaperLib.PolytopalGalerkin.cartesianCubeMesh_domain`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_cell_apply`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_faceNormal_zero`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_faceNormal_pos`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_cellPlus_zero`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_cellPlus_pos`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_cellMinus_zero`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_cellMinus_last`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_cellMinus_interior`: cell, domain, normal, and
  element--face incidence API for `cartesianCubeMesh`.
* `PaperLib.PolytopalGalerkin.cartesianCubeMesh_cellDiam`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_isInteriorConnected`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_boundaryFaces_nonempty`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_interiorFaces_nonempty`,
  `PaperLib.PolytopalGalerkin.cartesianCubeMesh_isAdmissible`: element diameter, interior
  connectivity, face nonemptiness, and uniform $hp$-admissibility of `cartesianCubeMesh`.
* `PaperLib.PolytopalGalerkin.voronoi_diam_pos_and_le`,
  `PaperLib.PolytopalGalerkin.voronoi_inradius_diam_ratio`: Voronoi concentric ball-containment
  bounds on element diameter and inradius-to-diameter ratio.
* `PaperLib.PolytopalGalerkin.anisotropicBox_def`,
  `PaperLib.PolytopalGalerkin.mem_anisotropicBox_iff`,
  `PaperLib.PolytopalGalerkin.isOpen_anisotropicBox`,
  `PaperLib.PolytopalGalerkin.isBounded_anisotropicBox`,
  `PaperLib.PolytopalGalerkin.nonempty_anisotropicBox`,
  `PaperLib.PolytopalGalerkin.diam_anisotropicBox`,
  `PaperLib.PolytopalGalerkin.setIntegral_anisotropicBox_one`,
  `PaperLib.PolytopalGalerkin.setIntegral_frontier_anisotropicBox_one`,
  `PaperLib.PolytopalGalerkin.exists_anisotropicBox_trace_violation`: anisotropic box geometry,
  volume and surface measures, and breakdown of uniform trace inverse inequalities as the aspect
  ratio degenerates.

## References

* S. C. Brenner and R. Scott, *The Mathematical Theory of Finite Element Methods*, Springer,
  New York, 2007. DOI: 10.1007/978-0-387-75934-0.
* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2002. DOI: 10.1201/9781420036114.
* A. Cangiani, E. H. Georgoulis, and P. Houston, *hp-Version discontinuous Galerkin methods on
  polygonal and polyhedral meshes*, Math. Models Methods Appl. Sci. 24 (2014), no. 10,
  2009–2041. DOI: 10.1142/s0218202514500146.
-/

public section

namespace PaperLib.PolytopalGalerkin

open Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Uniform $d$-Dimensional Cartesian Hypercube Mesh -/

section BoxFacetIntegral

private lemma closedPolyhedron_box_eq {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    TauCeti.closedPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin (n + 1)))
        (TauCeti.polyhedronBoxThreshold a b) =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ m, a m ≤ x m ∧ x m ≤ b m} := by
  ext x
  simp only [TauCeti.mem_closedPolyhedron_iff, Sum.forall,
    TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
    TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    inner_neg_right, neg_le_neg_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hhi, hlo⟩ m ↦ ⟨hlo m, hhi m⟩, fun h ↦ ⟨fun m ↦ (h m).2, fun m ↦ (h m).1⟩⟩

private lemma setIntegral_polyhedronFacet_box {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ m, a m < b m) (s : Fin (n + 1) ⊕ Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ x in TauCeti.polyhedronFacet (TauCeti.polyhedronBoxNormal (ι := Fin (n + 1)))
        (TauCeti.polyhedronBoxThreshold a b) s, g x ∂μHE[n] =
      ∫ y in (TauCeti.polyhedronBox (fun j ↦ a ((Sum.elim id id s).succAbove j))
          (fun j ↦ b ((Sum.elim id id s).succAbove j)) : Set (EuclideanSpace ℝ (Fin n))),
        g (WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) (Sum.elim id id s)
          (Sum.elim b a s) y.ofLp)) := by
  let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
  let c := TauCeti.polyhedronBoxThreshold a b
  let i : Fin (n + 1) := Sum.elim id id s
  let val : ℝ := Sum.elim b a s
  have hval_bounds : a i ≤ val ∧ val ≤ b i := by
    cases s <;> dsimp only [i, val, Sum.elim_inl, Sum.elim_inr, id_eq] <;>
      constructor <;> first | exact le_rfl | exact (hab _).le
  have hne : (TauCeti.openPolyhedron ν c).Nonempty := by
    rw [TauCeti.openPolyhedron_polyhedronBox]; exact TauCeti.nonempty_polyhedronBox hab
  let emb : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ WithLp.toLp 2 (@Fin.insertNth n (fun _ ↦ ℝ) i val y.ofLp)
  have hiso : Isometry emb := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
    simp [emb]
  let T_cl : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ j : Fin n, a (i.succAbove j) ≤ y j ∧ y j ≤ b (i.succAbove j)}
  let T_op : Set (EuclideanSpace ℝ (Fin n)) :=
    (TauCeti.polyhedronBox (fun j ↦ a (i.succAbove j)) (fun j ↦ b (i.succAbove j)) :
      Set (EuclideanSpace ℝ (Fin n)))
  have hfacet_eq : TauCeti.polyhedronFacet ν c s = emb '' T_cl := by
    rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne, closedPolyhedron_box_eq]
    ext x; constructor
    · rintro ⟨hxb, hxs⟩
      have hxi : x i = val := by
        cases s <;> simp only [TauCeti.mem_polyhedronHyperplane_iff, ν, c,
          TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
          TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
          inner_neg_right, EuclideanSpace.inner_single_right, one_mul,
          starRingEnd_apply, star_trivial, neg_inj] at hxs <;>
          simpa [i, val] using hxs
      refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp), fun j ↦ hxb (i.succAbove j), ?_⟩
      ext m; change (@Fin.insertNth n (fun _ ↦ ℝ) i val (i.removeNth x.ofLp)) m = x m
      simp only [Fin.insertNth_removeNth, Function.update_apply]
      split_ifs with hmi <;> [exact hmi ▸ hxi.symm; rfl]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun m ↦ @Fin.succAboveCases n (fun m ↦ a m ≤ (emb y) m ∧ (emb y) m ≤ b m) i
        (by simpa [emb] using hval_bounds) (fun j ↦ by simpa [emb] using hy j) m, ?_⟩
      cases s <;> simp [TauCeti.mem_polyhedronHyperplane_iff, ν, c, emb, i, val,
        EuclideanSpace.inner_single_right]
  have hmeas_restrict : μHE[n].restrict (TauCeti.polyhedronFacet ν c s) =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict T_cl).map emb := by
    have hmap := hiso.map_euclideanHausdorffMeasure (d := n)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmap
    rw [hfacet_eq, ← Measure.restrict_restrict_of_subset (Set.image_subset_range emb T_cl),
      ← hmap, hiso.isClosedEmbedding.measurableEmbedding.restrict_map,
      hiso.injective.preimage_image T_cl]
  change ∫ x, g x ∂(μHE[n].restrict (TauCeti.polyhedronFacet ν c s)) = _
  rw [hmeas_restrict, hiso.isClosedEmbedding.measurableEmbedding.integral_map]
  let e_to : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp_to : MeasurePreserving e_to volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hT_pre : e_to ⁻¹' T_cl = Set.univ.pi fun j : Fin n ↦ Set.Icc (a (i.succAbove j))
      (b (i.succAbove j)) := by
    ext z; simp [e_to, T_cl, Pi.le_def, forall_and]
  have hO_pre : e_to ⁻¹' T_op = Set.univ.pi fun j : Fin n ↦ Set.Ioo (a (i.succAbove j))
      (b (i.succAbove j)) := by
    ext z; simp [e_to, T_op]
  rw [← hmp_to.setIntegral_preimage_emb e_to.measurableEmbedding (fun y ↦ g (emb y)) T_cl, hT_pre,
    ← hmp_to.setIntegral_preimage_emb e_to.measurableEmbedding (fun y ↦ g (emb y)) T_op, hO_pre]
  exact setIntegral_congr_set
    (MeasureTheory.Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
      (s := Set.univ) (f := fun j ↦ a (i.succAbove j)) (g := fun j ↦ b (i.succAbove j))).symm

end BoxFacetIntegral

section CartesianMeshPublic

/-- Uniform $N^d$ Cartesian hypercube partition of $(0, 1)^d$ for $d \ge 1$ and $N \ge 1$,
equipped with oriented axis-aligned codimension-one facets and cellwise Gauss--Green integration
by parts. -/
@[expose] noncomputable def cartesianCubeMesh (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    GeometricPolytopicMesh d :=
  let cellOrigin : (Fin d → Fin N) → Fin d → ℝ := fun α i ↦ (α i : ℝ) / (N : ℝ)
  let cellSet : (Fin d → Fin N) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun α ↦ cubeCell (cellOrigin α) ((N : ℝ)⁻¹)
  let faceEmbed : Fin d → ℝ → (Fin (d - 1) → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun i t z ↦ WithLp.toLp 2 fun m : Fin d ↦
      @Fin.insertNth (d - 1) (fun _ ↦ ℝ) (i.cast (Nat.sub_add_cancel hd).symm) t z
        (m.cast (Nat.sub_add_cancel hd).symm)
  let faceSet : (Σ i : Fin d, Fin (N + 1) × (Fin (d - 1) → Fin N)) →
      Set (EuclideanSpace ℝ (Fin d)) := fun e ↦
    (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦
      faceEmbed e.1 ((e.2.1 : ℝ) / (N : ℝ)) y.ofLp) ''
        cubeCell (fun j ↦ (e.2.2 j : ℝ) / (N : ℝ)) ((N : ℝ)⁻¹)
  let faceNorm : (Σ i : Fin d, Fin (N + 1) × (Fin (d - 1) → Fin N)) →
      EuclideanSpace ℝ (Fin d) := fun e ↦
    if e.2.1.1 = 0 then -EuclideanSpace.single e.1 1 else EuclideanSpace.single e.1 1
  let cPlus : (Σ i : Fin d, Fin (N + 1) × (Fin (d - 1) → Fin N)) → Fin d → Fin N := fun e ↦
    let kPlus : Fin N := if e.2.1.1 = 0 then ⟨0, hN⟩ else ⟨e.2.1.1 - 1, by omega⟩
    fun m ↦ @Fin.insertNth (d - 1) (fun _ ↦ Fin N) (e.1.cast (Nat.sub_add_cancel hd).symm) kPlus
      e.2.2 (m.cast (Nat.sub_add_cancel hd).symm)
  let cMinus : (Σ i : Fin d, Fin (N + 1) × (Fin (d - 1) → Fin N)) →
      Option (Fin d → Fin N) := fun e ↦
    if e.2.1.1 = 0 then none
    else if hkN : e.2.1.1 < N then
      some fun m ↦ @Fin.insertNth (d - 1) (fun _ ↦ Fin N) (e.1.cast (Nat.sub_add_cancel hd).symm)
        ⟨e.2.1.1, hkN⟩ e.2.2 (m.cast (Nat.sub_add_cancel hd).symm)
    else none
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have hclosure_cube : ∀ (x₀ : Fin d → ℝ),
      closure (cubeCell x₀ (N : ℝ)⁻¹) =
        {x : EuclideanSpace ℝ (Fin d) | ∀ m, x₀ m ≤ x m ∧ x m ≤ x₀ m + (N : ℝ)⁻¹} := by
    intro x₀
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hd
    subst hn
    let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
    let c := TauCeti.polyhedronBoxThreshold x₀ (fun j ↦ x₀ j + (N : ℝ)⁻¹)
    have hbox : cubeCell x₀ (N : ℝ)⁻¹ = TauCeti.openPolyhedron ν c := by
      rw [cubeCell_def, TauCeti.openPolyhedron_polyhedronBox]
    rw [hbox, TauCeti.closure_openPolyhedron_eq_closedPolyhedron (hbox ▸ nonempty_cubeCell x₀ hℓ)]
    ext x
    simp only [TauCeti.mem_closedPolyhedron_iff, Sum.forall, ν, c,
      TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
      TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
      inner_neg_right, neg_le_neg_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hhi, hlo⟩ m ↦ ⟨hlo m, hhi m⟩, fun h ↦ ⟨fun m ↦ (h m).2, fun m ↦ (h m).1⟩⟩
  have hiso_embed : ∀ (i : Fin d) (t : ℝ),
      Isometry (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦ faceEmbed i t y.ofLp) := by
    intro i t
    refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let i' : Fin ((d - 1) + 1) := i.cast (Nat.sub_add_cancel hd).symm
    let eFin : Fin ((d - 1) + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel hd)
    rw [← Equiv.sum_comp eFin, Fin.sum_univ_succAbove _ i']
    have hself :
        ‖(faceEmbed i t y₁.ofLp - faceEmbed i t y₂.ofLp) (eFin i')‖ ^ 2 = 0 := by
      have heq : eFin i' = i := Fin.ext rfl
      rw [heq, PiLp.sub_apply]
      change ‖@Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' t y₁.ofLp i' -
        @Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' t y₂.ofLp i'‖ ^ 2 = 0
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]; simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply]
    change ‖@Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' t y₁.ofLp (i'.succAbove j) -
      @Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' t y₂.ofLp (i'.succAbove j)‖ ^ 2 = _
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
  have hmem_face : ∀ (e : Σ _i : Fin d, Fin (N + 1) × (Fin (d - 1) → Fin N))
      (x : EuclideanSpace ℝ (Fin d)), x ∈ faceSet e ↔
        x e.1 = (e.2.1 : ℝ) / (N : ℝ) ∧
          ∀ j : Fin (d - 1),
            let m := (((e.1.cast (Nat.sub_add_cancel hd).symm).succAbove j).cast
              (Nat.sub_add_cancel hd))
            (e.2.2 j : ℝ) / (N : ℝ) < x m ∧ x m < (e.2.2 j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
    intro e x
    let i' : Fin ((d - 1) + 1) := e.1.cast (Nat.sub_add_cancel hd).symm
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_cubeCell_iff] at hy
      refine ⟨?_, fun j ↦ ?_⟩
      · change @Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' _ y.ofLp i' = _
        exact Fin.insertNth_apply_same _ _ _
      · dsimp only
        have hcast :
            ((((e.1.cast (Nat.sub_add_cancel hd).symm).succAbove j).cast
              (Nat.sub_add_cancel hd)).cast (Nat.sub_add_cancel hd).symm) = i'.succAbove j :=
          Fin.ext rfl
        have hval : (faceEmbed e.1 ((e.2.1 : ℝ) / (N : ℝ)) y.ofLp)
            (((e.1.cast (Nat.sub_add_cancel hd).symm).succAbove j).cast
              (Nat.sub_add_cancel hd)) = y.ofLp j := by
          change @Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' _ y.ofLp
            ((((e.1.cast (Nat.sub_add_cancel hd).symm).succAbove j).cast
              (Nat.sub_add_cancel hd)).cast (Nat.sub_add_cancel hd).symm) = y.ofLp j
          rw [hcast, Fin.insertNth_apply_succAbove]
        rw [hval]
        exact hy j
    · rintro ⟨hxi, hrest⟩
      let y : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 fun j : Fin (d - 1) ↦
        x ((i'.succAbove j).cast (Nat.sub_add_cancel hd))
      refine ⟨y, mem_cubeCell_iff.mpr hrest, ?_⟩
      ext m
      refine @Fin.succAboveCases (d - 1)
        (fun s ↦ faceEmbed e.1 ((e.2.1 : ℝ) / (N : ℝ)) y.ofLp
          (s.cast (Nat.sub_add_cancel hd)) = x (s.cast (Nat.sub_add_cancel hd)))
        i' ?_ ?_ (m.cast (Nat.sub_add_cancel hd).symm)
      · have hi_eq : i'.cast (Nat.sub_add_cancel hd) = e.1 := Fin.ext rfl
        rw [hi_eq]
        change @Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' _ y.ofLp i' = _
        rw [Fin.insertNth_apply_same, hxi]
      · intro j
        have hcast :
            (((i'.succAbove j).cast (Nat.sub_add_cancel hd)).cast
              (Nat.sub_add_cancel hd).symm) = i'.succAbove j := Fin.ext rfl
        change @Fin.insertNth (d - 1) (fun _ ↦ ℝ) i' _ y.ofLp _ = _
        rw [hcast, Fin.insertNth_apply_succAbove]
  have hcMinus_ne : ∀ e, cMinus e ≠ some (cPlus e) := by
    intro e
    dsimp only [cMinus]
    split_ifs with hk0 hkN
    · simp
    · intro h
      have hi := congrFun (Option.some.inj h) e.1
      dsimp only [cPlus] at hi
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hk0)] at hi
      have hval := congrArg Fin.val hi; dsimp only at hval; omega
    · simp
  { Cell := Fin d → Fin N
    cellFintype := inferInstance
    cellDecidableEq := inferInstance
    Face := Σ _i : Fin d, Fin (N + 1) × (Fin (d - 1) → Fin N)
    faceFintype := inferInstance
    faceDecidableEq := inferInstance
    domain := cubeCell (0 : Fin d → ℝ) 1
    domain_measurable := (isOpen_cubeCell (0 : Fin d → ℝ) 1).measurableSet
    domain_bounded := isBounded_cubeCell (0 : Fin d → ℝ) 1
    cell := cellSet
    cell_open _ := isOpen_cubeCell _ _
    cell_nonempty _ := nonempty_cubeCell _ hℓ
    cell_subset := fun α x hx ↦ by
      rw [mem_cubeCell_iff] at hx ⊢
      intro i; obtain ⟨hlo, hhi⟩ := hx i; dsimp only [cellOrigin] at hlo hhi
      have h0 : (0 : ℝ) ≤ (α i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
      have hα_le : (α i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (α i).2
      have h1 : (α i : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ ≤ 1 := by
        rw [inv_eq_one_div, ← add_div]; exact (div_le_one hN_pos).mpr hα_le
      exact ⟨lt_of_le_of_lt h0 hlo, lt_of_lt_of_le hhi (by simpa using h1)⟩
    cell_disjoint := fun α β hne ↦ by
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro x hxα hxβ
      obtain ⟨i, hi⟩ : ∃ i : Fin d, α i ≠ β i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rw [mem_cubeCell_iff] at hxα hxβ
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · have hle : ((α i).1 + 1 : ℝ) ≤ ((β i).1 : ℝ) := by exact_mod_cast hlt
        have h1 := (hxα i).2; have h2 := (hxβ i).1
        dsimp only [cellOrigin] at h1 h2; rw [inv_eq_one_div, ← add_div] at h1
        have hmid := div_le_div_of_nonneg_right hle hN_pos.le; linarith
      · have hle : ((β i).1 + 1 : ℝ) ≤ ((α i).1 : ℝ) := by exact_mod_cast hgt
        have h1 := (hxβ i).2; have h2 := (hxα i).1
        dsimp only [cellOrigin] at h1 h2; rw [inv_eq_one_div, ← add_div] at h1
        have hmid := div_le_div_of_nonneg_right hle hN_pos.le; linarith
    domain_ae_covered := by
      have hsub : cubeCell (0 : Fin d → ℝ) 1 \ ⋃ α : Fin d → Fin N, cellSet α ⊆
          ⋃ (i : Fin d) (k : Fin N), {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ) / (N : ℝ)} := by
        intro x ⟨hx_cube, hx_not⟩
        rw [mem_cubeCell_iff] at hx_cube
        simp only [mem_iUnion, not_exists] at hx_not ⊢
        by_contra hall_ne; push Not at hall_ne
        let α : Fin d → Fin N := fun i ↦
          ⟨⌊x i * (N : ℝ)⌋₊, by
            rw [Nat.floor_lt (mul_nonneg (hx_cube i).1.le hN_pos.le)]
            have hxi1 : x i < 1 := by simpa using (hx_cube i).2
            nlinarith⟩
        refine hx_not α ?_
        rw [mem_cubeCell_iff]
        intro i; dsimp only [cellOrigin]
        have hle_div : (α i : ℝ) / (N : ℝ) ≤ x i :=
          (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg (hx_cube i).1.le hN_pos.le))
        have hlt_div : x i < (α i : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
          rw [inv_eq_one_div, ← add_div, lt_div_iff₀ hN_pos]
          exact Nat.lt_floor_add_one (x i * (N : ℝ))
        exact ⟨lt_of_le_of_ne hle_div (Ne.symm (hall_ne i (α i))), hlt_div⟩
      refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦ ?_)
      let eTo : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
      have hmpTo : MeasurePreserving eTo volume volume := PiLp.volume_preserving_toLp (Fin d)
      have hpre : eTo ⁻¹' {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ) / (N : ℝ)} =
          Set.univ.pi fun j : Fin d ↦ if j = i then {(k : ℝ) / (N : ℝ)} else Set.univ := by
        ext z; simp only [eTo, mem_preimage, mem_ofPred_eq, MeasurableEquiv.toLp_apply,
          Set.mem_univ_pi]
        exact ⟨fun h j ↦ by split_ifs with hji <;> simp [hji, h], fun h ↦ by simpa using h i⟩
      have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x i = (k : ℝ) / (N : ℝ)} :=
        (isClosed_eq ((EuclideanSpace.proj i).continuous) continuous_const).measurableSet
      rw [← hmpTo.measure_preimage hmeas.nullMeasurableSet, hpre, volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    face := faceSet
    face_measurable := fun e ↦
      (hiso_embed e.1 ((e.2.1 : ℝ) / (N : ℝ))).isClosedEmbedding.measurableEmbedding
        |>.measurableSet_image.mpr (isOpen_cubeCell _ _).measurableSet
    face_surface_pos := fun e ↦ by
      have hiso := hiso_embed e.1 ((e.2.1 : ℝ) / (N : ℝ))
      have hmap := hiso.map_euclideanHausdorffMeasure (d := d - 1)
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmap
      have hmeas_im : MeasurableSet (faceSet e) :=
        hiso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
          (isOpen_cubeCell _ _).measurableSet
      have hsub_rng : faceSet e ⊆
          Set.range (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦
            faceEmbed e.1 ((e.2.1 : ℝ) / (N : ℝ)) y.ofLp) := Set.image_subset_range _ _
      have hrest : μHE[d - 1] (faceSet e) =
          (μHE[d - 1].restrict (Set.range (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦
            faceEmbed e.1 ((e.2.1 : ℝ) / (N : ℝ)) y.ofLp))) (faceSet e) := by
        rw [Measure.restrict_apply hmeas_im, Set.inter_eq_left.mpr hsub_rng]
      rw [hrest, ← hmap, hiso.isClosedEmbedding.measurableEmbedding.map_apply,
        hiso.injective.preimage_image]
      exact (isOpen_cubeCell _ _).measure_pos volume (nonempty_cubeCell _ hℓ)
    face_surface_ne_top := fun e ↦ by
      have hiso := hiso_embed e.1 ((e.2.1 : ℝ) / (N : ℝ))
      have hmap := hiso.map_euclideanHausdorffMeasure (d := d - 1)
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmap
      have hmeas_im : MeasurableSet (faceSet e) :=
        hiso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
          (isOpen_cubeCell _ _).measurableSet
      have hsub_rng : faceSet e ⊆
          Set.range (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦
            faceEmbed e.1 ((e.2.1 : ℝ) / (N : ℝ)) y.ofLp) := Set.image_subset_range _ _
      have hrest : μHE[d - 1] (faceSet e) =
          (μHE[d - 1].restrict (Set.range (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦
            faceEmbed e.1 ((e.2.1 : ℝ) / (N : ℝ)) y.ofLp))) (faceSet e) := by
        rw [Measure.restrict_apply hmeas_im, Set.inter_eq_left.mpr hsub_rng]
      rw [hrest, ← hmap, hiso.isClosedEmbedding.measurableEmbedding.map_apply,
        hiso.injective.preimage_image]
      exact (isBounded_cubeCell _ _).measure_lt_top.ne
    faceNormal := faceNorm
    faceNormal_norm := fun e ↦ by dsimp only [faceNorm]; split_ifs <;> simp
    face_disjoint_ae := fun e₁ e₂ hne ↦ by
      have hdisj : faceSet e₁ ∩ faceSet e₂ = ∅ := by
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hx₁ hx₂; rw [hmem_face] at hx₁ hx₂
        rcases eq_or_ne e₁.1 e₂.1 with hi | hi
        · have hk : e₁.2.1 = e₂.2.1 := Fin.ext (by
            exact_mod_cast (div_left_inj₀ hN_pos.ne').mp (hx₁.1.symm.trans (hi ▸ hx₂.1)))
          have hβ : e₁.2.2 ≠ e₂.2.2 := by
            intro hβ_eq; apply hne
            rcases e₁ with ⟨i₁, ⟨k₁, β₁⟩⟩; rcases e₂ with ⟨i₂, ⟨k₂, β₂⟩⟩
            dsimp only at hi hk hβ_eq; subst hi; subst hk; subst hβ_eq; rfl
          obtain ⟨j, hj⟩ : ∃ j : Fin (d - 1), e₁.2.2 j ≠ e₂.2.2 j := by
            by_contra hall; push Not at hall; exact hβ (funext hall)
          let i' : Fin ((d - 1) + 1) := e₁.1.cast (Nat.sub_add_cancel hd).symm
          let m : Fin d := (i'.succAbove j).cast (Nat.sub_add_cancel hd)
          have hm₁ := hx₁.2 j
          have hm₂ : (e₂.2.2 j : ℝ) / (N : ℝ) < x m ∧
              x m < (e₂.2.2 j : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
            have h := hx₂.2 j
            have heq_m : (((e₂.1.cast (Nat.sub_add_cancel hd).symm).succAbove j).cast
                (Nat.sub_add_cancel hd)) = m := Fin.ext (by simp [m, i', hi])
            rwa [heq_m] at h
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
          · have hle : ((e₁.2.2 j).1 + 1 : ℝ) ≤ ((e₂.2.2 j).1 : ℝ) := by exact_mod_cast hlt
            have h1 := hm₁.2; rw [inv_eq_one_div, ← add_div] at h1
            have hmid := div_le_div_of_nonneg_right hle hN_pos.le; linarith [hm₂.1]
          · have hle : ((e₂.2.2 j).1 + 1 : ℝ) ≤ ((e₁.2.2 j).1 : ℝ) := by exact_mod_cast hgt
            have h1 := hm₂.2; rw [inv_eq_one_div, ← add_div] at h1
            have hmid := div_le_div_of_nonneg_right hle hN_pos.le; linarith [hm₁.1]
        · let i₁' : Fin ((d - 1) + 1) := e₁.1.cast (Nat.sub_add_cancel hd).symm
          let i₂' : Fin ((d - 1) + 1) := e₂.1.cast (Nat.sub_add_cancel hd).symm
          have hi'_ne : i₂' ≠ i₁' := by
            intro h
            have hval : e₂.1.1 = e₁.1.1 := congrArg (fun x : Fin ((d - 1) + 1) ↦ x.1) h
            exact hi (Fin.ext hval.symm)
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'_ne
          have hm_eq : (i₁'.succAbove j).cast (Nat.sub_add_cancel hd) = e₂.1 := by
            have hval : (i₁'.succAbove j).1 = e₂.1.1 :=
              congrArg (fun x : Fin ((d - 1) + 1) ↦ x.1) hj
            exact Fin.ext hval
          have hm₁ := hx₁.2 j; dsimp only at hm₁; rw [hm_eq, hx₂.1] at hm₁
          have hlo : (e₁.2.2 j).1 < (e₂.2.1).1 := by
            exact_mod_cast (div_lt_div_iff_of_pos_right hN_pos).mp hm₁.1
          have hhi : (e₂.2.1).1 < (e₁.2.2 j).1 + 1 := by
            have h1 := hm₁.2; rw [inv_eq_one_div, ← add_div] at h1
            exact_mod_cast (div_lt_div_iff_of_pos_right hN_pos).mp h1
          omega
      rw [hdisj, measure_empty]
    cellPlus := cPlus
    cellMinus := cMinus
    cellMinus_ne_cellPlus := hcMinus_ne
    face_subset_frontier_plus := fun e x hx ↦ by
      rw [hmem_face] at hx
      rw [(isOpen_cubeCell _ _).frontier_eq, Set.mem_sdiff, hclosure_cube, mem_cubeCell_iff]
      refine ⟨fun m ↦ ?_, fun hin ↦ ?_⟩
      · let i' : Fin ((d - 1) + 1) := e.1.cast (Nat.sub_add_cancel hd).symm
        refine @Fin.succAboveCases (d - 1)
          (fun s ↦
            let m₀ := s.cast (Nat.sub_add_cancel hd)
            cellOrigin (cPlus e) m₀ ≤ x m₀ ∧ x m₀ ≤ cellOrigin (cPlus e) m₀ + (N : ℝ)⁻¹)
          i' ?_ ?_ (m.cast (Nat.sub_add_cancel hd).symm)
        · have hi_eq : i'.cast (Nat.sub_add_cancel hd) = e.1 := Fin.ext rfl
          dsimp only; rw [hi_eq, hx.1]; dsimp only [cellOrigin, cPlus]
          rw [Fin.insertNth_apply_same]
          split_ifs with hk0
          · simp [hk0, hℓ.le]
          · have hk1 : 1 ≤ e.2.1.1 := Nat.one_le_iff_ne_zero.mpr hk0
            have hcast :
                (((e.2.1.1 - 1 : ℕ) : ℝ) / (N : ℝ) + (N : ℝ)⁻¹) = (e.2.1 : ℝ) / (N : ℝ) := by
              rw [Nat.cast_sub hk1, Nat.cast_one, inv_eq_one_div, ← add_div]; ring
            rw [hcast]; exact ⟨by linarith, le_rfl⟩
        · intro j
          have hcast :
              (((i'.succAbove j).cast (Nat.sub_add_cancel hd)).cast
                (Nat.sub_add_cancel hd).symm) = i'.succAbove j := Fin.ext rfl
          dsimp only [cellOrigin, cPlus]; rw [hcast, Fin.insertNth_apply_succAbove]
          exact ⟨(hx.2 j).1.le, (hx.2 j).2.le⟩
      · have hi := hin e.1; rw [hx.1] at hi; dsimp only [cellOrigin, cPlus] at hi
        rw [Fin.insertNth_apply_same] at hi
        split_ifs at hi with hk0
        · simp [hk0] at hi
        · have hk1 : 1 ≤ e.2.1.1 := Nat.one_le_iff_ne_zero.mpr hk0
          have hcast :
              (((e.2.1.1 - 1 : ℕ) : ℝ) / (N : ℝ) + (N : ℝ)⁻¹) = (e.2.1 : ℝ) / (N : ℝ) := by
            rw [Nat.cast_sub hk1, Nat.cast_one, inv_eq_one_div, ← add_div]; ring
          rw [hcast] at hi; exact lt_irrefl _ hi.2
    face_subset_frontier_minus := fun e K hK x hx ↦ by
      dsimp only [cMinus] at hK
      split_ifs at hK with hk0 hkN
      have hK_eq : K = fun m ↦
          @Fin.insertNth (d - 1) (fun _ ↦ Fin N) (e.1.cast (Nat.sub_add_cancel hd).symm)
            ⟨e.2.1.1, hkN⟩ e.2.2 (m.cast (Nat.sub_add_cancel hd).symm) := (Option.some.inj hK).symm
      rw [hmem_face] at hx
      rw [(isOpen_cubeCell _ _).frontier_eq, Set.mem_sdiff, hclosure_cube, mem_cubeCell_iff]
      refine ⟨fun m ↦ ?_, fun hin ↦ ?_⟩
      · let i' : Fin ((d - 1) + 1) := e.1.cast (Nat.sub_add_cancel hd).symm
        refine @Fin.succAboveCases (d - 1)
          (fun s ↦
            let m₀ := s.cast (Nat.sub_add_cancel hd)
            cellOrigin K m₀ ≤ x m₀ ∧ x m₀ ≤ cellOrigin K m₀ + (N : ℝ)⁻¹)
          i' ?_ ?_ (m.cast (Nat.sub_add_cancel hd).symm)
        · have hi_eq : i'.cast (Nat.sub_add_cancel hd) = e.1 := Fin.ext rfl
          dsimp only; rw [hi_eq, hx.1, hK_eq]; dsimp only [cellOrigin]
          rw [Fin.insertNth_apply_same]
          exact ⟨le_rfl, by linarith⟩
        · intro j
          have hcast :
              (((i'.succAbove j).cast (Nat.sub_add_cancel hd)).cast
                (Nat.sub_add_cancel hd).symm) = i'.succAbove j := Fin.ext rfl
          dsimp only [cellOrigin]; rw [hK_eq]; dsimp only; rw [hcast, Fin.insertNth_apply_succAbove]
          exact ⟨(hx.2 j).1.le, (hx.2 j).2.le⟩
      · have hi := hin e.1; rw [hx.1, hK_eq] at hi; dsimp only [cellOrigin] at hi
        rw [Fin.insertNth_apply_same] at hi; exact lt_irrefl _ hi.1
    gaussGreen_dir := fun K g hg ω ↦ by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hd
      subst hn
      let x₀ := cellOrigin K
      let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
      let c := TauCeti.polyhedronBoxThreshold x₀ (fun j ↦ x₀ j + (N : ℝ)⁻¹)
      have hcell_eq : cellSet K = TauCeti.openPolyhedron ν c := by
        dsimp only [cellSet]
        rw [cubeCell_def, TauCeti.openPolyhedron_polyhedronBox]
      have hgg := TauCeti.setIntegral_openPolyhedron_fderiv_apply TauCeti.norm_polyhedronBoxNormal
        TauCeti.pairwise_ne_polyhedronBoxNormal c (hcell_eq ▸ isBounded_cubeCell x₀ (N : ℝ)⁻¹) hg ω
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n + 1 - 1 := by
        rw [finrank_euclideanSpace_fin]
      rw [hcell_eq, hgg, hdim]
      let embFace : Fin (n + 1) ⊕ Fin (n + 1) →
          Σ i : Fin (n + 1), Fin (N + 1) × (Fin (n + 1 - 1) → Fin N) := fun s ↦
        let i : Fin (n + 1) := Sum.elim id id s
        let k : Fin (N + 1) := Sum.elim (fun j ↦ ⟨(K j).1 + 1, by omega⟩)
          (fun j ↦ ⟨(K j).1, by omega⟩) s
        let β : Fin (n + 1 - 1) → Fin N := fun j ↦
          K (((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
            (Nat.sub_add_cancel (Nat.succ_pos n)))
        ⟨i, (k, β)⟩
      have hemb_inj : Function.Injective embFace := by
        intro s₁ s₂ heq
        have hi : (embFace s₁).1 = (embFace s₂).1 := congrArg Sigma.fst heq
        have hk : (embFace s₁).2.1.1 = (embFace s₂).2.1.1 :=
          congrArg (fun e ↦ e.2.1.1) heq
        cases s₁ with
        | inl j₁ =>
          cases s₂ with
          | inl j₂ => exact congrArg Sum.inl hi
          | inr j₂ =>
            dsimp only [embFace, Sum.elim_inl, Sum.elim_inr, id_eq] at hi hk; subst hi; omega
        | inr j₁ =>
          cases s₂ with
          | inl j₂ =>
            dsimp only [embFace, Sum.elim_inl, Sum.elim_inr, id_eq] at hi hk; subst hi; omega
          | inr j₂ => exact congrArg Sum.inr hi
      have hn1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      have hterm_eq : ∀ s : Fin (n + 1) ⊕ Fin (n + 1),
          ⟪ω, ν s⟫ * ∫ x in TauCeti.polyhedronFacet ν c s, g x ∂μHE[n + 1 - 1] =
            (if cPlus (embFace s) = K then (1 : ℝ)
              else if cMinus (embFace s) = some K then -1 else 0) *
              ⟪ω, faceNorm (embFace s)⟫ *
              ∫ x in faceSet (embFace s), g x ∂μHE[n + 1 - 1] := by
        intro s
        have hfacet :
            ∫ x in TauCeti.polyhedronFacet ν c s, g x ∂μHE[n] =
              ∫ x in faceSet (embFace s), g x ∂μHE[n] := by
          let emb := fun y : EuclideanSpace ℝ (Fin (n + 1 - 1)) ↦
            faceEmbed (embFace s).1 (((embFace s).2.1 : ℝ) / (N : ℝ)) y.ofLp
          have hiso := hiso_embed (embFace s).1 (((embFace s).2.1 : ℝ) / (N : ℝ))
          have hmeas_open :
              μHE[n + 1 - 1].restrict (faceSet (embFace s)) =
                ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1 - 1)))).restrict
                  (cubeCell (fun j ↦ ((embFace s).2.2 j : ℝ) / (N : ℝ)) ((N : ℝ)⁻¹))).map emb := by
            have hmap := hiso.map_euclideanHausdorffMeasure (d := n + 1 - 1)
            rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmap
            rw [← Measure.restrict_restrict_of_subset (Set.image_subset_range emb _),
              ← hmap, hiso.isClosedEmbedding.measurableEmbedding.restrict_map,
              hiso.injective.preimage_image]
          have hmeas_eq :
              (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[n + 1 - 1] := by
            simp [hn1]
          change _ = ∫ x, g x ∂(μHE[n].restrict (faceSet (embFace s)))
          rw [hmeas_eq, hmeas_open, hiso.isClosedEmbedding.measurableEmbedding.integral_map]
          let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1 - 1)) :=
            fun y ↦ WithLp.toLp 2 fun j : Fin (n + 1 - 1) ↦ y.ofLp (j.cast hn1)
          have hiso_ψ : Isometry ψ := Isometry.of_dist_eq fun y₁ y₂ ↦ by
            rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
              EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (finCongr hn1)]
            rfl
          have hrange_ψ : Set.range ψ = Set.univ := by
            ext z
            refine ⟨fun _ ↦ Set.mem_univ _,
              fun _ ↦ ⟨WithLp.toLp 2 fun j ↦ z.ofLp (j.cast hn1.symm), by ext j; rfl⟩⟩
          have hmp_ψ : MeasurePreserving ψ volume volume := by
            refine ⟨hiso_ψ.continuous.measurable, ?_⟩
            have hmap := hiso_ψ.map_euclideanHausdorffMeasure (d := n)
            rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hrange_ψ,
              Measure.restrict_univ] at hmap
            exact hmap
          have hpre : ψ ⁻¹' cubeCell (fun j ↦ ((embFace s).2.2 j : ℝ) / (N : ℝ)) ((N : ℝ)⁻¹) =
              (TauCeti.polyhedronBox (fun j ↦ x₀ ((Sum.elim id id s).succAbove j))
                (fun j ↦ x₀ ((Sum.elim id id s).succAbove j) + (N : ℝ)⁻¹) :
                  Set (EuclideanSpace ℝ (Fin n))) := by
            ext y
            simp only [ψ, mem_preimage, mem_cubeCell_iff, embFace, x₀, cellOrigin]
            refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
            · have hj := h (j.cast hn1.symm); simpa using hj
            · exact h (j.cast hn1)
          rw [← hmp_ψ.setIntegral_preimage_emb hiso_ψ.isClosedEmbedding.measurableEmbedding
            (fun y ↦ g (emb y)) _, hpre]
          let b_hi : Fin (n + 1) → ℝ := fun j ↦ x₀ j + (N : ℝ)⁻¹
          have hab : ∀ m, x₀ m < b_hi m := fun m ↦ lt_add_of_pos_right (x₀ m) hℓ
          rw [← hmeas_eq, setIntegral_polyhedronFacet_box hab s g]
          refine setIntegral_congr_fun (TauCeti.polyhedronBox _ _).isOpen.measurableSet
            fun y _ ↦ ?_
          have hval_eq : (((embFace s).2.1 : ℝ) / (N : ℝ)) = Sum.elim b_hi x₀ s := by
            cases s with
            | inl j =>
              dsimp only [embFace, b_hi, x₀, cellOrigin, Sum.elim_inl, id_eq]
              rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div, ← add_div]
            | inr j => rfl
          congr 1; ext m
          dsimp only [emb, faceEmbed, ψ]
          rw [hval_eq]
          refine @Fin.succAboveCases n
            (fun s' ↦
              @Fin.insertNth n (fun _ ↦ ℝ) (Sum.elim id id s) (Sum.elim b_hi x₀ s) y.ofLp s' =
                @Fin.insertNth (n + 1 - 1) (fun _ ↦ ℝ)
                  ((embFace s).1.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm)
                  (Sum.elim b_hi x₀ s) (fun j ↦ y.ofLp (j.cast hn1))
                  ((s'.cast rfl).cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm))
            (Sum.elim id id s) ?_ ?_ m
          · simp [embFace]
          · intro j
            have h1 : @Fin.insertNth n (fun _ ↦ ℝ) (Sum.elim id id s)
                (Sum.elim b_hi x₀ s) y.ofLp ((Sum.elim id id s).succAbove j) = y.ofLp j :=
              Fin.insertNth_apply_succAbove _ _ _ _
            have hidx : (((Sum.elim id id s).succAbove j).cast
                  (Nat.sub_add_cancel (Nat.succ_pos n)).symm) =
                ((embFace s).1.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove
                  (j.cast hn1.symm) :=
              Fin.ext (by simp [embFace, Fin.succAbove])
            have hcast_back :
                (((embFace s).1.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove
                  (j.cast hn1.symm)).cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm =
                ((embFace s).1.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove
                  (j.cast hn1.symm) := Fin.ext rfl
            rw [h1, hidx, hcast_back, Fin.insertNth_apply_succAbove]; rfl
        have hsurf_eq :
            ∫ x in TauCeti.polyhedronFacet ν c s, g x ∂μHE[n + 1 - 1] =
              ∫ x in faceSet (embFace s), g x ∂μHE[n + 1 - 1] := by
          calc ∫ x in TauCeti.polyhedronFacet ν c s, g x ∂μHE[n + 1 - 1]
              = ∫ x in TauCeti.polyhedronFacet ν c s, g x ∂μHE[n] := by simp [hn1]
            _ = ∫ x in faceSet (embFace s), g x ∂μHE[n] := hfacet
            _ = ∫ x in faceSet (embFace s), g x ∂μHE[n + 1 - 1] := by simp [hn1]
        rw [hsurf_eq]
        congr 1
        cases s with
        | inl i =>
          have hplus : cPlus (embFace (Sum.inl i)) = K := by
            funext m
            let i' : Fin ((n + 1 - 1) + 1) := i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm
            refine @Fin.succAboveCases (n + 1 - 1)
              (fun s' ↦ cPlus (embFace (Sum.inl i))
                (s'.cast (Nat.sub_add_cancel (Nat.succ_pos n))) =
                K (s'.cast (Nat.sub_add_cancel (Nat.succ_pos n))))
              i' ?_ ?_ (m.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm)
            · have hcast_i :
                  (i'.cast (Nat.sub_add_cancel (Nat.succ_pos n))).cast
                    (Nat.sub_add_cancel (Nat.succ_pos n)).symm = i' := Fin.ext rfl
              dsimp only [cPlus, embFace, Sum.elim_inl, id_eq]
              rw [hcast_i, Fin.insertNth_apply_same,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _))]
              exact Fin.ext (by simp; rfl)
            · intro j
              have hcast :
                  (((i'.succAbove j).cast (Nat.sub_add_cancel (Nat.succ_pos n))).cast
                    (Nat.sub_add_cancel (Nat.succ_pos n)).symm) = i'.succAbove j := Fin.ext rfl
              dsimp only [cPlus, embFace, Sum.elim_inl, id_eq]
              rw [hcast, Fin.insertNth_apply_succAbove]
          have hnorm : faceNorm (embFace (Sum.inl i)) = ν (Sum.inl i) := by
            dsimp only [faceNorm, embFace, Sum.elim_inl, id_eq, ν]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)),
              TauCeti.polyhedronBoxNormal_inl]
          simp only [hplus, ↓reduceIte, hnorm, one_mul]
        | inr i =>
          by_cases hKi0 : (K i).1 = 0
          · have hplus : cPlus (embFace (Sum.inr i)) = K := by
              funext m
              let i' : Fin ((n + 1 - 1) + 1) := i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm
              refine @Fin.succAboveCases (n + 1 - 1)
                (fun s' ↦ cPlus (embFace (Sum.inr i))
                  (s'.cast (Nat.sub_add_cancel (Nat.succ_pos n))) =
                  K (s'.cast (Nat.sub_add_cancel (Nat.succ_pos n))))
                i' ?_ ?_ (m.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm)
              · have hcast_i :
                    (i'.cast (Nat.sub_add_cancel (Nat.succ_pos n))).cast
                      (Nat.sub_add_cancel (Nat.succ_pos n)).symm = i' := Fin.ext rfl
                dsimp only [cPlus, embFace, Sum.elim_inr, id_eq]
                rw [hcast_i, Fin.insertNth_apply_same]
                split_ifs
                exact Fin.ext (hKi0.symm.trans rfl)
              · intro j
                have hcast :
                    (((i'.succAbove j).cast (Nat.sub_add_cancel (Nat.succ_pos n))).cast
                      (Nat.sub_add_cancel (Nat.succ_pos n)).symm) = i'.succAbove j := Fin.ext rfl
                dsimp only [cPlus, embFace, Sum.elim_inr, id_eq]
                rw [hcast, Fin.insertNth_apply_succAbove]
            have hnorm : faceNorm (embFace (Sum.inr i)) = ν (Sum.inr i) := by
              dsimp only [faceNorm, embFace, Sum.elim_inr, id_eq, ν]
              split_ifs
              rw [TauCeti.polyhedronBoxNormal_inr]
            simp only [hplus, ↓reduceIte, hnorm, one_mul]
          · have hminus : cMinus (embFace (Sum.inr i)) = some K := by
              dsimp only [cMinus, embFace, Sum.elim_inr, id_eq]
              split_ifs
              · congr 1; funext m
                let i' : Fin ((n + 1 - 1) + 1) := i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm
                refine @Fin.succAboveCases (n + 1 - 1)
                  (fun s' ↦ @Fin.insertNth (n + 1 - 1) (fun _ ↦ Fin N) i' ⟨(K i).1, (K i).2⟩
                    (fun j ↦ K ((i'.succAbove j).cast (Nat.sub_add_cancel (Nat.succ_pos n)))) s' =
                    K (s'.cast (Nat.sub_add_cancel (Nat.succ_pos n))))
                  i' ?_ ?_ (m.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm)
                · rw [Fin.insertNth_apply_same]
                  have hi_eq : i'.cast (Nat.sub_add_cancel (Nat.succ_pos n)) = i := Fin.ext rfl
                  rw [hi_eq]
                · intro j; rw [Fin.insertNth_apply_succAbove]
              · exact absurd (K i).2 ‹_›
            have hnot_plus : cPlus (embFace (Sum.inr i)) ≠ K := by
              intro hplus
              have h := hcMinus_ne (embFace (Sum.inr i))
              rw [hminus, hplus] at h; exact h rfl
            have hnorm : faceNorm (embFace (Sum.inr i)) = -ν (Sum.inr i) := by
              dsimp only [faceNorm, embFace, Sum.elim_inr, id_eq, ν]
              split_ifs
              rw [TauCeti.polyhedronBoxNormal_inr, neg_neg]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_plus),
              ite_eq_left_iff.mpr (fun h ↦ absurd hminus h),
              hnorm, inner_neg_right, neg_one_mul, neg_neg]
      refine (Finset.sum_congr rfl fun s _ ↦ hterm_eq s).trans ?_
      symm
      refine ((Finset.sum_subset (Finset.subset_univ (Finset.univ.image embFace)) ?_).symm).trans
        (Finset.sum_image fun s₁ _ s₂ _ h ↦ hemb_inj h)
      intro e _ hnot
      rw [Finset.mem_image] at hnot
      have hnot_plus : cPlus e ≠ K := by
        intro hplus; apply hnot
        rcases e with ⟨i, ⟨k, β⟩⟩
        have hi := congrFun hplus i; dsimp only [cPlus] at hi; rw [Fin.insertNth_apply_same] at hi
        by_cases hk0 : k.1 = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)] at hi
          have hKi0 : (K i).1 = 0 := congrArg Fin.val hi.symm
          refine ⟨Sum.inr i, Finset.mem_univ _, ?_⟩
          dsimp only [embFace, Sum.elim_inr, id_eq]
          have hk_eq : k = ⟨(K i).1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hβ_eq : β = fun j ↦
              K (((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
                (Nat.sub_add_cancel (Nat.succ_pos n))) := by
            funext j
            have hj := congrFun hplus
              (((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
                (Nat.sub_add_cancel (Nat.succ_pos n)))
            have hcast :
                ((((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
                  (Nat.sub_add_cancel (Nat.succ_pos n))).cast
                  (Nat.sub_add_cancel (Nat.succ_pos n)).symm) =
                  (i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j := Fin.ext rfl
            dsimp only [cPlus] at hj; rw [hcast, Fin.insertNth_apply_succAbove] at hj; exact hj
          rw [hk_eq, hβ_eq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at hi
          have hKi : (K i).1 = k.1 - 1 := congrArg Fin.val hi.symm
          refine ⟨Sum.inl i, Finset.mem_univ _, ?_⟩
          dsimp only [embFace, Sum.elim_inl, id_eq]
          have hk_eq : k = ⟨(K i).1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hβ_eq : β = fun j ↦
              K (((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
                (Nat.sub_add_cancel (Nat.succ_pos n))) := by
            funext j
            have hj := congrFun hplus
              (((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
                (Nat.sub_add_cancel (Nat.succ_pos n)))
            have hcast :
                ((((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
                  (Nat.sub_add_cancel (Nat.succ_pos n))).cast
                  (Nat.sub_add_cancel (Nat.succ_pos n)).symm) =
                  (i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j := Fin.ext rfl
            dsimp only [cPlus] at hj; rw [hcast, Fin.insertNth_apply_succAbove] at hj; exact hj
          rw [hk_eq, hβ_eq]
      have hnot_minus : cMinus e ≠ some K := by
        intro hminus; apply hnot
        rcases e with ⟨i, ⟨k, β⟩⟩
        dsimp only [cMinus] at hminus
        split_ifs at hminus with hk0 hkN
        have hK_eq := Option.some.inj hminus
        have hi := congrFun hK_eq i; rw [Fin.insertNth_apply_same] at hi
        have hKi : (K i).1 = k.1 := congrArg Fin.val hi.symm
        refine ⟨Sum.inr i, Finset.mem_univ _, ?_⟩
        dsimp only [embFace, Sum.elim_inr, id_eq]
        have hk_eq : k = ⟨(K i).1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hβ_eq : β = fun j ↦
            K (((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
              (Nat.sub_add_cancel (Nat.succ_pos n))) := by
          funext j
          have hj := congrFun hK_eq
            (((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
              (Nat.sub_add_cancel (Nat.succ_pos n)))
          have hcast :
              ((((i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j).cast
                (Nat.sub_add_cancel (Nat.succ_pos n))).cast
                (Nat.sub_add_cancel (Nat.succ_pos n)).symm) =
                (i.cast (Nat.sub_add_cancel (Nat.succ_pos n)).symm).succAbove j := Fin.ext rfl
          rw [hcast, Fin.insertNth_apply_succAbove] at hj; exact hj
        rw [hk_eq, hβ_eq]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_plus),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_minus), zero_mul, zero_mul] }

/-- The computational domain of `cartesianCubeMesh d N hd hN` is the unit hypercube `(0, 1)^d`. -/
@[simp, grind =] theorem cartesianCubeMesh_domain (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (cartesianCubeMesh d N hd hN).domain = cubeCell (0 : Fin d → ℝ) 1 := rfl

/-- Each element `α` of `cartesianCubeMesh d N hd hN` is the open subcube
`cubeCell (fun i ↦ (α i : ℝ) / (N : ℝ)) ((N : ℝ)⁻¹)`. -/
@[simp, grind =] theorem cartesianCubeMesh_cell_apply {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (α : (cartesianCubeMesh d N hd hN).Cell) :
    (cartesianCubeMesh d N hd hN).cell α =
      cubeCell (fun i ↦ (α i : ℝ) / (N : ℝ)) ((N : ℝ)⁻¹) := rfl

/-- On an exterior lower face (`k.1 = 0`), the outward normal is `-EuclideanSpace.single i 1`. -/
@[simp] theorem cartesianCubeMesh_faceNormal_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (i : Fin d) (k : Fin (N + 1)) (hk : k.1 = 0) (β : Fin (d - 1) → Fin N) :
    (cartesianCubeMesh d N hd hN).faceNormal (⟨i, (k, β)⟩ : (cartesianCubeMesh d N hd hN).Face) =
      -EuclideanSpace.single i 1 := by
  dsimp only [cartesianCubeMesh]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- On any face with `k.1 ≠ 0`, the outward normal is `+EuclideanSpace.single i 1`. -/
@[simp] theorem cartesianCubeMesh_faceNormal_pos {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (i : Fin d) (k : Fin (N + 1)) (hk : k.1 ≠ 0) (β : Fin (d - 1) → Fin N) :
    (cartesianCubeMesh d N hd hN).faceNormal (⟨i, (k, β)⟩ : (cartesianCubeMesh d N hd hN).Face) =
      EuclideanSpace.single i 1 := by
  dsimp only [cartesianCubeMesh]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- The `i`-th cell coordinate of `cellPlus` is `0` when `k.1 = 0`. -/
@[simp] theorem cartesianCubeMesh_cellPlus_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (i : Fin d) (k : Fin (N + 1)) (hk : k.1 = 0) (β : Fin (d - 1) → Fin N) :
    (cartesianCubeMesh d N hd hN).cellPlus
      (⟨i, (k, β)⟩ : (cartesianCubeMesh d N hd hN).Face) i = ⟨0, hN⟩ := by
  dsimp only [cartesianCubeMesh]
  rw [Fin.insertNth_apply_same, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- The `i`-th cell coordinate of `cellPlus` is `k.1 - 1` when `k.1 ≠ 0`. -/
@[simp] theorem cartesianCubeMesh_cellPlus_pos {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (i : Fin d) (k : Fin (N + 1)) (hk : k.1 ≠ 0) (β : Fin (d - 1) → Fin N) :
    ((cartesianCubeMesh d N hd hN).cellPlus
      (⟨i, (k, β)⟩ : (cartesianCubeMesh d N hd hN).Face) i).1 = k.1 - 1 := by
  dsimp only [cartesianCubeMesh]
  rw [Fin.insertNth_apply_same, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- On an exterior lower face (`k.1 = 0`), `cellMinus` is `none`. -/
@[simp] theorem cartesianCubeMesh_cellMinus_zero {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (i : Fin d) (k : Fin (N + 1)) (hk : k.1 = 0) (β : Fin (d - 1) → Fin N) :
    (cartesianCubeMesh d N hd hN).cellMinus
      (⟨i, (k, β)⟩ : (cartesianCubeMesh d N hd hN).Face) = none := by
  dsimp only [cartesianCubeMesh]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- On an exterior upper face (`k.1 = N`), `cellMinus` is `none`. -/
@[simp] theorem cartesianCubeMesh_cellMinus_last {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (i : Fin d) (k : Fin (N + 1)) (hk : k.1 = N) (β : Fin (d - 1) → Fin N) :
    (cartesianCubeMesh d N hd hN).cellMinus
      (⟨i, (k, β)⟩ : (cartesianCubeMesh d N hd hN).Face) = none := by
  dsimp only [cartesianCubeMesh]
  split_ifs with h0 hlt
  · rfl
  · omega
  · rfl

/-- On an interior face (`1 ≤ k.1` and `k.1 < N`), `cellMinus` is `some` with `i`-th coordinate
`k.1`. -/
theorem cartesianCubeMesh_cellMinus_interior {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (i : Fin d) (k : Fin (N + 1)) (hk0 : k.1 ≠ 0) (hkN : k.1 < N) (β : Fin (d - 1) → Fin N) :
    ∃ K : (cartesianCubeMesh d N hd hN).Cell,
      (cartesianCubeMesh d N hd hN).cellMinus
        (⟨i, (k, β)⟩ : (cartesianCubeMesh d N hd hN).Face) = some K ∧
      (K i).1 = k.1 := by
  dsimp only [cartesianCubeMesh]
  simp only [hk0, ↓reduceIte, hkN, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  rw [Fin.insertNth_apply_same]

/-- Every element of `cartesianCubeMesh d N hd hN` has Euclidean diameter `√d * N⁻¹`. -/
theorem cartesianCubeMesh_cellDiam {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (α : (cartesianCubeMesh d N hd hN).Cell) :
    (cartesianCubeMesh d N hd hN).cellDiam α = Real.sqrt (d : ℝ) * (N : ℝ)⁻¹ := by
  rw [GeometricPolytopicMesh.cellDiam_def, cartesianCubeMesh_cell_apply]
  exact diam_cubeCell hd _ (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))

/-- The uniform Cartesian hypercube mesh `cartesianCubeMesh d N hd hN` is interior-connected. -/
theorem cartesianCubeMesh_isInteriorConnected {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (cartesianCubeMesh d N hd hN).IsInteriorConnected := by
  rw [GeometricPolytopicMesh.isInteriorConnected_iff]
  let M := cartesianCubeMesh d N hd hN
  have hadj_step : ∀ (α : Fin d → Fin N) (i : Fin d) (k : ℕ) (hk1 : k + 1 < N),
      (cartesianCubeMesh d N hd hN).SharesInteriorFace (Function.update α i ⟨k, by omega⟩)
        (Function.update α i ⟨k + 1, hk1⟩) := by
    intro α i k hk1
    let K₁ : (cartesianCubeMesh d N hd hN).Cell := Function.update α i ⟨k, by omega⟩
    let K₂ : (cartesianCubeMesh d N hd hN).Cell := Function.update α i ⟨k + 1, hk1⟩
    change (cartesianCubeMesh d N hd hN).SharesInteriorFace K₁ K₂
    rw [GeometricPolytopicMesh.sharesInteriorFace_iff]
    let i' : Fin ((d - 1) + 1) := i.cast (Nat.sub_add_cancel hd).symm
    let β : Fin (d - 1) → Fin N := fun j ↦ α ((i'.succAbove j).cast (Nat.sub_add_cancel hd))
    let e : (cartesianCubeMesh d N hd hN).Face := ⟨i, (⟨k + 1, by omega⟩, β)⟩
    refine ⟨e, Or.inl ⟨?_, ?_⟩⟩
    · funext m
      refine @Fin.succAboveCases (d - 1)
        (fun s' ↦ M.cellPlus e (s'.cast (Nat.sub_add_cancel hd)) =
          Function.update α i ⟨k, by omega⟩ (s'.cast (Nat.sub_add_cancel hd)))
        i' ?_ ?_ (m.cast (Nat.sub_add_cancel hd).symm)
      · have hi_eq : i'.cast (Nat.sub_add_cancel hd) = i := Fin.ext rfl
        rw [hi_eq, Function.update_self]
        exact Fin.ext (by simp [M, e])
      · intro j
        have hne_i : ((i'.succAbove j).cast (Nat.sub_add_cancel hd)) ≠ i := fun h ↦
          i'.succAbove_ne j (Fin.ext (congrArg (fun x : Fin d ↦ x.1) h))
        rw [Function.update_of_ne hne_i]
        have hcast :
            (((i'.succAbove j).cast (Nat.sub_add_cancel hd)).cast
              (Nat.sub_add_cancel hd).symm) = i'.succAbove j := Fin.ext rfl
        dsimp only [M, e, cartesianCubeMesh]
        rw [hcast, Fin.insertNth_apply_succAbove]
    · obtain ⟨K, hK_eq, hKi⟩ := cartesianCubeMesh_cellMinus_interior hd hN i ⟨k + 1, by omega⟩
        (Nat.succ_ne_zero k) hk1 β
      have hK_fun : K = Function.update α i ⟨k + 1, hk1⟩ := by
        funext m
        refine @Fin.succAboveCases (d - 1)
          (fun s' ↦ K (s'.cast (Nat.sub_add_cancel hd)) =
            Function.update α i ⟨k + 1, hk1⟩ (s'.cast (Nat.sub_add_cancel hd)))
          i' ?_ ?_ (m.cast (Nat.sub_add_cancel hd).symm)
        · have hi_eq : i'.cast (Nat.sub_add_cancel hd) = i := Fin.ext rfl
          rw [hi_eq, Function.update_self]; exact Fin.ext hKi
        · intro j
          have hne_i : ((i'.succAbove j).cast (Nat.sub_add_cancel hd)) ≠ i := fun h ↦
            i'.succAbove_ne j (Fin.ext (congrArg (fun x : Fin d ↦ x.1) h))
          rw [Function.update_of_ne hne_i]
          have hK_raw : M.cellMinus e = some K := hK_eq
          dsimp only [M, e, cartesianCubeMesh] at hK_raw
          simp only [Nat.succ_ne_zero, ↓reduceIte, hk1, ↓reduceDIte] at hK_raw
          rw [← Option.some.inj hK_raw]
          have hcast :
              (((i'.succAbove j).cast (Nat.sub_add_cancel hd)).cast
                (Nat.sub_add_cancel hd).symm) = i'.succAbove j := Fin.ext rfl
          dsimp only; rw [hcast, Fin.insertNth_apply_succAbove]
      rw [hK_eq, hK_fun]
  have hline :
      ∀ (α : Fin d → Fin N) (i : Fin d) (k : ℕ) (hk : k < N),
        Relation.EqvGen (cartesianCubeMesh d N hd hN).SharesInteriorFace
          (Function.update α i ⟨0, hN⟩) (Function.update α i ⟨k, hk⟩) := by
    intro α i k
    induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk1
      exact Relation.EqvGen.trans _ _ _ (ih (by omega))
        (Relation.EqvGen.rel _ _ (hadj_step α i k hk1))
  have hto_zero :
      ∀ (m : ℕ) (_hm : m ≤ d) (α : Fin d → Fin N),
        Relation.EqvGen (cartesianCubeMesh d N hd hN).SharesInteriorFace α
          (fun j : Fin d ↦ if j.1 < m then ⟨0, hN⟩ else α j) := by
    intro m
    induction m with
    | zero =>
      intro _ α
      have hα : (fun j : Fin d ↦ if j.1 < 0 then ⟨0, hN⟩ else α j) = α := by ext j; simp
      rw [hα]
      exact @Relation.EqvGen.refl (cartesianCubeMesh d N hd hN).Cell _ α
    | succ m ih =>
      intro hm1 α
      let idx : Fin d := ⟨m, hm1⟩
      let α₁ : Fin d → Fin N := fun j : Fin d ↦ if j.1 < m then ⟨0, hN⟩ else α j
      let α₂ : Fin d → Fin N := fun j : Fin d ↦ if j.1 < m + 1 then ⟨0, hN⟩ else α j
      have hα₁_upd : Function.update α₁ idx ⟨(α idx).1, (α idx).2⟩ = α₁ := by
        ext j; by_cases hj : j = idx
        · subst hj; simp [α₁, idx]
        · rw [Function.update_of_ne hj]
      have hα₂_upd : Function.update α₁ idx ⟨0, hN⟩ = α₂ := by
        ext j; by_cases hj : j = idx
        · subst hj; simp [α₂, idx]
        · rw [Function.update_of_ne hj]
          have hval_ne : j.1 ≠ m := Fin.val_ne_of_ne hj
          dsimp only [α₁, α₂]
          by_cases hlt : j.1 < m
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j.1 < m + 1) h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ j.1 < m + 1))]
      have hstep : Relation.EqvGen M.SharesInteriorFace α₁ α₂ := by
        rw [← hα₁_upd, ← hα₂_upd]
        exact Relation.EqvGen.symm _ _ (hline α₁ idx (α idx).1 (α idx).2)
      exact Relation.EqvGen.trans _ _ _ (ih (by omega) α) hstep
  intro α₁ α₂
  have h1 := hto_zero d le_rfl α₁
  have h2 := hto_zero d le_rfl α₂
  have hz : (fun j : Fin d ↦ if j.1 < d then ⟨0, hN⟩ else α₁ j) =
      (fun j : Fin d ↦ if j.1 < d then ⟨0, hN⟩ else α₂ j) := by ext j; simp [j.2]
  rw [hz] at h1
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)

/-- Every uniform Cartesian hypercube mesh `cartesianCubeMesh d N hd hN` has at least one boundary
face. -/
theorem cartesianCubeMesh_boundaryFaces_nonempty {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (cartesianCubeMesh d N hd hN).boundaryFaces.Nonempty := by
  let e₀ : (cartesianCubeMesh d N hd hN).Face :=
    ⟨⟨0, hd⟩, (⟨0, Nat.succ_pos N⟩, fun _ ↦ ⟨0, hN⟩)⟩
  refine ⟨e₀, ?_⟩
  rw [GeometricPolytopicMesh.mem_boundaryFaces_iff, GeometricPolytopicMesh.isBoundaryFace_iff,
    cartesianCubeMesh_cellMinus_zero hd hN _ _ rfl]
  rfl

/-- For `2 ≤ N`, the uniform Cartesian hypercube mesh `cartesianCubeMesh d N hd hN` has at least
one interior face. -/
theorem cartesianCubeMesh_interiorFaces_nonempty {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hN2 : 2 ≤ N) :
    (cartesianCubeMesh d N hd hN).interiorFaces.Nonempty := by
  let e₁ : (cartesianCubeMesh d N hd hN).Face :=
    ⟨⟨0, hd⟩, (⟨1, by omega⟩, fun _ ↦ ⟨0, hN⟩)⟩
  obtain ⟨K, hK_eq, _⟩ := cartesianCubeMesh_cellMinus_interior hd hN ⟨0, hd⟩ ⟨1, by omega⟩
    (Nat.succ_ne_zero 0) (by dsimp; omega) (fun _ ↦ ⟨0, hN⟩)
  refine ⟨e₁, ?_⟩
  rw [GeometricPolytopicMesh.mem_interiorFaces_iff, GeometricPolytopicMesh.isInteriorFace_iff,
    hK_eq]
  rfl

/-- Every uniform Cartesian hypercube mesh `cartesianCubeMesh d N hd hN` is uniformly
`(cubeInvConst d, cubeTraceConst d)`-admissible across all refinements `N ≥ 1` and polynomial
degrees `p ≥ 1`. -/
theorem cartesianCubeMesh_isAdmissible {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (cartesianCubeMesh d N hd hN).IsAdmissible (cubeInvConst d) (cubeTraceConst d) := by
  rw [GeometricPolytopicMesh.isAdmissible_iff]
  refine ⟨cubeInvConst_pos hd, cubeTraceConst_pos hd, fun α p hp v hv ↦ ?_⟩
  have hℓ : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [GeometricPolytopicMesh.cellDiam_def, cartesianCubeMesh_cell_apply]
  exact ⟨sqrt_setIntegral_cubeCell_norm_polyGrad_sq_le hd _ hℓ hp hv,
    setIntegral_frontier_cubeCell_sq_le hd _ hℓ hp hv⟩

end CartesianMeshPublic

/-! ### 2. Voronoi Ball-Containment Diameter-to-Inradius Ratio -/

section VoronoiShapeRegularity

/-- In dimension `1 ≤ d`, if `Metric.ball x₀ (q / 2) ⊆ K` and `K ⊆ Metric.ball x₀ R` with
`0 < q`, then `0 < Metric.diam K` and `Metric.diam K ≤ 2 * R`. -/
theorem voronoi_diam_pos_and_le {d : ℕ} (hd : 1 ≤ d) {q R : ℝ} (hq : 0 < q)
    (x₀ : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (h_in : Metric.ball x₀ (q / 2) ⊆ K) (h_out : K ⊆ Metric.ball x₀ R) :
    0 < Metric.diam K ∧ Metric.diam K ≤ 2 * R := by
  have hK_bdd : Bornology.IsBounded K := Metric.isBounded_ball.subset h_out
  let i₀ : Fin d := ⟨0, hd⟩
  let y : EuclideanSpace ℝ (Fin d) := x₀ + (q / 4) • EuclideanSpace.single i₀ 1
  have hy_dist : dist y x₀ = q / 4 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp
  have hx₀_mem : x₀ ∈ K := h_in (Metric.mem_ball_self (by positivity))
  have hy_mem : y ∈ K := h_in (by rw [Metric.mem_ball, hy_dist]; linarith)
  have hxy_pos : 0 < dist x₀ y := by rw [dist_comm, hy_dist]; positivity
  have hdiam_pos : 0 < Metric.diam K :=
    hxy_pos.trans_le (Metric.dist_le_diam_of_mem hK_bdd hx₀_mem hy_mem)
  have hR_pos : 0 < R := by
    have := Metric.mem_ball.mp (h_out hx₀_mem)
    simpa using this
  refine ⟨hdiam_pos, Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y' hy' ↦ ?_⟩
  have hxR : dist x x₀ < R := Metric.mem_ball.mp (h_out hx)
  have hyR : dist y' x₀ < R := Metric.mem_ball.mp (h_out hy')
  calc dist x y' ≤ dist x x₀ + dist x₀ y' := dist_triangle x x₀ y'
    _ = dist x x₀ + dist y' x₀ := by rw [dist_comm x₀ y']
    _ ≤ 2 * R := by linarith

/-- **Voronoi ball-containment diameter-to-inradius lower bound**: if `K ⊂ ℝ^d` (`1 ≤ d`) satisfies
`Metric.ball x₀ (q / 2) ⊆ K` and `K ⊆ Metric.ball x₀ R` with `0 < q` and `q ≤ 2 * R`, then its
inradius-to-diameter ratio satisfies `q / (4 * R) ≤ (q / 2) / Metric.diam K`. -/
theorem voronoi_inradius_diam_ratio {d : ℕ} (hd : 1 ≤ d) {q R : ℝ} (hq : 0 < q) (hqR : q ≤ 2 * R)
    (x₀ : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (h_in : Metric.ball x₀ (q / 2) ⊆ K) (h_out : K ⊆ Metric.ball x₀ R) :
    q / (4 * R) ≤ (q / 2) / Metric.diam K := by
  obtain ⟨hdiam_pos, hdiam_le⟩ := voronoi_diam_pos_and_le hd hq x₀ h_in h_out
  have h2R_pos : 0 < 2 * R := lt_of_lt_of_le hq hqR
  rw [show q / (4 * R) = (q / 2) / (2 * R) by ring]
  exact (div_le_div_iff₀ h2R_pos hdiam_pos).mpr (mul_le_mul_of_nonneg_left hdiam_le (by positivity))

end VoronoiShapeRegularity

/-! ### 3. Anisotropic Aspect-Ratio Trace Obstruction -/

section AnisotropicObstruction

/-- Anisotropic rectangular box `(0, ε) × (0, 1)^{d - 1}` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def anisotropicBox (d : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.polyhedronBox (0 : Fin d → ℝ) (fun i : Fin d ↦ if i.1 = 0 then ε else 1) :
    Set (EuclideanSpace ℝ (Fin d)))

/-- Explicit `TauCeti.polyhedronBox` definition of
`PaperLib.PolytopalGalerkin.anisotropicBox`. -/
theorem anisotropicBox_def (d : ℕ) (ε : ℝ) :
    anisotropicBox d ε =
      (TauCeti.polyhedronBox (0 : Fin d → ℝ) (fun i : Fin d ↦ if i.1 = 0 then ε else 1) :
        Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Coordinatewise membership characterization for
`PaperLib.PolytopalGalerkin.anisotropicBox`. -/
@[grind =] theorem mem_anisotropicBox_iff {d : ℕ} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ anisotropicBox d ε ↔ ∀ i : Fin d, 0 < x i ∧ x i < if i.1 = 0 then ε else 1 :=
  TauCeti.mem_polyhedronBox_iff

/-- Every anisotropic box `anisotropicBox d ε` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_anisotropicBox (d : ℕ) (ε : ℝ) : IsOpen (anisotropicBox d ε) :=
  (TauCeti.polyhedronBox (0 : Fin d → ℝ) (fun i : Fin d ↦ if i.1 = 0 then ε else 1)).isOpen

/-- Every anisotropic box `anisotropicBox d ε` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_anisotropicBox (d : ℕ) (ε : ℝ) : Bornology.IsBounded (anisotropicBox d ε) :=
  TauCeti.isBounded_polyhedronBox (0 : Fin d → ℝ) (fun i : Fin d ↦ if i.1 = 0 then ε else 1)

/-- For `0 < ε`, `anisotropicBox d ε` is nonempty. -/
theorem nonempty_anisotropicBox (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (anisotropicBox d ε).Nonempty := by
  refine TauCeti.nonempty_polyhedronBox fun i ↦ ?_
  change (0 : ℝ) < if i.1 = 0 then ε else 1
  split_ifs
  · exact hε
  · exact zero_lt_one

/-- Exact Euclidean diameter `Metric.diam (anisotropicBox d ε) = √(ε² + (d - 1))` for `2 ≤ d`
and `0 < ε`. -/
theorem diam_anisotropicBox {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    Metric.diam (anisotropicBox d ε) = Real.sqrt (ε ^ 2 + ((d - 1 : ℕ) : ℝ)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ d)
  subst hn
  rw [Nat.add_sub_cancel n 1]
  have hsum_target :
      (∑ i : Fin (n + 1), (if i.1 = 0 then ε else (1 : ℝ)) ^ 2) = ε ^ 2 + (n : ℝ) := by
    rw [Fin.sum_univ_succ]; simp
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy ↦ ?_
    rw [mem_anisotropicBox_iff] at hx hy
    rw [dist_eq_norm, EuclideanSpace.norm_eq, ← hsum_target]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hxi := hx i; have hyi := hy i
    split_ifs at hxi hyi ⊢
    · exact sq_le_sq.mpr (by rw [abs_of_pos hε]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact sq_le_sq.mpr (by
        rw [abs_of_pos zero_lt_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [← Metric.diam_closure]
    let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
    let c := TauCeti.polyhedronBoxThreshold (0 : Fin (n + 1) → ℝ)
      (fun i : Fin (n + 1) ↦ if i.1 = 0 then ε else 1)
    have hbox : anisotropicBox (n + 1) ε = TauCeti.openPolyhedron ν c := by
      rw [anisotropicBox_def, TauCeti.openPolyhedron_polyhedronBox]
    have hcl : closure (anisotropicBox (n + 1) ε) = TauCeti.closedPolyhedron ν c :=
      hbox ▸ TauCeti.closure_openPolyhedron_eq_closedPolyhedron
        (hbox ▸ nonempty_anisotropicBox (n + 1) hε)
    let p₁ : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 fun i : Fin (n + 1) ↦ if i.1 = 0 then ε else 1
    let p₀ : EuclideanSpace ℝ (Fin (n + 1)) := 0
    have hp₁ : p₁ ∈ closure (anisotropicBox (n + 1) ε) := by
      rw [hcl, closedPolyhedron_box_eq]
      intro m
      change (0 : ℝ) ≤ (if m.1 = 0 then ε else 1) ∧
        (if m.1 = 0 then ε else 1) ≤ if m.1 = 0 then ε else 1
      split_ifs <;> exact ⟨by positivity, le_rfl⟩
    have hp₀ : p₀ ∈ closure (anisotropicBox (n + 1) ε) := by
      rw [hcl, closedPolyhedron_box_eq]
      intro m; change (0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ if m.1 = 0 then ε else 1
      split_ifs <;> exact ⟨le_rfl, by positivity⟩
    refine (Metric.dist_le_diam_of_mem (isBounded_anisotropicBox (n + 1) ε).closure
      hp₁ hp₀).trans_eq' ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, ← hsum_target]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(if i.1 = 0 then ε else (1 : ℝ)) - 0‖ ^ 2 = _
    rw [sub_zero, Real.norm_eq_abs, sq_abs]

/-- Exact $d$-dimensional Lebesgue volume integral `∫ x in anisotropicBox d ε, (1 : ℝ) ^ 2 = ε`
for `1 ≤ d` and `0 < ε`. -/
theorem setIntegral_anisotropicBox_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∫ _x in anisotropicBox d ε, (1 : ℝ) ^ 2 = ε := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr hd
  subst hn
  simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]
  let eTo : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have hmpTo : MeasurePreserving eTo volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
  have hpre : eTo ⁻¹' anisotropicBox (n + 1) ε =
      Set.univ.pi fun i : Fin (n + 1) ↦ Set.Ioo 0 (if i.1 = 0 then ε else 1) := by
    ext z; simp [eTo, mem_anisotropicBox_iff]
  rw [Measure.real, ← hmpTo.measure_preimage
    (isOpen_anisotropicBox (n + 1) ε).measurableSet.nullMeasurableSet, hpre, volume_pi_pi]
  simp_rw [Real.volume_Ioo, sub_zero]
  rw [Fin.prod_univ_succ]
  simp [ENNReal.toReal_ofReal hε.le]

private lemma toReal_measure_polyhedronFacet_anisotropicBox {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (s : Fin (n + 1) ⊕ Fin (n + 1)) :
    (μHE[n] (TauCeti.polyhedronFacet (TauCeti.polyhedronBoxNormal (ι := Fin (n + 1)))
        (TauCeti.polyhedronBoxThreshold (0 : Fin (n + 1) → ℝ)
          (fun i : Fin (n + 1) ↦ if i.1 = 0 then ε else 1)) s)).toReal =
      if (Sum.elim id id s).1 = 0 then 1 else ε := by
  let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
  let c := TauCeti.polyhedronBoxThreshold (0 : Fin (n + 1) → ℝ)
    (fun i : Fin (n + 1) ↦ if i.1 = 0 then ε else 1)
  let i : Fin (n + 1) := Sum.elim id id s
  let b : Fin (n + 1) → ℝ := fun m ↦ if m.1 = 0 then ε else 1
  have hb_pos : ∀ m : Fin (n + 1), 0 < b m := fun m ↦ by
    dsimp only [b]; split_ifs <;> [exact hε; exact zero_lt_one]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  have hlt_s : μHE[n] (TauCeti.polyhedronFacet ν c s) < ⊤ := by
    have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top
      TauCeti.norm_polyhedronBoxNormal c
      ((by rw [anisotropicBox_def, TauCeti.openPolyhedron_polyhedronBox] :
        TauCeti.openPolyhedron ν c = anisotropicBox (n + 1) ε) ▸
        isBounded_anisotropicBox (n + 1) ε) s
    rwa [hdim] at h
  have : Fact (μHE[n] (TauCeti.polyhedronFacet ν c s) < ⊤) := ⟨hlt_s⟩
  have h1 := setIntegral_polyhedronFacet_box (a := fun _ ↦ (0 : ℝ)) hb_pos s (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h1
  have hc_eq : TauCeti.polyhedronBoxThreshold (fun _ : Fin (n + 1) ↦ (0 : ℝ)) b = c := rfl
  rw [hc_eq] at h1
  change (μHE[n] (TauCeti.polyhedronFacet ν c s)).toReal = _
  rw [h1]
  let eTo : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmpTo : MeasurePreserving eTo volume volume := PiLp.volume_preserving_toLp (Fin n)
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    (TauCeti.polyhedronBox (fun _ : Fin n ↦ (0 : ℝ)) (fun j : Fin n ↦ b (i.succAbove j)) :
      Set (EuclideanSpace ℝ (Fin n)))
  have hpre : eTo ⁻¹' B = Set.univ.pi fun j : Fin n ↦ Set.Ioo 0 (b (i.succAbove j)) := by
    ext z; simp [eTo, B]
  rw [← hmpTo.measure_preimage (TauCeti.polyhedronBox _ _).isOpen.measurableSet.nullMeasurableSet,
    hpre, volume_pi_pi]
  simp_rw [Real.volume_Ioo, sub_zero]
  split_ifs with hi0
  · have hi_zero : i = 0 := Fin.ext hi0
    have hprod : (∏ j : Fin n, ENNReal.ofReal (b (i.succAbove j))) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hne0 : (i.succAbove j).1 ≠ 0 := by
        intro h0
        have heq0 : i.succAbove j = 0 := Fin.ext h0
        rw [hi_zero] at heq0
        exact Fin.succ_ne_zero j heq0
      dsimp only [b]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), ENNReal.ofReal_one]
    rw [hprod, ENNReal.toReal_one]
  · have hi_ne0 : i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hi_ne0.symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀_val : ENNReal.ofReal (b (i.succAbove j₀)) = ENNReal.ofReal ε := by
      rw [hj₀]; simp [b]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, ENNReal.ofReal (b (i.succAbove j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hne0 : (i.succAbove j).1 ≠ 0 := fun h0 ↦
        hj_ne (i.succAbove_right_injective ((Fin.ext h0).trans hj₀.symm))
      dsimp only [b]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), ENNReal.ofReal_one]
    rw [hj₀_val, hrest, mul_one, ENNReal.toReal_ofReal hε.le]

/-- Exact `(d - 1)`-dimensional Hausdorff surface integral
`∫ x in frontier (anisotropicBox d ε), (1 : ℝ) ^ 2 ∂μHE[d - 1] = 2 + 2 * (d - 1) * ε` for `2 ≤ d`
and `0 < ε`. -/
theorem setIntegral_frontier_anisotropicBox_one {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∫ _x in frontier (anisotropicBox d ε), (1 : ℝ) ^ 2 ∂μHE[d - 1] =
      2 + 2 * ((d - 1 : ℕ) : ℝ) * ε := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ d)
  subst hn
  rw [Nat.add_sub_cancel n 1]
  simp only [one_pow]
  let ν := TauCeti.polyhedronBoxNormal (ι := Fin (n + 1))
  let c := TauCeti.polyhedronBoxThreshold (0 : Fin (n + 1) → ℝ)
    (fun i : Fin (n + 1) ↦ if i.1 = 0 then ε else 1)
  have hbox : anisotropicBox (n + 1) ε = TauCeti.openPolyhedron ν c := by
    rw [anisotropicBox_def, TauCeti.openPolyhedron_polyhedronBox]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  rw [hbox]
  have hfr_area : μHE[n] (frontier (TauCeti.openPolyhedron ν c)) =
      ∑ s : Fin (n + 1) ⊕ Fin (n + 1), μHE[n] (TauCeti.polyhedronFacet ν c s) := by
    have h := TauCeti.euclideanHausdorffMeasure_frontier_openPolyhedron_eq_sum
      TauCeti.norm_polyhedronBoxNormal TauCeti.pairwise_ne_polyhedronBoxNormal c
    rwa [hdim] at h
  have hlt_top : μHE[n] (frontier (TauCeti.openPolyhedron ν c)) ≠ ⊤ := by
    rw [hfr_area]
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun s _ ↦ ?_)
    have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top
      TauCeti.norm_polyhedronBoxNormal c (hbox ▸ isBounded_anisotropicBox (n + 1) ε) s
    rwa [hdim] at h
  have : Fact (μHE[n] (frontier (TauCeti.openPolyhedron ν c)) < ⊤) :=
    ⟨lt_top_iff_ne_top.mpr hlt_top⟩
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hfr_area]
  rw [ENNReal.toReal_sum fun s _ ↦ by
    have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top
      TauCeti.norm_polyhedronBoxNormal c (hbox ▸ isBounded_anisotropicBox (n + 1) ε) s
    rw [hdim] at h; exact h.ne]
  have hterm : ∀ s : Fin (n + 1) ⊕ Fin (n + 1),
      (μHE[n] (TauCeti.polyhedronFacet ν c s)).toReal =
        if (Sum.elim id id s).1 = 0 then 1 else ε :=
    fun s ↦ toReal_measure_polyhedronFacet_anisotropicBox hε s
  simp_rw [hterm]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Fin.sum_univ_succ, Fin.val_zero, ↓reduceIte,
    Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **Anisotropic aspect-ratio trace-inverse obstruction**: in dimension `2 ≤ d`, for every
proposed trace constant `C_tr > 0`, there exists `ε > 0` such that the anisotropic box
`R = anisotropicBox d ε` violates the degree-`0` trace inverse inequality for the constant
polynomial `1`. -/
theorem exists_anisotropicBox_trace_violation {d : ℕ} (hd : 2 ≤ d) {C_tr : ℝ} (hC : 0 < C_tr) :
    ∃ ε > 0,
      let R := anisotropicBox d ε
      ∫ _x in frontier R, (1 : ℝ) ^ 2 ∂μHE[d - 1] >
        C_tr * (1 : ℝ) ^ 2 * (Metric.diam R)⁻¹ * ∫ _x in R, (1 : ℝ) ^ 2 := by
  let ε : ℝ := min (1 / 2) (1 / C_tr)
  have hε : 0 < ε := lt_min (by norm_num) (one_div_pos.mpr hC)
  have hCε : C_tr * ε ≤ 1 := by
    calc C_tr * ε ≤ C_tr * (1 / C_tr) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 := mul_one_div_cancel hC.ne'
  refine ⟨ε, hε, ?_⟩
  dsimp only
  rw [setIntegral_frontier_anisotropicBox_one hd hε,
    setIntegral_anisotropicBox_one (by omega : 1 ≤ d) hε,
    diam_anisotropicBox hd hε]
  have hd1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
  have hrad_gt1 : 1 < ε ^ 2 + ((d - 1 : ℕ) : ℝ) := by nlinarith [sq_pos_of_pos hε]
  have hdiam_gt1 : 1 < Real.sqrt (ε ^ 2 + ((d - 1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hrad_gt1
  have hinv_le1 : (Real.sqrt (ε ^ 2 + ((d - 1 : ℕ) : ℝ)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hdiam_gt1.le
  have hsurf_gt2 : 2 < 2 + 2 * ((d - 1 : ℕ) : ℝ) * ε := by
    have : 0 < 2 * ((d - 1 : ℕ) : ℝ) * ε := by positivity
    linarith
  have hrhs_le1 :
      C_tr * (1 : ℝ) ^ 2 * (Real.sqrt (ε ^ 2 + ((d - 1 : ℕ) : ℝ)))⁻¹ * ε ≤ 1 := by
    calc C_tr * (1 : ℝ) ^ 2 * (Real.sqrt (ε ^ 2 + ((d - 1 : ℕ) : ℝ)))⁻¹ * ε
        = (C_tr * ε) * (Real.sqrt (ε ^ 2 + ((d - 1 : ℕ) : ℝ)))⁻¹ := by ring
      _ ≤ 1 * 1 := mul_le_mul hCε hinv_le1 (inv_nonneg.mpr (Real.sqrt_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  linarith

end AnisotropicObstruction

end PaperLib.PolytopalGalerkin
