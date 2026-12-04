module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.SimplexMesh
public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Simplicial Broken Polynomial Spaces, Interface Traces, and Boundary Summation

Reusable mathematical infrastructure on `Vec2 = EuclideanSpace ℝ (Fin 2)` for simplicial
discontinuous Galerkin (DG) and direct discontinuous Galerkin (DDG) discretizations over planar
triangular meshes `mesh : Finset (Affine.Triangle ℝ Vec2)`:

1. **Broken polynomial spaces, closedness, and `FiniteElement` bridges**: the $L^2(\Omega)$
   submodule `brokenPolySubmodule D mesh k` of elementwise polynomials of total degree at most `k`,
   its closedness (`isClosed_brokenPolySubmodule`) and `CompleteSpace` instance, equivalence with
   `FiniteElement.brokenPolySubmodule` (`mem_brokenPolySubmodule_iff_finiteElement`), unique
   cellwise polynomial representatives `cellPoly` (`cellPoly_eq_cellPolyRep`), the piecewise
   constructor `mkBrokenPoly` (`mkBrokenPoly_ae_eq_assembleBrokenPolyFun`), the linear isomorphism
   `brokenPolyEquivPi` onto `mesh → Module.polyFunSubmodule Vec2 k`, finite dimensionality, and
   elementwise $L^2$ inner-product and norm decompositions.
2. **Interface jump/average trace operators and edge-to-element summation**: one-sided traces
   `edgeMinusTrace` and `edgePlusTrace` (homogeneous exterior trace on boundary edges), interface
   jump `edgeJump` and arithmetic average `edgeAvg`, interior orientation-invariance identities, a
   genuine piecewise-constant jump witness on `uniformTriMesh 1 Nat.one_pos`, and combinatorial and
   1D Hausdorff (`μHE[1]`) edge-to-element boundary summation formulas.

## Main declarations

* Broken polynomial space, closedness, & bridges: `brokenPolySubmodule`, `brokenPolySubmodule_def`,
  `mem_brokenPolySubmodule_iff`, `mem_brokenPolySubmodule_iff_finiteElement`,
  `polyFunSubmodule_eq_of_ae_eq_interior`, `cellPoly`, `cellPoly_mem_polyFunSubmodule`,
  `cellPoly_eq_zero_of_notMem`, `ae_eq_cellPoly_on_interior`, `cellPoly_eq_iff`,
  `cellPoly_eq_cellPolyRep`, `ae_eq_cellPoly_on_closedInterior`, `cellPoly_zero`, `cellPoly_add`,
  `cellPoly_sub`, `cellPoly_smul`, `cellPolyLM`, `partialX_cellPoly_zero`,
  `partialY_cellPoly_zero`, `grad2D_cellPoly_zero`, `mkBrokenPoly`,
  `mkBrokenPoly_ae_eq_assembleBrokenPolyFun`, `cellPoly_mkBrokenPoly`, `brokenPolyEquivPi`,
  `finiteDimensional_brokenPolySubmodule`, `isClosed_brokenPolySubmodule`,
  `instCompleteSpaceBrokenPolySubmodule`, `inner_brokenPoly_eq_sum_closedInterior`,
  `norm_sq_brokenPoly_eq_integral`, `norm_sq_brokenPoly_eq_sum_closedInterior`.
* Interface traces, orientation invariance, & edge-to-element summation: `edgeMinusTrace`,
  `edgePlusTrace`, `edgeJump`, `edgeAvg`, `edgePlusTrace_eq_zero_of_none`,
  `edgeJump_eq_neg_of_none`, `edgeAvg_eq_half_of_none`, `edgePlusTrace_eq_of_some`,
  `edgeJump_eq_of_some`, `edgeAvg_eq_of_some`, `orientedJump`, `orientedAvg`, `orientedJump_swap`,
  `orientedAvg_swap`, `norm_orientedJump_swap`, `norm_sq_orientedJump_swap`,
  `orientedJump_smul_outwardNormal2D_swap`, `orientedJump_mul_skewFlux_swap`,
  `exists_brokenPoly_interior_edgeJump_sq_pos`, `localEdgeIdx`,
  `sum_mesh_sum_triangleEdge_eq_sum_meshEdges_incidentTriangles`,
  `sum_mesh_sum_fin3_eq_sum_meshEdges`, `sum_meshEdges_trace_eq_sum_frontier`,
  `sum_meshEdges_integral_add_trace_eq_sum_frontier`, `sum_meshEdges_weight_trace_le_sum_frontier`.
-/

@[expose] public section

namespace NumericalAnalysis.DiscontinuousGalerkin

open FiniteElement.TaylorHood MeasureTheory
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal InnerProductSpace EuclideanGeometry

/-! ### 1. Broken Polynomial Space `brokenPolySubmodule` and Product Isomorphism -/

section BrokenPolynomialSpace

/-- Broken polynomial subspace $\mathbb{V}_h^k(D, \mathcal{T}_h) \subseteq L^2(D)$ consisting of
classes in `Lp ℝ 2 (volume.restrict D)` whose restriction to `D ∩ interior K.closedInterior` agrees
`volume`-almost everywhere with a polynomial in `Module.polyFunSubmodule Vec2 k` on every
`K ∈ mesh`. -/
noncomputable def brokenPolySubmodule (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) : Submodule ℝ (Lp ℝ 2 (volume.restrict D)) where
  carrier := {v : Lp ℝ 2 (volume.restrict D) |
    ∀ K ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Vec2 k,
      ∀ᵐ x ∂(volume.restrict (D ∩ interior K.closedInterior)), (v : Vec2 → ℝ) x = p x}
  zero_mem' K _ := ⟨0, Submodule.zero_mem _,
    (Lp.coeFn_zero ℝ 2 (volume.restrict D)).filter_mono
      (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))⟩
  add_mem' {v₁ v₂} hv₁ hv₂ K hK := by
    obtain ⟨p₁, hp₁, hae₁⟩ := hv₁ K hK; obtain ⟨p₂, hp₂, hae₂⟩ := hv₂ K hK
    have hadd := (Lp.coeFn_add v₁ v₂).filter_mono
      (ae_mono (Measure.restrict_mono (s := D ∩ interior K.closedInterior) (s' := D)
        Set.inter_subset_left le_rfl))
    refine ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, ?_⟩
    filter_upwards [hadd, hae₁, hae₂] with x hx h₁ h₂
    exact hx.trans (by rw [Pi.add_apply, h₁, h₂, Pi.add_apply])
  smul_mem' c {v} hv K hK := by
    obtain ⟨p, hp, hae⟩ := hv K hK
    have hsmul := (Lp.coeFn_smul c v).filter_mono
      (ae_mono (Measure.restrict_mono (s := D ∩ interior K.closedInterior) (s' := D)
        Set.inter_subset_left le_rfl))
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    filter_upwards [hsmul, hae] with x hx h₁
    exact hx.trans (by rw [Pi.smul_apply, h₁, Pi.smul_apply])

theorem brokenPolySubmodule_def (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    (brokenPolySubmodule D mesh k : Set (Lp ℝ 2 (volume.restrict D))) =
      {v : Lp ℝ 2 (volume.restrict D) | ∀ K ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Vec2 k,
        ∀ᵐ x ∂(volume.restrict (D ∩ interior K.closedInterior)), (v : Vec2 → ℝ) x = p x} := rfl

@[simp, grind =]
theorem mem_brokenPolySubmodule_iff {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} {v : Lp ℝ 2 (volume.restrict D)} :
    v ∈ brokenPolySubmodule D mesh k ↔
      ∀ K ∈ mesh, ∃ p ∈ Module.polyFunSubmodule Vec2 k,
        ∀ᵐ x ∂(volume.restrict (D ∩ interior K.closedInterior)), (v : Vec2 → ℝ) x = p x := Iff.rfl

/-- **Uniqueness of local polynomial representative**: two polynomials in
`Module.polyFunSubmodule Vec2 k` agreeing `volume`-almost everywhere on `interior K.closedInterior`
are equal everywhere on `Vec2`. -/
theorem polyFunSubmodule_eq_of_ae_eq_interior {k : ℕ} {K : Affine.Triangle ℝ Vec2}
    {p₁ p₂ : Vec2 → ℝ} (hp₁ : p₁ ∈ Module.polyFunSubmodule Vec2 k)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule Vec2 k)
    (hae : ∀ᵐ x ∂(volume.restrict (interior K.closedInterior)), p₁ x = p₂ x) :
    p₁ = p₂ := by
  let U := interior K.closedInterior
  have hne_open : IsOpen {x : Vec2 | p₁ x ≠ p₂ x} :=
    isOpen_ne_fun (continuous_of_mem_polyFunSubmodule hp₁) (continuous_of_mem_polyFunSubmodule hp₂)
  have hS_zero : volume ({x : Vec2 | p₁ x ≠ p₂ x} ∩ U) = 0 := by
    rw [← Measure.restrict_apply hne_open.measurableSet]; exact ae_iff.mp hae
  have hS_empty : {x : Vec2 | p₁ x ≠ p₂ x} ∩ U = ∅ :=
    ((hne_open.inter isOpen_interior).measure_eq_zero_iff volume).mp hS_zero
  have hU_int : (interior U).Nonempty := by
    rw [interior_interior]; exact interior_closedInterior_nonempty K
  exact sub_eq_zero.mp <|
    FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hU_int
      (Submodule.sub_mem _ hp₁ hp₂) fun x hx ↦ sub_eq_zero.mpr <| by
        by_contra hne; exact Set.eq_empty_iff_forall_notMem.mp hS_empty x ⟨hne, hx⟩

/-- Canonical polynomial representative `p_{K, v} ∈ Module.polyFunSubmodule Vec2 k` of
`v : brokenPolySubmodule D mesh k` on `K` (`0` when `K ∉ mesh`). -/
noncomputable def cellPoly (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ)
    (v : brokenPolySubmodule D mesh k) (K : Affine.Triangle ℝ Vec2) : Vec2 → ℝ := by
  classical exact if hK : K ∈ mesh then (v.2 K hK).choose else 0

/-- For every `v` and `K`, `cellPoly D mesh k v K` belongs to `Module.polyFunSubmodule Vec2 k`. -/
theorem cellPoly_mem_polyFunSubmodule (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) (v : brokenPolySubmodule D mesh k) (K : Affine.Triangle ℝ Vec2) :
    cellPoly D mesh k v K ∈ Module.polyFunSubmodule Vec2 k := by
  classical dsimp only [cellPoly]; split_ifs with hK
  · exact (v.2 K hK).choose_spec.1
  · exact Submodule.zero_mem _

/-- Outside `mesh`, `cellPoly` vanishes identically. -/
theorem cellPoly_eq_zero_of_notMem {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (v : brokenPolySubmodule D mesh k) {K : Affine.Triangle ℝ Vec2} (hK : K ∉ mesh) :
    cellPoly D mesh k v K = 0 := by
  classical simp [cellPoly, hK]

/-- Under `IsTriangularPartition2D D mesh`, `v` agrees `volume`-a.e. with `cellPoly` on
`interior K.closedInterior` for each `K ∈ mesh`. -/
theorem ae_eq_cellPoly_on_interior {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (v : brokenPolySubmodule D mesh k)
    {K : Affine.Triangle ℝ Vec2} (hK : K ∈ mesh) :
    ∀ᵐ x ∂(volume.restrict (interior K.closedInterior)),
      (v.1 : Vec2 → ℝ) x = cellPoly D mesh k v K x := by
  classical
  simp only [cellPoly, hK, ↓reduceDIte]
  exact (v.2 K hK).choose_spec.2.filter_mono
    (ae_mono (Measure.restrict_mono (Set.subset_inter (hpart.2.2 K hK) subset_rfl) le_rfl))

/-- Characterization of `cellPoly D mesh k v K` on `K ∈ mesh` under `IsTriangularPartition2D`. -/
theorem cellPoly_eq_iff {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (v : brokenPolySubmodule D mesh k)
    {K : Affine.Triangle ℝ Vec2} (hK : K ∈ mesh) (p : Vec2 → ℝ) :
    cellPoly D mesh k v K = p ↔
      p ∈ Module.polyFunSubmodule Vec2 k ∧
        ∀ᵐ x ∂(volume.restrict (interior K.closedInterior)), (v.1 : Vec2 → ℝ) x = p x := by
  refine ⟨?_, fun ⟨hp, hae⟩ ↦ polyFunSubmodule_eq_of_ae_eq_interior (K := K)
    (cellPoly_mem_polyFunSubmodule D mesh k v K) hp ?_⟩
  · rintro rfl
    exact ⟨cellPoly_mem_polyFunSubmodule D mesh k v K, ae_eq_cellPoly_on_interior hpart v hK⟩
  · filter_upwards [ae_eq_cellPoly_on_interior hpart v hK, hae] with x hx₁ hx₂
    exact hx₁.symm.trans hx₂

/-- Under `IsTriangularPartition2D D mesh`, `v` agrees `volume`-a.e. with `cellPoly` on the full
closed triangle `K.closedInterior` for each `K ∈ mesh`. -/
theorem ae_eq_cellPoly_on_closedInterior {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {k : ℕ} (hpart : IsTriangularPartition2D D mesh) (v : brokenPolySubmodule D mesh k)
    {K : Affine.Triangle ℝ Vec2} (hK : K ∈ mesh) :
    ∀ᵐ x ∂(volume.restrict K.closedInterior),
      (v.1 : Vec2 → ℝ) x = cellPoly D mesh k v K x := by
  have hae_set : (K.closedInterior : Set Vec2) =ᵐ[volume] interior K.closedInterior := by
    refine ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨hx_cl, hx_nint⟩ ↦ ?_)
      (volume_frontier_closedInterior_eq_zero K), by simp [Set.sdiff_eq_empty.mpr interior_subset]⟩
    rw [frontier, K.isClosed_closedInterior.closure_eq]; exact ⟨hx_cl, hx_nint⟩
  rw [Measure.restrict_congr_set hae_set]
  exact ae_eq_cellPoly_on_interior hpart v hK

theorem cellPoly_zero {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (K : Affine.Triangle ℝ Vec2) :
    cellPoly D mesh k 0 K = 0 := by
  classical
  by_cases hK : K ∈ mesh
  · exact (cellPoly_eq_iff hpart 0 hK 0).mpr ⟨Submodule.zero_mem _,
      (Lp.coeFn_zero ℝ 2 (volume.restrict D)).filter_mono
        (ae_mono (Measure.restrict_mono (hpart.2.2 K hK) le_rfl))⟩
  · exact cellPoly_eq_zero_of_notMem 0 hK

theorem cellPoly_add {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (v w : brokenPolySubmodule D mesh k)
    (K : Affine.Triangle ℝ Vec2) :
    cellPoly D mesh k (v + w) K = cellPoly D mesh k v K + cellPoly D mesh k w K := by
  classical
  by_cases hK : K ∈ mesh
  · refine (cellPoly_eq_iff hpart (v + w) hK _).mpr
      ⟨Submodule.add_mem _ (cellPoly_mem_polyFunSubmodule D mesh k v K)
        (cellPoly_mem_polyFunSubmodule D mesh k w K), ?_⟩
    rw [Submodule.coe_add]
    have hadd := (Lp.coeFn_add v.1 w.1).filter_mono
      (ae_mono (Measure.restrict_mono (hpart.2.2 K hK) le_rfl))
    filter_upwards [hadd, ae_eq_cellPoly_on_interior hpart v hK,
      ae_eq_cellPoly_on_interior hpart w hK] with x hx hv hw
    exact hx.trans (by rw [Pi.add_apply, hv, hw, Pi.add_apply])
  · simp [cellPoly_eq_zero_of_notMem _ hK]

theorem cellPoly_smul {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (c : ℝ) (v : brokenPolySubmodule D mesh k)
    (K : Affine.Triangle ℝ Vec2) :
    cellPoly D mesh k (c • v) K = c • cellPoly D mesh k v K := by
  classical
  by_cases hK : K ∈ mesh
  · refine (cellPoly_eq_iff hpart (c • v) hK _).mpr
      ⟨Submodule.smul_mem _ c (cellPoly_mem_polyFunSubmodule D mesh k v K), ?_⟩
    rw [Submodule.coe_smul]
    have hsmul := (Lp.coeFn_smul c v.1).filter_mono
      (ae_mono (Measure.restrict_mono (hpart.2.2 K hK) le_rfl))
    filter_upwards [hsmul, ae_eq_cellPoly_on_interior hpart v hK] with x hx hv
    exact hx.trans (by rw [Pi.smul_apply, hv, Pi.smul_apply])
  · simp [cellPoly_eq_zero_of_notMem _ hK]

theorem cellPoly_sub {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (v w : brokenPolySubmodule D mesh k)
    (K : Affine.Triangle ℝ Vec2) :
    cellPoly D mesh k (v - w) K = cellPoly D mesh k v K - cellPoly D mesh k w K := by
  rw [sub_eq_add_neg, cellPoly_add hpart, (neg_one_smul ℝ w).symm,
    cellPoly_smul hpart, neg_one_smul, sub_eq_add_neg]

/-- Linear map extracting the cell polynomial representative on `K` as an element of
`Module.polyFunSubmodule Vec2 k`. -/
noncomputable def cellPolyLM {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hpart : IsTriangularPartition2D D mesh) (k : ℕ) (K : Affine.Triangle ℝ Vec2) :
    brokenPolySubmodule D mesh k →ₗ[ℝ] Module.polyFunSubmodule Vec2 k where
  toFun v := ⟨cellPoly D mesh k v K, cellPoly_mem_polyFunSubmodule D mesh k v K⟩
  map_add' v w := Subtype.ext (cellPoly_add hpart v w K)
  map_smul' c v := Subtype.ext (cellPoly_smul hpart c v K)

theorem cellPolyLM_def {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hpart : IsTriangularPartition2D D mesh) (k : ℕ) (K : Affine.Triangle ℝ Vec2)
    (v : brokenPolySubmodule D mesh k) : (cellPolyLM hpart k K v).1 = cellPoly D mesh k v K := rfl

@[simp, grind =]
theorem cellPolyLM_apply {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hpart : IsTriangularPartition2D D mesh) (k : ℕ) (K : Affine.Triangle ℝ Vec2)
    (v : brokenPolySubmodule D mesh k) (x : Vec2) :
    (cellPolyLM hpart k K v).1 x = cellPoly D mesh k v K x := rfl

private lemma eq_const_of_mem_polyFunSubmodule_zero {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 0) : ∃ c : ℝ, p = fun _ ↦ c := by
  obtain ⟨q, hq, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  rw [MvPolynomial.mem_restrictTotalDegree, Nat.le_zero] at hq
  refine ⟨q.coeff 0, funext fun x ↦ ?_⟩
  rw [hpq x]; conv_lhs => rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq]
  rw [MvPolynomial.eval_C]

@[simp]
theorem partialX_cellPoly_zero (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (v : brokenPolySubmodule D mesh 0) (K : Affine.Triangle ℝ Vec2) :
    partialX (cellPoly D mesh 0 v K) = 0 := by
  obtain ⟨c, hc⟩ := eq_const_of_mem_polyFunSubmodule_zero
    (cellPoly_mem_polyFunSubmodule D mesh 0 v K)
  ext x; rw [hc, partialX_const, Pi.zero_apply]

@[simp]
theorem partialY_cellPoly_zero (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (v : brokenPolySubmodule D mesh 0) (K : Affine.Triangle ℝ Vec2) :
    partialY (cellPoly D mesh 0 v K) = 0 := by
  obtain ⟨c, hc⟩ := eq_const_of_mem_polyFunSubmodule_zero
    (cellPoly_mem_polyFunSubmodule D mesh 0 v K)
  ext x; rw [hc, partialY_const, Pi.zero_apply]

@[simp]
theorem grad2D_cellPoly_zero (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (v : brokenPolySubmodule D mesh 0) (K : Affine.Triangle ℝ Vec2) :
    grad2D (cellPoly D mesh 0 v K) = 0 := by
  ext x i; fin_cases i <;> simp [grad2D_zero, grad2D_one]

/-- Construct an element of `brokenPolySubmodule D mesh k` from an arbitrary family of cell
polynomials `P : mesh → Module.polyFunSubmodule Vec2 k` via piecewise indicator summation on
`interior K.closedInterior`. -/
noncomputable def mkBrokenPoly {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (P : mesh → Module.polyFunSubmodule Vec2 k) :
    brokenPolySubmodule D mesh k := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨lt_top_iff_ne_top.mpr (by
      rw [Measure.restrict_apply_univ]; exact volume_ne_top_of_isTriangularPartition2D hpart)⟩
  let g : mesh → Vec2 → ℝ := fun K ↦ Set.indicator (interior K.1.closedInterior) (P K).1
  have hg_mem : ∀ K ∈ mesh.attach, MemLp (g K) 2 (volume.restrict D) := fun K _ ↦ by
    have hcont : Continuous (P K).1 := continuous_of_mem_polyFunSubmodule (P K).2
    have hmeas : StronglyMeasurable (g K) :=
      hcont.stronglyMeasurable.indicator isOpen_interior.measurableSet
    obtain ⟨C, hC⟩ := K.1.isCompact_closedInterior.exists_bound_of_continuousOn hcont.continuousOn
    refine (memLp_top_of_bound hmeas.aestronglyMeasurable C <|
      Filter.Eventually.of_forall fun x ↦ ?_).mono_exponent (by simp)
    dsimp only [g]; by_cases hx : x ∈ interior K.1.closedInterior
    · rw [Set.indicator_of_mem hx]; exact hC x (interior_subset hx)
    · rw [Set.indicator_of_notMem hx, norm_zero]
      obtain ⟨y₀, hy₀⟩ := interior_closedInterior_nonempty K.1
      exact (norm_nonneg _).trans (hC y₀ (interior_subset hy₀))
  have hf_mem : MemLp (∑ K ∈ mesh.attach, g K) 2 (volume.restrict D) :=
    Finset.sum_induction g (fun f ↦ MemLp f 2 (volume.restrict D))
      (fun _ _ ↦ MemLp.add) MemLp.zero hg_mem
  refine ⟨hf_mem.toLp (∑ K ∈ mesh.attach, g K), fun K₀ hK₀ ↦ ⟨(P ⟨K₀, hK₀⟩).1,
    (P ⟨K₀, hK₀⟩).2, ?_⟩⟩
  have hcoe := (MemLp.coeFn_toLp hf_mem).filter_mono
    (ae_mono (Measure.restrict_mono (s := D ∩ interior K₀.closedInterior) (s' := D)
      Set.inter_subset_left le_rfl))
  have hmem_int : ∀ᵐ x ∂(volume.restrict (D ∩ interior K₀.closedInterior)),
      x ∈ interior K₀.closedInterior := by
    rw [Set.inter_eq_right.mpr (hpart.2.2 K₀ hK₀)]
    exact ae_restrict_mem isOpen_interior.measurableSet
  filter_upwards [hcoe, hmem_int] with x hx hx_int
  rw [hx, Finset.sum_apply, Finset.sum_eq_single ⟨K₀, hK₀⟩]
  · exact Set.indicator_of_mem hx_int _
  · intro K _ hne
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (hpart.2.1.2.1 K.1 K.2 K₀ hK₀ (Subtype.coe_ne_coe.mpr hne)) hx_int) _
  · intro hnot; exact (hnot (Finset.mem_attach _ ⟨K₀, hK₀⟩)).elim

@[simp]
theorem cellPoly_mkBrokenPoly {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (P : mesh → Module.polyFunSubmodule Vec2 k)
    {K : Affine.Triangle ℝ Vec2} (hK : K ∈ mesh) :
    cellPoly D mesh k (mkBrokenPoly hpart P) K = (P ⟨K, hK⟩).1 := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨lt_top_iff_ne_top.mpr (by
      rw [Measure.restrict_apply_univ]; exact volume_ne_top_of_isTriangularPartition2D hpart)⟩
  let g : mesh → Vec2 → ℝ := fun T ↦ Set.indicator (interior T.1.closedInterior) (P T).1
  have hg_mem : ∀ T ∈ mesh.attach, MemLp (g T) 2 (volume.restrict D) := fun T _ ↦ by
    have hcont : Continuous (P T).1 := continuous_of_mem_polyFunSubmodule (P T).2
    have hmeas : StronglyMeasurable (g T) :=
      hcont.stronglyMeasurable.indicator isOpen_interior.measurableSet
    obtain ⟨C, hC⟩ := T.1.isCompact_closedInterior.exists_bound_of_continuousOn hcont.continuousOn
    refine (memLp_top_of_bound hmeas.aestronglyMeasurable C <|
      Filter.Eventually.of_forall fun x ↦ ?_).mono_exponent (by simp)
    dsimp only [g]; by_cases hx : x ∈ interior T.1.closedInterior
    · rw [Set.indicator_of_mem hx]; exact hC x (interior_subset hx)
    · rw [Set.indicator_of_notMem hx, norm_zero]
      obtain ⟨y₀, hy₀⟩ := interior_closedInterior_nonempty T.1
      exact (norm_nonneg _).trans (hC y₀ (interior_subset hy₀))
  have hf_mem : MemLp (∑ T ∈ mesh.attach, g T) 2 (volume.restrict D) :=
    Finset.sum_induction g (fun f ↦ MemLp f 2 (volume.restrict D))
      (fun _ _ ↦ MemLp.add) MemLp.zero hg_mem
  refine (cellPoly_eq_iff hpart (mkBrokenPoly hpart P) hK (P ⟨K, hK⟩).1).mpr ⟨(P ⟨K, hK⟩).2, ?_⟩
  have hcoe : ∀ᵐ x ∂(volume.restrict (interior K.closedInterior)),
      ((mkBrokenPoly hpart P).1 : Vec2 → ℝ) x = (∑ T ∈ mesh.attach, g T) x := by
    have hval : (mkBrokenPoly hpart P).1 = hf_mem.toLp (∑ T ∈ mesh.attach, g T) := rfl
    rw [hval]
    exact (MemLp.coeFn_toLp hf_mem).filter_mono
      (ae_mono (Measure.restrict_mono (hpart.2.2 K hK) le_rfl))
  filter_upwards [hcoe, ae_restrict_mem isOpen_interior.measurableSet] with x hx hx_int
  rw [hx, Finset.sum_apply, Finset.sum_eq_single ⟨K, hK⟩]
  · exact Set.indicator_of_mem hx_int _
  · intro T _ hne
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (hpart.2.1.2.1 T.1 T.2 K hK (Subtype.coe_ne_coe.mpr hne)) hx_int) _
  · intro hnot; exact (hnot (Finset.mem_attach _ ⟨K, hK⟩)).elim

/-- **Elementwise $L^2$ inner-product decomposition on `brokenPolySubmodule`**: the $L^2(D)$ inner
product of `v` and `w` equals the sum over `K ∈ mesh` of the elementwise polynomial integrals on
`K.closedInterior`. -/
theorem inner_brokenPoly_eq_sum_closedInterior {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} (hpart : IsTriangularPartition2D D mesh)
    (v w : brokenPolySubmodule D mesh k) :
    ⟪(v.1 : Lp ℝ 2 (volume.restrict D)), (w.1 : Lp ℝ 2 (volume.restrict D))⟫_ℝ =
      ∑ K ∈ mesh, ∫ x in K.closedInterior, cellPoly D mesh k v K x * cellPoly D mesh k w K x := by
  rw [L2.inner_def]; simp only [RCLike.inner_apply, conj_trivial, mul_comm ((w.1 : Vec2 → ℝ) _)]
  have hK_ae : ∀ K ∈ mesh,
      (fun x ↦ (v.1 : Vec2 → ℝ) x * (w.1 : Vec2 → ℝ) x) =ᵐ[volume.restrict K.closedInterior]
        fun x ↦ cellPoly D mesh k v K x * cellPoly D mesh k w K x := fun K hK ↦ by
    filter_upwards [ae_eq_cellPoly_on_closedInterior hpart v hK,
      ae_eq_cellPoly_on_closedInterior hpart w hK] with x hv hw
    exact congrArg₂ (· * ·) hv hw
  have hint : IntegrableOn (fun x ↦ (v.1 : Vec2 → ℝ) x * (w.1 : Vec2 → ℝ) x) D volume := by
    rw [integrableOn_iff_forall_closedInterior_of_isTriangularPartition2D hpart]; intro K hK
    exact (((continuous_of_mem_polyFunSubmodule (cellPoly_mem_polyFunSubmodule D mesh k v K)).mul
      (continuous_of_mem_polyFunSubmodule
        (cellPoly_mem_polyFunSubmodule D mesh k w K))).continuousOn.integrableOn_compact
      K.isCompact_closedInterior).congr_fun_ae (hK_ae K hK).symm
  rw [setIntegral_eq_sum_closedInterior_of_isTriangularPartition2D hpart hint]
  exact Finset.sum_congr rfl fun K hK ↦ integral_congr_ae (hK_ae K hK)

/-- Squared $L^2(D)$ norm of `v : brokenPolySubmodule D mesh k` as the integral over `D`. -/
theorem norm_sq_brokenPoly_eq_integral {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} (v : brokenPolySubmodule D mesh k) :
    ‖(v.1 : Lp ℝ 2 (volume.restrict D))‖ ^ 2 = ∫ x in D, ((v.1 : Vec2 → ℝ) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp [sq]

/-- **Elementwise squared $L^2$ norm decomposition on `brokenPolySubmodule`**. -/
theorem norm_sq_brokenPoly_eq_sum_closedInterior {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} (hpart : IsTriangularPartition2D D mesh)
    (v : brokenPolySubmodule D mesh k) :
    ‖(v.1 : Lp ℝ 2 (volume.restrict D))‖ ^ 2 =
      ∑ K ∈ mesh, ∫ x in K.closedInterior, (cellPoly D mesh k v K x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_brokenPoly_eq_sum_closedInterior hpart v v]; simp [sq]

/-- **Broken polynomial product isomorphism**: under `IsTriangularPartition2D D mesh`,
`brokenPolySubmodule D mesh k` is linearly isomorphic to the product space
`mesh → Module.polyFunSubmodule Vec2 k`. -/
noncomputable def brokenPolyEquivPi {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hpart : IsTriangularPartition2D D mesh) (k : ℕ) :
    brokenPolySubmodule D mesh k ≃ₗ[ℝ] (mesh → Module.polyFunSubmodule Vec2 k) where
  toFun v K := cellPolyLM hpart k K.1 v
  map_add' v w := funext fun K ↦ Subtype.ext (cellPoly_add hpart v w K.1)
  map_smul' c v := funext fun K ↦ Subtype.ext (cellPoly_smul hpart c v K.1)
  invFun P := mkBrokenPoly hpart P
  left_inv v := by
    let u := mkBrokenPoly hpart (fun T ↦ cellPolyLM hpart k T.1 v)
    apply Subtype.ext
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← Submodule.coe_sub,
      norm_sq_brokenPoly_eq_sum_closedInterior hpart (u - v)]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    have hzero : cellPoly D mesh k (u - v) K = 0 := by
      rw [cellPoly_sub hpart, cellPoly_mkBrokenPoly hpart _ hK]; exact sub_self _
    simp [hzero]
  right_inv P := funext fun K ↦ Subtype.ext (cellPoly_mkBrokenPoly hpart P K.2)

theorem brokenPolyEquivPi_def {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hpart : IsTriangularPartition2D D mesh) (k : ℕ) (v : brokenPolySubmodule D mesh k)
    (K : mesh) : (brokenPolyEquivPi hpart k v K).1 = cellPoly D mesh k v K.1 := rfl

@[simp, grind =]
theorem brokenPolyEquivPi_apply {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hpart : IsTriangularPartition2D D mesh) (k : ℕ) (v : brokenPolySubmodule D mesh k)
    (K : mesh) (x : Vec2) :
    (brokenPolyEquivPi hpart k v K).1 x = cellPoly D mesh k v K.1 x := rfl

@[simp, grind =]
theorem brokenPolyEquivPi_symm_apply {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hpart : IsTriangularPartition2D D mesh) (k : ℕ)
    (P : mesh → Module.polyFunSubmodule Vec2 k) :
    (brokenPolyEquivPi hpart k).symm P = mkBrokenPoly hpart P := rfl

/-- Under `IsTriangularPartition2D D mesh`, `brokenPolySubmodule D mesh k` is finite-dimensional
over `ℝ`. -/
theorem finiteDimensional_brokenPolySubmodule {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hpart : IsTriangularPartition2D D mesh) (k : ℕ) :
    FiniteDimensional ℝ (brokenPolySubmodule D mesh k) :=
  Module.Finite.equiv (brokenPolyEquivPi hpart k).symm

/-- **Bridge to `FiniteElement.brokenPolySubmodule`**: under `IsTriangularPartition2D D mesh`, an
`L²(D)` element `v` lies in `brokenPolySubmodule D mesh k` iff `(v : Vec2 → ℝ)` belongs to
`FiniteElement.brokenPolySubmodule volume k (fun K : mesh ↦ interior K.1.closedInterior)`. -/
theorem mem_brokenPolySubmodule_iff_finiteElement {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} (hpart : IsTriangularPartition2D D mesh)
    (v : Lp ℝ 2 (volume.restrict D)) :
    v ∈ brokenPolySubmodule D mesh k ↔
      (v : Vec2 → ℝ) ∈ FiniteElement.brokenPolySubmodule (volume : Measure Vec2) k
        (fun K : mesh ↦ interior K.1.closedInterior) := by
  simp only [mem_brokenPolySubmodule_iff, FiniteElement.mem_brokenPolySubmodule_iff,
    Subtype.forall]
  refine forall₂_congr fun K hK ↦ ?_
  rw [Set.inter_eq_right.mpr (hpart.2.2 K hK)]
  rfl

/-- **Representative compatibility with `FiniteElement.cellPolyRep`**: on every `K : mesh`,
`cellPoly D mesh k v K` equals the canonical `FiniteElement.cellPolyRep` polynomial representative.
-/
theorem cellPoly_eq_cellPolyRep {D : Set Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (hpart : IsTriangularPartition2D D mesh) (v : brokenPolySubmodule D mesh k) (K : mesh) :
    cellPoly D mesh k v K.1 =
      (FiniteElement.cellPolyRep (volume : Measure Vec2) k
        (fun T : mesh ↦ interior T.1.closedInterior) K
        (by rw [interior_interior]; exact interior_closedInterior_nonempty K.1)
        ⟨(v.1 : Vec2 → ℝ),
          (mem_brokenPolySubmodule_iff_finiteElement hpart v.1).mp v.2⟩).1 := by
  refine (cellPoly_eq_iff hpart v K.2 _).mpr ⟨Submodule.coe_mem _, ?_⟩
  exact FiniteElement.ae_eq_cellPolyRep (volume : Measure Vec2) k
    (fun T : mesh ↦ interior T.1.closedInterior) K
    (by rw [interior_interior]; exact interior_closedInterior_nonempty K.1)
    ⟨(v.1 : Vec2 → ℝ), (mem_brokenPolySubmodule_iff_finiteElement hpart v.1).mp v.2⟩

/-- **`mkBrokenPoly` agrees a.e. with `FiniteElement.assembleBrokenPolyFun`** on every element
interior `interior K₀.closedInterior` (`K₀ ∈ mesh`). -/
theorem mkBrokenPoly_ae_eq_assembleBrokenPolyFun {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} (hpart : IsTriangularPartition2D D mesh)
    (P : mesh → Module.polyFunSubmodule Vec2 k) {K₀ : Affine.Triangle ℝ Vec2} (hK₀ : K₀ ∈ mesh) :
    ((mkBrokenPoly hpart P).1 : Vec2 → ℝ) =ᵐ[volume.restrict (interior K₀.closedInterior)]
      FiniteElement.assembleBrokenPolyFun (fun K : mesh ↦ interior K.1.closedInterior) P := by
  have hae1 : ((mkBrokenPoly hpart P).1 : Vec2 → ℝ) =ᵐ[volume.restrict (interior K₀.closedInterior)]
      (P ⟨K₀, hK₀⟩).1 := by
    have h1 := ae_eq_cellPoly_on_interior hpart (mkBrokenPoly hpart P) hK₀
    rwa [cellPoly_mkBrokenPoly hpart P hK₀] at h1
  have hae2 := FiniteElement.ae_eq_assembleBrokenPolyFun (μ := (volume : Measure Vec2))
    (cell := fun K : mesh ↦ interior K.1.closedInterior)
    (fun _ ↦ isOpen_interior.measurableSet)
    (fun K₁ K₂ hne ↦ by
      change volume (interior K₁.1.closedInterior ∩ interior K₂.1.closedInterior) = 0
      rw [(hpart.2.1.2.1 K₁.1 K₁.2 K₂.1 K₂.2 (Subtype.coe_ne_coe.mpr hne)).inter_eq,
        measure_empty]) P ⟨K₀, hK₀⟩
  exact hae1.trans hae2.symm

section ClosedSubmoduleHelpers

private noncomputable def cellIndicatorCLM (D : Set Vec2) (K : Affine.Triangle ℝ Vec2) :
    Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  let I_K := interior K.closedInterior
  let lm : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D) :=
    { toFun := fun v ↦ ((Lp.memLp v).indicator
        isOpen_interior.measurableSet.nullMeasurableSet).toLp (I_K.indicator (v : Vec2 → ℝ))
      map_add' := fun v w ↦ Lp.ext <| (MemLp.coeFn_toLp _).trans <|
        (by filter_upwards [Lp.coeFn_add v w] with x hx; by_cases h : x ∈ I_K
            · rw [Pi.add_apply, Set.indicator_of_mem h, Set.indicator_of_mem h,
                Set.indicator_of_mem h, hx, Pi.add_apply]
            · rw [Pi.add_apply, Set.indicator_of_notMem h, Set.indicator_of_notMem h,
                Set.indicator_of_notMem h, add_zero] :
          I_K.indicator ((v + w : Lp ℝ 2 (volume.restrict D)) : Vec2 → ℝ) =ᵐ[volume.restrict D]
            I_K.indicator (v : Vec2 → ℝ) + I_K.indicator (w : Vec2 → ℝ)).trans
        (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm)
      map_smul' := fun c v ↦ Lp.ext <| (MemLp.coeFn_toLp _).trans <|
        (by filter_upwards [Lp.coeFn_smul c v] with x hx; by_cases h : x ∈ I_K <;> simp [h, hx] :
          I_K.indicator ((c • v : Lp ℝ 2 (volume.restrict D)) : Vec2 → ℝ) =ᵐ[volume.restrict D]
            c • I_K.indicator (v : Vec2 → ℝ)).trans
        (((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm) }
  { toLinearMap := lm
    cont := AddMonoidHomClass.continuous_of_bound lm 1 fun v ↦ by
      rw [one_mul]; change ‖((Lp.memLp v).indicator
        isOpen_interior.measurableSet.nullMeasurableSet).toLp _‖ ≤ ‖v‖
      rw [Lp.norm_toLp, Lp.norm_def]; exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top v).ne
        (eLpNorm_indicator_le (v : Vec2 → ℝ) isOpen_interior.measurableSet.nullMeasurableSet) }

private lemma memLp_indicator_poly (D : Set Vec2) (K : Affine.Triangle ℝ Vec2) {k : ℕ}
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    MemLp ((interior K.closedInterior).indicator p) 2 (volume.restrict D) := by
  have hc := continuous_of_mem_polyFunSubmodule hp
  obtain ⟨C, hC⟩ := K.isCompact_closedInterior.exists_bound_of_continuousOn hc.continuousOn
  have hCnn : 0 ≤ C := by
    obtain ⟨y₀, hy₀⟩ := interior_closedInterior_nonempty K
    exact (norm_nonneg _).trans (hC y₀ (interior_subset hy₀))
  refine lt_of_le_of_lt ((eLpNorm_mono (g := (interior K.closedInterior).indicator (fun _ ↦ C))
    (hc.stronglyMeasurable.indicator isOpen_interior.measurableSet).aestronglyMeasurable
    fun x ↦ by
      by_cases hx : x ∈ interior K.closedInterior
      · simpa [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hCnn] using
          hC x (interior_subset hx)
      · simp [Set.indicator_of_notMem hx]).trans ?_) (ENNReal.mul_lt_top
    (ENNReal.ofReal_lt_top (r := C))
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (volume_closedInterior_ne_top K)))
  rw [eLpNorm_indicator_const isOpen_interior.measurableSet.nullMeasurableSet (by norm_num)
    (by norm_num), Real.eNorm_eq_ofReal_abs, abs_of_nonneg hCnn, ENNReal.toReal_ofNat]
  have hvle : (volume.restrict D) (interior K.closedInterior) ≤ volume K.closedInterior :=
    (Measure.restrict_apply_le _ _).trans
      (measure_mono (interior_subset (s := K.closedInterior)))
  gcongr

private noncomputable def cellPolyEmbedLM (D : Set Vec2) (K : Affine.Triangle ℝ Vec2) (k : ℕ) :
    Module.polyFunSubmodule Vec2 k →ₗ[ℝ] Lp ℝ 2 (volume.restrict D) where
  toFun p := (memLp_indicator_poly D K p.2).toLp ((interior K.closedInterior).indicator p.1)
  map_add' p q := Lp.ext <| (MemLp.coeFn_toLp _).trans <| (Filter.EventuallyEq.of_eq (by
    ext x; by_cases h : x ∈ interior K.closedInterior <;> simp [h, Submodule.coe_add])).trans
    (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c p := Lp.ext <| (MemLp.coeFn_toLp _).trans <| (Filter.EventuallyEq.of_eq (by
    ext x; by_cases h : x ∈ interior K.closedInterior <;> simp [h])).trans
    (((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)

end ClosedSubmoduleHelpers

/-- `brokenPolySubmodule D mesh k` is always closed in `Lp ℝ 2 (volume.restrict D)` (with no
mesh-partition hypothesis required). -/
theorem isClosed_brokenPolySubmodule (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) :
    IsClosed (brokenPolySubmodule D mesh k : Set (Lp ℝ 2 (volume.restrict D))) := by
  rw [show (brokenPolySubmodule D mesh k : Set (Lp ℝ 2 (volume.restrict D))) = ⋂ K ∈ mesh,
      (cellIndicatorCLM D K) ⁻¹' (LinearMap.range (cellPolyEmbedLM D K k) :
        Set (Lp ℝ 2 (volume.restrict D))) from by
    ext v; simp only [SetLike.mem_coe, mem_brokenPolySubmodule_iff, Set.mem_iInter,
      Set.mem_preimage, LinearMap.mem_range]; refine forall₂_congr fun K _ ↦ ?_
    have hrest : volume.restrict (D ∩ interior K.closedInterior) =
        (volume.restrict D).restrict (interior K.closedInterior) := by
      rw [Measure.restrict_restrict isOpen_interior.measurableSet, Set.inter_comm]
    refine ⟨fun ⟨p, hp, hae⟩ ↦ ⟨⟨p, hp⟩, Lp.ext ?_⟩, fun ⟨⟨p, hp⟩, hv_eq⟩ ↦ ⟨p, hp, ?_⟩⟩
    · rw [hrest, ae_restrict_iff' isOpen_interior.measurableSet] at hae
      exact (MemLp.coeFn_toLp (memLp_indicator_poly D K hp)).trans ((by
        filter_upwards [hae] with x hx; by_cases h : x ∈ interior K.closedInterior
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; exact (hx h).symm
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h] :
        (interior K.closedInterior).indicator p =ᵐ[volume.restrict D]
          (interior K.closedInterior).indicator (v : Vec2 → ℝ)).trans
        (MemLp.coeFn_toLp ((Lp.memLp v).indicator
          isOpen_interior.measurableSet.nullMeasurableSet)).symm)
    · rw [hrest, ae_restrict_iff' isOpen_interior.measurableSet]
      have hcoe := (MemLp.coeFn_toLp (memLp_indicator_poly D K hp)).symm.trans
        ((Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : Vec2 → ℝ)) hv_eq)).trans
        (MemLp.coeFn_toLp ((Lp.memLp v).indicator isOpen_interior.measurableSet.nullMeasurableSet)))
      filter_upwards [hcoe] with x hx hmem; simpa [Set.indicator_of_mem hmem] using hx.symm]
  refine isClosed_biInter fun K _ ↦ ?_
  have : FiniteDimensional ℝ (LinearMap.range (cellPolyEmbedLM D K k)) :=
    LinearMap.finiteDimensional_range _
  exact (LinearMap.range (cellPolyEmbedLM D K k)).isClosed_of_finiteDimensional.preimage
    (cellIndicatorCLM D K).continuous

instance instCompleteSpaceBrokenPolySubmodule (D : Set Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    CompleteSpace (brokenPolySubmodule D mesh k) :=
  (isClosed_brokenPolySubmodule D mesh k).completeSpace_coe

end BrokenPolynomialSpace

/-! ### 2. Interface Jump/Average Operators and Edge-to-Element Summation -/

section InterfaceTraceDefs

variable {F : Type*}

/-- Canonical `K⁻` trace `x ↦ ψ (edgeMinusTri mesh e) x` of a cellwise family `ψ` along `e`. -/
noncomputable def edgeMinusTrace (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) : F :=
  ψ (edgeMinusTri mesh e) x

theorem edgeMinusTrace_def (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeMinusTrace mesh ψ e x = ψ (edgeMinusTri mesh e) x := rfl

/-- Canonical `K⁺` trace of a cellwise family `ψ` along `e` (`ψ K_plus` on interior edges and
homogeneous exterior trace `0` on boundary edges). -/
noncomputable def edgePlusTrace [Zero F] (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) : F :=
  match edgePlusTri? mesh e with
  | some K_plus => ψ K_plus x
  | none => 0

theorem edgePlusTrace_def [Zero F] (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgePlusTrace mesh ψ e x =
      match edgePlusTri? mesh e with | some K_plus => ψ K_plus x | none => 0 := rfl

/-- On an interior edge (`edgePlusTri? mesh e = some K_plus`), `edgePlusTrace = ψ K_plus`. -/
theorem edgePlusTrace_eq_of_some [Zero F] {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    {K_plus : Affine.Triangle ℝ Vec2} (h : edgePlusTri? mesh e = some K_plus)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgePlusTrace mesh ψ e x = ψ K_plus x := by rw [edgePlusTrace_def, h]

/-- On a boundary edge (`edgePlusTri? mesh e = none`), `edgePlusTrace` vanishes. -/
theorem edgePlusTrace_eq_zero_of_none [Zero F] {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {e : Set Vec2} (h : edgePlusTri? mesh e = none)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgePlusTrace mesh ψ e x = 0 := by rw [edgePlusTrace_def, h]

/-- Interface jump `⟦ψ⟧_e(x) = ψ_e⁺(x) - ψ_e⁻(x)` across `e`. -/
noncomputable def edgeJump [AddCommGroup F] (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) : F :=
  edgePlusTrace mesh ψ e x - edgeMinusTrace mesh ψ e x

theorem edgeJump_def [AddCommGroup F] (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeJump mesh ψ e x = edgePlusTrace mesh ψ e x - edgeMinusTrace mesh ψ e x := rfl

/-- Interface arithmetic average `{{ψ}}_e(x) = (1 / 2) • (ψ_e⁺(x) + ψ_e⁻(x))` across `e`. -/
noncomputable def edgeAvg [AddCommGroup F] [Module ℝ F] (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) : F :=
  (1 / 2 : ℝ) • (edgePlusTrace mesh ψ e x + edgeMinusTrace mesh ψ e x)

theorem edgeAvg_def [AddCommGroup F] [Module ℝ F] (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeAvg mesh ψ e x = (1 / 2 : ℝ) • (edgePlusTrace mesh ψ e x + edgeMinusTrace mesh ψ e x) :=
  rfl

end InterfaceTraceDefs

section InterfaceTraceGroupLinearity

variable {F : Type*} [AddCommGroup F]

@[simp]
theorem edgeMinusTrace_zero (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) (x : Vec2) :
    edgeMinusTrace mesh (0 : Affine.Triangle ℝ Vec2 → Vec2 → F) e x = 0 := rfl

theorem edgeMinusTrace_add (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeMinusTrace mesh (ψ₁ + ψ₂) e x = edgeMinusTrace mesh ψ₁ e x + edgeMinusTrace mesh ψ₂ e x :=
  rfl

theorem edgeMinusTrace_sub (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeMinusTrace mesh (ψ₁ - ψ₂) e x = edgeMinusTrace mesh ψ₁ e x - edgeMinusTrace mesh ψ₂ e x :=
  rfl

@[simp]
theorem edgePlusTrace_zero (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) (x : Vec2) :
    edgePlusTrace mesh (0 : Affine.Triangle ℝ Vec2 → Vec2 → F) e x = 0 := by
  rw [edgePlusTrace_def]; cases edgePlusTri? mesh e <;> rfl

theorem edgePlusTrace_add (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgePlusTrace mesh (ψ₁ + ψ₂) e x = edgePlusTrace mesh ψ₁ e x + edgePlusTrace mesh ψ₂ e x := by
  rw [edgePlusTrace_def, edgePlusTrace_def, edgePlusTrace_def]
  cases edgePlusTri? mesh e <;> simp

theorem edgePlusTrace_sub (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgePlusTrace mesh (ψ₁ - ψ₂) e x = edgePlusTrace mesh ψ₁ e x - edgePlusTrace mesh ψ₂ e x := by
  rw [edgePlusTrace_def, edgePlusTrace_def, edgePlusTrace_def]
  cases edgePlusTri? mesh e <;> simp

@[simp]
theorem edgeJump_zero (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) (x : Vec2) :
    edgeJump mesh (0 : Affine.Triangle ℝ Vec2 → Vec2 → F) e x = 0 := by simp [edgeJump_def]

theorem edgeJump_add (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeJump mesh (ψ₁ + ψ₂) e x = edgeJump mesh ψ₁ e x + edgeJump mesh ψ₂ e x := by
  rw [edgeJump_def, edgeJump_def, edgeJump_def, edgePlusTrace_add, edgeMinusTrace_add]; abel

theorem edgeJump_sub (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeJump mesh (ψ₁ - ψ₂) e x = edgeJump mesh ψ₁ e x - edgeJump mesh ψ₂ e x := by
  rw [edgeJump_def, edgeJump_def, edgeJump_def, edgePlusTrace_sub, edgeMinusTrace_sub]; abel

/-- On a boundary edge (`edgePlusTri? mesh e = none`), `edgeJump = -edgeMinusTrace`. -/
theorem edgeJump_eq_neg_of_none {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    (h : edgePlusTri? mesh e = none) (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgeJump mesh ψ e x = -edgeMinusTrace mesh ψ e x := by
  rw [edgeJump_def, edgePlusTrace_eq_zero_of_none h, zero_sub]

/-- On an interior edge (`edgePlusTri? mesh e = some K_plus`),
`edgeJump = ψ K_plus - ψ (edgeMinusTri mesh e)`. -/
theorem edgeJump_eq_of_some {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    {K_plus : Affine.Triangle ℝ Vec2} (h : edgePlusTri? mesh e = some K_plus)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgeJump mesh ψ e x = ψ K_plus x - ψ (edgeMinusTri mesh e) x := by
  rw [edgeJump_def, edgePlusTrace_eq_of_some h, edgeMinusTrace_def]

end InterfaceTraceGroupLinearity

section InterfaceTraceModuleLinearity

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem edgeMinusTrace_smul (mesh : Finset (Affine.Triangle ℝ Vec2)) (c : ℝ)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeMinusTrace mesh (c • ψ) e x = c • edgeMinusTrace mesh ψ e x := rfl

theorem edgePlusTrace_smul (mesh : Finset (Affine.Triangle ℝ Vec2)) (c : ℝ)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgePlusTrace mesh (c • ψ) e x = c • edgePlusTrace mesh ψ e x := by
  rw [edgePlusTrace_def, edgePlusTrace_def]; cases edgePlusTri? mesh e <;> simp

theorem edgeJump_smul (mesh : Finset (Affine.Triangle ℝ Vec2)) (c : ℝ)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeJump mesh (c • ψ) e x = c • edgeJump mesh ψ e x := by
  rw [edgeJump_def, edgeJump_def, edgePlusTrace_smul, edgeMinusTrace_smul, smul_sub]

@[simp]
theorem edgeAvg_zero (mesh : Finset (Affine.Triangle ℝ Vec2)) (e : Set Vec2) (x : Vec2) :
    edgeAvg mesh (0 : Affine.Triangle ℝ Vec2 → Vec2 → F) e x = 0 := by simp [edgeAvg_def]

theorem edgeAvg_add (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeAvg mesh (ψ₁ + ψ₂) e x = edgeAvg mesh ψ₁ e x + edgeAvg mesh ψ₂ e x := by
  rw [edgeAvg_def, edgeAvg_def, edgeAvg_def, edgePlusTrace_add, edgeMinusTrace_add, ← smul_add]
  exact congrArg ((1 / 2 : ℝ) • ·) (by abel)

theorem edgeAvg_sub (mesh : Finset (Affine.Triangle ℝ Vec2))
    (ψ₁ ψ₂ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeAvg mesh (ψ₁ - ψ₂) e x = edgeAvg mesh ψ₁ e x - edgeAvg mesh ψ₂ e x := by
  rw [edgeAvg_def, edgeAvg_def, edgeAvg_def, edgePlusTrace_sub, edgeMinusTrace_sub, ← smul_sub]
  exact congrArg ((1 / 2 : ℝ) • ·) (by abel)

theorem edgeAvg_smul (mesh : Finset (Affine.Triangle ℝ Vec2)) (c : ℝ)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (e : Set Vec2) (x : Vec2) :
    edgeAvg mesh (c • ψ) e x = c • edgeAvg mesh ψ e x := by
  rw [edgeAvg_def, edgeAvg_def, edgePlusTrace_smul, edgeMinusTrace_smul, ← smul_add,
    smul_comm (1 / 2 : ℝ) c]

/-- On a boundary edge (`edgePlusTri? mesh e = none`), `edgeAvg = (1 / 2) • edgeMinusTrace`. -/
theorem edgeAvg_eq_half_of_none {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    (h : edgePlusTri? mesh e = none) (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgeAvg mesh ψ e x = (1 / 2 : ℝ) • edgeMinusTrace mesh ψ e x := by
  rw [edgeAvg_def, edgePlusTrace_eq_zero_of_none h, zero_add]

/-- On an interior edge (`edgePlusTri? mesh e = some K_plus`),
`edgeAvg = (1 / 2) • (ψ K_plus + ψ (edgeMinusTri mesh e))`. -/
theorem edgeAvg_eq_of_some {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    {K_plus : Affine.Triangle ℝ Vec2} (h : edgePlusTri? mesh e = some K_plus)
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgeAvg mesh ψ e x = (1 / 2 : ℝ) • (ψ K_plus x + ψ (edgeMinusTri mesh e) x) := by
  rw [edgeAvg_def, edgePlusTrace_eq_of_some h, edgeMinusTrace_def]

end InterfaceTraceModuleLinearity

section OrientationInvariance

/-- Jump `ψ K_plus x - ψ K_minus x` of a cellwise family `ψ` with respect to an ordered adjacent
triangle pair `(K_minus, K_plus)`. -/
def orientedJump {F : Type*} [AddCommGroup F] (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F)
    (K_minus K_plus : Affine.Triangle ℝ Vec2) (x : Vec2) : F :=
  ψ K_plus x - ψ K_minus x

theorem orientedJump_def {F : Type*} [AddCommGroup F] (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F)
    (K_minus K_plus : Affine.Triangle ℝ Vec2) (x : Vec2) :
    orientedJump ψ K_minus K_plus x = ψ K_plus x - ψ K_minus x := rfl

/-- Average `(1 / 2) • (ψ K_plus x + ψ K_minus x)` with respect to `(K_minus, K_plus)`. -/
noncomputable def orientedAvg {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (K_minus K_plus : Affine.Triangle ℝ Vec2)
    (x : Vec2) : F :=
  (1 / 2 : ℝ) • (ψ K_plus x + ψ K_minus x)

theorem orientedAvg_def {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (K_minus K_plus : Affine.Triangle ℝ Vec2) (x : Vec2) :
    orientedAvg ψ K_minus K_plus x = (1 / 2 : ℝ) • (ψ K_plus x + ψ K_minus x) := rfl

/-- On an interior edge (`edgePlusTri? mesh e = some K_plus`), `edgeJump` coincides with
`orientedJump ψ (edgeMinusTri mesh e) K_plus`. -/
theorem edgeJump_eq_orientedJump_of_some {F : Type*} [AddCommGroup F]
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2} {K_plus : Affine.Triangle ℝ Vec2}
    (h : edgePlusTri? mesh e = some K_plus) (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgeJump mesh ψ e x = orientedJump ψ (edgeMinusTri mesh e) K_plus x := by
  rw [edgeJump_def, edgePlusTrace_def, h, edgeMinusTrace_def, orientedJump_def]

/-- On an interior edge (`edgePlusTri? mesh e = some K_plus`), `edgeAvg` coincides with
`orientedAvg ψ (edgeMinusTri mesh e) K_plus`. -/
theorem edgeAvg_eq_orientedAvg_of_some {F : Type*} [AddCommGroup F] [Module ℝ F]
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2} {K_plus : Affine.Triangle ℝ Vec2}
    (h : edgePlusTri? mesh e = some K_plus) (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (x : Vec2) :
    edgeAvg mesh ψ e x = orientedAvg ψ (edgeMinusTri mesh e) K_plus x :=
  edgeAvg_eq_of_some h ψ x

/-- Reversing `(K₁, K₂) ↦ (K₂, K₁)` negates `orientedJump`. -/
theorem orientedJump_swap {F : Type*} [AddCommGroup F] (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F)
    (K₁ K₂ : Affine.Triangle ℝ Vec2) (x : Vec2) :
    orientedJump ψ K₂ K₁ x = -orientedJump ψ K₁ K₂ x := (neg_sub (ψ K₂ x) (ψ K₁ x)).symm

/-- Reversing `(K₁, K₂) ↦ (K₂, K₁)` preserves `orientedAvg`. -/
theorem orientedAvg_swap {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (K₁ K₂ : Affine.Triangle ℝ Vec2) (x : Vec2) :
    orientedAvg ψ K₂ K₁ x = orientedAvg ψ K₁ K₂ x := congrArg ((1 / 2 : ℝ) • ·) (add_comm _ _)

/-- Reversing `(K₁, K₂) ↦ (K₂, K₁)` preserves `‖orientedJump‖`. -/
theorem norm_orientedJump_swap {F : Type*} [NormedAddCommGroup F]
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (K₁ K₂ : Affine.Triangle ℝ Vec2) (x : Vec2) :
    ‖orientedJump ψ K₂ K₁ x‖ = ‖orientedJump ψ K₁ K₂ x‖ := by rw [orientedJump_swap, norm_neg]

/-- Reversing `(K₁, K₂) ↦ (K₂, K₁)` preserves `‖orientedJump‖ ^ 2`. -/
theorem norm_sq_orientedJump_swap {F : Type*} [NormedAddCommGroup F]
    (ψ : Affine.Triangle ℝ Vec2 → Vec2 → F) (K₁ K₂ : Affine.Triangle ℝ Vec2) (x : Vec2) :
    ‖orientedJump ψ K₂ K₁ x‖ ^ 2 = ‖orientedJump ψ K₁ K₂ x‖ ^ 2 := by rw [norm_orientedJump_swap]

/-- **Normal-jump orientation invariance**: across any shared edge `triangleEdge K₁ i₁ =
triangleEdge K₂ i₂` of disjoint-interior triangles, `orientedJump φ K₁ K₂ x • outwardNormal2D K₁ i₁`
is invariant under swapping `(K₁, i₁)` and `(K₂, i₂)`. -/
theorem orientedJump_smul_outwardNormal2D_swap (φ : Affine.Triangle ℝ Vec2 → Vec2 → ℝ)
    {K₁ K₂ : Affine.Triangle ℝ Vec2} {i₁ i₂ : Fin 3}
    (hdisj : Disjoint (interior K₁.closedInterior) (interior K₂.closedInterior))
    (hedge : triangleEdge K₁ i₁ = triangleEdge K₂ i₂) (x : Vec2) :
    orientedJump φ K₂ K₁ x • outwardNormal2D K₂ i₂ =
      orientedJump φ K₁ K₂ x • outwardNormal2D K₁ i₁ := by
  rw [orientedJump_swap, outwardNormal2D_eq_neg_of_shared_edge hdisj hedge, neg_smul_neg]

/-- **Skew-symmetric flux pairing invariance**: across any shared interior edge, pairing
`orientedJump φ` with any numerical flux `G` satisfying
`G (φ K₁ x) (φ K₂ x) (-outwardNormal2D K₁ i₁) = -G (φ K₂ x) (φ K₁ x) (outwardNormal2D K₁ i₁)` is
orientation-independent. -/
theorem orientedJump_mul_skewFlux_swap (φ : Affine.Triangle ℝ Vec2 → Vec2 → ℝ)
    (G : ℝ → ℝ → Vec2 → ℝ) {K₁ K₂ : Affine.Triangle ℝ Vec2} {i₁ i₂ : Fin 3}
    (hdisj : Disjoint (interior K₁.closedInterior) (interior K₂.closedInterior))
    (hedge : triangleEdge K₁ i₁ = triangleEdge K₂ i₂) (x : Vec2)
    (hskew : G (φ K₁ x) (φ K₂ x) (-outwardNormal2D K₁ i₁) =
      -G (φ K₂ x) (φ K₁ x) (outwardNormal2D K₁ i₁)) :
    orientedJump φ K₂ K₁ x * G (φ K₁ x) (φ K₂ x) (outwardNormal2D K₂ i₂) =
      orientedJump φ K₁ K₂ x * G (φ K₂ x) (φ K₁ x) (outwardNormal2D K₁ i₁) := by
  rw [orientedJump_swap, outwardNormal2D_eq_neg_of_shared_edge hdisj hedge, hskew, neg_mul_neg]

end OrientationInvariance

section DiscontinuityWitness

/-- **Genuine interior jump witness on `brokenPolySubmodule`**: on `uniformTriMesh 1 Nat.one_pos`,
there exist a piecewise-constant broken polynomial `v : brokenPolySubmodule unitSquareOpen ... 0`
and an interior interface `e ∈ meshEdges (uniformTriMesh 1 Nat.one_pos)` (`card = 2`) on which
`0 < ∫ x in e, (edgeJump _ (cellPoly _ _ 0 v) e x) ^ 2 ∂μHE[1]`. -/
theorem exists_brokenPoly_interior_edgeJump_sq_pos :
    ∃ (v : brokenPolySubmodule unitSquareOpen (uniformTriMesh 1 Nat.one_pos) 0)
      (e : Set Vec2),
      e ∈ meshEdges (uniformTriMesh 1 Nat.one_pos) ∧
      (incidentTriangles (uniformTriMesh 1 Nat.one_pos) e).card = 2 ∧
      0 < ∫ x in e,
        (edgeJump (uniformTriMesh 1 Nat.one_pos)
          (cellPoly unitSquareOpen (uniformTriMesh 1 Nat.one_pos) 0 v) e x) ^ 2 ∂μHE[1] := by
  classical
  let mesh₁ := uniformTriMesh 1 Nat.one_pos
  let z0 : Fin 1 := ⟨0, Nat.one_pos⟩
  let T₀ := lowerTri 1 Nat.one_pos z0 z0
  let T₁ := upperTri 1 Nat.one_pos z0 z0
  have hT₀ : T₀ ∈ mesh₁ := lowerTri_mem_uniformTriMesh Nat.one_pos z0 z0
  have hT₁ : T₁ ∈ mesh₁ := upperTri_mem_uniformTriMesh Nat.one_pos z0 z0
  have hne : T₀ ≠ T₁ := fun h ↦ by
    have h1 := congrArg (fun T : Affine.Triangle ℝ Vec2 ↦ T.points 1 1) h; simp [T₀, T₁, z0] at h1
  let e : Set Vec2 := triangleEdge T₁ 2
  have he_mesh : e ∈ meshEdges mesh₁ := triangleEdge_mem_meshEdges hT₁ 2
  have he_seg : e = segment ℝ (gridPoint 1 0 0) (gridPoint 1 1 1) := by
    simp [e, triangleEdge_eq_segment, T₁, z0]
  have hT₀_edge : triangleEdge T₀ 1 = e := by
    rw [he_seg, triangleEdge_eq_segment]
    simp only [Fin.reduceAdd, Fin.isValue, T₀, z0, lowerTri_points_zero, lowerTri_points_two]
    exact segment_symm ℝ _ _
  have hT₀_inc : T₀ ∈ incidentTriangles mesh₁ e := mem_incidentTriangles_iff.mpr ⟨hT₀, 1, hT₀_edge⟩
  have hT₁_inc : T₁ ∈ incidentTriangles mesh₁ e := mem_incidentTriangles_iff.mpr ⟨hT₁, 2, rfl⟩
  have hconf := isConformingTriangulation2D_uniformTriMesh 1 Nat.one_pos
  have hcard : (incidentTriangles mesh₁ e).card = 2 := by
    rcases card_incidentTriangles_eq_one_or_two hconf he_mesh with h1 | h2
    · obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp h1
      exact (hne ((Finset.mem_singleton.mp (hK₀ ▸ hT₀_inc)).trans
        (Finset.mem_singleton.mp (hK₀ ▸ hT₁_inc)).symm)).elim
    · exact h2
  have h1_mem : (fun _ : Vec2 ↦ (1 : ℝ)) ∈ Module.polyFunSubmodule Vec2 0 :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨1, by rw [MvPolynomial.mem_restrictTotalDegree]; simp, fun _ ↦ by simp⟩
  let hpart := isTriangularPartition2D_uniformTriMesh 1 Nat.one_pos
  let P : mesh₁ → Module.polyFunSubmodule Vec2 0 :=
    fun K ↦ if K.1 = T₀ then ⟨fun _ ↦ 1, h1_mem⟩ else 0
  let v := mkBrokenPoly hpart P
  obtain ⟨_, K_plus, hplus, hKp_ne, hpair, -, -⟩ :=
    (edgeOrientation_of_isConformingTriangulation2D hconf he_mesh).resolve_left
      fun h ↦ by linarith [h.1, hcard]
  have hsub : ({T₀, T₁} : Finset _) = incidentTriangles mesh₁ e :=
    Finset.eq_of_subset_of_card_le
      (fun K hK ↦ by
        rcases Finset.mem_insert.mp hK with rfl | hK2
        · exact hT₀_inc
        · exact Finset.mem_singleton.mp hK2 ▸ hT₁_inc)
      (by rw [hcard, Finset.card_pair hne])
  have hKm_mem : edgeMinusTri mesh₁ e ∈ ({T₀, T₁} : Set (Affine.Triangle ℝ Vec2)) := by
    have hm := edgeMinusTri_mem (incidentTriangles_nonempty_of_mem_meshEdges he_mesh)
    rw [← hsub] at hm; simpa using hm
  have hKp_mem : K_plus ∈ ({T₀, T₁} : Set (Affine.Triangle ℝ Vec2)) := by
    have hp : K_plus ∈ (incidentTriangles mesh₁ e : Set _) := by rw [hpair]; simp
    rw [← hsub] at hp; simpa using hp
  have hjump_sq : ∀ x : Vec2,
      (edgeJump mesh₁ (cellPoly unitSquareOpen mesh₁ 0 v) e x) ^ 2 = 1 := fun x ↦ by
    rw [edgeJump_eq_of_some hplus]
    have hc₀ : cellPoly unitSquareOpen mesh₁ 0 v T₀ x = 1 := by
      rw [cellPoly_mkBrokenPoly hpart P hT₀]; simp [P]
    have hc₁ : cellPoly unitSquareOpen mesh₁ 0 v T₁ x = 0 := by
      rw [cellPoly_mkBrokenPoly hpart P hT₁]; simp [P, hne.symm]
    rcases hKm_mem with hm₀ | hm₁ <;> rcases hKp_mem with hp₀ | hp₁
    · exact absurd (hp₀.trans hm₀.symm) hKp_ne
    · rw [Set.mem_singleton_iff] at hp₁; rw [hm₀, hp₁, hc₁, hc₀]; norm_num
    · rw [Set.mem_singleton_iff] at hm₁; rw [hm₁, hp₀, hc₀, hc₁]; norm_num
    · rw [Set.mem_singleton_iff] at hm₁ hp₁; exact absurd (hp₁.trans hm₁.symm) hKp_ne
  refine ⟨v, e, he_mesh, hcard, ?_⟩
  change 0 < ∫ x in e, (edgeJump mesh₁ (cellPoly unitSquareOpen mesh₁ 0 v) e x) ^ 2 ∂μHE[1]
  simp_rw [hjump_sq]
  rw [he_seg, setIntegral_const, smul_eq_mul, mul_one, measureReal_segment_euclideanHausdorff1]
  refine dist_pos.mpr fun h ↦ ?_
  have h0 := congrArg (fun u : Vec2 ↦ u 0) h
  rw [gridPoint_zero, gridPoint_zero] at h0; norm_num at h0

end DiscontinuityWitness

section EdgeToElementSummation

/-- Local edge index `i : Fin 3` of `e` on `K` when `∃ i, triangleEdge K i = e` (`0` otherwise). -/
noncomputable def localEdgeIdx (K : Affine.Triangle ℝ Vec2) (e : Set Vec2) : Fin 3 := by
  classical exact if h : ∃ i : Fin 3, triangleEdge K i = e then h.choose else 0

/-- When `e` is an edge of `K`, `triangleEdge K (localEdgeIdx K e) = e`. -/
theorem triangleEdge_localEdgeIdx {K : Affine.Triangle ℝ Vec2} {e : Set Vec2}
    (h : ∃ i : Fin 3, triangleEdge K i = e) : triangleEdge K (localEdgeIdx K e) = e := by
  classical simp only [localEdgeIdx, h, ↓reduceDIte]; exact h.choose_spec

/-- Uniqueness characterization of `localEdgeIdx K e` when `∃ i, triangleEdge K i = e`. -/
theorem localEdgeIdx_eq_iff {K : Affine.Triangle ℝ Vec2} {e : Set Vec2}
    (h : ∃ i : Fin 3, triangleEdge K i = e) (i : Fin 3) :
    localEdgeIdx K e = i ↔ triangleEdge K i = e :=
  ⟨fun hi ↦ hi ▸ triangleEdge_localEdgeIdx h,
    fun hi ↦ triangleEdge_injective K ((triangleEdge_localEdgeIdx h).trans hi.symm)⟩

/-- On `edgeMinusTri mesh e`, `localEdgeIdx` coincides with `edgeMinusIdx mesh e` whenever
`(incidentTriangles mesh e).Nonempty`. -/
theorem localEdgeIdx_edgeMinusTri {mesh : Finset (Affine.Triangle ℝ Vec2)} {e : Set Vec2}
    (h : (incidentTriangles mesh e).Nonempty) :
    localEdgeIdx (edgeMinusTri mesh e) e = edgeMinusIdx mesh e :=
  (localEdgeIdx_eq_iff (mem_incidentTriangles_iff.mp (edgeMinusTri_mem h)).2 _).mpr
    (triangleEdge_edgeMinusTri_edgeMinusIdx h)

private lemma sum_mesh_sum_fin3_eq_sum_incidentTriangles {M : Type*} [AddCommMonoid M]
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (Φ : Affine.Triangle ℝ Vec2 → Fin 3 → M) :
    ∑ K ∈ mesh, ∑ i : Fin 3, Φ K i =
      ∑ e ∈ meshEdges mesh, ∑ K ∈ incidentTriangles mesh e, Φ K (localEdgeIdx K e) := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to fun p hp ↦
    triangleEdge_mem_meshEdges (Finset.mem_product.mp hp).1 p.2]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by
      obtain ⟨hprod, heq⟩ := Finset.mem_filter.mp hp
      exact mem_incidentTriangles_iff.mpr ⟨(Finset.mem_product.mp hprod).1, p.2, heq⟩)
    (fun p₁ hp₁ p₂ hp₂ (hK : p₁.1 = p₂.1) ↦ by
      obtain ⟨_, he₁⟩ := Finset.mem_filter.mp hp₁; obtain ⟨_, he₂⟩ := Finset.mem_filter.mp hp₂
      exact Prod.ext hK (triangleEdge_injective p₂.1 ((hK ▸ he₁).trans he₂.symm)))
    (fun K hK ↦ by
      obtain ⟨hKm, hex⟩ := mem_incidentTriangles_iff.mp hK
      exact ⟨(K, localEdgeIdx K e), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hKm, Finset.mem_univ _⟩, triangleEdge_localEdgeIdx hex⟩, rfl⟩)
    (fun p hp ↦ by
      obtain ⟨_, heq⟩ := Finset.mem_filter.mp hp
      rw [(localEdgeIdx_eq_iff ⟨p.2, heq⟩ p.2).mpr heq])

/-- **Fiberwise edge-to-element double sum**: summing `g K (triangleEdge K i)` over `K ∈ mesh` and
`i : Fin 3` equals summing `g K e` over `e ∈ meshEdges mesh` and `K ∈ incidentTriangles mesh e`. -/
theorem sum_mesh_sum_triangleEdge_eq_sum_meshEdges_incidentTriangles {M : Type*} [AddCommMonoid M]
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (g : Affine.Triangle ℝ Vec2 → Set Vec2 → M) :
    ∑ K ∈ mesh, ∑ i : Fin 3, g K (triangleEdge K i) =
      ∑ e ∈ meshEdges mesh, ∑ K ∈ incidentTriangles mesh e, g K e := by
  rw [sum_mesh_sum_fin3_eq_sum_incidentTriangles mesh (fun K i ↦ g K (triangleEdge K i))]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun K hK ↦ ?_
  rw [triangleEdge_localEdgeIdx (mem_incidentTriangles_iff.mp hK).2]

/-- **Conforming edge-to-element double-sum decomposition**: in any conforming planar triangulation,
summing `Φ K i` over all elements `K ∈ mesh` and local edges `i : Fin 3` equals summing the `K⁻`
and optional `K⁺` contributions over `e ∈ meshEdges mesh`. -/
theorem sum_mesh_sum_fin3_eq_sum_meshEdges {M : Type*} [AddCommMonoid M] {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    (Φ : Affine.Triangle ℝ Vec2 → Fin 3 → M) :
    ∑ K ∈ mesh, ∑ i : Fin 3, Φ K i =
      ∑ e ∈ meshEdges mesh,
        (Φ (edgeMinusTri mesh e) (edgeMinusIdx mesh e) +
          match edgePlusTri? mesh e with
          | some K_plus => Φ K_plus (localEdgeIdx K_plus e)
          | none => 0) := by
  classical
  rw [sum_mesh_sum_fin3_eq_sum_incidentTriangles]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne := incidentTriangles_nonempty_of_mem_meshEdges he
  rcases edgeOrientation_of_isConformingTriangulation2D hconf he with
      ⟨_, hsing, hnone⟩ | ⟨_, K_plus, hsome, hKp_ne, hpair, _, _⟩
  · rw [hsing, hnone, Finset.sum_singleton, localEdgeIdx_edgeMinusTri hne, add_zero]
  · have hfin_eq : incidentTriangles mesh e = {edgeMinusTri mesh e, K_plus} := by
      ext K; simpa using Set.ext_iff.mp hpair K
    rw [hfin_eq, hsome, Finset.sum_pair hKp_ne.symm, localEdgeIdx_edgeMinusTri hne]

/-- **Edge-to-element boundary integral identity**: in any conforming planar triangulation, summing
the `K⁺` and `K⁻` 1D Hausdorff trace integrals over `e ∈ meshEdges mesh` equals summing the
boundary integrals over `frontier K.closedInterior` for `K ∈ mesh`. -/
theorem sum_meshEdges_trace_eq_sum_frontier {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    {ψ : Affine.Triangle ℝ Vec2 → Vec2 → ℝ}
    (hψ : ∀ K ∈ mesh, ∀ i : Fin 3, IntegrableOn (ψ K) (triangleEdge K i) μHE[1]) :
    ∑ e ∈ meshEdges mesh,
        ((∫ x in e, edgePlusTrace mesh ψ e x ∂μHE[1]) +
          (∫ x in e, edgeMinusTrace mesh ψ e x ∂μHE[1])) =
      ∑ K ∈ mesh, ∫ x in frontier K.closedInterior, ψ K x ∂μHE[1] := by
  have hfront : ∑ K ∈ mesh, ∫ x in frontier K.closedInterior, ψ K x ∂μHE[1] =
      ∑ K ∈ mesh, ∑ i : Fin 3, ∫ x in triangleEdge K i, ψ K x ∂μHE[1] :=
    Finset.sum_congr rfl fun K hK ↦
      setIntegral_frontier_closedInterior_eq_sum_triangleEdge K (hψ K hK)
  rw [hfront, sum_mesh_sum_fin3_eq_sum_meshEdges hconf
    (fun K i ↦ ∫ x in triangleEdge K i, ψ K x ∂μHE[1])]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne := incidentTriangles_nonempty_of_mem_meshEdges he
  have hminus : ∫ x in e, edgeMinusTrace mesh ψ e x ∂μHE[1] =
      ∫ x in triangleEdge (edgeMinusTri mesh e) (edgeMinusIdx mesh e),
        ψ (edgeMinusTri mesh e) x ∂μHE[1] := by
    change ∫ x in e, ψ (edgeMinusTri mesh e) x ∂μHE[1] = _
    rw [triangleEdge_edgeMinusTri_edgeMinusIdx hne]
  rcases edgeOrientation_of_isConformingTriangulation2D hconf he with
      ⟨_, _, hnone⟩ | ⟨_, K_plus, hsome, _, _, ⟨i_plus, hi_plus, _⟩, _⟩
  · have hplus : ∫ x in e, edgePlusTrace mesh ψ e x ∂μHE[1] = 0 := by
      simp [edgePlusTrace_eq_zero_of_none hnone]
    rw [hplus, hminus, hnone, zero_add, add_zero]
  · have hplus : ∫ x in e, edgePlusTrace mesh ψ e x ∂μHE[1] =
        ∫ x in triangleEdge K_plus (localEdgeIdx K_plus e), ψ K_plus x ∂μHE[1] := by
      rw [triangleEdge_localEdgeIdx ⟨i_plus, hi_plus⟩]; simp_rw [edgePlusTrace_eq_of_some hsome]
    rw [hplus, hminus, hsome, add_comm]

/-- Combined-integrand form of `sum_meshEdges_trace_eq_sum_frontier`:
`∑_{e ∈ E_h} ∫_e (ψ_e⁺ + ψ_e⁻) dμHE[1] = ∑_{K ∈ T_h} ∫_{∂K} ψ_K dμHE[1]`. -/
theorem sum_meshEdges_integral_add_trace_eq_sum_frontier {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    {ψ : Affine.Triangle ℝ Vec2 → Vec2 → ℝ}
    (hψ : ∀ K ∈ mesh, ∀ i : Fin 3, IntegrableOn (ψ K) (triangleEdge K i) μHE[1]) :
    ∑ e ∈ meshEdges mesh,
        (∫ x in e, (edgePlusTrace mesh ψ e x + edgeMinusTrace mesh ψ e x) ∂μHE[1]) =
      ∑ K ∈ mesh, ∫ x in frontier K.closedInterior, ψ K x ∂μHE[1] := by
  rw [← sum_meshEdges_trace_eq_sum_frontier hconf hψ]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne := incidentTriangles_nonempty_of_mem_meshEdges he
  have hKm := (mem_incidentTriangles_iff.mp (edgeMinusTri_mem hne)).1
  have hint_m : IntegrableOn (edgeMinusTrace mesh ψ e) e μHE[1] := by
    have hm := hψ (edgeMinusTri mesh e) hKm (edgeMinusIdx mesh e)
    rwa [triangleEdge_edgeMinusTri_edgeMinusIdx hne] at hm
  have hint_p : IntegrableOn (edgePlusTrace mesh ψ e) e μHE[1] := by
    rcases edgeOrientation_of_isConformingTriangulation2D hconf he with
        ⟨_, _, hnone⟩ | ⟨_, K_plus, hsome, _, hpair, ⟨i_plus, hi_plus, _⟩, _⟩
    · rw [show edgePlusTrace mesh ψ e = 0 from funext (edgePlusTrace_eq_zero_of_none hnone ψ)]
      exact integrableOn_zero
    · have hKp_inc : K_plus ∈ incidentTriangles mesh e := by
        have hp : K_plus ∈ (incidentTriangles mesh e : Set _) := by rw [hpair]; simp
        simpa using hp
      rw [show edgePlusTrace mesh ψ e = ψ K_plus from funext (edgePlusTrace_eq_of_some hsome ψ),
        ← hi_plus]
      exact hψ K_plus (mem_incidentTriangles_iff.mp hKp_inc).1 i_plus
  exact integral_add hint_p hint_m

/-- **Weighted edge-to-element trace comparison**: if `0 ≤ ψ K x` along every element edge and
`w_edge e ≤ w_cell K` whenever `K ∈ incidentTriangles mesh e`, then the `w_edge`-weighted sum of
interface trace integrals is bounded above by the `w_cell`-weighted sum of element boundary
integrals. -/
theorem sum_meshEdges_weight_trace_le_sum_frontier {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hconf : IsConformingTriangulation2D D mesh)
    {w_edge : Set Vec2 → ℝ} {w_cell : Affine.Triangle ℝ Vec2 → ℝ}
    {ψ : Affine.Triangle ℝ Vec2 → Vec2 → ℝ}
    (hψ_int : ∀ K ∈ mesh, ∀ i : Fin 3, IntegrableOn (ψ K) (triangleEdge K i) μHE[1])
    (hψ_nn : ∀ K ∈ mesh, ∀ i : Fin 3, ∀ x ∈ triangleEdge K i, 0 ≤ ψ K x)
    (hw : ∀ e ∈ meshEdges mesh, ∀ K ∈ incidentTriangles mesh e, w_edge e ≤ w_cell K) :
    ∑ e ∈ meshEdges mesh,
        w_edge e * ((∫ x in e, edgePlusTrace mesh ψ e x ∂μHE[1]) +
          (∫ x in e, edgeMinusTrace mesh ψ e x ∂μHE[1])) ≤
      ∑ K ∈ mesh, w_cell K * ∫ x in frontier K.closedInterior, ψ K x ∂μHE[1] := by
  have he_eq : ∀ e ∈ meshEdges mesh,
      (∫ x in e, edgePlusTrace mesh ψ e x ∂μHE[1]) +
        (∫ x in e, edgeMinusTrace mesh ψ e x ∂μHE[1]) =
        ∑ K ∈ incidentTriangles mesh e, ∫ x in e, ψ K x ∂μHE[1] := fun e he ↦ by
    classical
    rcases edgeOrientation_of_isConformingTriangulation2D hconf he with
        ⟨_, hsing, hnone⟩ | ⟨_, K_plus, hsome, hKp_ne, hpair, _, _⟩
    · rw [hsing, Finset.sum_singleton]
      simp [edgePlusTrace_eq_zero_of_none hnone, edgeMinusTrace_def]
    · have hfin_eq : incidentTriangles mesh e = {edgeMinusTri mesh e, K_plus} := by
        ext K; simpa using Set.ext_iff.mp hpair K
      rw [hfin_eq, Finset.sum_pair hKp_ne.symm, add_comm]
      simp_rw [edgePlusTrace_eq_of_some hsome, edgeMinusTrace_def]
  calc ∑ e ∈ meshEdges mesh,
        w_edge e * ((∫ x in e, edgePlusTrace mesh ψ e x ∂μHE[1]) +
          (∫ x in e, edgeMinusTrace mesh ψ e x ∂μHE[1]))
      = ∑ e ∈ meshEdges mesh, ∑ K ∈ incidentTriangles mesh e,
          w_edge e * ∫ x in e, ψ K x ∂μHE[1] := by
        refine Finset.sum_congr rfl fun e he ↦ ?_; rw [he_eq e he, Finset.mul_sum]
    _ ≤ ∑ e ∈ meshEdges mesh, ∑ K ∈ incidentTriangles mesh e,
          w_cell K * ∫ x in e, ψ K x ∂μHE[1] := by
        refine Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun K hK ↦ ?_
        have hw_le := hw e he K hK
        obtain ⟨hKm, i, rfl⟩ := mem_incidentTriangles_iff.mp hK
        have hseg_meas : MeasurableSet (triangleEdge K i) := by
          rw [triangleEdge_eq_segment, segment_eq_image]
          refine (isCompact_Icc.image ?_).isClosed.measurableSet
          exact ((continuous_const.sub (continuous_id (X := ℝ))).smul continuous_const).add
            ((continuous_id (X := ℝ)).smul continuous_const)
        exact mul_le_mul_of_nonneg_right hw_le (setIntegral_nonneg hseg_meas (hψ_nn K hKm i))
    _ = ∑ K ∈ mesh, ∑ i : Fin 3, w_cell K * ∫ x in triangleEdge K i, ψ K x ∂μHE[1] :=
        (sum_mesh_sum_triangleEdge_eq_sum_meshEdges_incidentTriangles mesh
          (fun K e ↦ w_cell K * ∫ x in e, ψ K x ∂μHE[1])).symm
    _ = ∑ K ∈ mesh, w_cell K * ∫ x in frontier K.closedInterior, ψ K x ∂μHE[1] := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        rw [← Finset.mul_sum,
          ← setIntegral_frontier_closedInterior_eq_sum_triangleEdge K (hψ_int K hK)]

end EdgeToElementSummation

end NumericalAnalysis.DiscontinuousGalerkin
