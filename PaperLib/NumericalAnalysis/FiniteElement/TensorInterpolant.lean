module
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteElement.TensorHDiv
public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import PaperLib.NumericalAnalysis.FiniteElement.FractionalSimplexApprox
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
/-!
# Simplicial Tensor `H(div; Ω)` Finite Element Subspaces and Raviart–Thomas Interpolation

Conforming shape-regular simplicial meshes on `Ω ⊆ ℝ^d`, broken polynomial spaces `P_k(T_h; 𝕜^d)`,
row-wise tensor `RT_k` / `BDM_k` subspaces of `TensorHDiv 𝕜 d Ω` and `TensorHDivZero 𝕜 d Ω`,
unit-square instantiation, and Raviart–Thomas commuting interpolation with discrete LBB stability.

## Main declarations
* `ConformingSimplexMesh`, `elemDiam`, `meshDiam`, `ConformingSimplexMesh.IsShapeRegularWith`,
  `discontinuousVecPolySubspace`, `tensorRTSubspace`, `tensorBDMSubspace`, `tensorRTZeroSubspace`,
  `tensorBDMZeroSubspace`, `vecPolyL2ProjL`.
* `unitSquareOpens2D`, `isBoundedLipschitzDomain_unitSquareOpens2D`, `uniformSquareSimplexMesh`,
  `isShapeRegularWith_uniformSquareSimplexMesh`, `exists_unit_norm_vecPolyL2ProjL_orth_error`.
* `exists_vecPolyL2ProjL_sobolev_error_le`, `exists_tensorRT_commuting_approx`,
  `vecPolyL2ProjL_error_le`, `exists_tensorRTZero_commuting_approx`,
  `exists_tensorBDMZero_succ_commuting_approx`,
  `exists_uniform_satisfiesSesqLBB_tensorRTZeroSubspace`,
  `exists_uniform_satisfiesSesqLBB_tensorBDMZeroSubspace_succ`.
-/
public section
noncomputable section
namespace FiniteElement
open Bornology MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal
private abbrev μΩ {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) := volume.restrict (SetLike.coe Ω)
/-! ### 1. Conforming Simplicial Meshes and Shape Regularity -/
/-- Conforming face-to-face simplicial mesh of `Ω ⊆ ℝ^d` indexed by a nonempty finite type `ι`. -/
structure ConformingSimplexMesh (d : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) (ι : Type*)
    [Fintype ι] [Nonempty ι] where
  /-- Assignment of a nondegenerate `d`-simplex in `ℝ^d` to each element index `t : ι`. -/
  simplex : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d
  /-- Every open simplex interior is contained in `Ω`. -/
  interior_subset : ∀ t : ι, interior (simplex t).closedInterior ⊆ SetLike.coe Ω
  /-- Distinct mesh simplices have disjoint topological interiors. -/
  pairwise_disjoint_interior : ∀ ⦃t₁ t₂ : ι⦄, t₁ ≠ t₂ →
    Disjoint (interior (simplex t₁).closedInterior) (interior (simplex t₂).closedInterior)
  /-- The union of the closed simplices equals `closure Ω`. -/
  closure_eq_iUnion : closure (SetLike.coe Ω) = ⋃ t : ι, (simplex t).closedInterior
  /-- Ciarlet conformity: two closed simplices meet in the convex hull of shared vertices. -/
  inter_eq_convexHull_common_vertices : ∀ t₁ t₂ : ι,
    (simplex t₁).closedInterior ∩ (simplex t₂).closedInterior =
      convexHull ℝ (Set.range (simplex t₁).points ∩ Set.range (simplex t₂).points)
section MeshGeometry
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι : Type*} [Fintype ι] [Nonempty ι]
private lemma interior_closedInterior_nonempty
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : (interior S.closedInterior).Nonempty := by
  rw [← S.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top,
    S.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin,
    finrank_euclideanSpace_fin]
private lemma volume_frontier_simplex_eq_zero
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : volume (frontier S.closedInterior) = 0 :=
  S.convexHull_eq_closedInterior ▸ (convex_convexHull ℝ _).addHaar_frontier volume
theorem ConformingSimplexMesh.isCompact_closure (M : ConformingSimplexMesh d Ω ι) :
    IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [M.closure_eq_iUnion]; exact isCompact_iUnion fun t ↦ (M.simplex t).isCompact_closedInterior
theorem ConformingSimplexMesh.isBounded (M : ConformingSimplexMesh d Ω ι) :
    Bornology.IsBounded (SetLike.coe Ω) := M.isCompact_closure.isBounded.subset subset_closure
theorem ConformingSimplexMesh.volume_lt_top (M : ConformingSimplexMesh d Ω ι) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := M.isBounded.measure_lt_top
theorem ConformingSimplexMesh.nonempty_domain (M : ConformingSimplexMesh d Ω ι) :
    (SetLike.coe Ω).Nonempty := let ⟨t⟩ := ‹Nonempty ι›
  (interior_closedInterior_nonempty (M.simplex t)).mono (M.interior_subset t)
theorem ConformingSimplexMesh.volume_pos (M : ConformingSimplexMesh d Ω ι) :
    0 < volume (SetLike.coe Ω) := Ω.isOpen.measure_pos volume M.nonempty_domain
/-- Euclidean diameter `h_K = diam(K)` of the closed `d`-simplex `S.closedInterior`. -/
def elemDiam (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ := Metric.diam S.closedInterior
theorem elemDiam_def (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    elemDiam S = Metric.diam S.closedInterior := by rfl
theorem elemDiam_nonneg (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : 0 ≤ elemDiam S :=
  Metric.diam_nonneg
theorem elemDiam_pos (hd : 0 < d) (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < elemDiam S := by
  let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ hd⟩
  have h01 : (0 : Fin (d + 1)) ≠ i₁ := fun h ↦ by simp [i₁, Fin.ext_iff] at h
  exact lt_of_lt_of_le (dist_pos.mpr (S.independent.injective.ne h01))
    (Metric.dist_le_diam_of_mem S.isCompact_closedInterior.isBounded
      (S.point_mem_closedInterior 0) (S.point_mem_closedInterior i₁))
/-- Global mesh diameter `h = max_{t : ι} h_t` of a conforming simplicial mesh `M`. -/
def ConformingSimplexMesh.meshDiam (M : ConformingSimplexMesh d Ω ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun t ↦ elemDiam (M.simplex t)
/-- Alias for `ConformingSimplexMesh.meshDiam`. -/
abbrev meshDiam (M : ConformingSimplexMesh d Ω ι) : ℝ := M.meshDiam
theorem meshDiam_def (M : ConformingSimplexMesh d Ω ι) :
    M.meshDiam = Finset.univ.sup' Finset.univ_nonempty fun t ↦ elemDiam (M.simplex t) := by rfl
theorem le_meshDiam (M : ConformingSimplexMesh d Ω ι) (t : ι) :
    elemDiam (M.simplex t) ≤ M.meshDiam :=
  Finset.le_sup' (fun s ↦ elemDiam (M.simplex s)) (Finset.mem_univ t)
@[simp, grind =] theorem meshDiam_le_iff (M : ConformingSimplexMesh d Ω ι) {h : ℝ} :
    M.meshDiam ≤ h ↔ ∀ t : ι, elemDiam (M.simplex t) ≤ h :=
  (Finset.sup'_le_iff Finset.univ_nonempty fun s ↦ elemDiam (M.simplex s)).trans
    ⟨fun hle t ↦ hle t (Finset.mem_univ t), fun hle t _ ↦ hle t⟩
theorem meshDiam_nonneg (M : ConformingSimplexMesh d Ω ι) : 0 ≤ M.meshDiam :=
  let ⟨t⟩ := ‹Nonempty ι›; (elemDiam_nonneg (M.simplex t)).trans (le_meshDiam M t)
theorem meshDiam_pos (hd : 0 < d) (M : ConformingSimplexMesh d Ω ι) : 0 < M.meshDiam :=
  let ⟨t⟩ := ‹Nonempty ι›; lt_of_lt_of_le (elemDiam_pos hd (M.simplex t)) (le_meshDiam M t)
theorem meshDiam_le_diam_closure (M : ConformingSimplexMesh d Ω ι)
    (hbdd : Bornology.IsBounded (SetLike.coe Ω)) :
    M.meshDiam ≤ Metric.diam (closure (SetLike.coe Ω)) := (meshDiam_le_iff M).mpr fun t ↦
  Metric.diam_mono
    (M.closure_eq_iUnion ▸ Set.subset_iUnion (fun s ↦ (M.simplex s).closedInterior) t) hbdd.closure
/-- Ciarlet shape-regularity (`θ > 0`): each simplex contains an `r_t`-ball with `h_t ≤ θ * r_t`. -/
def ConformingSimplexMesh.IsShapeRegularWith (M : ConformingSimplexMesh d Ω ι) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ t : ι, ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    0 < r ∧ Metric.closedBall c r ⊆ (M.simplex t).closedInterior ∧ elemDiam (M.simplex t) ≤ θ * r
theorem ConformingSimplexMesh.isShapeRegularWith_def (M : ConformingSimplexMesh d Ω ι) (θ : ℝ) :
    M.IsShapeRegularWith θ = (0 < θ ∧ ∀ t : ι, ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      0 < r ∧ Metric.closedBall c r ⊆ (M.simplex t).closedInterior ∧
        elemDiam (M.simplex t) ≤ θ * r) := by rfl
@[simp, grind =] theorem ConformingSimplexMesh.isShapeRegularWith_iff
    {M : ConformingSimplexMesh d Ω ι} {θ : ℝ} : M.IsShapeRegularWith θ ↔
    0 < θ ∧ ∀ t : ι, ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
      Metric.closedBall c r ⊆ (M.simplex t).closedInterior ∧
        elemDiam (M.simplex t) ≤ θ * r := by rfl
end MeshGeometry
/-! ### 2. Broken Polynomial Vector and Row-Wise Tensor `RT_k` / `BDM_k` Subspaces -/
section Subspaces
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι : Type*} [Fintype ι] [Nonempty ι]
private def brokenVecPolySubmodule (𝕜 : Type*) [RCLike 𝕜]
    (S : Submodule ℝ (Fin d → MvPolynomial (Fin d) ℝ))
    (M : ConformingSimplexMesh d Ω ι) : Submodule 𝕜 (VecL2 𝕜 d Ω) where
  carrier := {v | ∀ t : ι, ∃ w_re ∈ S, ∃ w_im ∈ S, ∀ j : Fin d,
    ∀ᵐ x ∂μΩ Ω, x ∈ (M.simplex t).closedInterior →
      RCLike.re (v j x) = MvPolynomial.eval x.ofLp (w_re j) ∧
      RCLike.im (v j x) = MvPolynomial.eval x.ofLp (w_im j)}
  zero_mem' _ := ⟨0, S.zero_mem, 0, S.zero_mem, fun _ ↦ by
    filter_upwards [Lp.coeFn_zero 𝕜 2 (μΩ Ω)] with x hx _
    rw [PiLp.zero_apply]; simp only [hx, Pi.zero_apply, map_zero, and_self]⟩
  add_mem' {u v} hu hv t := by
    obtain ⟨ur, hur, ui, hui, hu_ae⟩ := hu t; obtain ⟨vr, hvr, vi, hvi, hv_ae⟩ := hv t
    refine ⟨ur + vr, S.add_mem hur hvr, ui + vi, S.add_mem hui hvi, fun j ↦ ?_⟩
    filter_upwards [Lp.coeFn_add (u j) (v j), hu_ae j, hv_ae j] with x hadd hux hvx hxK
    rw [PiLp.add_apply]
    simp only [hadd, Pi.add_apply, map_add, (hux hxK).1, (hux hxK).2, (hvx hxK).1, (hvx hxK).2,
      and_self]
  smul_mem' c {v} hv t := by
    obtain ⟨wr, hwr, wi, hwi, hv_ae⟩ := hv t
    refine ⟨RCLike.re c • wr - RCLike.im c • wi, S.sub_mem (S.smul_mem _ hwr) (S.smul_mem _ hwi),
      RCLike.re c • wi + RCLike.im c • wr, S.add_mem (S.smul_mem _ hwi) (S.smul_mem _ hwr),
      fun j ↦ ?_⟩
    filter_upwards [Lp.coeFn_smul c (v j), hv_ae j] with x hsmul hvx hxK
    rw [PiLp.smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, RCLike.mul_re, RCLike.mul_im,
      (hvx hxK).1, (hvx hxK).2]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_sub, map_add,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, and_self]
private lemma brokenVecPolySubmodule_mono (𝕜 : Type*) [RCLike 𝕜]
    {S₁ S₂ : Submodule ℝ (Fin d → MvPolynomial (Fin d) ℝ)} (hle : S₁ ≤ S₂)
    (M : ConformingSimplexMesh d Ω ι) :
    brokenVecPolySubmodule 𝕜 S₁ M ≤ brokenVecPolySubmodule 𝕜 S₂ M :=
  fun _ hv t ↦ let ⟨wr, hwr, wi, hwi, hae⟩ := hv t; ⟨wr, hle hwr, wi, hle hwi, hae⟩
/-- Discontinuous elementwise vector polynomial subspace `P_k(T_h; 𝕜^d)` of `VecL2 𝕜 d Ω`. -/
def discontinuousVecPolySubspace (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    Submodule 𝕜 (VecL2 𝕜 d Ω) := brokenVecPolySubmodule 𝕜 (localBDMSpace d k) M
theorem mem_discontinuousVecPolySubspace_iff {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} {v : VecL2 𝕜 d Ω} :
    v ∈ discontinuousVecPolySubspace 𝕜 k M ↔ ∀ (t : ι) (i : Fin d),
      ∃ p_re ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
      ∃ p_im ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
        ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), x ∈ (M.simplex t).closedInterior →
          RCLike.re (v i x) = MvPolynomial.eval x.ofLp p_re ∧
          RCLike.im (v i x) = MvPolynomial.eval x.ofLp p_im := by
  refine ⟨fun hv t i ↦ ?_, fun hv t ↦ ?_⟩
  · obtain ⟨wr, hwr, wi, hwi, hae⟩ := hv t
    exact ⟨wr i, (MvPolynomial.mem_restrictTotalDegree _ k _).mpr (mem_localBDMSpace_iff.mp hwr i),
      wi i, (MvPolynomial.mem_restrictTotalDegree _ k _).mpr (mem_localBDMSpace_iff.mp hwi i),
      hae i⟩
  · choose pr hpr pi hpi hae using hv t
    exact ⟨pr, mem_localBDMSpace_iff.mpr fun i ↦
        (MvPolynomial.mem_restrictTotalDegree _ k _).mp (hpr i),
      pi, mem_localBDMSpace_iff.mpr fun i ↦
        (MvPolynomial.mem_restrictTotalDegree _ k _).mp (hpi i), hae⟩
/-- Row-wise Raviart–Thomas tensor subspace `RT_k(T_h; 𝕜^{d×d})` inside `TensorHDiv 𝕜 d Ω`. -/
def tensorRTSubspace (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    Submodule 𝕜 (TensorHDiv 𝕜 d Ω) := ⨅ i : Fin d,
  (brokenVecPolySubmodule 𝕜 (localRTSpace d k) M).comap
    ((PiLp.proj 2 (fun _ : Fin d ↦ VecL2 𝕜 d Ω) i).comp tensorValL).toLinearMap
theorem mem_tensorRTSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} {τ : TensorHDiv 𝕜 d Ω} :
    τ ∈ tensorRTSubspace 𝕜 k M ↔ ∀ (t : ι) (i : Fin d),
      ∃ w_re ∈ localRTSpace d k, ∃ w_im ∈ localRTSpace d k, ∀ j : Fin d,
        ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), x ∈ (M.simplex t).closedInterior →
          RCLike.re (tensorValL τ i j x) = MvPolynomial.eval x.ofLp (w_re j) ∧
          RCLike.im (tensorValL τ i j x) = MvPolynomial.eval x.ofLp (w_im j) := by
  simp only [tensorRTSubspace, Submodule.mem_iInf, Submodule.mem_comap]
  exact ⟨fun h t i ↦ h i t, fun h i t ↦ h t i⟩
/-- Row-wise Brezzi–Douglas–Marini tensor subspace `BDM_k(T_h; 𝕜^{d×d})` in `TensorHDiv 𝕜 d Ω`. -/
def tensorBDMSubspace (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    Submodule 𝕜 (TensorHDiv 𝕜 d Ω) := ⨅ i : Fin d,
  (brokenVecPolySubmodule 𝕜 (localBDMSpace d k) M).comap
    ((PiLp.proj 2 (fun _ : Fin d ↦ VecL2 𝕜 d Ω) i).comp tensorValL).toLinearMap
theorem mem_tensorBDMSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} {τ : TensorHDiv 𝕜 d Ω} :
    τ ∈ tensorBDMSubspace 𝕜 k M ↔ ∀ (t : ι) (i : Fin d),
      ∃ w_re ∈ localBDMSpace d k, ∃ w_im ∈ localBDMSpace d k, ∀ j : Fin d,
        ∀ᵐ x ∂volume.restrict (SetLike.coe Ω), x ∈ (M.simplex t).closedInterior →
          RCLike.re (tensorValL τ i j x) = MvPolynomial.eval x.ofLp (w_re j) ∧
          RCLike.im (tensorValL τ i j x) = MvPolynomial.eval x.ofLp (w_im j) := by
  simp only [tensorBDMSubspace, Submodule.mem_iInf, Submodule.mem_comap]
  exact ⟨fun h t i ↦ h i t, fun h i t ↦ h t i⟩
/-- Zero-mean trace Raviart–Thomas subspace `RT_{0,k}(T_h; 𝕜^{d×d})` in `TensorHDivZero 𝕜 d Ω`. -/
def tensorRTZeroSubspace (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    Submodule 𝕜 (TensorHDivZero 𝕜 d Ω) :=
  (tensorRTSubspace 𝕜 k M).comap (tensorHDivZeroSubmodule 𝕜 d Ω).subtype
theorem tensorRTZeroSubspace_def (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    tensorRTZeroSubspace 𝕜 k M =
      (tensorRTSubspace 𝕜 k M).comap (tensorHDivZeroSubmodule 𝕜 d Ω).subtype := by rfl
@[simp, grind =] theorem mem_tensorRTZeroSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} {τ : TensorHDivZero 𝕜 d Ω} :
    τ ∈ tensorRTZeroSubspace 𝕜 k M ↔ (τ : TensorHDiv 𝕜 d Ω) ∈ tensorRTSubspace 𝕜 k M := by rfl
/-- Zero-mean trace Brezzi–Douglas–Marini subspace `BDM_{0,k}(T_h)` in `TensorHDivZero 𝕜 d Ω`. -/
def tensorBDMZeroSubspace (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    Submodule 𝕜 (TensorHDivZero 𝕜 d Ω) :=
  (tensorBDMSubspace 𝕜 k M).comap (tensorHDivZeroSubmodule 𝕜 d Ω).subtype
theorem tensorBDMZeroSubspace_def (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    tensorBDMZeroSubspace 𝕜 k M =
      (tensorBDMSubspace 𝕜 k M).comap (tensorHDivZeroSubmodule 𝕜 d Ω).subtype := by rfl
@[simp, grind =] theorem mem_tensorBDMZeroSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} {τ : TensorHDivZero 𝕜 d Ω} :
    τ ∈ tensorBDMZeroSubspace 𝕜 k M ↔ (τ : TensorHDiv 𝕜 d Ω) ∈ tensorBDMSubspace 𝕜 k M := by rfl
section Hierarchy
variable (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι)
theorem tensorBDMSubspace_le_tensorRTSubspace : tensorBDMSubspace 𝕜 k M ≤ tensorRTSubspace 𝕜 k M :=
  iInf_mono fun _ ↦ Submodule.comap_mono
    (brokenVecPolySubmodule_mono 𝕜 (localBDMSpace_le_localRTSpace d k) M)
theorem tensorRTSubspace_le_tensorBDMSubspace_succ :
    tensorRTSubspace 𝕜 k M ≤ tensorBDMSubspace 𝕜 (k + 1) M := iInf_mono fun _ ↦
  Submodule.comap_mono (brokenVecPolySubmodule_mono 𝕜 (localRTSpace_le_localBDMSpace_succ d k) M)
theorem tensorBDMZeroSubspace_le_tensorRTZeroSubspace :
    tensorBDMZeroSubspace 𝕜 k M ≤ tensorRTZeroSubspace 𝕜 k M :=
  Submodule.comap_mono (tensorBDMSubspace_le_tensorRTSubspace 𝕜 k M)
theorem tensorRTZeroSubspace_le_tensorBDMZeroSubspace_succ :
    tensorRTZeroSubspace 𝕜 k M ≤ tensorBDMZeroSubspace 𝕜 (k + 1) M :=
  Submodule.comap_mono (tensorRTSubspace_le_tensorBDMSubspace_succ 𝕜 k M)
end Hierarchy
private lemma continuous_eval_euclidean (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]; exact hp.mul (PiLp.continuous_apply _ _ j)
private lemma memLp_indicator_interior_poly (M : ConformingSimplexMesh d Ω ι) (t : ι) {k : ℕ}
    (f : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    MemLp ((interior (M.simplex t).closedInterior).indicator f.1) 2 (μΩ Ω) := by
  have : IsFiniteMeasure (μΩ Ω) := ⟨by simpa using M.volume_lt_top⟩
  obtain ⟨p, _, hp⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp f.2
  have hcont : Continuous f.1 := (continuous_eval_euclidean p).congr fun x ↦ (hp x).symm
  obtain ⟨C, hC⟩ :=
    (M.simplex t).isCompact_closedInterior.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound (hcont.aestronglyMeasurable.indicator isOpen_interior.measurableSet)
    (max C 0) (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ interior (M.simplex t).closedInterior
  · rw [Set.indicator_of_mem hx]; exact (hC x (interior_subset hx)).trans (le_max_left C 0)
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_right C 0
private def cellPolyLpLM (M : ConformingSimplexMesh d Ω ι) (t : ι) (k : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ] Lp ℝ 2 (μΩ Ω) where
  toFun f := (memLp_indicator_interior_poly M t f).toLp _
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_indicator_interior_poly M t (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_indicator_interior_poly M t f).toLp _)
        ((memLp_indicator_interior_poly M t g).toLp _),
      (memLp_indicator_interior_poly M t f).coeFn_toLp,
      (memLp_indicator_interior_poly M t g).coeFn_toLp] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; exact congrFun (Set.indicator_add' _ f.1 g.1) x
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_indicator_interior_poly M t (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_indicator_interior_poly M t f).toLp _),
      (memLp_indicator_interior_poly M t f).coeFn_toLp] with x hcf hsmul hf
    dsimp only [RingHom.id_apply]; rw [hcf, hsmul, Pi.smul_apply, hf]
    by_cases hx : x ∈ interior (M.simplex t).closedInterior <;> simp [hx]
private def brokenPolyEvalLM (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    ((ι → Fin d → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) ×
      (ι → Fin d → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)) →ₗ[ℝ] VecL2 𝕜 d Ω where
  toFun F := WithLp.toLp 2 fun i ↦ ∑ t : ι,
    (((RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (cellPolyLpLM M t k (F.1 t i))) +
      (RCLike.I : 𝕜) • ((RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (cellPolyLpLM M t k (F.2 t i))))
  map_add' F G := PiLp.ext fun i ↦ by
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, smul_add]; abel
  map_smul' c F := PiLp.ext fun _ ↦ by
    simp only [RingHom.id_apply, PiLp.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_add, smul_comm c]
private lemma ae_mem_iUnion_interior (M : ConformingSimplexMesh d Ω ι) :
    ∀ᵐ x ∂μΩ Ω, x ∈ ⋃ t : ι, interior (M.simplex t).closedInterior := by
  rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet]
  refine measure_mono_null (fun x ⟨hx, hxΩ⟩ ↦ ?_)
    (measure_iUnion_null fun t ↦ volume_frontier_simplex_eq_zero (M.simplex t))
  obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (M.closure_eq_iUnion ▸ subset_closure hxΩ)
  exact Set.mem_iUnion.mpr ⟨t, subset_closure hxt, fun hi ↦ hx (Set.mem_iUnion.mpr ⟨t, hi⟩)⟩
private lemma discontinuousVecPolySubspace_le_range (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    (M : ConformingSimplexMesh d Ω ι) :
    (discontinuousVecPolySubspace 𝕜 k M).restrictScalars ℝ ≤
      LinearMap.range (brokenPolyEvalLM 𝕜 k M) := by
  intro v hv; rw [Submodule.restrictScalars_mem, mem_discontinuousVecPolySubspace_iff] at hv
  choose pr hpr pi hpi hae using hv
  let F_re : ι → Fin d → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := fun t i ↦
    ⟨fun x ↦ MvPolynomial.eval x.ofLp (pr t i),
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨pr t i, hpr t i, fun _ ↦ rfl⟩⟩
  let F_im : ι → Fin d → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := fun t i ↦
    ⟨fun x ↦ MvPolynomial.eval x.ofLp (pi t i),
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨pi t i, hpi t i, fun _ ↦ rfl⟩⟩
  refine ⟨(F_re, F_im), PiLp.ext fun i ↦ Lp.ext ?_⟩
  let term : ι → Lp 𝕜 2 (μΩ Ω) := fun t ↦
    (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (cellPolyLpLM M t k (F_re t i)) +
      (RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (cellPolyLpLM M t k (F_im t i))
  have hterm_ae : ∀ t : ι, ∀ᵐ x ∂μΩ Ω,
      term t x = ((((interior (M.simplex t).closedInterior).indicator (F_re t i).1 x : ℝ) : 𝕜) +
        (RCLike.I : 𝕜) *
          (((interior (M.simplex t).closedInterior).indicator (F_im t i).1 x : ℝ) : 𝕜)) :=
    fun t ↦ by
      let r1 := (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (cellPolyLpLM M t k (F_re t i))
      let r2 := (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (cellPolyLpLM M t k (F_im t i))
      filter_upwards [Lp.coeFn_add r1 ((RCLike.I : 𝕜) • r2), Lp.coeFn_smul (RCLike.I : 𝕜) r2,
        (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL (cellPolyLpLM M t k (F_re t i)),
        (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL (cellPolyLpLM M t k (F_im t i)),
        (memLp_indicator_interior_poly M t (F_re t i)).coeFn_toLp,
        (memLp_indicator_interior_poly M t (F_im t i)).coeFn_toLp] with x hadd hsmul h1 h2 hc1 hc2
      change (r1 + (RCLike.I : 𝕜) • r2) x = _
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2]
      dsimp only [cellPolyLpLM, LinearMap.coe_mk, AddHom.coe_mk]
      change (((memLp_indicator_interior_poly M t (F_re t i)).toLp _ x : ℝ) : 𝕜) +
        (RCLike.I : 𝕜) * (((memLp_indicator_interior_poly M t (F_im t i)).toLp _ x : ℝ) : 𝕜) = _
      rw [hc1, hc2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, ae_all_iff.mpr hterm_ae,
    ae_all_iff.mpr fun t ↦ hae t i, ae_mem_iUnion_interior M] with x hsum ht hv_eq hmem
  change (∑ t : ι, term t) x = v i x; obtain ⟨t₀, hxt₀⟩ := Set.mem_iUnion.mp hmem
  rw [hsum, Finset.sum_eq_single t₀ (fun t _ hne ↦ by
      have hnot := Set.disjoint_left.mp (M.pairwise_disjoint_interior hne.symm) hxt₀
      rw [ht t, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]; simp)
    (fun h ↦ (h (Finset.mem_univ t₀)).elim),
    ht t₀, Set.indicator_of_mem hxt₀, Set.indicator_of_mem hxt₀]
  obtain ⟨hre, him⟩ := hv_eq t₀ (interior_subset hxt₀)
  change (MvPolynomial.eval x.ofLp (pr t₀ i) : 𝕜) +
    (RCLike.I : 𝕜) * (MvPolynomial.eval x.ofLp (pi t₀ i) : 𝕜) = v i x
  rw [← hre, ← him, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
private lemma finiteDimensional_of_restrictScalars_real {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (W : Submodule 𝕜 E) [Module.Finite ℝ ↥(W.restrictScalars ℝ)] : FiniteDimensional 𝕜 W := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := ↥(W.restrictScalars ℝ))
  let toW : ↥(W.restrictScalars ℝ) → ↥W := fun x ↦ ⟨x.1, x.2⟩
  refine Module.Finite.of_fg_top ⟨s.image toW, eq_top_iff.mpr fun w _ ↦ ?_⟩
  have hw : (⟨w.1, w.2⟩ : ↥(W.restrictScalars ℝ)) ∈
      Submodule.span ℝ (s : Set ↥(W.restrictScalars ℝ)) := hs ▸ Submodule.mem_top
  change toW ⟨w.1, w.2⟩ ∈ Submodule.span 𝕜 (s.image toW : Set ↥W)
  refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem toW (Finset.mem_coe.mp hx))))
    (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _) (fun r x _ hx ↦ ?_) hw
  exact (Subtype.ext (algebraMap_smul 𝕜 r x.1).symm : toW (r • x) = (r : 𝕜) • toW x) ▸
    Submodule.smul_mem _ (r : 𝕜) hx
private lemma finiteDimensional_comap_subtype {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (S W : Submodule 𝕜 E) [FiniteDimensional 𝕜 W] :
    FiniteDimensional 𝕜 (W.comap S.subtype) := by
  let f : W.comap S.subtype →ₗ[𝕜] W :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective f fun _ _ h ↦ by
    have h' : _ = _ := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext h')
section InstancesAndClosedness
variable (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι)
instance instFiniteDimensionalDiscontinuousVecPolySubspace :
    FiniteDimensional 𝕜 (discontinuousVecPolySubspace 𝕜 k M) := by
  have : Module.Finite ℝ ↥(LinearMap.range (brokenPolyEvalLM 𝕜 k M)) :=
    Module.Finite.range (brokenPolyEvalLM 𝕜 k M)
  have : Module.Finite ℝ ↥((discontinuousVecPolySubspace 𝕜 k M).restrictScalars ℝ) :=
    Submodule.finiteDimensional_of_le (discontinuousVecPolySubspace_le_range 𝕜 k M)
  exact finiteDimensional_of_restrictScalars_real (discontinuousVecPolySubspace 𝕜 k M)
instance instCompleteSpaceDiscontinuousVecPolySubspace :
    CompleteSpace (discontinuousVecPolySubspace 𝕜 k M) := FiniteDimensional.completeSpace 𝕜 _
theorem isClosed_discontinuousVecPolySubspace :
    IsClosed (SetLike.coe (discontinuousVecPolySubspace 𝕜 k M)) :=
  (discontinuousVecPolySubspace 𝕜 k M).isClosed_of_finiteDimensional
instance instFiniteDimensionalTensorBDMSubspace :
    FiniteDimensional 𝕜 (tensorBDMSubspace 𝕜 k M) := by
  let rowMap : tensorBDMSubspace 𝕜 k M →ₗ[𝕜] (Fin d → discontinuousVecPolySubspace 𝕜 k M) :=
    { toFun := fun τ i ↦ ⟨tensorValL τ.1 i, by
        have h := τ.2; simp only [tensorBDMSubspace, Submodule.mem_iInf] at h; exact h i⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp) }
  exact Module.Finite.of_injective rowMap fun _ _ h ↦ Subtype.ext (TensorHDiv.ext
    (PiLp.ext fun i ↦ congrArg Subtype.val (congrFun h i)))
instance instCompleteSpaceTensorBDMSubspace : CompleteSpace (tensorBDMSubspace 𝕜 k M) :=
  FiniteDimensional.completeSpace 𝕜 _
theorem isClosed_tensorBDMSubspace : IsClosed (SetLike.coe (tensorBDMSubspace 𝕜 k M)) :=
  (tensorBDMSubspace 𝕜 k M).isClosed_of_finiteDimensional
instance instFiniteDimensionalTensorRTSubspace : FiniteDimensional 𝕜 (tensorRTSubspace 𝕜 k M) :=
  Submodule.finiteDimensional_of_le (tensorRTSubspace_le_tensorBDMSubspace_succ 𝕜 k M)
instance instCompleteSpaceTensorRTSubspace : CompleteSpace (tensorRTSubspace 𝕜 k M) :=
  FiniteDimensional.completeSpace 𝕜 _
theorem isClosed_tensorRTSubspace : IsClosed (SetLike.coe (tensorRTSubspace 𝕜 k M)) :=
  (tensorRTSubspace 𝕜 k M).isClosed_of_finiteDimensional
instance instFiniteDimensionalTensorRTZeroSubspace :
    FiniteDimensional 𝕜 (tensorRTZeroSubspace 𝕜 k M) := finiteDimensional_comap_subtype _ _
instance instCompleteSpaceTensorRTZeroSubspace : CompleteSpace (tensorRTZeroSubspace 𝕜 k M) :=
  FiniteDimensional.completeSpace 𝕜 _
theorem isClosed_tensorRTZeroSubspace : IsClosed (SetLike.coe (tensorRTZeroSubspace 𝕜 k M)) :=
  (tensorRTZeroSubspace 𝕜 k M).isClosed_of_finiteDimensional
instance instFiniteDimensionalTensorBDMZeroSubspace :
    FiniteDimensional 𝕜 (tensorBDMZeroSubspace 𝕜 k M) := finiteDimensional_comap_subtype _ _
instance instCompleteSpaceTensorBDMZeroSubspace : CompleteSpace (tensorBDMZeroSubspace 𝕜 k M) :=
  FiniteDimensional.completeSpace 𝕜 _
theorem isClosed_tensorBDMZeroSubspace : IsClosed (SetLike.coe (tensorBDMZeroSubspace 𝕜 k M)) :=
  (tensorBDMZeroSubspace 𝕜 k M).isClosed_of_finiteDimensional
end InstancesAndClosedness
/-- Constant identity tensors `c • I_d` belong to `tensorBDMSubspace 𝕜 k M` for every `k : ℕ`. -/
theorem constIdTensorHDivL_mem_tensorBDMSubspace {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (M : ConformingSimplexMesh d Ω ι) (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (c : 𝕜) : constIdTensorHDivL hfin c ∈ tensorBDMSubspace 𝕜 k M := by
  rw [mem_tensorBDMSubspace_iff]; intro t i
  refine ⟨fun j ↦ if i = j then MvPolynomial.C (RCLike.re c) else 0,
    mem_localBDMSpace_iff.mpr fun j ↦ by split_ifs <;> simp,
    fun j ↦ if i = j then MvPolynomial.C (RCLike.im c) else 0,
    mem_localBDMSpace_iff.mpr fun j ↦ by split_ifs <;> simp, fun j ↦ ?_⟩
  rw [tensorValL_constIdTensorHDivL, constIdMatL_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, MvPolynomial.eval_C]
    let oneLp := indicatorConstLp 2 (μ := μΩ Ω) MeasurableSet.univ (by simpa using hfin.ne) (1 : 𝕜)
    filter_upwards [Lp.coeFn_smul c oneLp,
      indicatorConstLp_coeFn (p := 2) (μ := μΩ Ω) (hs := MeasurableSet.univ)
        (hμs := by simpa using hfin.ne) (c := (1 : 𝕜))] with x hsmul hone _
    change RCLike.re ((c • oneLp) x) = RCLike.re c ∧ RCLike.im ((c • oneLp) x) = RCLike.im c
    rw [hsmul, Pi.smul_apply, hone, Set.indicator_univ, smul_eq_mul, mul_one]; exact ⟨rfl, rfl⟩
  · simp only [hij, ↓reduceIte, map_zero]
    filter_upwards [Lp.coeFn_zero 𝕜 2 (μΩ Ω)] with x hx _
    change RCLike.re ((0 : Lp 𝕜 2 _) x) = 0 ∧ RCLike.im ((0 : Lp 𝕜 2 _) x) = 0
    rw [hx, Pi.zero_apply, map_zero, map_zero]; exact ⟨rfl, rfl⟩
theorem constIdTensorHDivL_mem_tensorRTSubspace {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (M : ConformingSimplexMesh d Ω ι) (hfin : volume (SetLike.coe Ω) < ⊤) (c : 𝕜) :
    constIdTensorHDivL hfin c ∈ tensorRTSubspace 𝕜 k M :=
  tensorBDMSubspace_le_tensorRTSubspace 𝕜 k M (constIdTensorHDivL_mem_tensorBDMSubspace k M hfin c)
theorem tensorHDivZeroProjL_mem_tensorRTZeroSubspace {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) {τ : TensorHDiv 𝕜 d Ω} (hτ : τ ∈ tensorRTSubspace 𝕜 k M) :
    tensorHDivZeroProjL hd hpos hfin τ ∈ tensorRTZeroSubspace 𝕜 k M := by
  rw [mem_tensorRTZeroSubspace_iff,
    eq_sub_of_add_eq (tensorHDivZeroProjL_decomp hd hpos hfin τ).symm]
  exact Submodule.sub_mem _ hτ (constIdTensorHDivL_mem_tensorRTSubspace k M hfin _)
theorem tensorHDivZeroProjL_mem_tensorBDMZeroSubspace {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) {τ : TensorHDiv 𝕜 d Ω} (hτ : τ ∈ tensorBDMSubspace 𝕜 k M) :
    tensorHDivZeroProjL hd hpos hfin τ ∈ tensorBDMZeroSubspace 𝕜 k M := by
  rw [mem_tensorBDMZeroSubspace_iff,
    eq_sub_of_add_eq (tensorHDivZeroProjL_decomp hd hpos hfin τ).symm]
  exact Submodule.sub_mem _ hτ (constIdTensorHDivL_mem_tensorBDMSubspace k M hfin _)
private lemma hasLineDerivAt_eval_euclidean (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    HasLineDerivAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p)
      (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j p)) x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [HasLineDerivAt]
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p m hp =>
    have hm : HasDerivAt (fun s : ℝ ↦ (x + s • EuclideanSpace.single j (1 : ℝ)).ofLp m)
        (if m = j then 1 else 0) 0 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (if m = j then (1 : ℝ) else 0)).const_add (x.ofLp m)
    have hmul := hp.mul hm
    simp only [zero_smul, add_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, map_add, map_mul, MvPolynomial.eval_X] at hmul ⊢
    convert hmul using 2; by_cases hmj : m = j <;> [subst hmj; skip] <;> simp [*, mul_comm]
private lemma integrable_cont_mul_of_tsupport {𝕜 : Type*} [RCLike 𝕜]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hsupp : ∀ x ∉ K, g x = 0)
    {h : EuclideanSpace ℝ (Fin d) → 𝕜} (hh : Integrable h (μΩ Ω)) :
    Integrable (fun x ↦ (g x : 𝕜) * h x) (μΩ Ω) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine hh.bdd_mul (c := max C 0) (RCLike.continuous_ofReal.comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ K
  · rw [RCLike.norm_ofReal, ← Real.norm_eq_abs]; exact (hC x hx).trans (le_max_left C 0)
  · simp [hsupp x hx, le_max_right C 0]
private lemma row_div_proj_ae_eq_polyDiv {𝕜 : Type*} [RCLike 𝕜]
    (L : 𝕜 →L[ℝ] ℝ) (M : ConformingSimplexMesh d Ω ι) (τ : TensorHDiv 𝕜 d Ω)
    (t : ι) (i : Fin d) (w : Fin d → MvPolynomial (Fin d) ℝ)
    (hw : ∀ j : Fin d, ∀ᵐ x ∂μΩ Ω, x ∈ (M.simplex t).closedInterior →
      L (tensorValL τ i j x) = MvPolynomial.eval x.ofLp (w j)) :
    ∀ᵐ x ∂μΩ Ω, x ∈ (M.simplex t).closedInterior →
      L (tensorDivL τ i x) = MvPolynomial.eval x.ofLp (polyDiv w) := by
  have : IsFiniteMeasure (μΩ Ω) := ⟨by simpa using M.volume_lt_top⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := (M.simplex t).closedInterior
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨interior K, isOpen_interior⟩
  have hU_open : IsOpen (SetLike.coe U) := isOpen_interior
  have hUΩ : SetLike.coe U ⊆ SetLike.coe Ω := M.interior_subset t
  have hloc_div : LocallyIntegrableOn (fun x ↦ L (tensorDivL τ i x)) U volume :=
    (show IntegrableOn (fun x ↦ L (tensorDivL τ i x)) U volume from
      (L.integrable_comp ((Lp.memLp (tensorDivL τ i)).integrable one_le_two)).mono_measure
        (Measure.restrict_mono hUΩ le_rfl)).locallyIntegrableOn
  have hloc_poly : LocallyIntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      MvPolynomial.eval x.ofLp (polyDiv w)) U volume :=
    (continuous_eval_euclidean (polyDiv w)).continuousOn.locallyIntegrableOn hU_open.measurableSet
  let ej (j : Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hzero_int : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      ∫ x, φ x • (L (tensorDivL τ i x) - MvPolynomial.eval x.ofLp (polyDiv w)) = 0 := by
    intro φ hφ_cd hφ_cs hφ_ts
    let ψU : 𝓓(U, ℝ) := ⟨φ, hφ_cd, hφ_cs, hφ_ts⟩
    let ψΩ : 𝓓(Ω, ℝ) := ⟨φ, hφ_cd, hφ_cs, hφ_ts.trans hUΩ⟩
    have hibpK := congrArg L
      ((mem_tensorHDivSubmodule_iff_testFunction (WithLp.toLp 2 (tensorValL τ, tensorDivL τ))).mp
        (toLp_tensorValL_tensorDivL_mem τ) i ψΩ)
    change L ((∑ j : Fin d, ∫ x in SetLike.coe Ω,
        (fderiv ℝ φ x (ej j) : 𝕜) * tensorValL τ i j x) +
      ∫ x in SetLike.coe Ω, (φ x : 𝕜) * tensorDivL τ i x) = L 0 at hibpK
    have htsΩ : ∀ x, x ∉ SetLike.coe Ω → x ∉ tsupport φ := fun _ hx h ↦ hx (hφ_ts.trans hUΩ h)
    have hint_val : ∀ j : Fin d, Integrable (fun x ↦
        (fderiv ℝ φ x (ej j) : 𝕜) * tensorValL τ i j x) (μΩ Ω) := fun j ↦
      integrable_cont_mul_of_tsupport
        ((hφ_cd.fderiv_right (m := (0 : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous hφ_cs
        (fun x hx ↦ by rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply])
        ((Lp.memLp (tensorValL τ i j)).integrable one_le_two)
    have hint_div : Integrable (fun x ↦ (φ x : 𝕜) * tensorDivL τ i x) (μΩ Ω) :=
      integrable_cont_mul_of_tsupport hφ_cd.continuous hφ_cs
        (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
        ((Lp.memLp (tensorDivL τ i)).integrable one_le_two)
    rw [map_zero, map_add, map_sum, ← L.integral_comp_comm hint_div] at hibpK
    have hsum_eq : (∑ j : Fin d, L (∫ x in SetLike.coe Ω,
        (fderiv ℝ φ x (ej j) : 𝕜) * tensorValL τ i j x)) =
        - ∫ x, φ x * MvPolynomial.eval x.ofLp (polyDiv w) := by
      have hj_eq : ∀ j : Fin d, L (∫ x in SetLike.coe Ω,
          (fderiv ℝ φ x (ej j) : 𝕜) * tensorValL τ i j x) =
          - ∫ x, φ x * MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (w j)) := fun j ↦ by
        rw [← L.integral_comp_comm (hint_val j)]
        have hae_j : ∀ᵐ x ∂μΩ Ω, L ((fderiv ℝ φ x (ej j) : 𝕜) * tensorValL τ i j x) =
            lineDeriv ℝ φ x (ej j) * MvPolynomial.eval x.ofLp (w j) := by
          filter_upwards [hw j] with x hwx
          rw [← RCLike.real_smul_eq_coe_mul, L.map_smul, smul_eq_mul,
            (hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
          by_cases hxts : x ∈ tsupport φ
          · rw [hwx (interior_subset (hφ_ts hxts))]
          · rw [fderiv_of_notMem_tsupport ℝ hxts, zero_apply, zero_mul, zero_mul]
        have hwderiv : HasWeakLineDerivOn volume U
            (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp (w j))
            (fun x : EuclideanSpace ℝ (Fin d) ↦
              MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (w j))) (ej j) :=
          hasWeakLineDerivOn_of_hasLineDerivAt
            ((continuous_eval_euclidean (w j)).continuousOn.locallyIntegrableOn
              hU_open.measurableSet)
            ((continuous_eval_euclidean _).continuousOn.locallyIntegrableOn hU_open.measurableSet)
            fun x _ ↦ hasLineDerivAt_eval_euclidean (w j) x j
        exact (integral_congr_ae hae_j).trans
          ((setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            change lineDeriv ℝ φ x _ * _ = 0
            rw [lineDeriv_of_notMem_tsupport (htsΩ x hx), zero_mul]).trans
            (hwderiv.integral_lineDeriv_smul_eq_neg_integral_smul ψU))
      simp_rw [hj_eq]; rw [Finset.sum_neg_distrib]; congr 1
      rw [← integral_finsetSum Finset.univ fun j _ ↦ show Integrable
          (fun x ↦ φ x * MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (w j))) volume from
        ψU.integrable_smul
          ((continuous_eval_euclidean _).continuousOn.locallyIntegrableOn hU_open.measurableSet)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [polyDiv_apply, map_sum, Finset.mul_sum])
    have hdiv_eq : (∫ x in SetLike.coe Ω, L ((φ x : 𝕜) * tensorDivL τ i x)) =
        ∫ x, φ x * L (tensorDivL τ i x) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [← RCLike.real_smul_eq_coe_mul, L.map_smul, smul_eq_mul])).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (htsΩ x hx), zero_mul])
    rw [hsum_eq, hdiv_eq] at hibpK
    change ∫ x, ψU x • (L (tensorDivL τ i x) - MvPolynomial.eval x.ofLp (polyDiv w)) = 0
    simp_rw [smul_sub]
    rw [integral_sub (ψU.integrable_smul hloc_div) (ψU.integrable_smul hloc_poly)]
    change (∫ x, φ x * L (tensorDivL τ i x)) - ∫ x, φ x * MvPolynomial.eval x.ofLp (polyDiv w) = 0
    linarith
  have haeU := hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_div.sub hloc_poly)
    hzero_int
  have hnot_fr : ∀ᵐ x ∂μΩ Ω, x ∉ frontier K :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ by simpa using hx)
      (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq
        (volume_frontier_simplex_eq_zero _))))
  filter_upwards [ae_restrict_of_ae haeU, hnot_fr] with x hxU hxfr hxK
  exact sub_eq_zero.mp (hxU (by_contra fun hni ↦ hxfr ⟨subset_closure hxK, hni⟩))
private lemma row_div_re_im_ae_eq_polyDiv {𝕜 : Type*} [RCLike 𝕜]
    (M : ConformingSimplexMesh d Ω ι) (τ : TensorHDiv 𝕜 d Ω) (t : ι) (i : Fin d)
    (wr wi : Fin d → MvPolynomial (Fin d) ℝ)
    (hae : ∀ j : Fin d, ∀ᵐ x ∂μΩ Ω, x ∈ (M.simplex t).closedInterior →
      RCLike.re (tensorValL τ i j x) = MvPolynomial.eval x.ofLp (wr j) ∧
      RCLike.im (tensorValL τ i j x) = MvPolynomial.eval x.ofLp (wi j)) :
    ∀ᵐ x ∂μΩ Ω, x ∈ (M.simplex t).closedInterior →
      RCLike.re (tensorDivL τ i x) = MvPolynomial.eval x.ofLp (polyDiv wr) ∧
      RCLike.im (tensorDivL τ i x) = MvPolynomial.eval x.ofLp (polyDiv wi) := by
  filter_upwards [row_div_proj_ae_eq_polyDiv (RCLike.reCLM (K := 𝕜)) M τ t i wr
      (fun j ↦ (hae j).mono fun _ hx hxK ↦ (hx hxK).1),
    row_div_proj_ae_eq_polyDiv (RCLike.imCLM (K := 𝕜)) M τ t i wi
      (fun j ↦ (hae j).mono fun _ hx hxK ↦ (hx hxK).2)] with x h1 h2 hxK
  exact ⟨h1 hxK, h2 hxK⟩
/-- Elementwise polynomial divergence compatibility for `tensorRTSubspace`. -/
theorem tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorRTSubspace
    {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {M : ConformingSimplexMesh d Ω ι}
    {τ : TensorHDiv 𝕜 d Ω} (hτ : τ ∈ tensorRTSubspace 𝕜 k M) :
    tensorDivL τ ∈ discontinuousVecPolySubspace 𝕜 k M := by
  rw [mem_discontinuousVecPolySubspace_iff]; intro t i
  obtain ⟨wr, hwr, wi, hwi, hae⟩ := (mem_tensorRTSubspace_iff.mp hτ) t i
  exact ⟨polyDiv wr, polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace hwr, polyDiv wi,
    polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace hwi,
    row_div_re_im_ae_eq_polyDiv M τ t i wr wi hae⟩
/-- Elementwise polynomial divergence compatibility for `tensorBDMSubspace (k + 1)`. -/
theorem tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorBDMSubspace_succ
    {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {M : ConformingSimplexMesh d Ω ι}
    {τ : TensorHDiv 𝕜 d Ω} (hτ : τ ∈ tensorBDMSubspace 𝕜 (k + 1) M) :
    tensorDivL τ ∈ discontinuousVecPolySubspace 𝕜 k M := by
  rw [mem_discontinuousVecPolySubspace_iff]; intro t i
  obtain ⟨wr, hwr, wi, hwi, hae⟩ := (mem_tensorBDMSubspace_iff.mp hτ) t i
  exact ⟨polyDiv wr, polyDiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hwr, polyDiv wi,
    polyDiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hwi,
    row_div_re_im_ae_eq_polyDiv M τ t i wr wi hae⟩
theorem tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorRTZeroSubspace
    {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {M : ConformingSimplexMesh d Ω ι} {τ : TensorHDivZero 𝕜 d Ω}
    (hτ : τ ∈ tensorRTZeroSubspace 𝕜 k M) : tensorDivL τ.1 ∈ discontinuousVecPolySubspace 𝕜 k M :=
  tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorRTSubspace hτ
theorem tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorBDMZeroSubspace_succ
    {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {M : ConformingSimplexMesh d Ω ι} {τ : TensorHDivZero 𝕜 d Ω}
    (hτ : τ ∈ tensorBDMZeroSubspace 𝕜 (k + 1) M) :
    tensorDivL τ.1 ∈ discontinuousVecPolySubspace 𝕜 k M :=
  tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorBDMSubspace_succ hτ
/-- Orthogonal `L²(Ω; 𝕜^d)` projection onto `discontinuousVecPolySubspace 𝕜 k M`. -/
def vecPolyL2ProjL (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    VecL2 𝕜 d Ω →L[𝕜] VecL2 𝕜 d Ω := (discontinuousVecPolySubspace 𝕜 k M).starProjection
theorem vecPolyL2ProjL_def (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (M : ConformingSimplexMesh d Ω ι) :
    vecPolyL2ProjL 𝕜 k M = (discontinuousVecPolySubspace 𝕜 k M).starProjection := by rfl
theorem vecPolyL2ProjL_mem {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {M : ConformingSimplexMesh d Ω ι}
    (v : VecL2 𝕜 d Ω) : vecPolyL2ProjL 𝕜 k M v ∈ discontinuousVecPolySubspace 𝕜 k M :=
  (discontinuousVecPolySubspace 𝕜 k M).starProjection_apply_mem v
theorem vecPolyL2ProjL_eq_self_of_mem {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} {v : VecL2 𝕜 d Ω}
    (hv : v ∈ discontinuousVecPolySubspace 𝕜 k M) : vecPolyL2ProjL 𝕜 k M v = v :=
  (discontinuousVecPolySubspace 𝕜 k M).starProjection_eq_self_iff.mpr hv
theorem inner_sub_vecPolyL2ProjL_eq_zero {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} (v : VecL2 𝕜 d Ω) {w : VecL2 𝕜 d Ω}
    (hw : w ∈ discontinuousVecPolySubspace 𝕜 k M) : ⟪v - vecPolyL2ProjL 𝕜 k M v, w⟫_𝕜 = 0 :=
  (discontinuousVecPolySubspace 𝕜 k M).starProjection_inner_eq_zero v w hw
theorem norm_vecPolyL2ProjL_le_one (𝕜 : Type*) [RCLike 𝕜] (k : ℕ)
    (M : ConformingSimplexMesh d Ω ι) : ‖vecPolyL2ProjL 𝕜 k M‖ ≤ 1 :=
  (discontinuousVecPolySubspace 𝕜 k M).starProjection_norm_le
/-- Best `L²`-approximation property of `vecPolyL2ProjL 𝕜 k M`. -/
theorem norm_sub_vecPolyL2ProjL_le {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {M : ConformingSimplexMesh d Ω ι}
    (v : VecL2 𝕜 d Ω) {w : VecL2 𝕜 d Ω} (hw : w ∈ discontinuousVecPolySubspace 𝕜 k M) :
    ‖v - vecPolyL2ProjL 𝕜 k M v‖ ≤ ‖v - w‖ := by
  let p := vecPolyL2ProjL 𝕜 k M v
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - p) (p - w)
    (inner_sub_vecPolyL2ProjL_eq_zero v (Submodule.sub_mem _ (vecPolyL2ProjL_mem v) hw))
  rw [sub_add_sub_cancel] at hpy
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p - w‖]) (norm_nonneg _)
end Subspaces
/-! ### 3. Unit Square `(0, 1)²` Domain, Uniform Mesh, and Sharpness Under Standard Axioms -/
section UnitSquareAndSharpness
/-- Open unit square `(0, 1)²` packaged as an `Opens (EuclideanSpace ℝ (Fin 2))` domain. -/
def unitSquareOpens2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨FiniteElement.TaylorHood.unitSquareOpen, FiniteElement.TaylorHood.isOpen_unitSquareOpen⟩
@[simp, grind =] theorem coe_unitSquareOpens2D : SetLike.coe unitSquareOpens2D =
    FiniteElement.TaylorHood.unitSquareOpen := by rfl
/-- `(0, 1)²` is connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_unitSquareOpens2D : IsConnected (SetLike.coe unitSquareOpens2D) := by
  have hconv : Convex ℝ (SetLike.coe unitSquareOpens2D) :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)
  refine ⟨⟨PaperLib.FiniteElement.TaylorHood.vec2 (1 / 2) (1 / 2), ?_⟩, hconv.isPreconnected⟩
  rw [coe_unitSquareOpens2D, FiniteElement.TaylorHood.mem_unitSquareOpen_iff]
  simp [mem_Ioo]; norm_num
private lemma vec2_eq_of_coords {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0)
    (h1 : u 1 = v 1) : u = v := by ext k; fin_cases k; exacts [h0, h1]
private def diagRot2D (s₀ s₁ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  have inv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  refine LinearEquiv.isometryOfInner
    { toFun := fun v ↦ PaperLib.FiniteElement.TaylorHood.vec2
        ((s₀ * v 0 - s₁ * v 1) / Real.sqrt 2) ((s₀ * v 0 + s₁ * v 1) / Real.sqrt 2)
      map_add' := fun u v ↦ vec2_eq_of_coords
        (by simp [PiLp.add_apply]; ring) (by simp [PiLp.add_apply]; ring)
      map_smul' := fun c v ↦ vec2_eq_of_coords
        (by simp [PiLp.smul_apply, smul_eq_mul]; ring)
        (by simp [PiLp.smul_apply, smul_eq_mul]; ring)
      invFun := fun y ↦ PaperLib.FiniteElement.TaylorHood.vec2
        (s₀ * (y 0 + y 1) / Real.sqrt 2) (s₁ * (y 1 - y 0) / Real.sqrt 2)
      left_inv := fun v ↦ vec2_eq_of_coords
        (by simp [div_eq_mul_inv]; ring_nf; rw [inv2, hs₀]; ring)
        (by simp [div_eq_mul_inv]; ring_nf; rw [inv2, hs₁]; ring)
      right_inv := fun y ↦ vec2_eq_of_coords
        (by simp [div_eq_mul_inv]; ring_nf; rw [inv2, hs₀, hs₁]; ring)
        (by simp [div_eq_mul_inv]; ring_nf; rw [inv2, hs₀, hs₁]; ring) }
    fun u v ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        PaperLib.FiniteElement.TaylorHood.vec2_zero, PaperLib.FiniteElement.TaylorHood.vec2_one,
        div_eq_mul_inv]
      ring_nf; rw [inv2, hs₀, hs₁]; ring
private lemma diagRot2D_symm_apply (s₀ s₁ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (diagRot2D s₀ s₁ hs₀ hs₁).symm y = PaperLib.FiniteElement.TaylorHood.vec2
      (s₀ * (y 0 + y 1) / Real.sqrt 2) (s₁ * (y 1 - y 0) / Real.sqrt 2) := rfl
private lemma half_unit_coord_iff {d w : ℝ} (hd : d ≤ 1 / 2) (hw : |w| < 7 / 16) :
    ((0 < d + w / Real.sqrt 2 ∧ d + w / Real.sqrt 2 < 1) ↔ 0 < Real.sqrt 2 * d + w) ∧
    ((0 ≤ d + w / Real.sqrt 2 ∧ d + w / Real.sqrt 2 ≤ 1) ↔ 0 ≤ Real.sqrt 2 * d + w) ∧
    ((d + w / Real.sqrt 2 = 0 ∨ d + w / Real.sqrt 2 = 1) ↔ Real.sqrt 2 * d + w = 0) := by
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hdiv_lt : w / Real.sqrt 2 < 7 / 16 := (div_lt_iff₀ hrt2).mpr
    (by nlinarith [(abs_lt.mp hw).2, Real.sq_sqrt two_pos.le, hrt2])
  have hlt1 : d + w / Real.sqrt 2 < 1 := by linarith
  have heq : d + w / Real.sqrt 2 = (Real.sqrt 2 * d + w) / Real.sqrt 2 := by field_simp [hrt2.ne']
  refine ⟨⟨fun ⟨h0, _⟩ ↦ by rwa [heq, div_pos_iff_of_pos_right hrt2] at h0,
      fun h ↦ ⟨heq ▸ div_pos h hrt2, hlt1⟩⟩,
    ⟨fun ⟨h0, _⟩ ↦ by have hmul := (le_div_iff₀ hrt2).mp (heq ▸ h0); linarith,
      fun h ↦ ⟨heq ▸ div_nonneg h hrt2.le, hlt1.le⟩⟩,
    ⟨fun h ↦ h.elim (fun h0 ↦ ((div_eq_zero_iff.mp (heq ▸ h0)).resolve_right hrt2.ne'))
        (fun _ ↦ by linarith), fun h ↦ Or.inl (by rw [heq, h, zero_div])⟩⟩
private lemma unitSquare_coord_chart_equiv {z_i w : ℝ} (_ : 0 ≤ z_i) (_ : z_i ≤ 1)
    (hw : |w| < 7 / 16) :
    let s_i : ℝ := if z_i ≤ 1 / 2 then 1 else -1
    let d_i : ℝ := if z_i ≤ 1 / 2 then z_i else 1 - z_i
    let x_i : ℝ := z_i + s_i * w / Real.sqrt 2
    ((0 < x_i ∧ x_i < 1) ↔ 0 < Real.sqrt 2 * d_i + w) ∧
    ((0 ≤ x_i ∧ x_i ≤ 1) ↔ 0 ≤ Real.sqrt 2 * d_i + w) ∧
    ((x_i = 0 ∨ x_i = 1) ↔ Real.sqrt 2 * d_i + w = 0) := by
  dsimp only
  by_cases hz : z_i ≤ 1 / 2 <;> simp only [hz, ↓reduceIte, one_mul, neg_one_mul, neg_div]
  · exact half_unit_coord_iff hz hw
  · obtain ⟨h1, h2, h3⟩ := half_unit_coord_iff (d := 1 - z_i) (by linarith) hw
    exact ⟨⟨fun ⟨_, _⟩ ↦ h1.mp ⟨by linarith, by linarith⟩,
        fun h ↦ ⟨by linarith [(h1.mpr h).2], by linarith [(h1.mpr h).1]⟩⟩,
      ⟨fun ⟨_, _⟩ ↦ h2.mp ⟨by linarith, by linarith⟩,
        fun h ↦ ⟨by linarith [(h2.mpr h).2], by linarith [(h2.mpr h).1]⟩⟩,
      ⟨fun h ↦ h3.mp (h.elim (fun _ ↦ Or.inr (by linarith)) (fun _ ↦ Or.inl (by linarith))),
        fun h ↦ (h3.mpr h).elim (fun _ ↦ Or.inr (by linarith)) (fun _ ↦ Or.inl (by linarith))⟩⟩
/-- `(0, 1)²` is a bounded Lipschitz domain in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBoundedLipschitzDomain_unitSquareOpens2D :
    IsBoundedLipschitzDomain (unitSquareOpens2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_unitSquareOpens2D, MeasureTheory.isBoundedLipschitzDomain_iff]
  refine ⟨FiniteElement.TaylorHood.isCompact_unitSquareClosed.isBounded.subset
      (by rw [← FiniteElement.TaylorHood.closure_unitSquareOpen]; exact subset_closure),
    1 / 16, 2, MeasureTheory.hasLipschitzBoundary_iff.mpr ⟨by decide, by norm_num, by norm_num,
      FiniteElement.TaylorHood.isOpen_unitSquareOpen, fun z hz ↦ ?_⟩⟩
  rw [← FiniteElement.TaylorHood.unitSquareBoundary_def,
    FiniteElement.TaylorHood.mem_unitSquareBoundary_iff,
    FiniteElement.TaylorHood.mem_unitSquareClosed_iff, mem_Icc, mem_Icc] at hz
  obtain ⟨⟨⟨hz0l, hz0u⟩, ⟨hz1l, hz1u⟩⟩, hz_side⟩ := hz
  let s₀ : ℝ := if z 0 ≤ 1 / 2 then 1 else -1; let s₁ : ℝ := if z 1 ≤ 1 / 2 then 1 else -1
  let d₀ : ℝ := if z 0 ≤ 1 / 2 then z 0 else 1 - z 0
  let d₁ : ℝ := if z 1 ≤ 1 / 2 then z 1 else 1 - z 1
  have hs₀ : s₀ ^ 2 = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
  have hs₁ : s₁ ^ 2 = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hd₀_nn : 0 ≤ d₀ := by dsimp only [d₀]; split_ifs <;> linarith
  have hd₁_nn : 0 ≤ d₁ := by dsimp only [d₁]; split_ifs <;> linarith
  have hd_zero : d₀ = 0 ∨ d₁ = 0 := by
    rcases hz_side with h | h | h | h <;> [left; left; right; right] <;> norm_num [d₀, d₁, h]
  let C : BoundaryGraphChart 2 :=
    { center := z, rotation := diagRot2D s₀ s₁ hs₀ hs₁,
      profile := fun a ↦ max (-Real.sqrt 2 * d₀ - a 0) (-Real.sqrt 2 * d₁ + a 0) }
  refine ⟨C, rfl, ?_, ?_, ?_⟩
  · dsimp only [C]; simp only [PiLp.zero_apply, sub_zero, add_zero]
    rcases hd_zero with h0 | h1
    · rw [h0, mul_zero, max_eq_left]; nlinarith [Real.sqrt_nonneg 2, hd₁_nn]
    · rw [h1, mul_zero, max_eq_right]; nlinarith [Real.sqrt_nonneg 2, hd₀_nn]
  · intro a b; dsimp only [C]
    have hab0 : |a 0 - b 0| ≤ ‖a - b‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) (0 : Fin 1)
    have hprof : |max (-Real.sqrt 2 * d₀ - a 0) (-Real.sqrt 2 * d₁ + a 0) -
        max (-Real.sqrt 2 * d₀ - b 0) (-Real.sqrt 2 * d₁ + b 0)| ≤ |a 0 - b 0| := by
      rcases max_cases (-Real.sqrt 2 * d₀ - a 0) (-Real.sqrt 2 * d₁ + a 0) with
        ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (-Real.sqrt 2 * d₀ - b 0) (-Real.sqrt 2 * d₁ + b 0) with
        ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      · rw [h1, h3]; obtain ⟨l, u⟩ := abs_le.mp (le_rfl : |a 0 - b 0| ≤ |a 0 - b 0|)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [norm_nonneg (a - b)]
  · rw [BoundaryGraphChart.matchesCylinder_iff]
    have hcyl_bounds : ∀ y ∈ boundaryCylinder 2 (1 / 16) 2,
        |y 0 + y 1| < 7 / 16 ∧ |y 1 - y 0| < 7 / 16 := fun y hy ↦ by
      rw [mem_boundaryCylinder, verticalCoord_apply_of_pos (by decide)] at hy
      have hle0 : |y 0| ≤ ‖tangentialCoord y‖ := by
        simpa [Real.norm_eq_abs, tangentialCoord_apply] using
          PiLp.norm_apply_le (tangentialCoord y) (0 : Fin 1)
      have hy2 : |y 1| < (2 * 2 + 2) * (1 / 16) := hy.2
      obtain ⟨l0, u0⟩ := abs_lt.mp (hle0.trans_lt hy.1)
      obtain ⟨l1, u1⟩ := abs_lt.mp (show |y 1| < 3 / 8 by linarith)
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hfrom : ∀ y : EuclideanSpace ℝ (Fin 2),
        C.fromCoord y 0 = z 0 + s₀ * (y 0 + y 1) / Real.sqrt 2 ∧
        C.fromCoord y 1 = z 1 + s₁ * (y 1 - y 0) / Real.sqrt 2 := fun y ↦ by
      simp [C, BoundaryGraphChart.fromCoord_apply, diagRot2D_symm_apply]
    constructor
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      rw [and_comm]; refine and_congr_right fun hy ↦ ?_
      obtain ⟨hb0, hb1⟩ := hcyl_bounds y hy
      obtain ⟨e0, _, _⟩ := unitSquare_coord_chart_equiv hz0l hz0u hb0
      obtain ⟨e1, _, _⟩ := unitSquare_coord_chart_equiv hz1l hz1u hb1
      rw [FiniteElement.TaylorHood.mem_unitSquareOpen_iff, mem_Ioo, mem_Ioo,
        (hfrom y).1, (hfrom y).2, e0, e1]; dsimp only [C, d₀, d₁]
      rw [tangentialCoord_apply, verticalCoord_apply_of_pos (by decide), max_lt_iff]
      change (0 < Real.sqrt 2 * d₀ + (y 0 + y 1) ∧ 0 < Real.sqrt 2 * d₁ + (y 1 - y 0)) ↔
        -Real.sqrt 2 * d₀ - y 0 < y 1 ∧ -Real.sqrt 2 * d₁ + y 0 < y 1
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      rw [and_comm]; refine and_congr_right fun hy ↦ ?_
      obtain ⟨hb0, hb1⟩ := hcyl_bounds y hy
      obtain ⟨_, i0, eq0⟩ := unitSquare_coord_chart_equiv hz0l hz0u hb0
      obtain ⟨_, i1, eq1⟩ := unitSquare_coord_chart_equiv hz1l hz1u hb1
      rw [← FiniteElement.TaylorHood.unitSquareBoundary_def,
        FiniteElement.TaylorHood.mem_unitSquareBoundary_iff,
        FiniteElement.TaylorHood.mem_unitSquareClosed_iff, mem_Icc, mem_Icc,
        (hfrom y).1, (hfrom y).2, i0, i1, or_assoc.symm.trans (or_congr eq0 eq1)]
      dsimp only [C, d₀, d₁]; rw [tangentialCoord_apply, verticalCoord_apply_of_pos (by decide)]
      change ((0 ≤ Real.sqrt 2 * d₀ + (y 0 + y 1) ∧ 0 ≤ Real.sqrt 2 * d₁ + (y 1 - y 0)) ∧
        (Real.sqrt 2 * d₀ + (y 0 + y 1) = 0 ∨ Real.sqrt 2 * d₁ + (y 1 - y 0) = 0)) ↔
        y 1 = max (-Real.sqrt 2 * d₀ - y 0) (-Real.sqrt 2 * d₁ + y 0)
      have hm1 := le_max_left (-Real.sqrt 2 * d₀ - y 0) (-Real.sqrt 2 * d₁ + y 0)
      have hm2 := le_max_right (-Real.sqrt 2 * d₀ - y 0) (-Real.sqrt 2 * d₁ + y 0)
      refine ⟨fun ⟨⟨_, _⟩, hs⟩ ↦ hs.elim
          (fun _ ↦ le_antisymm (by linarith) (max_le (by linarith) (by linarith)))
          (fun _ ↦ le_antisymm (by linarith) (max_le (by linarith) (by linarith))),
        fun _ ↦ ⟨⟨by linarith, by linarith⟩, (max_choice (-Real.sqrt 2 * d₀ - y 0)
          (-Real.sqrt 2 * d₁ + y 0)).imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩⟩
private lemma meshTriOfIdx_mem_uniformTriMesh {N : ℕ} (hN : 0 < N) (t : Fin N × Fin N × Bool) :
    FiniteElement.TaylorHood.meshTriOfIdx N hN t ∈
      FiniteElement.TaylorHood.uniformTriMesh N hN := by
  rcases t with ⟨i, j, b⟩; cases b
  exacts [FiniteElement.TaylorHood.lowerTri_mem_uniformTriMesh hN i j,
    FiniteElement.TaylorHood.upperTri_mem_uniformTriMesh hN i j]
/-- Uniform structured `2 N²`-element conforming simplicial mesh on `unitSquareOpens2D`. -/
def uniformSquareSimplexMesh (N : ℕ) [NeZero N] :
    ConformingSimplexMesh 2 unitSquareOpens2D (Fin N × Fin N × Bool) where
  simplex := FiniteElement.TaylorHood.meshTriOfIdx N (NeZero.pos N)
  interior_subset := by
    have hN : 0 < N := NeZero.pos N; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rintro ⟨i, j, b⟩ x hx
    rw [coe_unitSquareOpens2D, FiniteElement.TaylorHood.mem_unitSquareOpen_iff, mem_Ioo, mem_Ioo]
    have hi0 := div_nonneg (Nat.cast_nonneg i) hNpos.le
    have hi1 : ((i : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast i.isLt)
    have hj0 := div_nonneg (Nat.cast_nonneg j) hNpos.le
    have hj1 : ((j : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast j.isLt)
    cases b
    · change x ∈ interior (FiniteElement.TaylorHood.lowerTri N hN i j).closedInterior at hx
      rw [FiniteElement.TaylorHood.mem_interior_lowerTri_closedInterior_iff hN] at hx
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · change x ∈ interior (FiniteElement.TaylorHood.upperTri N hN i j).closedInterior at hx
      rw [FiniteElement.TaylorHood.mem_interior_upperTri_closedInterior_iff hN] at hx
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  pairwise_disjoint_interior t₁ t₂ hne :=
    (FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh N (NeZero.pos N)).2.1
      _ (meshTriOfIdx_mem_uniformTriMesh (NeZero.pos N) t₁)
      _ (meshTriOfIdx_mem_uniformTriMesh (NeZero.pos N) t₂)
      ((FiniteElement.TaylorHood.meshTriOfIdx_injective N (NeZero.pos N)).ne hne)
  closure_eq_iUnion := by
    have hN : 0 < N := NeZero.pos N
    rw [coe_unitSquareOpens2D,
      ← (FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN).1]
    ext x; simp only [Set.mem_iUnion]; refine ⟨?_, fun ⟨t, hx⟩ ↦
      ⟨_, meshTriOfIdx_mem_uniformTriMesh hN t, hx⟩⟩
    rintro ⟨T, hT, hx⟩
    rcases (FiniteElement.TaylorHood.mem_uniformTriMesh_iff hN).mp hT with ⟨i, j, rfl | rfl⟩
    exacts [⟨(i, j, false), hx⟩, ⟨(i, j, true), hx⟩]
  inter_eq_convexHull_common_vertices t₁ t₂ := by
    have hN : 0 < N := NeZero.pos N
    let S₁ := FiniteElement.TaylorHood.meshTriOfIdx N hN t₁
    let S₂ := FiniteElement.TaylorHood.meshTriOfIdx N hN t₂
    refine Subset.antisymm (by
      by_cases h : t₁ = t₂
      · subst h; simp [S₁, S₁.convexHull_eq_closedInterior]
      · rcases (FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN).2.2
          S₁ (meshTriOfIdx_mem_uniformTriMesh hN t₁) S₂ (meshTriOfIdx_mem_uniformTriMesh hN t₂)
          ((FiniteElement.TaylorHood.meshTriOfIdx_injective N hN).ne h) with
          hemp | ⟨i, j, hp, hsing⟩ | ⟨i₁, i₂, j₁, j₂, _, _, hp₁, hp₂, hseg⟩
        · rw [hemp]; exact empty_subset _
        · rw [hsing, singleton_subset_iff]; exact subset_convexHull ℝ _ ⟨⟨i, rfl⟩, ⟨j, hp.symm⟩⟩
        · rw [hseg, ← convexHull_pair (𝕜 := ℝ) (S₁.points i₁) (S₁.points i₂)]
          refine convexHull_mono fun x hx ↦ hx.elim (fun h ↦ h ▸ ⟨⟨i₁, rfl⟩, ⟨j₁, hp₁.symm⟩⟩)
            (fun h ↦ h ▸ ⟨⟨i₂, rfl⟩, ⟨j₂, hp₂.symm⟩⟩)) ?_
    refine convexHull_min (fun x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨hi ▸ S₁.point_mem_closedInterior i,
      hj ▸ S₂.point_mem_closedInterior j⟩) ?_
    rw [← S₁.convexHull_eq_closedInterior, ← S₂.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
/-- Exact mesh diameter `h_N = √2 / N` of `uniformSquareSimplexMesh N`. -/
theorem meshDiam_uniformSquareSimplexMesh (N : ℕ) [NeZero N] :
    (uniformSquareSimplexMesh N).meshDiam = Real.sqrt 2 / (N : ℝ) := by
  have hN : 0 < N := NeZero.pos N
  have helem : ∀ t : Fin N × Fin N × Bool,
      elemDiam ((uniformSquareSimplexMesh N).simplex t) = Real.sqrt 2 / (N : ℝ) := by
    rintro ⟨i, j, b⟩; cases b
    exacts [FiniteElement.TaylorHood.diam_lowerTri_closedInterior N hN i j,
      FiniteElement.TaylorHood.diam_upperTri_closedInterior N hN i j]
  exact le_antisymm ((meshDiam_le_iff _).mpr fun t ↦ (helem t).le)
    (helem (⟨0, hN⟩, ⟨0, hN⟩, false) ▸ le_meshDiam (uniformSquareSimplexMesh N) _)
/-- Uniform shape-regularity with `θ = 12` across all refinement levels `N ≥ 1`. -/
theorem isShapeRegularWith_uniformSquareSimplexMesh (N : ℕ) [NeZero N] :
    (uniformSquareSimplexMesh N).IsShapeRegularWith 12 := by
  have hN : 0 < N := NeZero.pos N; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr_pos : 0 < 1 / (6 * (N : ℝ)) := by positivity
  have hdiam_le : Real.sqrt 2 / (N : ℝ) ≤ 12 * (1 / (6 * (N : ℝ))) := by
    rw [show 12 * (1 / (6 * (N : ℝ))) = 2 / (N : ℝ) by field_simp [hNpos.ne']; ring]
    exact div_le_div_of_nonneg_right
      (by nlinarith [Real.sq_sqrt two_pos.le, Real.sqrt_nonneg 2]) hNpos.le
  have hball : ∀ {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ closedBall (PaperLib.FiniteElement.TaylorHood.vec2 (a / N) (b / N)) (1 / (6 * (N : ℝ))) →
      (a - 1 / 6 ≤ x 0 * N ∧ x 0 * N ≤ a + 1 / 6) ∧
      (b - 1 / 6 ≤ x 1 * N ∧ x 1 * N ≤ b + 1 / 6) := fun {a b x} hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    let c := PaperLib.FiniteElement.TaylorHood.vec2 (a / N) (b / N)
    have hscale : ∀ {u d : ℝ}, |u - d / N| ≤ 1 / (6 * (N : ℝ)) →
        d - 1 / 6 ≤ u * N ∧ u * N ≤ d + 1 / 6 := fun {u d} h ↦ by
      obtain ⟨hl, hu⟩ := abs_le.mp h
      have h1 := mul_le_mul_of_nonneg_right hl hNpos.le
      have h2 := mul_le_mul_of_nonneg_right hu hNpos.le
      have hdN : (u - d / N) * N = u * N - d := by rw [sub_mul, div_mul_cancel₀ _ hNpos.ne']
      have h6N : 1 / (6 * (N : ℝ)) * N = 1 / 6 := by field_simp [hNpos.ne']
      exact ⟨by linarith [show -(1 / (6 * (N : ℝ))) * N = -(1 / 6) by rw [neg_mul, h6N]],
        by linarith⟩
    exact ⟨hscale (by simpa [c, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - c) 0).trans hx),
      hscale (by simpa [c, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - c) 1).trans hx)⟩
  have hdiag : ∀ {u v a b : ℝ}, u * N - a ≤ v * N - b → u - a / N ≤ v - b / N := fun h ↦ by
    simpa [sub_div, mul_div_cancel_right₀ _ hNpos.ne'] using div_le_div_of_nonneg_right h hNpos.le
  refine ⟨by norm_num, fun t ↦ ?_⟩
  have ht_diam := (le_meshDiam _ t).trans ((meshDiam_uniformSquareSimplexMesh N).le.trans hdiam_le)
  rcases t with ⟨i, j, b⟩; cases b
  · refine ⟨PaperLib.FiniteElement.TaylorHood.vec2 (((i : ℝ) + 2 / 3) / N)
      (((j : ℝ) + 1 / 3) / N), 1 / (6 * (N : ℝ)), hr_pos, fun x hx ↦ ?_, ht_diam⟩
    obtain ⟨⟨l0, u0⟩, ⟨l1, u1⟩⟩ := hball hx
    change x ∈ (FiniteElement.TaylorHood.lowerTri N hN i j).closedInterior
    rw [FiniteElement.TaylorHood.mem_lowerTri_closedInterior_iff hN]
    exact ⟨(div_le_iff₀ hNpos).mpr (by linarith), (le_div_iff₀ hNpos).mpr (by linarith),
      (div_le_iff₀ hNpos).mpr (by linarith), (le_div_iff₀ hNpos).mpr (by linarith),
      hdiag (by linarith)⟩
  · refine ⟨PaperLib.FiniteElement.TaylorHood.vec2 (((i : ℝ) + 1 / 3) / N)
      (((j : ℝ) + 2 / 3) / N), 1 / (6 * (N : ℝ)), hr_pos, fun x hx ↦ ?_, ht_diam⟩
    obtain ⟨⟨l0, u0⟩, ⟨l1, u1⟩⟩ := hball hx
    change x ∈ (FiniteElement.TaylorHood.upperTri N hN i j).closedInterior
    rw [FiniteElement.TaylorHood.mem_upperTri_closedInterior_iff hN]
    exact ⟨(div_le_iff₀ hNpos).mpr (by linarith), (le_div_iff₀ hNpos).mpr (by linarith),
      (div_le_iff₀ hNpos).mpr (by linarith), (le_div_iff₀ hNpos).mpr (by linarith),
      hdiag (by linarith)⟩
/-- **Hypothesis-Sharpness Counterexample (`s > 0` Sobolev Regularity)**: for every `N ≥ 1` and
`k : ℕ`, there exists a unit-norm field `v : VecL2 𝕜 2 unitSquareOpens2D` with
`vecPolyL2ProjL 𝕜 k (uniformSquareSimplexMesh N) v = 0` and `L²` projection error equal to `1`. -/
theorem exists_unit_norm_vecPolyL2ProjL_orth_error {𝕜 : Type*} [RCLike 𝕜]
    (N : ℕ) [NeZero N] (k : ℕ) :
    ∃ v : VecL2 𝕜 2 unitSquareOpens2D, ‖v‖ = 1 ∧
      vecPolyL2ProjL 𝕜 k (uniformSquareSimplexMesh N) v = 0 ∧
      ‖v - vecPolyL2ProjL 𝕜 k (uniformSquareSimplexMesh N) v‖ = 1 := by
  let M := uniformSquareSimplexMesh N; let W := discontinuousVecPolySubspace 𝕜 k M
  let D := Module.finrank 𝕜 W; let m : ℕ := D + 1
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos D)
  let strip : Fin m → Set (EuclideanSpace ℝ (Fin 2)) := fun a ↦
    {x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo ((a : ℝ) / m) (((a : ℝ) + 1) / m)}
  have hstrip_open : ∀ a : Fin m, IsOpen (strip a) := fun a ↦
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))
  have hstrip_sub : ∀ a : Fin m, strip a ⊆ SetLike.coe unitSquareOpens2D := fun a x hx ↦
    ⟨hx.1, (div_nonneg (Nat.cast_nonneg _) hmR.le).trans_lt hx.2.1,
      hx.2.2.trans_le ((div_le_one hmR).mpr (by exact_mod_cast a.isLt))⟩
  have hstrip_lt_top : ∀ a : Fin m, μΩ unitSquareOpens2D (strip a) < ⊤ := fun a ↦
    lt_of_le_of_lt (Measure.restrict_apply_le _ _)
      (lt_of_le_of_lt (measure_mono (hstrip_sub a)) M.volume_lt_top)
  let g : Fin m → VecL2 𝕜 2 unitSquareOpens2D := fun a ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then indicatorConstLp 2 (μ := μΩ unitSquareOpens2D) (hstrip_open a).measurableSet
      (hstrip_lt_top a).ne (1 : 𝕜) else 0
  have hlin : LinearIndependent 𝕜 g := Fintype.linearIndependent_iff.mpr fun c hc a₀ ↦ by
    have hc0 : (∑ a : Fin m, c a • g a) 0 = 0 := by rw [hc]; rfl
    let term : Fin m → Lp 𝕜 2 (μΩ unitSquareOpens2D) := fun a ↦
      c a • indicatorConstLp 2 (μ := μΩ unitSquareOpens2D) (hstrip_open a).measurableSet
        (hstrip_lt_top a).ne (1 : 𝕜)
    have hsum_eq : (∑ a : Fin m, c a • g a) 0 = ∑ a : Fin m, term a := by simp [g, term]
    have hterm_ae : ∀ a : Fin m, ∀ᵐ x ∂μΩ unitSquareOpens2D,
        term a x = (strip a).indicator (fun _ ↦ c a) x := fun a ↦ by
      filter_upwards [Lp.coeFn_smul (c a) (indicatorConstLp 2 (μ := μΩ unitSquareOpens2D)
          (hstrip_open a).measurableSet (hstrip_lt_top a).ne (1 : 𝕜)),
        indicatorConstLp_coeFn (p := 2) (μ := μΩ unitSquareOpens2D)
          (hs := (hstrip_open a).measurableSet) (hμs := (hstrip_lt_top a).ne) (c := (1 : 𝕜))]
        with x hsm hind
      dsimp only [term]; rw [hsm, Pi.smul_apply, hind]; by_cases hx : x ∈ strip a <;> simp [hx]
    have hae0 : ∀ᵐ x ∂μΩ unitSquareOpens2D,
        (∑ a : Fin m, (strip a).indicator (fun _ ↦ c a) x) = 0 := by
      filter_upwards [(Lp.coeFn_fun_finsetSum Finset.univ term).symm.trans
        (hsum_eq ▸ hc0 ▸ Lp.coeFn_zero 𝕜 2 _), ae_all_iff.mpr hterm_ae] with x hs ht
      simpa only [Pi.zero_apply, Finset.sum_congr rfl fun a _ ↦ (ht a).symm] using hs
    have hpos_strip : 0 < μΩ unitSquareOpens2D (strip a₀) := by
      rw [Measure.restrict_apply (hstrip_open a₀).measurableSet,
        Set.inter_eq_left.mpr (hstrip_sub a₀)]
      refine (hstrip_open a₀).measure_pos volume ⟨PaperLib.FiniteElement.TaylorHood.vec2 (1 / 2)
        (((a₀ : ℝ) + 1 / 2) / m), ?_⟩
      simp only [strip, mem_ofPred_eq, PaperLib.FiniteElement.TaylorHood.vec2_zero,
        PaperLib.FiniteElement.TaylorHood.vec2_one, mem_Ioo]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨(div_lt_div_iff_of_pos_right hmR).mpr (by linarith),
        (div_lt_div_iff_of_pos_right hmR).mpr (by linarith)⟩⟩
    obtain ⟨x, hxa₀, hxsum⟩ :
        ∃ x ∈ strip a₀, (∑ a : Fin m, (strip a).indicator (fun _ ↦ c a) x) = 0 := by
      by_contra hnone; push Not at hnone
      exact hpos_strip.ne' (measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hae0))
    rw [Finset.sum_eq_single a₀
      (fun a _ hne ↦ Set.indicator_of_notMem (f := fun _ ↦ c a) fun hxa ↦ by
        have h1 : a.val < a₀.val + 1 := by
          exact_mod_cast (div_lt_div_iff_of_pos_right hmR).mp (hxa.2.1.trans hxa₀.2.2)
        have h2 : a₀.val < a.val + 1 := by
          exact_mod_cast (div_lt_div_iff_of_pos_right hmR).mp (hxa₀.2.1.trans hxa.2.2)
        exact hne (Fin.ext (by omega)))
      (fun h ↦ (h (Finset.mem_univ a₀)).elim), Set.indicator_of_mem hxa₀] at hxsum
    exact hxsum
  obtain ⟨a, hga⟩ : ∃ a : Fin m, g a ∉ W := by
    by_contra hall; push Not at hall
    let gW : Fin m → W := fun a ↦ ⟨g a, hall a⟩
    have hlinW : LinearIndependent 𝕜 gW := Fintype.linearIndependent_iff.mpr fun c hc ↦
      Fintype.linearIndependent_iff.mp hlin c (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
          congrArg Subtype.val hc)
    have hcard := hlinW.fintype_card_le_finrank; simp only [Fintype.card_fin, m, D] at hcard; omega
  let e : VecL2 𝕜 2 unitSquareOpens2D := g a - vecPolyL2ProjL 𝕜 k M (g a)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr fun h0 ↦
    hga (sub_eq_zero.mp h0 ▸ vecPolyL2ProjL_mem (g a))
  have hPe : vecPolyL2ProjL 𝕜 k M e = 0 := by
    dsimp only [e]; rw [map_sub, vecPolyL2ProjL_eq_self_of_mem (vecPolyL2ProjL_mem (g a)), sub_self]
  let v : VecL2 𝕜 2 unitSquareOpens2D := ((‖e‖⁻¹ : ℝ) : 𝕜) • e
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr he_pos), inv_mul_cancel₀ he_pos.ne']
  have hPv : vecPolyL2ProjL 𝕜 k M v = 0 := by dsimp only [v]; rw [map_smul, hPe, smul_zero]
  exact ⟨v, hv_norm, hPv, by rw [hPv, sub_zero, hv_norm]⟩
end UnitSquareAndSharpness
/-! ### 4. Raviart–Thomas Commuting Interpolation Pillars and Uniform Discrete LBB Corollaries -/
/-- **Broken Polynomial `L²`-Projection Sobolev Error Estimate** (A. Ern and J.-L. Guermond,
*Theory and Practice of Finite Elements*, Applied Mathematical Sciences, vol. 159,
Springer-Verlag, New York, 2004, Proposition 1.135; D. Boffi, F. Brezzi, and M. Fortin,
*Mixed Finite Element Methods and Applications*, Springer Series in Computational Mathematics,
vol. 44, Springer, Heidelberg, 2013, Proposition 2.5.1; S. Meddahi, D. Mora, and R. Rodríguez,
*IMA J. Numer. Anal.* 35 (2015), no. 2, 749–766, Section 3.2): on a bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`1 ≤ d`), for `θ > 0`, `k : ℕ`, and `s > 0`, uniform order-`min s (k + 1)` broken `L²`
approximation holds across all `θ`-shape-regular conforming simplicial meshes `M`. -/
theorem exists_vecPolyL2ProjL_sobolev_error_le.{u}
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
      (M : ConformingSimplexMesh d Ω ι), M.IsShapeRegularWith θ →
      ∀ v : VecL2 ℝ d Ω, MemVecSobolevHs Ω s v →
        ‖v - vecPolyL2ProjL ℝ k M v‖ ≤
          C * M.meshDiam ^ min s ((k : ℝ) + 1) * vecSobolevHsNorm Ω s v := by
  have _ := hΩ; have : NeZero d := ⟨by omega⟩
  obtain ⟨C, _, hC⟩ := PaperLib.FiniteElement.exists_broken_poly_lp_sobolev_approx.{u}
    (d := d) hθ k hs
  refine ⟨C, fun M hM v hv ↦ ?_⟩; obtain ⟨w, hw_poly, hw_est⟩ := hC M.simplex M.interior_subset
    M.pairwise_disjoint_interior M.closure_eq_iUnion hM.2 (le_meshDiam M) v hv
  refine (norm_sub_vecPolyL2ProjL_le v ?_).trans hw_est
  rw [mem_discontinuousVecPolySubspace_iff]; intro t i; obtain ⟨p, hp, hae⟩ := hw_poly t i
  exact ⟨p, hp, 0, Submodule.zero_mem _, hae.mono fun x hx hxK ↦ by simp [hx hxK]⟩
/-- **Raviart–Thomas Commuting Interpolation Approximation** (D. Boffi, F. Brezzi, and M. Fortin,
*Mixed Finite Element Methods and Applications*, Springer Series in Computational Mathematics,
vol. 44, Springer, Heidelberg, 2013, Proposition 2.5.4 and Theorem 2.5.4; R. Hiptmair, *Acta
Numer.* 11 (2002), 237–339, Theorem 3.16; A. Alonso and A. Valli, *Math. Comp.* 68 (1999),
no. 226, 607–631, Lemma 4.7; S. Meddahi, D. Mora, and R. Rodríguez, *IMA J. Numer. Anal.* 35
(2015), no. 2, 749–766, Section 3.2): on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`1 ≤ d`), for
`θ > 0`, `k : ℕ`, and `s > 0`, every `τ ∈ H(div; Ω; ℝ^{d×d}) ∩ H^s(Ω; ℝ^{d×d})` admits a
divergence-commuting `RT_k` approximation of order `min s (k + 1)` uniformly across all
`θ`-shape-regular conforming simplicial meshes `M`. -/
megatheorem exists_tensorRT_commuting_approx.{u}
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
      (M : ConformingSimplexMesh d Ω ι), M.IsShapeRegularWith θ →
      ∀ τ : TensorHDiv ℝ d Ω, MemMatSobolevHs Ω s (tensorValL τ) →
        ∃ τ_h : {σ : tensorRTSubspace ℝ k M //
            tensorDivL (σ : TensorHDiv ℝ d Ω) = vecPolyL2ProjL ℝ k M (tensorDivL τ)},
          ‖tensorValL (τ - (τ_h.1 : TensorHDiv ℝ d Ω))‖ ≤
            C * M.meshDiam ^ min s ((k : ℝ) + 1) *
              (matSobolevHsNorm Ω s (tensorValL τ) + ‖tensorDivL τ‖)
section RCLikeLiftHelpers
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {ι : Type*} [Fintype ι] [Nonempty ι]
private def ofRealVecL2 (v : VecL2 ℝ d Ω) : VecL2 𝕜 d Ω :=
  WithLp.toLp 2 fun i ↦ (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ (v i)
private def projVecL2 (φ : 𝕜 →L[ℝ] ℝ) (v : VecL2 𝕜 d Ω) : VecL2 ℝ d Ω :=
  WithLp.toLp 2 fun i ↦ φ.compLpL 2 _ (v i)
private lemma ofRealVecL2_sub (a b : VecL2 ℝ d Ω) :
    ofRealVecL2 (𝕜 := 𝕜) (a - b) = ofRealVecL2 a - ofRealVecL2 b :=
  PiLp.ext fun i ↦ map_sub _ (a i) (b i)
private lemma norm_I_le_one : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I (K := 𝕜)]; split_ifs <;> norm_num
private lemma add_le_sqrt_two_of_sq_le {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    a + b ≤ Real.sqrt 2 * c := le_of_sq_le_sq
  (by rw [mul_pow, Real.sq_sqrt two_pos.le]; nlinarith [sq_nonneg (a - b)])
  (mul_nonneg (Real.sqrt_nonneg 2) hc)
private lemma ofRealLp_re_add_I_im_vec (v : VecL2 𝕜 d Ω) :
    ofRealVecL2 (projVecL2 (RCLike.reCLM (K := 𝕜)) v) +
      (RCLike.I : 𝕜) • ofRealVecL2 (projVecL2 (RCLike.imCLM (K := 𝕜)) v) = v := by
  ext1 i; apply Lp.ext
  let r1 := (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ ((RCLike.reCLM (K := 𝕜)).compLpL 2 _ (v i))
  let r2 := (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ ((RCLike.imCLM (K := 𝕜)).compLpL 2 _ (v i))
  filter_upwards [Lp.coeFn_add r1 ((RCLike.I : 𝕜) • r2), Lp.coeFn_smul (RCLike.I : 𝕜) r2,
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL ((RCLike.reCLM (K := 𝕜)).compLpL 2 _ (v i)),
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL ((RCLike.imCLM (K := 𝕜)).compLpL 2 _ (v i)),
    (RCLike.reCLM (K := 𝕜)).coeFn_compLpL (v i),
    (RCLike.imCLM (K := 𝕜)).coeFn_compLpL (v i)] with x hadd hsm h1 h2 hre him
  change (r1 + (RCLike.I : 𝕜) • r2) x = v i x
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, h2]
  change ((((RCLike.reCLM (K := 𝕜)).compLpL 2 _ (v i)) x : ℝ) : 𝕜) +
    (RCLike.I : 𝕜) * ((((RCLike.imCLM (K := 𝕜)).compLpL 2 _ (v i)) x : ℝ) : 𝕜) = v i x
  rw [hre, him, RCLike.reCLM_apply, RCLike.imCLM_apply, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
private lemma inner_ofRealLp_eq (f g : Lp ℝ 2 (μΩ Ω)) :
    ⟪(RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ f,
      (RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ g⟫_𝕜 = (⟪f, g⟫_ℝ : 𝕜) := by
  rw [L2.inner_def, L2.inner_def, ← RCLike.ofRealCLM_apply,
    ← (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (L2.integrable_inner f g)]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL f,
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL g] with x hf hg
  rw [hf, hg]; change ⟪((f x : ℝ) : 𝕜), ((g x : ℝ) : 𝕜)⟫_𝕜 = (⟪f x, g x⟫_ℝ : 𝕜)
  rw [RCLike.inner_apply, RCLike.conj_ofReal, RCLike.inner_apply, conj_trivial, RCLike.ofReal_mul]
private lemma norm_ofRealLp_sq (f : Lp ℝ 2 (μΩ Ω)) :
    ‖(RCLike.ofRealCLM (K := 𝕜)).compLpL 2 _ f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_ofRealLp_eq (𝕜 := 𝕜) f f)
  rwa [inner_self_eq_norm_sq, RCLike.ofReal_re, real_inner_self_eq_norm_sq] at h
private lemma inner_ofRealVecL2 (u w : VecL2 ℝ d Ω) :
    ⟪ofRealVecL2 (𝕜 := 𝕜) u, ofRealVecL2 (𝕜 := 𝕜) w⟫_𝕜 = (⟪u, w⟫_ℝ : 𝕜) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_ofRealLp_eq (u i) (w i)
private lemma norm_I_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x y : E) :
    ‖x + (RCLike.I : 𝕜) • y‖ ≤ ‖x‖ + ‖y‖ := (norm_add_le x _).trans <| by
  rw [norm_smul]; exact add_le_add_right
    ((mul_le_mul_of_nonneg_right norm_I_le_one (norm_nonneg y)).trans_eq (one_mul _)) _
private lemma norm_ofRealVecL2_combo_le (a b : VecL2 ℝ d Ω) :
    ‖ofRealVecL2 (𝕜 := 𝕜) a + (RCLike.I : 𝕜) • ofRealVecL2 (𝕜 := 𝕜) b‖ ≤ ‖a‖ + ‖b‖ := by
  have hnorm : ∀ u : VecL2 ℝ d Ω, ‖ofRealVecL2 (𝕜 := 𝕜) u‖ = ‖u‖ := fun u ↦ by
    have h : ‖ofRealVecL2 (𝕜 := 𝕜) u‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, ofRealVecL2]
      exact Finset.sum_congr rfl fun i _ ↦ norm_ofRealLp_sq (u i)
    exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))
  simpa only [hnorm] using norm_I_combo_le (ofRealVecL2 (𝕜 := 𝕜) a) (ofRealVecL2 (𝕜 := 𝕜) b)
private lemma norm_tensorValL_ofReal_combo_le (a b : TensorHDiv ℝ d Ω) :
    ‖tensorValL (ofRealTensorHDivL 𝕜 a + (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 b)‖ ≤
      ‖tensorValL a‖ + ‖tensorValL b‖ := by
  have hnorm : ∀ σ : TensorHDiv ℝ d Ω, ‖tensorValL (ofRealTensorHDivL 𝕜 σ)‖ = ‖tensorValL σ‖ :=
    fun σ ↦ by
      have h : ‖tensorValL (ofRealTensorHDivL 𝕜 σ)‖ ^ 2 = ‖tensorValL σ‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2, tensorValL_ofRealTensorHDivL]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ norm_ofRealLp_sq _
      exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))
  rw [map_add, map_smul]; simpa only [hnorm] using
    norm_I_combo_le (tensorValL (ofRealTensorHDivL 𝕜 a)) (tensorValL (ofRealTensorHDivL 𝕜 b))
private lemma norm_vecL2_re_add_im_le (v : VecL2 𝕜 d Ω) :
    ‖projVecL2 (RCLike.reCLM (K := 𝕜)) v‖ + ‖projVecL2 (RCLike.imCLM (K := 𝕜)) v‖ ≤
      Real.sqrt 2 * ‖v‖ := add_le_sqrt_two_of_sq_le (norm_nonneg v) (le_of_eq <| by
  simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, projVecL2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [sobolevHsNorm_zero] using (sobolevHsNorm_sq_eq_re_add_im Ω 0 (v i)).symm)
private lemma ofRealVecL2_mem_discontinuousVecPolySubspace {k : ℕ}
    {M : ConformingSimplexMesh d Ω ι} {u : VecL2 ℝ d Ω}
    (hu : u ∈ discontinuousVecPolySubspace ℝ k M) :
    ofRealVecL2 (𝕜 := 𝕜) u ∈ discontinuousVecPolySubspace 𝕜 k M := by
  rw [mem_discontinuousVecPolySubspace_iff] at hu ⊢; intro t i
  obtain ⟨pr, hpr, _, _, hae⟩ := hu t i; refine ⟨pr, hpr, 0, Submodule.zero_mem _, ?_⟩
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL (u i), hae] with x hc hx hxK
  dsimp only [ofRealVecL2]; rw [hc]
  change RCLike.re ((u i x : ℝ) : 𝕜) = _ ∧ RCLike.im ((u i x : ℝ) : 𝕜) = _
  rw [RCLike.ofReal_re, RCLike.ofReal_im, map_zero]; exact ⟨(hx hxK).1, rfl⟩
private lemma projVecL2_re_im_mem {k : ℕ} {M : ConformingSimplexMesh d Ω ι} {v : VecL2 𝕜 d Ω}
    (hv : v ∈ discontinuousVecPolySubspace 𝕜 k M) :
    projVecL2 (RCLike.reCLM (K := 𝕜)) v ∈ discontinuousVecPolySubspace ℝ k M ∧
      projVecL2 (RCLike.imCLM (K := 𝕜)) v ∈ discontinuousVecPolySubspace ℝ k M := by
  rw [mem_discontinuousVecPolySubspace_iff] at hv
  constructor <;> rw [mem_discontinuousVecPolySubspace_iff] <;> intro t i <;>
    obtain ⟨pr, hpr, pi, hpi, hae⟩ := hv t i
  · refine ⟨pr, hpr, 0, Submodule.zero_mem _, ?_⟩
    filter_upwards [(RCLike.reCLM (K := 𝕜)).coeFn_compLpL (v i), hae] with x hc hx hxK
    dsimp only [projVecL2]; rw [hc, RCLike.reCLM_apply, map_zero]; exact ⟨(hx hxK).1, rfl⟩
  · refine ⟨pi, hpi, 0, Submodule.zero_mem _, ?_⟩
    filter_upwards [(RCLike.imCLM (K := 𝕜)).coeFn_compLpL (v i), hae] with x hc hx hxK
    dsimp only [projVecL2]; rw [hc, RCLike.imCLM_apply, map_zero]; exact ⟨(hx hxK).2, rfl⟩
private lemma vecPolyL2ProjL_eq_re_add_I_im (k : ℕ) (M : ConformingSimplexMesh d Ω ι)
    (v : VecL2 𝕜 d Ω) : vecPolyL2ProjL 𝕜 k M v =
      ofRealVecL2 (vecPolyL2ProjL ℝ k M (projVecL2 (RCLike.reCLM (K := 𝕜)) v)) + (RCLike.I : 𝕜) •
        ofRealVecL2 (vecPolyL2ProjL ℝ k M (projVecL2 (RCLike.imCLM (K := 𝕜)) v)) := by
  let vr := projVecL2 (RCLike.reCLM (K := 𝕜)) v; let vi := projVecL2 (RCLike.imCLM (K := 𝕜)) v
  let w : VecL2 𝕜 d Ω :=
    ofRealVecL2 (vecPolyL2ProjL ℝ k M vr) + (RCLike.I : 𝕜) • ofRealVecL2 (vecPolyL2ProjL ℝ k M vi)
  have hw_mem : w ∈ discontinuousVecPolySubspace 𝕜 k M := Submodule.add_mem _
    (ofRealVecL2_mem_discontinuousVecPolySubspace (vecPolyL2ProjL_mem vr))
    (Submodule.smul_mem _ _ (ofRealVecL2_mem_discontinuousVecPolySubspace (vecPolyL2ProjL_mem vi)))
  have hsub_eq : v - w = ofRealVecL2 (vr - vecPolyL2ProjL ℝ k M vr) +
      (RCLike.I : 𝕜) • ofRealVecL2 (vi - vecPolyL2ProjL ℝ k M vi) := by
    have hv := (ofRealLp_re_add_I_im_vec v).symm
    dsimp only [w, vr, vi]; rw [ofRealVecL2_sub, ofRealVecL2_sub, smul_sub]; nth_rw 1 [hv]; abel
  have horth : ∀ z ∈ discontinuousVecPolySubspace 𝕜 k M, ⟪v - w, z⟫_𝕜 = 0 := fun z hz ↦ by
    obtain ⟨hzr, hzi⟩ := projVecL2_re_im_mem hz; rw [hsub_eq, ← ofRealLp_re_add_I_im_vec z]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_ofRealVecL2, inner_sub_vecPolyL2ProjL_eq_zero vr hzr,
      inner_sub_vecPolyL2ProjL_eq_zero vr hzi, inner_sub_vecPolyL2ProjL_eq_zero vi hzr,
      inner_sub_vecPolyL2ProjL_eq_zero vi hzi, RCLike.ofReal_zero, mul_zero, add_zero]
  let p := vecPolyL2ProjL 𝕜 k M v
  have hpw_mem := Submodule.sub_mem _ (vecPolyL2ProjL_mem v) hw_mem
  refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := 𝕜).mp ?_)
  nth_rw 1 [show p - w = (v - w) - (v - p) by abel]
  rw [inner_sub_left, horth _ hpw_mem, inner_sub_vecPolyL2ProjL_eq_zero v hpw_mem, sub_zero]
private lemma ofRealTensorHDivL_mem_tensorRTSubspace {k : ℕ} {M : ConformingSimplexMesh d Ω ι}
    {σ : TensorHDiv ℝ d Ω} (hσ : σ ∈ tensorRTSubspace ℝ k M) :
    ofRealTensorHDivL 𝕜 σ ∈ tensorRTSubspace 𝕜 k M := by
  rw [mem_tensorRTSubspace_iff] at hσ ⊢; intro t i
  obtain ⟨wr, hwr, _, _, hae⟩ := hσ t i; refine ⟨wr, hwr, 0, Submodule.zero_mem _, fun j ↦ ?_⟩
  rw [tensorValL_ofRealTensorHDivL]
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLpL (tensorValL σ i j), hae j]
    with x hc hx hxK
  rw [hc]; change RCLike.re ((tensorValL σ i j x : ℝ) : 𝕜) = _ ∧
    RCLike.im ((tensorValL σ i j x : ℝ) : 𝕜) = _
  rw [RCLike.ofReal_re, RCLike.ofReal_im, Pi.zero_apply, map_zero]; exact ⟨(hx hxK).1, rfl⟩
private lemma tensorHDivZeroProjL_eq_self (hd : 0 < d) (hpos : 0 < volume (SetLike.coe Ω))
    (hfin : volume (SetLike.coe Ω) < ⊤) (τ : TensorHDivZero 𝕜 d Ω) :
    tensorHDivZeroProjL hd hpos hfin (τ : TensorHDiv 𝕜 d Ω) = τ := by
  have hc0 := tensorHDivZeroProjL_decomp_unique hd hpos hfin τ.1 τ 0 (by rw [map_zero, add_zero])
  have hdec := tensorHDivZeroProjL_decomp hd hpos hfin τ.1
  rw [← hc0, map_zero, add_zero] at hdec; exact Subtype.ext hdec.symm
private lemma norm_tensorValL_tensorHDivZeroProjL_le (hd : 0 < d)
    (hpos : 0 < volume (SetLike.coe Ω)) (hfin : volume (SetLike.coe Ω) < ⊤)
    (σ : TensorHDiv 𝕜 d Ω) :
    ‖tensorValL (tensorHDivZeroProjL hd hpos hfin σ : TensorHDiv 𝕜 d Ω)‖ ≤ ‖tensorValL σ‖ := by
  let σ₀ : TensorHDiv 𝕜 d Ω := tensorHDivZeroProjL hd hpos hfin σ
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_coe_tensorHDivZeroProjL_le hd hpos hfin σ) 2
  rw [norm_tensorHDiv_sq_eq σ₀, norm_tensorHDiv_sq_eq σ,
    tensorDivL_tensorHDivZeroProjL hd hpos hfin σ] at hsq
  exact le_of_sq_le_sq (by linarith only [hsq]) (norm_nonneg _)
end RCLikeLiftHelpers
/-- Discontinuous polynomial `L²`-projection error estimate over `[RCLike 𝕜]`. -/
theorem vecPolyL2ProjL_error_le.{u} {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
      (M : ConformingSimplexMesh d Ω ι), M.IsShapeRegularWith θ →
      ∀ v : VecL2 𝕜 d Ω, MemVecSobolevHs Ω s v →
        ‖v - vecPolyL2ProjL 𝕜 k M v‖ ≤
          C * M.meshDiam ^ min s ((k : ℝ) + 1) * vecSobolevHsNorm Ω s v := by
  obtain ⟨C_raw, hP⟩ := exists_vecPolyL2ProjL_sobolev_error_le.{u} hd hΩ hθ k hs
  let C₀ : ℝ := max C_raw 1; have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨Real.sqrt 2 * C₀, mul_pos (Real.sqrt_pos.mpr two_pos) hC₀, fun M hM v hv ↦ ?_⟩
  let vr := projVecL2 (RCLike.reCLM (K := 𝕜)) v; let vi := projVecL2 (RCLike.imCLM (K := 𝕜)) v
  have hvr_mem : MemVecSobolevHs Ω s vr := (memVecSobolevHs_iff Ω s vr).mpr fun i ↦
    ((memSobolevHs_iff_re_im Ω s (v i)).mp ((memVecSobolevHs_iff Ω s v).mp hv i)).1
  have hvi_mem : MemVecSobolevHs Ω s vi := (memVecSobolevHs_iff Ω s vi).mpr fun i ↦
    ((memSobolevHs_iff_re_im Ω s (v i)).mp ((memVecSobolevHs_iff Ω s v).mp hv i)).2
  have hsub : v - vecPolyL2ProjL 𝕜 k M v = ofRealVecL2 (vr - vecPolyL2ProjL ℝ k M vr) +
      (RCLike.I : 𝕜) • ofRealVecL2 (vi - vecPolyL2ProjL ℝ k M vi) := by
    have hv_eq := (ofRealLp_re_add_I_im_vec v).symm
    rw [vecPolyL2ProjL_eq_re_add_I_im, ofRealVecL2_sub, ofRealVecL2_sub, smul_sub]
    nth_rw 1 [hv_eq]; abel
  have hnorm_sum : vecSobolevHsNorm Ω s vr + vecSobolevHsNorm Ω s vi ≤
      Real.sqrt 2 * vecSobolevHsNorm Ω s v := by
    refine add_le_sqrt_two_of_sq_le (vecSobolevHsNorm_nonneg Ω s v) (le_of_eq ?_)
    have hnn : ∀ g : Fin d → ℝ, 0 ≤ ∑ i, g i ^ 2 := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [vecSobolevHsNorm_def, vr, vi, projVecL2, Real.sq_sqrt (hnn _),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sobolevHsNorm_sq_eq_re_add_im Ω s (v i)).symm
  have hr_nn := Real.rpow_nonneg (meshDiam_nonneg M) (min s ((k : ℝ) + 1))
  have hbnd : ∀ w : VecL2 ℝ d Ω, MemVecSobolevHs Ω s w → ‖w - vecPolyL2ProjL ℝ k M w‖ ≤
      C₀ * M.meshDiam ^ min s ((k : ℝ) + 1) * vecSobolevHsNorm Ω s w :=
    fun w hw ↦ (hP M hM w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn) (vecSobolevHsNorm_nonneg Ω s w))
  exact (hsub ▸ norm_ofRealVecL2_combo_le _ _).trans
    (((add_le_add (hbnd vr hvr_mem) (hbnd vi hvi_mem)).trans_eq (mul_add ..).symm).trans
      ((mul_le_mul_of_nonneg_left hnorm_sum (mul_nonneg hC₀.le hr_nn)).trans_eq (by ring)))
/-- Commuting Raviart–Thomas approximation in `tensorRTZeroSubspace 𝕜 k M` over `[RCLike 𝕜]`. -/
@[megatheorem_corollary]
theorem exists_tensorRTZero_commuting_approx.{u} {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
      (M : ConformingSimplexMesh d Ω ι), M.IsShapeRegularWith θ →
      ∀ τ : TensorHDivZero 𝕜 d Ω, MemMatSobolevHs Ω s (tensorValL (τ : TensorHDiv 𝕜 d Ω)) →
        ∃ τ_h : tensorRTZeroSubspace 𝕜 k M,
          tensorDivL ((τ_h : TensorHDivZero 𝕜 d Ω) : TensorHDiv 𝕜 d Ω) =
            vecPolyL2ProjL 𝕜 k M (tensorDivL (τ : TensorHDiv 𝕜 d Ω)) ∧
          (τ ∈ tensorRTZeroSubspace 𝕜 k M → (τ_h : TensorHDivZero 𝕜 d Ω) = τ) ∧
          ‖tensorValL ((τ : TensorHDiv 𝕜 d Ω) -
              ((τ_h : TensorHDivZero 𝕜 d Ω) : TensorHDiv 𝕜 d Ω))‖ ≤
            C * M.meshDiam ^ min s ((k : ℝ) + 1) *
              (matSobolevHsNorm Ω s (tensorValL (τ : TensorHDiv 𝕜 d Ω)) +
                ‖tensorDivL (τ : TensorHDiv 𝕜 d Ω)‖) := by
  have hd0 : 0 < d := hd
  obtain ⟨C_raw, hRT⟩ := exists_tensorRT_commuting_approx.{u} hd hΩ hθ k hs
  let C₀ : ℝ := max C_raw 1; have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨Real.sqrt 2 * C₀, mul_pos (Real.sqrt_pos.mpr two_pos) hC₀, fun M hM τ hτ_reg ↦ ?_⟩
  have hr_nn := Real.rpow_nonneg (meshDiam_nonneg M) (min s ((k : ℝ) + 1))
  by_cases hτ_in : τ ∈ tensorRTZeroSubspace 𝕜 k M
  · refine ⟨⟨τ, hτ_in⟩, (vecPolyL2ProjL_eq_self_of_mem
      (tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorRTZeroSubspace hτ_in)).symm,
      fun _ ↦ rfl, ?_⟩
    rw [sub_self, map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hr_nn)
      (add_nonneg (matSobolevHsNorm_nonneg Ω s _) (norm_nonneg _))
  let τr : TensorHDiv ℝ d Ω := projTensorHDivL (RCLike.reCLM (K := 𝕜)) τ.1
  let τi : TensorHDiv ℝ d Ω := projTensorHDivL (RCLike.imCLM (K := 𝕜)) τ.1
  have hτr_reg : MemMatSobolevHs Ω s (tensorValL τr) := (memMatSobolevHs_iff Ω s _).mpr fun i j ↦ by
    rw [tensorValL_projTensorHDivL]
    exact ((memSobolevHs_iff_re_im Ω s _).mp ((memMatSobolevHs_iff Ω s _).mp hτ_reg i j)).1
  have hτi_reg : MemMatSobolevHs Ω s (tensorValL τi) := (memMatSobolevHs_iff Ω s _).mpr fun i j ↦ by
    rw [tensorValL_projTensorHDivL]
    exact ((memSobolevHs_iff_re_im Ω s _).mp ((memMatSobolevHs_iff Ω s _).mp hτ_reg i j)).2
  obtain ⟨⟨⟨τhr, hτhr_mem⟩, hτhr_div⟩, hτhr_err₀⟩ := hRT M hM τr hτr_reg
  obtain ⟨⟨⟨τhi, hτhi_mem⟩, hτhi_div⟩, hτhi_err₀⟩ := hRT M hM τi hτi_reg
  have hτhr_err : ‖tensorValL (τr - τhr)‖ ≤ C₀ * M.meshDiam ^ min s ((k : ℝ) + 1) *
      (matSobolevHsNorm Ω s (tensorValL τr) + ‖tensorDivL τr‖) :=
    hτhr_err₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn)
      (add_nonneg (matSobolevHsNorm_nonneg Ω s _) (norm_nonneg _)))
  have hτhi_err : ‖tensorValL (τi - τhi)‖ ≤ C₀ * M.meshDiam ^ min s ((k : ℝ) + 1) *
      (matSobolevHsNorm Ω s (tensorValL τi) + ‖tensorDivL τi‖) :=
    hτhi_err₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn)
      (add_nonneg (matSobolevHsNorm_nonneg Ω s _) (norm_nonneg _)))
  let τraw : TensorHDiv 𝕜 d Ω :=
    ofRealTensorHDivL 𝕜 τhr + (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 τhi
  have hτraw_mem : τraw ∈ tensorRTSubspace 𝕜 k M := Submodule.add_mem _
    (ofRealTensorHDivL_mem_tensorRTSubspace hτhr_mem)
    (Submodule.smul_mem _ _ (ofRealTensorHDivL_mem_tensorRTSubspace hτhi_mem))
  let τ₀ : TensorHDivZero 𝕜 d Ω := tensorHDivZeroProjL hd0 M.volume_pos M.volume_lt_top τraw
  have hdr : tensorDivL τr = projVecL2 (RCLike.reCLM (K := 𝕜)) (tensorDivL τ.1) :=
    PiLp.ext fun i ↦ tensorDivL_projTensorHDivL _ τ.1 i
  have hdi : tensorDivL τi = projVecL2 (RCLike.imCLM (K := 𝕜)) (tensorDivL τ.1) :=
    PiLp.ext fun i ↦ tensorDivL_projTensorHDivL _ τ.1 i
  refine ⟨⟨τ₀, tensorHDivZeroProjL_mem_tensorRTZeroSubspace
      hd0 M.volume_pos M.volume_lt_top hτraw_mem⟩, ?_, fun h ↦ (hτ_in h).elim, ?_⟩
  · change tensorDivL τ₀.1 = vecPolyL2ProjL 𝕜 k M (tensorDivL τ.1)
    rw [tensorDivL_tensorHDivZeroProjL, vecPolyL2ProjL_eq_re_add_I_im]
    ext1 i; dsimp only [τraw, ofRealVecL2]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      tensorDivL_ofRealTensorHDivL, hτhr_div, hτhi_div, hdr, hdi]
  · have hproj_diff : (τ : TensorHDiv 𝕜 d Ω) - τ₀.1 =
        (tensorHDivZeroProjL hd0 M.volume_pos M.volume_lt_top (τ.1 - τraw) : TensorHDiv 𝕜 d Ω) := by
      dsimp only [τ₀]
      rw [map_sub, tensorHDivZeroProjL_eq_self hd0 M.volume_pos M.volume_lt_top τ]; rfl
    have hdiff : τ.1 - τraw = ofRealTensorHDivL 𝕜 (τr - τhr) +
        (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 (τi - τhi) := by
      have hτ_eq := (ofRealTensorHDivL_re_add_I_im τ.1).symm
      dsimp only [τraw, τr, τi]; rw [map_sub, map_sub, smul_sub]; nth_rw 1 [hτ_eq]; abel
    have hval_le :=
      (hproj_diff ▸ norm_tensorValL_tensorHDivZeroProjL_le hd0 M.volume_pos M.volume_lt_top _).trans
        (hdiff ▸ norm_tensorValL_ofReal_combo_le (τr - τhr) (τi - τhi))
    have hmat_sum : matSobolevHsNorm Ω s (tensorValL τr) + matSobolevHsNorm Ω s (tensorValL τi) ≤
        Real.sqrt 2 * matSobolevHsNorm Ω s (tensorValL τ.1) := by
      refine add_le_sqrt_two_of_sq_le (matSobolevHsNorm_nonneg Ω s _) (le_of_eq ?_)
      have hnn : ∀ g : Fin d → Fin d → ℝ, 0 ≤ ∑ i, ∑ j, g i j ^ 2 := fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simp only [matSobolevHsNorm_def, τr, τi, tensorValL_projTensorHDivL, Real.sq_sqrt (hnn _),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        (sobolevHsNorm_sq_eq_re_add_im Ω s _).symm
    have hdiv_sum : ‖tensorDivL τr‖ + ‖tensorDivL τi‖ ≤ Real.sqrt 2 * ‖tensorDivL τ.1‖ := by
      rw [hdr, hdi]; exact norm_vecL2_re_add_im_le (tensorDivL τ.1)
    exact hval_le.trans (((add_le_add hτhr_err hτhi_err).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hmat_sum hdiv_sum)
        (mul_nonneg hC₀.le hr_nn)).trans_eq (by ring)))
/-- Commuting approximation in `tensorBDMZeroSubspace 𝕜 (k + 1) M` over `[RCLike 𝕜]`. -/
@[megatheorem_corollary]
theorem exists_tensorBDMZero_succ_commuting_approx.{u} {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
      (M : ConformingSimplexMesh d Ω ι), M.IsShapeRegularWith θ →
      ∀ τ : TensorHDivZero 𝕜 d Ω, MemMatSobolevHs Ω s (tensorValL (τ : TensorHDiv 𝕜 d Ω)) →
        ∃ τ_h : tensorBDMZeroSubspace 𝕜 (k + 1) M,
          tensorDivL ((τ_h : TensorHDivZero 𝕜 d Ω) : TensorHDiv 𝕜 d Ω) =
            vecPolyL2ProjL 𝕜 k M (tensorDivL (τ : TensorHDiv 𝕜 d Ω)) ∧
          ‖tensorValL ((τ : TensorHDiv 𝕜 d Ω) -
              ((τ_h : TensorHDivZero 𝕜 d Ω) : TensorHDiv 𝕜 d Ω))‖ ≤
            C * M.meshDiam ^ min s ((k : ℝ) + 1) *
              (matSobolevHsNorm Ω s (tensorValL (τ : TensorHDiv 𝕜 d Ω)) +
                ‖tensorDivL (τ : TensorHDiv 𝕜 d Ω)‖) := by
  obtain ⟨C, hC, hRT⟩ := exists_tensorRTZero_commuting_approx.{u} (𝕜 := 𝕜) hd hΩ hθ k hs
  refine ⟨C, hC, fun M hM τ hτ ↦ ?_⟩; obtain ⟨τ_h, hdiv, _, herr⟩ := hRT M hM τ hτ
  exact ⟨⟨τ_h.1, tensorRTZeroSubspace_le_tensorBDMZeroSubspace_succ 𝕜 k M τ_h.2⟩, hdiv, herr⟩
/-- **Uniform Mesh-Independent Discrete Sesquilinear LBB Stability for `RT_{0,k} × P_k`**. -/
@[megatheorem_corollary]
theorem exists_uniform_satisfiesSesqLBB_tensorRTZeroSubspace.{u} {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∃ γ_hat : ℝ, 0 < γ_hat ∧ ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
      (M : ConformingSimplexMesh d Ω ι), M.IsShapeRegularWith θ →
      ((tensorDivSesqForm (𝕜 := 𝕜) (d := d) (Ω := Ω)).bilinearComp
        (tensorRTZeroSubspace 𝕜 k M).subtypeL
        (discontinuousVecPolySubspace 𝕜 k M).subtypeL).SatisfiesSesqLBB γ_hat := by
  have hd0 : 0 < d := hd; have hbdd := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨C_B, hCB_pos, hBog⟩ := exists_rowSobolevH1_tensorDivL_eq (Ω := Ω) hd0 hbdd
  obtain ⟨C_raw, hRT⟩ := exists_tensorRT_commuting_approx.{u} hd hΩ hθ k zero_lt_one
  let C_RT : ℝ := max C_raw 1; let D_Ω : ℝ := max (Metric.diam (closure (SetLike.coe Ω))) 1
  have hCRT_pos : 0 < C_RT := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD_pos : 0 < D_Ω := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K₀ : ℝ := C_B + C_RT * D_Ω * (C_B + 1) + 1; have hK₀_pos : 0 < K₀ := by positivity
  let γ_hat : ℝ := (Real.sqrt 2 * K₀)⁻¹
  have hγ_pos : 0 < γ_hat := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr two_pos) hK₀_pos)
  refine ⟨γ_hat, hγ_pos, fun M hM ↦ ?_⟩
  have hreal_fortin : ∀ q ∈ discontinuousVecPolySubspace ℝ k M,
      ∃ τ_h ∈ tensorRTSubspace ℝ k M, tensorDivL τ_h = q ∧ ‖τ_h‖ ≤ K₀ * ‖q‖ := fun q hq ↦ by
    obtain ⟨U, hU_div, hU_norm⟩ := hBog q; let τ : TensorHDiv ℝ d Ω := ofRowSobolevH1L U
    have hτ_reg : MemMatSobolevHs Ω 1 (tensorValL τ) := (memMatSobolevHs_iff Ω 1 _).mpr fun i j ↦
      (memSobolevHs_one_iff Ω _).mpr ⟨U i j, (tensorValL_ofRowSobolevH1L U i j).symm⟩
    have hmat_eq : matSobolevHsNorm Ω 1 (tensorValL τ) = ‖U‖ := by
      have hsum : (∑ i, ∑ j, sobolevHsNorm Ω 1 (tensorValL τ i j) ^ 2) = ‖U‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show tensorValL τ i j = W1p.value (U i j) from tensorValL_ofRowSobolevH1L U i j,
          sobolevHsNorm_one_value]
      rw [matSobolevHsNorm_def, hsum, Real.sqrt_sq (norm_nonneg U)]
    obtain ⟨⟨⟨τ_h, hτh_mem⟩, hτh_div⟩, hτh_err₀⟩ := hRT M hM τ hτ_reg
    change ‖tensorValL (τ - τ_h)‖ ≤ _ at hτh_err₀
    have hdiv_eq : tensorDivL τ_h = q := by rw [hτh_div, hU_div, vecPolyL2ProjL_eq_self_of_mem hq]
    have hh_nn := Real.rpow_nonneg (meshDiam_nonneg M) (min (1 : ℝ) ((k : ℝ) + 1))
    have hτh_err := hτh_err₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_raw 1) hh_nn)
      (add_nonneg (matSobolevHsNorm_nonneg Ω 1 _) (norm_nonneg _)))
    have hh_le : M.meshDiam ^ min (1 : ℝ) ((k : ℝ) + 1) ≤ D_Ω := by
      rw [min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k]), Real.rpow_one]
      exact (meshDiam_le_diam_closure M hbdd).trans (le_max_left _ _)
    have herr_le : ‖tensorValL (τ - τ_h)‖ ≤ C_RT * D_Ω * (C_B + 1) * ‖q‖ := by
      rw [hmat_eq, hU_div] at hτh_err
      exact hτh_err.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hh_le hCRT_pos.le)
        (add_le_add hU_norm le_rfl) (by positivity) (by positivity)).trans_eq (by ring))
    have hval_τ_le : ‖tensorValL τ‖ ≤ C_B * ‖q‖ := by
      refine (le_of_sq_le_sq ?_ (norm_nonneg U)).trans hU_norm; simp only [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [show tensorValL τ i j = W1p.value (U i j) from tensorValL_ofRowSobolevH1L U i j]
      exact pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_value_le (U i j)) 2
    have hval_τh : ‖tensorValL τ_h‖ ≤ (C_B + C_RT * D_Ω * (C_B + 1)) * ‖q‖ := by
      have hs : tensorValL τ_h = tensorValL τ - tensorValL (τ - τ_h) := by simp [sub_sub_cancel]
      exact (hs ▸ norm_sub_le _ _).trans ((add_le_add hval_τ_le herr_le).trans_eq (by ring))
    refine ⟨τ_h, hτh_mem, hdiv_eq, le_of_sq_le_sq ?_ (mul_nonneg hK₀_pos.le (norm_nonneg q))⟩
    rw [norm_tensorHDiv_sq_eq, hdiv_eq]
    have hsum : ‖tensorValL τ_h‖ + ‖q‖ ≤ K₀ * ‖q‖ :=
      (add_le_add hval_τh (le_rfl : ‖q‖ ≤ ‖q‖)).trans_eq (by dsimp only [K₀]; ring)
    exact (by nlinarith [norm_nonneg (tensorValL τ_h), norm_nonneg q] :
      ‖tensorValL τ_h‖ ^ 2 + ‖q‖ ^ 2 ≤ (‖tensorValL τ_h‖ + ‖q‖) ^ 2).trans
      (pow_le_pow_left₀ (by positivity) hsum 2)
  refine ContinuousLinearMap.satisfiesSesqLBB_of_exists_rightInverse hγ_pos
    (D := fun τ_h : tensorRTZeroSubspace 𝕜 k M ↦ (⟨tensorDivL τ_h.1.1,
      tensorDivL_mem_discontinuousVecPolySubspace_of_mem_tensorRTZeroSubspace τ_h.2⟩ :
      discontinuousVecPolySubspace 𝕜 k M)) (fun _ _ ↦ by simp) fun q_h ↦ ?_
  obtain ⟨hqr_mem, hqi_mem⟩ := projVecL2_re_im_mem q_h.2
  obtain ⟨τr, hτr_mem, hτr_div, hτr_norm⟩ := hreal_fortin _ hqr_mem
  obtain ⟨τi, hτi_mem, hτi_div, hτi_norm⟩ := hreal_fortin _ hqi_mem
  let τraw : TensorHDiv 𝕜 d Ω :=
    ofRealTensorHDivL 𝕜 τr + (RCLike.I : 𝕜) • ofRealTensorHDivL 𝕜 τi
  have hτraw_mem : τraw ∈ tensorRTSubspace 𝕜 k M := Submodule.add_mem _
    (ofRealTensorHDivL_mem_tensorRTSubspace hτr_mem)
    (Submodule.smul_mem _ _ (ofRealTensorHDivL_mem_tensorRTSubspace hτi_mem))
  let τ₀ : TensorHDivZero 𝕜 d Ω := tensorHDivZeroProjL hd0 M.volume_pos M.volume_lt_top τraw
  let u_h : tensorRTZeroSubspace 𝕜 k M :=
    ⟨τ₀, tensorHDivZeroProjL_mem_tensorRTZeroSubspace hd0 M.volume_pos M.volume_lt_top hτraw_mem⟩
  refine ⟨u_h, Subtype.ext ?_, ?_⟩
  · change tensorDivL τ₀.1 = q_h.1; rw [tensorDivL_tensorHDivZeroProjL]
    refine (PiLp.ext fun i ↦ ?_).trans (ofRealLp_re_add_I_im_vec q_h.1)
    dsimp only [τraw, ofRealVecL2]; simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      tensorDivL_ofRealTensorHDivL, hτr_div, hτi_div]
  · have hraw_le : ‖τraw‖ ≤ ‖τr‖ + ‖τi‖ := by
      simpa only [norm_ofRealTensorHDivL_eq] using
        norm_I_combo_le (𝕜 := 𝕜) (ofRealTensorHDivL 𝕜 τr) (ofRealTensorHDivL 𝕜 τi)
    have huh_le : ‖u_h‖ ≤ Real.sqrt 2 * K₀ * ‖q_h‖ :=
      (norm_coe_tensorHDivZeroProjL_le hd0 M.volume_pos M.volume_lt_top τraw).trans
        (((hraw_le.trans (add_le_add hτr_norm hτi_norm)).trans_eq (by ring)).trans
          ((mul_le_mul_of_nonneg_left (norm_vecL2_re_add_im_le q_h.1) hK₀_pos.le).trans_eq
            (by rw [Submodule.norm_coe]; ring)))
    have hmul := mul_le_mul_of_nonneg_left huh_le hγ_pos.le
    rwa [← mul_assoc, inv_mul_cancel₀ (mul_pos (Real.sqrt_pos.mpr two_pos) hK₀_pos).ne',
      one_mul] at hmul
/-- **Uniform Mesh-Independent Discrete Sesquilinear LBB Stability for `BDM_{0,k+1} × P_k`**. -/
@[megatheorem_corollary]
theorem exists_uniform_satisfiesSesqLBB_tensorBDMZeroSubspace_succ.{u} {𝕜 : Type*} [RCLike 𝕜]
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hd : 1 ≤ d)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∃ γ_hat : ℝ, 0 < γ_hat ∧ ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
      (M : ConformingSimplexMesh d Ω ι), M.IsShapeRegularWith θ →
      ((tensorDivSesqForm (𝕜 := 𝕜) (d := d) (Ω := Ω)).bilinearComp
        (tensorBDMZeroSubspace 𝕜 (k + 1) M).subtypeL
        (discontinuousVecPolySubspace 𝕜 k M).subtypeL).SatisfiesSesqLBB γ_hat := by
  obtain ⟨γ_hat, hγ, hRT⟩ :=
    exists_uniform_satisfiesSesqLBB_tensorRTZeroSubspace.{u} (𝕜 := 𝕜) hd hΩ hθ k
  refine ⟨γ_hat, hγ, fun M hM ↦ ContinuousLinearMap.satisfiesSesqLBB_iff.mpr
    ⟨hγ, fun q_h ↦ ((ContinuousLinearMap.satisfiesSesqLBB_iff.mp (hRT M hM)).2 q_h).trans ?_⟩⟩
  let inclL := ((tensorRTZeroSubspace 𝕜 k M).subtypeL).codRestrict
    (tensorBDMZeroSubspace 𝕜 (k + 1) M)
    fun τ ↦ tensorRTZeroSubspace_le_tensorBDMZeroSubspace_succ 𝕜 k M τ.2
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun τ_h ↦ ?_
  have heq : (((tensorDivSesqForm (𝕜 := 𝕜) (d := d) (Ω := Ω)).bilinearComp
      (tensorRTZeroSubspace 𝕜 k M).subtypeL (discontinuousVecPolySubspace 𝕜 k M).subtypeL).bConjFlip
      q_h) τ_h = (((tensorDivSesqForm (𝕜 := 𝕜) (d := d) (Ω := Ω)).bilinearComp
      (tensorBDMZeroSubspace 𝕜 (k + 1) M).subtypeL
      (discontinuousVecPolySubspace 𝕜 k M).subtypeL).bConjFlip q_h) (inclL τ_h) := by simp [inclL]
  rw [heq]; exact ContinuousLinearMap.le_opNorm _ (inclL τ_h)
end FiniteElement
end
