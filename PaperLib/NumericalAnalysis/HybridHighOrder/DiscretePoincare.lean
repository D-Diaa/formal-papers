module

public import PaperLib.NumericalAnalysis.HybridHighOrder.GeometricMesh
import PaperLib.MeasureTheory.Integral.BoundedSetIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Discrete Poincaré Inequality on Geometric Polytopal Meshes

Formalizes Droniou–Eymard–Gallouët–Herbin (2018) Lemma B.22 — the mesh-uniform discrete Poincaré
inequality for piecewise constant cell and face functions on quasi-uniform regular polytopal
meshes `PolytopalGeomMesh`, together with its HHO cell-mean corollary under local polynomial
Poincaré–trace (`HasLocalPolyPoincareTrace`) — under standard Lean axioms.

## Main declarations

* `PaperLib.NumericalAnalysis.HybridHighOrder.IsPolytopalGeomPartition`: geometric partition
  compatibility predicate for a `PolytopalGeomMesh` (open domain and cells covering
  `closure domain`, frontier-to-face identifications, hyperplane faces with null pairwise ridge
  intersections).
* `PaperLib.NumericalAnalysis.HybridHighOrder.discretePoincare_piecewiseConst_le`: discrete
  Poincaré inequality (DEGH 2018 Lemma B.22) with explicit mesh-independent constant
  `9 * 2 ^ (d - 1) / cGeom ^ 2`.
* `PaperLib.NumericalAnalysis.HybridHighOrder.sum_cellVol_mul_cellMean_sq_le`: HHO cell-mean $L^2$
  estimate combining DEGH 2018 Lemma B.22 with interior and boundary cell-to-face jump bounds.

## Formalization notes

None.
-/

public section
noncomputable section

open Bornology Filter HybridHighOrder MeasureTheory Metric Module PaperLib.MeasureTheory Set
open TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.HybridHighOrder

universe u v

/-! ### 1. Geometric Partition Compatibility and Homothetic Scaling -/

section Partition

variable {d : ℕ} {Cell : Type u} {Face : Type v}

/-- Geometric polytopal partition compatibility: open domain and cells covering `closure domain`,
domain diameter bound `‖x - y‖ ≤ diamDomain`, cell frontier decomposition into faces, boundary
coverage of `frontier domain`, and closed hyperplane faces with $(d-1)$-null pairwise
intersections. -/
def IsPolytopalGeomPartition [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) : Prop :=
  IsOpen G.domain ∧
    (∀ t : Cell, IsOpen (G.cellSet t)) ∧
    (⋃ t : Cell, closure (G.cellSet t)) = closure G.domain ∧
    (∀ x ∈ G.domain, ∀ y ∈ G.domain, ‖x - y‖ ≤ G.diamDomain) ∧
    (∀ t : Cell, frontier (G.cellSet t) = ⋃ f ∈ G.cellFaces t, G.faceSet f) ∧
    frontier G.domain ⊆ ⋃ f ∈ G.boundaryFaces, G.faceSet f ∧
    (∀ f : Face, IsClosed (G.faceSet f)) ∧
    (∀ f : Face, ∃ (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖ν‖ = 1 ∧ G.faceSet f ⊆ {y | ⟪y, ν⟫ = c}) ∧
    Pairwise fun f f' : Face ↦ Measure.hausdorffMeasure (d - 1) (G.faceSet f ∩ G.faceSet f') = 0

/-- Definitional unfolding of `IsPolytopalGeomPartition`. -/
theorem isPolytopalGeomPartition_def [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) :
    IsPolytopalGeomPartition G =
      (IsOpen G.domain ∧
        (∀ t : Cell, IsOpen (G.cellSet t)) ∧
        (⋃ t : Cell, closure (G.cellSet t)) = closure G.domain ∧
        (∀ x ∈ G.domain, ∀ y ∈ G.domain, ‖x - y‖ ≤ G.diamDomain) ∧
        (∀ t : Cell, frontier (G.cellSet t) = ⋃ f ∈ G.cellFaces t, G.faceSet f) ∧
        frontier G.domain ⊆ ⋃ f ∈ G.boundaryFaces, G.faceSet f ∧
        (∀ f : Face, IsClosed (G.faceSet f)) ∧
        (∀ f : Face, ∃ (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ),
          ‖ν‖ = 1 ∧ G.faceSet f ⊆ {y | ⟪y, ν⟫ = c}) ∧
        Pairwise fun f f' : Face ↦
          Measure.hausdorffMeasure (d - 1) (G.faceSet f ∩ G.faceSet f') = 0) := by
  simp [IsPolytopalGeomPartition]

namespace IsPolytopalGeomPartition

variable [Fintype Face] [DecidableEq Face] {G : PolytopalGeomMesh d Cell Face}

theorem isOpen_domain (h : IsPolytopalGeomPartition G) : IsOpen G.domain := h.1

theorem isOpen_cell (h : IsPolytopalGeomPartition G) (t : Cell) : IsOpen (G.cellSet t) := h.2.1 t

/-- Pairwise disjointness of open cells from `G.cellSet_disjoint`. -/
theorem cellSet_pairwise_disjoint (h : IsPolytopalGeomPartition G) :
    Pairwise (Function.onFun Disjoint G.cellSet) := by
  intro t₁ t₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hpos : 0 < volume (G.cellSet t₁ ∩ G.cellSet t₂) :=
    ((h.isOpen_cell t₁).inter (h.isOpen_cell t₂)).measure_pos volume ⟨x, hx₁, hx₂⟩
  have hzero : volume (G.cellSet t₁ ∩ G.cellSet t₂) = 0 := G.cellSet_disjoint hne
  exact hpos.ne' hzero

theorem iUnion_closure_cell (h : IsPolytopalGeomPartition G) :
    (⋃ t : Cell, closure (G.cellSet t)) = closure G.domain := h.2.2.1

theorem dist_le_diamDomain (h : IsPolytopalGeomPartition G) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G.domain) (hy : y ∈ G.domain) : ‖x - y‖ ≤ G.diamDomain := h.2.2.2.1 x hx y hy

theorem frontier_cell (h : IsPolytopalGeomPartition G) (t : Cell) :
    frontier (G.cellSet t) = ⋃ f ∈ G.cellFaces t, G.faceSet f := h.2.2.2.2.1 t

theorem frontier_domain_subset (h : IsPolytopalGeomPartition G) :
    frontier G.domain ⊆ ⋃ f ∈ G.boundaryFaces, G.faceSet f := h.2.2.2.2.2.1

theorem isClosed_face (h : IsPolytopalGeomPartition G) (f : Face) : IsClosed (G.faceSet f) :=
  h.2.2.2.2.2.2.1 f

theorem face_subset_hyperplane (h : IsPolytopalGeomPartition G) (f : Face) :
    ∃ (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ), ‖ν‖ = 1 ∧ G.faceSet f ⊆ {y | ⟪y, ν⟫ = c} :=
  h.2.2.2.2.2.2.2.1 f

theorem face_pairwise_null (h : IsPolytopalGeomPartition G) {f f' : Face} (hne : f ≠ f') :
    Measure.hausdorffMeasure (d - 1) (G.faceSet f ∩ G.faceSet f') = 0 :=
  h.2.2.2.2.2.2.2.2 hne

/-- Homothetic geometric scaling preserves `IsPolytopalGeomPartition`. -/
theorem scaled {G' : PolytopalGeomMesh d Cell Face} {μ : ℝ}
    (h : IsPolytopalGeomPartition G) (hScale : IsScaledGeomMesh G G' μ) :
    IsPolytopalGeomPartition G' := by
  have hμ : 0 < μ := hScale.pos
  have hdom : G'.domain = μ • G.domain := hScale.domain_eq
  let fsmul : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero μ hμ.ne'
  have hImage (s : Set (EuclideanSpace ℝ (Fin d))) : fsmul '' s = μ • s := by
    ext x; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdom, ← hImage]
    exact fsmul.isOpenMap _ h.isOpen_domain
  · intro t; rw [hScale.cellSet_eq t, ← hImage]
    exact fsmul.isOpenMap _ (h.isOpen_cell t)
  · simp_rw [hScale.cellSet_eq, ← hImage, hdom]
    simp_rw [← fsmul.image_closure, ← Set.image_iUnion, h.iUnion_closure_cell,
      ← hImage, fsmul.image_closure]
  · intro x hx y hy
    rw [hdom, Set.mem_smul_set] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hμ.le, hScale.diamDomain_eq]
    exact mul_le_mul_of_nonneg_left (h.dist_le_diamDomain hx₀ hy₀) hμ.le
  · intro t
    rw [hScale.cellSet_eq t, hScale.cellFaces_eq, ← hImage, ← fsmul.image_frontier,
      h.frontier_cell t]
    simp_rw [Set.image_iUnion, hScale.faceSet_eq, hImage]
  · rw [hdom, hScale.boundaryFaces_eq, ← hImage, ← fsmul.image_frontier]
    refine (Set.image_mono h.frontier_domain_subset).trans ?_
    simp_rw [Set.image_iUnion, hScale.faceSet_eq, hImage]
    exact Subset.rfl
  · intro f; rw [hScale.faceSet_eq f, ← hImage]
    exact fsmul.isClosedMap _ (h.isClosed_face f)
  · intro f
    obtain ⟨ν, c, hν, hsub⟩ := h.face_subset_hyperplane f
    refine ⟨ν, μ * c, hν, fun y hy ↦ ?_⟩
    rw [hScale.faceSet_eq f, Set.mem_smul_set] at hy
    rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [Set.mem_ofPred_eq, real_inner_smul_left, (hsub hy₀ : ⟪y₀, ν⟫ = c)]
  · intro f f' hne
    rw [hScale.faceSet_eq f, hScale.faceSet_eq f', ← Set.smul_set_inter₀ hμ.ne']
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : μ • (G.faceSet f ∩ G.faceSet f') = G.faceSet f ∩ G.faceSet f' := by
        ext x
        exact ⟨fun ⟨y, hy, _⟩ ↦ Subsingleton.elim x y ▸ hy, fun hx ↦ ⟨x, hx, Subsingleton.elim _ _⟩⟩
      rw [h0]
      exact h.face_pairwise_null hne
    · have hs0 := Measure.hausdorffMeasure_smul₀ (E := EuclideanSpace ℝ (Fin d))
        (sub_nonneg.2 (Nat.one_le_cast.2 hd) : (0 : ℝ) ≤ (d : ℝ) - 1)
        hμ.ne' (G.faceSet f ∩ G.faceSet f')
      rw [hs0, h.face_pairwise_null hne, smul_zero]

end IsPolytopalGeomPartition

end Partition

/-! ### 2. Hyperplane Ray Prisms and Exceptional Null Sets -/

section RayGeometry

variable {d : ℕ} {Cell : Type u} {Face : Type v}

private lemma isCompact_rayPrism (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsCompact S)
    (e : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsCompact {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S} := by
  have heq : {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S} =
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 - p.1 • e) '' (Icc (0 : ℝ) R ×ˢ S) := by
    ext x; constructor
    · rintro ⟨s, hs, hx⟩; exact ⟨(s, x + s • e), ⟨hs, hx⟩, by simp⟩
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩; exact ⟨s, hs, by simpa using hy⟩
  rw [heq]
  exact (isCompact_Icc.prod hS).image (by fun_prop)

private lemma euclideanHausdorffMeasure_le_hausdorffMeasure (k : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    μHE[k] S ≤ μH[k] S := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure k, smul_apply, smul_eq_mul]
  have hsub : ball (0 : EuclideanSpace ℝ (Fin k)) 1 ⊆
      (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin k ↦ Ioo (-1 : ℝ) 1) := by
    intro x hx i _
    have hnorm : |x i| < 1 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (p := 2) x i).trans_lt (mem_ball_zero_iff.1 hx)
    exact abs_lt.1 hnorm
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin k ↦ Ioo (-1 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≤ (2 : ℝ≥0∞) ^ k := by
    calc volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
        ≤ volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) ⁻¹'
            (Set.univ.pi fun _ : Fin k ↦ Ioo (-1 : ℝ) 1)) := measure_mono hsub
      _ = ∏ _ : Fin k, volume (Ioo (-1 : ℝ) 1) := by
          rw [(PiLp.volume_preserving_ofLp (Fin k)).measure_preimage hmeas.nullMeasurableSet,
            volume_pi_pi]
      _ = (2 : ℝ≥0∞) ^ k := by
          simp [Real.volume_Ioo, show (1 : ℝ) - -1 = 2 by norm_num]
  have hratio : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / (2 : ℝ≥0∞) ^ k ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hball)
  simpa using mul_le_mul' hratio le_rfl

private lemma volume_rayPrism_hyperplane (_hd : 0 < d) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) {c : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS_comp : IsCompact S)
    (hS_sub : S ⊆ {y | ⟪y, ν⟫ = c}) (e : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    volume {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S} =
      ENNReal.ofReal (R * |⟪e, ν⟫|) * μHE[d - 1] S := by
  let ξ := R • e
  have hPeq : {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S} =
      {x | ∃ t ∈ Icc (0 : ℝ) 1, x + t • ξ ∈ S} := by
    ext x; constructor
    · rintro ⟨s, ⟨hs0, hsR⟩, hx⟩
      refine ⟨s / R, ⟨div_nonneg hs0 hR.le, (div_le_one hR).2 hsR⟩, ?_⟩
      simpa [ξ, smul_smul, div_mul_cancel₀ _ hR.ne'] using hx
    · rintro ⟨t, ⟨ht0, ht1⟩, hx⟩
      refine ⟨t * R, ⟨mul_nonneg ht0 hR.le, by nlinarith⟩, ?_⟩
      simpa [ξ, smul_smul] using hx
  rw [hPeq, show R * |⟪e, ν⟫| = |⟪ξ, ν⟫| by
    simp [ξ, real_inner_smul_left, abs_mul, abs_of_pos hR]]
  set P := {x : EuclideanSpace ℝ (Fin d) | ∃ t ∈ Icc (0 : ℝ) 1, x + t • ξ ∈ S}
  have hP_meas : MeasurableSet P := (isCompact_rayPrism S hS_comp ξ 1).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν hP_meas.nullMeasurableSet]
  set α := ⟪ξ, ν⟫
  by_cases hα : α = 0
  · rw [hα, abs_zero, ENNReal.ofReal_zero, zero_mul]
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
      rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]
    refine (lintegral_congr_ae <| hae.mono fun t ht ↦ ?_).trans lintegral_zero
    have h0 : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} = ∅ := by
      ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨s, _, hmem⟩
      have h1 := (hS_sub hmem).out
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν,
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2,
        show ⟪ξ, ν⟫ = 0 from hα] at h1
      exact ht (by linarith)
    change volume _ = 0; rw [h0, measure_empty]
  · have horth : ξ - α • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left]
      dsimp [α, ξ]
      simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      ring
    let ξ_perp : (ℝ ∙ ν)ᗮ := ⟨ξ - α • ν, horth⟩
    let A : Set (ℝ ∙ ν)ᗮ := {u | (u : EuclideanSpace ℝ (Fin d)) + c • ν ∈ S}
    have hA_vol : volume A = μHE[d - 1] S := by
      have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ S)
        (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c)
      rw [finrank_euclideanSpace_fin, Measure.restrict_apply hS_comp.measurableSet,
        inter_eq_left.2 hS_sub,
        Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable
          hS_comp.measurableSet,
        show (fun u : (ℝ ∙ ν)ᗮ ↦ c • ν + (u : EuclideanSpace ℝ (Fin d))) ⁻¹' S = A by
          ext; simp [A, add_comm]] at hmap
      exact hmap.symm
    let J : Set ℝ := Icc (min (c - α) c) (max (c - α) c)
    have hJ_mem (t : ℝ) : t ∈ J ↔ (c - t) / α ∈ Icc (0 : ℝ) 1 := by
      simp only [J, mem_Icc]
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        constructor
        · intro ⟨_, ht2⟩
          exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le,
            (div_le_iff_of_neg hneg).2 (by linarith)⟩
        · intro ⟨_, hs1⟩
          have h1 : c - t ≤ 0 := by
            by_contra hgt; push Not at hgt
            linarith [div_neg_of_pos_of_neg hgt hneg]
          have h2 : α ≤ c - t := by rwa [div_le_iff_of_neg hneg, one_mul] at hs1
          exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        constructor
        · intro ⟨ht1, ht2⟩
          exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
        · intro ⟨hs0, hs1⟩
          have h1 : 0 ≤ c - t := ((div_nonneg_iff.1 hs0).resolve_right
            fun h ↦ absurd h.2 (not_le.2 hpos)).1
          have h2 : c - t ≤ α := by rwa [div_le_one hpos] at hs1
          exact ⟨by linarith, by linarith⟩
    have hsec (t : ℝ) :
        volume {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} =
          J.indicator (fun _ ↦ μHE[d - 1] S) t := by
      by_cases ht : t ∈ J
      · rw [indicator_of_mem ht]
        set s₀ := (c - t) / α
        have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := (hJ_mem t).1 ht
        have hts : t + s₀ * α = c := by dsimp [s₀]; rw [div_mul_cancel₀ _ hα]; ring
        have hset : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} =
            (fun w : (ℝ ∙ ν)ᗮ ↦ s₀ • ξ_perp + w) ⁻¹' A := by
          ext w; simp only [mem_ofPred_eq, mem_preimage, A]
          constructor
          · rintro ⟨s, _, hmem⟩
            have h1 := (hS_sub hmem).out
            rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, hν,
              Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2] at h1
            have hss : s = s₀ := by dsimp [s₀]; rw [eq_div_iff hα]; linarith
            subst hss
            convert hmem using 1
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ξ_perp, ← hts]; module
          · intro hmem
            refine ⟨s₀, hs₀, ?_⟩
            convert hmem using 1
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ξ_perp, ← hts]; module
        rw [hset, measure_preimage_add volume _ A, hA_vol]
      · rw [indicator_of_notMem ht]
        have h0 : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} = ∅ := by
          ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨s, hs, hmem⟩
          have h1 := (hS_sub hmem).out
          rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hν,
            Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2] at h1
          have hs_eq : s = (c - t) / α := by rw [eq_div_iff hα]; linarith
          exact ht ((hJ_mem t).2 (hs_eq ▸ hs))
        change volume _ = 0; rw [h0, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    have hlen : max (c - α) c - min (c - α) c = |α| := by
      rcases le_total α 0 with hle | hle
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos hle]; ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hle]; ring
    rw [hlen, mul_comm]

private lemma volume_frontier_cell_eq_zero [Fintype Face] [DecidableEq Face]
    {G : PolytopalGeomMesh d Cell Face} (hPart : IsPolytopalGeomPartition G) (t : Cell) :
    volume (frontier (G.cellSet t)) = 0 := by
  rw [hPart.frontier_cell t]
  refine (measure_biUnion_null_iff (G.cellFaces t).countable_toSet).2 fun f _ ↦ ?_
  obtain ⟨ν, c, hν, hsub⟩ := hPart.face_subset_hyperplane f
  refine measure_mono_null hsub ?_
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫ = c} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν hm.nullMeasurableSet]
  have hae : ∀ᵐ s : ℝ ∂volume, s ≠ c := by
    rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]
  refine (lintegral_congr_ae <| hae.mono fun s hs ↦ ?_).trans lintegral_zero
  have h0 : {y : (ℝ ∙ ν)ᗮ |
      (y : EuclideanSpace ℝ (Fin d)) + s • ν ∈ {x | ⟪x, ν⟫ = c}} = ∅ := by
    ext y; simp [inner_add_left, real_inner_smul_left, hν,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2, hs]
  change volume _ = 0; rw [h0, measure_empty]

private lemma isCompact_face [Fintype Face] [DecidableEq Face]
    {G : PolytopalGeomMesh d Cell Face} (hPart : IsPolytopalGeomPartition G) (f : Face) :
    IsCompact (G.faceSet f) :=
  Metric.isCompact_of_isClosed_isBounded (hPart.isClosed_face f) (G.faceSet_isBounded f)

private def badRaySet [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) (hPart : IsPolytopalGeomPartition G)
    (e : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (⋃ t : Cell, frontier (G.cellSet t)) ∪
    (⋃ (f : Face) (_ : ⟪e, (hPart.face_subset_hyperplane f).choose⟫ = 0),
      {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ G.faceSet f}) ∪
    ⋃ (f : Face) (f' : Face) (_ : f ≠ f'),
      {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ G.faceSet f ∩ G.faceSet f'}

private lemma volume_badRaySet_eq_zero (hd : 0 < d) [Countable Cell] [Fintype Face]
    [DecidableEq Face] {G : PolytopalGeomMesh d Cell Face} (hPart : IsPolytopalGeomPartition G)
    (e : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    volume (badRaySet G hPart e R) = 0 := by
  unfold badRaySet
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · exact measure_iUnion_null (volume_frontier_cell_eq_zero hPart)
  · refine measure_iUnion_null fun f ↦ ?_
    by_cases h : ⟪e, (hPart.face_subset_hyperplane f).choose⟫ = 0
    · simp only [h, iUnion_true]
      obtain ⟨c, hν, hsub⟩ := (hPart.face_subset_hyperplane f).choose_spec
      rw [volume_rayPrism_hyperplane hd hν (isCompact_face hPart f) hsub e hR, h, abs_zero,
        mul_zero, ENNReal.ofReal_zero, zero_mul]
    · exact measure_iUnion_null fun h0 ↦ absurd h0 h
  · refine measure_iUnion_null fun f ↦ measure_iUnion_null fun f' ↦
      measure_iUnion_null fun hne ↦ ?_
    obtain ⟨c, hν, hsub⟩ := (hPart.face_subset_hyperplane f).choose_spec
    have hnull : μHE[d - 1] (G.faceSet f ∩ G.faceSet f') = 0 :=
      Measure.euclideanHausdorffMeasure_eq_zero_iff.2 <| by
        have hc : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]
        simpa [hc] using hPart.face_pairwise_null hne
    rw [volume_rayPrism_hyperplane hd hν
      ((isCompact_face hPart f).inter (isCompact_face hPart f'))
      (inter_subset_left.trans hsub) e hR, hnull, mul_zero]

private lemma exists_cell_of_open_interval_avoid_faces [Fintype Face] [DecidableEq Face]
    {G : PolytopalGeomMesh d Cell Face} (hPart : IsPolytopalGeomPartition G)
    {x e : EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a < b)
    (hΩ_seg : ∀ s ∈ Ioo a b, x + s • e ∈ G.domain)
    (havoid : ∀ s ∈ Ioo a b, ∀ f : Face, x + s • e ∉ G.faceSet f) :
    ∃ t : Cell, ∀ s ∈ Ioo a b, x + s • e ∈ G.cellSet t := by
  let mid := (a + b) / 2
  have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hnot_fr (s : ℝ) (hs : s ∈ Ioo a b) (t : Cell) : x + s • e ∉ frontier (G.cellSet t) := by
    rw [hPart.frontier_cell t]
    intro hmem
    obtain ⟨f, _, hxf⟩ := mem_iUnion₂.1 hmem
    exact havoid s hs f hxf
  obtain ⟨t, hxcl⟩ :=
    mem_iUnion.1 (hPart.iUnion_closure_cell.symm ▸ subset_closure (hΩ_seg mid hmid))
  have hxt : x + mid • e ∈ G.cellSet t := by
    rcases (closure_eq_interior_union_frontier (s := G.cellSet t) ▸ hxcl) with hint | hfr
    · rwa [(hPart.isOpen_cell t).interior_eq] at hint
    · exact absurd hfr (hnot_fr mid hmid t)
  refine ⟨t, fun s hs ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ x + r • e
  have hγ_cont : Continuous γ := by fun_prop
  have hconn : IsPreconnected (Ioo a b) := isPreconnected_Ioo
  let U : Set ℝ := γ ⁻¹' G.cellSet t
  let V : Set ℝ := γ ⁻¹' (closure (G.cellSet t))ᶜ
  have hUo : IsOpen U := (hPart.isOpen_cell t).preimage hγ_cont
  have hVo : IsOpen V := isClosed_closure.isOpen_compl.preimage hγ_cont
  have hcov : Ioo a b ⊆ U ∪ V := fun r hr ↦ by
    by_cases hrU : γ r ∈ G.cellSet t
    · exact Or.inl hrU
    · refine Or.inr fun hcl ↦ ?_
      rcases (closure_eq_interior_union_frontier (s := G.cellSet t) ▸ hcl) with hint | hfr
      · exact hrU ((hPart.isOpen_cell t).interior_eq ▸ hint)
      · exact hnot_fr r hr t hfr
  have hdisj : Disjoint U V :=
    Set.disjoint_left.2 fun r hrU hrV ↦ hrV (subset_closure hrU)
  rcases hconn.subset_or_subset hUo hVo hdisj hcov with hsubU | hsubV
  · exact hsubU hs
  · exact absurd (subset_closure hxt) (hsubV hmid)

private lemma mem_closure_of_seg_Ioo {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {x e : E} {a b : ℝ} (hab : a < b)
    {S : Set E} (hseg : ∀ s ∈ Ioo a b, x + s • e ∈ S) :
    x + a • e ∈ closure S ∧ x + b • e ∈ closure S := by
  have hcont : Continuous (fun s : ℝ ↦ x + s • e) := by fun_prop
  have hsub : (fun s : ℝ ↦ x + s • e) '' Ioo a b ⊆ S := by
    rintro _ ⟨s, hs, rfl⟩; exact hseg s hs
  have hcl : closure ((fun s : ℝ ↦ x + s • e) '' Ioo a b) ⊆ closure S := closure_mono hsub
  have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩
  have hb : b ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
  exact ⟨hcl (image_closure_subset_closure_image hcont ⟨a, ha, rfl⟩),
    hcl (image_closure_subset_closure_image hcont ⟨b, hb, rfl⟩)⟩

private lemma not_mem_cell_of_mem_face [Fintype Cell] [Fintype Face] [DecidableEq Face]
    {G : PolytopalGeomMesh d Cell Face} (hPart : IsPolytopalGeomPartition G)
    (hConf : G.IsConformingPartition) {f : Face} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ G.faceSet f) (t : Cell) : z ∉ G.cellSet t := by
  have hne : (G.faceCells f).Nonempty := by
    rw [← Finset.card_pos]
    rcases (Finset.mem_union.1 (G.interiorFaces_union_boundaryFaces.symm ▸
        Finset.mem_univ f)) with hint | hbd
    · rw [hConf.1 f hint]; decide
    · rw [hConf.2.1 f hbd]; decide
  obtain ⟨t₀, ht₀⟩ := hne
  have hf₀ : f ∈ G.cellFaces t₀ := (G.mem_faceCells_iff).1 ht₀
  have hfr₀ : z ∈ frontier (G.cellSet t₀) := hPart.frontier_cell t₀ ▸ mem_biUnion hf₀ hz
  intro hzt
  by_cases htt₀ : t = t₀
  · subst htt₀; exact hfr₀.2 (mem_interior_iff_mem_nhds.2 ((hPart.isOpen_cell t).mem_nhds hzt))
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hPart.isOpen_cell t) _ hzt
    obtain ⟨y, hy₀, hyd⟩ := Metric.mem_closure_iff.1 hfr₀.1 r hr
    exact (hPart.cellSet_pairwise_disjoint htt₀).le_bot
      ⟨hball (by rwa [mem_ball, dist_comm]), hy₀⟩

end RayGeometry

/-! ### 3. Cell Packing Along Rays and Pointwise Telescoping -/

section RayPackingAndTelescoping

variable {d : ℕ} {Cell : Type u} {Face : Type v}

private lemma rayBox_measureReal (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) {R h : ℝ}
    (hR : 0 ≤ R) (hh : 0 ≤ h) :
    volume.real {y : EuclideanSpace ℝ (Fin d) |
      y ⟨0, hd⟩ ∈ Icc (x ⟨0, hd⟩ - h) (x ⟨0, hd⟩ + R + h) ∧
      ∀ i : Fin d, i ≠ ⟨0, hd⟩ → y i ∈ Icc (x i - h) (x i + h)} =
      (R + 2 * h) * (2 * h) ^ (d - 1) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let iv : Fin d → Set ℝ := fun i ↦
    if i = i₀ then Icc (x i - h) (x i + R + h) else Icc (x i - h) (x i + h)
  have hpi : {y : EuclideanSpace ℝ (Fin d) |
      y ⟨0, hd⟩ ∈ Icc (x ⟨0, hd⟩ - h) (x ⟨0, hd⟩ + R + h) ∧
      ∀ i : Fin d, i ≠ i₀ → y i ∈ Icc (x i - h) (x i + h)} =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹' (univ.pi iv) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, iv]
    constructor
    · rintro ⟨h0, hi⟩ i
      by_cases heq : i = i₀
      · subst heq; simpa using h0
      · simp [heq, hi i heq]
    · intro hy
      refine ⟨?_, fun i hne ↦ by simpa [hne] using hy i⟩
      simpa [i₀] using hy i₀
  have hmeas : MeasurableSet (univ.pi iv) :=
    MeasurableSet.univ_pi fun i ↦ by dsimp [iv]; split_ifs <;> exact measurableSet_Icc
  rw [Measure.real, hpi,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  have hfac : ∀ i : Fin d, volume (iv i) =
      ENNReal.ofReal (if i = i₀ then R + 2 * h else 2 * h) := fun i ↦ by
    dsimp [iv]
    split_ifs with heq
    · rw [Real.volume_Icc]; congr 1; ring
    · rw [Real.volume_Icc]; congr 1; ring
  simp_rw [hfac]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ i₀)]
  have hconst : ∀ i ∈ (Finset.univ : Finset (Fin d)).erase i₀,
      ENNReal.ofReal (if i = i₀ then R + 2 * h else 2 * h) = ENNReal.ofReal (2 * h) :=
    fun i hi ↦ by
      have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
      simp [hne]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
    show (if i₀ = i₀ then R + 2 * h else 2 * h) = R + 2 * h by simp,
    ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

private lemma card_rayFaces_le (hd : 0 < d) [Fintype Cell] [Nonempty Cell] [Fintype Face]
    [DecidableEq Face] {G : PolytopalGeomMesh d Cell Face} {ρ cGeom : ℝ}
    (hMesh : IsQuasiUniformRegularMesh G ρ cGeom) (x : EuclideanSpace ℝ (Fin d))
    (Tray : Finset Cell)
    (hTray : ∀ t ∈ Tray,
      ∃ s ∈ Icc (0 : ℝ) G.diamDomain,
        x + s • (EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d)) ∈
          closure (G.cellSet t)) :
    (((Tray.biUnion G.cellFaces).card : ℝ)) ≤
      (3 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) * (G.diamDomain / G.meshSize) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  set h := G.meshSize
  set R := G.diamDomain
  have hh : 0 < h := G.meshSize_pos
  have hR : 0 < R := G.diamDomain_pos
  have hcGeom : 0 < cGeom := hMesh.cGeom_pos
  let i₀ : Fin d := ⟨0, hd⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | y i₀ ∈ Icc (x i₀ - h) (x i₀ + R + h) ∧
      ∀ i : Fin d, i ≠ i₀ → y i ∈ Icc (x i - h) (x i + h)}
  have hSub : ∀ t ∈ Tray, G.cellSet t ⊆ B := by
    intro t ht y hy
    obtain ⟨s, ⟨hs0, hsR⟩, hz⟩ := hTray t ht
    have hclSub : closure (G.cellSet t) ⊆ closedBall y h :=
      closure_minimal (fun y' hy' ↦ mem_closedBall_iff_norm.2
        ((norm_sub_rev y y') ▸ (hMesh.cellSet_diam_le t hy hy').trans (G.cellDiam_le_meshSize t)))
        isClosed_closedBall
    have hyz : ‖(x + s • e) - y‖ ≤ h := mem_closedBall_iff_norm.1 (hclSub hz)
    refine ⟨?_, fun i hne ↦ ?_⟩
    · have h0 : |(x i₀ + s) - y i₀| ≤ h := by
        have hcomp := (PiLp.norm_apply_le (p := 2) ((x + s • e) - y) i₀).trans hyz
        simpa [e, i₀] using hcomp
      rw [abs_le] at h0
      exact ⟨by linarith, by linarith⟩
    · have hi : |x i - y i| ≤ h := by
        have hcomp := (PiLp.norm_apply_le (p := 2) ((x + s • e) - y) i).trans hyz
        have he_i : e i = 0 := by simp [e, i₀, hne]
        simpa [he_i] using hcomp
      rw [abs_le] at hi
      exact ⟨by linarith, by linarith⟩
  have hBFin : volume B ≠ ⊤ := by
    have hSubBox : B ⊆ (WithLp.ofLp : _ → Fin d → ℝ) ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Icc (x i - h) (x i + R + h)) := by
      intro y hy i _
      by_cases heq : i = i₀
      · subst heq; exact hy.1
      · exact ⟨(hy.2 i heq).1, (hy.2 i heq).2.trans (by linarith)⟩
    have hvol : volume B < ⊤ :=
      (measure_mono hSubBox).trans_lt <| by
        rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    exact hvol.ne
  have hv0 : 0 < cGeom * h ^ d := mul_pos hcGeom (pow_pos hh d)
  have hCardT : (Tray.card : ℝ) ≤ volume.real B / (cGeom * h ^ d) :=
    PolytopalGeomMesh.card_le_of_pairwise_aeDisjoint_subset_measure Tray G.cellSet B
      (fun t _ ↦ G.cellSet_measurable t)
      (G.cellSet_disjoint.set_pairwise _) hSub hBFin hv0
      fun t _ ↦ (G.cellVol_def t ▸ hMesh.cellVol_ge t)
  have hBVol : volume.real B = (R + 2 * h) * (2 * h) ^ (d - 1) :=
    rayBox_measureReal hd x hR.le hh.le
  have hVolLe : volume.real B ≤ 3 * R * (2 : ℝ) ^ (d - 1) * h ^ (d - 1) := by
    rw [hBVol, mul_pow]
    have hRle : R + 2 * h ≤ 3 * R := by linarith [hMesh.meshSize_le_diamDomain]
    have hpow : 0 ≤ (2 : ℝ) ^ (d - 1) * h ^ (d - 1) := by positivity
    calc (R + 2 * h) * ((2 : ℝ) ^ (d - 1) * h ^ (d - 1))
        ≤ (3 * R) * ((2 : ℝ) ^ (d - 1) * h ^ (d - 1)) := mul_le_mul_of_nonneg_right hRle hpow
      _ = 3 * R * (2 : ℝ) ^ (d - 1) * h ^ (d - 1) := by ring
  have hCardT_le : (Tray.card : ℝ) ≤ (3 * (2 : ℝ) ^ (d - 1) / cGeom) * (R / h) := by
    calc (Tray.card : ℝ) ≤ volume.real B / (cGeom * h ^ d) := hCardT
      _ ≤ (3 * R * (2 : ℝ) ^ (d - 1) * h ^ (d - 1)) / (cGeom * h ^ d) :=
          div_le_div_of_nonneg_right hVolLe hv0.le
      _ = (3 * (2 : ℝ) ^ (d - 1) / cGeom) * (R / h) := by
          have hd_eq : h ^ d = h ^ (d - 1) * h := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
          rw [hd_eq]
          have hpow_ne : h ^ (d - 1) ≠ 0 := (pow_pos hh _).ne'
          field_simp [hcGeom.ne', hh.ne', hpow_ne]
  have hBi : ((Tray.biUnion G.cellFaces).card : ℝ) ≤ (Tray.card : ℝ) * cGeom⁻¹ := by
    have h1 : (Tray.biUnion G.cellFaces).card ≤ ∑ t ∈ Tray, (G.cellFaces t).card :=
      Finset.card_biUnion_le
    have h2 : ∑ t ∈ Tray, ((G.cellFaces t).card : ℝ) ≤ ∑ _t ∈ Tray, cGeom⁻¹ :=
      Finset.sum_le_sum fun t _ ↦ hMesh.card_cellFaces_le t
    calc ((Tray.biUnion G.cellFaces).card : ℝ)
        ≤ ∑ t ∈ Tray, ((G.cellFaces t).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _t ∈ Tray, cGeom⁻¹ := h2
      _ = (Tray.card : ℝ) * cGeom⁻¹ := by simp
  calc ((Tray.biUnion G.cellFaces).card : ℝ)
      ≤ (Tray.card : ℝ) * cGeom⁻¹ := hBi
    _ ≤ ((3 * (2 : ℝ) ^ (d - 1) / cGeom) * (R / h)) * cGeom⁻¹ :=
        mul_le_mul_of_nonneg_right hCardT_le (inv_nonneg.2 hcGeom.le)
    _ = (3 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) * (R / h) := by ring

private lemma pointwise_ray_telescoping (hd : 0 < d) [Fintype Cell] [Nonempty Cell] [Fintype Face]
    [DecidableEq Face] {G : PolytopalGeomMesh d Cell Face}
    (hPart : IsPolytopalGeomPartition G) {ρ cGeom : ℝ}
    (hMesh : IsQuasiUniformRegularMesh G ρ cGeom)
    {x : EuclideanSpace ℝ (Fin d)} (hxΩ : x ∈ G.domain)
    (hx_good : x ∉ badRaySet G hPart (EuclideanSpace.single ⟨0, hd⟩ 1) G.diamDomain) :
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    ∃ (Fcross : Finset Face) (fBd : Face),
      Fcross ⊆ G.interiorFaces ∧
      fBd ∈ G.boundaryFaces ∧
      (∀ g ∈ Fcross, ∃ s ∈ Icc (0 : ℝ) G.diamDomain, x + s • e ∈ G.faceSet g) ∧
      (∃ s ∈ Icc (0 : ℝ) G.diamDomain, x + s • e ∈ G.faceSet fBd) ∧
      ((Fcross.card : ℝ) ≤ (3 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) * (G.diamDomain / G.meshSize)) ∧
      (∀ (uCell : Cell → ℝ) (uFace : Face → ℝ) (t₀ : Cell), x ∈ G.cellSet t₀ →
        |uCell t₀| ≤
          (∑ g ∈ Fcross, ∑ t ∈ G.faceCells g, |uCell t - uFace g|) +
          (∑ t ∈ G.faceCells fBd, |uCell t - uFace fBd|) + |uFace fBd|) := by
  classical
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hConf := hMesh.isConformingPartition
  let E : Set ℝ := {s : ℝ | 0 ≤ s ∧ x + s • e ∉ G.domain}
  have hE_ne : E.Nonempty := by
    refine ⟨G.diamDomain + 1, by linarith [G.diamDomain_pos], fun hmem ↦ ?_⟩
    have hdist : ‖(x + (G.diamDomain + 1) • e) - x‖ ≤ G.diamDomain :=
      hPart.dist_le_diamDomain hmem hxΩ
    rw [add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by linarith [G.diamDomain_pos])] at hdist
    linarith
  have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1⟩
  let tExit : ℝ := sInf E
  have ht0 : 0 < tExit := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hPart.isOpen_domain x hxΩ
    refine hr.trans_le (le_csInf hE_ne fun s ⟨hs0, hsnot⟩ ↦ ?_)
    by_contra hlt; push Not at hlt
    refine hsnot (hball ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg hs0]
    exact hlt
  have hseg : ∀ s ∈ Ico (0 : ℝ) tExit, x + s • e ∈ G.domain := fun s ⟨hs0, hst⟩ ↦ by
    by_contra hsnot
    exact (csInf_le hE_bdd ⟨hs0, hsnot⟩).not_gt hst
  have ht_cl : x + tExit • e ∈ closure G.domain :=
    (mem_closure_of_seg_Ioo ht0 fun s hs ↦ hseg s ⟨hs.1.le, hs.2⟩).2
  have ht_not : x + tExit • e ∉ G.domain := by
    intro hmem
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hPart.isOpen_domain (x + tExit • e) hmem
    obtain ⟨s, hsE, hst⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right tExit hr)
    have hts : tExit ≤ s := csInf_le hE_bdd hsE
    refine hsE.2 (hball ?_)
    rw [mem_ball, dist_eq_norm, show (x + s • e) - (x + tExit • e) = (s - tExit) • e by module,
      norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have htR : tExit ≤ G.diamDomain := by
    have ht_fr : x + tExit • e ∈ frontier G.domain :=
      ⟨ht_cl, by rwa [hPart.isOpen_domain.interior_eq]⟩
    have hcont : Continuous (fun s : ℝ ↦ ‖(x + s • e) - x‖) := by fun_prop
    have ht_mem_cl : tExit ∈ closure (Ico (0 : ℝ) tExit) := by
      rw [closure_Ico ht0.ne]; exact ⟨ht0.le, le_rfl⟩
    have hle_on : ∀ s ∈ Ico (0 : ℝ) tExit, ‖(x + s • e) - x‖ ≤ G.diamDomain :=
      fun s hs ↦ hPart.dist_le_diamDomain (hseg s hs) hxΩ
    have hcl_bound := image_closure_subset_closure_image hcont ⟨tExit, ht_mem_cl, rfl⟩
    have hnorm : ‖(x + tExit • e) - x‖ ≤ G.diamDomain :=
      isClosed_Iic.closure_subset_iff.2 (by rintro _ ⟨s, hs, rfl⟩; exact hle_on s hs) hcl_bound
    rwa [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg ht0.le] at hnorm
  have hx_not_fr0 : ∀ t : Cell, x ∉ frontier (G.cellSet t) := fun t h ↦
    hx_good (Or.inl (Or.inl (mem_iUnion.2 ⟨t, h⟩)))
  have hx_not_ortho : ∀ f : Face, ⟪e, (hPart.face_subset_hyperplane f).choose⟫ = 0 →
      ¬ ∃ s ∈ Icc (0 : ℝ) G.diamDomain, x + s • e ∈ G.faceSet f := fun f ho hsw ↦
    hx_good (Or.inl (Or.inr (mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨ho, hsw⟩⟩)))
  have hx_not_ridge : ∀ f f' : Face, f ≠ f' →
      ∀ s ∈ Icc (0 : ℝ) G.diamDomain, x + s • e ∉ G.faceSet f ∩ G.faceSet f' :=
    fun f f' hne s hs hmem ↦
      hx_good (Or.inr (mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨f', mem_iUnion.2 ⟨hne, s, hs, hmem⟩⟩⟩))
  have h_unique_time (f : Face) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) G.diamDomain)
      (h1 : x + s₁ • e ∈ G.faceSet f) (h2 : x + s₂ • e ∈ G.faceSet f) : s₁ = s₂ := by
    have horth_ne : ⟪e, (hPart.face_subset_hyperplane f).choose⟫ ≠ 0 :=
      fun ho ↦ hx_not_ortho f ho ⟨s₁, hs₁, h1⟩
    obtain ⟨c, _, hsub⟩ := (hPart.face_subset_hyperplane f).choose_spec
    have eq1 := (hsub h1).out
    have eq2 := (hsub h2).out
    rw [inner_add_left, real_inner_smul_left] at eq1 eq2
    exact mul_right_cancel₀ horth_ne (by linarith)
  have ht_fr : x + tExit • e ∈ frontier G.domain :=
    ⟨ht_cl, by rwa [hPart.isOpen_domain.interior_eq]⟩
  obtain ⟨fBd, hfBd_bd, hx_fBd⟩ := mem_iUnion₂.1 (hPart.frontier_domain_subset ht_fr)
  have hfBd_uniq : ∀ f' : Face, x + tExit • e ∈ G.faceSet f' → f' = fBd := fun f' hf' ↦ by
    by_contra hne
    exact hx_not_ridge f' fBd hne tExit ⟨ht0.le, htR⟩ ⟨hf', hx_fBd⟩
  let Fint : Finset Face := Finset.univ.filter fun g ↦
    ∃ s ∈ Ioo (0 : ℝ) tExit, x + s • e ∈ G.faceSet g
  have hFint_time : ∀ g ∈ Fint, ∃! s : ℝ, s ∈ Ioo (0 : ℝ) tExit ∧ x + s • e ∈ G.faceSet g :=
    fun g hg ↦ by
      obtain ⟨s, hs, hxg⟩ := (Finset.mem_filter.1 hg).2
      exact ⟨s, ⟨hs, hxg⟩, fun s' ⟨_, hxg'⟩ ↦
        (h_unique_time g ⟨hs.1.le, hs.2.le.trans htR⟩ hxg hxg').symm⟩
  let sOf (g : Face) : ℝ := if h : g ∈ Fint then (hFint_time g h).choose else 0
  have hsOf_spec {g : Face} (hg : g ∈ Fint) :
      sOf g ∈ Ioo (0 : ℝ) tExit ∧ x + sOf g • e ∈ G.faceSet g := by
    dsimp [sOf]; rw [dite_eq_left hg]; exact (hFint_time g hg).choose_spec.1
  have hsOf_inj : Set.InjOn sOf Fint := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    by_contra hne
    have h1 := (hsOf_spec hg₁).2
    have h2 := heq ▸ (hsOf_spec hg₂).2
    exact hx_not_ridge g₁ g₂ hne (sOf g₁)
      ⟨(hsOf_spec hg₁).1.1.le, (hsOf_spec hg₁).1.2.le.trans htR⟩ ⟨h1, h2⟩
  let Tset : Finset ℝ := Fint.image sOf
  let k := Tset.card
  let tOrd : Fin k ≃o Tset := Tset.orderIsoOfFin rfl
  let p : Fin (k + 2) → ℝ := fun j ↦
    if hj0 : j.1 = 0 then 0
    else if hj1 : j.1 = k + 1 then tExit
    else (tOrd ⟨j.1 - 1, by omega⟩ : ℝ)
  have hp_zero : p 0 = 0 := by simp [p]
  have hp_last : p (Fin.last (k + 1)) = tExit := by simp [p]
  have hp_strict : StrictMono p := by
    intro a b hab
    change a.1 < b.1 at hab
    dsimp only [p]
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
    · omega
    · exact ht0
    · obtain ⟨g, hg, hval⟩ := Finset.mem_image.1 (tOrd ⟨b.1 - 1, _⟩).2
      rw [← hval]; exact (hsOf_spec hg).1.1
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨g, hg, hval⟩ := Finset.mem_image.1 (tOrd ⟨a.1 - 1, _⟩).2
      rw [← hval]; exact (hsOf_spec hg).1.2
    · exact tOrd.strictMono (by change a.1 - 1 < b.1 - 1; omega)
  have hp_mem_Icc (j : Fin (k + 2)) : p j ∈ Icc (0 : ℝ) tExit :=
    ⟨hp_zero ▸ hp_strict.monotone (Fin.zero_le j), hp_last ▸ hp_strict.monotone (Fin.le_last j)⟩
  have h_no_face (j : Fin (k + 1)) (s : ℝ) (hs : s ∈ Ioo (p j.castSucc) (p j.succ))
      (f : Face) : x + s • e ∉ G.faceSet f := by
    intro hxf
    have hs_ioo : s ∈ Ioo (0 : ℝ) tExit :=
      ⟨(hp_mem_Icc j.castSucc).1.trans_lt hs.1, hs.2.trans_le (hp_mem_Icc j.succ).2⟩
    have hfF : f ∈ Fint := Finset.mem_filter.2 ⟨Finset.mem_univ f, s, hs_ioo, hxf⟩
    have hs_eq : s = sOf f := by
      have h1 := (hFint_time f hfF).choose_spec.2 s ⟨hs_ioo, hxf⟩
      dsimp [sOf]; rw [dite_eq_left hfF]; exact h1
    have hsT : s ∈ Tset := hs_eq ▸ Finset.mem_image_of_mem sOf hfF
    let idx : Fin k := tOrd.symm ⟨s, hsT⟩
    have hp_idx : p ⟨idx.1 + 1, by omega⟩ = s := by
      dsimp [p]
      have h2 : idx.1 + 1 ≠ k + 1 := by have := idx.2; omega
      rw [ite_eq_right h2]
      exact congrArg Subtype.val (tOrd.apply_symm_apply ⟨s, hsT⟩)
    rw [← hp_idx] at hs
    have hlt1 := hp_strict.lt_iff_lt.1 hs.1
    have hlt2 := hp_strict.lt_iff_lt.1 hs.2
    change j.1 < idx.1 + 1 at hlt1
    change idx.1 + 1 < j.1 + 1 at hlt2
    omega
  have h_cell_interval (j : Fin (k + 1)) :
      ∃ t : Cell, ∀ s ∈ Ioo (p j.castSucc) (p j.succ), x + s • e ∈ G.cellSet t :=
    exists_cell_of_open_interval_avoid_faces hPart (hp_strict j.castSucc_lt_succ)
      (fun s hs ↦ hseg s ⟨(hp_mem_Icc j.castSucc).1.trans hs.1.le,
        hs.2.trans_le (hp_mem_Icc j.succ).2⟩) (h_no_face j)
  choose C_of hC_of using h_cell_interval
  have hx0_mem : x ∈ G.cellSet (C_of 0) := by
    have hcl := (mem_closure_of_seg_Ioo
      (hp_strict (Fin.castSucc_lt_succ (i := (0 : Fin (k + 1))))) (hC_of 0)).1
    rw [Fin.castSucc_zero, hp_zero, zero_smul, add_zero] at hcl
    rcases (closure_eq_interior_union_frontier (s := G.cellSet (C_of 0)) ▸ hcl) with hi | hfr
    · exact (hPart.isOpen_cell _).interior_eq ▸ hi
    · exact absurd hfr (hx_not_fr0 _)
  have hfBd_cell : fBd ∈ G.cellFaces (C_of (Fin.last k)) := by
    have hcl := (mem_closure_of_seg_Ioo (hp_strict (Fin.castSucc_lt_succ (i := Fin.last k)))
      (hC_of (Fin.last k))).2
    rw [show p (Fin.last k).succ = tExit from hp_last] at hcl
    have hfr : x + tExit • e ∈ frontier (G.cellSet (C_of (Fin.last k))) :=
      ⟨hcl, fun hi ↦ not_mem_cell_of_mem_face hPart hConf hx_fBd _ (interior_subset hi)⟩
    obtain ⟨f', hf'C, hxf'⟩ := mem_iUnion₂.1 (hPart.frontier_cell _ ▸ hfr)
    rwa [← hfBd_uniq f' hxf']
  have hbij_face (i : Fin k) : ∃! g : Face, g ∈ Fint ∧ sOf g = (tOrd i : ℝ) := by
    obtain ⟨g, hg, hval⟩ := Finset.mem_image.1 (tOrd i).2
    exact ⟨g, ⟨hg, hval⟩, fun g' ⟨hg', hval'⟩ ↦ hsOf_inj hg' hg (hval'.trans hval.symm)⟩
  let σOf (i : Fin k) : Face := (hbij_face i).choose
  have hσOf_mem (i : Fin k) : σOf i ∈ Fint := (hbij_face i).choose_spec.1.1
  have hsOf_σOf (i : Fin k) : sOf (σOf i) = (tOrd i : ℝ) := (hbij_face i).choose_spec.1.2
  have hσOf_inj : Function.Injective σOf := fun i₁ i₂ heq ↦ by
    have ht := (hsOf_σOf i₁).symm.trans (congrArg sOf heq |>.trans (hsOf_σOf i₂))
    exact tOrd.injective (Subtype.ext ht)
  have hp_mid (i : Fin k) : p ⟨i.1 + 1, by omega⟩ = sOf (σOf i) := by
    rw [hsOf_σOf i]; dsimp [p]
    have h2 : i.1 + 1 ≠ k + 1 := by have := i.2; omega
    rw [ite_eq_right h2]
  have hface_adj (i : Fin k) :
      let jL : Fin (k + 1) := ⟨i.1, by omega⟩
      let jR : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
      σOf i ∈ G.cellFaces (C_of jL) ∧ σOf i ∈ G.cellFaces (C_of jR) := by
    intro jL jR
    have hpsucc : p jL.succ = sOf (σOf i) := hp_mid i
    have hpcast : p jR.castSucc = sOf (σOf i) := hp_mid i
    have hxσ := (hsOf_spec (hσOf_mem i)).2
    have huniq : ∀ f' : Face, x + sOf (σOf i) • e ∈ G.faceSet f' → f' = σOf i :=
      fun f' hf' ↦ by_contra fun hne ↦ hx_not_ridge f' (σOf i) hne _
        ⟨(hsOf_spec (hσOf_mem i)).1.1.le, (hsOf_spec (hσOf_mem i)).1.2.le.trans htR⟩ ⟨hf', hxσ⟩
    have hclL := (mem_closure_of_seg_Ioo (hpsucc ▸ hp_strict jL.castSucc_lt_succ)
      (fun s hs ↦ hC_of jL s (hpsucc.symm ▸ hs))).2
    have hclR := (mem_closure_of_seg_Ioo (hpcast ▸ hp_strict jR.castSucc_lt_succ)
      (fun s hs ↦ hC_of jR s (hpcast.symm ▸ hs))).1
    have hfrL : x + sOf (σOf i) • e ∈ frontier (G.cellSet (C_of jL)) :=
      ⟨hclL, fun hi ↦ not_mem_cell_of_mem_face hPart hConf hxσ _ (interior_subset hi)⟩
    have hfrR : x + sOf (σOf i) • e ∈ frontier (G.cellSet (C_of jR)) :=
      ⟨hclR, fun hi ↦ not_mem_cell_of_mem_face hPart hConf hxσ _ (interior_subset hi)⟩
    obtain ⟨fL, hfL, hxfL⟩ := mem_iUnion₂.1 (hPart.frontier_cell _ ▸ hfrL)
    obtain ⟨fR, hfR, hxfR⟩ := mem_iUnion₂.1 (hPart.frontier_cell _ ▸ hfrR)
    exact ⟨huniq fL hxfL ▸ hfL, huniq fR hxfR ▸ hfR⟩
  let Icross : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ C_of ⟨i.1, by omega⟩ ≠ C_of ⟨i.1 + 1, by omega⟩
  let Fcross : Finset Face := Icross.image σOf
  let Tray : Finset Cell := Finset.univ.filter fun t : Cell ↦
    ∃ s ∈ Icc (0 : ℝ) G.diamDomain, x + s • e ∈ closure (G.cellSet t)
  have hFcross_int : Fcross ⊆ G.interiorFaces := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
    have hne : C_of ⟨i.1, by omega⟩ ≠ C_of ⟨i.1 + 1, by omega⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨hL, hR⟩ := hface_adj i
    have hcard_ge : 2 ≤ (G.faceCells (σOf i)).card := by
      have hsub : ({C_of ⟨i.1, by omega⟩, C_of ⟨i.1 + 1, by omega⟩} : Finset Cell) ⊆
          G.faceCells (σOf i) := by
        intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact (G.mem_faceCells_iff).2 hL
        · rw [Finset.mem_singleton.1 ht']; exact (G.mem_faceCells_iff).2 hR
      have hcard2 : ({C_of ⟨i.1, by omega⟩, C_of ⟨i.1 + 1, by omega⟩} : Finset Cell).card = 2 :=
        Finset.card_pair hne
      exact hcard2 ▸ Finset.card_le_card hsub
    by_contra hnot
    have hbd : σOf i ∈ G.boundaryFaces := (G.mem_boundaryFaces_iff).2 <| by
      simpa [PolytopalMesh.isInteriorFace_iff] using hnot
    have hcard1 := hConf.2.1 (σOf i) hbd
    omega
  have hFcross_bi : Fcross ⊆ Tray.biUnion G.cellFaces := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hg
    refine Finset.mem_biUnion.2 ⟨C_of ⟨i.1, by omega⟩, ?_, (hface_adj i).1⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, sOf (σOf i),
      ⟨(hsOf_spec (hσOf_mem i)).1.1.le, (hsOf_spec (hσOf_mem i)).1.2.le.trans htR⟩, ?_⟩
    exact hPart.frontier_cell (C_of ⟨i.1, by omega⟩) ▸
      mem_biUnion (hface_adj i).1 (hsOf_spec (hσOf_mem i)).2 |>.1
  have hCard_le : (Fcross.card : ℝ) ≤
      (3 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) * (G.diamDomain / G.meshSize) :=
    le_trans (by exact_mod_cast Finset.card_le_card hFcross_bi)
      (card_rayFaces_le hd hMesh x Tray fun _ ht ↦ (Finset.mem_filter.1 ht).2)
  refine ⟨Fcross, fBd, hFcross_int, hfBd_bd, ?_, ?_, hCard_le, ?_⟩
  · intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨sOf (σOf i),
      ⟨(hsOf_spec (hσOf_mem i)).1.1.le, (hsOf_spec (hσOf_mem i)).1.2.le.trans htR⟩,
      (hsOf_spec (hσOf_mem i)).2⟩
  · exact ⟨tExit, ⟨ht0.le, htR⟩, hx_fBd⟩
  · intro uCell uFace t₀ ht₀_mem
    have ht0_eq : t₀ = C_of 0 := by
      by_contra hne
      exact (hPart.cellSet_pairwise_disjoint hne).le_bot ⟨ht₀_mem, hx0_mem⟩
    subst ht0_eq
    have htel : ∀ m : ℕ, (hm : m ≤ k) →
        |uCell (C_of ⟨m, by omega⟩) - uCell (C_of 0)| ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m),
            |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)| := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hset : (Finset.univ.filter fun i : Fin k ↦ i.1 < m + 1) =
            insert ⟨m, hmk⟩ (Finset.univ.filter fun i : Fin k ↦ i.1 < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨m, hmk⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ i.1 < m) := by simp
        rw [hset, Finset.sum_insert hnot]
        calc |uCell (C_of ⟨m + 1, by omega⟩) - uCell (C_of 0)|
            = |(uCell (C_of ⟨m + 1, by omega⟩) - uCell (C_of ⟨m, by omega⟩)) +
                (uCell (C_of ⟨m, by omega⟩) - uCell (C_of 0))| := by ring_nf
          _ ≤ |uCell (C_of ⟨m + 1, by omega⟩) - uCell (C_of ⟨m, by omega⟩)| +
                |uCell (C_of ⟨m, by omega⟩) - uCell (C_of 0)| := abs_add_le _ _
          _ ≤ |uCell (C_of ⟨m + 1, by omega⟩) - uCell (C_of ⟨m, by omega⟩)| +
                ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m),
                  |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)| :=
              add_le_add_right (ih hmk.le) _
    have h1 := htel k le_rfl
    simp only [Fin.is_lt, Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at h1
    have hsum_cross : ∑ i : Fin k,
        |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)| ≤
        ∑ g ∈ Fcross, ∑ t ∈ G.faceCells g, |uCell t - uFace g| := by
      have hsplit : ∑ i : Fin k,
          |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)| =
          ∑ i ∈ Icross, |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)| := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
          (fun i ↦ C_of ⟨i.1, by omega⟩ ≠ C_of ⟨i.1 + 1, by omega⟩)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦
            ¬ C_of ⟨i.1, by omega⟩ ≠ C_of ⟨i.1 + 1, by omega⟩),
            |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)| = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have heq : C_of ⟨i.1, by omega⟩ = C_of ⟨i.1 + 1, by omega⟩ :=
              not_not.1 (Finset.mem_filter.1 hi).2
            simp [heq]
        rw [hzero, add_zero]
      rw [hsplit, Finset.sum_image (f := fun g ↦ ∑ t ∈ G.faceCells g, |uCell t - uFace g|)
        (fun i₁ _ i₂ _ h ↦ hσOf_inj h)]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hne : C_of ⟨i.1, by omega⟩ ≠ C_of ⟨i.1 + 1, by omega⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨hL, hR⟩ := hface_adj i
      have hsub : ({C_of ⟨i.1, by omega⟩, C_of ⟨i.1 + 1, by omega⟩} : Finset Cell) ⊆
          G.faceCells (σOf i) := fun t ht ↦ by
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact (G.mem_faceCells_iff).2 hL
        · rw [Finset.mem_singleton.1 ht']; exact (G.mem_faceCells_iff).2 hR
      calc |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)|
          ≤ |uCell (C_of ⟨i.1 + 1, by omega⟩) - uFace (σOf i)| +
              |uCell (C_of ⟨i.1, by omega⟩) - uFace (σOf i)| := by
            rw [show uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩) =
              (uCell (C_of ⟨i.1 + 1, by omega⟩) - uFace (σOf i)) -
                (uCell (C_of ⟨i.1, by omega⟩) - uFace (σOf i)) by ring]
            exact abs_sub _ _
        _ = ∑ t ∈ ({C_of ⟨i.1, by omega⟩, C_of ⟨i.1 + 1, by omega⟩} : Finset Cell),
              |uCell t - uFace (σOf i)| := by
            rw [Finset.sum_pair hne, add_comm]
        _ ≤ ∑ t ∈ G.faceCells (σOf i), |uCell t - uFace (σOf i)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    have hlast_le : |uCell (C_of (Fin.last k)) - uFace fBd| ≤
        ∑ t ∈ G.faceCells fBd, |uCell t - uFace fBd| :=
      Finset.single_le_sum (f := fun t ↦ |uCell t - uFace fBd|)
        (fun _ _ ↦ abs_nonneg _) ((G.mem_faceCells_iff).2 hfBd_cell)
    calc |uCell (C_of 0)|
        = |uFace fBd + (uCell (C_of (Fin.last k)) - uFace fBd) -
            (uCell (C_of (Fin.last k)) - uCell (C_of 0))| := by ring_nf
      _ ≤ |uFace fBd + (uCell (C_of (Fin.last k)) - uFace fBd)| +
            |uCell (C_of (Fin.last k)) - uCell (C_of 0)| := abs_sub _ _
      _ ≤ (|uFace fBd| + |uCell (C_of (Fin.last k)) - uFace fBd|) +
            |uCell (C_of (Fin.last k)) - uCell (C_of 0)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|uFace fBd| + ∑ t ∈ G.faceCells fBd, |uCell t - uFace fBd|) +
            ∑ i : Fin k, |uCell (C_of ⟨i.1 + 1, by omega⟩) - uCell (C_of ⟨i.1, by omega⟩)| :=
          add_le_add (add_le_add le_rfl hlast_le) h1
      _ ≤ (∑ g ∈ Fcross, ∑ t ∈ G.faceCells g, |uCell t - uFace g|) +
            (∑ t ∈ G.faceCells fBd, |uCell t - uFace fBd|) + |uFace fBd| := by
          linarith [hsum_cross]

end RayPackingAndTelescoping

/-! ### 4. Discrete Poincaré Inequality (DEGH 2018 Lemma B.22) and HHO Mean Corollary -/

section DiscretePoincareMain

/-- **Discrete Poincaré inequality (Droniou–Eymard–Gallouët–Herbin 2018, Lemma B.22)** on a
quasi-uniform regular geometric polytopal mesh `G` with partition compatibility `hPart` in
dimension `d ≥ 1`: for every piecewise constant cell-face pair `(uCell, uFace)`,
$$\sum_{t \in \mathcal{T}_h} |t|_d \, u_t^2 \le \frac{9 \cdot 2^{d-1}}{c_{\mathrm{geom}}^2}
  \left(\mathrm{diam}(\Omega)^2 \Bigl(\sum_{g \in \mathcal{F}_h^{\mathrm{int}}}
  \frac{|g|_{d-1}}{h} \bigl(\sum_{t \in \mathcal{T}_g} |u_t - u_g|\bigr)^2
  + \sum_{f \in \mathcal{F}_h^{\mathrm{bd}}} \frac{|f|_{d-1}}{h}
  \bigl(\sum_{t \in \mathcal{T}_f} |u_t - u_f|\bigr)^2\Bigr)
  + \mathrm{diam}(\Omega) \sum_{f \in \mathcal{F}_h^{\mathrm{bd}}} |f|_{d-1} u_f^2\right),$$
with mesh-independent constant depending only on `(d, cGeom)`. -/
theorem discretePoincare_piecewiseConst_le {d : ℕ} (hd : 1 ≤ d) {Cell : Type u}
    {Face : Type v} [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    {G : PolytopalGeomMesh d Cell Face} (hPart : IsPolytopalGeomPartition G)
    {ρ cGeom : ℝ} (hMesh : IsQuasiUniformRegularMesh G ρ cGeom)
    (uCell : Cell → ℝ) (uFace : Face → ℝ) :
    (∑ t : Cell, G.cellVol t * uCell t ^ 2) ≤
      (9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) *
        (G.diamDomain ^ 2 *
          ((∑ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g *
              (∑ t ∈ G.faceCells g, |uCell t - uFace g|) ^ 2) +
            ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f *
              (∑ t ∈ G.faceCells f, |uCell t - uFace f|) ^ 2) +
          G.diamDomain * ∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2) := by
  classical
  have hd0 : 0 < d := hd
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let R := G.diamDomain
  have hR : 0 < R := G.diamDomain_pos
  have hh : 0 < G.meshSize := G.meshSize_pos
  have hcGeom : 0 < cGeom := hMesh.cGeom_pos
  have hcGeom1 : cGeom ≤ 1 := hMesh.cGeom_le_one
  let Ccard : ℝ := 3 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2
  have hCcard_ge3 : 3 ≤ Ccard := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
    have hden : 0 < cGeom ^ 2 := sq_pos_of_pos hcGeom
    have hden1 : cGeom ^ 2 ≤ 1 := pow_le_one₀ hcGeom.le hcGeom1
    dsimp [Ccard]
    rw [le_div_iff₀ hden]
    nlinarith
  let cellInterp : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ t : Cell, (G.cellSet t).indicator (fun _ ↦ uCell t) x
  have hInterp_mem : ∀ {t₀ : Cell} {x : EuclideanSpace ℝ (Fin d)},
      x ∈ G.cellSet t₀ → cellInterp x = uCell t₀ := fun {t₀ x} hx ↦ by
    dsimp [cellInterp]
    rw [Finset.sum_eq_single t₀]
    · simp [hx]
    · intro t _ hne
      have hnot : x ∉ G.cellSet t := Set.disjoint_right.1 (hPart.cellSet_pairwise_disjoint hne) hx
      simp [hnot]
    · simp
  have hU_vol : volume (G.domain \ ⋃ t : Cell, G.cellSet t) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null (volume_frontier_cell_eq_zero hPart))
    intro x ⟨hxΩ, hxU⟩
    obtain ⟨t, hcl⟩ := mem_iUnion.1 (hPart.iUnion_closure_cell.symm ▸ subset_closure hxΩ)
    rcases (closure_eq_interior_union_frontier (s := G.cellSet t) ▸ hcl) with hi | hfr
    · exact absurd (mem_iUnion.2 ⟨t, (hPart.isOpen_cell t).interior_eq ▸ hi⟩) hxU
    · exact mem_iUnion.2 ⟨t, hfr⟩
  have hLHS_eq : ∫ x in G.domain, cellInterp x ^ 2 = ∑ t : Cell, G.cellVol t * uCell t ^ 2 := by
    have hsubU : (⋃ t ∈ (Finset.univ : Finset Cell), G.cellSet t) ⊆ G.domain :=
      iUnion₂_subset fun t _ ↦ G.cellSet_subset t
    have hDiff1 : volume (G.domain \ ⋃ t ∈ (Finset.univ : Finset Cell), G.cellSet t) = 0 := by
      simpa using hU_vol
    have hDiff2 : volume ((⋃ t ∈ (Finset.univ : Finset Cell), G.cellSet t) \ G.domain) = 0 := by
      rw [Set.sdiff_eq_empty.2 hsubU, measure_empty]
    have hU_eq : ∫ x in G.domain, cellInterp x ^ 2 =
        ∫ x in ⋃ t ∈ (Finset.univ : Finset Cell), G.cellSet t, cellInterp x ^ 2 :=
      setIntegral_congr_set (ae_eq_set.2 ⟨hDiff1, hDiff2⟩)
    rw [hU_eq, integral_biUnion_finset]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [setIntegral_congr_fun (G.cellSet_measurable t) fun x hx ↦ by rw [hInterp_mem hx],
        setIntegral_const, smul_eq_mul, G.cellVol_def]
    · exact fun t _ ↦ G.cellSet_measurable t
    · exact (hPart.cellSet_pairwise_disjoint).set_pairwise _
    · exact fun t _ ↦ (integrableOn_of_continuous_isBounded (G.cellSet_measurable t)
        (G.cellSet_isBounded t) (G.cellVol_ne_top t)
        (continuous_const (y := uCell t ^ 2))).congr_fun
        (fun x hx ↦ by simp [hInterp_mem hx]) (G.cellSet_measurable t)
  let prism (f : Face) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ G.faceSet f}
  have hprism_cpt (f : Face) : IsCompact (prism f) :=
    isCompact_rayPrism (G.faceSet f) (isCompact_face hPart f) e R
  have hprism_meas (f : Face) : MeasurableSet (prism f) := (hprism_cpt f).measurableSet
  have hprism_vol (f : Face) : volume.real (prism f) ≤ R * G.faceArea f := by
    obtain ⟨ν, c, hν, hsub⟩ := hPart.face_subset_hyperplane f
    have hvol := volume_rayPrism_hyperplane hd0 hν (isCompact_face hPart f) hsub e hR
    have hle_hm : μHE[d - 1] (G.faceSet f) ≤ μH[(d : ℝ) - 1] (G.faceSet f) := by
      have hc : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd0, Nat.cast_one]
      rw [hc]
      exact euclideanHausdorffMeasure_le_hausdorffMeasure (d - 1) (G.faceSet f)
    have hle_vol :
        volume (prism f) ≤ ENNReal.ofReal (R * |⟪e, ν⟫|) * μH[(d : ℝ) - 1] (G.faceSet f) :=
      hvol.le.trans (mul_le_mul' le_rfl hle_hm)
    have hfin : ENNReal.ofReal (R * |⟪e, ν⟫|) * μH[(d : ℝ) - 1] (G.faceSet f) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (G.faceArea_ne_top f)
    have hpos : 0 ≤ R * |⟪e, ν⟫| := by positivity
    have hreal : volume.real (prism f) ≤ R * |⟪e, ν⟫| * G.faceArea f := by
      rw [Measure.real, G.faceArea_def, Measure.real, ← ENNReal.toReal_ofReal hpos,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono hfin hle_vol
    have hle1 : |⟪e, ν⟫| ≤ 1 := by
      calc |⟪e, ν⟫| ≤ ‖e‖ * ‖ν‖ := abs_real_inner_le_norm e ν
        _ = 1 := by rw [he, hν, mul_one]
    exact hreal.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hle1 hR.le).trans_eq (mul_one R))
      (G.faceArea_pos' f).le)
  let cInt (g : Face) : ℝ := (∑ t ∈ G.faceCells g, |uCell t - uFace g|) ^ 2
  let cBd (f : Face) : ℝ := (∑ t ∈ G.faceCells f, |uCell t - uFace f|) ^ 2
  let rhsFn (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    3 * Ccard * (R / G.meshSize) *
        (∑ g ∈ G.interiorFaces, (prism g).indicator (fun _ ↦ cInt g) x) +
      3 * (∑ f ∈ G.boundaryFaces, (prism f).indicator (fun _ ↦ cBd f) x) +
      3 * (∑ f ∈ G.boundaryFaces, (prism f).indicator (fun _ ↦ uFace f ^ 2) x)
  have hInd_int (S : Finset Face) (w : Face → ℝ) :
      Integrable (fun x ↦ ∑ f ∈ S, (prism f).indicator (fun _ ↦ w f) x) volume := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert f T hfT ihT =>
      have heq : (fun x ↦ ∑ f' ∈ insert f T, (prism f').indicator (fun _ ↦ w f') x) =
          (prism f).indicator (fun _ ↦ w f) +
            fun x ↦ ∑ f' ∈ T, (prism f').indicator (fun _ ↦ w f') x := by
        ext x; simp [Finset.sum_insert hfT]
      have hfInt : Integrable ((prism f).indicator (fun _ ↦ w f)) volume :=
        (integrable_indicator_iff (hprism_meas f)).2
          (integrableOn_of_continuous_isBounded (hprism_meas f) (hprism_cpt f).isBounded
            (hprism_cpt f).measure_lt_top.ne (continuous_const (y := w f)))
      rw [heq]
      exact hfInt.add ihT
  have hrhs_int : Integrable rhsFn volume :=
    (((hInd_int G.interiorFaces cInt).const_mul _).add
      ((hInd_int G.boundaryFaces cBd).const_mul 3)).add
      ((hInd_int G.boundaryFaces (fun f ↦ uFace f ^ 2)).const_mul 3)
  have hLHS_int : IntegrableOn (fun x ↦ cellInterp x ^ 2) G.domain volume := by
    have hpt : (fun x ↦ cellInterp x ^ 2) =
        fun x ↦ ∑ t : Cell, (G.cellSet t).indicator (fun _ ↦ uCell t ^ 2) x := by
      ext x
      by_cases hx : ∃ t₀ : Cell, x ∈ G.cellSet t₀
      · obtain ⟨t₀, hx₀⟩ := hx
        rw [hInterp_mem hx₀, Finset.sum_eq_single t₀]
        · simp [hx₀]
        · intro t _ hne
          have hnot : x ∉ G.cellSet t :=
            Set.disjoint_right.1 (hPart.cellSet_pairwise_disjoint hne) hx₀
          simp [hnot]
        · simp
      · push Not at hx
        have h0 : cellInterp x = 0 := Finset.sum_eq_zero fun t _ ↦ by simp [hx t]
        rw [h0, zero_pow two_ne_zero]
        exact (Finset.sum_eq_zero fun t _ ↦ by simp [hx t]).symm
    rw [hpt]
    have hAll : Integrable (fun x ↦ ∑ t : Cell, (G.cellSet t).indicator (fun _ ↦ uCell t ^ 2) x)
        volume := by
      induction (Finset.univ : Finset Cell) using Finset.induction_on with
      | empty => simp
      | @insert t T htT ihT =>
        have heq : (fun x ↦ ∑ t' ∈ insert t T, (G.cellSet t').indicator (fun _ ↦ uCell t' ^ 2) x) =
            (G.cellSet t).indicator (fun _ ↦ uCell t ^ 2) +
              fun x ↦ ∑ t' ∈ T, (G.cellSet t').indicator (fun _ ↦ uCell t' ^ 2) x := by
          ext x; simp [Finset.sum_insert htT]
        have htInt : Integrable ((G.cellSet t).indicator (fun _ ↦ uCell t ^ 2)) volume :=
          (integrable_indicator_iff (G.cellSet_measurable t)).2
            (integrableOn_of_continuous_isBounded (G.cellSet_measurable t) (G.cellSet_isBounded t)
              (G.cellVol_ne_top t) (continuous_const (y := uCell t ^ 2)))
        rw [heq]
        exact htInt.add ihT
    exact hAll.integrableOn
  have hae_bad : ∀ᵐ x ∂volume.restrict G.domain, x ∉ badRaySet G hPart e R := by
    rw [ae_restrict_iff' hPart.isOpen_domain.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (volume_badRaySet_eq_zero hd0 hPart e hR)
    push Not at hx
    exact hx.2
  have hae_cell : ∀ᵐ x ∂volume.restrict G.domain, ∃ t₀ : Cell, x ∈ G.cellSet t₀ := by
    rw [ae_restrict_iff' hPart.isOpen_domain.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hU_vol
    push Not at hx
    exact ⟨hx.1, fun hmem ↦ by obtain ⟨t₀, ht₀⟩ := mem_iUnion.1 hmem; exact hx.2 t₀ ht₀⟩
  have hae_le : ∀ᵐ x ∂volume.restrict G.domain, cellInterp x ^ 2 ≤ rhsFn x := by
    filter_upwards [ae_restrict_mem hPart.isOpen_domain.measurableSet, hae_bad, hae_cell] with
      x hxΩ hx_good ⟨t₀, ht₀⟩
    obtain ⟨Fcross, fBd, hFcross_int, hfBd_bd, hFcross_prism, hfBd_prism, hCard, hTel⟩ :=
      pointwise_ray_telescoping hd0 hPart hMesh hxΩ hx_good
    have hVal := hTel uCell uFace t₀ ht₀
    rw [← hInterp_mem ht₀] at hVal
    set S1 := ∑ g ∈ Fcross, ∑ t ∈ G.faceCells g, |uCell t - uFace g|
    set S2 := ∑ t ∈ G.faceCells fBd, |uCell t - uFace fBd|
    set S3 := |uFace fBd|
    have h3 : (S1 + S2 + S3) ^ 2 ≤ 3 * S1 ^ 2 + 3 * S2 ^ 2 + 3 * S3 ^ 2 := by
      nlinarith [sq_nonneg (S1 - S2), sq_nonneg (S2 - S3), sq_nonneg (S1 - S3)]
    have hS1_sq : S1 ^ 2 ≤
        Ccard * (R / G.meshSize) *
          ∑ g ∈ G.interiorFaces, (prism g).indicator (fun _ ↦ cInt g) x := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Fcross)
        (f := fun g ↦ ∑ t ∈ G.faceCells g, |uCell t - uFace g|)
      have hsum_F : ∑ g ∈ Fcross, (∑ t ∈ G.faceCells g, |uCell t - uFace g|) ^ 2 =
          ∑ g ∈ Fcross, (prism g).indicator (fun _ ↦ cInt g) x :=
        Finset.sum_congr rfl fun g hg ↦ by rw [indicator_of_mem (hFcross_prism g hg)]
      have hsum_sub : ∑ g ∈ Fcross, (prism g).indicator (fun _ ↦ cInt g) x ≤
          ∑ g ∈ G.interiorFaces, (prism g).indicator (fun _ ↦ cInt g) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hFcross_int
          fun _ _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
      calc S1 ^ 2 ≤ (Fcross.card : ℝ) * ∑ g ∈ Fcross, cInt g := hcs
        _ = (Fcross.card : ℝ) * ∑ g ∈ Fcross, (prism g).indicator (fun _ ↦ cInt g) x := by
            congr 1
        _ ≤ Ccard * (R / G.meshSize) *
              ∑ g ∈ G.interiorFaces, (prism g).indicator (fun _ ↦ cInt g) x :=
            mul_le_mul hCard hsum_sub
              (Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
              (by positivity)
    have hS2_sq : S2 ^ 2 ≤ ∑ f ∈ G.boundaryFaces, (prism f).indicator (fun _ ↦ cBd f) x := by
      rw [show S2 ^ 2 = (prism fBd).indicator (fun _ ↦ cBd fBd) x by
        rw [indicator_of_mem hfBd_prism]]
      exact Finset.single_le_sum (f := fun f ↦ (prism f).indicator (fun _ ↦ cBd f) x)
        (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hfBd_bd
    have hS3_sq : S3 ^ 2 ≤
        ∑ f ∈ G.boundaryFaces, (prism f).indicator (fun _ ↦ uFace f ^ 2) x := by
      rw [show S3 ^ 2 = (prism fBd).indicator (fun _ ↦ uFace fBd ^ 2) x by
        rw [indicator_of_mem hfBd_prism, sq_abs]]
      exact Finset.single_le_sum (f := fun f ↦ (prism f).indicator (fun _ ↦ uFace f ^ 2) x)
        (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hfBd_bd
    calc cellInterp x ^ 2 = |cellInterp x| ^ 2 := (sq_abs _).symm
      _ ≤ (S1 + S2 + S3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hVal 2
      _ ≤ 3 * S1 ^ 2 + 3 * S2 ^ 2 + 3 * S3 ^ 2 := h3
      _ ≤ rhsFn x := by dsimp [rhsFn]; nlinarith
  have hrhs_nonneg : ∀ x, 0 ≤ rhsFn x := fun x ↦ by
    dsimp [rhsFn]
    have h0 : ∀ (S : Finset Face) (w : Face → ℝ),
        0 ≤ ∑ f ∈ S, (prism f).indicator (fun _ ↦ (w f) ^ 2) x :=
      fun S w ↦ Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have hc1 : 0 ≤ 3 * Ccard * (R / G.meshSize) := by positivity
    nlinarith [h0 G.interiorFaces (fun g ↦ ∑ t ∈ G.faceCells g, |uCell t - uFace g|),
      h0 G.boundaryFaces (fun f ↦ ∑ t ∈ G.faceCells f, |uCell t - uFace f|),
      h0 G.boundaryFaces uFace]
  have hint_sum_bound : ∀ (S : Finset Face) (w : Face → ℝ),
      ∫ x, (∑ f ∈ S, (prism f).indicator (fun _ ↦ w f ^ 2) x) ≤
        R * ∑ f ∈ S, G.faceArea f * w f ^ 2 := fun S w ↦ by
    have hsum_eq : ∀ T : Finset Face,
        ∫ x, (∑ f ∈ T, (prism f).indicator (fun _ ↦ w f ^ 2) x) =
          ∑ f ∈ T, ∫ x, (prism f).indicator (fun _ ↦ w f ^ 2) x := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert f U hfU ihU =>
        have heq : ∀ x, (∑ f' ∈ insert f U, (prism f').indicator (fun _ ↦ w f' ^ 2) x) =
            (prism f).indicator (fun _ ↦ w f ^ 2) x +
              ∑ f' ∈ U, (prism f').indicator (fun _ ↦ w f' ^ 2) x := fun x ↦ by
          simp [Finset.sum_insert hfU]
        have hfInt : Integrable ((prism f).indicator (fun _ ↦ w f ^ 2)) volume :=
          (integrable_indicator_iff (hprism_meas f)).2
            (integrableOn_of_continuous_isBounded (hprism_meas f) (hprism_cpt f).isBounded
              (hprism_cpt f).measure_lt_top.ne (continuous_const (y := w f ^ 2)))
        have hUInt : Integrable (fun x ↦ ∑ f' ∈ U, (prism f').indicator (fun _ ↦ w f' ^ 2) x)
            volume := hInd_int U (fun g ↦ w g ^ 2)
        simp_rw [heq]
        rw [integral_add hfInt hUInt, ihU, Finset.sum_insert hfU]
    rw [hsum_eq S, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [integral_indicator (hprism_meas f), setIntegral_const, smul_eq_mul,
      mul_comm (volume.real _)]
    calc w f ^ 2 * volume.real (prism f)
        ≤ w f ^ 2 * (R * G.faceArea f) := mul_le_mul_of_nonneg_left (hprism_vol f) (sq_nonneg _)
      _ = R * (G.faceArea f * w f ^ 2) := by ring
  have hrhs_int_bound : ∫ x, rhsFn x ≤
      3 * Ccard * (R ^ 2 / G.meshSize) *
        (∑ g ∈ G.interiorFaces, G.faceArea g * cInt g) +
      3 * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * cBd f) +
      3 * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2) := by
    let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 3 * Ccard * (R / G.meshSize) *
      ∑ g ∈ G.interiorFaces, (prism g).indicator (fun _ ↦ cInt g) x
    let f2 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 3 *
      ∑ f ∈ G.boundaryFaces, (prism f).indicator (fun _ ↦ cBd f) x
    let f3 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 3 *
      ∑ f ∈ G.boundaryFaces, (prism f).indicator (fun _ ↦ uFace f ^ 2) x
    have hi1 : Integrable f1 volume := (hInd_int G.interiorFaces cInt).const_mul _
    have hi2 : Integrable f2 volume := (hInd_int G.boundaryFaces cBd).const_mul 3
    have hi3 : Integrable f3 volume := (hInd_int G.boundaryFaces (fun f ↦ uFace f ^ 2)).const_mul 3
    have hi12 : Integrable (fun x ↦ f1 x + f2 x) volume := hi1.add hi2
    have hrhs_eq : ∀ x, rhsFn x = (f1 x + f2 x) + f3 x := fun _ ↦ rfl
    simp_rw [hrhs_eq]
    rw [integral_add hi12 hi3, integral_add hi1 hi2]
    dsimp only [f1, f2, f3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have b1 := hint_sum_bound G.interiorFaces (fun g ↦ ∑ t ∈ G.faceCells g, |uCell t - uFace g|)
    have b2 := hint_sum_bound G.boundaryFaces (fun f ↦ ∑ t ∈ G.faceCells f, |uCell t - uFace f|)
    have b3 := hint_sum_bound G.boundaryFaces uFace
    have hmul1 : 3 * Ccard * (R / G.meshSize) *
        ∫ x, ∑ g ∈ G.interiorFaces, (prism g).indicator (fun _ ↦ cInt g) x ≤
        3 * Ccard * (R ^ 2 / G.meshSize) * ∑ g ∈ G.interiorFaces, G.faceArea g * cInt g := by
      have h1 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 3 * Ccard * (R / G.meshSize))
      exact h1.trans_eq (by ring)
    nlinarith
  have hFinal1 : (∑ t : Cell, G.cellVol t * uCell t ^ 2) ≤
      3 * Ccard * (R ^ 2 / G.meshSize) *
        (∑ g ∈ G.interiorFaces, G.faceArea g * cInt g) +
      3 * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * cBd f) +
      3 * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2) := by
    calc (∑ t : Cell, G.cellVol t * uCell t ^ 2)
        = ∫ x in G.domain, cellInterp x ^ 2 := hLHS_eq.symm
      _ ≤ ∫ x in G.domain, rhsFn x := integral_mono_ae hLHS_int hrhs_int.integrableOn hae_le
      _ ≤ ∫ x, rhsFn x := setIntegral_le_integral hrhs_int (Eventually.of_forall hrhs_nonneg)
      _ ≤ _ := hrhs_int_bound
  let Cfinal : ℝ := 9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2
  have hCfinal_eq : 3 * Ccard = Cfinal := by dsimp [Ccard, Cfinal]; ring
  have hCfinal_ge3 : 3 ≤ Cfinal := by linarith [hCcard_ge3, hCfinal_eq]
  have hTerm1 : 3 * Ccard * (R ^ 2 / G.meshSize) *
      (∑ g ∈ G.interiorFaces, G.faceArea g * cInt g) =
      Cfinal * R ^ 2 * ∑ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g * cInt g := by
    have hrw : ∀ g ∈ G.interiorFaces, G.faceArea g * cInt g =
        G.meshSize * ((G.meshSize)⁻¹ * G.faceArea g * cInt g) := fun g _ ↦ by
      field_simp [hh.ne']
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, hCfinal_eq]
    field_simp [hh.ne']
  have hTerm2 : 3 * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * cBd f) ≤
      Cfinal * R ^ 2 * ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f * cBd f := by
    have hrw : ∀ f ∈ G.boundaryFaces, G.faceArea f * cBd f =
        G.meshSize * ((G.meshSize)⁻¹ * G.faceArea f * cBd f) := fun f _ ↦ by
      field_simp [hh.ne']
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
    have hSumNonneg : 0 ≤ ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f * cBd f :=
      Finset.sum_nonneg fun f _ ↦
        mul_nonneg (mul_nonneg (inv_nonneg.2 hh.le) (G.faceArea_pos' f).le) (sq_nonneg _)
    have hCoef : 3 * R * G.meshSize ≤ Cfinal * R ^ 2 := by
      calc 3 * R * G.meshSize ≤ 3 * R * R := by nlinarith [hMesh.meshSize_le_diamDomain]
        _ = 3 * R ^ 2 := by ring
        _ ≤ Cfinal * R ^ 2 := mul_le_mul_of_nonneg_right hCfinal_ge3 (sq_nonneg R)
    calc 3 * R * (G.meshSize * ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f * cBd f)
        = (3 * R * G.meshSize) * ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f * cBd f :=
          by ring
      _ ≤ (Cfinal * R ^ 2) * ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f * cBd f :=
          mul_le_mul_of_nonneg_right hCoef hSumNonneg
  have hTerm3 : 3 * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2) ≤
      Cfinal * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2) := by
    have hSumNonneg : 0 ≤ ∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2 :=
      Finset.sum_nonneg fun f _ ↦ mul_nonneg (G.faceArea_pos' f).le (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfinal_ge3 hR.le) hSumNonneg
  have hComb :
      Cfinal * R ^ 2 * (∑ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g * cInt g) +
        Cfinal * R ^ 2 * (∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f * cBd f) +
        Cfinal * R * (∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2) =
      Cfinal * (R ^ 2 * ((∑ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g * cInt g) +
          ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f * cBd f) +
        R * ∑ f ∈ G.boundaryFaces, G.faceArea f * uFace f ^ 2) := by
    ring
  linarith [hFinal1, hTerm1, hTerm2, hTerm3, hComb]

/-- **HHO cell-mean discrete Poincaré bound**: combining `discretePoincare_piecewiseConst_le` with
interior and boundary cell-to-face jump bounds (`sum_interiorFace_jump_sq_le` and
`sum_boundaryFace_jump_sq_le`) bounds the $L^2(\Omega)$-norm of the cell means $\overline{v}_t$
by $|\underline{v}_h|_{1,h}^2$ and the boundary face-mean $L^2(\partial\Omega)$-norm. -/
theorem sum_cellVol_mul_cellMean_sq_le {d k : ℕ} (hd : 1 ≤ d) {Cell : Type u}
    {Face : Type v} [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    {G : PolytopalGeomMesh d Cell Face} (hPart : IsPolytopalGeomPartition G)
    {ρ cGeom cLoc : ℝ} (hMesh : IsQuasiUniformRegularMesh G ρ cGeom)
    (hTrace : HasLocalPolyPoincareTrace G cLoc) (v : HybridSpace Cell Face d k) :
    (∑ t : Cell, G.cellVol t * cellMean G t (v.1 t) ^ 2) ≤
      (54 * (2 : ℝ) ^ (d - 1) * ρ * max 1 cLoc / cGeom ^ 3) *
          G.diamDomain ^ 2 * discreteH1SeminormSq G v +
        (9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) *
          G.diamDomain * ∑ f ∈ G.boundaryFaces, G.faceArea f * faceMean G f (v.2 f) ^ 2 := by
  have hDP := discretePoincare_piecewiseConst_le hd hPart hMesh
    (fun t ↦ cellMean G t (v.1 t)) (fun f ↦ faceMean G f (v.2 f))
  have hInt := sum_interiorFace_jump_sq_le hMesh hTrace v
  have hBd := sum_boundaryFace_jump_sq_le hMesh hTrace v
  have hρ : 0 ≤ ρ := hMesh.rho_pos.le
  have hcGeom : 0 < cGeom := hMesh.cGeom_pos
  have hJump :
      (∑ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g *
          (∑ t ∈ G.faceCells g, |cellMean G t (v.1 t) - faceMean G g (v.2 g)|) ^ 2) +
        (∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f *
          (∑ t ∈ G.faceCells f, |cellMean G t (v.1 t) - faceMean G f (v.2 f)|) ^ 2) ≤
      6 * ρ * cGeom⁻¹ * max 1 cLoc * discreteH1SeminormSq G v := by
    have hrw : ∀ f : Face,
        (∑ t ∈ G.faceCells f, |cellMean G t (v.1 t) - faceMean G f (v.2 f)|) ^ 2 =
        (∑ t ∈ G.faceCells f, |faceMean G f (v.2 f) - cellMean G t (v.1 t)|) ^ 2 := fun f ↦ by
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ abs_sub_comm _ _
    simp_rw [hrw] at hInt ⊢
    linarith [hInt, hBd]
  have hC : 0 ≤ (9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) := by positivity
  have hR2 : 0 ≤ G.diamDomain ^ 2 := sq_nonneg _
  have h1 :
      (9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) *
        (G.diamDomain ^ 2 *
          ((∑ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g *
              (∑ t ∈ G.faceCells g, |cellMean G t (v.1 t) - faceMean G g (v.2 g)|) ^ 2) +
            ∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f *
              (∑ t ∈ G.faceCells f, |cellMean G t (v.1 t) - faceMean G f (v.2 f)|) ^ 2) +
          G.diamDomain * ∑ f ∈ G.boundaryFaces, G.faceArea f * faceMean G f (v.2 f) ^ 2) ≤
      (9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) *
        (G.diamDomain ^ 2 * (6 * ρ * cGeom⁻¹ * max 1 cLoc * discreteH1SeminormSq G v) +
          G.diamDomain * ∑ f ∈ G.boundaryFaces, G.faceArea f * faceMean G f (v.2 f) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hJump hR2) _) hC
  have hEq :
      (9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) *
        (G.diamDomain ^ 2 * (6 * ρ * cGeom⁻¹ * max 1 cLoc * discreteH1SeminormSq G v) +
          G.diamDomain * ∑ f ∈ G.boundaryFaces, G.faceArea f * faceMean G f (v.2 f) ^ 2) =
      (54 * (2 : ℝ) ^ (d - 1) * ρ * max 1 cLoc / cGeom ^ 3) *
          G.diamDomain ^ 2 * discreteH1SeminormSq G v +
        (9 * (2 : ℝ) ^ (d - 1) / cGeom ^ 2) *
          G.diamDomain * ∑ f ∈ G.boundaryFaces, G.faceArea f * faceMean G f (v.2 f) ^ 2 := by
    field_simp [hcGeom.ne']
    ring
  exact hDP.trans (h1.trans_eq hEq)

end DiscretePoincareMain

end PaperLib.NumericalAnalysis.HybridHighOrder
