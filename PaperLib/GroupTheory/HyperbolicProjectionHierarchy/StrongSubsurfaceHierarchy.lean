module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.VirtualFreeness
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.PunctureExtend
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SubsurfaceBlowup
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.VirtuallyFreeTree

/-!
# Strong Bestvina–Bromberg–Fujiwara Subsurface Blowups for All Finite-Type Mapping Class Groups

Building on `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.StrongBBF`,
`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.LowComplexity.VirtualFreeness`, and
`PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic`, this module develops the unified
strong modified-distance Bestvina–Bromberg–Fujiwara (`[BBF15]`) and Masur–Minsky–Bowditch
subsurface projection hierarchy over `Metric.bbfModDist` (`50 * θ ≤ K ≤ L`) across finitely
generated groups, non-peripheral curve graphs, and all finite-type orientable surface mapping
class groups:

1. **Non-peripheral curve graphs and closed handlebody boundarylessness (under standard Lean
   axioms)**:
   - `PaperLib.TopologicalSpace.IsNonperipheralSimpleClosedCurve`,
     `PaperLib.Homeomorph.isNonperipheralSimpleClosedCurve_image_iff`,
     `PaperLib.TopologicalSpace.IsNonperipheralCurveClass`,
     `PaperLib.TopologicalSpace.nonperipheralCurveGraph`, and
     `PaperLib.TopologicalSpace.nonperipheralCurveGraphCongrIso`.
   - Equivalence with `TopologicalSpace.curveGraph` on compact boundaryless spaces
     (`PaperLib.TopologicalSpace.isNonperipheralSimpleClosedCurve_iff_of_compact_boundaryless`,
     `PaperLib.TopologicalSpace.nonperipheralCurveGraphIsoCurveGraph`), compactness and empty
     intrinsic $2$-manifold boundary of every standard closed handlebody frontier
     (`PaperLib.TopologicalSpace.compactSpace_frontier_handlebody`,
     `PaperLib.TopologicalSpace.manifoldBoundary2_frontier_handlebody`), and the closed-surface
     isomorphism
     `PaperLib.TopologicalSpace.nonempty_nonperipheralCurveGraphIsoCurveGraph_of_closed`.
2. **Unified `[BBF15]`–Masur–Minsky–Bowditch strong subsurface blowup `megatheorem`**:
   - `PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`: for every
     connected orientable surface `X : Type u` of type `(g, b, n)` with either
     `2 ≤ TopologicalSpace.surfaceComplexity g b n` or `0 < b`, there exist a finite generating
     set `S` of `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` and a
     strong BBF subsurface blowup whose finite model family of countable tight-geodesic subsurface
     curve graphs includes a model isomorphic to
     `PaperLib.TopologicalSpace.nonperipheralCurveGraph X` whenever
     `2 ≤ TopologicalSpace.surfaceComplexity g b n`.
   - Direct `@[megatheorem_corollary]` deductions:
     `PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_nonperipheralCurveGraph` (tight-geodesic
     subsurface curve graph for all `(g, b, n)` with `ξ(g, b, n) ≥ 2`) and
     `Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`.
3. **Invariance, simultaneous metric-tree products, tree-embedding blowups, and all-type
   corollaries**:
   - Simultaneous rank-`ℓ` `(L', C')` metric-tree-product embeddings across all model curve graphs
     and piece spaces (`Group.exists_simultaneous_treeProduct_of_strongBBFSubsurfaceBlowup`,
     `Group.AdmitsStrongBBFSubsurfaceBlowup.exists_simultaneous_treeProduct`), generator-change and
     `MulEquiv` invariance (`Group.admitsStrongBBFSubsurfaceBlowup_congr`,
     `MulEquiv.admitsStrongBBFSubsurfaceBlowup_image_iff`), and tree-QI blowups for virtually free
     groups, finite groups, the annular Dehn-twist subgroup, and low-complexity boundaryless
     surfaces (`Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_lowComplexity`).
   - Unified `@[megatheorem_corollary]` consequences unconditionally valid for **every** finite-type
     connected orientable surface `(g, b, n : ℕ)`:
     `Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup`,
     `Group.fg_relMappingClassGroup`,
     `Group.exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup`,
     `Group.admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup_of_finite_gen`, and
     `Group.exists_simultaneous_strongTreeProduct_relMappingClassGroup`.
4. **Base-case witnesses and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   - `PaperLib.TopologicalSpace.isNonperipheralSimpleClosedCurve_torusMeridianCurve`,
     `PaperLib.TopologicalSpace.not_isNonperipheralSimpleClosedCurve_of_subset_manifoldBoundary2`,
     `PaperLib.TopologicalSpace.not_isNonperipheralSimpleClosedCurve_unitCircle_compl_zero`,
     `Group.not_isStrongBBFSubsurfaceBlowup_pempty_multiplicative_int`, and
     `TopologicalSpace.not_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup_nat`.

## Main declarations

- `PaperLib.TopologicalSpace.IsNonperipheralSimpleClosedCurve`,
  `PaperLib.Homeomorph.isNonperipheralSimpleClosedCurve_image_iff`,
  `PaperLib.TopologicalSpace.IsNonperipheralCurveClass`,
  `PaperLib.TopologicalSpace.nonperipheralCurveGraph`,
  `PaperLib.TopologicalSpace.nonperipheralCurveGraphCongrIso`,
  `PaperLib.TopologicalSpace.isNonperipheralSimpleClosedCurve_iff_of_compact_boundaryless`,
  `PaperLib.TopologicalSpace.nonperipheralCurveGraphIsoCurveGraph`,
  `PaperLib.TopologicalSpace.compactSpace_frontier_handlebody`,
  `PaperLib.TopologicalSpace.manifoldBoundary2_frontier_handlebody`,
  `PaperLib.TopologicalSpace.nonempty_nonperipheralCurveGraphIsoCurveGraph_of_closed`
- `PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary` (`megatheorem`),
  `PaperLib.TopologicalSpace.isSubsurfaceCurveGraph_nonperipheralCurveGraph`
- `Group.exists_simultaneous_treeProduct_of_strongBBFSubsurfaceBlowup`,
  `Group.AdmitsStrongBBFSubsurfaceBlowup.exists_simultaneous_treeProduct`,
  `Group.admitsStrongBBFSubsurfaceBlowup_congr`,
  `MulEquiv.admitsStrongBBFSubsurfaceBlowup_image_iff`,
  `Group.admitsStrongBBFSubsurfaceBlowup_of_isTree_qi`,
  `Group.IsVirtuallyFree.admitsStrongBBFSubsurfaceBlowup`,
  `Group.admitsStrongBBFSubsurfaceBlowup_of_finite`,
  `Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_lowComplexity`
- `Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`,
  `Group.fg_and_exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup`,
  `Group.fg_relMappingClassGroup`,
  `Group.exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup`,
  `Group.admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup_of_finite_gen`,
  `Group.exists_simultaneous_strongTreeProduct_relMappingClassGroup`
- `TopologicalSpace.admitsStrongBBFSubsurfaceBlowup_annulusTwistRange`,
  `Group.not_isStrongBBFSubsurfaceBlowup_pempty_multiplicative_int`,
  `TopologicalSpace.not_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup_nat`,
  `PaperLib.TopologicalSpace.isNonperipheralSimpleClosedCurve_torusMeridianCurve`,
  `PaperLib.TopologicalSpace.not_isNonperipheralSimpleClosedCurve_of_subset_manifoldBoundary2`,
  `PaperLib.TopologicalSpace.not_isNonperipheralSimpleClosedCurve_unitCircle_compl_zero`

## References

- M. Bestvina, K. Bromberg, and K. Fujiwara, *Constructing group actions on quasi-trees and
  applications to mapping class groups*, *Publ. Math. Inst. Hautes Études Sci.* **122** (2015),
  1–64, Theorem B, Section 4, Theorem H, doi:10.1007/s10240-014-0067-4.
- H. A. Masur and Y. N. Minsky, *Geometry of the complex of curves. I. Hyperbolicity*,
  *Invent. Math.* **138**(1) (1999), 103–149, Theorem 1.1, doi:10.1007/s002220050343.
- H. A. Masur and Y. N. Minsky, *Geometry of the complex of curves. II. Hierarchical structure*,
  *Geom. Funct. Anal.* **10**(4) (2000), 902–974, Section 4 and Theorem 6.12,
  doi:10.1007/PL00001643.
- B. H. Bowditch, *Tight geodesics in the curve complex*, *Invent. Math.* **171**(2) (2008),
  281–300, Theorem 1.2, doi:10.1007/s00222-007-0081-y.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Math. Ser. 49,
  Princeton Univ. Press, 2012, Theorem 4.1, doi:10.1515/9781400839049, ISBN 978-0-691-14794-9.
-/

public section

namespace PaperLib

/-! ### 0. Non-Peripheral Curve Graphs, Closed Handlebody Boundarylessness, and Unified Pillar -/

section NonperipheralCurves
open _root_.TopologicalSpace Set Filter Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace TopologicalSpace

/-- A subset `C ⊆ X` is a *non-peripheral simple closed curve* if it is an essential simple closed
curve disjoint from `manifoldBoundary2 X`, not freely homotopic in `X` into `manifoldBoundary2 X`,
and not freely homotopic outside every compact subset of `X`. -/
def IsNonperipheralSimpleClosedCurve (C : Set X) : Prop :=
  IsEssentialSimpleClosedCurve C ∧
    Disjoint C (manifoldBoundary2 X) ∧
    (¬ ∃ f : C(C, X), (∀ x, f x ∈ manifoldBoundary2 X) ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Homotopic f) ∧
    (¬ ∀ K : Set X, IsCompact K → ∃ f : C(C, X), (∀ x, f x ∉ K) ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Homotopic f)

private lemma homotopic_val_image_iff (e : X ≃ₜ Y) {C : Set X} {g : C((e '' C : Set Y), Y)} :
    (⟨Subtype.val, continuous_subtype_val⟩ : C((e '' C : Set Y), Y)).Homotopic g ↔
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)).Homotopic
        ((e.symm : C(Y, X)).comp (g.comp (e.image C : C(C, (e '' C : Set Y))))) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨⟨fun p ↦ e.symm (H (p.1, e.image C p.2)), by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
    · change e.symm (H (0, e.image C x)) = x.1
      rw [H.apply_zero]; exact e.symm_apply_apply x.1
    · change e.symm (H (1, e.image C x)) = e.symm (g (e.image C x))
      rw [H.apply_one]
  · rintro ⟨H⟩
    refine ⟨⟨⟨fun p ↦ e (H (p.1, (e.image C).symm p.2)), by fun_prop⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩
    · change e (H (0, (e.image C).symm y)) = y.1
      rw [H.apply_zero]; exact e.apply_symm_apply y.1
    · change e (H (1, (e.image C).symm y)) = g y
      rw [H.apply_one]
      change e (e.symm (g ((e.image C) ((e.image C).symm y)))) = g y
      rw [e.apply_symm_apply, (e.image C).apply_symm_apply]

/-- Images of non-peripheral simple closed curves under homeomorphisms are non-peripheral. -/
theorem IsNonperipheralSimpleClosedCurve.image (e : X ≃ₜ Y) {C : Set X}
    (hC : IsNonperipheralSimpleClosedCurve C) : IsNonperipheralSimpleClosedCurve (e '' C) := by
  rcases hC with ⟨hess, hdisj, hnotbdy, hnotend⟩
  refine ⟨hess.image e, ?_, ?_, ?_⟩
  · rw [← e.image_manifoldBoundary2]
    exact Set.disjoint_image_of_injective e.injective hdisj
  · rintro ⟨g, hgbdy, hhom⟩
    refine hnotbdy ⟨(e.symm : C(Y, X)).comp (g.comp (e.image C : C(C, (e '' C : Set Y)))),
      fun x ↦ ?_, (homotopic_val_image_iff e).mp hhom⟩
    exact (e.symm.mem_manifoldBoundary2_iff _).mpr (hgbdy (e.image C x))
  · intro hend
    refine hnotend fun K hK ↦ ?_
    obtain ⟨g, hgnot, hhom⟩ := hend (e '' K) (hK.image e.continuous)
    refine ⟨(e.symm : C(Y, X)).comp (g.comp (e.image C : C(C, (e '' C : Set Y)))),
      fun x hx ↦ hgnot (e.image C x) ?_, (homotopic_val_image_iff e).mp hhom⟩
    exact ⟨e.symm (g (e.image C x)), hx, e.apply_symm_apply _⟩

end TopologicalSpace

namespace Homeomorph

/-- Homeomorphism invariance of `IsNonperipheralSimpleClosedCurve`. -/
@[simp] theorem isNonperipheralSimpleClosedCurve_image_iff (e : X ≃ₜ Y) {C : Set X} :
    PaperLib.TopologicalSpace.IsNonperipheralSimpleClosedCurve (e '' C) ↔
      PaperLib.TopologicalSpace.IsNonperipheralSimpleClosedCurve C :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image e.symm, fun h ↦ h.image e⟩

end Homeomorph

namespace TopologicalSpace

/-- An essential curve class is *non-peripheral* if it admits a non-peripheral simple closed curve
representative (equivalently, every representative is non-peripheral). -/
def IsNonperipheralCurveClass (α : EssentialCurveClass X) : Prop :=
  ∃ (C : Set X) (hC : IsEssentialSimpleClosedCurve C),
    EssentialCurveClass.mk C hC = α ∧ IsNonperipheralSimpleClosedCurve C

/-- Representative characterization of `IsNonperipheralCurveClass`. -/
theorem isNonperipheralCurveClass_mk_iff {C : Set X} (hC : IsEssentialSimpleClosedCurve C) :
    IsNonperipheralCurveClass (EssentialCurveClass.mk C hC) ↔
      IsNonperipheralSimpleClosedCurve C := by
  constructor
  · rintro ⟨C', hC', heq, hnp⟩
    obtain ⟨Φ, hΦ⟩ := EssentialCurveClass.mk_eq_mk_iff.mp heq
    exact hΦ ▸ hnp.image Φ.finalHomeomorph
  · intro hnp
    exact ⟨C, hC, rfl, hnp⟩

/-- Homeomorphism invariance of `IsNonperipheralCurveClass`. -/
@[simp] theorem isNonperipheralCurveClass_congr_iff (e : X ≃ₜ Y) (α : EssentialCurveClass X) :
    IsNonperipheralCurveClass (EssentialCurveClass.congr e α) ↔
      IsNonperipheralCurveClass α := by
  obtain ⟨C, hC, rfl⟩ := EssentialCurveClass.mk_surjective α
  rw [EssentialCurveClass.congr_mk, isNonperipheralCurveClass_mk_iff,
    isNonperipheralCurveClass_mk_iff,
    PaperLib.Homeomorph.isNonperipheralSimpleClosedCurve_image_iff]

end TopologicalSpace

end NonperipheralCurves

namespace TopologicalSpace

/-- The *non-peripheral curve graph* $\mathcal{C}_{\mathrm{np}}(X)$ is the induced subgraph of
`TopologicalSpace.curveGraph X` on non-peripheral essential curve classes. -/
noncomputable def nonperipheralCurveGraph (X : Type*) [TopologicalSpace X] :
    SimpleGraph {α : _root_.TopologicalSpace.EssentialCurveClass X //
      IsNonperipheralCurveClass α} :=
  (_root_.TopologicalSpace.curveGraph X).induce {α | IsNonperipheralCurveClass α}

section NonperipheralCurveGraph
open _root_.TopologicalSpace Set Filter Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Graph isomorphism `nonperipheralCurveGraph X ≃g nonperipheralCurveGraph Y` induced by a
homeomorphism `e : X ≃ₜ Y`. -/
noncomputable def nonperipheralCurveGraphCongrIso (e : X ≃ₜ Y) :
    nonperipheralCurveGraph X ≃g nonperipheralCurveGraph Y where
  toEquiv :=
    { toFun := fun α ↦ ⟨EssentialCurveClass.congr e α.1,
        (isNonperipheralCurveClass_congr_iff e α.1).mpr α.2⟩
      invFun := fun β ↦ ⟨EssentialCurveClass.congr e.symm β.1,
        (isNonperipheralCurveClass_congr_iff e.symm β.1).mpr β.2⟩
      left_inv := fun α ↦ Subtype.ext (by
        dsimp only; rw [← EssentialCurveClass.congr_symm, Equiv.symm_apply_apply])
      right_inv := fun β ↦ Subtype.ext (by
        dsimp only; rw [← EssentialCurveClass.congr_symm, Equiv.apply_symm_apply]) }
  map_rel_iff' := by
    intro α β
    exact (curveGraphCongrIso e).map_rel_iff

/-- On any compact boundaryless space, every essential simple closed curve is non-peripheral. -/
theorem isNonperipheralSimpleClosedCurve_iff_of_compact_boundaryless
    [CompactSpace X] (hbdy : manifoldBoundary2 X = ∅) {C : Set X} :
    IsNonperipheralSimpleClosedCurve C ↔ IsEssentialSimpleClosedCurve C := by
  refine ⟨fun h ↦ h.1, fun hC ↦ ⟨hC, by simp [hbdy], ?_, ?_⟩⟩
  · rintro ⟨f, hfbdy, -⟩
    obtain ⟨x, hx⟩ := hC.1.nonempty
    have hmem := hfbdy ⟨x, hx⟩
    simp [hbdy] at hmem
  · intro hend
    obtain ⟨f, hfnot, -⟩ := hend Set.univ isCompact_univ
    obtain ⟨x, hx⟩ := hC.1.nonempty
    exact hfnot ⟨x, hx⟩ (Set.mem_univ _)

/-- Canonical graph isomorphism `nonperipheralCurveGraph X ≃g curveGraph X` on any compact
boundaryless space. -/
noncomputable def nonperipheralCurveGraphIsoCurveGraph
    [CompactSpace X] (hbdy : manifoldBoundary2 X = ∅) :
    nonperipheralCurveGraph X ≃g curveGraph X where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun α ↦ ⟨α, by
        induction α using Quotient.ind with
        | _ c =>
          exact (isNonperipheralCurveClass_mk_iff c.2).mpr
            ((isNonperipheralSimpleClosedCurve_iff_of_compact_boundaryless hbdy).mpr c.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {_ _} ↦ Iff.rfl

end NonperipheralCurveGraph

end TopologicalSpace

namespace TopologicalSpace

section ClosedHandlebodyBoundaryless
open _root_.TopologicalSpace Set Metric Filter Topology

private def holeCenter (g : ℕ) (k : Fin g) : ℂ := ((2 * (k : ℝ) + 1 - g : ℝ) : ℂ)

private lemma holeCenter_dist_ge_two (g : ℕ) {j k : Fin g} (hjk : j ≠ k) :
    (2 : ℝ) ≤ ‖holeCenter g j - holeCenter g k‖ := by
  rw [holeCenter, holeCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
  have hsub : (2 * (j : ℝ) + 1 - g) - (2 * (k : ℝ) + 1 - g) = 2 * ((j : ℝ) - (k : ℝ)) := by ring
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

private lemma holeCenter_norm_le (g : ℕ) (k : Fin g) :
    ‖holeCenter g k‖ ≤ (g : ℝ) - 1 := by
  rw [holeCenter, Complex.norm_real, Real.norm_eq_abs]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk1 : (k : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast k.2
  rw [abs_le]; constructor <;> linarith

private lemma mem_interior_planarSurface_iff (g : ℕ) {z : ℂ} :
    z ∈ interior (TauCeti.planarSurface g) ↔
      ‖z‖ < (g : ℝ) + 1 ∧ ∀ k : Fin g, (2 : ℝ)⁻¹ < ‖z - holeCenter g k‖ := by
  let U : Set ℂ := ball (0 : ℂ) ((g : ℝ) + 1) ∩ ⋂ k : Fin g, (closedBall (holeCenter g k) 2⁻¹)ᶜ
  have hU_open : IsOpen U :=
    isOpen_ball.inter (isOpen_iInter_of_finite fun _ ↦ isClosed_closedBall.isOpen_compl)
  have hU_sub : U ⊆ TauCeti.planarSurface g := by
    intro w hw
    rw [TauCeti.mem_planarSurface]
    refine ⟨le_of_lt (by simpa [mem_ball, dist_eq_norm] using hw.1), fun k ↦ ?_⟩
    have hk := mem_iInter.mp hw.2 k
    simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hk
    exact le_of_lt hk
  have hU_mem : ∀ w, w ∈ U ↔
      ‖w‖ < (g : ℝ) + 1 ∧ ∀ k : Fin g, (2 : ℝ)⁻¹ < ‖w - holeCenter g k‖ := by
    intro w; simp [U, mem_closedBall, dist_eq_norm, holeCenter]
  rw [← hU_mem]
  constructor
  · intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hsub_ps : ball z ε ⊆ TauCeti.planarSurface g := hball.trans interior_subset
    rw [hU_mem]
    refine ⟨?_, fun k ↦ ?_⟩
    · by_contra hle; push Not at hle
      have hz_mem := (TauCeti.mem_planarSurface.mp (interior_subset hz)).1
      have hnorm : ‖z‖ = (g : ℝ) + 1 := le_antisymm hz_mem hle
      have hpos : (0 : ℝ) < ‖z‖ := by rw [hnorm]; positivity
      let w : ℂ := ((1 + ε / (2 * ‖z‖) : ℝ) : ℂ) * z
      have hdist : dist w z < ε := by
        rw [dist_eq_norm]
        have hwsub : w - z = ((ε / (2 * ‖z‖) : ℝ) : ℂ) * z := by dsimp [w]; push_cast; ring
        rw [hwsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : ε / (2 * ‖z‖) * ‖z‖ = ε / 2 := by field_simp [hpos.ne']
        linarith
      have hw_norm := (TauCeti.mem_planarSurface.mp (hsub_ps (mem_ball.mpr hdist))).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hw_norm
      have h1 : (1 + ε / (2 * ‖z‖)) * ‖z‖ = ‖z‖ + ε / 2 := by field_simp [hpos.ne']
      linarith
    · by_contra hle; push Not at hle
      have hz_mem : (2 : ℝ)⁻¹ ≤ ‖z - holeCenter g k‖ :=
        (TauCeti.mem_planarSurface.mp (interior_subset hz)).2 k
      have hnorm : ‖z - holeCenter g k‖ = (2 : ℝ)⁻¹ := le_antisymm hle hz_mem
      have hpos : (0 : ℝ) < ‖z - holeCenter g k‖ := by rw [hnorm]; norm_num
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
      let w : ℂ :=
        holeCenter g k + ((1 - δ / ‖z - holeCenter g k‖ : ℝ) : ℂ) * (z - holeCenter g k)
      have hdist : dist w z < ε := by
        rw [dist_eq_norm]
        have hwsub : w - z = -(((δ / ‖z - holeCenter g k‖ : ℝ) : ℂ) * (z - holeCenter g k)) := by
          dsimp [w]; push_cast; ring
        rw [hwsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : δ / ‖z - holeCenter g k‖ * ‖z - holeCenter g k‖ = δ := by field_simp [hpos.ne']
        linarith
      have hw_norm : (2 : ℝ)⁻¹ ≤ ‖w - holeCenter g k‖ :=
        (TauCeti.mem_planarSurface.mp (hsub_ps (mem_ball.mpr hdist))).2 k
      have hwsub2 : w - holeCenter g k =
          ((1 - δ / ‖z - holeCenter g k‖ : ℝ) : ℂ) * (z - holeCenter g k) := by dsimp [w]; ring
      have hnonneg : 0 ≤ 1 - δ / ‖z - holeCenter g k‖ := by
        rw [hnorm]; linarith [show δ / (2 : ℝ)⁻¹ = 2 * δ by ring]
      rw [hwsub2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hw_norm
      have : (1 - δ / ‖z - holeCenter g k‖) * ‖z - holeCenter g k‖ = ‖z - holeCenter g k‖ - δ := by
        field_simp [hpos.ne']
      linarith
  · exact fun hz ↦ interior_maximal hU_sub hU_open hz

private lemma mem_frontier_handlebody_iff (g : ℕ) {p : ℂ × ℝ} :
    p ∈ frontier (TauCeti.handlebody g) ↔
      (p.1 ∈ TauCeti.planarSurface g ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      (‖p.1‖ = (g : ℝ) + 1 ∨ (∃ k : Fin g, ‖p.1 - holeCenter g k‖ = (2 : ℝ)⁻¹) ∨
        p.2 = -1 ∨ p.2 = 1) := by
  have hHb : TauCeti.handlebody g = TauCeti.planarSurface g ×ˢ Icc (-1) 1 :=
    Set.ext fun _ ↦ TauCeti.mem_handlebody.trans mem_prod.symm
  rw [frontier, (TauCeti.isClosed_handlebody g).closure_eq, hHb, interior_prod_eq,
    interior_Icc]
  simp only [Set.mem_sdiff, mem_prod, mem_Icc, mem_Ioo, mem_interior_planarSurface_iff]
  constructor
  · rintro ⟨⟨hp1, hp2⟩, hnot⟩
    refine ⟨⟨hp1, hp2⟩, ?_⟩
    by_contra hnone; push Not at hnone
    rcases hnone with ⟨h1, h2, h3, h4⟩
    have hps := TauCeti.mem_planarSurface.mp hp1
    refine hnot ⟨⟨lt_of_le_of_ne hps.1 h1, fun k ↦ lt_of_le_of_ne (hps.2 k) (Ne.symm (h2 k))⟩,
      ⟨lt_of_le_of_ne hp2.1 (Ne.symm h3), lt_of_le_of_ne hp2.2 h4⟩⟩
  · rintro ⟨⟨hp1, hp2⟩, hbd⟩
    refine ⟨⟨hp1, hp2⟩, ?_⟩
    rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases hbd with h | ⟨k, hk⟩ | h | h
    · linarith
    · linarith [h2 k]
    · linarith
    · linarith

private noncomputable def collarFwd (u t : ℝ) : ℝ :=
  if t ≥ 0 then t + u else t - u

private def collarInv (s : ℝ) : ℝ × ℝ :=
  (max 0 (|s| - 1), max (-1) (min 1 s))

private lemma continuous_collarInv : Continuous collarInv := by
  unfold collarInv; fun_prop

private lemma collarInv_mem {s ε : ℝ} (hε : 0 < ε) (hs : |s| < 1 + ε) :
    0 ≤ (collarInv s).1 ∧ (collarInv s).1 < ε ∧
      -1 ≤ (collarInv s).2 ∧ (collarInv s).2 ≤ 1 ∧
      ((collarInv s).1 = 0 ∨ (collarInv s).2 = -1 ∨ (collarInv s).2 = 1) := by
  dsimp [collarInv]
  refine ⟨le_max_left _ _, max_lt hε (by linarith), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _), ?_⟩
  by_cases h : |s| ≤ 1
  · left; exact max_eq_left (by linarith)
  · push Not at h
    rcases le_or_gt 0 s with hs0 | hs0
    · right; right
      rw [abs_of_nonneg hs0] at h
      rw [min_eq_left (le_of_lt h), max_eq_right (by norm_num)]
    · right; left
      rw [abs_of_neg hs0] at h
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma collarInv_left_inv {u t : ℝ} (hu : 0 ≤ u) (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hbd : u = 0 ∨ t = -1 ∨ t = 1) :
    collarInv (collarFwd u t) = (u, t) := by
  rcases hbd with rfl | rfl | rfl
  · simp only [collarFwd, add_zero, sub_zero, ite_self, collarInv]
    apply Prod.ext <;> dsimp only
    · exact max_eq_left (by linarith [abs_le.mpr ⟨ht1, ht2⟩])
    · rw [min_eq_right ht2, max_eq_right ht1]
  · have hneg : ¬ ((-1 : ℝ) ≥ 0) := by norm_num
    simp only [collarFwd, hneg, ↓reduceIte, collarInv]
    apply Prod.ext <;> dsimp only
    · rw [abs_of_neg (by linarith : -1 - u < 0), max_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · have hpos : (1 : ℝ) ≥ 0 := by norm_num
    simp only [collarFwd, hpos, ↓reduceIte, collarInv]
    apply Prod.ext <;> dsimp only
    · rw [abs_of_pos (by linarith : 0 < 1 + u), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma collarFwd_right_inv {s : ℝ} :
    collarFwd (collarInv s).1 (collarInv s).2 = s := by
  dsimp [collarFwd, collarInv]
  by_cases h : |s| ≤ 1
  · have hs1 : -1 ≤ s ∧ s ≤ 1 := abs_le.mp h
    rw [show max (0 : ℝ) (|s| - 1) = 0 from max_eq_left (by linarith),
      min_eq_right hs1.2, max_eq_right hs1.1]
    split_ifs <;> linarith
  · push Not at h
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at h ⊢
      rw [show max (0 : ℝ) (s - 1) = s - 1 from max_eq_right (by linarith),
        min_eq_left (le_of_lt h), max_eq_right (by norm_num)]
      have h1 : (1 : ℝ) ≥ 0 := by norm_num
      simp only [h1, ↓reduceIte]; ring
    · rw [abs_of_neg hs0] at h ⊢
      rw [show max (0 : ℝ) (-s - 1) = -s - 1 from max_eq_right (by linarith),
        min_eq_right (by linarith), max_eq_left (by linarith)]
      have h1 : ¬ ((-1 : ℝ) ≥ 0) := by norm_num
      simp only [h1, ↓reduceIte]; ring

private lemma collarFwd_abs_lt {u t ε : ℝ} (hu : 0 ≤ u) (huε : u < ε)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (hbd : u = 0 ∨ t = -1 ∨ t = 1) :
    |collarFwd u t| < 1 + ε := by
  rcases hbd with rfl | rfl | rfl
  · simp only [collarFwd, add_zero, sub_zero, ite_self]
    exact lt_of_le_of_lt (abs_le.mpr ⟨ht1, ht2⟩) (by linarith)
  · have hneg : ¬ ((-1 : ℝ) ≥ 0) := by norm_num
    simp only [collarFwd, hneg, ↓reduceIte]
    rw [abs_of_neg (by linarith)]; linarith
  · have hpos : (1 : ℝ) ≥ 0 := by norm_num
    simp only [collarFwd, hpos, ↓reduceIte]
    rw [abs_of_pos (by linarith)]; linarith

private lemma continuousOn_collarFwd :
    ContinuousOn (fun p : ℝ × ℝ ↦ collarFwd p.1 p.2)
      {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = -1 ∨ p.2 = 1} := by
  intro p hp
  have hfun : ∀ q ∈ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = -1 ∨ q.2 = 1},
      collarFwd q.1 q.2 = q.2 + max (-1) (min 1 (2 * q.2)) * q.1 := by
    rintro ⟨u, t⟩ (rfl | rfl | rfl)
    · simp [collarFwd]
    · have hneg : ¬ ((-1 : ℝ) ≥ 0) := by norm_num
      simp only [collarFwd, hneg, ↓reduceIte]
      have hm : max (-1 : ℝ) (min 1 (2 * -1)) = -1 := by norm_num
      rw [hm]; ring
    · simp [collarFwd]
  have hcont : Continuous (fun q : ℝ × ℝ ↦ q.2 + max (-1) (min 1 (2 * q.2)) * q.1) := by fun_prop
  exact (hcont.continuousAt.continuousWithinAt).congr (fun q hq ↦ hfun q hq) (hfun p hp)

private lemma exists_collar_planeChart (g : ℕ) (c : ℂ) (R sg ε : ℝ)
    (hsg : sg = 1 ∨ sg = -1) (hε : 0 < ε) (hR : ε < R)
    (x : frontier (TauCeti.handlebody g))
    (hx_rad : 0 ≤ sg * (‖x.1.1 - c‖ - R) ∧ sg * (‖x.1.1 - c‖ - R) < ε)
    (hrad_nonneg : ∀ z ∈ TauCeti.planarSurface g, 0 ≤ sg * (‖z - c‖ - R))
    (hmem_band : ∀ z : ℂ, 0 ≤ sg * (‖z - c‖ - R) → sg * (‖z - c‖ - R) < ε →
      z ∈ TauCeti.planarSurface g ∧
      (sg * (‖z - c‖ - R) = 0 ↔
        ‖z‖ = (g : ℝ) + 1 ∨ ∃ k : Fin g, ‖z - holeCenter g k‖ = (2 : ℝ)⁻¹)) :
    ∃ ψ : OpenPartialHomeomorph (frontier (TauCeti.handlebody g)) (ℝ × ℝ), x ∈ ψ.source := by
  have hx_ne : x.1.1 - c ≠ 0 := by
    intro h0
    have : ‖x.1.1 - c‖ = 0 := by rw [h0, norm_zero]
    rcases hsg with rfl | rfl <;> linarith
  let u₀ : ℂ := (x.1.1 - c) / (‖x.1.1 - c‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hx_ne)]
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  let U : Set (frontier (TauCeti.handlebody g)) :=
    {q | 0 < ((q.1.1 - c) * u₀⁻¹).re} ∩ {q | sg * (‖q.1.1 - c‖ - R) < ε}
  let V : Set (ℝ × ℝ) := Ioo (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Ioo (-(1 + ε)) (1 + ε)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun q : frontier (TauCeti.handlebody g) ↦
      ((q.1.1 - c) * u₀⁻¹).re)).inter
    (isOpen_lt (by fun_prop : Continuous fun q : frontier (TauCeti.handlebody g) ↦
      sg * (‖q.1.1 - c‖ - R)) continuous_const)
  have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  let fwd : frontier (TauCeti.handlebody g) → ℝ × ℝ := fun q ↦
    (((q.1.1 - c) * u₀⁻¹).arg, collarFwd (sg * (‖q.1.1 - c‖ - R)) q.1.2)
  have hinv_mem : ∀ p ∈ V,
      (c + (((R + sg * (collarInv p.2).1 : ℝ) : ℂ) * (u₀ * Complex.exp ((p.1 : ℂ) * Complex.I))),
        (collarInv p.2).2) ∈ frontier (TauCeti.handlebody g) := by
    rintro ⟨θ, s⟩ ⟨_, hs⟩
    have hs_abs : |s| < 1 + ε := abs_lt.mpr hs
    obtain ⟨hu0, huε, ht1, ht2, hbd⟩ := collarInv_mem hε hs_abs
    set u := (collarInv s).1
    set t := (collarInv s).2
    set z : ℂ := c + (((R + sg * u : ℝ) : ℂ) * (u₀ * Complex.exp ((θ : ℂ) * Complex.I)))
    have hRpos : 0 < R + sg * u := by rcases hsg with rfl | rfl <;> linarith
    have hnorm_z : ‖z - c‖ = R + sg * u := by
      have hzsub : z - c =
          (((R + sg * u : ℝ) : ℂ) * (u₀ * Complex.exp ((θ : ℂ) * Complex.I))) := by
        dsimp [z]; ring
      rw [hzsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
        hu₀_norm, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    have hrad_eq : sg * (‖z - c‖ - R) = u := by
      rw [hnorm_z]; rcases hsg with rfl | rfl <;> ring
    obtain ⟨hz_ps, hrad_iff⟩ := hmem_band z (hrad_eq.symm ▸ hu0) (hrad_eq.symm ▸ huε)
    rw [mem_frontier_handlebody_iff]
    refine ⟨⟨hz_ps, ht1, ht2⟩, ?_⟩
    rcases hbd with hu_eq | ht_eq | ht_eq
    · rcases hrad_iff.mp (hrad_eq.trans hu_eq) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ht_eq))
    · exact Or.inr (Or.inr (Or.inr ht_eq))
  let inv : ℝ × ℝ → frontier (TauCeti.handlebody g) := fun p ↦
    @dite _ (p ∈ V) (Classical.propDecidable _)
      (fun h ↦ ⟨(c + (((R + sg * (collarInv p.2).1 : ℝ) : ℂ) *
        (u₀ * Complex.exp ((p.1 : ℂ) * Complex.I))), (collarInv p.2).2), hinv_mem p h⟩)
      (fun _ ↦ x)
  have hinv_eq : ∀ p (hp : p ∈ V), (inv p).1 =
      (c + (((R + sg * (collarInv p.2).1 : ℝ) : ℂ) * (u₀ * Complex.exp ((p.1 : ℂ) * Complex.I))),
        (collarInv p.2).2) := fun p hp ↦ by
    dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true hp)]
  have hU_band : ∀ q ∈ U, 0 ≤ sg * (‖q.1.1 - c‖ - R) ∧
      (sg * (‖q.1.1 - c‖ - R) = 0 ∨ q.1.2 = -1 ∨ q.1.2 = 1) := by
    intro q hq
    have hq_fr := (mem_frontier_handlebody_iff g).mp q.2
    have hrad0 : 0 ≤ sg * (‖q.1.1 - c‖ - R) := hrad_nonneg q.1.1 hq_fr.1.1
    refine ⟨hrad0, ?_⟩
    have hiff := (hmem_band q.1.1 hrad0 hq.2).2
    rcases hq_fr.2 with h | h | h | h
    · exact Or.inl (hiff.mpr (Or.inl h))
    · exact Or.inl (hiff.mpr (Or.inr h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hmap : MapsTo fwd U V := by
    intro q hq
    obtain ⟨hrad0, hbd⟩ := hU_band q hq
    have hq_fr := (mem_frontier_handlebody_iff g).mp q.2
    refine ⟨?_, abs_lt.mp (collarFwd_abs_lt hrad0 hq.2 hq_fr.1.2.1 hq_fr.1.2.2 hbd)⟩
    have hre : 0 < ((q.1.1 - c) * u₀⁻¹).re := hq.1
    exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have hmap_inv : MapsTo inv V U := by
    rintro ⟨θ, s⟩ hp
    have hp' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ s ∈ Ioo (-(1 + ε)) (1 + ε) := hp
    have hs_abs : |s| < 1 + ε := abs_lt.mpr hp'.2
    obtain ⟨hu0, huε, -, -, -⟩ := collarInv_mem hε hs_abs
    have hRpos : 0 < R + sg * (collarInv s).1 := by rcases hsg with rfl | rfl <;> linarith
    have hval : (inv (θ, s)).1.1 - c =
        (((R + sg * (collarInv s).1 : ℝ) : ℂ) * (u₀ * Complex.exp ((θ : ℂ) * Complex.I))) := by
      rw [hinv_eq (θ, s) hp]; ring
    have hmul : ((inv (θ, s)).1.1 - c) * u₀⁻¹ =
        ((R + sg * (collarInv s).1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [hval]; field_simp [hu₀_ne]
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) < (((inv (θ, s)).1.1 - c) * u₀⁻¹).re
      rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos hRpos (Real.cos_pos_of_mem_Ioo hp'.1)
    · change sg * (‖(inv (θ, s)).1.1 - c‖ - R) < ε
      have hnorm : ‖(inv (θ, s)).1.1 - c‖ = R + sg * (collarInv s).1 := by
        rw [hval, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
          hu₀_norm, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
      rw [hnorm]
      have : sg * (R + sg * (collarInv s).1 - R) = (collarInv s).1 := by
        rcases hsg with rfl | rfl <;> ring
      linarith
  have hleft : LeftInvOn inv fwd U := by
    intro q hq
    obtain ⟨hrad0, hbd⟩ := hU_band q hq
    have hq_fr := (mem_frontier_handlebody_iff g).mp q.2
    have hfqV : fwd q ∈ V := hmap hq
    apply Subtype.ext
    rw [hinv_eq (fwd q) hfqV]
    apply Prod.ext
    · dsimp only [fwd]
      rw [collarInv_left_inv hrad0 hq_fr.1.2.1 hq_fr.1.2.2 hbd]
      have hR_eq : R + sg * (sg * (‖q.1.1 - c‖ - R)) = ‖q.1.1 - c‖ := by
        rcases hsg with rfl | rfl <;> ring
      rw [hR_eq]
      have hnorm_w : ‖(q.1.1 - c) * u₀⁻¹‖ = ‖q.1.1 - c‖ := by
        rw [norm_mul, norm_inv, hu₀_norm, inv_one, mul_one]
      have hpolar := Complex.norm_mul_exp_arg_mul_I ((q.1.1 - c) * u₀⁻¹)
      rw [hnorm_w] at hpolar
      calc c + (‖q.1.1 - c‖ : ℂ) * (u₀ * Complex.exp ((((q.1.1 - c) * u₀⁻¹).arg : ℂ) * Complex.I))
          = c + ((‖q.1.1 - c‖ : ℂ) *
              Complex.exp ((((q.1.1 - c) * u₀⁻¹).arg : ℂ) * Complex.I)) * u₀ := by ring
        _ = c + ((q.1.1 - c) * u₀⁻¹) * u₀ := by rw [hpolar]
        _ = q.1.1 := by field_simp [hu₀_ne]; ring
    · dsimp only [fwd]
      rw [collarInv_left_inv hrad0 hq_fr.1.2.1 hq_fr.1.2.2 hbd]
  have hright : RightInvOn inv fwd V := by
    rintro ⟨θ, s⟩ hp
    have hp' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ s ∈ Ioo (-(1 + ε)) (1 + ε) := hp
    have hs_abs : |s| < 1 + ε := abs_lt.mpr hp'.2
    obtain ⟨hu0, huε, -, -, -⟩ := collarInv_mem hε hs_abs
    have hRpos : 0 < R + sg * (collarInv s).1 := by rcases hsg with rfl | rfl <;> linarith
    have hval : (inv (θ, s)).1.1 - c =
        (((R + sg * (collarInv s).1 : ℝ) : ℂ) * (u₀ * Complex.exp ((θ : ℂ) * Complex.I))) := by
      rw [hinv_eq (θ, s) hp]; ring
    have hmul : ((inv (θ, s)).1.1 - c) * u₀⁻¹ =
        ((R + sg * (collarInv s).1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [hval]; field_simp [hu₀_ne]
    apply Prod.ext
    · dsimp only [fwd]
      rw [hmul, Complex.arg_real_mul _ hRpos, Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hp'.1.1, Real.pi_pos],
        by linarith [hp'.1.2, Real.pi_pos]⟩
    · dsimp only [fwd]
      have hnorm : ‖(inv (θ, s)).1.1 - c‖ = R + sg * (collarInv s).1 := by
        rw [hval, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
          hu₀_norm, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
      have hrad : sg * (‖(inv (θ, s)).1.1 - c‖ - R) = (collarInv s).1 := by
        rw [hnorm]; rcases hsg with rfl | rfl <;> ring
      have ht : (inv (θ, s)).1.2 = (collarInv s).2 := by rw [hinv_eq (θ, s) hp]
      rw [hrad, ht, collarFwd_right_inv]
  have hcont_fwd : ContinuousOn fwd U := by
    refine ContinuousOn.prodMk ?_ ?_
    · intro q hq
      have hsub : Continuous (fun r : frontier (TauCeti.handlebody g) ↦ (r.1.1 - c) * u₀⁻¹) := by
        fun_prop
      have harg : ContinuousAt Complex.arg ((q.1.1 - c) * u₀⁻¹) :=
        Complex.continuousAt_arg (Or.inl hq.1)
      have hcomp : ContinuousAt
          (Complex.arg ∘ fun r : frontier (TauCeti.handlebody g) ↦ (r.1.1 - c) * u₀⁻¹) q :=
        harg.comp (f := fun r : frontier (TauCeti.handlebody g) ↦ (r.1.1 - c) * u₀⁻¹)
          hsub.continuousAt
      exact hcomp.continuousWithinAt
    · have hpair : Continuous (fun r : frontier (TauCeti.handlebody g) ↦
          (sg * (‖r.1.1 - c‖ - R), r.1.2)) := by fun_prop
      exact continuousOn_collarFwd.comp hpair.continuousOn (fun q hq ↦ (hU_band q hq).2)
  have hcont_inv : ContinuousOn inv V := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (collarInv p.2).1) :=
      continuous_fst.comp (continuous_collarInv.comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (collarInv p.2).2) :=
      continuous_snd.comp (continuous_collarInv.comp continuous_snd)
    have hradC : Continuous (fun p : ℝ × ℝ ↦ ((R + sg * (collarInv p.2).1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul h1))
    have hexpC : Continuous (fun p : ℝ × ℝ ↦ u₀ * Complex.exp ((p.1 : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
    have hcontRaw : Continuous (fun p : ℝ × ℝ ↦
        (c + ((R + sg * (collarInv p.2).1 : ℝ) : ℂ) *
          (u₀ * Complex.exp ((p.1 : ℂ) * Complex.I)), (collarInv p.2).2)) :=
      (continuous_const.add (hradC.mul hexpC)).prodMk h2
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    exact (hcontRaw.comp continuous_subtype_val).congr fun p ↦ (hinv_eq p.1 p.2).symm
  refine ⟨{
    toFun := fwd
    invFun := inv
    source := U
    target := V
    map_source' := hmap
    map_target' := hmap_inv
    left_inv' := hleft
    right_inv' := hright
    open_source := hU_open
    open_target := hV_open
    continuousOn_toFun := hcont_fwd
    continuousOn_invFun := hcont_inv }, ?_⟩
  refine ⟨?_, hx_rad.2⟩
  change (0 : ℝ) < ((x.1.1 - c) * u₀⁻¹).re
  have hxeq : (x.1.1 - c) * u₀⁻¹ = (‖x.1.1 - c‖ : ℂ) := by
    dsimp only [u₀]
    have hne : (‖x.1.1 - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx_ne)
    field_simp [hx_ne, hne]
  rw [hxeq, Complex.ofReal_re]
  exact norm_pos_iff.mpr hx_ne

/-- Every standard closed genus-`g` handlebody frontier `frontier (TauCeti.handlebody g)` is
compact. -/
theorem compactSpace_frontier_handlebody (g : ℕ) :
    CompactSpace (frontier (TauCeti.handlebody g)) :=
  isCompact_iff_compactSpace.mp
    ((TauCeti.isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (TauCeti.isClosed_handlebody g).frontier_subset)

/-- Every standard closed genus-`g` handlebody frontier `frontier (TauCeti.handlebody g)` has
empty intrinsic $2$-manifold boundary. -/
theorem manifoldBoundary2_frontier_handlebody (g : ℕ) :
    manifoldBoundary2 (frontier (TauCeti.handlebody g)) = ∅ := by
  refine manifoldBoundary2_eq_empty_of_planeCharts fun x ↦ ?_
  have hx := (mem_frontier_handlebody_iff g).mp x.2
  have hx_pl := TauCeti.mem_planarSurface.mp hx.1.1
  by_cases hout : (g : ℝ) + 1 / 2 < ‖x.1.1‖
  · refine exists_collar_planeChart g 0 ((g : ℝ) + 1) (-1) (1 / 2) (Or.inr rfl)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) g]) x ?_ ?_ ?_
    · rw [sub_zero]; constructor <;> linarith [hx_pl.1]
    · intro z hz; rw [sub_zero]; linarith [(TauCeti.mem_planarSurface.mp hz).1]
    · intro z hz0 hz1
      rw [sub_zero] at hz0 hz1
      have hznorm1 : ‖z‖ ≤ (g : ℝ) + 1 := by linarith
      have hznorm2 : (g : ℝ) + 1 / 2 < ‖z‖ := by linarith
      have hhole : ∀ k : Fin g, (2 : ℝ)⁻¹ < ‖z - holeCenter g k‖ := by
        intro k
        have htri := norm_sub_norm_le z (holeCenter g k)
        have hck := holeCenter_norm_le g k
        linarith
      refine ⟨TauCeti.mem_planarSurface.mpr ⟨hznorm1, fun k ↦ (hhole k).le⟩, ?_⟩
      simp only [sub_zero]
      constructor
      · intro h0; left; linarith
      · rintro (h | ⟨k, hk⟩)
        · linarith
        · linarith [hhole k]
  · push Not at hout
    by_cases hhole : ∃ k : Fin g, ‖x.1.1 - holeCenter g k‖ < 3 / 4
    · rcases hhole with ⟨k₀, hk₀⟩
      refine exists_collar_planeChart g (holeCenter g k₀) (1 / 2) 1 (1 / 4) (Or.inl rfl)
        (by norm_num) (by norm_num) x ?_ ?_ ?_
      · have hx2 : (2 : ℝ)⁻¹ ≤ ‖x.1.1 - holeCenter g k₀‖ := hx_pl.2 k₀
        constructor <;> linarith
      · intro z hz
        have hz2 : (2 : ℝ)⁻¹ ≤ ‖z - holeCenter g k₀‖ := (TauCeti.mem_planarSurface.mp hz).2 k₀
        linarith
      · intro z hz0 hz1
        have hlo : (2 : ℝ)⁻¹ ≤ ‖z - holeCenter g k₀‖ := by linarith
        have hhi : ‖z - holeCenter g k₀‖ < 3 / 4 := by linarith
        have hz_out : ‖z‖ < (g : ℝ) + 1 := by
          have htri : ‖z‖ ≤ ‖z - holeCenter g k₀‖ + ‖holeCenter g k₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - holeCenter g k₀) (holeCenter g k₀)
          linarith [holeCenter_norm_le g k₀]
        have hz_other : ∀ j : Fin g, j ≠ k₀ → (2 : ℝ)⁻¹ < ‖z - holeCenter g j‖ := by
          intro j hjk
          have hdist := holeCenter_dist_ge_two g (Ne.symm hjk)
          have htri : ‖holeCenter g k₀ - holeCenter g j‖ ≤
              ‖holeCenter g k₀ - z‖ + ‖z - holeCenter g j‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (holeCenter g k₀ - z) (z - holeCenter g j)
          rw [norm_sub_rev (holeCenter g k₀) z] at htri
          linarith
        refine ⟨TauCeti.mem_planarSurface.mpr ⟨hz_out.le, fun j ↦ ?_⟩, ?_⟩
        · by_cases hj : j = k₀
          · subst hj; exact hlo
          · exact (hz_other j hj).le
        · constructor
          · intro h0; right; exact ⟨k₀, by linarith⟩
          · rintro (h | ⟨j, hj⟩)
            · linarith
            · by_cases hjk : j = k₀
              · subst hjk; linarith
              · linarith [hz_other j hjk]
    · push Not at hhole
      have hx_int : x.1.1 ∈ interior (TauCeti.planarSurface g) :=
        (mem_interior_planarSurface_iff g).mpr ⟨by linarith, fun k ↦ by linarith [hhole k]⟩
      have hx_t : x.1.2 = -1 ∨ x.1.2 = 1 := by
        rcases hx.2 with h | ⟨k, hk⟩ | h | h
        · linarith
        · linarith [hhole k]
        · exact Or.inl h
        · exact Or.inr h
      let signT : ℝ := x.1.2
      have hsignT : signT = -1 ∨ signT = 1 := hx_t
      let U : Set (frontier (TauCeti.handlebody g)) :=
        ((fun q : frontier (TauCeti.handlebody g) ↦ q.1.1) ⁻¹'
          interior (TauCeti.planarSurface g)) ∩ {q | 0 < signT * q.1.2}
      let V : Set (ℝ × ℝ) :=
        Complex.equivRealProdCLM.toHomeomorph '' interior (TauCeti.planarSurface g)
      have hU_open : IsOpen U :=
        (isOpen_interior.preimage
          (by fun_prop : Continuous fun q : frontier (TauCeti.handlebody g) ↦ q.1.1)).inter
        (isOpen_lt continuous_const
          (by fun_prop : Continuous fun q : frontier (TauCeti.handlebody g) ↦ signT * q.1.2))
      have hV_open : IsOpen V :=
        Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ isOpen_interior
      have hinv_mem : ∀ p ∈ V,
          (Complex.equivRealProdCLM.toHomeomorph.symm p, signT) ∈
            frontier (TauCeti.handlebody g) := by
        rintro p ⟨z, hz, rfl⟩
        rw [Homeomorph.symm_apply_apply, mem_frontier_handlebody_iff]
        refine ⟨⟨interior_subset hz, ?_, ?_⟩, ?_⟩
        · rcases hsignT with h | h <;> linarith
        · rcases hsignT with h | h <;> linarith
        · rcases hsignT with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      let fwd : frontier (TauCeti.handlebody g) → ℝ × ℝ :=
        fun q ↦ Complex.equivRealProdCLM.toHomeomorph q.1.1
      let inv : ℝ × ℝ → frontier (TauCeti.handlebody g) := fun p ↦
        @dite _ (p ∈ V) (Classical.propDecidable _)
          (fun h ↦ ⟨(Complex.equivRealProdCLM.toHomeomorph.symm p, signT), hinv_mem p h⟩)
          (fun _ ↦ x)
      have hinv_eq : ∀ p (hp : p ∈ V), (inv p).1 =
          (Complex.equivRealProdCLM.toHomeomorph.symm p, signT) := fun p hp ↦ by
        dsimp only [inv]; rw [dite_eq_left_of_eq_true (eq_true hp)]
      have hU_t : ∀ q ∈ U, q.1.2 = signT := by
        intro q hq
        have hq_fr := (mem_frontier_handlebody_iff g).mp q.2
        have hq_int := (mem_interior_planarSurface_iff g).mp hq.1
        rcases hq_fr.2 with h | ⟨k, hk⟩ | h | h
        · linarith [hq_int.1]
        · linarith [hq_int.2 k]
        · rcases hsignT with hs | hs
          · exact h.trans hs.symm
          · nlinarith [show 0 < signT * q.1.2 from hq.2]
        · rcases hsignT with hs | hs
          · nlinarith [show 0 < signT * q.1.2 from hq.2]
          · exact h.trans hs.symm
      refine ⟨{
        toFun := fwd
        invFun := inv
        source := U
        target := V
        map_source' := fun q hq ↦ ⟨q.1.1, hq.1, rfl⟩
        map_target' := fun p hp ↦ by
          rcases hp with ⟨z, hz, rfl⟩
          have hpV : Complex.equivRealProdCLM.toHomeomorph z ∈ V := ⟨z, hz, rfl⟩
          have hval : (inv (Complex.equivRealProdCLM.toHomeomorph z)).1 = (z, signT) := by
            rw [hinv_eq _ hpV, Homeomorph.symm_apply_apply]
          refine ⟨?_, ?_⟩
          · change (inv (Complex.equivRealProdCLM.toHomeomorph z)).1.1 ∈
              interior (TauCeti.planarSurface g)
            rw [hval]; exact hz
          · change 0 < signT * (inv (Complex.equivRealProdCLM.toHomeomorph z)).1.2
            rw [hval]; rcases hsignT with h | h <;> nlinarith
        left_inv' := fun q hq ↦ by
          apply Subtype.ext
          have hfq : fwd q ∈ V := ⟨q.1.1, hq.1, rfl⟩
          rw [hinv_eq (fwd q) hfq]
          exact Prod.ext (Homeomorph.symm_apply_apply _ _) (hU_t q hq).symm
        right_inv' := fun p hp ↦ by
          dsimp only [fwd]
          rw [hinv_eq p hp]
          exact Homeomorph.apply_symm_apply _ _
        open_source := hU_open
        open_target := hV_open
        continuousOn_toFun := by
          have : Continuous fwd := by unfold fwd; fun_prop
          exact this.continuousOn
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.subtype_mk ?_ _
          exact ((Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp
            continuous_subtype_val).prodMk continuous_const).congr
            fun p ↦ (hinv_eq p.1 p.2).symm }, ?_⟩
      exact ⟨hx_int, by change 0 < signT * x.1.2; rcases hsignT with h | h <;> nlinarith⟩

/-- On every closed connected orientable surface `X` of type `(g, 0, 0)`, the non-peripheral curve
graph is isomorphic to `TopologicalSpace.curveGraph X`. -/
theorem nonempty_nonperipheralCurveGraphIsoCurveGraph_of_closed
    {g : ℕ} {X : Type*} [TopologicalSpace X] (hX : IsOrientableSurfaceOfType g 0 0 X) :
    Nonempty (nonperipheralCurveGraph X ≃g curveGraph X) := by
  obtain ⟨e⟩ := isOrientableSurfaceOfType_zero_zero_iff.mp hX
  have : CompactSpace (frontier (TauCeti.handlebody g)) := compactSpace_frontier_handlebody g
  exact ⟨(nonperipheralCurveGraphCongrIso e).trans
    ((nonperipheralCurveGraphIsoCurveGraph (manifoldBoundary2_frontier_handlebody g)).trans
      (curveGraphCongrIso e.symm))⟩

end ClosedHandlebodyBoundaryless

end TopologicalSpace

namespace Group

/-- **Unified Bestvina–Bromberg–Fujiwara and Masur–Minsky–Bowditch Strong Subsurface Blowup
Theorem** (Bestvina–Bromberg–Fujiwara, *Constructing group actions on quasi-trees and applications
to mapping class groups*, *Publ. Math. Inst. Hautes Études Sci.* **122** (2015), 1–64, Theorem B,
Section 4, Theorem H, doi:10.1007/s10240-014-0067-4; Masur–Minsky, *Geometry of the complex of
curves. I. Hyperbolicity*, *Invent. Math.* **138**(1) (1999), 103–149, Theorem 1.1,
doi:10.1007/s002220050343; Masur–Minsky, *Geometry of the complex of curves. II. Hierarchical
structure*, *Geom. Funct. Anal.* **10**(4) (2000), 902–974, Section 4 & Theorem 6.12,
doi:10.1007/PL00001643; Bowditch, *Tight geodesics in the curve complex*, *Invent. Math.*
**171**(2) (2008), 281–300, Theorem 1.2, doi:10.1007/s00222-007-0081-y; Farb–Margalit, *A Primer
on Mapping Class Groups*, Princeton Math. Ser. 49, Princeton Univ. Press, 2012, Theorem 4.1,
doi:10.1515/9781400839049, ISBN 978-0-691-14794-9):

For every connected orientable surface `X : Type u` of finite topological type `(g, b, n)` with
either complexity `2 ≤ TopologicalSpace.surfaceComplexity g b n` or nonempty boundary `0 < b`,
there exist a finite generating set `S` of
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` and a strong
Bestvina–Bromberg–Fujiwara subsurface blowup (`50 * θ ≤ K ≤ L` over `Metric.bbfModDist`) whose
finite model family `(Γ m)_{m : M}` of countable tight-geodesic subsurface curve graphs includes a
model isomorphic to `PaperLib.TopologicalSpace.nonperipheralCurveGraph X` whenever
`2 ≤ TopologicalSpace.surfaceComplexity g b n`. -/
megatheorem exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary.{u}
    {g b n : ℕ} (h : 2 ≤ _root_.TopologicalSpace.surfaceComplexity g b n ∨ 0 < b)
    {X : Type u} [TopologicalSpace X]
    (hX : _root_.TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    ∃ (S : Set (Homeomorph.RelMappingClassGroup X (_root_.TopologicalSpace.manifoldBoundary2 X)))
      (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (Y : ∀ a, I a → Type u)
      (instY : ∀ a i, MetricSpace (Y a i)) (π : ∀ a (i : I a), I a → Set (Y a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), Y a i → V (μ a i))
      (Φ : Homeomorph.RelMappingClassGroup X (_root_.TopologicalSpace.manifoldBoundary2 X) →
        ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
          (π a) (K a) (L a)),
      @_root_.Group.IsStrongBBFSubsurfaceBlowup.{u} _ _ M V A instFinA I Y instY S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ ∧
      (2 ≤ _root_.TopologicalSpace.surfaceComplexity g b n →
        ∃ m : M, Nonempty (PaperLib.TopologicalSpace.nonperipheralCurveGraph X ≃g Γ m))

end Group

namespace TopologicalSpace

/-- **Masur–Minsky–Bowditch Non-Peripheral Curve Graph Tight-Geodesic Theorem** for all finite-type
orientable surfaces of complexity `2 ≤ surfaceComplexity g b n`: derived directly from
`PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`. -/
@[megatheorem_corollary]
theorem isSubsurfaceCurveGraph_nonperipheralCurveGraph.{u}
    {g b n : ℕ} (h : 2 ≤ _root_.TopologicalSpace.surfaceComplexity g b n)
    {X : Type u} [TopologicalSpace X]
    (hX : _root_.TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    (nonperipheralCurveGraph X).IsSubsurfaceCurveGraph := by
  obtain ⟨S, M, V, Γ, A, instFinA, I, Y, instY, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ,
    hBlowup, hModel⟩ :=
    PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary.{u} (Or.inl h) hX
  obtain ⟨m, ⟨e⟩⟩ := hModel h
  exact e.isSubsurfaceCurveGraph_iff.mpr (hBlowup.isSubsurfaceCurveGraph m)

end TopologicalSpace

end PaperLib

namespace Group

/-! ### 1. Invariance, Simultaneous Tree Products, and Tree-Embedding Blowups (under standard Lean
  axioms) -/

section StrongBlowupInvariance
universe u

/-- For every strong Bestvina–Bromberg–Fujiwara subsurface blowup of `(G, S)`, there exist `ℓ ≥ 1`
and uniform `L' ≥ 1`, `C' ≥ 0` such that every model curve graph `(V m, d_{Γ m})` and every piece
space `X a i` simultaneously `(L', C')`-quasi-isometrically embeds into a rank-`ℓ` product of
metric trees. -/
theorem exists_simultaneous_treeProduct_of_strongBBFSubsurfaceBlowup
    {G : Type u} [Group G] {M : Type u} {V : M → Type u} {A : Type u} [Fintype A]
    {I : A → Type u} {X : ∀ a, I a → Type u} [∀ a i, MetricSpace (X a i)]
    {S : Set G} {Γ : ∀ m : M, SimpleGraph (V m)} {π : ∀ a (i : I a), I a → Set (X a i)}
    {θ K L : A → ℝ} {L₀ C₀ : ℝ} {μ : ∀ a, I a → M}
    {pieceEmb : ∀ a (i : I a), X a i → V (μ a i)}
    {Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
      (π a) (K a) (L a)}
    (hBlowup : IsStrongBBFSubsurfaceBlowup.{u} S Γ π θ K L L₀ C₀ μ pieceEmb Φ) :
    ∃ (ℓ : ℕ) (L' C' : ℝ), 0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
      (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
        (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
      (∀ (a : A) (i : I a), Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (X a i)) :=
  have := hBlowup.finite_model
  SimpleGraph.exists_simultaneous_treeProduct_of_subsurfaceCurveGraph_family
    hBlowup.isSubsurfaceCurveGraph hBlowup.one_le_L₀ hBlowup.C₀_nonneg
    hBlowup.isQuasiIsometricEmbedding_piece

/-- Existential elimination of `Group.AdmitsStrongBBFSubsurfaceBlowup`, unpacking uniform rank-`ℓ`
`(L', C')` metric-tree-product embeddings across all model curve graphs and piece spaces. -/
theorem AdmitsStrongBBFSubsurfaceBlowup.exists_simultaneous_treeProduct {G : Type u} [Group G]
    {S : Set G} (hAdmits : AdmitsStrongBBFSubsurfaceBlowup.{u} S) :
    ∃ (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (X : ∀ a, I a → Type u)
      (instX : ∀ a i, MetricSpace (X a i)) (π : ∀ a (i : I a), I a → Set (X a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
      (Φ : G → ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
        (π a) (K a) (L a))
      (hBlowup : @IsStrongBBFSubsurfaceBlowup.{u} G _ M V A instFinA I X instX S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (X a i)
          (instX a i).toPseudoMetricSpace) := by
  obtain ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ,
    hBlowup⟩ := hAdmits
  let _ := instFinA; let _ := instX
  obtain ⟨ℓ, L', C', hℓ, hL', hC', hMod, hPiece⟩ :=
    exists_simultaneous_treeProduct_of_strongBBFSubsurfaceBlowup hBlowup
  exact ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ, hBlowup,
    ℓ, L', C', hℓ, hL', hC', hMod, hPiece⟩

private lemma AdmitsStrongBBFSubsurfaceBlowup.pullback_qi {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    {S₁ : Set G₁} (hAdmits : AdmitsStrongBBFSubsurfaceBlowup.{u} S₁) {S₂ : Set G₂}
    (h₂_fin : S₂.Finite) (h₂ : Subgroup.closure S₂ = ⊤) {L₁ C₁ : ℝ} {f : G₂ → G₁}
    (hf : ∀ h₁ : Subgroup.closure S₁ = ⊤, @Metric.IsQuasiIsometricEmbedding G₂ G₁
      (wordMetricSpace h₂).toPseudoMetricSpace (wordMetricSpace h₁).toPseudoMetricSpace
      L₁ C₁ f) :
    AdmitsStrongBBFSubsurfaceBlowup.{u} S₂ := by
  obtain ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ, _,
    hFinM, hCountI, h₁, hCurve, hBBF, h50, hKL, hL, hconn, hGeo, hL₀, hC₀, hPiece,
    L_G, C_G, hΦ⟩ := hAdmits
  let _ := instFinA; let _ := instX
  let pPi := @pseudoMetricSpacePi A (fun a ↦ Metric.StrongQuasiTreeOfSpaces
    (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) _ fun a ↦
    (Metric.StrongQuasiTreeOfSpaces.metricSpace (hBBF a).nonempty_proj
      (hconn a) (hL a)).toPseudoMetricSpace
  exact ⟨M, V, Γ, A, instFinA, I, X, instX, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ ∘ f,
    h₂_fin, hFinM, hCountI, h₂, hCurve, hBBF, h50, hKL, hL, hconn, hGeo, hL₀, hC₀, hPiece,
    L₁ * L_G, L_G * C₁ + C_G, @Metric.IsQuasiIsometricEmbedding.comp G₂ G₁ _
      (wordMetricSpace h₂).toPseudoMetricSpace (wordMetricSpace h₁).toPseudoMetricSpace
      pPi L₁ C₁ L_G C_G Φ f hΦ (hf h₁)⟩

/-- Generator-change invariance of `Group.AdmitsStrongBBFSubsurfaceBlowup` across finite generating
sets. -/
theorem admitsStrongBBFSubsurfaceBlowup_congr {G : Type u} [Group G] {P Q : Set G}
    (hP_fin : P.Finite) (hP : Subgroup.closure P = ⊤)
    (hQ_fin : Q.Finite) (hQ : Subgroup.closure Q = ⊤) :
    AdmitsStrongBBFSubsurfaceBlowup.{u} P ↔ AdmitsStrongBBFSubsurfaceBlowup.{u} Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, _, hqi⟩ := exists_isQuasiIsometricEmbedding_id_wordMetricSpace hQ_fin hQ hP_fin hP
    exact h.pullback_qi hQ_fin hQ fun _ ↦ hqi
  · obtain ⟨_, _, hqi⟩ := exists_isQuasiIsometricEmbedding_id_wordMetricSpace hP_fin hP hQ_fin hQ
    exact h.pullback_qi hP_fin hP fun _ ↦ hqi

end StrongBlowupInvariance

end Group

namespace MulEquiv

universe u

/-- Group isomorphisms in `Type u` preserve `Group.AdmitsStrongBBFSubsurfaceBlowup` along imaged
generating sets. -/
theorem admitsStrongBBFSubsurfaceBlowup_image_iff {G₁ G₂ : Type u}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) {S : Set G₁} :
    Group.AdmitsStrongBBFSubsurfaceBlowup.{u} (e '' S) ↔
      Group.AdmitsStrongBBFSubsurfaceBlowup.{u} S := by
  have push : ∀ {H₁ H₂ : Type u} [Group H₁] [Group H₂] (f : H₁ ≃* H₂) {T : Set H₁},
      Group.AdmitsStrongBBFSubsurfaceBlowup.{u} T →
        Group.AdmitsStrongBBFSubsurfaceBlowup.{u} (f '' T) := by
    intro H₁ H₂ _ _ f T hAdmits
    have hTf : Subgroup.closure (f '' T) = ⊤ := by
      change Subgroup.closure (f.toMonoidHom '' T) = ⊤
      rw [← MonoidHom.map_closure, hAdmits.closure_eq_top,
        Subgroup.map_top_of_surjective _ f.surjective]
    refine hAdmits.pullback_qi (hAdmits.finite_gen.image f) hTf
      (L₁ := 1) (C₁ := 0) (f := f.symm) fun hT ↦
      @Isometry.isQuasiIsometricEmbedding H₂ H₁
        (Group.wordMetricSpace hTf).toPseudoMetricSpace
        (Group.wordMetricSpace hT).toPseudoMetricSpace
        f.symm (@Isometry.of_dist_eq H₂ H₁
          (Group.wordMetricSpace hTf).toPseudoMetricSpace
          (Group.wordMetricSpace hT).toPseudoMetricSpace
          f.symm fun x y ↦ by
            rw [Group.wordMetricSpace_dist_eq, Group.wordMetricSpace_dist_eq]
            have h := f.signedWordDist_image hT (f.symm x) (f.symm y)
            rw [f.apply_symm_apply, f.apply_symm_apply] at h; exact congrArg Nat.cast h.symm)
  exact ⟨fun h ↦ (show e.symm '' (e '' S) = S by ext; simp) ▸ push e.symm h, push e⟩

end MulEquiv

namespace Group

section StrongBlowupInvariance
universe u

/-- Every finitely generated group `(G, d_S)` admitting a quasi-isometric embedding into a countable
combinatorial tree `T` in `Type u` admits a strong Bestvina–Bromberg–Fujiwara subsurface blowup in
standard Lean axioms (`θ = 1`, `K = L = 50`). -/
theorem admitsStrongBBFSubsurfaceBlowup_of_isTree_qi {G : Type u} [Group G] {S : Set G}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    {V : Type u} [Countable V] {T : SimpleGraph V} (hT : T.IsTree) {L₁ C₁ : ℝ} {f : G → V}
    (hf : @Metric.IsQuasiIsometricEmbedding G V (wordMetricSpace hS).toPseudoMetricSpace
      hT.connected.metricSpace.toPseudoMetricSpace L₁ C₁ f) :
    AdmitsStrongBBFSubsurfaceBlowup.{u} S := by
  have hconnT : T.Connected := hT.connected
  obtain ⟨v₀⟩ := hconnT.nonempty
  have hCurve : T.IsSubsurfaceCurveGraph := ⟨inferInstance, hT.hasTightGeodesics⟩
  let Idx : Type u := ULift.{u} (Fin 2)
  have hCountIdx : Countable Idx := Equiv.ulift.symm.surjective.countable
  let i₀ : Idx := ULift.up 0
  let Xmg : Type u := SimpleGraph.MetricGraph T
  let instXmg : MetricSpace Xmg := SimpleGraph.MetricGraph.metricSpace hconnT
  let p₀ : Xmg := SimpleGraph.MetricGraph.vertIncl v₀
  let o : Idx → Xmg := fun _ ↦ p₀
  let π : ∀ _ : Idx, Idx → Set Xmg := Metric.singletonBBFProj o
  have hBBF : @Metric.IsBBFProjection Idx (fun _ ↦ Xmg)
      (fun _ ↦ instXmg.toPseudoMetricSpace) 1 π :=
    @Metric.isBBFProjection_singletonBBFProj Idx (fun _ ↦ Xmg)
      (fun _ ↦ instXmg.toPseudoMetricSpace) o 1 zero_lt_one
  let D := @Metric.bbfModDist Idx (fun _ ↦ Xmg) (fun _ ↦ instXmg.toPseudoMetricSpace) 1 π
  have hD : Metric.IsStrongBBFDist (10 * 1) D := hBBF.isStrongBBFDist_bbfModDist
  have hconnG : (Metric.strongProjectionGraph D 50).Connected :=
    hD.connected_strongProjectionGraph (by norm_num)
  have hgeod : @TauCeti.IsGeodesicSpace (Metric.StrongQuasiTreeOfSpaces D π 50 50)
      (@Metric.StrongQuasiTreeOfSpaces.metricSpace Idx (fun _ ↦ Xmg) (fun _ ↦ instXmg) D π
        hBBF.nonempty_proj 50 hconnG 50 (by norm_num)).toPseudoMetricSpace :=
    Metric.StrongQuasiTreeOfSpaces.isGeodesicSpace_of_metricGraph (fun _ ↦ hconnT)
      hBBF.nonempty_proj (fun _ _ _ hp ↦ ⟨v₀, Set.mem_singleton_iff.mp hp⟩) hconnG
      (L_nat := 50) (by norm_num)
  let instQT : MetricSpace (Metric.StrongQuasiTreeOfSpaces D π 50 50) :=
    @Metric.StrongQuasiTreeOfSpaces.metricSpace Idx (fun _ ↦ Xmg) (fun _ ↦ instXmg) D π
      hBBF.nonempty_proj 50 hconnG 50 (by norm_num)
  have hpiece_iso : ∀ p q : Xmg,
      @Dist.dist _ instQT.toDist (Metric.StrongQuasiTreeOfSpaces.pieceIncl D π 50 50 i₀ p)
        (Metric.StrongQuasiTreeOfSpaces.pieceIncl D π 50 50 i₀ q) =
      @Dist.dist _ instXmg.toDist p q := by
    let _ : ∀ _ : Idx, MetricSpace Xmg := fun _ ↦ instXmg
    let _ : MetricSpace Xmg := instXmg
    let _ : MetricSpace (Metric.StrongQuasiTreeOfSpaces D π 50 50) := instQT
    intro p q
    refine le_antisymm
      (Metric.StrongQuasiTreeOfSpaces.pieceIncl_dist_le (D := D) (π := π) (K := 50)
        (by norm_num : (0 : ℝ) ≤ 50) i₀ p q) ?_
    let F : (Σ _ : Idx, Xmg) → (Σ _ : Idx, Xmg) → ℝ := fun u v ↦
      if u.1 = v.1 then dist u.2 v.2 else dist u.2 p₀ + 50 + dist p₀ v.2
    have hle := Metric.StrongQuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle
      (D := D) (π := π) (K := 50) (L := 50) hBBF.nonempty_proj hconnG (f := F)
      (fun u ↦ by change (if u.1 = u.1 then dist u.2 u.2 else _) ≤ 0; simp)
      (fun u v w ↦ by
        rcases u with ⟨iu, pu⟩; rcases v with ⟨iv, pv⟩; rcases w with ⟨iw, pw⟩
        change (if iu = iw then dist pu pw else dist pu p₀ + 50 + dist p₀ pw) ≤
          (if iu = iv then dist pu pv else dist pu p₀ + 50 + dist p₀ pv) +
          (if iv = iw then dist pv pw else dist pv p₀ + 50 + dist p₀ pw)
        by_cases h1 : iu = iw <;> by_cases h2 : iu = iv <;> by_cases h3 : iv = iw <;>
          simp only [h1, h2, h3, ↓reduceIte]
        · exact dist_triangle pu pv pw
        · exact (h3 (h2.symm.trans h1)).elim
        · exact (h2 (h1.trans h3.symm)).elim
        · have h2' : iw ≠ iv := h1 ▸ h2
          simp only [h2', ↓reduceIte]
          linarith [dist_triangle pu p₀ pw, dist_nonneg (x := p₀) (y := pv),
            dist_nonneg (x := pv) (y := p₀)]
        · exact (h1 (h2.trans h3)).elim
        · linarith [dist_triangle pu pv p₀]
        · linarith [dist_triangle p₀ pv pw]
        · linarith [dist_nonneg (x := p₀) (y := pv), dist_nonneg (x := pv) (y := p₀)])
      (fun i a b ↦ by change (if i = i then dist a b else _) ≤ dist a b; simp)
      (fun i j hadj a ha b hb ↦ by
        change (if i = j then dist a b else dist a p₀ + 50 + dist p₀ b) ≤ 50
        simp only [hadj.1, ↓reduceIte, Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
        change dist p₀ p₀ + 50 + dist p₀ p₀ ≤ 50
        simp)
      i₀ i₀ p q
    change (if i₀ = i₀ then dist p q else _) ≤ _ at hle
    simpa using hle
  let instPi := @pseudoMetricSpacePi PUnit.{u + 1}
    (fun _ ↦ Metric.StrongQuasiTreeOfSpaces D π 50 50) _ fun _ ↦ instQT.toPseudoMetricSpace
  let emb : V → ∀ _ : PUnit.{u + 1}, Metric.StrongQuasiTreeOfSpaces D π 50 50 :=
    fun v _ ↦ Metric.StrongQuasiTreeOfSpaces.pieceIncl D π 50 50 i₀
      (SimpleGraph.MetricGraph.vertIncl v)
  have hemb : @Metric.IsQuasiIsometricEmbedding V
      (∀ _ : PUnit.{u + 1}, Metric.StrongQuasiTreeOfSpaces D π 50 50)
      hconnT.metricSpace.toPseudoMetricSpace instPi 1 0 emb :=
    @Isometry.isQuasiIsometricEmbedding V _ hconnT.metricSpace.toPseudoMetricSpace instPi emb
      (@Isometry.of_dist_eq V _ hconnT.metricSpace.toPseudoMetricSpace instPi emb fun u v ↦ by
        have hpi_eq : @Dist.dist _ instPi.toDist (emb u) (emb v) =
            @Dist.dist _ instQT.toDist (emb u PUnit.unit) (emb v PUnit.unit) :=
          le_antisymm
            ((@dist_pi_le_iff PUnit.{u + 1} _ _ (fun _ ↦ instQT.toPseudoMetricSpace) _ _ _
              (@dist_nonneg _ instQT.toPseudoMetricSpace _ _)).mpr fun _ ↦ le_rfl)
            (@dist_le_pi_dist PUnit.{u + 1} _ _ (fun _ ↦ instQT.toPseudoMetricSpace)
              (emb u) (emb v) PUnit.unit)
        rw [hpi_eq]
        dsimp only [emb]
        rw [hpiece_iso, SimpleGraph.MetricGraph.dist_vertIncl hconnT,
          SimpleGraph.Connected.metricSpace_dist_eq])
  refine ⟨PUnit.{u + 1}, fun _ ↦ V, fun _ ↦ T, PUnit.{u + 1}, inferInstance, fun _ ↦ Idx,
    fun _ _ ↦ Xmg, fun _ _ ↦ instXmg, fun _ ↦ π, fun _ ↦ 1, fun _ ↦ 50, fun _ ↦ 50, 1, 1,
    fun _ _ ↦ PUnit.unit, fun _ _ ↦ SimpleGraph.MetricGraph.toVert hconnT, emb ∘ f,
    hS_fin, inferInstance, fun _ ↦ hCountIdx, hS, fun _ ↦ hCurve, fun _ ↦ hBBF,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ hconnG, fun _ ↦ hgeod, le_rfl, zero_le_one,
    fun _ _ ↦ SimpleGraph.MetricGraph.isQuasiIsometricEmbedding_toVert hconnT,
    L₁ * 1, 1 * C₁ + 0, @Metric.IsQuasiIsometricEmbedding.comp G V _
      (wordMetricSpace hS).toPseudoMetricSpace hconnT.metricSpace.toPseudoMetricSpace instPi
      L₁ C₁ 1 0 emb f hemb hf⟩

/-- Every finitely generated virtually free group `(G, d_S)` admits a strong
Bestvina–Bromberg–Fujiwara subsurface blowup under standard Lean axioms. -/
theorem IsVirtuallyFree.admitsStrongBBFSubsurfaceBlowup {G : Type u} [Group G]
    (hVF : IsVirtuallyFree G) {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    AdmitsStrongBBFSubsurfaceBlowup.{u} S := by
  obtain ⟨V, _, T, hT, L₁, C₁, f, hf⟩ := hVF.exists_isQuasiIsometricEmbedding_isTree hS_fin hS
  exact admitsStrongBBFSubsurfaceBlowup_of_isTree_qi hS_fin hS hT hf

/-- Every finite group `G` with any generating set `S` admits a strong Bestvina–Bromberg–Fujiwara
subsurface blowup under standard Lean axioms. -/
theorem admitsStrongBBFSubsurfaceBlowup_of_finite {G : Type u} [Group G] [Finite G]
    {S : Set G} (hS : Subgroup.closure S = ⊤) :
    AdmitsStrongBBFSubsurfaceBlowup.{u} S :=
  (isVirtuallyFree_of_finite G).admitsStrongBBFSubsurfaceBlowup S.toFinite hS

/-- Standard Lean axioms strong Bestvina–Bromberg–Fujiwara subsurface blowup for all low-complexity
boundaryless orientable surfaces (`b = 0`, `3 * g + n ≤ 4`). -/
theorem fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_lowComplexity
    {g n : ℕ} (hgn : 3 * g + n ≤ 4) {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g 0 n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) ∧
      ∃ S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)),
        AdmitsStrongBBFSubsurfaceBlowup.{u} S := by
  obtain ⟨hfg, hVF⟩ := fg_and_isVirtuallyFree_relMappingClassGroup_of_lowComplexity.{u}
    (by rw [TopologicalSpace.surfaceComplexity_def]; omega) hX
  obtain ⟨S, hS, hS_fin⟩ := fg_iff.mp hfg
  exact ⟨hfg, S, hVF.admitsStrongBBFSubsurfaceBlowup hS_fin hS⟩

end StrongBlowupInvariance

/-! ### 2. `[BBF15]` Strong Mapping Class Group Subsurface Blowup Corollaries -/

/-- **Bestvina–Bromberg–Fujiwara strong mapping class group subsurface blowup theorem**:
for every connected orientable surface `X : Type u` of topological type `(g, b, n)` with either
complexity `2 ≤ TopologicalSpace.surfaceComplexity g b n` or nonempty boundary `0 < b`, its relative
mapping class group `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` is
finitely generated and admits a strong Bestvina–Bromberg–Fujiwara subsurface blowup
(`50 * θ ≤ K ≤ L` over `Metric.bbfModDist`), derived from
`PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`. -/
@[megatheorem_corollary]
theorem fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary.{u}
    {g b n : ℕ} (h : 2 ≤ TopologicalSpace.surfaceComplexity g b n ∨ 0 < b)
    {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) ∧
      ∃ S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)),
        AdmitsStrongBBFSubsurfaceBlowup.{u} S := by
  obtain ⟨S, M, V, Γ, A, instFinA, I, Y, instY, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ,
    hBlowup, -⟩ :=
    PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary.{u} h hX
  have hAdmits : AdmitsStrongBBFSubsurfaceBlowup.{u} S :=
    ⟨M, V, Γ, A, instFinA, I, Y, instY, π, θ, K, L, L₀, C₀, μ, pieceEmb, Φ, hBlowup⟩
  exact ⟨hAdmits.fg, S, hAdmits⟩

/-- **Unconditional strong subsurface blowup for all finite-type orientable surfaces**:
for every triple `(g, b, n : ℕ)` and every connected orientable surface `X : Type u` of topological
type `(g, b, n)`, its relative mapping class group
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` is finitely generated
and admits a strong Bestvina–Bromberg–Fujiwara subsurface blowup. -/
@[megatheorem_corollary]
theorem fg_and_exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup.{u}
    {g b n : ℕ} {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) ∧
      ∃ S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)),
        AdmitsStrongBBFSubsurfaceBlowup.{u} S := by
  rcases eq_or_ne b 0 with rfl | hb
  · by_cases hgn : 3 * g + n ≤ 4
    · exact fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_lowComplexity.{u} hgn hX
    · exact fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary.{u}
        (Or.inl (by rw [TopologicalSpace.surfaceComplexity_def]; omega)) hX
  · exact fg_and_exists_admitsStrongBBFSubsurfaceBlowup_of_highComplexityOrBoundary.{u}
      (Or.inr (Nat.pos_of_ne_zero hb)) hX

/-- Unconditional finite generation of
`Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` for every connected
orientable surface `X : Type u` of arbitrary finite topological type `(g, b, n)`. -/
@[megatheorem_corollary]
theorem fg_relMappingClassGroup.{u}
    {g b n : ℕ} {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    Group.FG (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)) :=
  (fg_and_exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup.{u} hX).1

/-- Existence of a finite generating set admitting a strong Bestvina–Bromberg–Fujiwara subsurface
blowup for `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)` across all
finite topological types `(g, b, n)`. -/
@[megatheorem_corollary]
theorem exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup.{u}
    {g b n : ℕ} {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    ∃ S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)),
      AdmitsStrongBBFSubsurfaceBlowup.{u} S :=
  (fg_and_exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup.{u} hX).2

/-- Generator-independent strong Bestvina–Bromberg–Fujiwara subsurface blowup: for every connected
orientable surface `X : Type u` of arbitrary finite topological type `(g, b, n)` and any finite
generating set `S` of `Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)`,
`S` admits a strong Bestvina–Bromberg–Fujiwara subsurface blowup. -/
@[megatheorem_corollary]
theorem admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup_of_finite_gen.{u}
    {g b n : ℕ} {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X)
    {S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X))}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    AdmitsStrongBBFSubsurfaceBlowup.{u} S := by
  obtain ⟨P, hP⟩ := exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup.{u} hX
  exact (admitsStrongBBFSubsurfaceBlowup_congr hP.finite_gen hP.closure_eq_top hS_fin hS).mp hP

/-- For every connected orientable surface `X : Type u` of arbitrary finite topological type
`(g, b, n)`, there exist a finite generating set `S` for its relative mapping class group and a
strong BBF subsurface blowup whose model curve graphs and piece spaces simultaneously
`(L', C')`-embed into rank-`ℓ` metric-tree products. -/
@[megatheorem_corollary]
theorem exists_simultaneous_strongTreeProduct_relMappingClassGroup.{u}
    {g b n : ℕ} {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsOrientableSurfaceOfType g b n X) :
    ∃ (S : Set (Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X)))
      (M : Type u) (V : M → Type u) (Γ : ∀ m : M, SimpleGraph (V m)) (A : Type u)
      (instFinA : Fintype A) (I : A → Type u) (Y : ∀ a, I a → Type u)
      (instY : ∀ a i, MetricSpace (Y a i)) (π : ∀ a (i : I a), I a → Set (Y a i))
      (θ K L : A → ℝ) (L₀ C₀ : ℝ) (μ : ∀ a, I a → M)
      (pieceEmb : ∀ a (i : I a), Y a i → V (μ a i))
      (Φ : Homeomorph.RelMappingClassGroup X (TopologicalSpace.manifoldBoundary2 X) →
        ∀ a : A, Metric.StrongQuasiTreeOfSpaces (Metric.bbfModDist (θ a) (π a))
          (π a) (K a) (L a))
      (hBlowup : @IsStrongBBFSubsurfaceBlowup.{u} _ _ M V A instFinA I Y instY S Γ π θ K L L₀ C₀ μ
        pieceEmb Φ) (ℓ : ℕ) (L' C' : ℝ),
      0 < ℓ ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
        (∀ m : M, @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (V m)
          (hBlowup.isSubsurfaceCurveGraph m).connected.metricSpace.toPseudoMetricSpace) ∧
        (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} ℓ L' C' (Y a i)
          (instY a i).toPseudoMetricSpace) := by
  obtain ⟨S, hS⟩ := exists_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup.{u} hX
  exact ⟨S, hS.exists_simultaneous_treeProduct⟩

/-! ### 3. Witnesses (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

/-- Geometric unboundedness obstruction: `(Multiplicative ℤ, {Multiplicative.ofAdd 1})` admits no
strong BBF subsurface blowup over the empty factor type `PEmpty`. -/
theorem not_isStrongBBFSubsurfaceBlowup_pempty_multiplicative_int
    {M : Type} {V : M → Type} (Γ : ∀ m : M, SimpleGraph (V m))
    {I : PEmpty → Type} {X : ∀ a, I a → Type} [∀ a i, MetricSpace (X a i)]
    (π : ∀ a (i : I a), I a → Set (X a i)) (θ K L : PEmpty → ℝ)
    (L₀ C₀ : ℝ) (μ : ∀ a, I a → M) (pieceEmb : ∀ a (i : I a), X a i → V (μ a i))
    (Φ : Multiplicative ℤ → ∀ a : PEmpty, Metric.StrongQuasiTreeOfSpaces
      (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) :
    ¬ IsStrongBBFSubsurfaceBlowup.{0} ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
        Γ π θ K L L₀ C₀ μ pieceEmb Φ := by
  intro hB; obtain ⟨L_G, C_G, hΦ⟩ := hB.exists_isQuasiIsometricEmbedding_group
  let mZ := wordMetricSpace hB.closure_eq_top
  let pPi := @pseudoMetricSpacePi PEmpty (fun a ↦ Metric.StrongQuasiTreeOfSpaces
    (Metric.bbfModDist (θ a) (π a)) (π a) (K a) (L a)) _ fun a ↦
    (Metric.StrongQuasiTreeOfSpaces.metricSpace (hB.isBBFProjection a).nonempty_proj
      (hB.connected_strongProjectionGraph a) (hB.L_pos a)).toPseudoMetricSpace
  have hL_pos := @Metric.IsQuasiIsometricEmbedding.pos _ _ mZ.toPseudoMetricSpace pPi L_G C_G Φ hΦ
  let k : ℕ := ⌈L_G * C_G⌉₊ + 1
  have hlo := @Metric.IsQuasiIsometricEmbedding.le_dist _ _ mZ.toPseudoMetricSpace pPi L_G C_G Φ
    hΦ (Multiplicative.ofAdd 0) (Multiplicative.ofAdd (k : ℤ))
  have hd_zero : @Dist.dist _ pPi.toDist (Φ (Multiplicative.ofAdd 0))
      (Φ (Multiplicative.ofAdd (k : ℤ))) = 0 := by
    rw [show Φ (Multiplicative.ofAdd 0) = Φ (Multiplicative.ofAdd (k : ℤ)) from
      funext fun a ↦ PEmpty.elim a]; exact @dist_self _ pPi _
  have hd_word : @Dist.dist _ mZ.toDist (Multiplicative.ofAdd 0)
      (Multiplicative.ofAdd (k : ℤ)) = (k : ℝ) := by
    rw [wordMetricSpace_dist_eq, signedWordDist_multiplicative_int_singleton_one]; simp
  rw [hd_zero, hd_word] at hlo
  have hmul := mul_le_mul_of_nonneg_left (show L_G⁻¹ * (k : ℝ) ≤ C_G by linarith) hL_pos.le
  rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
  have hk_gt : L_G * C_G < (k : ℝ) := by
    dsimp only [k]; push_cast; linarith [Nat.le_ceil (L_G * C_G)]
  linarith

end Group

namespace TopologicalSpace

/-- Unconditional standard Lean axioms topological `[Nontrivial]` witness: `(annulusTwistHom.range,
{annulusTwistGen})` admits a strong Bestvina–Bromberg–Fujiwara subsurface blowup over a nonempty
factor set (`PUnit`). -/
theorem admitsStrongBBFSubsurfaceBlowup_annulusTwistRange :
    Group.AdmitsStrongBBFSubsurfaceBlowup.{0} ({annulusTwistGen} : Set annulusTwistHom.range) := by
  let e : Multiplicative ℤ ≃* annulusTwistHom.range :=
    MonoidHom.ofInjective annulusTwistHom_injective
  have himg : e '' ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) =
      {annulusTwistGen} := by
    rw [Set.image_singleton, annulusTwistGen_def]; rfl
  rw [← himg, e.admitsStrongBBFSubsurfaceBlowup_image_iff]
  exact Group.admitsStrongBBFSubsurfaceBlowup_multiplicative_int

/-- Surface-type sharpness counterexample: dropping `IsOrientableSurfaceOfType` on discrete `ℕ`
yields `Mod(ℕ, ∂ℕ) ≃* Equiv.Perm ℕ`, which is not finitely generated and therefore admits no strong
Bestvina–Bromberg–Fujiwara subsurface blowup for any subset `S`. -/
theorem not_admitsStrongBBFSubsurfaceBlowup_relMappingClassGroup_nat
    (S : Set (Homeomorph.RelMappingClassGroup ℕ (manifoldBoundary2 ℕ))) :
    ¬ Group.AdmitsStrongBBFSubsurfaceBlowup.{0} S :=
  fun h ↦ not_fg_relMappingClassGroup_nat h.fg

/-- Non-vacuity witness under standard Lean axioms for the hypotheses of
`PaperLib.Group.exists_strongBBFSubsurfaceBlowup_of_highComplexityOrBoundary`:
the closed genus-`2` surface `ULift.{u} (frontier (TauCeti.handlebody 2))` is nontrivial,
has topological type `(2, 0, 0)`, and satisfies `2 ≤ surfaceComplexity 2 0 0`. -/
private theorem exists_nontrivial_highComplexityOrBoundary_surface.{u} :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      Nontrivial X ∧
      (2 ≤ surfaceComplexity 2 0 0 ∨ 0 < (0 : ℕ)) ∧
      IsOrientableSurfaceOfType 2 0 0 X := by
  have : Infinite (frontier (TauCeti.handlebody 2)) := infinite_frontier_handlebody 2
  exact ⟨ULift.{u} (frontier (TauCeti.handlebody 2)), inferInstance, inferInstance,
    Or.inl (by rw [surfaceComplexity_def]; omega),
    isOrientableSurfaceOfType_ulift_frontier_handlebody.{u} 2⟩

end TopologicalSpace

namespace PaperLib

namespace TopologicalSpace

section NonperipheralWitnesses
open _root_.TopologicalSpace Set Metric

/-- Base-case positive witness: on the closed two-torus `Circle × Circle`, `torusMeridianCurve` is a
non-peripheral simple closed curve. -/
theorem isNonperipheralSimpleClosedCurve_torusMeridianCurve :
    IsNonperipheralSimpleClosedCurve torusMeridianCurve := by
  have hbdy : manifoldBoundary2 (Circle × Circle) = ∅ :=
    manifoldBoundary2_eq_empty_of_planeCharts fun x ↦ by
      obtain ⟨e, hxe⟩ := forall_complexChart_torus x
      exact ⟨e.trans Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph, ⟨hxe, trivial⟩⟩
  exact (isNonperipheralSimpleClosedCurve_iff_of_compact_boundaryless hbdy).mpr
    isEssentialSimpleClosedCurve_torusMeridianCurve

/-- Sharpness counterexample (boundary exclusion): any subset contained in `manifoldBoundary2 X`
fails `IsNonperipheralSimpleClosedCurve`. -/
theorem not_isNonperipheralSimpleClosedCurve_of_subset_manifoldBoundary2
    {X : Type*} [TopologicalSpace X] {C : Set X} (hC : C ⊆ manifoldBoundary2 X) :
    ¬ IsNonperipheralSimpleClosedCurve C := by
  intro hnp
  obtain ⟨x, hx⟩ := hnp.1.1.nonempty
  exact Set.disjoint_left.mp hnp.2.1 hx (hC hx)

/-- Sharpness counterexample (puncture-peripheral exclusion): on the punctured plane
`({0}ᶜ : Set ℂ)`, the unit circle can be freely homotoped outside every compact subset and
therefore fails `IsNonperipheralSimpleClosedCurve`. -/
theorem not_isNonperipheralSimpleClosedCurve_unitCircle_compl_zero :
    ¬ IsNonperipheralSimpleClosedCurve ({z : ({(0 : ℂ)}ᶜ : Set ℂ) | ‖(z : ℂ)‖ = 1}) := by
  intro hnp
  refine hnp.2.2.2 fun K hK ↦ ?_
  have hK_im : IsCompact ((Subtype.val : ({(0 : ℂ)}ᶜ : Set ℂ) → ℂ) '' K) :=
    hK.image continuous_subtype_val
  obtain ⟨R, hR⟩ := hK_im.isBounded.subset_closedBall (0 : ℂ)
  let M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [le_max_right R 1]
  have hM_gt_R : R < M := by dsimp [M]; linarith [le_max_left R 1]
  let Cset : Set ({(0 : ℂ)}ᶜ : Set ℂ) := {z | ‖(z : ℂ)‖ = 1}
  let f : C(Cset, ({(0 : ℂ)}ᶜ : Set ℂ)) :=
    ⟨fun z ↦ ⟨(M : ℂ) * (z.1 : ℂ), by
      simp only [mem_compl_iff, mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero]
      rintro (hM0 | hz0)
      · linarith
      · exact z.1.2 hz0⟩, by fun_prop⟩
  refine ⟨f, fun z hfz ↦ ?_, ?_⟩
  · have hmem := hR ⟨f z, hfz, rfl⟩
    rw [mem_closedBall_zero_iff] at hmem
    have hnorm : ‖(f z : ℂ)‖ = M := by
      change ‖(M : ℂ) * (z.1 : ℂ)‖ = M
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, z.2, mul_one]
    linarith
  · refine ⟨⟨⟨fun p ↦ ⟨((1 - (p.1 : ℝ) + (p.1 : ℝ) * M : ℝ) : ℂ) * (p.2.1 : ℂ), by
        simp only [mem_compl_iff, mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero]
        rintro (ht | hz0)
        · have ht0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.2.1
          have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hM1 : 1 < M := by dsimp [M]; linarith [le_max_right R 1]
          nlinarith
        · exact p.2.1.2 hz0⟩, by fun_prop⟩,
      fun z ↦ Subtype.ext (by simp),
      fun z ↦ Subtype.ext (by simp [f])⟩⟩

end NonperipheralWitnesses

end TopologicalSpace

end PaperLib
