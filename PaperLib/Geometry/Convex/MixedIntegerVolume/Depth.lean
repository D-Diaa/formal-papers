module

public import PaperLib.Geometry.Convex.MixedIntegerVolume.Halfspace
public import PaperLib.Geometry.Convex.MixedIntegerVolume.Lattice

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Mixed-Integer Halfspace Depth, Centerpoints, and Oertel's Conjecture

Mixed-integer halfspace depth (`PaperLib.Convex.mixedIntHalfspaceDepth`) and mixed-integer
centerpoints (`PaperLib.Convex.mixedIntCenterpoints`) on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)` relative to the mixed-integer measure
`PaperLib.Convex.mixedIntMeasure n d`, boundary reduction to supporting closed halfspaces, upper
semicontinuity of halfspace depth and compact attainment of centerpoints, the canonical statement of
Oertel's mixed-integer centerpoint conjecture (`PaperLib.Convex.OertelConjecture`), and
unconditional proofs of the pure-continuous Grünbaum limit (`n = 0, d ≥ 1`) and the pure-integer
binary-cube sharpness bound (`n ≥ 1, d = 0`).

## Main declarations

- **Mixed-integer halfspace depth and invariance**:
  `PaperLib.Convex.mixedIntHalfspaceDepth`, `PaperLib.Convex.mixedIntHalfspaceDepth_def`,
  `PaperLib.Convex.mixedIntHalfspaceDepth_nonneg`,
  `PaperLib.Convex.mixedIntHalfspaceDepth_le_mixedIntMeasureReal`,
  `PaperLib.Convex.mixedIntHalfspaceDepth_le_of_isClosedHalfspace`,
  `PaperLib.Convex.le_mixedIntHalfspaceDepth`, `PaperLib.Convex.mixedIntHalfspaceDepth_mono`,
  `PaperLib.Convex.mixedIntHalfspaceDepth_inter_mixedIntLattice`,
  `PaperLib.Convex.mixedIntHalfspaceDepth_image_unimodularProdEquiv`.
- **Boundary reduction and inner-product form**:
  `PaperLib.Convex.mixedIntHalfspaceDepth_eq_iInf_frontier`,
  `PaperLib.Convex.le_mixedIntHalfspaceDepth_of_mem_frontier`,
  `PaperLib.Convex.mixedIntHalfspaceDepth_eq_iInf_inner`.
- **Upper semicontinuity and centerpoint attainment**:
  `PaperLib.Convex.mixedIntCenterpoints`, `PaperLib.Convex.mixedIntCenterpoints_def`,
  `PaperLib.Convex.mem_mixedIntCenterpoints_iff`, `PaperLib.Convex.mixedIntCenterpoints_subset`,
  `PaperLib.Convex.mixedIntCenterpoints_empty`,
  `PaperLib.Convex.upperSemicontinuous_mixedIntHalfspaceDepth`,
  `PaperLib.Convex.nonempty_mixedIntCenterpoints`, `PaperLib.Convex.isCompact_mixedIntCenterpoints`,
  `PaperLib.Convex.nonempty_mixedIntCenterpoints_inter_mixedIntLattice`,
  `PaperLib.Convex.isCompact_mixedIntCenterpoints_inter_mixedIntLattice`.
- **Oertel's mixed-integer centerpoint conjecture**:
  `PaperLib.Convex.OertelConjecture`, `PaperLib.Convex.oertelConjecture_def`,
  `PaperLib.Convex.oertelConjecture_iff`, `PaperLib.Convex.oertelConjecture_iff_depth`.
- **Unconditional base-case and sharpness theorems**:
  `PaperLib.Convex.unitPosCube`, `PaperLib.Convex.unitPosCube_def`,
  `PaperLib.Convex.mem_unitPosCube_iff`, `PaperLib.Convex.isConvexBody_unitPosCube`,
  `PaperLib.Convex.oertel_pure_continuous_zero_left`,
  `PaperLib.Convex.oertel_binary_cube_sharpness`.

## References

- A. Basu and T. Oertel, *Centerpoints: A Link between Optimization and Convex Geometry*,
  SIAM J. Optim. **27** (2017), no. 2, 866–889, `doi:10.1137/16m1092908`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
- B. Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*,
  Pacific J. Math. **10** (1960), 1257–1261, `doi:10.2140/pjm.1960.10.1257`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511526282`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.Convex

open _root_.Convex

/-! ### 1. Mixed-integer halfspace depth and basic properties -/

section HalfspaceDepth

/-- The **mixed-integer halfspace depth** of a point `y` relative to a subset `S` of
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)` is the infimum of `(mixedIntMeasure n d).real
(S ∩ H)` over all closed halfspaces `H` containing `y`. -/
@[expose] noncomputable def mixedIntHalfspaceDepth {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
    IsClosedHalfspace H ∧ y ∈ H ∧ r = (mixedIntMeasure n d).real (S ∩ H)}

/-- Definitional unfolding lemma for `PaperLib.Convex.mixedIntHalfspaceDepth`. -/
theorem mixedIntHalfspaceDepth_def {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    mixedIntHalfspaceDepth S y =
      sInf {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
        IsClosedHalfspace H ∧ y ∈ H ∧ r = (mixedIntMeasure n d).real (S ∩ H)} := rfl

private lemma bddBelow_mixedIntHalfspaceDepth_set {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      IsClosedHalfspace H ∧ y ∈ H ∧ r = (mixedIntMeasure n d).real (S ∩ H)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨H, _, _, rfl⟩
  exact measureReal_nonneg

private lemma nontrivial_euclideanProd_of_one_le {n d : ℕ} (hnd : 1 ≤ n + d) :
    Nontrivial (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) := by
  by_cases hn : 1 ≤ n
  · have : NeZero n := ⟨by omega⟩
    exact inferInstance
  · have : NeZero d := ⟨by omega⟩
    exact inferInstance

private lemma nonempty_mixedIntHalfspaceDepth_set {n d : ℕ} (hnd : 1 ≤ n + d)
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      IsClosedHalfspace H ∧ y ∈ H ∧ r = (mixedIntMeasure n d).real (S ∩ H)}.Nonempty := by
  have := nontrivial_euclideanProd_of_one_le hnd
  obtain ⟨H, hH, _, hyH⟩ := exists_isClosedHalfspace_mem y
  exact ⟨(mixedIntMeasure n d).real (S ∩ H), H, hH, hyH, rfl⟩

private lemma mixedIntHalfspaceDepth_zero_zero
    (S : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)))
    (y : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) :
    mixedIntHalfspaceDepth S y = 0 := by
  have hempty :
      {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)),
        IsClosedHalfspace H ∧ y ∈ H ∧ r = (mixedIntMeasure 0 0).real (S ∩ H)} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro H hH _ _
    rcases hH with ⟨f, hf, _, _⟩
    exact hf (ContinuousLinearMap.ext fun w ↦ by
      rw [Subsingleton.elim w 0, map_zero, zero_apply])
  rw [mixedIntHalfspaceDepth_def, hempty, Real.sInf_empty]

/-- Mixed-integer halfspace depth is always nonnegative. -/
theorem mixedIntHalfspaceDepth_nonneg {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    0 ≤ mixedIntHalfspaceDepth S y := by
  rw [mixedIntHalfspaceDepth_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨H, _, _, rfl⟩
  exact measureReal_nonneg

/-- For every closed halfspace `H` containing `y`, `mixedIntHalfspaceDepth S y` is at most
`(mixedIntMeasure n d).real (S ∩ H)`. -/
theorem mixedIntHalfspaceDepth_le_of_isClosedHalfspace {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)}
    {H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hH : IsClosedHalfspace H) (hy : y ∈ H) :
    mixedIntHalfspaceDepth S y ≤ (mixedIntMeasure n d).real (S ∩ H) := by
  rw [mixedIntHalfspaceDepth_def]
  exact csInf_le (bddBelow_mixedIntHalfspaceDepth_set S y) ⟨H, hH, hy, rfl⟩

/-- When `mixedIntMeasure n d S ≠ ⊤`, the mixed-integer halfspace depth of any point `y` is at
most `(mixedIntMeasure n d).real S`. -/
theorem mixedIntHalfspaceDepth_le_mixedIntMeasureReal {n d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hS : mixedIntMeasure n d S ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    mixedIntHalfspaceDepth S y ≤ (mixedIntMeasure n d).real S := by
  by_cases hnd : 1 ≤ n + d
  · obtain ⟨_, H, hH, hyH, rfl⟩ := nonempty_mixedIntHalfspaceDepth_set hnd S y
    exact (mixedIntHalfspaceDepth_le_of_isClosedHalfspace S hH hyH).trans
      (measureReal_mono inter_subset_left hS)
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn; subst hd
    rw [mixedIntHalfspaceDepth_zero_zero]
    exact measureReal_nonneg

/-- In total dimension `1 ≤ n + d`, `c ≤ mixedIntHalfspaceDepth S y` holds whenever every closed
halfspace `H` containing `y` captures at least `c` of `(mixedIntMeasure n d).real S`. -/
theorem le_mixedIntHalfspaceDepth {n d : ℕ} (hnd : 1 ≤ n + d)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : ∀ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      IsClosedHalfspace H → y ∈ H → c ≤ (mixedIntMeasure n d).real (S ∩ H)) :
    c ≤ mixedIntHalfspaceDepth S y := by
  rw [mixedIntHalfspaceDepth_def]
  refine le_csInf (nonempty_mixedIntHalfspaceDepth_set hnd S y) ?_
  rintro r ⟨H, hH, hyH, rfl⟩
  exact hc H hH hyH

/-- Monotonicity of `mixedIntHalfspaceDepth` with respect to set inclusion when the larger set has
finite `mixedIntMeasure`. -/
theorem mixedIntHalfspaceDepth_mono {n d : ℕ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hsub : S₁ ⊆ S₂) (hS₂ : mixedIntMeasure n d S₂ ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    mixedIntHalfspaceDepth S₁ y ≤ mixedIntHalfspaceDepth S₂ y := by
  by_cases hnd : 1 ≤ n + d
  · refine le_mixedIntHalfspaceDepth hnd fun H hH hyH ↦ ?_
    have hfin : mixedIntMeasure n d (S₂ ∩ H) ≠ ⊤ :=
      ne_top_of_le_ne_top hS₂ (measure_mono inter_subset_left)
    exact (mixedIntHalfspaceDepth_le_of_isClosedHalfspace S₁ hH hyH).trans
      (measureReal_mono (inter_subset_inter_left H hsub) hfin)
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn; subst hd
    rw [mixedIntHalfspaceDepth_zero_zero, mixedIntHalfspaceDepth_zero_zero]

/-- Intersecting `S` with `mixedIntLattice n d` leaves `mixedIntHalfspaceDepth S y` unchanged. -/
@[simp]
theorem mixedIntHalfspaceDepth_inter_mixedIntLattice {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    mixedIntHalfspaceDepth (S ∩ mixedIntLattice n d) y = mixedIntHalfspaceDepth S y := by
  simp only [mixedIntHalfspaceDepth_def]
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [inter_right_comm, mixedIntMeasure_real_inter_mixedIntLattice]

/-- **Unimodular invariance of mixed-integer halfspace depth**: transforming `S` and `y` by the
block unimodular equivalence `unimodularProdEquiv U hU` preserves `mixedIntHalfspaceDepth`. -/
theorem mixedIntHalfspaceDepth_image_unimodularProdEquiv {n d : ℕ}
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : |U.det| = 1)
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    mixedIntHalfspaceDepth (unimodularProdEquiv U hU '' S) (unimodularProdEquiv U hU y) =
      mixedIntHalfspaceDepth S y := by
  let e := unimodularProdEquiv (d := d) U hU
  simp only [mixedIntHalfspaceDepth_def]
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨H, hH, hyH, rfl⟩
    refine ⟨e ⁻¹' H, hH.preimage_continuousLinearEquiv e, hyH, ?_⟩
    have himg : e '' (S ∩ e ⁻¹' H) = (e '' S) ∩ H := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨u, ⟨huS, huH⟩, rfl⟩
        exact ⟨⟨u, huS, rfl⟩, huH⟩
      · rintro ⟨⟨u, huS, rfl⟩, huH⟩
        exact ⟨u, ⟨huS, huH⟩, rfl⟩
    rw [← himg, mixedIntMeasure_real_image_unimodularProdEquiv]
  · rintro ⟨H, hH, hyH, rfl⟩
    refine ⟨e '' H, hH.image_continuousLinearEquiv e, ⟨y, hyH, rfl⟩, ?_⟩
    rw [← Set.image_inter e.injective, mixedIntMeasure_real_image_unimodularProdEquiv]

end HalfspaceDepth

/-! ### 2. Boundary reduction and inner-product characterization -/

section BoundaryAndInner

private lemma bddBelow_mixedIntHalfspaceDepth_frontier_set {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      IsClosedHalfspace H ∧ y ∈ frontier H ∧ r = (mixedIntMeasure n d).real (S ∩ H)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨H, _, _, rfl⟩
  exact measureReal_nonneg

private lemma nonempty_mixedIntHalfspaceDepth_frontier_set {n d : ℕ} (hnd : 1 ≤ n + d)
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      IsClosedHalfspace H ∧ y ∈ frontier H ∧ r = (mixedIntMeasure n d).real (S ∩ H)}.Nonempty := by
  have := nontrivial_euclideanProd_of_one_le hnd
  obtain ⟨H, hH, hyfr, _⟩ := exists_isClosedHalfspace_mem y
  exact ⟨(mixedIntMeasure n d).real (S ∩ H), H, hH, hyfr, rfl⟩

/-- **Boundary reduction for mixed-integer halfspace depth**: when `mixedIntMeasure n d S ≠ ⊤`,
`mixedIntHalfspaceDepth S y` equals the infimum of `(mixedIntMeasure n d).real (S ∩ H)` restricted
to closed halfspaces `H` whose topological frontier passes through `y`. -/
theorem mixedIntHalfspaceDepth_eq_iInf_frontier {n d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hS : mixedIntMeasure n d S ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    mixedIntHalfspaceDepth S y =
      sInf {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
        IsClosedHalfspace H ∧ y ∈ frontier H ∧ r = (mixedIntMeasure n d).real (S ∩ H)} := by
  by_cases hnd : 1 ≤ n + d
  · apply le_antisymm
    · rw [mixedIntHalfspaceDepth_def]
      refine csInf_le_csInf (bddBelow_mixedIntHalfspaceDepth_set S y)
        (nonempty_mixedIntHalfspaceDepth_frontier_set hnd S y) ?_
      rintro r ⟨H, hH, hyfr, rfl⟩
      exact ⟨H, hH, (frontier_subset_iff_isClosed.mpr hH.isClosed) hyfr, rfl⟩
    · refine le_csInf (nonempty_mixedIntHalfspaceDepth_set hnd S y) ?_
      rintro r ⟨H, hH, hyH, rfl⟩
      rcases hH with ⟨f, hf, c, rfl⟩
      have hcy : c ≤ f y := hyH
      let H₀ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) := {u | f y ≤ f u}
      have hH₀ : IsClosedHalfspace H₀ := isClosedHalfspace_setOf_le hf (f y)
      have hyfr : y ∈ frontier H₀ := by
        rw [frontier_setOf_le hf (f y)]
        rfl
      have hH₀_sub : H₀ ⊆ {u | c ≤ f u} := fun u hu ↦ le_trans hcy hu
      have hfin : mixedIntMeasure n d (S ∩ {u | c ≤ f u}) ≠ ⊤ :=
        ne_top_of_le_ne_top hS (measure_mono inter_subset_left)
      have hle : (mixedIntMeasure n d).real (S ∩ H₀) ≤
          (mixedIntMeasure n d).real (S ∩ {u | c ≤ f u}) :=
        measureReal_mono (inter_subset_inter_right S hH₀_sub) hfin
      exact (csInf_le (bddBelow_mixedIntHalfspaceDepth_frontier_set S y)
        ⟨H₀, hH₀, hyfr, rfl⟩).trans hle
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn; subst hd
    have hemptyB :
        {r : ℝ | ∃ H : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)),
          IsClosedHalfspace H ∧ y ∈ frontier H ∧ r = (mixedIntMeasure 0 0).real (S ∩ H)} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro H hH _ _
      rcases hH with ⟨f, hf, _, _⟩
      exact hf (ContinuousLinearMap.ext fun w ↦ by
        rw [Subsingleton.elim w 0, map_zero, zero_apply])
    rw [mixedIntHalfspaceDepth_zero_zero, hemptyB, Real.sInf_empty]

/-- In total dimension `1 ≤ n + d` with `mixedIntMeasure n d S ≠ ⊤`,
`c ≤ mixedIntHalfspaceDepth S y` holds whenever every closed halfspace `H` with `y ∈ frontier H`
captures at least `c` of `(mixedIntMeasure n d).real S`. -/
theorem le_mixedIntHalfspaceDepth_of_mem_frontier {n d : ℕ} (hnd : 1 ≤ n + d)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hS : mixedIntMeasure n d S ≠ ⊤)
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : ∀ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      IsClosedHalfspace H → y ∈ frontier H → c ≤ (mixedIntMeasure n d).real (S ∩ H)) :
    c ≤ mixedIntHalfspaceDepth S y := by
  rw [mixedIntHalfspaceDepth_eq_iInf_frontier hS y]
  refine le_csInf (nonempty_mixedIntHalfspaceDepth_frontier_set hnd S y) ?_
  rintro r ⟨H, hH, hyfr, rfl⟩
  exact hc H hH hyfr

private noncomputable def prodInnerDual {n d : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap p.1).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d))) +
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap p.2).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)))

private lemma prodInnerDual_apply {n d : ℕ}
    (p w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    prodInnerDual p w = inner ℝ p.1 w.1 + inner ℝ p.2 w.2 := by
  simp [prodInnerDual]

private lemma prodInnerDual_ne_zero {n d : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0) :
    prodInnerDual p ≠ 0 := by
  intro h0
  apply hp
  ext1
  · have h1 := DFunLike.congr_fun h0 (p.1, 0)
    simp only [prodInnerDual_apply, inner_zero_right, add_zero, zero_apply,
      inner_self_eq_zero] at h1
    exact h1
  · have h2 := DFunLike.congr_fun h0 (0, p.2)
    simp only [prodInnerDual_apply, inner_zero_right, zero_add, zero_apply,
      inner_self_eq_zero] at h2
    exact h2

private lemma exists_prodInnerDual_eq {n d : ℕ}
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    ∃ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d), prodInnerDual p = f := by
  let f₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    f.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)))
  let f₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    f.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)))
  refine ⟨((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f₁,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f₂), ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rw [prodInnerDual_apply]
  simp only [InnerProductSpace.toDual_symm_apply, f₁, f₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
  congr 1
  ext <;> simp

/-- **Inner-product infimum characterization**: in total dimension `1 ≤ n + d` with
`mixedIntMeasure n d S ≠ ⊤`, `mixedIntHalfspaceDepth S y` is the infimum over all nonzero normal
pairs `p = (p₁, p₂) ≠ 0` of `(mixedIntMeasure n d).real` on the supporting halfspace
`{w | ⟪p₁, y₁⟫ + ⟪p₂, y₂⟫ ≤ ⟪p₁, w₁⟫ + ⟪p₂, w₂⟫}`. -/
theorem mixedIntHalfspaceDepth_eq_iInf_inner {n d : ℕ} (hnd : 1 ≤ n + d)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hS : mixedIntMeasure n d S ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :
    mixedIntHalfspaceDepth S y =
      ⨅ p : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) // p ≠ 0},
        (mixedIntMeasure n d).real
          (S ∩ {w | inner ℝ p.1.1 y.1 + inner ℝ p.1.2 y.2 ≤
            inner ℝ p.1.1 w.1 + inner ℝ p.1.2 w.2}) := by
  have := nontrivial_euclideanProd_of_one_le hnd
  obtain ⟨p₀, hp₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))
  have : Nonempty {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) // p ≠ 0} :=
    ⟨⟨p₀, hp₀⟩⟩
  have hbdd : BddBelow (Set.range fun p :
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) // p ≠ 0} ↦
      (mixedIntMeasure n d).real
        (S ∩ {w | inner ℝ p.1.1 y.1 + inner ℝ p.1.2 y.2 ≤
          inner ℝ p.1.1 w.1 + inner ℝ p.1.2 w.2})) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ measureReal_nonneg⟩
  apply le_antisymm
  · refine le_ciInf fun p ↦ ?_
    let H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
      {w | prodInnerDual p.1 y ≤ prodInnerDual p.1 w}
    have hH : IsClosedHalfspace H := isClosedHalfspace_setOf_le (prodInnerDual_ne_zero p.2) _
    have hyH : y ∈ H := by
      change prodInnerDual p.1 y ≤ prodInnerDual p.1 y
      exact le_rfl
    have heq : {w | inner ℝ p.1.1 y.1 + inner ℝ p.1.2 y.2 ≤
        inner ℝ p.1.1 w.1 + inner ℝ p.1.2 w.2} = H := by
      ext w
      simp [H, prodInnerDual_apply]
    rw [heq]
    exact mixedIntHalfspaceDepth_le_of_isClosedHalfspace S hH hyH
  · refine le_mixedIntHalfspaceDepth hnd fun H hH hyH ↦ ?_
    rcases hH with ⟨f, hf, c, rfl⟩
    obtain ⟨p, rfl⟩ := exists_prodInnerDual_eq f
    have hp : p ≠ 0 := fun h0 ↦ hf (by
      subst h0
      exact ContinuousLinearMap.ext fun w ↦ by simp [prodInnerDual_apply])
    have hcy : prodInnerDual p y ≥ c := hyH
    have hsub : {w | inner ℝ p.1 y.1 + inner ℝ p.2 y.2 ≤
        inner ℝ p.1 w.1 + inner ℝ p.2 w.2} ⊆ {w | c ≤ prodInnerDual p w} := by
      intro w hw
      change c ≤ prodInnerDual p w
      rw [prodInnerDual_apply] at hcy ⊢
      exact le_trans hcy hw
    have hfin : mixedIntMeasure n d (S ∩ {w | c ≤ prodInnerDual p w}) ≠ ⊤ :=
      ne_top_of_le_ne_top hS (measure_mono inter_subset_left)
    exact (ciInf_le hbdd ⟨p, hp⟩).trans (measureReal_mono (inter_subset_inter_right S hsub) hfin)

end BoundaryAndInner

/-! ### 3. Upper semicontinuity and centerpoint attainment -/

section Centerpoints

/-- The **mixed-integer centerpoint set** of `S` consists of all points `y ∈ S` maximizing
`mixedIntHalfspaceDepth S` over `S`. -/
@[expose] def mixedIntCenterpoints {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
  {y ∈ S | ∀ z ∈ S, mixedIntHalfspaceDepth S z ≤ mixedIntHalfspaceDepth S y}

/-- Definitional unfolding lemma for `PaperLib.Convex.mixedIntCenterpoints`. -/
theorem mixedIntCenterpoints_def {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    mixedIntCenterpoints S =
      {y ∈ S | ∀ z ∈ S, mixedIntHalfspaceDepth S z ≤ mixedIntHalfspaceDepth S y} := rfl

/-- Membership characterization for `PaperLib.Convex.mixedIntCenterpoints`. -/
theorem mem_mixedIntCenterpoints_iff {n d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)} :
    y ∈ mixedIntCenterpoints S ↔
      y ∈ S ∧ ∀ z ∈ S, mixedIntHalfspaceDepth S z ≤ mixedIntHalfspaceDepth S y := Iff.rfl

/-- Every mixed-integer centerpoint of `S` lies in `S`. -/
theorem mixedIntCenterpoints_subset {n d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) :
    mixedIntCenterpoints S ⊆ S := fun _ hy ↦ hy.1

/-- The mixed-integer centerpoint set of the empty set is empty. -/
@[simp]
theorem mixedIntCenterpoints_empty (n d : ℕ) :
    mixedIntCenterpoints (∅ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))) = ∅ := by
  ext y
  simp [mem_mixedIntCenterpoints_iff]

private lemma upperSemicontinuous_measureReal_setOf_le {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : StrongDual ℝ E) :
    UpperSemicontinuous fun t : ℝ ↦ μ.real {u : E | t ≤ f u} := by
  let φ : ℝ → ℝ := fun t ↦ μ.real {u : E | t ≤ f u}
  have hanti : Antitone φ := by
    intro t₁ t₂ ht
    exact measureReal_mono (fun u (hu : t₂ ≤ f u) ↦ le_trans ht hu) (measure_ne_top μ _)
  rw [upperSemicontinuous_iff]
  intro t c htc
  let A : ℕ → Set E := fun k ↦ {u : E | t - 1 / ((k : ℝ) + 1) ≤ f u}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (isClosed_le continuous_const f.continuous).measurableSet
  have hA_anti : Antitone A := by
    intro k m hkm u (hu : t - 1 / ((m : ℝ) + 1) ≤ f u)
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkm 1
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hpos hkm'
    change t - 1 / ((k : ℝ) + 1) ≤ f u
    linarith
  have hInter : (⋂ k : ℕ, A k) = {u : E | t ≤ f u} := by
    ext u
    simp only [A, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hu k ↦ ?_⟩
    · have ht0 : Tendsto (fun k : ℕ ↦ t - 1 / ((k : ℝ) + 1)) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at ht0
      exact le_of_tendsto ht0 (Eventually.of_forall h)
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have htend_enn : Tendsto (fun k : ℕ ↦ μ (A k)) atTop (𝓝 (μ {u : E | t ≤ f u})) := by
    rw [← hInter]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ (A 0)⟩
  have htend_real : Tendsto (fun k : ℕ ↦ φ (t - 1 / ((k : ℝ) + 1))) atTop (𝓝 (φ t)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend_enn
  obtain ⟨k, hk⟩ := (htend_real.eventually (gt_mem_nhds htc)).exists
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine Filter.mem_of_superset (Ioi_mem_nhds (sub_lt_self t hδ)) ?_
  intro s hs
  exact (hanti (le_of_lt hs)).trans_lt hk

/-- **Upper semicontinuity of mixed-integer halfspace depth**: whenever `S` is measurable and has
finite `mixedIntMeasure`, `mixedIntHalfspaceDepth S` is upper semicontinuous. -/
theorem upperSemicontinuous_mixedIntHalfspaceDepth {n d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) (hS_fin : mixedIntMeasure n d S ≠ ⊤) :
    UpperSemicontinuous (mixedIntHalfspaceDepth S) := by
  by_cases hnd : 1 ≤ n + d
  · let μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) :=
      (mixedIntMeasure n d).restrict S
    have : IsFiniteMeasure μ := ⟨by simp [μ, hS_fin.lt_top]⟩
    have := nontrivial_euclideanProd_of_one_le hnd
    obtain ⟨y₀⟩ := (inferInstance : Nonempty (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)))
    obtain ⟨H₀, ⟨f₀, hf₀, _, _⟩, _, _⟩ := exists_isClosedHalfspace_mem y₀
    have : Nonempty {f : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) //
        f ≠ 0} := ⟨⟨f₀, hf₀⟩⟩
    have h_eq : mixedIntHalfspaceDepth S = fun y ↦
        ⨅ g : {f : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) // f ≠ 0},
          (mixedIntMeasure n d).real (S ∩ {u | g.1 y ≤ g.1 u}) := by
      ext y
      apply le_antisymm
      · refine le_ciInf fun g ↦ ?_
        have hy_mem : y ∈ {u | g.1 y ≤ g.1 u} := by
          change g.1 y ≤ g.1 y
          exact le_rfl
        exact mixedIntHalfspaceDepth_le_of_isClosedHalfspace S
          (isClosedHalfspace_setOf_le g.2 (g.1 y)) hy_mem
      · refine le_mixedIntHalfspaceDepth hnd fun H hH hyH ↦ ?_
        rcases hH with ⟨f, hf, c, rfl⟩
        have hcy : c ≤ f y := hyH
        have hsub : {u | f y ≤ f u} ⊆ {u | c ≤ f u} := fun u hu ↦ le_trans hcy hu
        have hfin : mixedIntMeasure n d (S ∩ {u | c ≤ f u}) ≠ ⊤ :=
          ne_top_of_le_ne_top hS_fin (measure_mono inter_subset_left)
        have hbdd : BddBelow (Set.range fun g :
            {f : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) // f ≠ 0} ↦
            (mixedIntMeasure n d).real (S ∩ {u | g.1 y ≤ g.1 u})) :=
          ⟨0, Set.forall_mem_range.mpr fun _ ↦ measureReal_nonneg⟩
        exact (ciInf_le hbdd ⟨f, hf⟩).trans
          (measureReal_mono (inter_subset_inter_right S hsub) hfin)
    rw [h_eq]
    refine upperSemicontinuous_ciInf
      (fun y ↦ ⟨0, Set.forall_mem_range.mpr fun _ ↦ measureReal_nonneg⟩) fun g ↦ ?_
    have husc_comp : UpperSemicontinuous fun y ↦ μ.real {u | g.1 y ≤ g.1 u} := by
      rw [upperSemicontinuous_iff_isClosed_preimage]
      intro c
      have hclosed_t : IsClosed ((fun t : ℝ ↦ μ.real {u | t ≤ g.1 u}) ⁻¹' Ici c) :=
        (upperSemicontinuous_iff_isClosed_preimage.mp
          (upperSemicontinuous_measureReal_setOf_le μ g.1)) c
      exact hclosed_t.preimage g.1.continuous
    have heq_g : (fun y ↦ (mixedIntMeasure n d).real (S ∩ {u | g.1 y ≤ g.1 u})) =
        (fun y ↦ μ.real {u | g.1 y ≤ g.1 u}) := by
      ext y
      have hclosed_u : MeasurableSet {u | g.1 y ≤ g.1 u} :=
        (isClosed_le continuous_const g.1.continuous).measurableSet
      simp only [μ, measureReal_def, Measure.restrict_apply hclosed_u, inter_comm]
    rwa [heq_g]
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn; subst hd
    have hconst : mixedIntHalfspaceDepth S = fun _ ↦ 0 := by
      ext y
      exact mixedIntHalfspaceDepth_zero_zero S y
    rw [hconst]
    exact upperSemicontinuous_const

/-- **Attainment of mixed-integer centerpoints**: every nonempty compact measurable set `S` with
`mixedIntMeasure n d S ≠ ⊤` admits at least one mixed-integer centerpoint. -/
theorem nonempty_mixedIntCenterpoints {n d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) (hS_fin : mixedIntMeasure n d S ≠ ⊤)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    (mixedIntCenterpoints S).Nonempty := by
  have husc : UpperSemicontinuousOn (mixedIntHalfspaceDepth S) S :=
    (upperSemicontinuous_mixedIntHalfspaceDepth hS_meas hS_fin).upperSemicontinuousOn S
  obtain ⟨y, hyS, hmax⟩ := husc.exists_isMaxOn hS_ne hS_comp
  exact ⟨y, hyS, fun z hz ↦ hmax hz⟩

/-- **Compactness of the mixed-integer centerpoint set**: for every compact measurable set `S` with
`mixedIntMeasure n d S ≠ ⊤`, `mixedIntCenterpoints S` is compact. -/
theorem isCompact_mixedIntCenterpoints {n d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) (hS_fin : mixedIntMeasure n d S ≠ ⊤)
    (hS_comp : IsCompact S) :
    IsCompact (mixedIntCenterpoints S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp
  · obtain ⟨y₀, hy₀⟩ := nonempty_mixedIntCenterpoints hS_meas hS_fin hS_ne hS_comp
    have heq : mixedIntCenterpoints S =
        S ∩ (mixedIntHalfspaceDepth S) ⁻¹' Ici (mixedIntHalfspaceDepth S y₀) := by
      ext y
      simp only [mem_mixedIntCenterpoints_iff, mem_inter_iff, mem_preimage, mem_Ici]
      refine ⟨fun ⟨hyS, hmax⟩ ↦ ⟨hyS, hmax y₀ hy₀.1⟩,
        fun ⟨hyS, hge⟩ ↦ ⟨hyS, fun z hz ↦ (hy₀.2 z hz).trans hge⟩⟩
    rw [heq]
    have hclosed : IsClosed
        ((mixedIntHalfspaceDepth S) ⁻¹' Ici (mixedIntHalfspaceDepth S y₀)) :=
      (upperSemicontinuous_iff_isClosed_preimage.mp
        (upperSemicontinuous_mixedIntHalfspaceDepth hS_meas hS_fin))
        (mixedIntHalfspaceDepth S y₀)
    exact hS_comp.inter_right hclosed

/-- **Mixed-integer centerpoint attainment for compact sets**: if `C` is compact and
`C ∩ mixedIntLattice n d` is nonempty, then `mixedIntCenterpoints (C ∩ mixedIntLattice n d)` is
nonempty. -/
theorem nonempty_mixedIntCenterpoints_inter_mixedIntLattice {n d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hC_comp : IsCompact C) (hS_ne : (C ∩ mixedIntLattice n d).Nonempty) :
    (mixedIntCenterpoints (C ∩ mixedIntLattice n d)).Nonempty := by
  have hS_comp : IsCompact (C ∩ mixedIntLattice n d) :=
    hC_comp.inter_right (isClosed_mixedIntLattice n d)
  exact nonempty_mixedIntCenterpoints hS_comp.measurableSet
    (mixedIntMeasure_ne_top_of_isBounded hS_comp.isBounded) hS_ne hS_comp

/-- **Compactness of mixed-integer centerpoints for compact sets**: if `C` is compact, then
`mixedIntCenterpoints (C ∩ mixedIntLattice n d)` is compact. -/
theorem isCompact_mixedIntCenterpoints_inter_mixedIntLattice {n d : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hC_comp : IsCompact C) :
    IsCompact (mixedIntCenterpoints (C ∩ mixedIntLattice n d)) := by
  have hS_comp : IsCompact (C ∩ mixedIntLattice n d) :=
    hC_comp.inter_right (isClosed_mixedIntLattice n d)
  exact isCompact_mixedIntCenterpoints hS_comp.measurableSet
    (mixedIntMeasure_ne_top_of_isBounded hS_comp.isBounded) hS_comp

end Centerpoints

/-! ### 4. Oertel's mixed-integer centerpoint conjecture -/

section OertelConjecture

/-- **Oertel's mixed-integer centerpoint conjecture (2014)**: for all integers `n ≥ 1` and `d ≥ 1`
and every convex body `C ⊆ ℝ^n × ℝ^d` with `C ∩ (ℤ^n × ℝ^d) ≠ ∅`, there exists a mixed-integer
point `y ∈ C ∩ (ℤ^n × ℝ^d)` such that every closed halfspace `H` containing `y` captures at least
`(2^n e)⁻¹` of the mixed-integer measure of `C ∩ (ℤ^n × ℝ^d)`. -/
@[expose] def OertelConjecture : Prop :=
  ∀ {n d : ℕ}, 1 ≤ n → 1 ≤ d →
    ∀ C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      IsConvexBody C → (C ∩ mixedIntLattice n d).Nonempty →
      ∃ y ∈ C ∩ mixedIntLattice n d,
        ∀ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          IsClosedHalfspace H → y ∈ H →
          (1 / ((2 : ℝ) ^ n * Real.exp 1)) *
              (mixedIntMeasure n d).real (C ∩ mixedIntLattice n d) ≤
            (mixedIntMeasure n d).real ((C ∩ mixedIntLattice n d) ∩ H)

/-- Definitional unfolding lemma for `PaperLib.Convex.OertelConjecture`. -/
theorem oertelConjecture_def :
    OertelConjecture =
      (∀ {n d : ℕ}, 1 ≤ n → 1 ≤ d →
        ∀ C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          IsConvexBody C → (C ∩ mixedIntLattice n d).Nonempty →
          ∃ y ∈ C ∩ mixedIntLattice n d,
            ∀ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
              IsClosedHalfspace H → y ∈ H →
              (1 / ((2 : ℝ) ^ n * Real.exp 1)) *
                  (mixedIntMeasure n d).real (C ∩ mixedIntLattice n d) ≤
                (mixedIntMeasure n d).real ((C ∩ mixedIntLattice n d) ∩ H)) := rfl

/-- Expanded equivalence for `PaperLib.Convex.OertelConjecture`. -/
theorem oertelConjecture_iff :
    OertelConjecture ↔
      ∀ {n d : ℕ}, 1 ≤ n → 1 ≤ d →
        ∀ C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          IsConvexBody C → (C ∩ mixedIntLattice n d).Nonempty →
          ∃ y ∈ C ∩ mixedIntLattice n d,
            ∀ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
              IsClosedHalfspace H → y ∈ H →
              ((2 : ℝ) ^ n * Real.exp 1)⁻¹ *
                  (mixedIntMeasure n d).real (C ∩ mixedIntLattice n d) ≤
                (mixedIntMeasure n d).real ((C ∩ mixedIntLattice n d) ∩ H) := by
  simp only [OertelConjecture, one_div]

/-- Formulation of `PaperLib.Convex.OertelConjecture` in terms of
`PaperLib.Convex.mixedIntHalfspaceDepth`. -/
theorem oertelConjecture_iff_depth :
    OertelConjecture ↔
      ∀ {n d : ℕ}, 1 ≤ n → 1 ≤ d →
        ∀ C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          IsConvexBody C → (C ∩ mixedIntLattice n d).Nonempty →
          ∃ y ∈ C ∩ mixedIntLattice n d,
            ((2 : ℝ) ^ n * Real.exp 1)⁻¹ *
                (mixedIntMeasure n d).real (C ∩ mixedIntLattice n d) ≤
              mixedIntHalfspaceDepth (C ∩ mixedIntLattice n d) y := by
  rw [oertelConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun d ↦ imp_congr_right fun hn ↦
    imp_congr_right fun hd ↦ forall_congr' fun C ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hnd : 1 ≤ n + d := by omega
  refine ⟨fun h ↦ le_mixedIntHalfspaceDepth hnd h, fun h H hH hyH ↦ ?_⟩
  exact h.trans (mixedIntHalfspaceDepth_le_of_isClosedHalfspace (C ∩ mixedIntLattice n d) hH hyH)

end OertelConjecture

/-! ### 5. Unconditional pure-continuous limit (`n = 0`) and binary-cube sharpness (`d = 0`) -/

section BaseCasesAndSharpness

private lemma volume_unit_zero :
    MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have hcube : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = unitCenterCube 0 := by
    ext x; simp [mem_unitCenterCube_iff]
  rw [hcube, volume_unitCenterCube]

/-- **Pure-continuous Grünbaum limit (`n = 0, d ≥ 1`)**: for any full-dimensional convex body
`C ⊆ EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), the mixed-integer set
`S = C ∩ mixedIntLattice 0 d` coincides with `C`, its product centroid `yStar = prodCentroid C`
belongs to `S`, and every closed halfspace `H` containing `yStar` satisfies both the exact
Grünbaum bound `((d / (d + 1)) ^ d)` and the `e⁻¹` bound. -/
theorem oertel_pure_continuous_zero_left {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin d))} (hC : IsConvexBody C) :
    let S := C ∩ mixedIntLattice 0 d
    let yStar := prodCentroid C
    S = C ∧ yStar ∈ S ∧
      ∀ H : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin d)),
        IsClosedHalfspace H → yStar ∈ H →
        ((d : ℝ) / ((d : ℝ) + 1)) ^ d * (mixedIntMeasure 0 d).real S ≤
            (mixedIntMeasure 0 d).real (S ∩ H) ∧
          (1 / ((2 : ℝ) ^ 0 * Real.exp 1)) * (mixedIntMeasure 0 d).real S ≤
            (mixedIntMeasure 0 d).real (S ∩ H) := by
  have hlat : mixedIntLattice 0 d = Set.univ := by
    ext ⟨u, x⟩
    simp only [mem_mixedIntLattice_iff, mem_univ, iff_true, mem_intLattice_iff]
    exact ⟨0, Subsingleton.elim u _⟩
  have hS_eq : C ∩ mixedIntLattice 0 d = C := by rw [hlat, inter_univ]
  have hy_mem : prodCentroid C ∈ C ∩ mixedIntLattice 0 d := by
    rw [hS_eq]
    exact prodCentroid_mem hC
  have hmeas_eq : ∀ A : Set (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin d)),
      MeasurableSet A → (mixedIntMeasure 0 d).real A = MeasureTheory.volume.real A := by
    intro A hA
    have hvol : MeasureTheory.volume A =
        MeasureTheory.volume (Prod.mk (intEuclideanVec (0 : Fin 0 → ℤ)) ⁻¹' A) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hA, lintegral_unique, volume_unit_zero,
        mul_one]
      congr 1
      ext x
      simp only [mem_preimage, intEuclideanVec_zero]
      exact iff_of_eq (congrArg (· ∈ A) (Prod.ext (Subsingleton.elim _ 0) rfl))
    have hsum : mixedIntMeasure 0 d A =
        MeasureTheory.volume (Prod.mk (intEuclideanVec (0 : Fin 0 → ℤ)) ⁻¹' A) := by
      rw [mixedIntMeasure_eq_sum_finset ({0} : Finset (Fin 0 → ℤ)), Finset.sum_singleton]
      intro z hz
      exact (hz (Finset.mem_singleton.mpr (Subsingleton.elim z 0))).elim
    rw [measureReal_def, hsum, ← hvol, measureReal_def]
  refine ⟨hS_eq, hy_mem, fun H hH hyH ↦ ?_⟩
  rw [hS_eq]
  have hfin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) +
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hgrun := grunbaum_closedHalfspace_prod hfin hC hH hyH
  simp only [finrank_euclideanSpace_fin, zero_add] at hgrun
  rw [hmeas_eq C hC.measurableSet, hmeas_eq (C ∩ H) (hC.measurableSet.inter hH.measurableSet)]
  refine ⟨hgrun.1, ?_⟩
  simpa [one_div] using hgrun.2

/-- The nonnegative unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`, realized as the translate
`(1/2, ..., 1/2) +ᵥ ((1 / 2) • symmUnitCube n)`. -/
@[expose] noncomputable def unitPosCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ))) +ᵥ ((1 / 2 : ℝ) • symmUnitCube n)

/-- Definitional unfolding lemma for `PaperLib.Convex.unitPosCube`. -/
theorem unitPosCube_def (n : ℕ) :
    unitPosCube n =
      (WithLp.toLp 2 (fun _ : Fin n ↦ (1 / 2 : ℝ))) +ᵥ ((1 / 2 : ℝ) • symmUnitCube n) := rfl

/-- Coordinatewise characterization `u ∈ unitPosCube n ↔ ∀ i, u i ∈ Set.Icc (0 : ℝ) 1`. -/
theorem mem_unitPosCube_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ unitPosCube n ↔ ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitPosCube, mem_vadd_set, vadd_eq_add, mem_smul_set, mem_symmUnitCube_iff]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    obtain ⟨h1, h2⟩ := abs_le.mp (hw i)
    exact ⟨by linarith, by linarith⟩
  · intro hu
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ 2 * u i - 1)
    refine ⟨(1 / 2 : ℝ) • w, ⟨w, fun i ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hu i)
      exact abs_le.mpr ⟨by simp [w]; linarith, by simp [w]; linarith⟩
    · ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w]
      ring

/-- `unitPosCube n` is a full-dimensional convex body for every `n`. -/
theorem isConvexBody_unitPosCube (n : ℕ) : IsConvexBody (unitPosCube n) :=
  ((isConvexBody_symmUnitCube n).smul (by norm_num)).vadd _

/-- **Pure-integer binary-cube sharpness (`n ≥ 1, d = 0`)**: for `C = unitPosCube n ×ˢ Set.univ`
in `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)` (`n ≥ 1`), `C` is a convex body,
`S = C ∩ mixedIntLattice n 0` has `(mixedIntMeasure n 0).real S = 2 ^ n`, every `y ∈ S` admits a
supporting closed halfspace `H` (`y ∈ frontier H`) with `(mixedIntMeasure n 0).real (S ∩ H) = 1 =
(1 / 2 ^ n) * (mixedIntMeasure n 0).real S`, so `mixedIntHalfspaceDepth S y = 1` for every
`y ∈ S` and `mixedIntCenterpoints S = S`. -/
theorem oertel_binary_cube_sharpness {n : ℕ} (hn : 1 ≤ n) :
    let C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)) :=
      unitPosCube n ×ˢ Set.univ
    let S := C ∩ mixedIntLattice n 0
    IsConvexBody C ∧
      (mixedIntMeasure n 0).real S = (2 : ℝ) ^ n ∧
      (∀ y ∈ S, ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)),
        IsClosedHalfspace H ∧ y ∈ frontier H ∧
        (mixedIntMeasure n 0).real (S ∩ H) = 1 ∧
        (mixedIntMeasure n 0).real (S ∩ H) =
          (1 / (2 : ℝ) ^ n) * (mixedIntMeasure n 0).real S) ∧
      (∀ y ∈ S, mixedIntHalfspaceDepth S y = 1) ∧
      mixedIntCenterpoints S = S := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)) :=
    unitPosCube n ×ˢ Set.univ
  let S := C ∩ mixedIntLattice n 0
  have hC_body : IsConvexBody C := by
    refine ⟨(isConvexBody_unitPosCube n).convex.prod convex_univ,
      (isConvexBody_unitPosCube n).isCompact.prod isCompact_univ, ?_⟩
    rw [interior_prod_eq, interior_univ]
    obtain ⟨u₀, hu₀⟩ := (isConvexBody_unitPosCube n).nonempty_interior
    exact ⟨(u₀, 0), hu₀, trivial⟩
  let F : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ ({0, 1} : Finset ℤ)
  have hF_card : F.card = 2 ^ n := by
    simp [F, Fintype.card_piFinset]
  have hmem_S_iff : ∀ y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0),
      y ∈ S ↔ ∃ z ∈ F, y = (intEuclideanVec z, 0) := by
    intro ⟨u, x⟩
    simp only [S, C, F, mem_inter_iff, mem_prod, mem_unitPosCube_iff, mem_univ, and_true,
      mem_mixedIntLattice_iff, mem_intLattice_iff, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hu01, z, rfl⟩
      refine ⟨z, fun i ↦ ?_, rfl, Subsingleton.elim x 0⟩
      obtain ⟨h1, h2⟩ := Set.mem_Icc.mp (hu01 i)
      rw [intEuclideanVec_apply] at h1 h2
      have hz1 : (0 : ℤ) ≤ z i := by exact_mod_cast h1
      have hz2 : z i ≤ 1 := by exact_mod_cast h2
      omega
    · rintro ⟨z, hz, rfl, rfl⟩
      refine ⟨fun i ↦ ?_, z, rfl⟩
      rcases hz i with h0 | h1
      · simp [h0]
      · simp [h1]
  have hmeas_S : (mixedIntMeasure n 0).real S = (2 : ℝ) ^ n := by
    have hfinS : mixedIntMeasure n 0 S ≠ ⊤ :=
      mixedIntMeasure_ne_top_of_isBounded (hC_body.isBounded.subset inter_subset_left)
    rw [mixedIntMeasure_real_eq_sum_finset F _ hfinS]
    · have hterm : ∀ z ∈ F,
          MeasureTheory.volume.real (Prod.mk (intEuclideanVec z) ⁻¹' S) = 1 := by
        intro z hz
        have hpre : Prod.mk (intEuclideanVec z) ⁻¹' S =
            (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
          ext x
          simp only [mem_preimage, mem_univ, iff_true]
          exact (hmem_S_iff _).mpr ⟨z, hz, Prod.ext rfl (Subsingleton.elim x 0)⟩
        rw [hpre, measureReal_def, volume_unit_zero, ENNReal.toReal_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hF_card,
        Nat.cast_pow, Nat.cast_ofNat]
    · intro z hz
      ext x
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hmem
      obtain ⟨z', hz', heq⟩ := (hmem_S_iff _).mp hmem
      have hzz' : z = z' := intEuclideanVec_injective (congrArg Prod.fst heq)
      exact hz (hzz' ▸ hz')
  have hsingle : ∀ y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0),
      (mixedIntMeasure n 0).real ({y} : Set _) = if y.1 ∈ intLattice n then 1 else 0 := by
    intro ⟨u, x⟩
    split_ifs with huL
    · rcases mem_intLattice_iff.mp huL with ⟨z₀, rfl⟩
      have hfin1 : mixedIntMeasure n 0
          ({(intEuclideanVec z₀, x)} : Set _) ≠ ⊤ :=
        mixedIntMeasure_ne_top_of_isBounded Bornology.isBounded_singleton
      rw [mixedIntMeasure_real_eq_sum_finset ({z₀} : Finset (Fin n → ℤ)) _ hfin1]
      · simp only [Finset.sum_singleton]
        have hpre : Prod.mk (intEuclideanVec z₀) ⁻¹'
            ({(intEuclideanVec z₀, x)} : Set _) =
            (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
          ext w
          simp [Subsingleton.elim w x]
        rw [hpre, measureReal_def, volume_unit_zero, ENNReal.toReal_one]
      · intro z hz
        rw [Finset.mem_singleton] at hz
        ext w
        simp [intEuclideanVec_inj, hz]
    · have hempty : ({(u, x)} : Set _) ∩ mixedIntLattice n 0 = ∅ := by
        ext w
        simp only [mem_inter_iff, mem_singleton_iff, mem_mixedIntLattice_iff,
          mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact huL
      rw [← mixedIntMeasure_real_inter_mixedIntLattice, hempty, measureReal_empty]
  have hsharp : ∀ y ∈ S, ∃ H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)),
      IsClosedHalfspace H ∧ y ∈ frontier H ∧
      (mixedIntMeasure n 0).real (S ∩ H) = 1 ∧
      (mixedIntMeasure n 0).real (S ∩ H) =
        (1 / (2 : ℝ) ^ n) * (mixedIntMeasure n 0).real S := by
    intro y hyS
    obtain ⟨z₀, hz₀F, rfl⟩ := (hmem_S_iff y).mp hyS
    have hz₀_01 : ∀ i, z₀ i = 0 ∨ z₀ i = 1 := by
      intro i
      have hi := Fintype.mem_piFinset.mp hz₀F i
      simpa using hi
    let s : Fin n → ℝ := fun i ↦ if z₀ i = 1 then 1 else -1
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)) :=
      ∑ i : Fin n, s i • ((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 0))))
    have hf_apply : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0),
        f w = ∑ i : Fin n, s i * w.1 i := by
      intro w
      simp [f, sum_apply, smul_eq_mul]
    have hf_ne : f ≠ 0 := by
      intro h0
      let i₀ : Fin n := ⟨0, hn⟩
      let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
      have hval := DFunLike.congr_fun h0 (e₀, 0)
      rw [hf_apply, zero_apply, Finset.sum_eq_single i₀] at hval
      · simp only [e₀, Pi.single_eq_same, mul_one, s] at hval
        split_ifs at hval <;> norm_num at hval
      · intro i _ hi
        simp [e₀, Pi.single_eq_of_ne hi]
      · intro hi
        exact (hi (Finset.mem_univ i₀)).elim
    let H : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 0)) :=
      {w | f (intEuclideanVec z₀, 0) ≤ f w}
    have hH : IsClosedHalfspace H := isClosedHalfspace_setOf_le hf_ne _
    have hyfr : (intEuclideanVec z₀, (0 : EuclideanSpace ℝ (Fin 0))) ∈ frontier H := by
      rw [frontier_setOf_le hf_ne _]
      rfl
    have hinter_eq : S ∩ H = {(intEuclideanVec z₀, (0 : EuclideanSpace ℝ (Fin 0)))} := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hwS, hwH⟩
        obtain ⟨z, hzF, rfl⟩ := (hmem_S_iff w).mp hwS
        have hz_01 : ∀ i, z i = 0 ∨ z i = 1 := by
          intro i
          simpa using Fintype.mem_piFinset.mp hzF i
        have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            s i * (z i : ℝ) ≤ s i * (z₀ i : ℝ) := by
          intro i _
          rcases hz₀_01 i with h0 | h1
          · rcases hz_01 i with g0 | g1
            · simp [s, h0, g0]
            · simp [s, h0, g1]
          · rcases hz_01 i with g0 | g1
            · simp [s, h1, g0]
            · simp [s, h1, g1]
        have hsum_ge : ∑ i : Fin n, s i * (z₀ i : ℝ) ≤ ∑ i : Fin n, s i * (z i : ℝ) := by
          simpa [H, hf_apply] using hwH
        have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            s i * (z i : ℝ) = s i * (z₀ i : ℝ) :=
          (Finset.sum_eq_sum_iff_of_le hterm_le).mp
            (le_antisymm (Finset.sum_le_sum hterm_le) hsum_ge)
        have hzz₀ : z = z₀ := by
          ext i
          have hi := hterm_eq i (Finset.mem_univ i)
          rcases hz₀_01 i with h0 | h1
          · rcases hz_01 i with g0 | g1
            · rw [g0, h0]
            · simp [s, h0, g1] at hi
          · rcases hz_01 i with g0 | g1
            · simp [s, h1, g0] at hi
            · rw [g1, h1]
        rw [hzz₀]
      · rintro rfl
        refine ⟨hyS, ?_⟩
        change f (intEuclideanVec z₀, 0) ≤ f (intEuclideanVec z₀, 0)
        exact le_rfl
    have hvol1 : (mixedIntMeasure n 0).real (S ∩ H) = 1 := by
      rw [hinter_eq, hsingle]
      simp [mem_intLattice_iff]
    refine ⟨H, hH, hyfr, hvol1, ?_⟩
    rw [hvol1, hmeas_S]
    have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [hpow]
  have hdepth : ∀ y ∈ S, mixedIntHalfspaceDepth S y = 1 := by
    intro y hyS
    obtain ⟨H, hH, hyfr, hvol1, _⟩ := hsharp y hyS
    have hyH : y ∈ H := (frontier_subset_iff_isClosed.mpr hH.isClosed) hyfr
    apply le_antisymm
    · rw [← hvol1]
      exact mixedIntHalfspaceDepth_le_of_isClosedHalfspace S hH hyH
    · have hnd : 1 ≤ n + 0 := by omega
      refine le_mixedIntHalfspaceDepth hnd fun H' _ hyH' ↦ ?_
      have hsub1 : ({y} : Set _) ⊆ S ∩ H' := singleton_subset_iff.mpr ⟨hyS, hyH'⟩
      have hfin' : mixedIntMeasure n 0 (S ∩ H') ≠ ⊤ :=
        mixedIntMeasure_ne_top_of_isBounded
          ((hC_body.isBounded.subset inter_subset_left).subset inter_subset_left)
      have hyL : y.1 ∈ intLattice n := mem_mixedIntLattice_iff.mp hyS.2
      have h1_eq : (mixedIntMeasure n 0).real ({y} : Set _) = 1 := by
        rw [hsingle, ite_eq_left_iff.mpr (fun h ↦ (h hyL).elim)]
      rw [← h1_eq]
      exact measureReal_mono hsub1 hfin'
  refine ⟨hC_body, hmeas_S, hsharp, hdepth, ?_⟩
  ext y
  simp only [mem_mixedIntCenterpoints_iff, and_iff_left_iff_imp]
  intro hyS z hzS
  rw [hdepth z hzS, hdepth y hyS]

end BaseCasesAndSharpness

end PaperLib.Convex
