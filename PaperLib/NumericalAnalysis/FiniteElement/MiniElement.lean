/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood

/-!
# General-Degree Taylor–Hood Spaces, Cubic Triangle Bubbles, and the Mini Finite Element

Under standard Lean axioms, this module develops reusable finite element infrastructure on
`Vec2 = EuclideanSpace ℝ (Fin 2)` extending `PaperLib.NumericalAnalysis.FiniteElement.TaylorHood`
and `PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice`:

* General-degree conforming Taylor–Hood `P_{k+1}`–`P_k` velocity and pressure submodules
  (`PaperLib.FiniteElement.TaylorHood.taylorHoodVelocitySubmoduleDeg`,
  `PaperLib.FiniteElement.TaylorHood.taylorHoodPressureSubmoduleDeg`), monotone in `k` and
  recovering `taylorHoodVelocitySubmodule` and `taylorHoodPressureSubmodule` at `k = 1`.
* Canonical barycentric coordinates (`PaperLib.FiniteElement.TaylorHood.triangleBaryCoord`) and the
  cubic interior bubble (`PaperLib.FiniteElement.TaylorHood.triangleBubble`) on any nondegenerate
  planar affine triangle `T : Affine.Triangle ℝ Vec2`, including polynomial membership, continuity,
  Kronecker vertex evaluation, convex-hull and interior characterizations, vanishing on all three
  edges and the topological frontier, nonnegativity on `T.closedInterior`, and barycenter value
  `1 / 27`.
* The local bubble-enriched Mini-element space `P_{1,b}(T) = P_1 ⊕ ℝ · b_T`
  (`PaperLib.FiniteElement.TaylorHood.miniLocalSubmodule`) of exact dimension `4`, the global
  conforming scalar and vector Mini-element spaces
  (`PaperLib.FiniteElement.TaylorHood.miniScalarFESubmodule`,
  `PaperLib.FiniteElement.TaylorHood.miniVelocitySubmodule`) sandwiched between `P_1` and `P_3`, and
  the globally continuous zero-extended local bubble
  (`PaperLib.FiniteElement.TaylorHood.localBubbleExt`) belonging to `miniScalarFESubmodule` on any
  conforming triangulation while lying outside `P_1` (strictly separating `P_1 < P_{1,b}`).

## Main definitions

* `PaperLib.FiniteElement.TaylorHood.taylorHoodVelocitySubmoduleDeg`: degree-`(k + 1)`
  conforming Taylor–Hood velocity space.
* `PaperLib.FiniteElement.TaylorHood.taylorHoodPressureSubmoduleDeg`: degree-`k` conforming
  Taylor–Hood pressure space.
* `PaperLib.FiniteElement.TaylorHood.triangleBaryCoord`: canonical barycentric coordinates on a
  planar affine triangle `T`.
* `PaperLib.FiniteElement.TaylorHood.triangleBubble`: cubic interior triangle bubble `b_T`.
* `PaperLib.FiniteElement.TaylorHood.miniLocalSubmodule`: local bubble-enriched space `P_{1,b}(T)`.
* `PaperLib.FiniteElement.TaylorHood.meshCells`: closed triangle cell set induced by a finite
  triangular mesh.
* `PaperLib.FiniteElement.TaylorHood.miniScalarFESubmodule`: global conforming scalar Mini-element
  space `P_{1,b}(D, mesh)`.
* `PaperLib.FiniteElement.TaylorHood.miniVelocitySubmodule`: global conforming vector Mini-element
  velocity space `Vʰ_{1,b}(D, mesh)`.
* `PaperLib.FiniteElement.TaylorHood.localBubbleExt`: zero-extended globally continuous local
  cubic bubble.

## Main results

* `PaperLib.FiniteElement.TaylorHood.taylorHoodVelocitySubmoduleDeg_mono`,
  `PaperLib.FiniteElement.TaylorHood.taylorHoodPressureSubmoduleDeg_mono`,
  `PaperLib.FiniteElement.TaylorHood.taylorHoodVelocitySubmoduleDeg_one_eq`,
  `PaperLib.FiniteElement.TaylorHood.taylorHoodPressureSubmoduleDeg_one_eq`: monotonicity and
  `k = 1` specialization of general-degree Taylor–Hood spaces.
* `PaperLib.FiniteElement.TaylorHood.triangleBaryCoord_mem_polyFunSubmodule`,
  `PaperLib.FiniteElement.TaylorHood.continuous_triangleBaryCoord`,
  `PaperLib.FiniteElement.TaylorHood.sum_triangleBaryCoord_eq_one`,
  `PaperLib.FiniteElement.TaylorHood.triangleBaryCoord_point`,
  `PaperLib.FiniteElement.TaylorHood.sum_triangleBaryCoord_smul_point`,
  `PaperLib.FiniteElement.TaylorHood.mem_closedInterior_iff_triangleBaryCoord_nonneg`,
  `PaperLib.FiniteElement.TaylorHood.mem_interior_closedInterior_iff_triangleBaryCoord_pos`,
  `PaperLib.FiniteElement.TaylorHood.triangleBaryCoord_eq_zero_of_mem_edge`,
  `PaperLib.FiniteElement.TaylorHood.exists_triangleBaryCoord_eq_zero_of_mem_frontier`: affine
  polynomial, partition-of-unity, and geometric characterizations of `triangleBaryCoord`.
* `PaperLib.FiniteElement.TaylorHood.triangleBubble_mem_polyFunSubmodule`,
  `PaperLib.FiniteElement.TaylorHood.continuous_triangleBubble`,
  `PaperLib.FiniteElement.TaylorHood.triangleBubble_point`,
  `PaperLib.FiniteElement.TaylorHood.triangleBubble_eq_zero_of_mem_edge`,
  `PaperLib.FiniteElement.TaylorHood.triangleBubble_eq_zero_of_mem_frontier`,
  `PaperLib.FiniteElement.TaylorHood.triangleBubble_nonneg_of_mem_closedInterior`,
  `PaperLib.FiniteElement.TaylorHood.triangleBubble_barycenter`: polynomial, vanishing,
  nonnegativity, and barycenter properties of the cubic triangle bubble.
* `PaperLib.FiniteElement.TaylorHood.polyFunSubmodule_one_le_miniLocalSubmodule`,
  `PaperLib.FiniteElement.TaylorHood.miniLocalSubmodule_le_polyFunSubmodule_three`,
  `PaperLib.FiniteElement.TaylorHood.mem_miniLocalSubmodule_iff`,
  `PaperLib.FiniteElement.TaylorHood.triangleBubble_notMem_polyFunSubmodule_one`,
  `PaperLib.FiniteElement.TaylorHood.finrank_miniLocalSubmodule`: local Mini-element sandwiching
  and exact dimension `4`.
* `PaperLib.FiniteElement.TaylorHood.lagrangeFESubmodule_one_le_miniScalarFESubmodule`,
  `PaperLib.FiniteElement.TaylorHood.miniScalarFESubmodule_le_lagrangeFESubmodule_three`,
  `PaperLib.FiniteElement.TaylorHood.continuous_localBubbleExt`,
  `PaperLib.FiniteElement.TaylorHood.localBubbleExt_mem_miniScalarFESubmodule`,
  `PaperLib.FiniteElement.TaylorHood.localBubbleExt_notMem_lagrangeFESubmodule_one`,
  `PaperLib.FiniteElement.TaylorHood.lagrangeFESubmodule_one_lt_miniScalarFESubmodule`: global
  conforming Mini-element embedding and strict enrichment over `P_1`.

## References

* D. N. Arnold, F. Brezzi, and M. Fortin, *A stable finite element for the Stokes equations*,
  Calcolo **21** (1984), no. 4, 337–344, DOI: `10.1007/bf02576171`.
* C. Taylor and P. Hood, *A numerical solution of the Navier-Stokes equations using the finite
  element technique*, Computers & Fluids **1** (1973), no. 1, 73–100,
  DOI: `10.1016/0045-7930(73)90027-3`.
* D. Boffi, *Three-dimensional finite element methods for the Stokes problem*, SIAM Journal on
  Numerical Analysis **34** (1997), no. 2, 664–670, DOI: `10.1137/s0036142994270193`.
* D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer Series in Computational Mathematics **44**, Springer, Heidelberg, 2013,
  ISBN: `978-3-642-36518-8`, DOI: `10.1007/978-3-642-36519-5`.
* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier-Stokes Equations*,
  Springer Series in Computational Mathematics **5**, Springer, Berlin, 1986,
  ISBN: `978-3-642-61623-5`, DOI: `10.1007/978-3-642-61623-5`.

## Tags

finite element, Mini element, Taylor-Hood, barycentric coordinates, bubble function
-/

public section

namespace PaperLib.FiniteElement.TaylorHood

/-! ### 1. General-Degree Taylor–Hood (`P_{k+1}`–`P_k`) Submodules -/

section GeneralTaylorHood

variable (D : Set Vec2) (cells : Set (Set Vec2))

/-- General-degree Taylor–Hood `P_{k+1}` conforming velocity finite element submodule `Vʰ_k`. -/
@[expose]
noncomputable def taylorHoodVelocitySubmoduleDeg (k : ℕ) : Submodule ℝ (Vec2 → Vec2) where
  carrier := {v | (fun x ↦ v x 0) ∈ lagrangeFESubmodule D cells (k + 1) ∧
    (fun x ↦ v x 1) ∈ lagrangeFESubmodule D cells (k + 1)}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun {_ _} ⟨h₁₀, h₁₁⟩ ⟨h₂₀, h₂₁⟩ ↦
    ⟨Submodule.add_mem _ h₁₀ h₂₀, Submodule.add_mem _ h₁₁ h₂₁⟩
  smul_mem' := fun c {_} ⟨h₀, h₁⟩ ↦ ⟨Submodule.smul_mem _ c h₀, Submodule.smul_mem _ c h₁⟩

/-- General-degree Taylor–Hood `P_k` conforming pressure finite element submodule `Qʰ_k`. -/
@[expose]
noncomputable def taylorHoodPressureSubmoduleDeg (k : ℕ) : Submodule ℝ (Vec2 → ℝ) :=
  lagrangeFESubmodule D cells k

/-- Definitional unfolding of `taylorHoodPressureSubmoduleDeg`. -/
theorem taylorHoodPressureSubmoduleDeg_def (k : ℕ) :
    taylorHoodPressureSubmoduleDeg D cells k = lagrangeFESubmodule D cells k := rfl

/-- Monotonicity of `taylorHoodVelocitySubmoduleDeg D cells` in the pressure degree `k`. -/
theorem taylorHoodVelocitySubmoduleDeg_mono :
    Monotone (taylorHoodVelocitySubmoduleDeg D cells) :=
  fun _ _ h _ ⟨h₀, h₁⟩ ↦
    ⟨lagrangeFESubmodule_mono D cells (Nat.add_le_add_right h 1) h₀,
     lagrangeFESubmodule_mono D cells (Nat.add_le_add_right h 1) h₁⟩

/-- Monotonicity of `taylorHoodPressureSubmoduleDeg D cells` in the pressure degree `k`. -/
theorem taylorHoodPressureSubmoduleDeg_mono :
    Monotone (taylorHoodPressureSubmoduleDeg D cells) :=
  lagrangeFESubmodule_mono D cells

/-- Every degree-`k` Taylor–Hood pressure lies in the degree-`(k + 1)` scalar velocity-component
space. -/
theorem taylorHoodPressureSubmoduleDeg_le_velocity_coord (k : ℕ) :
    taylorHoodPressureSubmoduleDeg D cells k ≤ lagrangeFESubmodule D cells (k + 1) :=
  lagrangeFESubmodule_mono D cells (Nat.le_succ k)

end GeneralTaylorHood

/-- Membership characterization for `taylorHoodVelocitySubmoduleDeg`. -/
theorem mem_taylorHoodVelocitySubmoduleDeg_iff {D : Set Vec2}
    {cells : Set (Set Vec2)} {k : ℕ} {v : Vec2 → Vec2} :
    v ∈ taylorHoodVelocitySubmoduleDeg D cells k ↔
      (fun x ↦ v x 0) ∈ lagrangeFESubmodule D cells (k + 1) ∧
      (fun x ↦ v x 1) ∈ lagrangeFESubmodule D cells (k + 1) := Iff.rfl

/-- First-component projection for membership in `taylorHoodVelocitySubmoduleDeg`. -/
theorem taylorHoodVelocitySubmoduleDeg_fst {D : Set Vec2}
    {cells : Set (Set Vec2)} {k : ℕ} {v : Vec2 → Vec2}
    (hv : v ∈ taylorHoodVelocitySubmoduleDeg D cells k) :
    (fun x ↦ v x 0) ∈ lagrangeFESubmodule D cells (k + 1) := hv.1

/-- Second-component projection for membership in `taylorHoodVelocitySubmoduleDeg`. -/
theorem taylorHoodVelocitySubmoduleDeg_snd {D : Set Vec2}
    {cells : Set (Set Vec2)} {k : ℕ} {v : Vec2 → Vec2}
    (hv : v ∈ taylorHoodVelocitySubmoduleDeg D cells k) :
    (fun x ↦ v x 1) ∈ lagrangeFESubmodule D cells (k + 1) := hv.2

/-- Membership characterization for `taylorHoodPressureSubmoduleDeg`. -/
theorem mem_taylorHoodPressureSubmoduleDeg_iff {D : Set Vec2}
    {cells : Set (Set Vec2)} {k : ℕ} {q : Vec2 → ℝ} :
    q ∈ taylorHoodPressureSubmoduleDeg D cells k ↔ q ∈ lagrangeFESubmodule D cells k := Iff.rfl

/-- At `k = 1`, `taylorHoodVelocitySubmoduleDeg` coincides with `taylorHoodVelocitySubmodule`. -/
theorem taylorHoodVelocitySubmoduleDeg_one_eq (D : Set Vec2) (cells : Set (Set Vec2)) :
    taylorHoodVelocitySubmoduleDeg D cells 1 = taylorHoodVelocitySubmodule D cells := by
  ext v; simp [mem_taylorHoodVelocitySubmoduleDeg_iff, mem_taylorHoodVelocitySubmodule_iff]

/-- At `k = 1`, `taylorHoodPressureSubmoduleDeg` coincides with `taylorHoodPressureSubmodule`. -/
theorem taylorHoodPressureSubmoduleDeg_one_eq (D : Set Vec2) (cells : Set (Set Vec2)) :
    taylorHoodPressureSubmoduleDeg D cells 1 = taylorHoodPressureSubmodule D cells := by
  ext q; simp [mem_taylorHoodPressureSubmoduleDeg_iff]

/-! ### 2. Barycentric Coordinates and Cubic Triangle Bubble Function -/

section TriangleBarycentricAndBubble

/-- Canonical barycentric coordinate `λ_i : Vec2 → ℝ` on a planar affine triangle `T`, defined via
the inverse reference-simplex chart `y := (T.refAffineEquiv _).symm x` by
`0 ↦ y 0`, `1 ↦ y 1`, and `2 ↦ 1 - y 0 - y 1`. -/
@[expose]
noncomputable def triangleBaryCoord (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (x : Vec2) : ℝ :=
  let y := (T.refAffineEquiv finrank_euclideanSpace_fin).symm x
  ![y 0, y 1, 1 - y 0 - y 1] i

/-- Definitional unfolding of `triangleBaryCoord`. -/
theorem triangleBaryCoord_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (x : Vec2) :
    triangleBaryCoord T i x =
      let y := (T.refAffineEquiv finrank_euclideanSpace_fin).symm x
      ![y 0, y 1, 1 - y 0 - y 1] i := rfl

/-- Explicit coordinate formula for `triangleBaryCoord T 0`. -/
theorem triangleBaryCoord_zero (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    triangleBaryCoord T 0 x = (T.refAffineEquiv finrank_euclideanSpace_fin).symm x 0 := rfl

/-- Explicit coordinate formula for `triangleBaryCoord T 1`. -/
theorem triangleBaryCoord_one (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    triangleBaryCoord T 1 x = (T.refAffineEquiv finrank_euclideanSpace_fin).symm x 1 := rfl

/-- Explicit coordinate formula for `triangleBaryCoord T 2`. -/
theorem triangleBaryCoord_two (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    triangleBaryCoord T 2 x =
      1 - (T.refAffineEquiv finrank_euclideanSpace_fin).symm x 0 -
        (T.refAffineEquiv finrank_euclideanSpace_fin).symm x 1 := rfl

private lemma totalDegree_one_sub_X0_sub_X1 :
    (1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  have hneg : ∀ j : Fin 2, (-MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    fun j ↦ by
      rw [show (-MvPolynomial.X j : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.C (-1) * MvPolynomial.X j by simp]
      exact (MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X j).le
  have h1 : (1 - MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans <| max_le
      (by rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1) (hneg 0)
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans <| max_le h1 (hneg 1)

/-- Every barycentric coordinate of `T` is an affine polynomial in `Module.polyFunSubmodule Vec2 1`.
-/
theorem triangleBaryCoord_mem_polyFunSubmodule (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleBaryCoord T i ∈ Module.polyFunSubmodule Vec2 1 := by
  rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv
    (T.refAffineEquiv finrank_euclideanSpace_fin).symm]
  fin_cases i
  · exact ⟨MvPolynomial.X 0,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (MvPolynomial.totalDegree_X 0).le,
      fun x ↦ by simp [triangleBaryCoord_zero]⟩
  · exact ⟨MvPolynomial.X 1,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (MvPolynomial.totalDegree_X 1).le,
      fun x ↦ by simp [triangleBaryCoord_one]⟩
  · exact ⟨1 - MvPolynomial.X 0 - MvPolynomial.X 1,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr totalDegree_one_sub_X0_sub_X1,
      fun x ↦ by simp [triangleBaryCoord_two]⟩

/-- Every barycentric coordinate `triangleBaryCoord T i` is globally continuous on `Vec2`. -/
@[fun_prop]
theorem continuous_triangleBaryCoord (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    Continuous (triangleBaryCoord T i) :=
  continuous_of_mem_polyFunSubmodule (triangleBaryCoord_mem_polyFunSubmodule T i)

/-- Partition of unity: the three barycentric coordinates of `T` sum to `1` everywhere. -/
theorem sum_triangleBaryCoord_eq_one (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    ∑ i : Fin 3, triangleBaryCoord T i x = 1 := by
  rw [Fin.sum_univ_three, triangleBaryCoord_zero, triangleBaryCoord_one, triangleBaryCoord_two]
  ring

/-- Affine reproduction: every point `x : Vec2` is the barycentric combination of the vertices of
`T` with weights `triangleBaryCoord T i x`. -/
theorem sum_triangleBaryCoord_smul_point (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    ∑ i : Fin 3, triangleBaryCoord T i x • T.points i = x := by
  set y := (T.refAffineEquiv finrank_euclideanSpace_fin).symm x
  have hrep := T.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin y
  rw [AffineEquiv.apply_symm_apply] at hrep
  simp_rw [Fin.sum_univ_two] at hrep
  rw [Fin.sum_univ_three, triangleBaryCoord_zero, triangleBaryCoord_one, triangleBaryCoord_two]
  change y 0 • T.points 0 + y 1 • T.points 1 + (1 - y 0 - y 1) • T.points 2 = x
  rw [hrep]
  have hsub : 1 - (y 0 + y 1) = 1 - y 0 - y 1 := by ring
  change y 0 • T.points 0 + y 1 • T.points 1 + (1 - y 0 - y 1) • T.points 2 =
    (1 - (y 0 + y 1)) • T.points 2 + (y 0 • T.points 0 + y 1 • T.points 1)
  rw [hsub]; abel

/-- Uniqueness of barycentric coordinates: if weights `w : Fin 3 → ℝ` sum to `1` and satisfy
`∑ i, w i • T.points i = x`, then `triangleBaryCoord T i x = w i` for all `i : Fin 3`. -/
theorem triangleBaryCoord_eq_of_sum_eq_one_of_sum_smul_eq (T : Affine.Triangle ℝ Vec2)
    {w : Fin 3 → ℝ} {x : Vec2} (hsum : ∑ i : Fin 3, w i = 1)
    (hcomb : ∑ i : Fin 3, w i • T.points i = x) (i : Fin 3) :
    triangleBaryCoord T i x = w i := by
  have hsum3 : w 0 + w 1 + w 2 = 1 := by rwa [Fin.sum_univ_three] at hsum
  have heq : T.refAffineEquiv finrank_euclideanSpace_fin ![w 0, w 1] = x := by
    rw [T.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin, ← hcomb,
      Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_two]
    have hw2 : 1 - (w 0 + w 1) = w 2 := by linarith
    change (1 - (w 0 + w 1)) • T.points 2 + (w 0 • T.points 0 + w 1 • T.points 1) =
      w 0 • T.points 0 + w 1 • T.points 1 + w 2 • T.points 2
    rw [hw2]; abel
  have hsymm : (T.refAffineEquiv finrank_euclideanSpace_fin).symm x = ![w 0, w 1] :=
    (AffineEquiv.symm_apply_eq _).mpr heq.symm
  match i with
  | ⟨0, _⟩ => rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, triangleBaryCoord_zero, hsymm]; rfl
  | ⟨1, _⟩ => rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, triangleBaryCoord_one, hsymm]; rfl
  | ⟨2, _⟩ =>
    rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, triangleBaryCoord_two, hsymm]
    change 1 - w 0 - w 1 = w 2; linarith

/-- Kronecker vertex property: `triangleBaryCoord T i (T.points j) = δ_{i, j}`. -/
@[simp, grind =] theorem triangleBaryCoord_point (T : Affine.Triangle ℝ Vec2) (i j : Fin 3) :
    triangleBaryCoord T i (T.points j) = if i = j then 1 else 0 := by
  refine triangleBaryCoord_eq_of_sum_eq_one_of_sum_smul_eq T
    (w := fun k : Fin 3 ↦ if k = j then 1 else 0) ?_ ?_ i
  · simp
  · simp

/-- Characterization of the closed triangle `T.closedInterior` by nonnegativity of all three
barycentric coordinates. -/
theorem mem_closedInterior_iff_triangleBaryCoord_nonneg (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    x ∈ T.closedInterior ↔ ∀ i : Fin 3, 0 ≤ triangleBaryCoord T i x := by
  constructor
  · intro hx i
    rw [← T.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hx
    classical
    let w' : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hw'_nn : ∀ k : Fin 3, 0 ≤ w' k := fun k ↦ by
      by_cases hk : k ∈ s <;> simp [w', hk, hw_nn]
    have hw'_sum : ∑ k : Fin 3, w' k = 1 := by simpa [w', Finset.sum_ite_mem] using hw_sum
    have hw'_comb : ∑ k : Fin 3, w' k • T.points k = x := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination s T.points w hw_sum]
      simp [w', ite_smul, Finset.sum_ite_mem]
    rw [triangleBaryCoord_eq_of_sum_eq_one_of_sum_smul_eq T hw'_sum hw'_comb i]
    exact hw'_nn i
  · intro hnn
    have hsum := sum_triangleBaryCoord_eq_one T x
    rw [← sum_triangleBaryCoord_smul_point T x,
      ← Finset.affineCombination_eq_linear_combination Finset.univ T.points _ hsum,
      T.affineCombination_mem_closedInterior_iff hsum]
    exact fun i ↦
      ⟨hnn i, (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hsum.le⟩

/-- Every barycentric coordinate is nonnegative on `T.closedInterior`. -/
theorem triangleBaryCoord_nonneg_of_mem_closedInterior (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ T.closedInterior) (i : Fin 3) : 0 ≤ triangleBaryCoord T i x :=
  (mem_closedInterior_iff_triangleBaryCoord_nonneg T x).mp hx i

/-- Every barycentric coordinate is at most `1` on `T.closedInterior`. -/
theorem triangleBaryCoord_le_one_of_mem_closedInterior (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ T.closedInterior) (i : Fin 3) : triangleBaryCoord T i x ≤ 1 := by
  have hle : triangleBaryCoord T i x ≤ ∑ j : Fin 3, triangleBaryCoord T j x :=
    Finset.single_le_sum (fun j _ ↦ triangleBaryCoord_nonneg_of_mem_closedInterior T hx j)
      (Finset.mem_univ i)
  exact hle.trans (sum_triangleBaryCoord_eq_one T x).le

/-- Characterization of the topological interior of `T.closedInterior` by strict positivity of all
three barycentric coordinates. -/
theorem mem_interior_closedInterior_iff_triangleBaryCoord_pos (T : Affine.Triangle ℝ Vec2)
    (x : Vec2) :
    x ∈ interior T.closedInterior ↔ ∀ i : Fin 3, 0 < triangleBaryCoord T i x := by
  constructor
  · intro hx i
    let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hij : i ≠ j := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp only [j] at hval; omega
    have hcont : Continuous (fun t : ℝ ↦ x - t • (T.points i - T.points j)) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ x - t • (T.points i - T.points j)) ⁻¹'
        interior T.closedInterior := by simpa using hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hcont) 0 hmem0
    have hhalf_mem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
    have hx' : x - (r / 2) • (T.points i - T.points j) ∈ T.closedInterior :=
      interior_subset (hball hhalf_mem)
    let w : Fin 3 → ℝ := fun k ↦
      triangleBaryCoord T k x - (if k = i then r / 2 else 0) + (if k = j then r / 2 else 0)
    have hw_sum : ∑ k : Fin 3, w k = 1 := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, sum_triangleBaryCoord_eq_one T x]
      ring
    have hw_comb : ∑ k : Fin 3, w k • T.points k = x - (r / 2) • (T.points i - T.points j) := by
      simp only [w, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        sum_triangleBaryCoord_smul_point T x, smul_sub]
      abel
    have hnn := (mem_closedInterior_iff_triangleBaryCoord_nonneg T _).mp hx' i
    rw [triangleBaryCoord_eq_of_sum_eq_one_of_sum_smul_eq T hw_sum hw_comb i] at hnn
    have hwi : w i = triangleBaryCoord T i x - r / 2 := by simp [w, hij]
    linarith
  · intro hpos
    let U : Set Vec2 := ⋂ i : Fin 3, {z : Vec2 | 0 < triangleBaryCoord T i z}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_triangleBaryCoord T i)
    have hU_sub : U ⊆ T.closedInterior := fun z hz ↦
      (mem_closedInterior_iff_triangleBaryCoord_nonneg T z).mpr fun i ↦
        (Set.mem_iInter.mp hz i).le
    exact interior_maximal hU_sub hU_open (Set.mem_iInter.mpr hpos)

/-- Every barycentric coordinate is strictly positive on `interior T.closedInterior`. -/
theorem triangleBaryCoord_pos_of_mem_interior (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ interior T.closedInterior) (i : Fin 3) : 0 < triangleBaryCoord T i x :=
  (mem_interior_closedInterior_iff_triangleBaryCoord_pos T x).mp hx i

/-- Every barycentric coordinate `triangleBaryCoord T i` vanishes along the opposite edge
`segment ℝ (T.points j₁) (T.points j₂)` when `i ≠ j₁` and `i ≠ j₂`. -/
theorem triangleBaryCoord_eq_zero_of_mem_edge (T : Affine.Triangle ℝ Vec2) {i j₁ j₂ : Fin 3}
    (h₁ : i ≠ j₁) (h₂ : i ≠ j₂) {x : Vec2} (hx : x ∈ segment ℝ (T.points j₁) (T.points j₂)) :
    triangleBaryCoord T i x = 0 := by
  obtain ⟨a, b, _, _, hab, hcomb⟩ := hx
  let w : Fin 3 → ℝ := fun k ↦ (if k = j₁ then a else 0) + (if k = j₂ then b else 0)
  have hw_sum : ∑ k : Fin 3, w k = 1 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hab]
  have hw_comb : ∑ k : Fin 3, w k • T.points k = x := by
    simp only [w, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hcomb]
  rw [triangleBaryCoord_eq_of_sum_eq_one_of_sum_smul_eq T hw_sum hw_comb i]
  simp [w, h₁, h₂]

/-- At every point of the topological frontier `frontier T.closedInterior`, at least one barycentric
coordinate of `T` vanishes. -/
theorem exists_triangleBaryCoord_eq_zero_of_mem_frontier (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ frontier T.closedInterior) : ∃ i : Fin 3, triangleBaryCoord T i x = 0 := by
  have hx_mem : x ∈ T.closedInterior := by simpa [T.isClosed_closedInterior.closure_eq] using hx.1
  have hnn : ∀ i : Fin 3, 0 ≤ triangleBaryCoord T i x :=
    (mem_closedInterior_iff_triangleBaryCoord_nonneg T x).mp hx_mem
  have hnot_pos : ¬ ∀ i : Fin 3, 0 < triangleBaryCoord T i x :=
    mt (mem_interior_closedInterior_iff_triangleBaryCoord_pos T x).mpr hx.2
  push Not at hnot_pos
  obtain ⟨i, hi⟩ := hnot_pos
  exact ⟨i, le_antisymm hi (hnn i)⟩

/-- The cubic triangle bubble function `b_T(x) = λ_0(x) λ_1(x) λ_2(x)` on a planar affine triangle
`T : Affine.Triangle ℝ Vec2`. -/
@[expose]
noncomputable def triangleBubble (T : Affine.Triangle ℝ Vec2) (x : Vec2) : ℝ :=
  ∏ i : Fin 3, triangleBaryCoord T i x

/-- Definitional unfolding of `triangleBubble`. -/
theorem triangleBubble_def (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    triangleBubble T x = ∏ i : Fin 3, triangleBaryCoord T i x := rfl

/-- The cubic triangle bubble lies in `Module.polyFunSubmodule Vec2 3`. -/
theorem triangleBubble_mem_polyFunSubmodule (T : Affine.Triangle ℝ Vec2) :
    triangleBubble T ∈ Module.polyFunSubmodule Vec2 3 := by
  rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv
    (T.refAffineEquiv finrank_euclideanSpace_fin).symm]
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hdeg : (X0 * X1 * (1 - X0 - X1)).totalDegree ≤ 3 := by
    have h01 : (X0 * X1).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul X0 X1).trans <|
        Nat.add_le_add (MvPolynomial.totalDegree_X 0).le (MvPolynomial.totalDegree_X 1).le
    exact (MvPolynomial.totalDegree_mul (X0 * X1) (1 - X0 - X1)).trans <|
      Nat.add_le_add h01 totalDegree_one_sub_X0_sub_X1
  refine ⟨X0 * X1 * (1 - X0 - X1), (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr hdeg,
    fun x ↦ ?_⟩
  rw [triangleBubble_def, Fin.prod_univ_three, triangleBaryCoord_zero, triangleBaryCoord_one,
    triangleBaryCoord_two]
  simp [X0, X1]

/-- The cubic triangle bubble `triangleBubble T` is globally continuous on `Vec2`. -/
@[fun_prop]
theorem continuous_triangleBubble (T : Affine.Triangle ℝ Vec2) : Continuous (triangleBubble T) :=
  continuous_of_mem_polyFunSubmodule (triangleBubble_mem_polyFunSubmodule T)

/-- The cubic triangle bubble vanishes at every vertex of `T`. -/
@[simp, grind =] theorem triangleBubble_point (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleBubble T (T.points i) = 0 := by
  let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hji : j ≠ i := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only [j] at hval; omega
  rw [triangleBubble_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji])

/-- The cubic triangle bubble vanishes on all three closed edges of `T`. -/
theorem triangleBubble_eq_zero_of_mem_edge (T : Affine.Triangle ℝ Vec2) {i j : Fin 3}
    (hij : i ≠ j) {x : Vec2} (hx : x ∈ segment ℝ (T.points i) (T.points j)) :
    triangleBubble T x = 0 := by
  let k : Fin 3 := ⟨3 - i.val - j.val, by omega⟩
  have hki : k ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [k] at hv
    have hne : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
    omega
  have hkj : k ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [k] at hv
    have hne : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
    omega
  rw [triangleBubble_def]
  exact Finset.prod_eq_zero (Finset.mem_univ k)
    (triangleBaryCoord_eq_zero_of_mem_edge T hki hkj hx)

/-- The cubic triangle bubble vanishes everywhere on `frontier T.closedInterior`. -/
theorem triangleBubble_eq_zero_of_mem_frontier (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ frontier T.closedInterior) : triangleBubble T x = 0 := by
  obtain ⟨i, hi⟩ := exists_triangleBaryCoord_eq_zero_of_mem_frontier T hx
  rw [triangleBubble_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- The cubic triangle bubble is nonnegative on `T.closedInterior`. -/
theorem triangleBubble_nonneg_of_mem_closedInterior (T : Affine.Triangle ℝ Vec2) {x : Vec2}
    (hx : x ∈ T.closedInterior) : 0 ≤ triangleBubble T x := by
  rw [triangleBubble_def]
  exact Finset.prod_nonneg fun i _ ↦ (mem_closedInterior_iff_triangleBaryCoord_nonneg T x).mp hx i

/-- Every barycentric coordinate takes the value `1 / 3` at the barycenter of `T`. -/
theorem triangleBaryCoord_barycenter (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleBaryCoord T i (Finset.univ.centroid ℝ T.points) = 1 / 3 := by
  have hsum : ∑ _ : Fin 3, (1 / 3 : ℝ) = 1 := by rw [Fin.sum_univ_three]; norm_num
  have hcomb : ∑ k : Fin 3, (1 / 3 : ℝ) • T.points k = Finset.univ.centroid ℝ T.points := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ (by simp)]
    congr 1; ext k; norm_num [Finset.centroidWeights_apply]
  exact triangleBaryCoord_eq_of_sum_eq_one_of_sum_smul_eq T hsum hcomb i

/-- The cubic triangle bubble attains the value `1 / 27` at the barycenter of `T`. -/
theorem triangleBubble_barycenter (T : Affine.Triangle ℝ Vec2) :
    triangleBubble T (Finset.univ.centroid ℝ T.points) = 1 / 27 := by
  rw [triangleBubble_def, Fin.prod_univ_three, triangleBaryCoord_barycenter,
    triangleBaryCoord_barycenter, triangleBaryCoord_barycenter]
  norm_num

end TriangleBarycentricAndBubble

/-! ### 3. Local Bubble-Enriched Space `P_{1,b}(T)` and Global Mini-Element Spaces -/

section MiniElementSpaces

/-- Local Mini-element bubble-enriched polynomial space `P_{1,b}(T) = P_1(ℝ²) ⊔ (ℝ ∙ b_T)` on a
planar affine triangle `T`. -/
@[expose]
noncomputable def miniLocalSubmodule (T : Affine.Triangle ℝ Vec2) : Submodule ℝ (Vec2 → ℝ) :=
  Module.polyFunSubmodule Vec2 1 ⊔ Submodule.span ℝ {triangleBubble T}

/-- Definitional unfolding of `miniLocalSubmodule`. -/
theorem miniLocalSubmodule_def (T : Affine.Triangle ℝ Vec2) :
    miniLocalSubmodule T = Module.polyFunSubmodule Vec2 1 ⊔ Submodule.span ℝ {triangleBubble T} :=
  rfl

/-- Every global affine function lies in `miniLocalSubmodule T`. -/
theorem polyFunSubmodule_one_le_miniLocalSubmodule (T : Affine.Triangle ℝ Vec2) :
    Module.polyFunSubmodule Vec2 1 ≤ miniLocalSubmodule T := le_sup_left

/-- The cubic bubble `triangleBubble T` lies in `miniLocalSubmodule T`. -/
theorem triangleBubble_mem_miniLocalSubmodule (T : Affine.Triangle ℝ Vec2) :
    triangleBubble T ∈ miniLocalSubmodule T :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- The local Mini-element space `miniLocalSubmodule T` is contained in cubic polynomials `P_3`. -/
theorem miniLocalSubmodule_le_polyFunSubmodule_three (T : Affine.Triangle ℝ Vec2) :
    miniLocalSubmodule T ≤ Module.polyFunSubmodule Vec2 3 :=
  sup_le (Module.polyFunSubmodule_mono (by decide : 1 ≤ 3))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (triangleBubble_mem_polyFunSubmodule T)))

/-- Explicit decomposition of `miniLocalSubmodule T` into affine part plus scalar bubble multiple.
-/
theorem mem_miniLocalSubmodule_iff (T : Affine.Triangle ℝ Vec2) {f : Vec2 → ℝ} :
    f ∈ miniLocalSubmodule T ↔
      ∃ p ∈ Module.polyFunSubmodule Vec2 1, ∃ c : ℝ, f = p + c • triangleBubble T := by
  rw [miniLocalSubmodule_def, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
    exact ⟨p, hp, c, rfl⟩
  · rintro ⟨p, hp, c, rfl⟩
    exact ⟨p, hp, c • triangleBubble T, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩

private lemma principalNode_one_mem_range_points (T : Affine.Triangle ℝ Vec2)
    (α : MvPolynomial.PrincipalLattice 2 1) : ∃ j : Fin 3, T.principalNode α = T.points j := by
  have hsum : α.1 0 + α.1 1 ≤ 1 := by simpa [Fin.sum_univ_two] using α.2
  have hnode := T.refAffineEquiv_refSimplexNode finrank_euclideanSpace_fin (by decide : 0 < 1) α
  have hcoord : ∀ j : Fin 2, MvPolynomial.refSimplexNode α j = (α.1 j : ℝ) := fun j ↦ by
    rw [MvPolynomial.refSimplexNode_apply_of_pos (by decide : 0 < 1)]; simp
  have hcases : (α.1 0 = 0 ∧ α.1 1 = 0) ∨ (α.1 0 = 1 ∧ α.1 1 = 0) ∨ (α.1 0 = 0 ∧ α.1 1 = 1) := by
    omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨2, ?_⟩
    rw [← hnode, show MvPolynomial.refSimplexNode α = 0 from funext fun j ↦ by
      fin_cases j <;> simp [hcoord, h0, h1], T.refAffineEquiv_zero]; rfl
  · refine ⟨0, ?_⟩
    rw [← hnode, show MvPolynomial.refSimplexNode α = Pi.single 0 1 from funext fun j ↦ by
      fin_cases j <;> simp [hcoord, h0, h1], T.refAffineEquiv_single]; rfl
  · refine ⟨1, ?_⟩
    rw [← hnode, show MvPolynomial.refSimplexNode α = Pi.single 1 1 from funext fun j ↦ by
      fin_cases j <;> simp [hcoord, h0, h1], T.refAffineEquiv_single]; rfl

private lemma not_eqOn_triangleBubble_of_mem_polyFunSubmodule_one (T : Affine.Triangle ℝ Vec2)
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 1)
    (heq : Set.EqOn (triangleBubble T) p T.closedInterior) : False := by
  have hp_zero : ∀ α : MvPolynomial.PrincipalLattice 2 1, p (T.principalNode α) = 0 := fun α ↦ by
    obtain ⟨j, hj⟩ := principalNode_one_mem_range_points T α
    rw [hj, ← heq (T.point_mem_closedInterior j), triangleBubble_point]
  have hp0 : p = 0 := T.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero hp hp_zero
  have hbary_mem : Finset.univ.centroid ℝ T.points ∈ T.closedInterior :=
    (mem_closedInterior_iff_triangleBaryCoord_nonneg T _).mpr fun i ↦ by
      rw [triangleBaryCoord_barycenter]; norm_num
  have hval := heq hbary_mem
  rw [triangleBubble_barycenter, hp0, Pi.zero_apply] at hval
  norm_num at hval

/-- The cubic triangle bubble does not lie in the affine polynomial space `P_1(ℝ²)`. -/
theorem triangleBubble_notMem_polyFunSubmodule_one (T : Affine.Triangle ℝ Vec2) :
    triangleBubble T ∉ Module.polyFunSubmodule Vec2 1 := fun hmem ↦
  not_eqOn_triangleBubble_of_mem_polyFunSubmodule_one T hmem (Set.eqOn_refl _ _)

/-- The local Mini-element space `miniLocalSubmodule T` is finite-dimensional over `ℝ`. -/
instance instModuleFiniteMiniLocalSubmodule (T : Affine.Triangle ℝ Vec2) :
    Module.Finite ℝ (miniLocalSubmodule T) :=
  Module.Finite.of_injective
    (Submodule.inclusion (miniLocalSubmodule_le_polyFunSubmodule_three T))
    (Submodule.inclusion_injective _)

/-- Exact local dimension: `Module.finrank ℝ (miniLocalSubmodule T) = 4`. -/
theorem finrank_miniLocalSubmodule (T : Affine.Triangle ℝ Vec2) :
    Module.finrank ℝ (miniLocalSubmodule T) = 4 := by
  let P1 : Submodule ℝ (Vec2 → ℝ) := Module.polyFunSubmodule Vec2 1
  let B : Submodule ℝ (Vec2 → ℝ) := Submodule.span ℝ {triangleBubble T}
  have : Module.Finite ℝ B := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have hb_ne : triangleBubble T ≠ 0 := fun h0 ↦ by
    have hv := congrFun h0 (Finset.univ.centroid ℝ T.points)
    rw [triangleBubble_barycenter, Pi.zero_apply] at hv
    norm_num at hv
  have hinf : P1 ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨hfP1, hfB⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hfB
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hmem : triangleBubble T ∈ P1 := by
        have h := Submodule.smul_mem P1 c⁻¹ hfP1
        simpa [smul_smul, inv_mul_cancel₀ hc] using h
      exact triangleBubble_notMem_polyFunSubmodule_one T hmem
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P1 B
  have hP1 : Module.finrank ℝ P1 = 3 := by
    rw [show Module.finrank ℝ P1 = (Module.finrank ℝ Vec2 + 1).choose 1 from
      Module.finrank_polyFunSubmodule 1, finrank_euclideanSpace_fin]
    decide
  have hB : Module.finrank ℝ B = 1 := finrank_span_singleton hb_ne
  rw [miniLocalSubmodule_def]
  change Module.finrank ℝ (P1 ⊔ B : Submodule ℝ (Vec2 → ℝ)) = 4
  rw [hinf, finrank_bot, add_zero, hP1, hB] at hgrass
  exact hgrass

/-- Set of closed triangle cells `{T.closedInterior | T ∈ mesh}` induced by a finite triangular
mesh. -/
@[expose]
def meshCells (mesh : Finset (Affine.Triangle ℝ Vec2)) : Set (Set Vec2) :=
  {G | ∃ T ∈ mesh, G = T.closedInterior}

/-- Definitional unfolding of `meshCells`. -/
theorem meshCells_def (mesh : Finset (Affine.Triangle ℝ Vec2)) :
    meshCells mesh = {G | ∃ T ∈ mesh, G = T.closedInterior} := rfl

/-- Membership characterization for `meshCells`. -/
theorem mem_meshCells_iff {mesh : Finset (Affine.Triangle ℝ Vec2)} {G : Set Vec2} :
    G ∈ meshCells mesh ↔ ∃ T ∈ mesh, G = T.closedInterior := Iff.rfl

/-- Every triangle `T ∈ mesh` contributes `T.closedInterior` to `meshCells mesh`. -/
theorem mem_meshCells_closedInterior {mesh : Finset (Affine.Triangle ℝ Vec2)}
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) : T.closedInterior ∈ meshCells mesh :=
  ⟨T, hT, rfl⟩

section GlobalMiniSpaces

variable (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))

/-- Global conforming scalar Mini-element finite element submodule `P_{1,b}(mesh)` on `D ⊆ ℝ²`:
continuous on `closure D` and agreeing on each triangle `T ∈ mesh` with an element of
`miniLocalSubmodule T`. -/
@[expose]
noncomputable def miniScalarFESubmodule : Submodule ℝ (Vec2 → ℝ) where
  carrier := {q | ContinuousOn q (closure D) ∧
    ∀ T ∈ mesh, ∃ p ∈ miniLocalSubmodule T, Set.EqOn q p T.closedInterior}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun {_ _} ⟨hc₁, hp₁⟩ ⟨hc₂, hp₂⟩ ↦ ⟨hc₁.add hc₂, fun T hT ↦ by
    obtain ⟨p₁, hp₁_mem, hq₁⟩ := hp₁ T hT; obtain ⟨p₂, hp₂_mem, hq₂⟩ := hp₂ T hT
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁_mem hp₂_mem,
      fun _ hx ↦ congrArg₂ (· + ·) (hq₁ hx) (hq₂ hx)⟩⟩
  smul_mem' := fun c {_} ⟨hc, hp⟩ ↦ ⟨continuousOn_const.mul hc, fun T hT ↦ by
    obtain ⟨p, hp_mem, hq⟩ := hp T hT
    exact ⟨c • p, Submodule.smul_mem _ c hp_mem, fun _ hx ↦ congrArg (c * ·) (hq hx)⟩⟩

/-- Global conforming vector Mini-element velocity submodule `Vʰ_{1,b}` on `D ⊆ ℝ²`, with both
components in `miniScalarFESubmodule D mesh`. -/
@[expose]
noncomputable def miniVelocitySubmodule : Submodule ℝ (Vec2 → Vec2) where
  carrier := {v | (fun x ↦ v x 0) ∈ miniScalarFESubmodule D mesh ∧
    (fun x ↦ v x 1) ∈ miniScalarFESubmodule D mesh}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun {_ _} ⟨h₁₀, h₁₁⟩ ⟨h₂₀, h₂₁⟩ ↦
    ⟨Submodule.add_mem _ h₁₀ h₂₀, Submodule.add_mem _ h₁₁ h₂₁⟩
  smul_mem' := fun c {_} ⟨h₀, h₁⟩ ↦ ⟨Submodule.smul_mem _ c h₀, Submodule.smul_mem _ c h₁⟩

/-- Conforming `P_1` Lagrange functions embed into the scalar Mini-element space `P_{1,b}`. -/
theorem lagrangeFESubmodule_one_le_miniScalarFESubmodule :
    lagrangeFESubmodule D (meshCells mesh) 1 ≤ miniScalarFESubmodule D mesh :=
  fun _ ⟨hcont, hpoly⟩ ↦ ⟨hcont, fun T hT ↦ by
    obtain ⟨p, hp, hqp⟩ := hpoly T.closedInterior (mem_meshCells_closedInterior hT)
    exact ⟨p, polyFunSubmodule_one_le_miniLocalSubmodule T hp, hqp⟩⟩

/-- The scalar Mini-element space `P_{1,b}` embeds into the conforming `P_3` Lagrange space. -/
theorem miniScalarFESubmodule_le_lagrangeFESubmodule_three :
    miniScalarFESubmodule D mesh ≤ lagrangeFESubmodule D (meshCells mesh) 3 :=
  fun _ ⟨hcont, hmini⟩ ↦ ⟨hcont, fun _ ⟨T, hT, hG⟩ ↦ by
    obtain ⟨p, hp, hqp⟩ := hmini T hT
    exact ⟨p, miniLocalSubmodule_le_polyFunSubmodule_three T hp, hG ▸ hqp⟩⟩

end GlobalMiniSpaces

/-- Membership characterization for `miniScalarFESubmodule`. -/
theorem mem_miniScalarFESubmodule_iff {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {q : Vec2 → ℝ} :
    q ∈ miniScalarFESubmodule D mesh ↔ ContinuousOn q (closure D) ∧
      ∀ T ∈ mesh, ∃ p ∈ miniLocalSubmodule T, Set.EqOn q p T.closedInterior := Iff.rfl

/-- Every element of `miniScalarFESubmodule D mesh` is continuous on `closure D`. -/
theorem mem_miniScalarFESubmodule_continuousOn {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {q : Vec2 → ℝ}
    (hq : q ∈ miniScalarFESubmodule D mesh) : ContinuousOn q (closure D) := hq.1

/-- On each triangle `T ∈ mesh`, an element of `miniScalarFESubmodule D mesh` agrees on
`T.closedInterior` with some function in `miniLocalSubmodule T`. -/
theorem miniScalarFESubmodule_eqOn_local {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {q : Vec2 → ℝ}
    (hq : q ∈ miniScalarFESubmodule D mesh) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    ∃ p ∈ miniLocalSubmodule T, Set.EqOn q p T.closedInterior := hq.2 T hT

/-- Membership characterization for `miniVelocitySubmodule`. -/
theorem mem_miniVelocitySubmodule_iff {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {v : Vec2 → Vec2} :
    v ∈ miniVelocitySubmodule D mesh ↔
      (fun x ↦ v x 0) ∈ miniScalarFESubmodule D mesh ∧
      (fun x ↦ v x 1) ∈ miniScalarFESubmodule D mesh := Iff.rfl

/-- First-component projection for membership in `miniVelocitySubmodule`. -/
theorem miniVelocitySubmodule_fst {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {v : Vec2 → Vec2}
    (hv : v ∈ miniVelocitySubmodule D mesh) :
    (fun x ↦ v x 0) ∈ miniScalarFESubmodule D mesh := hv.1

/-- Second-component projection for membership in `miniVelocitySubmodule`. -/
theorem miniVelocitySubmodule_snd {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {v : Vec2 → Vec2}
    (hv : v ∈ miniVelocitySubmodule D mesh) :
    (fun x ↦ v x 1) ∈ miniScalarFESubmodule D mesh := hv.2

/-- Zero-extended local cubic bubble function `b_T^ext`: equals `triangleBubble T x` on
`T.closedInterior` and `0` outside `T.closedInterior`. -/
@[expose]
noncomputable def localBubbleExt (T : Affine.Triangle ℝ Vec2) (x : Vec2) : ℝ :=
  T.closedInterior.indicator (triangleBubble T) x

/-- Definitional unfolding of `localBubbleExt`. -/
theorem localBubbleExt_def (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    localBubbleExt T x = T.closedInterior.indicator (triangleBubble T) x := rfl

/-- On `T.closedInterior`, `localBubbleExt T` agrees with `triangleBubble T`. -/
@[simp] theorem localBubbleExt_of_mem {T : Affine.Triangle ℝ Vec2} {x : Vec2}
    (hx : x ∈ T.closedInterior) : localBubbleExt T x = triangleBubble T x :=
  Set.indicator_of_mem hx _

/-- Outside `T.closedInterior`, `localBubbleExt T` vanishes. -/
@[simp] theorem localBubbleExt_of_notMem {T : Affine.Triangle ℝ Vec2} {x : Vec2}
    (hx : x ∉ T.closedInterior) : localBubbleExt T x = 0 :=
  Set.indicator_of_notMem hx _

/-- The zero-extended local cubic bubble `localBubbleExt T` is globally continuous on `Vec2`,
obtained by gluing on the two closed sets `T.closedInterior` and `(interior T.closedInterior)ᶜ`
across `frontier T.closedInterior`. -/
@[fun_prop]
theorem continuous_localBubbleExt (T : Affine.Triangle ℝ Vec2) : Continuous (localBubbleExt T) := by
  have hs₁ : IsClosed T.closedInterior := T.isClosed_closedInterior
  have hs₂ : IsClosed (interior T.closedInterior)ᶜ := isOpen_interior.isClosed_compl
  have huniv : T.closedInterior ∪ (interior T.closedInterior)ᶜ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact (em (x ∈ interior T.closedInterior)).imp_left fun hx ↦ interior_subset hx
  have hc₁ : ContinuousOn (localBubbleExt T) T.closedInterior :=
    (continuous_triangleBubble T).continuousOn.congr fun _ hx ↦ localBubbleExt_of_mem hx
  have hc₂ : ContinuousOn (localBubbleExt T) (interior T.closedInterior)ᶜ :=
    continuousOn_const.congr fun x hx ↦ by
      by_cases hmem : x ∈ T.closedInterior
      · rw [localBubbleExt_of_mem hmem]
        exact triangleBubble_eq_zero_of_mem_frontier T ⟨subset_closure hmem, hx⟩
      · exact localBubbleExt_of_notMem hmem
  exact continuousOn_univ.mp (huniv ▸ hc₁.union_of_isClosed hc₂ hs₁ hs₂)

/-- On any conforming triangulation `IsConformingTriangulation2D D mesh`, the zero-extended cubic
bubble of any triangle `T ∈ mesh` belongs to `miniScalarFESubmodule D mesh`. -/
theorem localBubbleExt_mem_miniScalarFESubmodule {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hmesh : IsConformingTriangulation2D D mesh)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    localBubbleExt T ∈ miniScalarFESubmodule D mesh := by
  refine ⟨(continuous_localBubbleExt T).continuousOn, fun T' hT' ↦ ?_⟩
  by_cases hEq : T' = T
  · subst hEq
    exact ⟨triangleBubble T', triangleBubble_mem_miniLocalSubmodule T',
      fun _ hx ↦ localBubbleExt_of_mem hx⟩
  · refine ⟨0, Submodule.zero_mem _, fun x hx' ↦ ?_⟩
    by_cases hx : x ∈ T.closedInterior
    · rw [localBubbleExt_of_mem hx, Pi.zero_apply]
      have hx_inter : x ∈ T.closedInterior ∩ T'.closedInterior := ⟨hx, hx'⟩
      rcases hmesh.2.2 T hT T' hT' (Ne.symm hEq) with hemp | ⟨i, _, _, hpt⟩ |
          ⟨i₁, i₂, _, _, hi₁₂, _, _, _, hedge⟩
      · rw [hemp] at hx_inter; exact hx_inter.elim
      · rw [hpt, Set.mem_singleton_iff] at hx_inter
        rw [hx_inter, triangleBubble_point]
      · rw [hedge] at hx_inter
        exact triangleBubble_eq_zero_of_mem_edge T hi₁₂ hx_inter
    · exact localBubbleExt_of_notMem hx

/-- For any triangle `T ∈ mesh`, the zero-extended cubic bubble `localBubbleExt T` does not belong
to the conforming `P_1` Lagrange space on `meshCells mesh`. -/
theorem localBubbleExt_notMem_lagrangeFESubmodule_one (D : Set Vec2)
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    localBubbleExt T ∉ lagrangeFESubmodule D (meshCells mesh) 1 := fun hmem ↦ by
  obtain ⟨p, hp, hqp⟩ := hmem.2 T.closedInterior (mem_meshCells_closedInterior hT)
  exact not_eqOn_triangleBubble_of_mem_polyFunSubmodule_one T hp fun x hx ↦
    (localBubbleExt_of_mem hx).symm.trans (hqp hx)

/-- Strict enrichment `P_1 ⊊ P_{1,b}`: on any nonempty conforming triangulation of `D`, the
conforming `P_1` Lagrange space is a strict submodule of `miniScalarFESubmodule D mesh`. -/
theorem lagrangeFESubmodule_one_lt_miniScalarFESubmodule {D : Set Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} (hmesh : IsConformingTriangulation2D D mesh)
    (hne : mesh.Nonempty) :
    lagrangeFESubmodule D (meshCells mesh) 1 < miniScalarFESubmodule D mesh := by
  refine lt_of_le_of_ne (lagrangeFESubmodule_one_le_miniScalarFESubmodule D mesh) fun heq ↦ ?_
  obtain ⟨T, hT⟩ := hne
  have hmem : localBubbleExt T ∈ miniScalarFESubmodule D mesh :=
    localBubbleExt_mem_miniScalarFESubmodule hmesh hT
  rw [← heq] at hmem
  exact localBubbleExt_notMem_lagrangeFESubmodule_one D hT hmem

end MiniElementSpaces

end PaperLib.FiniteElement.TaylorHood

end
