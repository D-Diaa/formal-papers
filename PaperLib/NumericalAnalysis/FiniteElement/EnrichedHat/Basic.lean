module

public import PaperLib.NumericalAnalysis.FiniteElement.PlanarTriangle
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace

import Mathlib.Analysis.Convex.Combination

/-!
# Simplicial Möes Hat Enrichment Functions and Cut-Triangle Subdivisions

Reusable extended finite element (XFEM) ridge/hat enrichment functions and interface-aligned
child-triangle subdivisions on canonical `Mathlib` and `PaperLib` carriers:

1. **Abstract partition-of-unity Möes hat enrichment**: `FiniteElement.moesHat` defined by
   `∑ i, N i x * |d i| - |∑ i, N i x * d i|`, with nodal sign-flip invariance (`moesHat_neg_nodal`),
   positive homogeneity (`moesHat_smul_nodal`), nonnegativity for nonnegative shape functions
   (`moesHat_nonneg_of_nonneg`), weighted `ℓ^1` upper bound (`moesHat_le_two_mul_sum`), nodal
   vanishing under Kronecker delta (`moesHat_eq_zero_of_kronecker`), local support on uncut
   elements (`moesHat_eq_zero_of_nodal_nonneg`, `moesHat_eq_zero_of_nodal_nonpos`), and explicit
   signed-side and zero-interface representations.
2. **Simplicial Möes hat enrichment on `d`-simplices**: `FiniteElement.dInterp`,
   `FiniteElement.dAbsInterp`, and `FiniteElement.simplexMoesHat` on
   `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d`, vertex vanishing, nonnegativity on
   `T.closedInterior`, continuity, inter-element shared-face compatibility
   (`simplexMoesHat_eq_of_mem_simplexFace_of_nodal`, `enriched_field_jump_ne_of_ne`),
   piecewise-affine branches (`simplexMoesHatPosAffine`, `simplexMoesHatNegAffine`) with Fréchet
   derivatives (`hasFDerivAt_simplexMoesHat_pos`, `hasFDerivAt_simplexMoesHat_neg`), gradient jump
   (`enrichedGradJump`), tangential continuity (`inner_enrichedGradJump_tangent_eq_zero`), normal
   derivative jump (`inner_enrichedGradJump_unitNormal`), nonvanishing interface gradient on cut
   simplices (`affineGrad_dInterp_ne_zero_of_cut`), and unique `P_1 + ℝ · ψ_T` representation of
   continuous piecewise-affine functions (`existsUnique_enrichedP1_rep`).
3. **3-child-triangle subdivision of a cut planar `P_1` triangle (`d = 2`)**: interface edge
   intersection `FiniteElement.cutEdgePoint`, zero-level-set vanishing
   (`dInterp_cutEdgePoint_eq_zero`), three nondegenerate child triangles `cutChildSimplex1`,
   `cutChildSimplex2`, `cutChildSimplex3` with `AffineIndependent` vertices, exact closed-interior
   union (`closedInterior_eq_union_cutChildSimplices`), pairwise disjoint interiors
   (`disjoint_interior_cutChildSimplices`), and exact affine restriction of `simplexMoesHat` on
   each child triangle (`simplexMoesHat_eq_affine_on_cutChildSimplices`).
4. **Concrete witnesses**: `FiniteElement.exists_cutTriangle_enriched_witness` on
   `FiniteElement.refTriangle2D` verifying cut values at `![1, -1, -1]`,
   gradient jump `(-2, -2)`, 3-child-triangle partition, and uncut vanishing at `![1, 2, 3]`.

## Main declarations

* `FiniteElement.moesHat`, `FiniteElement.moesHat_def`, `FiniteElement.moesHat_apply`,
  `FiniteElement.moesHat_neg_nodal`, `FiniteElement.moesHat_smul_nodal`,
  `FiniteElement.moesHat_nonneg_of_nonneg`, `FiniteElement.moesHat_le_two_mul_sum`,
  `FiniteElement.moesHat_eq_zero_of_kronecker`, `FiniteElement.moesHat_eq_zero_of_nodal_nonneg`,
  `FiniteElement.moesHat_eq_zero_of_nodal_nonpos`, `FiniteElement.moesHat_eq_of_sum_nonneg`,
  `FiniteElement.moesHat_eq_of_sum_nonpos`, `FiniteElement.moesHat_eq_on_interface`.
* `FiniteElement.dInterp`, `FiniteElement.dAbsInterp`, `FiniteElement.simplexMoesHat`,
  `FiniteElement.simplexMoesHat_eq_moesHat`, `FiniteElement.simplexMoesHat_apply_vertex`,
  `FiniteElement.simplexMoesHat_nonneg_of_mem_closedInterior`,
  `FiniteElement.simplexMoesHat_eq_zero_of_uncut_nonneg`,
  `FiniteElement.simplexMoesHat_eq_zero_of_uncut_nonpos`, `FiniteElement.continuous_simplexMoesHat`.
* `FiniteElement.simplexMoesHat_eq_of_mem_simplexFace_of_nodal`,
  `FiniteElement.enriched_field_jump_ne_of_ne`.
* `FiniteElement.simplexMoesHatPosAffine`, `FiniteElement.simplexMoesHatNegAffine`,
  `FiniteElement.simplexMoesHatPosGrad`, `FiniteElement.simplexMoesHatNegGrad`,
  `FiniteElement.simplexMoesHat_eq_posAffine`, `FiniteElement.simplexMoesHat_eq_negAffine`,
  `FiniteElement.hasFDerivAt_simplexMoesHat_pos`, `FiniteElement.hasFDerivAt_simplexMoesHat_neg`,
  `FiniteElement.simplexMoesHatNegGrad_sub_posGrad`, `FiniteElement.enrichedGradJump`,
  `FiniteElement.inner_enrichedGradJump_tangent_eq_zero`,
  `FiniteElement.inner_enrichedGradJump_unitNormal`,
  `FiniteElement.affineGrad_dInterp_ne_zero_of_cut`, `FiniteElement.existsUnique_enrichedP1_rep`.
* `FiniteElement.cutEdgePoint`, `FiniteElement.dInterp_cutEdgePoint_eq_zero`,
  `FiniteElement.cutChildSimplex1`, `FiniteElement.cutChildSimplex2`,
  `FiniteElement.cutChildSimplex3`, `FiniteElement.closedInterior_eq_union_cutChildSimplices`,
  `FiniteElement.disjoint_interior_cutChildSimplices`,
  `FiniteElement.simplexMoesHat_eq_affine_on_cutChildSimplices`.
* `FiniteElement.exists_cutTriangle_enriched_witness`.
-/

@[expose] public section

namespace FiniteElement

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Abstract Partition-of-Unity Möes Hat Function -/

section AbstractMoesHat

variable {ι X : Type*} [Fintype ι]

/-- Abstract Möes ridge/hat enrichment function `∑ i, N i x * |d i| - |∑ i, N i x * d i|`
associated with shape functions `N : ι → X → ℝ` and nodal level-set values `d : ι → ℝ`. -/
noncomputable def moesHat (N : ι → X → ℝ) (d : ι → ℝ) (x : X) : ℝ :=
  (∑ i, N i x * |d i|) - |∑ i, N i x * d i|

/-- Function-level definitional equation for `moesHat`. -/
theorem moesHat_def (N : ι → X → ℝ) (d : ι → ℝ) :
    moesHat N d = fun x ↦ (∑ i, N i x * |d i|) - |∑ i, N i x * d i| := rfl

/-- Pointwise evaluation formula for `moesHat`. -/
@[simp, grind =]
theorem moesHat_apply (N : ι → X → ℝ) (d : ι → ℝ) (x : X) :
    moesHat N d x = (∑ i, N i x * |d i|) - |∑ i, N i x * d i| := rfl

/-- Negating the nodal level-set values leaves `moesHat` invariant. -/
theorem moesHat_neg_nodal (N : ι → X → ℝ) (d : ι → ℝ) (x : X) :
    moesHat N (-d) x = moesHat N d x := by
  simp only [moesHat_apply, Pi.neg_apply, abs_neg, mul_neg, Finset.sum_neg_distrib]

/-- Positive homogeneity of degree `1` in the nodal level-set values:
`moesHat N (c • d) x = |c| * moesHat N d x`. -/
theorem moesHat_smul_nodal (N : ι → X → ℝ) (c : ℝ) (d : ι → ℝ) (x : X) :
    moesHat N (c • d) x = |c| * moesHat N d x := by
  simp only [moesHat_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
  have h1 : ∑ i, N i x * (|c| * |d i|) = |c| * ∑ i, N i x * |d i| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : |∑ i, N i x * (c * d i)| = |c| * |∑ i, N i x * d i| := by
    rw [← abs_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, mul_sub]

/-- Nonnegativity of `moesHat N d x` whenever all shape functions `N i x` are nonnegative. -/
theorem moesHat_nonneg_of_nonneg {N : ι → X → ℝ} (d : ι → ℝ) {x : X}
    (hN : ∀ i, 0 ≤ N i x) : 0 ≤ moesHat N d x := by
  rw [moesHat_apply, sub_nonneg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hN i)]

/-- General weighted `ℓ^1` upper bound `moesHat N d x ≤ 2 * ∑ i, |N i x| * |d i|`. -/
theorem moesHat_le_two_mul_sum (N : ι → X → ℝ) (d : ι → ℝ) (x : X) :
    moesHat N d x ≤ 2 * ∑ i, |N i x| * |d i| := by
  rw [moesHat_apply]
  have h1 : ∑ i, N i x * |d i| ≤ ∑ i, |N i x| * |d i| :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (le_abs_self (N i x)) (abs_nonneg (d i))
  have h2 : |∑ i, N i x * d i| ≤ ∑ i, |N i x| * |d i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ abs_mul (N i x) (d i))
  linarith [neg_le_self (abs_nonneg (∑ i, N i x * d i))]

/-- Nodal vanishing: if `N` satisfies the Kronecker delta property at node `j`, then
`moesHat N d x = 0`. -/
theorem moesHat_eq_zero_of_kronecker {N : ι → X → ℝ} (d : ι → ℝ) {x : X} (j : ι)
    (h1 : N j x = 1) (h0 : ∀ i, i ≠ j → N i x = 0) : moesHat N d x = 0 := by
  classical
  rw [moesHat_apply]
  have ha : ∑ i, N i x * |d i| = |d j| := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [h0 i hij, zero_mul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), h1, one_mul]
  have hb : ∑ i, N i x * d i = d j := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [h0 i hij, zero_mul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), h1, one_mul]
  rw [ha, hb, sub_self]

/-- Uncut nonnegativity vanishing: if `0 ≤ N i x` and `0 ≤ d i` for all `i`, then
`moesHat N d x = 0`. -/
theorem moesHat_eq_zero_of_nodal_nonneg {N : ι → X → ℝ} {d : ι → ℝ} {x : X}
    (hN : ∀ i, 0 ≤ N i x) (hd : ∀ i, 0 ≤ d i) : moesHat N d x = 0 := by
  rw [moesHat_apply]
  have h1 : ∑ i, N i x * |d i| = ∑ i, N i x * d i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hd i)]
  have h2 : 0 ≤ ∑ i, N i x * d i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hN i) (hd i)
  rw [h1, abs_of_nonneg h2, sub_self]

/-- Uncut nonpositivity vanishing: if `0 ≤ N i x` and `d i ≤ 0` for all `i`, then
`moesHat N d x = 0`. -/
theorem moesHat_eq_zero_of_nodal_nonpos {N : ι → X → ℝ} {d : ι → ℝ} {x : X}
    (hN : ∀ i, 0 ≤ N i x) (hd : ∀ i, d i ≤ 0) : moesHat N d x = 0 := by
  rw [← moesHat_neg_nodal]
  exact moesHat_eq_zero_of_nodal_nonneg hN fun i ↦ neg_nonneg.mpr (hd i)

/-- Explicit formula on the nonnegative side `0 ≤ ∑ i, N i x * d i`:
`moesHat N d x = ∑ i, N i x * (|d i| - d i)`. -/
theorem moesHat_eq_of_sum_nonneg {N : ι → X → ℝ} {d : ι → ℝ} {x : X}
    (hsum : 0 ≤ ∑ i, N i x * d i) :
    moesHat N d x = ∑ i, N i x * (|d i| - d i) := by
  rw [moesHat_apply, abs_of_nonneg hsum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit formula on the nonpositive side `∑ i, N i x * d i ≤ 0`:
`moesHat N d x = ∑ i, N i x * (|d i| + d i)`. -/
theorem moesHat_eq_of_sum_nonpos {N : ι → X → ℝ} {d : ι → ℝ} {x : X}
    (hsum : ∑ i, N i x * d i ≤ 0) :
    moesHat N d x = ∑ i, N i x * (|d i| + d i) := by
  rw [moesHat_apply, abs_of_nonpos hsum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit formula on the zero-level-set interface `∑ i, N i x * d i = 0`:
`moesHat N d x = ∑ i, N i x * |d i|`. -/
theorem moesHat_eq_on_interface {N : ι → X → ℝ} {d : ι → ℝ} {x : X}
    (hsum : ∑ i, N i x * d i = 0) :
    moesHat N d x = ∑ i, N i x * |d i| := by
  rw [moesHat_apply, hsum, abs_zero, sub_zero]

end AbstractMoesHat

/-! ### 2. Simplicial Möes Hat Enrichment on `d`-Simplices -/

section SimplicialMoesHat

variable {d : ℕ}

private lemma affineMap_sum_eval {ι : Type*} (s : Finset ι)
    (f : ι → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma affineGrad_sub_map (p q : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    affineGrad (p - q) = affineGrad p - affineGrad q := by
  ext j; simp

private lemma affineMap_eq_sum_barycentricCoord
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P x = ∑ i : Fin (d + 1), P (T.points i) * barycentricCoord T i x := by
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hmap := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw P
  rw [hx, Finset.affineCombination_eq_linear_combination _ _ _ hw] at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, simplexAffineBasis_apply, barycentricCoord_def, smul_eq_mul,
    mul_comm]

/-- Piecewise-linear (`P_1`) nodal interpolant `∑ i, dVals i • λ_i` of nodal level-set values
`dVals : Fin (d + 1) → ℝ` on a `d`-simplex `T`. -/
noncomputable def dInterp (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  ∑ i : Fin (d + 1), dVals i • barycentricCoord T i

/-- Definitional equation for `dInterp`. -/
theorem dInterp_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    dInterp T dVals = ∑ i : Fin (d + 1), dVals i • barycentricCoord T i := rfl

/-- Pointwise evaluation formula for `dInterp`. -/
@[simp, grind =]
theorem dInterp_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dInterp T dVals x = ∑ i : Fin (d + 1), dVals i * barycentricCoord T i x := by
  rw [dInterp_def, affineMap_sum_eval]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Vertex evaluation identity `dInterp T dVals (T.points j) = dVals j`. -/
@[grind =]
theorem dInterp_apply_vertex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    dInterp T dVals (T.points j) = dVals j := by
  simp

/-- Piecewise-linear (`P_1`) nodal interpolant `∑ i, |dVals i| • λ_i` of the absolute nodal
level-set values `|dVals i|` on a `d`-simplex `T`. -/
noncomputable def dAbsInterp (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  ∑ i : Fin (d + 1), |dVals i| • barycentricCoord T i

/-- Definitional equation for `dAbsInterp`. -/
theorem dAbsInterp_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    dAbsInterp T dVals = ∑ i : Fin (d + 1), |dVals i| • barycentricCoord T i := rfl

/-- Pointwise evaluation formula for `dAbsInterp`. -/
@[simp, grind =]
theorem dAbsInterp_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dAbsInterp T dVals x = ∑ i : Fin (d + 1), |dVals i| * barycentricCoord T i x := by
  rw [dAbsInterp_def, affineMap_sum_eval]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Vertex evaluation identity `dAbsInterp T dVals (T.points j) = |dVals j|`. -/
@[grind =]
theorem dAbsInterp_apply_vertex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    dAbsInterp T dVals (T.points j) = |dVals j| := by
  simpa only [dAbsInterp_def, dInterp_def] using
    dInterp_apply_vertex T (fun i ↦ |dVals i|) j

/-- Simplicial Möes hat enrichment function `dAbsInterp T dVals x - |dInterp T dVals x|` on a
`d`-simplex `T` with nodal level-set values `dVals : Fin (d + 1) → ℝ`. -/
noncomputable def simplexMoesHat (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dAbsInterp T dVals x - |dInterp T dVals x|

/-- Function-level definitional equation for `simplexMoesHat`. -/
theorem simplexMoesHat_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    simplexMoesHat T dVals = fun x ↦ dAbsInterp T dVals x - |dInterp T dVals x| := rfl

/-- Pointwise evaluation formula for `simplexMoesHat`. -/
@[simp, grind =]
theorem simplexMoesHat_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexMoesHat T dVals x = dAbsInterp T dVals x - |dInterp T dVals x| := rfl

/-- Identification of `simplexMoesHat T dVals x` with `moesHat` evaluated on the barycentric
coordinates of `T`. -/
theorem simplexMoesHat_eq_moesHat (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexMoesHat T dVals x = moesHat (fun i y ↦ barycentricCoord T i y) dVals x := by
  rw [simplexMoesHat_apply, dAbsInterp_apply, dInterp_apply, moesHat_apply]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `simplexMoesHat T dVals` vanishes at every vertex `T.points j` of `T`. -/
theorem simplexMoesHat_apply_vertex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    simplexMoesHat T dVals (T.points j) = 0 := by
  rw [simplexMoesHat_apply, dAbsInterp_apply_vertex, dInterp_apply_vertex, sub_self]

/-- `simplexMoesHat T dVals x` is nonnegative everywhere on `T.closedInterior`. -/
theorem simplexMoesHat_nonneg_of_mem_closedInterior
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T.closedInterior) :
    0 ≤ simplexMoesHat T dVals x := by
  rw [simplexMoesHat_eq_moesHat]
  exact moesHat_nonneg_of_nonneg dVals ((mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx)

/-- On an uncut simplex with all nodal values `0 ≤ dVals i`, `simplexMoesHat` vanishes on
`T.closedInterior`. -/
theorem simplexMoesHat_eq_zero_of_uncut_nonneg
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T.closedInterior) (hd : ∀ i, 0 ≤ dVals i) :
    simplexMoesHat T dVals x = 0 := by
  rw [simplexMoesHat_eq_moesHat]
  exact moesHat_eq_zero_of_nodal_nonneg
    ((mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx) hd

/-- On an uncut simplex with all nodal values `dVals i ≤ 0`, `simplexMoesHat` vanishes on
`T.closedInterior`. -/
theorem simplexMoesHat_eq_zero_of_uncut_nonpos
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {dVals : Fin (d + 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T.closedInterior) (hd : ∀ i, dVals i ≤ 0) :
    simplexMoesHat T dVals x = 0 := by
  rw [simplexMoesHat_eq_moesHat]
  exact moesHat_eq_zero_of_nodal_nonpos
    ((mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx) hd

/-- `simplexMoesHat T dVals` is globally continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_simplexMoesHat (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : Continuous (simplexMoesHat T dVals) :=
  (dAbsInterp T dVals).continuous_of_finiteDimensional.sub
    (dInterp T dVals).continuous_of_finiteDimensional.abs

/-! #### Inter-Element Shared-Face Compatibility -/

private lemma sum_fin_succ_eq_add_sum_ne {M : Type*} [AddCommMonoid M] {n : ℕ}
    (k : Fin (n + 1)) (f : Fin (n + 1) → M) :
    ∑ i : Fin (n + 1), f i = f k + ∑ i : {i : Fin (n + 1) // i ≠ k}, f i.1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  refine Finset.sum_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
    (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Barycentric coordinates of a shared-face point coincide across two simplices sharing that
face under any vertex-matching bijection `e`. -/
theorem barycentricCoord_eq_of_mem_simplexFace
    (T₁ T₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k₁ k₂ : Fin (d + 1))
    (e : {i : Fin (d + 1) // i ≠ k₁} ≃ {j : Fin (d + 1) // j ≠ k₂})
    (hpts : ∀ i : {i : Fin (d + 1) // i ≠ k₁}, T₂.points (e i).1 = T₁.points i.1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ simplexFace T₁ k₁ ∩ simplexFace T₂ k₂)
    (i : {i : Fin (d + 1) // i ≠ k₁}) :
    barycentricCoord T₂ (e i).1 x = barycentricCoord T₁ i.1 x := by
  classical
  obtain ⟨hx₁, _⟩ := hx
  rw [mem_simplexFace_iff] at hx₁
  have hk₁ : barycentricCoord T₁ k₁ x = 0 := hx₁.2
  let w : Fin (d + 1) → ℝ := fun j ↦
    if hj : j = k₂ then 0 else barycentricCoord T₁ (e.symm ⟨j, hj⟩).1 x
  have hw_k₂ : w k₂ = 0 := dite_eq_left rfl
  have hw_sum : ∑ j : Fin (d + 1), w j = 1 := by
    rw [sum_fin_succ_eq_add_sum_ne k₂ w, hw_k₂, zero_add]
    have heq : ∑ j : {j : Fin (d + 1) // j ≠ k₂}, w j.1 =
        ∑ m : {m : Fin (d + 1) // m ≠ k₁}, barycentricCoord T₁ m.1 x :=
      Fintype.sum_equiv e.symm _ _ fun j ↦ dite_eq_right j.2
    rw [heq, ← zero_add (∑ m : {m : Fin (d + 1) // m ≠ k₁}, barycentricCoord T₁ m.1 x),
      ← hk₁, ← sum_fin_succ_eq_add_sum_ne k₁ (fun m ↦ barycentricCoord T₁ m x),
      sum_barycentricCoord]
  have hw_comb : Finset.univ.affineCombination ℝ T₂.points w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
      sum_fin_succ_eq_add_sum_ne k₂ (fun j ↦ w j • T₂.points j), hw_k₂, zero_smul, zero_add]
    have heq : ∑ j : {j : Fin (d + 1) // j ≠ k₂}, w j.1 • T₂.points j.1 =
        ∑ m : {m : Fin (d + 1) // m ≠ k₁}, barycentricCoord T₁ m.1 x • T₁.points m.1 := by
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
      dsimp only [w]
      rw [dite_eq_right j.2]
      have hpt := hpts (e.symm j)
      simp only [Equiv.apply_symm_apply] at hpt
      rw [hpt]
    have hx₁_comb : Finset.univ.affineCombination ℝ T₁.points
        (fun m ↦ barycentricCoord T₁ m x) = x := by
      simpa only [barycentricCoord_def, simplexAffineBasis_def] using
        (simplexAffineBasis T₁).affineCombination_coord_eq_self x
    rw [heq, ← zero_add (∑ m : {m : Fin (d + 1) // m ≠ k₁},
        barycentricCoord T₁ m.1 x • T₁.points m.1),
      ← zero_smul ℝ (T₁.points k₁), ← hk₁,
      ← sum_fin_succ_eq_add_sum_ne k₁ (fun m ↦ barycentricCoord T₁ m x • T₁.points m),
      ← Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T₁ x),
      hx₁_comb]
  have hcoord : barycentricCoord T₂ (e i).1 x = w (e i).1 := by
    conv_lhs => rw [← hw_comb]
    rw [barycentricCoord_def]
    exact (simplexAffineBasis T₂).coord_apply_combination_of_mem (Finset.mem_univ (e i).1) hw_sum
  rw [hcoord]
  dsimp only [w]
  rw [dite_eq_right (e i).2]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply]

/-- Shared-face compatibility of `dInterp` under matching face nodal values. -/
theorem dInterp_eq_of_mem_simplexFace_of_nodal
    (T₁ T₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k₁ k₂ : Fin (d + 1))
    (e : {i : Fin (d + 1) // i ≠ k₁} ≃ {j : Fin (d + 1) // j ≠ k₂})
    (hpts : ∀ i : {i : Fin (d + 1) // i ≠ k₁}, T₂.points (e i).1 = T₁.points i.1)
    (d₁ d₂ : Fin (d + 1) → ℝ)
    (hd : ∀ i : {i : Fin (d + 1) // i ≠ k₁}, d₂ (e i).1 = d₁ i.1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ simplexFace T₁ k₁ ∩ simplexFace T₂ k₂) :
    dInterp T₁ d₁ x = dInterp T₂ d₂ x := by
  obtain ⟨hx₁, hx₂⟩ := hx
  rw [mem_simplexFace_iff] at hx₁ hx₂
  rw [dInterp_apply, dInterp_apply,
    sum_fin_succ_eq_add_sum_ne k₁ (fun i ↦ d₁ i * barycentricCoord T₁ i x),
    sum_fin_succ_eq_add_sum_ne k₂ (fun j ↦ d₂ j * barycentricCoord T₂ j x),
    hx₁.2, hx₂.2, mul_zero, mul_zero, zero_add, zero_add]
  refine Fintype.sum_equiv e
    (fun i : {i : Fin (d + 1) // i ≠ k₁} ↦ d₁ i.1 * barycentricCoord T₁ i.1 x)
    (fun j : {j : Fin (d + 1) // j ≠ k₂} ↦ d₂ j.1 * barycentricCoord T₂ j.1 x)
    fun i ↦ ?_
  rw [hd i, barycentricCoord_eq_of_mem_simplexFace T₁ T₂ k₁ k₂ e hpts ⟨hx₁, hx₂⟩ i]

/-- **Inter-element shared-face compatibility**: on any shared closed facet
`simplexFace T₁ k₁ ∩ simplexFace T₂ k₂` with matching vertex positions and nodal level-set
values under `e`, `simplexMoesHat T₁ d₁` and `simplexMoesHat T₂ d₂` coincide pointwise. -/
theorem simplexMoesHat_eq_of_mem_simplexFace_of_nodal
    (T₁ T₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k₁ k₂ : Fin (d + 1))
    (e : {i : Fin (d + 1) // i ≠ k₁} ≃ {j : Fin (d + 1) // j ≠ k₂})
    (hpts : ∀ i : {i : Fin (d + 1) // i ≠ k₁}, T₂.points (e i).1 = T₁.points i.1)
    (d₁ d₂ : Fin (d + 1) → ℝ)
    (hd : ∀ i : {i : Fin (d + 1) // i ≠ k₁}, d₂ (e i).1 = d₁ i.1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ simplexFace T₁ k₁ ∩ simplexFace T₂ k₂) :
    simplexMoesHat T₁ d₁ x = simplexMoesHat T₂ d₂ x := by
  have hd_eq := dInterp_eq_of_mem_simplexFace_of_nodal T₁ T₂ k₁ k₂ e hpts d₁ d₂ hd hx
  have habs_eq : dAbsInterp T₁ d₁ x = dAbsInterp T₂ d₂ x := by
    simpa only [dAbsInterp_def, dInterp_def] using
      dInterp_eq_of_mem_simplexFace_of_nodal T₁ T₂ k₁ k₂ e hpts
        (fun i ↦ |d₁ i|) (fun j ↦ |d₂ j|) (fun i ↦ by rw [hd i]) hx
  rw [simplexMoesHat_apply, simplexMoesHat_apply, hd_eq, habs_eq]

/-- **Inter-element enriched field jump**: if two adjacent simplices sharing a facet have distinct
enrichment coefficients `α₁ ≠ α₂` and `simplexMoesHat T₁ d₁ x ≠ 0` at a shared-face point `x`, then
`α₁ * simplexMoesHat T₁ d₁ x ≠ α₂ * simplexMoesHat T₂ d₂ x`. -/
theorem enriched_field_jump_ne_of_ne
    (T₁ T₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (k₁ k₂ : Fin (d + 1))
    (e : {i : Fin (d + 1) // i ≠ k₁} ≃ {j : Fin (d + 1) // j ≠ k₂})
    (hpts : ∀ i : {i : Fin (d + 1) // i ≠ k₁}, T₂.points (e i).1 = T₁.points i.1)
    (d₁ d₂ : Fin (d + 1) → ℝ)
    (hd : ∀ i : {i : Fin (d + 1) // i ≠ k₁}, d₂ (e i).1 = d₁ i.1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ simplexFace T₁ k₁ ∩ simplexFace T₂ k₂)
    {α₁ α₂ : ℝ} (hα : α₁ ≠ α₂) (hpsi : simplexMoesHat T₁ d₁ x ≠ 0) :
    α₁ * simplexMoesHat T₁ d₁ x ≠ α₂ * simplexMoesHat T₂ d₂ x := by
  rw [← simplexMoesHat_eq_of_mem_simplexFace_of_nodal T₁ T₂ k₁ k₂ e hpts d₁ d₂ hd hx]
  exact fun heq ↦ hα (mul_right_cancel₀ hpsi heq)

/-! #### Piecewise-Affine Derivatives, Gradient Jump, and `C^0 ∩ P_1` Span Characterization -/

/-- Global affine branch of `simplexMoesHat T dVals` on the positive side
`{x | 0 ≤ dInterp T dVals x}`. -/
noncomputable def simplexMoesHatPosAffine (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  dAbsInterp T dVals - dInterp T dVals

/-- Definitional equation for `simplexMoesHatPosAffine`. -/
theorem simplexMoesHatPosAffine_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    simplexMoesHatPosAffine T dVals = dAbsInterp T dVals - dInterp T dVals := rfl

/-- Pointwise evaluation formula for `simplexMoesHatPosAffine`. -/
@[simp, grind =]
theorem simplexMoesHatPosAffine_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexMoesHatPosAffine T dVals x = dAbsInterp T dVals x - dInterp T dVals x := rfl

/-- Global affine branch of `simplexMoesHat T dVals` on the negative side
`{x | dInterp T dVals x ≤ 0}`. -/
noncomputable def simplexMoesHatNegAffine (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  dAbsInterp T dVals + dInterp T dVals

/-- Definitional equation for `simplexMoesHatNegAffine`. -/
theorem simplexMoesHatNegAffine_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    simplexMoesHatNegAffine T dVals = dAbsInterp T dVals + dInterp T dVals := rfl

/-- Pointwise evaluation formula for `simplexMoesHatNegAffine`. -/
@[simp, grind =]
theorem simplexMoesHatNegAffine_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexMoesHatNegAffine T dVals x = dAbsInterp T dVals x + dInterp T dVals x := rfl

/-- Constant Euclidean gradient of `simplexMoesHat T dVals` on `{x | 0 < dInterp T dVals x}`. -/
noncomputable def simplexMoesHatPosGrad (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  affineGrad (simplexMoesHatPosAffine T dVals)

/-- Definitional equation for `simplexMoesHatPosGrad`. -/
theorem simplexMoesHatPosGrad_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    simplexMoesHatPosGrad T dVals = affineGrad (simplexMoesHatPosAffine T dVals) := rfl

/-- Constant Euclidean gradient of `simplexMoesHat T dVals` on `{x | dInterp T dVals x < 0}`. -/
noncomputable def simplexMoesHatNegGrad (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  affineGrad (simplexMoesHatNegAffine T dVals)

/-- Definitional equation for `simplexMoesHatNegGrad`. -/
theorem simplexMoesHatNegGrad_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    simplexMoesHatNegGrad T dVals = affineGrad (simplexMoesHatNegAffine T dVals) := rfl

/-- On `{x | 0 ≤ dInterp T dVals x}`, `simplexMoesHat T dVals` coincides with
`simplexMoesHatPosAffine T dVals`. -/
theorem simplexMoesHat_eq_posAffine (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 ≤ dInterp T dVals x) :
    simplexMoesHat T dVals x = simplexMoesHatPosAffine T dVals x := by
  rw [simplexMoesHat_apply, abs_of_nonneg hx, simplexMoesHatPosAffine_apply]

/-- On `{x | dInterp T dVals x ≤ 0}`, `simplexMoesHat T dVals` coincides with
`simplexMoesHatNegAffine T dVals`. -/
theorem simplexMoesHat_eq_negAffine (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : dInterp T dVals x ≤ 0) :
    simplexMoesHat T dVals x = simplexMoesHatNegAffine T dVals x := by
  rw [simplexMoesHat_apply, abs_of_nonpos hx, sub_neg_eq_add, simplexMoesHatNegAffine_apply]

private lemma hasFDerivAt_affineMap_innerSL (L : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt L (innerSL ℝ (affineGrad L)) x := by
  have hfun : (L : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun y ↦ (innerSL ℝ (affineGrad L)) y + L 0 := by
    ext y
    have hv := L.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at hv
    rw [hv, innerSL_apply_apply, inner_affineGrad, add_comm]
  rw [hfun]
  exact (innerSL ℝ (affineGrad L)).hasFDerivAt.add_const (L 0)

/-- Fréchet differentiability of `simplexMoesHat T dVals` on the open half-space
`{x | 0 < dInterp T dVals x}` with derivative `innerSL ℝ (simplexMoesHatPosGrad T dVals)`. -/
theorem hasFDerivAt_simplexMoesHat_pos (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < dInterp T dVals x) :
    HasFDerivAt (simplexMoesHat T dVals) (innerSL ℝ (simplexMoesHatPosGrad T dVals)) x := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 0 < dInterp T dVals y} :=
    isOpen_lt continuous_const (dInterp T dVals).continuous_of_finiteDimensional
  have hev : simplexMoesHat T dVals =ᶠ[𝓝 x] simplexMoesHatPosAffine T dVals :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦
      simplexMoesHat_eq_posAffine T dVals (le_of_lt hy)
  exact (hasFDerivAt_affineMap_innerSL
    (simplexMoesHatPosAffine T dVals) x).congr_of_eventuallyEq hev

/-- Fréchet differentiability of `simplexMoesHat T dVals` on the open half-space
`{x | dInterp T dVals x < 0}` with derivative `innerSL ℝ (simplexMoesHatNegGrad T dVals)`. -/
theorem hasFDerivAt_simplexMoesHat_neg (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : dInterp T dVals x < 0) :
    HasFDerivAt (simplexMoesHat T dVals) (innerSL ℝ (simplexMoesHatNegGrad T dVals)) x := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | dInterp T dVals y < 0} :=
    isOpen_lt (dInterp T dVals).continuous_of_finiteDimensional continuous_const
  have hev : simplexMoesHat T dVals =ᶠ[𝓝 x] simplexMoesHatNegAffine T dVals :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦
      simplexMoesHat_eq_negAffine T dVals (le_of_lt hy)
  exact (hasFDerivAt_affineMap_innerSL
    (simplexMoesHatNegAffine T dVals) x).congr_of_eventuallyEq hev

/-- Gradient jump identity across the interface: `simplexMoesHatNegGrad T dVals -
simplexMoesHatPosGrad T dVals = (2 : ℝ) • affineGrad (dInterp T dVals)`. -/
theorem simplexMoesHatNegGrad_sub_posGrad (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    simplexMoesHatNegGrad T dVals - simplexMoesHatPosGrad T dVals =
      (2 : ℝ) • affineGrad (dInterp T dVals) := by
  rw [simplexMoesHatNegGrad_def, simplexMoesHatPosGrad_def,
    simplexMoesHatNegAffine_def, simplexMoesHatPosAffine_def,
    affineGrad_add, affineGrad_sub_map, two_smul]
  abel

/-- Gradient jump vector `(2 * α) • affineGrad (dInterp T dVals)` of an enriched mode
`α * simplexMoesHat T dVals` across the zero-level-set hyperplane. -/
noncomputable def enrichedGradJump (α : ℝ) (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (2 * α) • affineGrad (dInterp T dVals)

/-- Definitional equation for `enrichedGradJump`. -/
theorem enrichedGradJump_def (α : ℝ) (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (dVals : Fin (d + 1) → ℝ) :
    enrichedGradJump α T dVals = (2 * α) • affineGrad (dInterp T dVals) := rfl

/-- Tangential continuity of the gradient across the interface: every tangent vector `t`
orthogonal to `affineGrad (dInterp T dVals)` has zero inner product with
`enrichedGradJump α T dVals`. -/
theorem inner_enrichedGradJump_tangent_eq_zero (α : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    {t : EuclideanSpace ℝ (Fin d)} (ht : ⟪t, affineGrad (dInterp T dVals)⟫ = 0) :
    ⟪enrichedGradJump α T dVals, t⟫ = 0 := by
  rw [enrichedGradJump_def, real_inner_smul_left, real_inner_comm, ht, mul_zero]

/-- Normal derivative jump across the interface along the unit normal
`n = ‖∇dInterp‖⁻¹ • ∇dInterp`: `⟪enrichedGradJump α T dVals, n⟫ = 2 * α * ‖∇dInterp‖`. -/
theorem inner_enrichedGradJump_unitNormal (α : ℝ)
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (dVals : Fin (d + 1) → ℝ)
    (hg : affineGrad (dInterp T dVals) ≠ 0) :
    ⟪enrichedGradJump α T dVals,
        (‖affineGrad (dInterp T dVals)‖)⁻¹ • affineGrad (dInterp T dVals)⟫ =
      2 * α * ‖affineGrad (dInterp T dVals)‖ := by
  have hnorm : ‖affineGrad (dInterp T dVals)‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [enrichedGradJump_def, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hnorm]

/-- On any cut simplex (possessing both a strictly negative and a strictly positive nodal value),
the interpolated level-set gradient `affineGrad (dInterp T dVals)` is nonzero. -/
theorem affineGrad_dInterp_ne_zero_of_cut (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {dVals : Fin (d + 1) → ℝ} (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁) :
    affineGrad (dInterp T dVals) ≠ 0 := by
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  intro h0
  have hdiff := inner_affineGrad_sub (dInterp T dVals) (T.points i₀) (T.points i₁)
  rw [h0, inner_zero_left, dInterp_apply_vertex, dInterp_apply_vertex] at hdiff
  linarith

/-- **Unique enriched `P_1` representation**: on any cut `d`-simplex `T`, every function
`v : EuclideanSpace ℝ (Fin d) → ℝ` that agrees with an affine function `LPos` on
`{x | 0 ≤ dInterp T dVals x}` and with an affine function `LNeg` on `{x | dInterp T dVals x ≤ 0}`
admits a unique enrichment coefficient `α : ℝ` such that
`v x = (∑ i, v (T.points i) * barycentricCoord T i x) + α * simplexMoesHat T dVals x` for all
`x`. -/
theorem existsUnique_enrichedP1_rep (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {dVals : Fin (d + 1) → ℝ} (hcut : ∃ i₀ i₁, dVals i₀ < 0 ∧ 0 < dVals i₁)
    (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (LPos LNeg : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (hvPos : ∀ x, 0 ≤ dInterp T dVals x → v x = LPos x)
    (hvNeg : ∀ x, dInterp T dVals x ≤ 0 → v x = LNeg x) :
    ∃! α : ℝ, ∀ x, v x =
      (∑ i : Fin (d + 1), v (T.points i) * barycentricCoord T i x) +
        α * simplexMoesHat T dVals x := by
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := hcut
  have hg : affineGrad (dInterp T dVals) ≠ 0 :=
    affineGrad_dInterp_ne_zero_of_cut T ⟨i₀, i₁, hi₀, hi₁⟩
  have hgn : ‖affineGrad (dInterp T dVals)‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  let t : ℝ := -dVals i₀ / (dVals i₁ - dVals i₀)
  have ht_den : dVals i₁ - dVals i₀ ≠ 0 := by linarith
  let x₀ : EuclideanSpace ℝ (Fin d) := AffineMap.lineMap (T.points i₀) (T.points i₁) t
  have hx₀_zero : dInterp T dVals x₀ = 0 := by
    dsimp only [x₀]
    rw [(dInterp T dVals).apply_lineMap, dInterp_apply_vertex, dInterp_apply_vertex,
      AffineMap.lineMap_apply_ring]
    dsimp only [t]; field_simp [ht_den]; ring
  let D : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := LPos - LNeg
  have hD_apply : ∀ y, D y = LPos y - LNeg y := fun _ ↦ rfl
  have hD_zero_on : ∀ y, dInterp T dVals y = 0 → D y = 0 := fun y hy ↦ by
    rw [hD_apply, ← hvPos y (le_of_eq hy.symm), ← hvNeg y (le_of_eq hy), sub_self]
  let g : EuclideanSpace ℝ (Fin d) := affineGrad (dInterp T dVals)
  let β : ℝ := ⟪affineGrad D, g⟫ / ‖g‖ ^ 2
  let w : EuclideanSpace ℝ (Fin d) := affineGrad D - β • g
  have hwg : ⟪w, g⟫ = 0 := by
    dsimp only [w, β]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hgn), sub_self]
  have hgw : ⟪g, w⟫ = 0 := by rw [real_inner_comm]; exact hwg
  have hx₀w_zero : dInterp T dVals (x₀ + w) = 0 := by
    have hdiff := inner_affineGrad_sub (dInterp T dVals) x₀ (x₀ + w)
    rw [add_sub_cancel_left, hx₀_zero, sub_zero] at hdiff
    exact hdiff.symm.trans hgw
  have hw_sq : ‖w‖ ^ 2 = 0 := by
    have hdiff := inner_affineGrad_sub D x₀ (x₀ + w)
    rw [add_sub_cancel_left, hD_zero_on x₀ hx₀_zero,
      hD_zero_on (x₀ + w) hx₀w_zero, sub_self] at hdiff
    have hsplit : affineGrad D = w + β • g := by dsimp only [w]; abel
    rw [hsplit, inner_add_left, real_inner_smul_left, hgw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq] at hdiff
    exact hdiff
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
  have hD_eq : ∀ x, LPos x - LNeg x = β * dInterp T dVals x := fun x ↦ by
    have h1 := inner_affineGrad_sub D x₀ x
    have h2 := inner_affineGrad_sub (dInterp T dVals) x₀ x
    have hgradD : affineGrad D = β • g := sub_eq_zero.mp hw0
    rw [hD_zero_on x₀ hx₀_zero, sub_zero, hgradD, real_inner_smul_left] at h1
    rw [hx₀_zero, sub_zero] at h2
    rw [← hD_apply x, ← h2]
    exact h1.symm
  let α : ℝ := -(β / 2)
  let P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    LPos - α • dAbsInterp T dVals + α • dInterp T dVals
  have hvP : ∀ x, v x - α * simplexMoesHat T dVals x = P x := fun x ↦ by
    rcases le_total 0 (dInterp T dVals x) with hpos | hneg
    · rw [hvPos x hpos, simplexMoesHat_eq_posAffine T dVals hpos]
      change LPos x - α * (dAbsInterp T dVals x - dInterp T dVals x) =
        LPos x - α * dAbsInterp T dVals x + α * dInterp T dVals x
      ring
    · rw [hvNeg x hneg, simplexMoesHat_eq_negAffine T dVals hneg]
      have hL : LNeg x = LPos x + 2 * α * dInterp T dVals x := by
        have h := hD_eq x; dsimp only [α]; linarith
      change LNeg x - α * (dAbsInterp T dVals x + dInterp T dVals x) =
        LPos x - α * dAbsInterp T dVals x + α * dInterp T dVals x
      rw [hL]; ring
  have hv_eq : ∀ x, v x =
      (∑ i : Fin (d + 1), v (T.points i) * barycentricCoord T i x) +
        α * simplexMoesHat T dVals x := fun x ↦ by
    have hrep := affineMap_eq_sum_barycentricCoord T P x
    have hvert : ∀ i : Fin (d + 1), P (T.points i) = v (T.points i) := fun i ↦ by
      rw [← hvP (T.points i), simplexMoesHat_apply_vertex, mul_zero, sub_zero]
    simp_rw [hvert] at hrep
    linarith [hvP x]
  refine ⟨α, hv_eq, fun α' hα' ↦ ?_⟩
  have hx₀_hat : simplexMoesHat T dVals x₀ ≠ 0 := by
    rw [simplexMoesHat_apply, hx₀_zero, abs_zero, sub_zero]
    dsimp only [x₀]
    rw [(dAbsInterp T dVals).apply_lineMap, dAbsInterp_apply_vertex, dAbsInterp_apply_vertex,
      AffineMap.lineMap_apply_ring, abs_of_neg hi₀, abs_of_pos hi₁]
    have hpos : 0 < (1 - t) * (-dVals i₀) + t * dVals i₁ := by
      have h1 : 1 - t = dVals i₁ / (dVals i₁ - dVals i₀) := by
        dsimp only [t]; field_simp [ht_den]; ring
      rw [h1]
      have hnum : 0 < dVals i₁ * (-dVals i₀) + (-dVals i₀) * dVals i₁ := by nlinarith
      have hden : 0 < dVals i₁ - dVals i₀ := by linarith
      rw [show dVals i₁ / (dVals i₁ - dVals i₀) * (-dVals i₀) +
          (-dVals i₀ / (dVals i₁ - dVals i₀)) * dVals i₁ =
          (dVals i₁ * (-dVals i₀) + (-dVals i₀) * dVals i₁) / (dVals i₁ - dVals i₀) by ring]
      exact div_pos hnum hden
    exact hpos.ne'
  exact mul_right_cancel₀ hx₀_hat (by linarith [hα' x₀, hv_eq x₀])

private lemma mem_interior_closedInterior_iff_barycentricCoord_pos [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior T.closedInterior ↔ ∀ i : Fin (d + 1), 0 < barycentricCoord T i x := by
  rw [interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < ‖affineGrad (barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i)
  rw [barycentricCoord_apply_eq_norm_mul_sub, mul_pos_iff_of_pos_left hpos, sub_pos]

end SimplicialMoesHat

/-! ### 3. 3-Child-Triangle Subdivision of a Cut Planar `P_1` Triangle (`d = 2`) -/

section CutTriangleSubdivision

/-- Linear zero-level-set edge intersection point
`(|dq| / (|dp| + |dq|)) • p + (|dp| / (|dp| + |dq|)) • q` along segment `[p, q]` with endpoint
level-set values `dp` and `dq`. -/
noncomputable def cutEdgePoint (p q : EuclideanSpace ℝ (Fin 2)) (dp dq : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (|dq| / (|dp| + |dq|)) • p + (|dp| / (|dp| + |dq|)) • q

/-- Definitional equation for `cutEdgePoint`. -/
theorem cutEdgePoint_def (p q : EuclideanSpace ℝ (Fin 2)) (dp dq : ℝ) :
    cutEdgePoint p q dp dq = (|dq| / (|dp| + |dq|)) • p + (|dp| / (|dp| + |dq|)) • q := rfl

private lemma cutEdgePoint_eq_lineMap {p q : EuclideanSpace ℝ (Fin 2)} {dp dq : ℝ}
    (hdp : 0 < dp) (hdq : dq < 0) :
    cutEdgePoint p q dp dq = AffineMap.lineMap p q (dp / (dp - dq)) := by
  have hden : dp - dq ≠ 0 := by linarith
  have hsum : dp + -dq = dp - dq := by ring
  have h1 : -dq / (dp - dq) = 1 - dp / (dp - dq) := by field_simp [hden]; ring
  rw [cutEdgePoint_def, abs_of_pos hdp, abs_of_neg hdq, hsum, h1, AffineMap.lineMap_apply_module]

/-- On a cut triangle with `0 < dVals 0` and `dVals 1 < 0`, `dVals 2 < 0`, the interpolated level
set `dInterp T dVals` vanishes at the edge intersection points `j = 1` and `j = 2`. -/
theorem dInterp_cutEdgePoint_eq_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0)
    (j : Fin 3) (hj : j = 1 ∨ j = 2) :
    dInterp T dVals (cutEdgePoint (T.points 0) (T.points j) (dVals 0) (dVals j)) = 0 := by
  have hdj : dVals j < 0 := by rcases hj with rfl | rfl <;> assumption
  have hden : dVals 0 - dVals j ≠ 0 := by linarith
  rw [cutEdgePoint_eq_lineMap hd0 hdj, (dInterp T dVals).apply_lineMap,
    dInterp_apply_vertex, dInterp_apply_vertex, AffineMap.lineMap_apply_ring]
  field_simp [hden]; ring

private noncomputable def cutT1 (dVals : Fin 3 → ℝ) : ℝ := dVals 0 / (dVals 0 - dVals 1)

private noncomputable def cutT2 (dVals : Fin 3 → ℝ) : ℝ := dVals 0 / (dVals 0 - dVals 2)

private noncomputable def cutM1 (dVals : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1 - cutT1 dVals, cutT1 dVals, 0], ![1 - cutT2 dVals, 0, cutT2 dVals]]

private noncomputable def cutM2 (dVals : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 - cutT1 dVals, cutT1 dVals, 0], ![0, 1, 0], ![0, 0, 1]]

private noncomputable def cutM3 (dVals : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 - cutT1 dVals, cutT1 dVals, 0], ![0, 0, 1], ![1 - cutT2 dVals, 0, cutT2 dVals]]

private lemma cutM_row_sum (dVals : Fin 3 → ℝ) (k : Fin 3) :
    ∑ i : Fin 3, cutM1 dVals k i = 1 ∧
    ∑ i : Fin 3, cutM2 dVals k i = 1 ∧
    ∑ i : Fin 3, cutM3 dVals k i = 1 := by
  fin_cases k <;> simp [cutM1, cutM2, cutM3, Fin.sum_univ_three]

private lemma cutEdgePoint_eq_affineCombination
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    cutEdgePoint (T.points 0) (T.points 1) (dVals 0) (dVals 1) =
      Finset.univ.affineCombination ℝ T.points ![1 - cutT1 dVals, cutT1 dVals, 0] ∧
    cutEdgePoint (T.points 0) (T.points 2) (dVals 0) (dVals 2) =
      Finset.univ.affineCombination ℝ T.points ![1 - cutT2 dVals, 0, cutT2 dVals] := by
  refine ⟨?_, ?_⟩
  · rw [cutEdgePoint_eq_lineMap hd0 hd1, AffineMap.lineMap_apply_module,
      Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_three]),
      Fin.sum_univ_three]
    simp [cutT1]
  · rw [cutEdgePoint_eq_lineMap hd0 hd2, AffineMap.lineMap_apply_module,
      Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_three]),
      Fin.sum_univ_three]
    simp [cutT2]

private lemma affineIndependent_of_barycentricWeights
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ k : Fin 3, ∑ i : Fin 3, M k i = 1)
    (hinj : ∀ w : Fin 3 → ℝ, (∀ i : Fin 3, ∑ k : Fin 3, w k * M k i = 0) → ∀ k, w k = 0) :
    AffineIndependent ℝ (fun k : Fin 3 ↦ Finset.univ.affineCombination ℝ T.points (M k)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_vsub
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  rw [Fintype.linearIndependent_iff] at hli
  have hzero : Finset.univ.weightedVSub
      (fun k : Fin 3 ↦ Finset.univ.affineCombination ℝ T.points (M k)) w =
      (∑ k : Fin 3, w k * M k 1) • (T.points 1 -ᵥ T.points 0) +
      (∑ k : Fin 3, w k * M k 2) • (T.points 2 -ᵥ T.points 0) := by
    rw [Finset.weightedVSub_eq_linear_combination (s := Finset.univ) hw_sum]
    have hcomb : ∀ k : Fin 3,
        w k • Finset.univ.affineCombination ℝ T.points (M k) =
        w k • T.points 0 + (w k * M k 1) • (T.points 1 -ᵥ T.points 0) +
          (w k * M k 2) • (T.points 2 -ᵥ T.points 0) := fun k ↦ by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (hrow k)]
      have hk0 : M k 0 = 1 - M k 1 - M k 2 := by
        have hk := hrow k; rw [Fin.sum_univ_three] at hk; linarith
      rw [Fin.sum_univ_three, hk0]
      simp only [vsub_eq_sub]
      module
    have hsum_eq : ∑ k : Fin 3, w k • Finset.univ.affineCombination ℝ T.points (M k) =
        ∑ k : Fin 3, (w k • T.points 0 + (w k * M k 1) • (T.points 1 -ᵥ T.points 0) +
          (w k * M k 2) • (T.points 2 -ᵥ T.points 0)) :=
      Finset.sum_congr rfl fun k _ ↦ hcomb k
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum,
      zero_smul, zero_add, ← Finset.sum_smul, ← Finset.sum_smul]
  rw [hw_vsub] at hzero
  let c : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ ∑ k : Fin 3, w k * M k x.1
  have hc : ∑ x : {x : Fin 3 // x ≠ 0}, c x • (T.points x.1 -ᵥ T.points 0) = 0 := by
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)]
    exact hzero.symm
  have h1 : ∑ k : Fin 3, w k * M k 1 = 0 := hli c hc ⟨1, by decide⟩
  have h2 : ∑ k : Fin 3, w k * M k 2 = 0 := hli c hc ⟨2, by decide⟩
  have h0 : ∑ k : Fin 3, w k * M k 0 = 0 := by
    have htot : ∑ k : Fin 3, w k * (M k 0 + M k 1 + M k 2) = 0 := by
      have hk1 : ∀ k : Fin 3, M k 0 + M k 1 + M k 2 = 1 := fun k ↦ by
        have hk := hrow k; rw [Fin.sum_univ_three] at hk; exact hk
      simp_rw [hk1, mul_one]; exact hw_sum
    simp_rw [mul_add, Finset.sum_add_distrib] at htot
    linarith
  refine hinj w fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma barycentricCoord_of_barycentricWeights
    (T child : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (M : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ k : Fin 3, ∑ i : Fin 3, M k i = 1)
    (hpts : ∀ k : Fin 3, child.points k = Finset.univ.affineCombination ℝ T.points (M k))
    (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ)
    (hu_sum : ∑ k : Fin 3, u k = 1)
    (hu_mul : ∀ i : Fin 3, ∑ k : Fin 3, u k * M k i = barycentricCoord T i x)
    (k : Fin 3) :
    barycentricCoord child k x = u k := by
  have hxT : Finset.univ.affineCombination ℝ T.points (fun i ↦ barycentricCoord T i x) = x := by
    simpa only [barycentricCoord_def, simplexAffineBasis_def] using
      (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hxC : Finset.univ.affineCombination ℝ child.points u = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hu_sum]
    have h1 : ∑ m : Fin 3, u m • child.points m =
        ∑ m : Fin 3, u m • ∑ i : Fin 3, M m i • T.points i :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [hpts m, Finset.affineCombination_eq_linear_combination _ _ _ (hrow m)]
    rw [h1]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h2 : ∑ i : Fin 3, ∑ m : Fin 3, (u m * M m i) • T.points i =
        ∑ i : Fin 3, barycentricCoord T i x • T.points i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul, hu_mul i]
    rw [h2, ← Finset.affineCombination_eq_linear_combination _ _ _ (sum_barycentricCoord T x), hxT]
  conv_lhs => rw [← hxC]
  rw [barycentricCoord_def]
  exact (simplexAffineBasis child).coord_apply_combination_of_mem (Finset.mem_univ k) hu_sum

private lemma cutChild_points_eq_affineCombination
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    (fun k : Fin 3 ↦ Finset.univ.affineCombination ℝ T.points (cutM1 dVals k)) =
      ![T.points 0,
        cutEdgePoint (T.points 0) (T.points 1) (dVals 0) (dVals 1),
        cutEdgePoint (T.points 0) (T.points 2) (dVals 0) (dVals 2)] ∧
    (fun k : Fin 3 ↦ Finset.univ.affineCombination ℝ T.points (cutM2 dVals k)) =
      ![cutEdgePoint (T.points 0) (T.points 1) (dVals 0) (dVals 1),
        T.points 1, T.points 2] ∧
    (fun k : Fin 3 ↦ Finset.univ.affineCombination ℝ T.points (cutM3 dVals k)) =
      ![cutEdgePoint (T.points 0) (T.points 1) (dVals 0) (dVals 1),
        T.points 2,
        cutEdgePoint (T.points 0) (T.points 2) (dVals 0) (dVals 2)] := by
  have he := cutEdgePoint_eq_affineCombination T hd0 hd1 hd2
  refine ⟨?_, ?_, ?_⟩ <;> (funext k; fin_cases k)
  · simp [cutM1, Fin.sum_univ_three]
  · exact he.1.symm
  · exact he.2.symm
  · exact he.1.symm
  · simp [cutM2, Fin.sum_univ_three]
  · simp [cutM2, Fin.sum_univ_three]
  · exact he.1.symm
  · simp [cutM3, Fin.sum_univ_three]
  · exact he.2.symm

/-- Positive-side child triangle `conv(v₀, q₁, q₂)` of a cut triangle `T` with `0 < dVals 0` and
`dVals 1 < 0`, `dVals 2 < 0`. -/
noncomputable def cutChildSimplex1 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (dVals : Fin 3 → ℝ) (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![T.points 0,
    cutEdgePoint (T.points 0) (T.points 1) (dVals 0) (dVals 1),
    cutEdgePoint (T.points 0) (T.points 2) (dVals 0) (dVals 2)]
  independent := by
    rw [← (cutChild_points_eq_affineCombination T hd0 hd1 hd2).1]
    refine affineIndependent_of_barycentricWeights T (cutM1 dVals)
      (fun k ↦ (cutM_row_sum dVals k).1) fun w hw k ↦ ?_
    have ht1 : cutT1 dVals ≠ 0 := div_ne_zero hd0.ne' (by linarith)
    have ht2 : cutT2 dVals ≠ 0 := div_ne_zero hd0.ne' (by linarith)
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    simp only [cutM1, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add,
      mul_one] at hw0 hw1 hw2
    have h_w1 : w 1 = 0 := (mul_eq_zero.mp hw1).resolve_right ht1
    have h_w2 : w 2 = 0 := (mul_eq_zero.mp hw2).resolve_right ht2
    fin_cases k <;> simp only [Fin.reduceFinMk]
    · linarith
    · exact h_w1
    · exact h_w2

/-- First negative-side child triangle `conv(q₁, v₁, v₂)` of a cut triangle `T` with `0 < dVals 0`
and `dVals 1 < 0`, `dVals 2 < 0`. -/
noncomputable def cutChildSimplex2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (dVals : Fin 3 → ℝ) (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![cutEdgePoint (T.points 0) (T.points 1) (dVals 0) (dVals 1), T.points 1, T.points 2]
  independent := by
    rw [← (cutChild_points_eq_affineCombination T hd0 hd1 hd2).2.1]
    refine affineIndependent_of_barycentricWeights T (cutM2 dVals)
      (fun k ↦ (cutM_row_sum dVals k).2.1) fun w hw k ↦ ?_
    have h1t1 : 1 - cutT1 dVals ≠ 0 := by
      have hden : dVals 0 - dVals 1 ≠ 0 := by linarith
      have hsub : 1 - cutT1 dVals = -dVals 1 / (dVals 0 - dVals 1) := by
        dsimp only [cutT1]; field_simp [hden]; ring
      rw [hsub]; exact div_ne_zero (by linarith) hden
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    simp only [cutM2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add,
      mul_one] at hw0 hw1 hw2
    have h_w0 : w 0 = 0 := (mul_eq_zero.mp hw0).resolve_right h1t1
    fin_cases k <;> simp only [Fin.reduceFinMk]
    · exact h_w0
    · linarith
    · exact hw2

/-- Second negative-side child triangle `conv(q₁, v₂, q₂)` of a cut triangle `T` with `0 < dVals 0`
and `dVals 1 < 0`, `dVals 2 < 0`. -/
noncomputable def cutChildSimplex3 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (dVals : Fin 3 → ℝ) (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![cutEdgePoint (T.points 0) (T.points 1) (dVals 0) (dVals 1),
    T.points 2,
    cutEdgePoint (T.points 0) (T.points 2) (dVals 0) (dVals 2)]
  independent := by
    rw [← (cutChild_points_eq_affineCombination T hd0 hd1 hd2).2.2]
    refine affineIndependent_of_barycentricWeights T (cutM3 dVals)
      (fun k ↦ (cutM_row_sum dVals k).2.2) fun w hw k ↦ ?_
    have ht1 : cutT1 dVals ≠ 0 := div_ne_zero hd0.ne' (by linarith)
    have h1t2 : 1 - cutT2 dVals ≠ 0 := by
      have hden : dVals 0 - dVals 2 ≠ 0 := by linarith
      have hsub : 1 - cutT2 dVals = -dVals 2 / (dVals 0 - dVals 2) := by
        dsimp only [cutT2]; field_simp [hden]; ring
      rw [hsub]; exact div_ne_zero (by linarith) hden
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    simp only [cutM3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add,
      mul_one] at hw0 hw1 hw2
    have h_w0 : w 0 = 0 := (mul_eq_zero.mp hw1).resolve_right ht1
    rw [h_w0, zero_mul, zero_add] at hw0
    have h_w2 : w 2 = 0 := (mul_eq_zero.mp hw0).resolve_right h1t2
    fin_cases k <;> simp only [Fin.reduceFinMk]
    · exact h_w0
    · linarith
    · exact h_w2

private lemma barycentricCoord_cutChildSimplices
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let c1 := cutChildSimplex1 T dVals hd0 hd1 hd2
    let c2 := cutChildSimplex2 T dVals hd0 hd1 hd2
    let c3 := cutChildSimplex3 T dVals hd0 hd1 hd2
    let l0 := barycentricCoord T 0 x
    let l1 := barycentricCoord T 1 x
    let l2 := barycentricCoord T 2 x
    let s1 := dInterp T dVals x
    let s2 := dVals 0 * l0 + dVals 1 * l1
    (barycentricCoord c1 0 x = s1 / dVals 0 ∧
      barycentricCoord c1 1 x = ((dVals 0 - dVals 1) / dVals 0) * l1 ∧
      barycentricCoord c1 2 x = ((dVals 0 - dVals 2) / dVals 0) * l2) ∧
    (barycentricCoord c2 0 x = ((dVals 0 - dVals 1) / (-dVals 1)) * l0 ∧
      barycentricCoord c2 1 x = (-s2) / (-dVals 1) ∧
      barycentricCoord c2 2 x = l2) ∧
    (barycentricCoord c3 0 x = ((dVals 0 - dVals 1) / dVals 0) * l1 ∧
      barycentricCoord c3 1 x = (-s1) / (-dVals 2) ∧
      barycentricCoord c3 2 x = ((dVals 0 - dVals 2) / (dVals 0 * (-dVals 2))) * s2) := by
  intro c1 c2 c3 l0 l1 l2 s1 s2
  have hden1 : dVals 0 - dVals 1 ≠ 0 := by linarith
  have hden2 : dVals 0 - dVals 2 ≠ 0 := by linarith
  have hd0ne : dVals 0 ≠ 0 := hd0.ne'
  have hd1ne : dVals 1 ≠ 0 := hd1.ne
  have hd2ne : dVals 2 ≠ 0 := hd2.ne
  have hsumT : l0 + l1 + l2 = 1 := by
    have h := sum_barycentricCoord T x; rw [Fin.sum_univ_three] at h; exact h
  have hs1 : s1 = dVals 0 * l0 + dVals 1 * l1 + dVals 2 * l2 := by
    dsimp only [s1, l0, l1, l2]; rw [dInterp_apply, Fin.sum_univ_three]
  have hp := cutChild_points_eq_affineCombination T hd0 hd1 hd2
  refine ⟨?_, ?_, ?_⟩
  · let u : Fin 3 → ℝ :=
      ![s1 / dVals 0, ((dVals 0 - dVals 1) / dVals 0) * l1, ((dVals 0 - dVals 2) / dVals 0) * l2]
    have hpts : ∀ k : Fin 3,
        c1.points k = Finset.univ.affineCombination ℝ T.points (cutM1 dVals k) :=
      fun k ↦ (congr_fun hp.1 k).symm
    have hu_sum : ∑ k : Fin 3, u k = 1 := by
      simp only [u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hs1]
      field_simp [hd0ne]
      have h : dVals 0 * (l0 + l1 + l2) = dVals 0 * 1 := by rw [hsumT]
      linarith
    have hu_mul : ∀ i : Fin 3, ∑ k : Fin 3, u k * cutM1 dVals k i = barycentricCoord T i x :=
      fun i ↦ by
        fin_cases i <;>
          simp only [Fin.reduceFinMk, u, cutM1, cutT1, cutT2, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, hs1] <;>
          dsimp only [l0, l1, l2]
        · field_simp [hd0ne, hden1, hden2]; ring
        · field_simp [hd0ne, hden1]; ring
        · field_simp [hd0ne, hden2]; ring
    exact ⟨barycentricCoord_of_barycentricWeights T c1 (cutM1 dVals)
        (fun k ↦ (cutM_row_sum dVals k).1) hpts x u hu_sum hu_mul 0,
      barycentricCoord_of_barycentricWeights T c1 (cutM1 dVals)
        (fun k ↦ (cutM_row_sum dVals k).1) hpts x u hu_sum hu_mul 1,
      barycentricCoord_of_barycentricWeights T c1 (cutM1 dVals)
        (fun k ↦ (cutM_row_sum dVals k).1) hpts x u hu_sum hu_mul 2⟩
  · let u : Fin 3 → ℝ :=
      ![((dVals 0 - dVals 1) / (-dVals 1)) * l0, (-s2) / (-dVals 1), l2]
    have hpts : ∀ k : Fin 3,
        c2.points k = Finset.univ.affineCombination ℝ T.points (cutM2 dVals k) :=
      fun k ↦ (congr_fun hp.2.1 k).symm
    have hu_sum : ∑ k : Fin 3, u k = 1 := by
      simp only [u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, s2]
      field_simp [hd1ne]
      have h : dVals 1 * (l0 + l1 + l2) = dVals 1 * 1 := by rw [hsumT]
      linarith
    have hu_mul : ∀ i : Fin 3, ∑ k : Fin 3, u k * cutM2 dVals k i = barycentricCoord T i x :=
      fun i ↦ by
        fin_cases i <;>
          simp only [Fin.reduceFinMk, u, cutM2, cutT1, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, s2] <;>
          dsimp only [l0, l1, l2]
        · field_simp [hd1ne, hden1]; ring
        · field_simp [hd1ne, hden1]; ring
        · ring
    exact ⟨barycentricCoord_of_barycentricWeights T c2 (cutM2 dVals)
        (fun k ↦ (cutM_row_sum dVals k).2.1) hpts x u hu_sum hu_mul 0,
      barycentricCoord_of_barycentricWeights T c2 (cutM2 dVals)
        (fun k ↦ (cutM_row_sum dVals k).2.1) hpts x u hu_sum hu_mul 1,
      barycentricCoord_of_barycentricWeights T c2 (cutM2 dVals)
        (fun k ↦ (cutM_row_sum dVals k).2.1) hpts x u hu_sum hu_mul 2⟩
  · let u : Fin 3 → ℝ :=
      ![((dVals 0 - dVals 1) / dVals 0) * l1,
        (-s1) / (-dVals 2),
        ((dVals 0 - dVals 2) / (dVals 0 * (-dVals 2))) * s2]
    have hpts : ∀ k : Fin 3,
        c3.points k = Finset.univ.affineCombination ℝ T.points (cutM3 dVals k) :=
      fun k ↦ (congr_fun hp.2.2 k).symm
    have hu_sum : ∑ k : Fin 3, u k = 1 := by
      simp only [u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hs1, s2]
      field_simp [hd0ne, hd2ne]
      have h : (dVals 0 * dVals 2) * (l0 + l1 + l2) = (dVals 0 * dVals 2) * 1 := by rw [hsumT]
      linarith
    have hu_mul : ∀ i : Fin 3, ∑ k : Fin 3, u k * cutM3 dVals k i = barycentricCoord T i x :=
      fun i ↦ by
        fin_cases i <;>
          simp only [Fin.reduceFinMk, u, cutM3, cutT1, cutT2, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, hs1, s2] <;>
          dsimp only [l0, l1, l2]
        · field_simp [hd0ne, hd2ne, hden1, hden2]; ring
        · field_simp [hd0ne, hden1]; ring
        · field_simp [hd0ne, hd2ne, hden2]; ring
    exact ⟨barycentricCoord_of_barycentricWeights T c3 (cutM3 dVals)
        (fun k ↦ (cutM_row_sum dVals k).2.2) hpts x u hu_sum hu_mul 0,
      barycentricCoord_of_barycentricWeights T c3 (cutM3 dVals)
        (fun k ↦ (cutM_row_sum dVals k).2.2) hpts x u hu_sum hu_mul 1,
      barycentricCoord_of_barycentricWeights T c3 (cutM3 dVals)
        (fun k ↦ (cutM_row_sum dVals k).2.2) hpts x u hu_sum hu_mul 2⟩

private lemma mem_cutChildSimplices_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let c1 := cutChildSimplex1 T dVals hd0 hd1 hd2
    let c2 := cutChildSimplex2 T dVals hd0 hd1 hd2
    let c3 := cutChildSimplex3 T dVals hd0 hd1 hd2
    let l0 := barycentricCoord T 0 x
    let l1 := barycentricCoord T 1 x
    let l2 := barycentricCoord T 2 x
    let s1 := dInterp T dVals x
    let s2 := dVals 0 * l0 + dVals 1 * l1
    (x ∈ c1.closedInterior ↔ 0 ≤ s1 ∧ 0 ≤ l1 ∧ 0 ≤ l2) ∧
    (x ∈ c2.closedInterior ↔ 0 ≤ l0 ∧ s2 ≤ 0 ∧ 0 ≤ l2) ∧
    (x ∈ c3.closedInterior ↔ 0 ≤ l1 ∧ s1 ≤ 0 ∧ 0 ≤ s2) := by
  intro c1 c2 c3 l0 l1 l2 s1 s2
  have hk1 : 0 < (dVals 0 - dVals 1) / dVals 0 := div_pos (by linarith) hd0
  have hk2 : 0 < (dVals 0 - dVals 2) / dVals 0 := div_pos (by linarith) hd0
  have hk3 : 0 < (dVals 0 - dVals 1) / (-dVals 1) := div_pos (by linarith) (by linarith)
  have hk4 : 0 < (dVals 0 - dVals 2) / (dVals 0 * (-dVals 2)) :=
    div_pos (by linarith) (mul_pos hd0 (by linarith))
  have hb := barycentricCoord_cutChildSimplices T hd0 hd1 hd2 x
  dsimp only at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedInterior_iff_barycentricCoord_nonneg, Fin.forall_iff_succ]
    simp only [Fin.isValue, Fin.forall_iff_succ, IsEmpty.forall_iff, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [hb.1.1, hb.1.2.1, hb.1.2.2, div_eq_mul_inv,
      mul_nonneg_iff_of_pos_right (inv_pos.mpr hd0),
      mul_nonneg_iff_of_pos_left hk1, mul_nonneg_iff_of_pos_left hk2]
  · rw [mem_closedInterior_iff_barycentricCoord_nonneg, Fin.forall_iff_succ]
    simp only [Fin.isValue, Fin.forall_iff_succ, IsEmpty.forall_iff, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2, mul_nonneg_iff_of_pos_left hk3, div_eq_mul_inv,
      mul_nonneg_iff_of_pos_right (inv_pos.mpr (by linarith : 0 < -dVals 1)), neg_nonneg]
  · rw [mem_closedInterior_iff_barycentricCoord_nonneg, Fin.forall_iff_succ]
    simp only [Fin.isValue, Fin.forall_iff_succ, IsEmpty.forall_iff, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, mul_nonneg_iff_of_pos_left hk1, div_eq_mul_inv,
      mul_nonneg_iff_of_pos_right (inv_pos.mpr (by linarith : 0 < -dVals 2)), neg_nonneg,
      mul_nonneg_iff_of_pos_left hk4]

/-- **3-child-triangle partition identity**: for any cut triangle `T` with `0 < dVals 0`,
`dVals 1 < 0`, `dVals 2 < 0`, `T.closedInterior` equals the union of the closed interiors of the
three child triangles `cutChildSimplex1`, `cutChildSimplex2`, and `cutChildSimplex3`. -/
theorem closedInterior_eq_union_cutChildSimplices
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    T.closedInterior =
      (cutChildSimplex1 T dVals hd0 hd1 hd2).closedInterior ∪
        (cutChildSimplex2 T dVals hd0 hd1 hd2).closedInterior ∪
        (cutChildSimplex3 T dVals hd0 hd1 hd2).closedInterior := by
  ext x
  have hm := mem_cutChildSimplices_iff T hd0 hd1 hd2 x
  dsimp only at hm
  have hs1 : dInterp T dVals x =
      dVals 0 * barycentricCoord T 0 x + dVals 1 * barycentricCoord T 1 x +
        dVals 2 * barycentricCoord T 2 x := by
    rw [dInterp_apply, Fin.sum_univ_three]
  rw [mem_closedInterior_iff_barycentricCoord_nonneg, Fin.forall_iff_succ]
  simp only [Fin.isValue, Fin.forall_iff_succ, IsEmpty.forall_iff, and_true,
    Set.mem_union, hm.1, hm.2.1, hm.2.2]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases le_total 0 (dInterp T dVals x) with hp | hn
    · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
    · rcases le_total (dVals 0 * barycentricCoord T 0 x + dVals 1 * barycentricCoord T 1 x) 0 with
        hs2n | hs2p
      · exact Or.inl (Or.inr ⟨h0, hs2n, h2⟩)
      · exact Or.inr ⟨h1, hn, hs2p⟩
  · rintro ((⟨hp, h1, h2⟩ | ⟨h0, hs2n, h2⟩) | ⟨h1, hn, hs2p⟩)
    · have h0 : 0 ≤ barycentricCoord T 0 x := by nlinarith
      exact ⟨h0, h1, h2⟩
    · have h1 : 0 ≤ barycentricCoord T 1 x := by nlinarith
      exact ⟨h0, h1, h2⟩
    · have h0 : 0 ≤ barycentricCoord T 0 x := by nlinarith
      have h2 : 0 ≤ barycentricCoord T 2 x := by nlinarith
      exact ⟨h0, h1, h2⟩

/-- **Pairwise disjoint interiors** of the three child triangles subdividing a cut triangle `T`. -/
theorem disjoint_interior_cutChildSimplices
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    Disjoint (interior (cutChildSimplex1 T dVals hd0 hd1 hd2).closedInterior)
        (interior (cutChildSimplex2 T dVals hd0 hd1 hd2).closedInterior) ∧
      Disjoint (interior (cutChildSimplex1 T dVals hd0 hd1 hd2).closedInterior)
        (interior (cutChildSimplex3 T dVals hd0 hd1 hd2).closedInterior) ∧
      Disjoint (interior (cutChildSimplex2 T dVals hd0 hd1 hd2).closedInterior)
        (interior (cutChildSimplex3 T dVals hd0 hd1 hd2).closedInterior) := by
  have hk1 : 0 < (dVals 0 - dVals 1) / dVals 0 := div_pos (by linarith) hd0
  have hk2 : 0 < (dVals 0 - dVals 2) / dVals 0 := div_pos (by linarith) hd0
  have hk3 : 0 < (dVals 0 - dVals 1) / (-dVals 1) := div_pos (by linarith) (by linarith)
  have hk4 : 0 < (dVals 0 - dVals 2) / (dVals 0 * (-dVals 2)) :=
    div_pos (by linarith) (mul_pos hd0 (by linarith))
  have hint : ∀ x : EuclideanSpace ℝ (Fin 2),
      let c1 := cutChildSimplex1 T dVals hd0 hd1 hd2
      let c2 := cutChildSimplex2 T dVals hd0 hd1 hd2
      let c3 := cutChildSimplex3 T dVals hd0 hd1 hd2
      (x ∈ interior c1.closedInterior ↔
        0 < dInterp T dVals x ∧ 0 < barycentricCoord T 1 x ∧ 0 < barycentricCoord T 2 x) ∧
      (x ∈ interior c2.closedInterior ↔
        0 < barycentricCoord T 0 x ∧
        dVals 0 * barycentricCoord T 0 x + dVals 1 * barycentricCoord T 1 x < 0 ∧
        0 < barycentricCoord T 2 x) ∧
      (x ∈ interior c3.closedInterior ↔
        0 < barycentricCoord T 1 x ∧ dInterp T dVals x < 0 ∧
        0 < dVals 0 * barycentricCoord T 0 x + dVals 1 * barycentricCoord T 1 x) := fun x ↦ by
    have hb := barycentricCoord_cutChildSimplices T hd0 hd1 hd2 x
    dsimp only at hb ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_interior_closedInterior_iff_barycentricCoord_pos, Fin.forall_iff_succ]
      simp only [Fin.isValue, Fin.forall_iff_succ, IsEmpty.forall_iff, and_true,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [hb.1.1, hb.1.2.1, hb.1.2.2, div_eq_mul_inv,
        mul_pos_iff_of_pos_right (inv_pos.mpr hd0),
        mul_pos_iff_of_pos_left hk1, mul_pos_iff_of_pos_left hk2]
    · rw [mem_interior_closedInterior_iff_barycentricCoord_pos, Fin.forall_iff_succ]
      simp only [Fin.isValue, Fin.forall_iff_succ, IsEmpty.forall_iff, and_true,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2, mul_pos_iff_of_pos_left hk3, div_eq_mul_inv,
        mul_pos_iff_of_pos_right (inv_pos.mpr (by linarith : 0 < -dVals 1)), neg_pos]
    · rw [mem_interior_closedInterior_iff_barycentricCoord_pos, Fin.forall_iff_succ]
      simp only [Fin.isValue, Fin.forall_iff_succ, IsEmpty.forall_iff, and_true,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, mul_pos_iff_of_pos_left hk1, div_eq_mul_inv,
        mul_pos_iff_of_pos_right (inv_pos.mpr (by linarith : 0 < -dVals 2)), neg_pos,
        mul_pos_iff_of_pos_left hk4]
  refine ⟨Set.disjoint_left.mpr fun x h1 h2 ↦ ?_, Set.disjoint_left.mpr fun x h1 h3 ↦ ?_,
    Set.disjoint_left.mpr fun x h2 h3 ↦ ?_⟩
  · obtain ⟨hs1, _, hl2⟩ := (hint x).1.mp h1
    obtain ⟨_, hs2, _⟩ := (hint x).2.1.mp h2
    have hs1_eq : dInterp T dVals x =
        dVals 0 * barycentricCoord T 0 x + dVals 1 * barycentricCoord T 1 x +
          dVals 2 * barycentricCoord T 2 x := by
      rw [dInterp_apply, Fin.sum_univ_three]
    nlinarith
  · obtain ⟨hs1p, _, _⟩ := (hint x).1.mp h1
    obtain ⟨_, hs1n, _⟩ := (hint x).2.2.mp h3
    linarith
  · obtain ⟨_, hs2n, _⟩ := (hint x).2.1.mp h2
    obtain ⟨_, _, hs2p⟩ := (hint x).2.2.mp h3
    linarith

/-- **Exact affine restriction on child triangles**: on each of the three child triangles
`cutChildSimplex1`, `cutChildSimplex2`, `cutChildSimplex3`, `simplexMoesHat T dVals` agrees with
the global affine map `simplexMoesHatPosAffine` (on child 1) or `simplexMoesHatNegAffine` (on
children 2 and 3). -/
theorem simplexMoesHat_eq_affine_on_cutChildSimplices
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {dVals : Fin 3 → ℝ} (hd0 : 0 < dVals 0) (hd1 : dVals 1 < 0) (hd2 : dVals 2 < 0) :
    (∀ x ∈ (cutChildSimplex1 T dVals hd0 hd1 hd2).closedInterior,
      simplexMoesHat T dVals x = simplexMoesHatPosAffine T dVals x) ∧
    (∀ x ∈ (cutChildSimplex2 T dVals hd0 hd1 hd2).closedInterior,
      simplexMoesHat T dVals x = simplexMoesHatNegAffine T dVals x) ∧
    (∀ x ∈ (cutChildSimplex3 T dVals hd0 hd1 hd2).closedInterior,
      simplexMoesHat T dVals x = simplexMoesHatNegAffine T dVals x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hm := (mem_cutChildSimplices_iff T hd0 hd1 hd2 x).1.mp hx
    exact simplexMoesHat_eq_posAffine T dVals hm.1
  · have hm := (mem_cutChildSimplices_iff T hd0 hd1 hd2 x).2.1.mp hx
    have hs1 : dInterp T dVals x =
        dVals 0 * barycentricCoord T 0 x + dVals 1 * barycentricCoord T 1 x +
          dVals 2 * barycentricCoord T 2 x := by
      rw [dInterp_apply, Fin.sum_univ_three]
    exact simplexMoesHat_eq_negAffine T dVals (by nlinarith)
  · have hm := (mem_cutChildSimplices_iff T hd0 hd1 hd2 x).2.2.mp hx
    exact simplexMoesHat_eq_negAffine T dVals hm.2.1

end CutTriangleSubdivision

/-! ### 4. Concrete Witnesses (`refTriangle2D`) -/

section Witnesses

/-- **Concrete cut-triangle and uncut-triangle witness** on `refTriangle2D`:
1. For `dCut = ![1, -1, -1]`: `simplexMoesHat` vanishes at `(0, 0)`, equals `1` at the edge
   cut midpoints `(1/2, 0)` and `(0, 1/2)`, equals `2/3` at the barycenter `(1/3, 1/3)`, has
   gradient jump `enrichedGradJump (1 / 2) = (-2, -2)`, and its 3 child triangles are
   nondegenerate (`AffineIndependent`), cover `refTriangle2D.closedInterior`, and have
   pairwise disjoint interiors.
2. For `dUncut = ![1, 2, 3]`: `simplexMoesHat` vanishes identically on
   `refTriangle2D.closedInterior`. -/
theorem exists_cutTriangle_enriched_witness :
    let dCut : Fin 3 → ℝ := ![1, -1, -1]
    let hd0 : 0 < dCut 0 := by simp [dCut]
    let hd1 : dCut 1 < 0 := by simp [dCut]
    let hd2 : dCut 2 < 0 := by simp [dCut]
    let c1 := cutChildSimplex1 refTriangle2D dCut hd0 hd1 hd2
    let c2 := cutChildSimplex2 refTriangle2D dCut hd0 hd1 hd2
    let c3 := cutChildSimplex3 refTriangle2D dCut hd0 hd1 hd2
    simplexMoesHat refTriangle2D dCut (WithLp.toLp 2 ![0, 0]) = 0 ∧
    simplexMoesHat refTriangle2D dCut (WithLp.toLp 2 ![1 / 2, 0]) = 1 ∧
    simplexMoesHat refTriangle2D dCut (WithLp.toLp 2 ![0, 1 / 2]) = 1 ∧
    simplexMoesHat refTriangle2D dCut (WithLp.toLp 2 ![1 / 3, 1 / 3]) = 2 / 3 ∧
    enrichedGradJump (1 / 2) refTriangle2D dCut = WithLp.toLp 2 ![-2, -2] ∧
    AffineIndependent ℝ c1.points ∧
    AffineIndependent ℝ c2.points ∧
    AffineIndependent ℝ c3.points ∧
    refTriangle2D.closedInterior =
      c1.closedInterior ∪ c2.closedInterior ∪ c3.closedInterior ∧
    Disjoint (interior c1.closedInterior) (interior c2.closedInterior) ∧
    Disjoint (interior c1.closedInterior) (interior c3.closedInterior) ∧
    Disjoint (interior c2.closedInterior) (interior c3.closedInterior) ∧
    (∀ x ∈ refTriangle2D.closedInterior,
      simplexMoesHat refTriangle2D ![1, 2, 3] x = 0) := by
  let dCut : Fin 3 → ℝ := ![1, -1, -1]
  have hd0 : 0 < dCut 0 := by simp [dCut]
  have hd1 : dCut 1 < 0 := by simp [dCut]
  have hd2 : dCut 2 < 0 := by simp [dCut]
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
      simplexMoesHat refTriangle2D dCut x =
        1 - |1 - 2 * x.ofLp 0 - 2 * x.ofLp 1| := fun x ↦ by
    rw [simplexMoesHat_apply, dAbsInterp_apply, dInterp_apply, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have hb := barycentricCoord_refTriangle2D x
    rw [hb.1, hb.2.1, hb.2.2]
    simp only [dCut, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, abs_one, abs_neg]
    ring_nf
  have hgrad : affineGrad (dInterp refTriangle2D dCut) = WithLp.toLp 2 ![-2, -2] := by
    ext j
    have hdiff := inner_affineGrad_sub (dInterp refTriangle2D dCut) 0
      (EuclideanSpace.single j (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hdiff
    rw [hdiff, dInterp_apply, dInterp_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    have hb0 := barycentricCoord_refTriangle2D 0
    have hb1 := barycentricCoord_refTriangle2D (EuclideanSpace.single j (1 : ℝ))
    rw [hb0.1, hb0.2.1, hb0.2.2, hb1.1, hb1.2.1, hb1.2.2]
    fin_cases j <;> simp [dCut] <;> norm_num
  have hdisj := disjoint_interior_cutChildSimplices refTriangle2D hd0 hd1 hd2
  refine ⟨?_, ?_, ?_, ?_, ?_,
    (cutChildSimplex1 refTriangle2D dCut hd0 hd1 hd2).independent,
    (cutChildSimplex2 refTriangle2D dCut hd0 hd1 hd2).independent,
    (cutChildSimplex3 refTriangle2D dCut hd0 hd1 hd2).independent,
    closedInterior_eq_union_cutChildSimplices refTriangle2D hd0 hd1 hd2,
    hdisj.1, hdisj.2.1, hdisj.2.2, fun x hx ↦ ?_⟩
  · rw [heval]; norm_num
  · rw [heval]; norm_num
  · rw [heval]; norm_num
  · rw [heval]; norm_num
  · rw [enrichedGradJump_def, hgrad]
    ext j; fin_cases j <;> simp
  · refine simplexMoesHat_eq_zero_of_uncut_nonneg refTriangle2D hx fun i ↦ ?_
    fin_cases i <;> norm_num

end Witnesses

end FiniteElement

end
