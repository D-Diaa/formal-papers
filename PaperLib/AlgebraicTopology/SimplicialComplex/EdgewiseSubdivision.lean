/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Fatness
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric realization and Euclidean edge bounds of edgewise subdivisions

This module connects the combinatorial `k`-th edgewise subdivision of an ordered simplicial
complex (`PreAbstractSimplicialComplex.edgewiseSubdivision`, `TauCeti.edgewisePoint`, and
`AbstractSimplicialComplex.edgewiseSubdivisionRealizationHomeomorph`) to affine placements of
vertices in a real vector or inner product space `E`, and establishes exact Euclidean edge-length
identities and sharp diameter contraction bounds across dimensions.

## Main definitions

* `PreAbstractSimplicialComplex.edgewiseAffineVertex`: the image of a monotone `k`-tuple `u` under
  an affine vertex placement `v : ι → E`, namely `(k : ℝ)⁻¹ • ∑ l, v (u l)`.
* `AbstractSimplicialComplex.affineRealizationMap`: the affine map `K.Realization → E` induced
  by a vertex placement `v : ι → E`.

## Main results

* `EuclideanGeometry.tetrahedron_oppositeMidpoint_dist_sq` and
  `EuclideanGeometry.tetrahedron_oppositeMidpoint_dist_eq`: the exact distance between the
  midpoints of two opposite edges of a tetrahedron in any real inner product space.
* `EuclideanGeometry.exists_tetrahedron_oppositeMidpoint_dist_gt` and
  `EuclideanGeometry.exists_affineIndependent_tetrahedron_oppositeMidpoint_dist_gt`: sharpness
  witnesses showing that opposite-midpoint edges in dimension `3` can approach the full diameter
  `δ` of the tetrahedron, ruling out uniform contraction factors `α < 1`.
* `AbstractSimplicialComplex.affineRealizationMap_edgewiseSubdivisionRealizationHomeomorph`:
  compatibility of the realization homeomorphism of the edgewise subdivision with affine vertex
  placements.
* `PreAbstractSimplicialComplex.norm_edgewiseAffineVertex_sub_sq_eq`: the exact squared-norm
  expansion for the difference of two `k`-point averages in a real inner product space.
* `PreAbstractSimplicialComplex.edgewiseSubdivision_edge_norm_le`,
  `PreAbstractSimplicialComplex.edgewiseSubdivision_edge_norm_le_two_dim`, and
  `PreAbstractSimplicialComplex.edgewiseSubdivision_equilateral_edge_norm_le`: sharp Euclidean
  edge-length bounds `((d + 1) / 2) / k * δ` for arbitrary `d`-simplices of diameter `δ`,
  `1 / k * δ` in dimensions `d ≤ 2`, and `√((d + 1) / 2) / k * δ` for equilateral simplices,
  together with `k = 2 ^ n` specializations and sharpness witnesses in dimension `d ≥ 3`
  (including an affinely independent tetrahedral witness
  `PreAbstractSimplicialComplex.exists_affineIndependent_edgewiseSubdivision_pow_two_edge_norm_gt`).

All results are proved under standard Lean axioms.
-/

public section

open Finset

namespace EuclideanGeometry

section OppositeMidpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space, the squared distance between the midpoints of two opposite
edges `v₀v₁` and `v₂v₃` of a four-point configuration is one quarter of the sum of the squared
lengths of the four cross edges minus the two opposite edges. -/
theorem tetrahedron_oppositeMidpoint_dist_sq (v₀ v₁ v₂ v₃ : E) :
    ‖midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃‖ ^ 2 =
      (1 / 4 : ℝ) * (‖v₀ - v₂‖ ^ 2 + ‖v₀ - v₃‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 + ‖v₁ - v₃‖ ^ 2 -
        ‖v₀ - v₁‖ ^ 2 - ‖v₂ - v₃‖ ^ 2) := by
  have hm : v₀ - v₂ + (v₁ - v₃) = (2 : ℝ) • (midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃) := by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, ← smul_sub, smul_smul]
    norm_num [invOf_eq_inv]
    module
  have hm' : v₀ - v₃ + (v₁ - v₂) = (2 : ℝ) • (midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃) := by
    rw [← hm]
    module
  have hd₁ : v₀ - v₂ - (v₁ - v₃) = v₀ - v₁ - (v₂ - v₃) := by module
  have hd₂ : v₀ - v₃ - (v₁ - v₂) = v₀ - v₁ + (v₂ - v₃) := by module
  have hp₁ := parallelogram_law_with_norm ℝ (v₀ - v₂) (v₁ - v₃)
  have hp₂ := parallelogram_law_with_norm ℝ (v₀ - v₃) (v₁ - v₂)
  have hp₃ := parallelogram_law_with_norm ℝ (v₀ - v₁) (v₂ - v₃)
  rw [hm, hd₁, norm_smul, Real.norm_ofNat] at hp₁
  rw [hm', hd₂, norm_smul, Real.norm_ofNat] at hp₂
  linarith

/-- In any real inner product space, the distance between the midpoints of two opposite edges
`v₀v₁` and `v₂v₃` equals half the square root of the alternating sum of squared edge lengths. -/
theorem tetrahedron_oppositeMidpoint_dist_eq (v₀ v₁ v₂ v₃ : E) :
    ‖midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃‖ =
      (1 / 2 : ℝ) * Real.sqrt (‖v₀ - v₂‖ ^ 2 + ‖v₀ - v₃‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 + ‖v₁ - v₃‖ ^ 2 -
        ‖v₀ - v₁‖ ^ 2 - ‖v₂ - v₃‖ ^ 2) := by
  have hsq := tetrahedron_oppositeMidpoint_dist_sq v₀ v₁ v₂ v₃
  have hnonneg :
      0 ≤ ‖v₀ - v₂‖ ^ 2 + ‖v₀ - v₃‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 + ‖v₁ - v₃‖ ^ 2 -
        ‖v₀ - v₁‖ ^ 2 - ‖v₂ - v₃‖ ^ 2 := by
    have h0 : 0 ≤ ‖midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃‖ ^ 2 := sq_nonneg _
    linarith
  have hsqrt :
      Real.sqrt (‖v₀ - v₂‖ ^ 2 + ‖v₀ - v₃‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 + ‖v₁ - v₃‖ ^ 2 -
        ‖v₀ - v₁‖ ^ 2 - ‖v₂ - v₃‖ ^ 2) =
        2 * ‖midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃‖ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃‖)]
    congr 1
    linarith
  linarith

private lemma exists_unit_vector [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- In any nontrivial real inner product space, for every diameter `δ > 0` and every `α < 1`,
there exists a four-point configuration of diameter at most `δ` whose opposite-edge midpoints
are at distance strictly greater than `α * δ`. -/
theorem exists_tetrahedron_oppositeMidpoint_dist_gt [Nontrivial E] {δ α : ℝ}
    (hδ : 0 < δ) (hα : α < 1) :
    ∃ v₀ v₁ v₂ v₃ : E,
      (∀ i j : Fin 4, ‖![v₀, v₁, v₂, v₃] i - ![v₀, v₁, v₂, v₃] j‖ ≤ δ) ∧
        α * δ < ‖midpoint ℝ v₀ v₁ - midpoint ℝ v₂ v₃‖ := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  set ε : ℝ := min (δ / 4) (((1 - α) * δ) / 2)
  have hε_pos : 0 < ε := by
    have h1 : 0 < δ / 4 := by linarith
    have h2 : 0 < ((1 - α) * δ) / 2 := by
      have : 0 < (1 - α) * δ := mul_pos (sub_pos.mpr hα) hδ
      linarith
    exact lt_min h1 h2
  have hε_le_quarter : ε ≤ δ / 4 := min_le_left _ _
  have hε_lt : ε < (1 - α) * δ := by
    have hle : ε ≤ ((1 - α) * δ) / 2 := min_le_right _ _
    have hpos : 0 < (1 - α) * δ := mul_pos (sub_pos.mpr hα) hδ
    linarith
  refine ⟨(δ / 2) • e, (δ / 2 - ε) • e, (-δ / 2 + ε) • e, (-δ / 2) • e, ?_, ?_⟩
  · intro i j
    have hnorm (c d : ℝ) (hcd : |c - d| ≤ δ) : ‖c • e - d • e‖ ≤ δ := by
      rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hcd
    fin_cases i <;> fin_cases j <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      refine hnorm _ _ (abs_le.mpr ⟨?_, ?_⟩) <;> linarith
  · have hm01 : midpoint ℝ ((δ / 2) • e) ((δ / 2 - ε) • e) = ((δ - ε) / 2) • e := by
      rw [midpoint_eq_smul_add, ← add_smul, smul_smul]
      norm_num [invOf_eq_inv]
      congr 1
      ring
    have hm23 : midpoint ℝ ((-δ / 2 + ε) • e) ((-δ / 2) • e) = (-((δ - ε) / 2)) • e := by
      rw [midpoint_eq_smul_add, ← add_smul, smul_smul]
      norm_num [invOf_eq_inv]
      rw [← neg_smul]
      congr 1
      ring
    rw [hm01, hm23, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith

/-- In `ℝ³`, for every `δ > 0` and `α < 1`, there exists an affinely independent tetrahedron
of diameter at most `δ` whose opposite-edge midpoints are at distance strictly greater than
`α * δ`. -/
theorem exists_affineIndependent_tetrahedron_oppositeMidpoint_dist_gt {δ α : ℝ}
    (hδ : 0 < δ) (hα : α < 1) :
    ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
      AffineIndependent ℝ v ∧
        (∀ i j : Fin 4, ‖v i - v j‖ ≤ δ) ∧
        α * δ < ‖midpoint ℝ (v 0) (v 1) - midpoint ℝ (v 2) (v 3)‖ := by
  set α₀ : ℝ := max α 0
  have hα₀_nonneg : 0 ≤ α₀ := le_max_right _ _
  have hα₀_lt : α₀ < 1 := max_lt hα zero_lt_one
  set ε : ℝ := min (δ / 2) (δ * Real.sqrt (1 - α₀ ^ 2))
  have h1m : 0 < 1 - α₀ ^ 2 := by nlinarith
  have hε_pos : 0 < ε := lt_min (by linarith) (mul_pos hδ (Real.sqrt_pos.mpr h1m))
  have hε_le_half : ε ≤ δ / 2 := min_le_left _ _
  have hε_sq_lt : ε ^ 2 < 2 * (1 - α₀ ^ 2) * δ ^ 2 := by
    have hle : ε ≤ δ * Real.sqrt (1 - α₀ ^ 2) := min_le_right _ _
    have hsq : ε ^ 2 ≤ (δ * Real.sqrt (1 - α₀ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hε_pos.le hle 2
    rw [mul_pow, Real.sq_sqrt h1m.le] at hsq
    have hpos : 0 < (1 - α₀ ^ 2) * δ ^ 2 := mul_pos h1m (sq_pos_of_pos hδ)
    linarith
  set r : ℝ := Real.sqrt (δ ^ 2 - ε ^ 2 / 2)
  have hr_arg_pos : 0 < δ ^ 2 - ε ^ 2 / 2 := by nlinarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg_pos
  have hr_sq : r ^ 2 = δ ^ 2 - ε ^ 2 / 2 := Real.sq_sqrt hr_arg_pos.le
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![ (r / 2) • e₀ + (ε / 2) • e₁,
       (r / 2) • e₀ - (ε / 2) • e₁,
      -(r / 2) • e₀ + (ε / 2) • e₂,
      -(r / 2) • e₀ - (ε / 2) • e₂ ]
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    have h0 : g ⟨2, by decide⟩ * (-(r / 2) - r / 2) +
        g ⟨3, by decide⟩ * (-(r / 2) - r / 2) = 0 := by
      have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hg
      simp [huniv, e₀, e₁, e₂, v] at h0'
      linarith
    have h1 : g ⟨1, by decide⟩ * (-(ε / 2) - ε / 2) +
        (-(g ⟨2, by decide⟩ * (ε / 2)) + -(g ⟨3, by decide⟩ * (ε / 2))) = 0 := by
      have h1' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hg
      simp [huniv, e₀, e₁, e₂, v] at h1'
      linarith
    have h2 : g ⟨2, by decide⟩ * (ε / 2) + -(g ⟨3, by decide⟩ * (ε / 2)) = 0 := by
      have h2' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hg
      simp [huniv, e₀, e₁, e₂, v] at h2'
      linarith
    have h23 : g ⟨2, by decide⟩ + g ⟨3, by decide⟩ = 0 := by
      have : r * (g ⟨2, by decide⟩ + g ⟨3, by decide⟩) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hr_pos.ne'
    have hd23 : g ⟨2, by decide⟩ - g ⟨3, by decide⟩ = 0 := by
      have : (ε / 2) * (g ⟨2, by decide⟩ - g ⟨3, by decide⟩) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
    have hg3 : g ⟨3, by decide⟩ = 0 := by linarith
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have h1_sub : g ⟨1, by decide⟩ * (-(ε / 2) - ε / 2) = 0 := by
        rw [hg2, hg3] at h1
        linarith
      have : ε * g ⟨1, by decide⟩ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε_pos.ne'
    intro i
    fin_cases i
    · exact hg1
    · exact hg2
    · exact hg3
  · intro i j
    have hε_sq_le : ε ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le_half 2
    rw [← sq_le_sq₀ (norm_nonneg _) hδ.le, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, e₀, e₁, e₂, PiLp.single_apply, v] <;>
      ring_nf <;>
      linarith [hr_sq, hε_sq_le, sq_nonneg r, sq_nonneg ε]
  · have hm01 : midpoint ℝ (v 0) (v 1) = (r / 2) • e₀ := by
      rw [midpoint_eq_smul_add]
      ext k
      simp [v, invOf_eq_inv]
      ring
    have hm23 : midpoint ℝ (v 2) (v 3) = -(r / 2) • e₀ := by
      rw [midpoint_eq_smul_add]
      ext k
      simp [v, invOf_eq_inv]
      ring
    have hdist : ‖midpoint ℝ (v 0) (v 1) - midpoint ℝ (v 2) (v 3)‖ = r := by
      rw [hm01, hm23, ← sub_smul]
      have hsub : r / 2 - -(r / 2) = r := by ring
      rw [hsub, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have he₀ : ‖e₀‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        simp [e₀]
      rw [he₀, mul_one]
    rw [hdist]
    have hlt : α₀ * δ < r := by
      rw [← sq_lt_sq₀ (mul_nonneg hα₀_nonneg hδ.le) hr_pos.le, hr_sq]
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left α 0) hδ.le) hlt

end OppositeMidpoint

end EuclideanGeometry

namespace PreAbstractSimplicialComplex

section AffineVertex

variable {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}

/-- The affine placement of a `k`-tuple `u : Fin k → ι` under a map `v : ι → E`: the average
`(k : ℝ)⁻¹ • ∑ l, v (u l)`. -/
@[expose] noncomputable def edgewiseAffineVertex (v : ι → E) (u : Fin k → ι) : E :=
  (k : ℝ)⁻¹ • ∑ l : Fin k, v (u l)

/-- Definitional unfolding lemma for `edgewiseAffineVertex`. -/
theorem edgewiseAffineVertex_def (v : ι → E) (u : Fin k → ι) :
    edgewiseAffineVertex v u = (k : ℝ)⁻¹ • ∑ l : Fin k, v (u l) :=
  rfl

/-- For `k = 0`, `edgewiseAffineVertex` vanishes. -/
@[simp]
theorem edgewiseAffineVertex_zero (v : ι → E) (u : Fin 0 → ι) :
    edgewiseAffineVertex v u = 0 := by
  simp [edgewiseAffineVertex]

/-- Evaluating the linear extension of `v : ι → E` on `TauCeti.edgewisePoint u` produces
`edgewiseAffineVertex v u`. -/
theorem linearCombination_edgewisePoint_eq (v : ι → E) (u : Fin k → ι) :
    Finsupp.linearCombination ℝ v (TauCeti.edgewisePoint u) = edgewiseAffineVertex v u := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, TauCeti.support_edgewisePoint,
    edgewiseAffineVertex_def]
  simp_rw [TauCeti.edgewisePoint_apply, mul_smul]
  rw [← smul_sum]
  congr 1
  have h1 := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k)))
    (t := univ.image u) (g := u) (fun l _ => mem_image_of_mem u (mem_univ l))
    (fun l => v (u l))
  rw [← h1]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (fun l hl => by rw [(mem_filter.mp hl).2]), sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ]

end AffineVertex

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section AffineRealization

variable {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The piecewise-affine map `K.Realization → E` determined by a vertex placement `v : ι → E`. -/
@[expose] noncomputable def affineRealizationMap (K : AbstractSimplicialComplex ι) (v : ι → E)
    (x : K.Realization) : E :=
  Finsupp.linearCombination ℝ v x.1

/-- Definitional unfolding lemma for `affineRealizationMap`. -/
theorem affineRealizationMap_def (K : AbstractSimplicialComplex ι) (v : ι → E)
    (x : K.Realization) :
    K.affineRealizationMap v x = Finsupp.linearCombination ℝ v x.1 :=
  rfl

/-- `affineRealizationMap v` sends each vertex `K.vertex i` to `v i`. -/
@[simp]
theorem affineRealizationMap_vertex (K : AbstractSimplicialComplex ι) (v : ι → E) (i : ι) :
    K.affineRealizationMap v (K.vertex i) = v i := by
  simp [affineRealizationMap, vertex_val, Finsupp.linearCombination_single]

/-- On each face `σ`, `affineRealizationMap v` is the convex combination of the placed vertices
`v a` (`a ∈ σ`). -/
theorem affineRealizationMap_faceInclusion (K : AbstractSimplicialComplex ι) (v : ι → E)
    (σ : TauCeti.SetLike.Face K) (x : StandardSimplex σ.1) :
    K.affineRealizationMap v (K.faceInclusion σ x) = ∑ a : σ.1, x.1 a • v a := by
  rw [affineRealizationMap, faceInclusion_val, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset x.1 (StandardSimplex.support_subset x) (fun i a => a • v i)
      (fun _ _ => zero_smul ℝ _),
    ← Finset.sum_coe_sort]

/-- Composing `affineRealizationMap v` with the canonical homeomorphism
`K.edgewiseSubdivisionRealizationHomeomorph hk` yields the affine realization map on
`K.edgewiseSubdivision k` sending each subdivided vertex `u` to `edgewiseAffineVertex v u.1`. -/
theorem affineRealizationMap_edgewiseSubdivisionRealizationHomeomorph [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {k : ℕ} (hk : k ≠ 0) (v : ι → E)
    (x : (K.edgewiseSubdivision k).Realization) :
    K.affineRealizationMap v (K.edgewiseSubdivisionRealizationHomeomorph hk x) =
      (K.edgewiseSubdivision k).affineRealizationMap
        (fun u : K.EdgewiseVertex k =>
          PreAbstractSimplicialComplex.edgewiseAffineVertex v u.1) x := by
  rw [affineRealizationMap_def, edgewiseSubdivisionRealizationHomeomorph_apply,
    edgewiseSubdivisionRealizationMap_val, affineRealizationMap_def]
  conv_lhs =>
    arg 2
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul, PreAbstractSimplicialComplex.linearCombination_edgewisePoint_eq]

/-- On a vertex `u` of `K.edgewiseSubdivision k`, `affineRealizationMap v` after
`edgewiseSubdivisionRealizationMap k` evaluates to `edgewiseAffineVertex v u.1`. -/
@[simp]
theorem affineRealizationMap_edgewiseSubdivisionRealizationMap_vertex [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) (v : ι → E)
    (u : K.EdgewiseVertex k) :
    K.affineRealizationMap v
      (K.edgewiseSubdivisionRealizationMap k ((K.edgewiseSubdivision k).vertex u)) =
      PreAbstractSimplicialComplex.edgewiseAffineVertex v u.1 := by
  rw [affineRealizationMap_def, edgewiseSubdivisionRealizationMap_val, vertex_val,
    Finsupp.linearCombination_single, one_smul,
    PreAbstractSimplicialComplex.linearCombination_edgewisePoint_eq]

/-- On a vertex `u` of `K.edgewiseSubdivision k`, `affineRealizationMap v` after the canonical
homeomorphism evaluates to `edgewiseAffineVertex v u.1`. -/
theorem affineRealizationMap_edgewiseSubdivisionRealizationHomeomorph_vertex [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {k : ℕ} (hk : k ≠ 0) (v : ι → E)
    (u : K.EdgewiseVertex k) :
    K.affineRealizationMap v
      (K.edgewiseSubdivisionRealizationHomeomorph hk ((K.edgewiseSubdivision k).vertex u)) =
      PreAbstractSimplicialComplex.edgewiseAffineVertex v u.1 := by
  rw [affineRealizationMap_edgewiseSubdivisionRealizationHomeomorph, affineRealizationMap_vertex]

end AffineRealization

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

section InnerProductIdentity

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space, the squared distance between the `k`-point averages
`edgewiseAffineVertex v u` and `edgewiseAffineVertex v w` expands as the cross-average of squared
pairwise distances minus the two self-averages. -/
theorem norm_edgewiseAffineVertex_sub_sq_eq {k : ℕ} (hk : k ≠ 0) (v : ι → E) (u w : Fin k → ι) :
    ‖edgewiseAffineVertex v u - edgewiseAffineVertex v w‖ ^ 2 =
      (1 / (k : ℝ) ^ 2) * ∑ l : Fin k, ∑ l' : Fin k, ‖v (u l) - v (w l')‖ ^ 2 -
        (1 / (2 * (k : ℝ) ^ 2)) *
          ∑ l : Fin k, ∑ l' : Fin k, (‖v (u l) - v (u l')‖ ^ 2 + ‖v (w l) - v (w l')‖ ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set U : E := ∑ l : Fin k, v (u l)
  set W : E := ∑ l : Fin k, v (w l)
  have hdiff : edgewiseAffineVertex v u - edgewiseAffineVertex v w = (k : ℝ)⁻¹ • (U - W) := by
    simp [edgewiseAffineVertex, U, W, smul_sub]
  have hnorm_diff :
      ‖edgewiseAffineVertex v u - edgewiseAffineVertex v w‖ ^ 2 =
        (1 / (k : ℝ) ^ 2) * (‖U‖ ^ 2 + ‖W‖ ^ 2 - 2 * @inner ℝ E _ U W) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), mul_pow,
      norm_sub_sq_real]
    ring
  have hcross :
      ∑ l : Fin k, ∑ l' : Fin k, ‖v (u l) - v (w l')‖ ^ 2 =
        (k : ℝ) * ∑ l : Fin k, ‖v (u l)‖ ^ 2 + (k : ℝ) * ∑ l' : Fin k, ‖v (w l')‖ ^ 2 -
          2 * @inner ℝ E _ U W := by
    simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← inner_sum, ← sum_inner]
    ring
  have hselfU :
      ∑ l : Fin k, ∑ l' : Fin k, ‖v (u l) - v (u l')‖ ^ 2 =
        2 * (k : ℝ) * ∑ l : Fin k, ‖v (u l)‖ ^ 2 - 2 * ‖U‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← inner_sum, ← sum_inner,
      real_inner_self_eq_norm_sq]
    ring
  have hselfW :
      ∑ l : Fin k, ∑ l' : Fin k, ‖v (w l) - v (w l')‖ ^ 2 =
        2 * (k : ℝ) * ∑ l : Fin k, ‖v (w l)‖ ^ 2 - 2 * ‖W‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← inner_sum, ← sum_inner,
      real_inner_self_eq_norm_sq]
    ring
  have hsum_self :
      ∑ l : Fin k, ∑ l' : Fin k, (‖v (u l) - v (u l')‖ ^ 2 + ‖v (w l) - v (w l')‖ ^ 2) =
        (∑ l : Fin k, ∑ l' : Fin k, ‖v (u l) - v (u l')‖ ^ 2) +
          ∑ l : Fin k, ∑ l' : Fin k, ‖v (w l) - v (w l')‖ ^ 2 := by
    simp_rw [sum_add_distrib]
  rw [hnorm_diff, hsum_self, hcross, hselfU, hselfW]
  field_simp [hk_ne]
  ring

end InnerProductIdentity

section EdgeBounds

private lemma exists_telescoped_strict_chain {ι : Type*} [LinearOrder ι]
    {E : Type*} [AddCommGroup E] {k : ℕ} (u w : Fin k → ι)
    (huw : ∀ l : Fin k, u l ≤ w l)
    (hinter : ∀ j j' : Fin k, j < j' → w j ≤ u j')
    (v : ι → E) :
    ∀ n (hn : n ≤ k),
      ∃ (m : ℕ) (a b : Fin m → Fin k),
        (∀ j : Fin m, (a j).1 < n) ∧
        (∀ j : Fin m, (b j).1 < n) ∧
        (∀ j : Fin m, u (a j) < w (b j)) ∧
        (∀ j : Fin m, ∀ hj : j.1 + 1 < m, w (b j) < u (a ⟨j.1 + 1, hj⟩)) ∧
        (∑ l : Fin n, (v (w ⟨l.1, lt_of_lt_of_le l.2 hn⟩) -
          v (u ⟨l.1, lt_of_lt_of_le l.2 hn⟩))) =
          ∑ j : Fin m, (v (w (b j)) - v (u (a j))) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨m, a, b, ha_lt, hb_lt, hab_lt, hstep_lt, hsum⟩ := ih (Nat.le_of_succ_le hn)
    let lLast : Fin k := ⟨n, hn⟩
    have hsum_succ :
        (∑ l : Fin (n + 1), (v (w ⟨l.1, lt_of_lt_of_le l.2 hn⟩) -
          v (u ⟨l.1, lt_of_lt_of_le l.2 hn⟩))) =
          (∑ j : Fin m, (v (w (b j)) - v (u (a j)))) + (v (w lLast) - v (u lLast)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hsum]
    rcases eq_or_lt_of_le (huw lLast) with heq | hlt
    · refine ⟨m, a, b, fun j => Nat.lt_succ_of_lt (ha_lt j),
        fun j => Nat.lt_succ_of_lt (hb_lt j), hab_lt, hstep_lt, ?_⟩
      rw [hsum_succ, heq, sub_self, add_zero]
    · cases m with
      | zero =>
        refine ⟨1, fun _ => lLast, fun _ => lLast,
          fun _ => Nat.lt_succ_self n, fun _ => Nat.lt_succ_self n,
          fun _ => hlt, fun j hj => by omega, ?_⟩
        rw [hsum_succ]
        simp
      | succ m₀ =>
        let jLast : Fin (m₀ + 1) := Fin.last m₀
        have hbLast_lt : b jLast < lLast := hb_lt jLast
        by_cases hmerge : w (b jLast) = u lLast
        · let b' : Fin (m₀ + 1) → Fin k := fun j => if j = jLast then lLast else b j
          refine ⟨m₀ + 1, a, b', fun j => Nat.lt_succ_of_lt (ha_lt j), ?_, ?_, ?_, ?_⟩
          · intro j
            dsimp [b']
            split_ifs
            · exact Nat.lt_succ_self n
            · exact Nat.lt_succ_of_lt (hb_lt j)
          · intro j
            dsimp [b']
            split_ifs with hj
            · subst hj
              exact lt_trans (hab_lt jLast) (hmerge ▸ hlt)
            · exact hab_lt j
          · intro j hj
            have hne : j ≠ jLast := by
              intro h
              subst h
              simp [jLast] at hj
            dsimp [b']
            rw [ite_eq_right_iff.mpr fun h => (hne h).elim]
            exact hstep_lt j hj
          · rw [hsum_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have hcast : ∀ j : Fin m₀, b' j.castSucc = b j.castSucc := by
              intro j
              dsimp [b']
              exact ite_eq_right_iff.mpr fun h => (Fin.ne_of_lt (Fin.castSucc_lt_last j) h).elim
            have hlast : b' jLast = lLast := by simp [b']
            simp only [hcast, jLast] at *
            rw [hlast, hmerge]
            module
        · have hstrict : w (b jLast) < u lLast :=
            lt_of_le_of_ne (hinter (b jLast) lLast hbLast_lt) hmerge
          let a' : Fin (m₀ + 2) → Fin k := Fin.snoc a lLast
          let b' : Fin (m₀ + 2) → Fin k := Fin.snoc b lLast
          refine ⟨m₀ + 2, a', b', ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [a', lLast]
            · simpa [a'] using Nat.lt_succ_of_lt (ha_lt i)
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [b', lLast]
            · simpa [b'] using Nat.lt_succ_of_lt (hb_lt i)
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simpa [a', b'] using hlt
            · simpa [a', b'] using hab_lt i
          · intro j hj
            have hj_lt : j.1 < m₀ + 1 := Nat.lt_of_succ_lt_succ hj
            let i : Fin (m₀ + 1) := ⟨j.1, hj_lt⟩
            have hb_eq : b' j = b i := by
              have : j = i.castSucc := Fin.ext (by dsimp [i])
              rw [this]
              simp [b']
            by_cases hi : i.1 + 1 < m₀ + 1
            · have ha_eq : a' ⟨j.1 + 1, hj⟩ = a ⟨i.1 + 1, hi⟩ := by
                have : (⟨j.1 + 1, hj⟩ : Fin (m₀ + 2)) =
                    (⟨i.1 + 1, hi⟩ : Fin (m₀ + 1)).castSucc := by
                  apply Fin.ext
                  dsimp [i]
                rw [this]
                exact Fin.snoc_castSucc _ _ _
              rw [hb_eq, ha_eq]
              exact hstep_lt i hi
            · have hi_eq : i = jLast := Fin.ext (by dsimp [i, jLast] at *; omega)
              have ha_eq : a' ⟨j.1 + 1, hj⟩ = lLast := by
                have : (⟨j.1 + 1, hj⟩ : Fin (m₀ + 2)) = Fin.last (m₀ + 1) := by
                  apply Fin.ext
                  dsimp [i] at hi
                  dsimp
                  omega
                rw [this]
                simp [a']
              rw [hb_eq, ha_eq, hi_eq]
              exact hstrict
          · rw [hsum_succ]
            conv_rhs => rw [Fin.sum_univ_castSucc]
            simp [a', b']

private lemma exists_pairwise_distinct_edge_chain {ι : Type*} [LinearOrder ι]
    {E : Type*} [AddCommGroup E] {k : ℕ} (u w : Fin k → ι)
    (huw : ∀ l : Fin k, u l ≤ w l)
    (hinter : ∀ j j' : Fin k, j < j' → w j ≤ u j')
    (v : ι → E) :
    ∃ (m : ℕ) (a b : Fin m → Fin k),
      StrictMono (fun r : Fin (2 * m) =>
        if Even r.1 then u (a ⟨r.1 / 2, by omega⟩)
        else w (b ⟨r.1 / 2, by omega⟩)) ∧
      (∑ l : Fin k, (v (w l) - v (u l))) =
        ∑ j : Fin m, (v (w (b j)) - v (u (a j))) := by
  obtain ⟨m, a, b, _, _, hab_lt, hstep_lt, hsum⟩ :=
    exists_telescoped_strict_chain u w huw hinter v k (le_refl k)
  let g : Fin (2 * m) → ι := fun r =>
    if Even r.1 then u (a ⟨r.1 / 2, by omega⟩)
    else w (b ⟨r.1 / 2, by omega⟩)
  have hg_succ : ∀ r (hr : r + 1 < 2 * m),
      g ⟨r, Nat.lt_of_succ_lt hr⟩ < g ⟨r + 1, hr⟩ := by
    intro r hr
    dsimp [g]
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hev : Even (t + t) := ⟨t, rfl⟩
      have hnot : ¬Even (t + t + 1) := by
        intro ⟨s, hs⟩
        omega
      simp only [hev, hnot, ite_true, ite_false]
      have hidx : (⟨(t + t) / 2, by omega⟩ : Fin m) = ⟨(t + t + 1) / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hab_lt _
    · have hev' : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
      have hnot : ¬Even (2 * t + 1) := by
        intro ⟨s, hs⟩
        omega
      simp only [hnot, hev', ite_true, ite_false]
      have hidx : (⟨(2 * t + 1 + 1) / 2, by omega⟩ : Fin m) =
          ⟨(2 * t + 1) / 2 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      have hlt_m : (⟨(2 * t + 1) / 2, by omega⟩ : Fin m).1 + 1 < m := by dsimp; omega
      exact hstep_lt ⟨(2 * t + 1) / 2, by omega⟩ hlt_m
  refine ⟨m, a, b, ?_, hsum⟩
  intro r₁ r₂ hr₁₂
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hr₁₂
  have hstep : ∀ (t : ℕ) (r₁ r₂ : Fin (2 * m)), r₂.1 = r₁.1 + t + 1 → g r₁ < g r₂ := by
    intro t
    induction t with
    | zero =>
      intro r₁ r₂ ht
      have h1 : r₁ = ⟨r₁.1, r₁.2⟩ := rfl
      have h2 : r₂ = ⟨r₁.1 + 1, by omega⟩ := Fin.ext ht
      rw [h1, h2]
      exact hg_succ r₁.1 (by omega)
    | succ t ih =>
      intro r₁ r₂ ht
      have hmid_lt : r₁.1 + t + 1 < 2 * m := by omega
      let rmid : Fin (2 * m) := ⟨r₁.1 + t + 1, hmid_lt⟩
      have h1 := ih r₁ rmid rfl
      have h2 : g rmid < g r₂ := by
        have hlt_rmid : rmid.1 + 1 < 2 * m := by dsimp [rmid]; omega
        have h2' : r₂ = ⟨rmid.1 + 1, hlt_rmid⟩ := Fin.ext (by dsimp [rmid]; omega)
        rw [h2']
        exact hg_succ rmid.1 hlt_rmid
      exact lt_trans h1 h2
  exact hstep t r₁ r₂ ht

variable {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {k d : ℕ}
  {ρ : Finset (K.EdgewiseVertex k)} {u w : K.EdgewiseVertex k} {σ : Finset ι}

/-- **General Euclidean diameter bound for edgewise subdivisions.**
If `u, w` belong to a face `ρ ∈ K.edgewiseSubdivision k` whose entries lie in a subset `σ` of
cardinality at most `d + 1`, and `v : ι → E` maps `σ` into a set of diameter at most `δ`, then
`‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤ ((d + 1) / 2) / k * δ`. -/
theorem edgewiseSubdivision_edge_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ) (hw : w ∈ ρ)
    (hσ : ∀ x ∈ ρ, ∀ l : Fin k, x.1 l ∈ σ) (hcard : σ.card ≤ d + 1)
    (v : ι → E) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ : ∀ a ∈ σ, ∀ b ∈ σ, ‖v a - v b‖ ≤ δ) :
    ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤
      (((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ) * δ := by
  wlog huw : u ≤ w generalizing u w
  · rw [norm_sub_rev]
    exact this hw hu ((le_or_le_of_mem_edgewiseSubdivision hρ hu hw).resolve_left huw)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [edgewiseAffineVertex]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hinter : ∀ j j' : Fin k, j < j' → w.1 j ≤ u.1 j' :=
    fun _ _ hjj' => le_of_lt_of_mem_edgewiseSubdivision hρ hw hu hjj'
  obtain ⟨m, a, b, hg_mono, hsum⟩ :=
    exists_pairwise_distinct_edge_chain u.1 w.1 huw hinter v
  have hm_le : m ≤ (d + 1) / 2 := by
    let g : Fin (2 * m) → ι := fun r =>
      if h : Even r.1 then u.1 (a ⟨r.1 / 2, by omega⟩)
      else w.1 (b ⟨r.1 / 2, by omega⟩)
    have hmem : ∀ r : Fin (2 * m), g r ∈ σ := by
      intro r
      dsimp [g]
      split_ifs
      · exact hσ u hu _
      · exact hσ w hw _
    have hcard_le : Fintype.card (Fin (2 * m)) ≤ σ.card := by
      simpa using Fintype.card_le_of_injective (fun r : Fin (2 * m) => (⟨g r, hmem r⟩ : σ))
        (fun r₁ r₂ h => hg_mono.injective (Subtype.mk.inj h))
    rw [Fintype.card_fin] at hcard_le
    omega
  have hdiff :
      edgewiseAffineVertex v w.1 - edgewiseAffineVertex v u.1 =
        (k : ℝ)⁻¹ • ∑ l : Fin k, (v (w.1 l) - v (u.1 l)) := by
    simp [edgewiseAffineVertex, smul_sub, sum_sub_distrib]
  rw [norm_sub_rev, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), hsum,
    div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk_pos.le)
  calc ‖∑ j : Fin m, (v (w.1 (b j)) - v (u.1 (a j)))‖
      ≤ ∑ j : Fin m, ‖v (w.1 (b j)) - v (u.1 (a j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, δ :=
        sum_le_sum fun j _ => hδ _ (hσ w hw (b j)) _ (hσ u hu (a j))
    _ = (m : ℝ) * δ := by simp
    _ ≤ (((d + 1) / 2 : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) hδ_nonneg

/-- Coarser dimension-linear bound `‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤
(d / k) * δ` for any `d`-simplex of diameter at most `δ`. -/
theorem edgewiseSubdivision_edge_norm_le_mul_dim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ) (hw : w ∈ ρ)
    (hσ : ∀ x ∈ ρ, ∀ l : Fin k, x.1 l ∈ σ) (hcard : σ.card ≤ d + 1)
    (v : ι → E) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ : ∀ a ∈ σ, ∀ b ∈ σ, ‖v a - v b‖ ≤ δ) :
    ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤ (d : ℝ) / (k : ℝ) * δ := by
  have hle : (d + 1) / 2 ≤ d := by omega
  calc ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖
      ≤ (((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ) * δ :=
        edgewiseSubdivision_edge_norm_le hρ hu hw hσ hcard v hδ_nonneg hδ
    _ ≤ (d : ℝ) / (k : ℝ) * δ := by
        gcongr

/-- **Sharp contraction in dimensions `1` and `2` (`d ≤ 2`).**
In any triangle or edge (`d ≤ 2`) of diameter at most `δ`, every edge of the `k`-th edgewise
subdivision has Euclidean length at most `(1 / k) * δ`. -/
theorem edgewiseSubdivision_edge_norm_le_two_dim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ) (hw : w ∈ ρ)
    (hσ : ∀ x ∈ ρ, ∀ l : Fin k, x.1 l ∈ σ) (hcard : σ.card ≤ d + 1) (hd : d ≤ 2)
    (v : ι → E) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ : ∀ a ∈ σ, ∀ b ∈ σ, ‖v a - v b‖ ≤ δ) :
    ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤ 1 / (k : ℝ) * δ := by
  have hle : (d + 1) / 2 ≤ 1 := by omega
  calc ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖
      ≤ (((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ) * δ :=
        edgewiseSubdivision_edge_norm_le hρ hu hw hσ hcard v hδ_nonneg hδ
    _ ≤ (1 : ℕ) / (k : ℝ) * δ := by
        gcongr
    _ = 1 / (k : ℝ) * δ := by norm_num

/-- Specialization of `edgewiseSubdivision_edge_norm_le` to dyadic subdivision order `k = 2 ^ n`. -/
theorem edgewiseSubdivision_pow_two_edge_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ}
    {ρ : Finset (K.EdgewiseVertex (2 ^ n))} (hρ : ρ ∈ K.edgewiseSubdivision (2 ^ n))
    {u w : K.EdgewiseVertex (2 ^ n)} (hu : u ∈ ρ) (hw : w ∈ ρ)
    (hσ : ∀ x ∈ ρ, ∀ l : Fin (2 ^ n), x.1 l ∈ σ) (hcard : σ.card ≤ d + 1)
    (v : ι → E) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ : ∀ a ∈ σ, ∀ b ∈ σ, ‖v a - v b‖ ≤ δ) :
    ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤
      (((d + 1) / 2 : ℕ) : ℝ) / (2 : ℝ) ^ n * δ := by
  simpa using edgewiseSubdivision_edge_norm_le hρ hu hw hσ hcard v hδ_nonneg hδ

/-- Specialization of `edgewiseSubdivision_edge_norm_le_two_dim` to dyadic subdivision order
`k = 2 ^ n`, giving contraction by `2 ^ (-n)` in dimensions `d ≤ 2`. -/
theorem edgewiseSubdivision_pow_two_edge_norm_le_two_dim {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ}
    {ρ : Finset (K.EdgewiseVertex (2 ^ n))} (hρ : ρ ∈ K.edgewiseSubdivision (2 ^ n))
    {u w : K.EdgewiseVertex (2 ^ n)} (hu : u ∈ ρ) (hw : w ∈ ρ)
    (hσ : ∀ x ∈ ρ, ∀ l : Fin (2 ^ n), x.1 l ∈ σ) (hcard : σ.card ≤ d + 1) (hd : d ≤ 2)
    (v : ι → E) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ : ∀ a ∈ σ, ∀ b ∈ σ, ‖v a - v b‖ ≤ δ) :
    ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤ 1 / (2 : ℝ) ^ n * δ := by
  simpa using edgewiseSubdivision_edge_norm_le_two_dim hρ hu hw hσ hcard hd v hδ_nonneg hδ

/-- **Equilateral simplex edge-length bound.**
When `v` places the vertices of `σ` at mutual Euclidean distance `δ` in a real inner product
space, disjoint edge steps are orthogonal, yielding the sharper bound
`√((d + 1) / 2) / k * δ`. -/
theorem edgewiseSubdivision_equilateral_edge_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ) (hw : w ∈ ρ)
    (hσ : ∀ x ∈ ρ, ∀ l : Fin k, x.1 l ∈ σ) (hcard : σ.card ≤ d + 1)
    (v : ι → E) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (heq : ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → ‖v a - v b‖ = δ) :
    ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤
      Real.sqrt (((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ) * δ := by
  wlog huw : u ≤ w generalizing u w
  · rw [norm_sub_rev]
    exact this hw hu ((le_or_le_of_mem_edgewiseSubdivision hρ hu hw).resolve_left huw)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [edgewiseAffineVertex]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hinter : ∀ j j' : Fin k, j < j' → w.1 j ≤ u.1 j' :=
    fun _ _ hjj' => le_of_lt_of_mem_edgewiseSubdivision hρ hw hu hjj'
  obtain ⟨m, a, b, hg_mono, hsum⟩ :=
    exists_pairwise_distinct_edge_chain u.1 w.1 huw hinter v
  let g : Fin (2 * m) → ι := fun r =>
    if h : Even r.1 then u.1 (a ⟨r.1 / 2, by omega⟩)
    else w.1 (b ⟨r.1 / 2, by omega⟩)
  have hmem : ∀ r : Fin (2 * m), g r ∈ σ := by
    intro r
    dsimp [g]
    split_ifs
    · exact hσ u hu _
    · exact hσ w hw _
  have hm_le : m ≤ (d + 1) / 2 := by
    have hcard_le : Fintype.card (Fin (2 * m)) ≤ σ.card := by
      simpa using Fintype.card_le_of_injective (fun r : Fin (2 * m) => (⟨g r, hmem r⟩ : σ))
        (fun r₁ r₂ h => hg_mono.injective (Subtype.mk.inj h))
    rw [Fintype.card_fin] at hcard_le
    omega
  let z : Fin m → E := fun j => v (w.1 (b j)) - v (u.1 (a j))
  have horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → @inner ℝ E _ (z j₁) (z j₂) = 0 := by
    intro j₁ j₂ hj₁₂
    have hne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hj₁₂
    have ha₁ : u.1 (a j₁) = g ⟨2 * j₁.1, by omega⟩ := by
      simp [g]
    have hb₁ : w.1 (b j₁) = g ⟨2 * j₁.1 + 1, by omega⟩ := by
      have hnot : ¬Even (2 * j₁.1 + 1) := by intro ⟨s, hs⟩; omega
      have hdiv : (2 * j₁.1 + 1) / 2 = j₁.1 := by omega
      simp [g, hnot, hdiv]
    have ha₂ : u.1 (a j₂) = g ⟨2 * j₂.1, by omega⟩ := by
      simp [g]
    have hb₂ : w.1 (b j₂) = g ⟨2 * j₂.1 + 1, by omega⟩ := by
      have hnot : ¬Even (2 * j₂.1 + 1) := by intro ⟨s, hs⟩; omega
      have hdiv : (2 * j₂.1 + 1) / 2 = j₂.1 := by omega
      simp [g, hnot, hdiv]
    have hne_b₁a₂ : w.1 (b j₁) ≠ u.1 (a j₂) := by
      rw [hb₁, ha₂]
      exact hg_mono.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
    have hne_a₁b₂ : u.1 (a j₁) ≠ w.1 (b j₂) := by
      rw [ha₁, hb₂]
      exact hg_mono.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
    have hne_b₁b₂ : w.1 (b j₁) ≠ w.1 (b j₂) := by
      rw [hb₁, hb₂]
      exact hg_mono.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
    have hne_a₁a₂ : u.1 (a j₁) ≠ u.1 (a j₂) := by
      rw [ha₁, ha₂]
      exact hg_mono.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
    have hab₁₂ := norm_sub_sq_real (v (w.1 (b j₁))) (v (u.1 (a j₂)))
    have hcd₁₂ := norm_sub_sq_real (v (u.1 (a j₁))) (v (w.1 (b j₂)))
    have had₁₂ := norm_sub_sq_real (v (w.1 (b j₁))) (v (w.1 (b j₂)))
    have hcb₁₂ := norm_sub_sq_real (v (u.1 (a j₁))) (v (u.1 (a j₂)))
    rw [heq _ (hσ w hw (b j₁)) _ (hσ u hu (a j₂)) hne_b₁a₂] at hab₁₂
    rw [heq _ (hσ u hu (a j₁)) _ (hσ w hw (b j₂)) hne_a₁b₂] at hcd₁₂
    rw [heq _ (hσ w hw (b j₁)) _ (hσ w hw (b j₂)) hne_b₁b₂] at had₁₂
    rw [heq _ (hσ u hu (a j₁)) _ (hσ u hu (a j₂)) hne_a₁a₂] at hcb₁₂
    have hexp :
        2 * @inner ℝ E _ (z j₁) (z j₂) =
          (2 * @inner ℝ E _ (v (w.1 (b j₁))) (v (w.1 (b j₂))) +
            2 * @inner ℝ E _ (v (u.1 (a j₁))) (v (u.1 (a j₂)))) -
          (2 * @inner ℝ E _ (v (w.1 (b j₁))) (v (u.1 (a j₂))) +
            2 * @inner ℝ E _ (v (u.1 (a j₁))) (v (w.1 (b j₂)))) := by
      dsimp [z]
      simp only [inner_sub_left, inner_sub_right]
      ring
    linarith
  have hsum_sq : ‖∑ j : Fin m, z j‖ ^ 2 = (m : ℝ) * δ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hdiag : ∀ j : Fin m, ∑ j' : Fin m, @inner ℝ E _ (z j) (z j') = δ ^ 2 := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq]
        have hne_ab : w.1 (b j) ≠ u.1 (a j) := by
          have hb : w.1 (b j) = g ⟨2 * j.1 + 1, by omega⟩ := by
            have hnot : ¬Even (2 * j.1 + 1) := by intro ⟨s, hs⟩; omega
            have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
            simp [g, hnot, hdiv]
          have ha : u.1 (a j) = g ⟨2 * j.1, by omega⟩ := by
            simp [g]
          rw [hb, ha]
          exact hg_mono.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
        rw [heq _ (hσ w hw (b j)) _ (hσ u hu (a j)) hne_ab]
      · intro j' _ hj'
        exact horth j j' hj'.symm
      · intro h
        exact False.elim (h (mem_univ j))
    simp [hdiag]
  have hsum_norm : ‖∑ j : Fin m, z j‖ ≤ Real.sqrt (((d + 1) / 2 : ℕ) : ℝ) * δ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hδ_nonneg), hsum_sq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (sq_nonneg δ)
  have hdiff :
      edgewiseAffineVertex v w.1 - edgewiseAffineVertex v u.1 =
        (k : ℝ)⁻¹ • ∑ l : Fin k, (v (w.1 l) - v (u.1 l)) := by
    simp [edgewiseAffineVertex, smul_sub, sum_sub_distrib]
  rw [norm_sub_rev, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), hsum,
    div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hk_pos.le)

/-- Corollary of `edgewiseSubdivision_equilateral_edge_norm_le` with the `√d / k * δ` bound. -/
theorem edgewiseSubdivision_equilateral_edge_norm_le_sqrt_dim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (hρ : ρ ∈ K.edgewiseSubdivision k) (hu : u ∈ ρ) (hw : w ∈ ρ)
    (hσ : ∀ x ∈ ρ, ∀ l : Fin k, x.1 l ∈ σ) (hcard : σ.card ≤ d + 1)
    (v : ι → E) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (heq : ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → ‖v a - v b‖ = δ) :
    ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ ≤
      Real.sqrt (d : ℝ) / (k : ℝ) * δ := by
  have hle : (d + 1) / 2 ≤ d := by omega
  calc ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖
      ≤ Real.sqrt (((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ) * δ :=
        edgewiseSubdivision_equilateral_edge_norm_le hρ hu hw hσ hcard v hδ_nonneg heq
    _ ≤ Real.sqrt (d : ℝ) / (k : ℝ) * δ := by
        gcongr

private lemma exists_edgewiseSubdivision_pair_witness {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k)
    {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∃ (ρ : Finset ((⊤ : PreAbstractSimplicialComplex (Fin (d + 1))).EdgewiseVertex k))
      (u w : (⊤ : PreAbstractSimplicialComplex (Fin (d + 1))).EdgewiseVertex k),
      ρ ∈ (⊤ : PreAbstractSimplicialComplex (Fin (d + 1))).edgewiseSubdivision k ∧
        u ∈ ρ ∧ w ∈ ρ ∧
        ∀ (v : Fin (d + 1) → E),
          edgewiseAffineVertex v w.1 - edgewiseAffineVertex v u.1 =
            (k : ℝ)⁻¹ •
              ((v ⟨1, by omega⟩ - v ⟨0, by omega⟩) + (v ⟨3, by omega⟩ - v ⟨2, by omega⟩)) := by
  let K : PreAbstractSimplicialComplex (Fin (d + 1)) := ⊤
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let i₂ : Fin (d + 1) := ⟨2, by omega⟩
  let i₃ : Fin (d + 1) := ⟨3, by omega⟩
  let uTuple : Fin k → Fin (d + 1) := fun l =>
    if l.1 = 0 then i₀ else if l.1 = 1 then i₂ else i₃
  let wTuple : Fin k → Fin (d + 1) := fun l =>
    if l.1 = 0 then i₁ else i₃
  have hu_mono : Monotone uTuple := by
    intro l₁ l₂ h
    dsimp [uTuple]
    split_ifs <;> simp [i₀, i₂, i₃] <;> omega
  have hw_mono : Monotone wTuple := by
    intro l₁ l₂ h
    dsimp [wTuple]
    split_ifs <;> simp [i₁, i₃]
    omega
  have hu_mem : univ.image uTuple ∈ K := by
    change (univ.image uTuple).Nonempty
    exact ⟨uTuple ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hw_mem : univ.image wTuple ∈ K := by
    change (univ.image wTuple).Nonempty
    exact ⟨wTuple ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  let u : K.EdgewiseVertex k := ⟨uTuple, hu_mono, hu_mem⟩
  let w : K.EdgewiseVertex k := ⟨wTuple, hw_mono, hw_mem⟩
  let ρ : Finset (K.EdgewiseVertex k) := {u, w}
  refine ⟨ρ, u, w, ?_, mem_insert_self u {w},
    mem_insert_of_mem (mem_singleton_self w), ?_⟩
  · rw [mem_edgewiseSubdivision_iff]
    refine ⟨insert_nonempty u {w}, ?_, ?_, ?_⟩
    · change (ρ.biUnion fun x => univ.image x.1).Nonempty
      refine ⟨uTuple ⟨0, by omega⟩, mem_biUnion.mpr ⟨u, mem_insert_self u {w}, ?_⟩⟩
      exact mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
    · intro x hx y hy hxy
      simp only [ρ, coe_insert, coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · left
        intro l
        dsimp [u, w, uTuple, wTuple]
        split_ifs <;> simp [i₀, i₁, i₂, i₃]
      · right
        intro l
        dsimp [u, w, uTuple, wTuple]
        split_ifs <;> simp [i₀, i₁, i₂, i₃]
      · exact False.elim (hxy rfl)
    · intro x hx y hy j j' hjj'
      simp only [ρ, mem_insert, mem_singleton] at hx hy
      have hj'_pos : 0 < j'.1 := Nat.lt_of_le_of_lt (Nat.zero_le j.1) hjj'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hu_mono hjj'.le
      · dsimp [u, w, uTuple, wTuple]
        split_ifs <;> simp [i₀, i₁, i₂, i₃] <;> omega
      · dsimp [u, w, uTuple, wTuple]
        split_ifs <;> simp [i₀, i₁, i₂, i₃] <;> omega
      · exact hw_mono hjj'.le
  · intro v
    have hsum_diff :
        ∑ l : Fin k, (v (w.1 l) - v (u.1 l)) =
          (v i₁ - v i₀) + (v i₃ - v i₂) := by
      have h0 : (⟨0, by omega⟩ : Fin k) ∈ (univ : Finset (Fin k)) := mem_univ _
      have h1 : (⟨1, by omega⟩ : Fin k) ∈ (univ : Finset (Fin k)) := mem_univ _
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
      rw [← add_sum_erase _ _ h0, ← add_sum_erase _ _ (mem_erase.mpr ⟨h01.symm, h1⟩)]
      have hrest :
          ∑ l ∈ (univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, (v (w.1 l) - v (u.1 l)) = 0 := by
        refine sum_eq_zero fun l hl => ?_
        simp only [mem_erase, mem_univ, and_true] at hl
        have hl0 : l.1 ≠ 0 := fun h => hl.2 (Fin.ext h)
        have hl1 : l.1 ≠ 1 := fun h => hl.1 (Fin.ext h)
        simp [u, w, uTuple, wTuple, hl0, hl1]
      rw [hrest, add_zero]
      have hv0 : v (w.1 ⟨0, by omega⟩) - v (u.1 ⟨0, by omega⟩) = v i₁ - v i₀ := by
        simp [u, w, uTuple, wTuple]
      have hv1 : v (w.1 ⟨1, by omega⟩) - v (u.1 ⟨1, by omega⟩) = v i₃ - v i₂ := by
        simp [u, w, uTuple, wTuple]
      rw [hv0, hv1]
    have hdiff :
        edgewiseAffineVertex v w.1 - edgewiseAffineVertex v u.1 =
          (k : ℝ)⁻¹ • ∑ l : Fin k, (v (w.1 l) - v (u.1 l)) := by
      simp [edgewiseAffineVertex, sum_sub_distrib, smul_sub]
    rw [hdiff, hsum_diff]

/-- **Sharpness witness in dimension `d ≥ 3`.**
For every `d ≥ 3`, `k ≥ 2`, `δ > 0`, and `α < 2 / k`, there exist a face `ρ` of the `k`-th
edgewise subdivision of the `d`-simplex and an affine placement of diameter `δ` for which an edge
of `ρ` has length strictly greater than `α * δ`. In particular, for `d = 3` and `k = 2`, edge
lengths can approach `δ` (exceeding both `(1 / 2) * δ` and `(√3 / 2) * δ`). -/
theorem exists_edgewiseSubdivision_edge_norm_gt {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k)
    {δ α : ℝ} (hδ : 0 < δ) (hα : α < (2 : ℝ) / (k : ℝ)) :
    ∃ (K : PreAbstractSimplicialComplex (Fin (d + 1)))
      (ρ : Finset (K.EdgewiseVertex k))
      (u w : K.EdgewiseVertex k)
      (v : Fin (d + 1) → ℝ),
      ρ ∈ K.edgewiseSubdivision k ∧ u ∈ ρ ∧ w ∈ ρ ∧
        (∀ a b : Fin (d + 1), ‖v a - v b‖ ≤ δ) ∧
        α * δ < ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ := by
  obtain ⟨ρ, u, w, hρ, hu, hw, hdiff⟩ :=
    exists_edgewiseSubdivision_pair_witness (E := ℝ) hd hk
  let v : Fin (d + 1) → ℝ := fun a => if Odd a.1 then δ else 0
  refine ⟨⊤, ρ, u, w, v, hρ, hu, hw, ?_, ?_⟩
  · intro a b
    dsimp [v]
    split_ifs <;> simp [abs_of_pos hδ, hδ.le]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hv : (v ⟨1, by omega⟩ - v ⟨0, by omega⟩) + (v ⟨3, by omega⟩ - v ⟨2, by omega⟩) =
        2 * δ := by
      have ho1 : Odd 1 := by decide
      have ho3 : Odd 3 := by decide
      have hn0 : ¬Odd 0 := by decide
      have hn2 : ¬Odd 2 := by decide
      simp [v, ho1, ho3, hn0, hn2]
      ring
    rw [norm_sub_rev, hdiff v, hv, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.mpr hk_pos) (by linarith))]
    have hlt : α * δ < ((2 : ℝ) / (k : ℝ)) * δ := mul_lt_mul_of_pos_right hα hδ
    have heq : (k : ℝ)⁻¹ * (2 * δ) = ((2 : ℝ) / (k : ℝ)) * δ := by
      field_simp [hk_ne]
    linarith

/-- **Affinely independent sharpness witness for dyadic edgewise subdivisions in `ℝ³`.**
For every `n ≥ 1`, `δ > 0`, and `α < 2 / 2 ^ n`, there exist an affinely independent tetrahedral
placement `v : Fin 4 → EuclideanSpace ℝ (Fin 3)` of pairwise diameter at most `δ` and an edge
`{u, w}` of `(⊤ : PreAbstractSimplicialComplex (Fin 4)).edgewiseSubdivision (2 ^ n)` whose
endpoints have Euclidean distance strictly greater than `α * δ`. -/
theorem exists_affineIndependent_edgewiseSubdivision_pow_two_edge_norm_gt
    {n : ℕ} (hn : 1 ≤ n) {δ α : ℝ} (hδ : 0 < δ) (hα : α < (2 : ℝ) / (2 : ℝ) ^ n) :
    ∃ (ρ : Finset ((⊤ : PreAbstractSimplicialComplex (Fin 4)).EdgewiseVertex (2 ^ n)))
      (u w : (⊤ : PreAbstractSimplicialComplex (Fin 4)).EdgewiseVertex (2 ^ n))
      (v : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      AffineIndependent ℝ v ∧
        ρ ∈ (⊤ : PreAbstractSimplicialComplex (Fin 4)).edgewiseSubdivision (2 ^ n) ∧
        u ∈ ρ ∧ w ∈ ρ ∧
        (∀ a b : Fin 4, ‖v a - v b‖ ≤ δ) ∧
        α * δ < ‖edgewiseAffineVertex v u.1 - edgewiseAffineVertex v w.1‖ := by
  have hk_ge : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  obtain ⟨ρ, u, w, hρ, hu, hw, hdiff⟩ :=
    exists_edgewiseSubdivision_pair_witness (d := 3) (k := 2 ^ n)
      (E := EuclideanSpace ℝ (Fin 3)) (le_refl 3) hk_ge
  set α₀ : ℝ := max α 0
  have hα₀_nonneg : 0 ≤ α₀ := le_max_right _ _
  have hα₀_lt : α₀ < (2 : ℝ) / (2 : ℝ) ^ n := max_lt hα (by positivity)
  set β : ℝ := α₀ * (2 : ℝ) ^ n / 2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hβ_nonneg : 0 ≤ β := by positivity
  have hβ_lt : β < 1 := by
    have hmul : α₀ * (2 : ℝ) ^ n < 2 := (lt_div_iff₀ h2n_pos).mp hα₀_lt
    dsimp [β]
    linarith
  have h1m : 0 < 1 - β ^ 2 := by nlinarith
  set ε : ℝ := (δ / 2) * Real.sqrt (1 - β ^ 2)
  have hε_pos : 0 < ε := mul_pos (by linarith) (Real.sqrt_pos.mpr h1m)
  have hε_sq : 2 * ε ^ 2 = (1 / 2 : ℝ) * (1 - β ^ 2) * δ ^ 2 := by
    dsimp [ε]
    rw [mul_pow, Real.sq_sqrt h1m.le]
    ring
  have hr_arg_pos : 0 < δ ^ 2 - 2 * ε ^ 2 := by
    rw [hε_sq]
    nlinarith [sq_nonneg β]
  set r : ℝ := Real.sqrt (δ ^ 2 - 2 * ε ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg_pos
  have hr_sq : r ^ 2 = δ ^ 2 - 2 * ε ^ 2 := Real.sq_sqrt hr_arg_pos.le
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![0, r • e₀, ε • e₁, r • e₀ + ε • e₁ + ε • e₂]
  refine ⟨ρ, u, w, v, ?_, hρ, hu, hw, ?_, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4), Fintype.linearIndependent_iff]
    intro g hg
    have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    have h0 : g ⟨1, by decide⟩ * r + g ⟨3, by decide⟩ * r = 0 := by
      have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hg
      simp [huniv, e₀, e₁, e₂, v] at h0'
      linarith
    have h1 : g ⟨2, by decide⟩ * ε + g ⟨3, by decide⟩ * ε = 0 := by
      have h1' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hg
      simp [huniv, e₀, e₁, e₂, v] at h1'
      linarith
    have hg3 : g ⟨3, by decide⟩ = 0 := by
      have h2' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hg
      simp [huniv, e₀, e₁, e₂, v] at h2'
      exact h2'.resolve_right hε_pos.ne'
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have : g ⟨2, by decide⟩ * ε = 0 := by
        rw [hg3] at h1
        linarith
      exact (mul_eq_zero.mp this).resolve_right hε_pos.ne'
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have : g ⟨1, by decide⟩ * r = 0 := by
        rw [hg3] at h0
        linarith
      exact (mul_eq_zero.mp this).resolve_right hr_pos.ne'
    intro i
    fin_cases i
    · exact hg1
    · exact hg2
    · exact hg3
  · intro a b
    rw [← sq_le_sq₀ (norm_nonneg _) hδ.le, EuclideanSpace.norm_sq_eq]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_three, e₀, e₁, e₂, PiLp.single_apply, v] <;>
      linarith [hr_sq, sq_nonneg r, sq_nonneg ε]
  · have hvec :
        (v ⟨1, by omega⟩ - v ⟨0, by omega⟩) + (v ⟨3, by omega⟩ - v ⟨2, by omega⟩) =
          (2 * r) • e₀ + ε • e₂ := by
      ext j
      fin_cases j <;> simp [v, e₀, e₁, e₂]
      ring
    have hnorm_ge : 2 * r ≤ ‖(2 * r) • e₀ + ε • e₂‖ := by
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, e₀, e₂, PiLp.single_apply]
      nlinarith
    have h2r_gt : α * δ < (2 * r) / (2 : ℝ) ^ n := by
      have hr_gt : β * δ < r := by
        rw [← sq_lt_sq₀ (mul_nonneg hβ_nonneg hδ.le) hr_pos.le, hr_sq, hε_sq]
        have hpos : 0 < (1 - β ^ 2) * δ ^ 2 := mul_pos h1m (sq_pos_of_pos hδ)
        linarith
      have hα₀_mul : α₀ * δ < (2 * r) / (2 : ℝ) ^ n := by
        rw [lt_div_iff₀ h2n_pos]
        have hβ_eq : β * δ = (α₀ * (2 : ℝ) ^ n * δ) / 2 := by
          dsimp [β]
          ring
        linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left α 0) hδ.le) hα₀_mul
    have hk_eq : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [norm_sub_rev, hdiff v, hvec, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
      hk_eq]
    calc α * δ < (2 * r) / (2 : ℝ) ^ n := h2r_gt
      _ = ((2 : ℝ) ^ n)⁻¹ * (2 * r) := by rw [div_eq_inv_mul]
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ‖(2 * r) • e₀ + ε • e₂‖ :=
          mul_le_mul_of_nonneg_left hnorm_ge (inv_nonneg.mpr h2n_pos.le)

end EdgeBounds

end PreAbstractSimplicialComplex
