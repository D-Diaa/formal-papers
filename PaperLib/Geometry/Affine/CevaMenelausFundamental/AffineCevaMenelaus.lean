module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Incenter
public import Mathlib.Geometry.Euclidean.MongePoint

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Field.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.Incenter.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.Ceva
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.LinearAlgebra.AffineSpace.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Affine Division Ratios, Menelaus, Ceva, Desargues, and Pappus

This module develops the affine theory of signed division ratios, triangle barycentric coordinates,
bidirectional Menelaus and Ceva theorems over arbitrary fields, Euclidean concurrency corollaries,
and parallel affine formulations of Desargues's and Pappus's theorems:

* `collinearSignedRatio K A B X`: signed division ratio $AX/XB$ along `line[K, A, B]`, preserved
  by injective affine maps and affine equivalences.
* `triangleBaryCoord K hABC i`: barycentric coordinates on `affineSpan K (Set.range ![A, B, C])`,
  opposite-sideline characterization, `mem_triangleSpan_of_mem_side`, and cevian ratio formula.
* `menelaus_collinear_iff_prod_eq_negOne`, `ceva_concurrent_or_parallel_iff_prod_eq_one`,
  `ceva_concurrent_iff_prod_eq_one`, `not_collinear_and_concurrent_of_char_ne_two`, and concurrency
  of Euclidean medians (`centroid_concurrent_medians_via_ceva`), internal angle bisectors
  (`incenter_concurrent_angleBisectors_via_ceva`), and altitudes
  (`orthocenter_concurrent_altitudes_via_ceva`).
* `affine_desargues_parallel_sides`, `affine_desargues_perspective_parallel`,
  `affine_pappus_parallel`, and non-degenerate witnesses over `ℚ`, `ℝ²`, and `ZMod 5`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Geometry.AffineHellyTverberg

open scoped Affine EuclideanGeometry RealInnerProductSpace

section SignedRatio

variable (K : Type*) {V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

private lemma smul_eq_smul_cancel_of_vsub_ne_zero {v : V} (hv : v ≠ 0) {r₁ r₂ : K}
    (h : r₁ • v = r₂ • v) : r₁ = r₂ :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hv)

/-- The signed affine division ratio $A X / X B$ along the line through $A$ and $B$:
when $X \ne B$ and $X \in \mathrm{line}_K(A, B)$, it returns the unique scalar $r \in K$
satisfying $X -_{\mathrm{v}} A = r \cdot (B -_{\mathrm{v}} X)$; otherwise it returns $0$. -/
@[expose] noncomputable def collinearSignedRatio (A B X : P) : K :=
  let _ := Classical.propDecidable (X ≠ B ∧ X ∈ line[K, A, B])
  if h : X ≠ B ∧ X ∈ line[K, A, B] then Classical.choose (show ∃ r : K, X -ᵥ A = r • (B -ᵥ X) by
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.2 with ⟨t, ht⟩
    exact ⟨t / (1 - t), by rw [← ht, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap,
      smul_smul, div_mul_cancel₀ t fun h0 =>
        h.1 (by rw [← ht, (eq_of_sub_eq_zero h0).symm, AffineMap.lineMap_apply_one])]⟩) else 0

/-- Definitional characterization of `collinearSignedRatio`: when `X ∈ line[K, A, B]` and
`X ≠ B`, it equals the unique `r` with `X -ᵥ A = r • (B -ᵥ X)`, and otherwise `0`. -/
theorem collinearSignedRatio_def (A B X : P) :
    collinearSignedRatio K A B X =
      let _ := Classical.propDecidable (X ≠ B ∧ X ∈ line[K, A, B])
      if h : X ≠ B ∧ X ∈ line[K, A, B] then Classical.choose (show ∃ r : K, X -ᵥ A = r • (B -ᵥ X) by
        rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.2 with ⟨t, ht⟩
        exact ⟨t / (1 - t), by rw [← ht, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap,
          smul_smul, div_mul_cancel₀ t fun h0 =>
            h.1 (by rw [← ht, (eq_of_sub_eq_zero h0).symm,
              AffineMap.lineMap_apply_one])]⟩) else 0 :=
  rfl

private lemma collinearSignedRatio_of_not_mem {A B X : P}
    (hnot : ¬ (X ≠ B ∧ X ∈ line[K, A, B])) : collinearSignedRatio K A B X = 0 := by
  rw [collinearSignedRatio_def]; dsimp only
  let _ := Classical.propDecidable (X ≠ B ∧ X ∈ line[K, A, B]); exact dite_eq_right hnot

/-- When `X ∈ line[K, A, B]` and `X ≠ B`, `X -ᵥ A = collinearSignedRatio K A B X • (B -ᵥ X)`. -/
theorem vsub_eq_collinearSignedRatio_smul {A B X : P}
    (hmem : X ∈ line[K, A, B]) (hXB : X ≠ B) :
    X -ᵥ A = collinearSignedRatio K A B X • (B -ᵥ X) := by
  rw [collinearSignedRatio_def]; dsimp only
  split_ifs with h
  · exact Classical.choose_spec (show ∃ r : K, X -ᵥ A = r • (B -ᵥ X) by
      rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.2 with ⟨t, ht⟩
      exact ⟨t / (1 - t), by rw [← ht, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap,
        smul_smul, div_mul_cancel₀ t fun h0 =>
          h.1 (by rw [← ht, (eq_of_sub_eq_zero h0).symm, AffineMap.lineMap_apply_one])]⟩)
  · exact absurd ⟨hXB, hmem⟩ h

/-- Characterization of `collinearSignedRatio K A B X = r` when `X ≠ B` and `X ∈ line[K, A, B]`. -/
theorem collinearSignedRatio_eq_iff {A B X : P} (hmem : X ∈ line[K, A, B]) (hXB : X ≠ B) {r : K} :
    collinearSignedRatio K A B X = r ↔ X -ᵥ A = r • (B -ᵥ X) :=
  ⟨fun hr => hr ▸ vsub_eq_collinearSignedRatio_smul K hmem hXB, fun hr =>
    smul_eq_smul_cancel_of_vsub_ne_zero K (vsub_ne_zero.mpr hXB.symm)
      ((vsub_eq_collinearSignedRatio_smul K hmem hXB).symm.trans hr)⟩

/-- The signed affine division ratio at the left endpoint `A` is `0`. -/
@[simp, grind =]
theorem collinearSignedRatio_self_left (A B : P) : collinearSignedRatio K A B A = 0 := by
  by_cases hAB : A = B
  · exact collinearSignedRatio_of_not_mem K (fun h => h.1 hAB)
  · rw [collinearSignedRatio_eq_iff K (left_mem_affineSpan_pair K A B) hAB]; simp

/-- The signed affine division ratio at the right endpoint `B` is `0`. -/
@[simp, grind =]
theorem collinearSignedRatio_self_right (A B : P) : collinearSignedRatio K A B B = 0 :=
  collinearSignedRatio_of_not_mem K (fun h => h.1 rfl)

/-- A point `X` on `line[K, A, B]` strictly distinct from `A` and `B` has nonzero signed ratio. -/
theorem collinearSignedRatio_ne_zero {A B X : P} (hmem : X ∈ line[K, A, B])
    (hXA : X ≠ A) (hXB : X ≠ B) : collinearSignedRatio K A B X ≠ 0 := fun hr0 => hXA (by
  have h := vsub_eq_collinearSignedRatio_smul K hmem hXB
  rwa [hr0, zero_smul, vsub_eq_zero_iff_eq] at h)

/-- For `X ∈ line[K, A, B]` with `X ≠ B`, `1 + collinearSignedRatio K A B X ≠ 0`. -/
theorem one_add_collinearSignedRatio_ne_zero {A B X : P}
    (hmem : X ∈ line[K, A, B]) (hXB : X ≠ B) : 1 + collinearSignedRatio K A B X ≠ 0 := by
  intro h0; have h := vsub_eq_collinearSignedRatio_smul K hmem hXB
  rw [eq_neg_of_add_eq_zero_right h0, neg_one_smul, neg_vsub_eq_vsub_rev] at h
  have hAB : A = B := by simpa [neg_vsub_eq_vsub_rev] using congrArg (fun v : V => (-v) +ᵥ X) h
  subst hAB; exact hXB (AffineSubspace.mem_affineSpan_singleton K V |>.mp (by simpa using hmem))

/-- Reconstruction of `X` from `A`, `B`, and `collinearSignedRatio K A B X` via
`AffineMap.lineMap`. -/
theorem lineMap_collinearSignedRatio {A B X : P} (hmem : X ∈ line[K, A, B]) (hXB : X ≠ B) :
    AffineMap.lineMap A B
      (collinearSignedRatio K A B X / (1 + collinearSignedRatio K A B X)) = X := by
  set r := collinearSignedRatio K A B X
  have h1r := one_add_collinearSignedRatio_ne_zero K hmem hXB
  have hr := vsub_eq_collinearSignedRatio_smul K hmem hXB
  rw [← vsub_sub_vsub_cancel_right B X A, smul_sub] at hr
  have h1 : (1 + r) • (X -ᵥ A) = r • (B -ᵥ A) := by
    rw [add_smul, one_smul]; nth_rw 1 [hr]; exact sub_add_cancel _ _
  rw [AffineMap.lineMap_apply, ← show X -ᵥ A = (r / (1 + r)) • (B -ᵥ A) by
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ h1r, one_smul], vsub_vadd]

/-- Computing `collinearSignedRatio` of a `lineMap` point `lineMap A B (r / (1 + r))`. -/
@[simp]
theorem collinearSignedRatio_lineMap {A B : P} (hAB : A ≠ B) {r : K} (hr : 1 + r ≠ 0) :
    collinearSignedRatio K A B (AffineMap.lineMap A B (r / (1 + r))) = r := by
  have hmem := AffineMap.lineMap_mem_affineSpan_pair (r / (1 + r)) A B
  have hXB : AffineMap.lineMap A B (r / (1 + r)) ≠ B := fun h =>
    (AffineMap.lineMap_eq_right_iff.mp h).elim hAB fun hd => one_ne_zero (by
      have hm := congrArg (· * (1 + r)) hd; rw [div_mul_cancel₀ r hr, one_mul] at hm
      linear_combination -hm)
  rw [collinearSignedRatio_eq_iff K hmem hXB, AffineMap.lineMap_vsub_left,
    AffineMap.right_vsub_lineMap, smul_smul]; congr 1; field_simp; ring

/-- Swapping `A` and `B` inverts `collinearSignedRatio` on points of `line[K, A, B]` distinct
from `A` and `B`. -/
theorem collinearSignedRatio_mul_symm {A B X : P} (hmem : X ∈ line[K, A, B])
    (hXA : X ≠ A) (hXB : X ≠ B) :
    collinearSignedRatio K A B X * collinearSignedRatio K B A X = 1 := by
  have hmem' : X ∈ line[K, B, A] := by rwa [AffineSubspace.affineSpan_pair_comm]
  have h3 : (1 : K) • (X -ᵥ A) =
      (collinearSignedRatio K A B X * collinearSignedRatio K B A X) • (X -ᵥ A) := by
    conv_lhs =>
      rw [one_smul, vsub_eq_collinearSignedRatio_smul K hmem hXB, ← neg_vsub_eq_vsub_rev X B,
        vsub_eq_collinearSignedRatio_smul K hmem' hXA, ← smul_neg, neg_vsub_eq_vsub_rev, smul_smul]
  exact (smul_eq_smul_cancel_of_vsub_ne_zero K (vsub_ne_zero.mpr hXA) h3).symm

/-- The signed affine division ratio of the midpoint of `A` and `B` (for `A ≠ B`) is `1`. -/
@[simp]
theorem collinearSignedRatio_midpoint [NeZero (2 : K)] {A B : P} (hAB : A ≠ B) :
    let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
    collinearSignedRatio K A B (midpoint K A B) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  have hmem : midpoint K A B ∈ line[K, A, B] :=
    AffineMap.lineMap_mem_affineSpan_pair (⅟2 : K) A B
  rw [collinearSignedRatio_eq_iff K hmem (fun h => hAB ((midpoint_eq_right_iff K).mp h)),
    midpoint_vsub_left, right_vsub_midpoint, one_smul]

end SignedRatio

section AffineInvariance

variable (K : Type*) {V₁ P₁ V₂ P₂ : Type*} [Field K]
  [AddCommGroup V₁] [Module K V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module K V₂] [AddTorsor V₂ P₂]

/-- Injective affine maps preserve `collinearSignedRatio`. -/
theorem collinearSignedRatio_affineMap_injective (f : P₁ →ᵃ[K] P₂)
    (hf : Function.Injective f) (A B X : P₁) :
    collinearSignedRatio K (f A) (f B) (f X) = collinearSignedRatio K A B X := by
  by_cases hXB : X = B; · subst hXB; simp
  have hspan : line[K, f A, f B] = (line[K, A, B]).map f := by
    rw [AffineSubspace.map_span, Set.image_pair]
  by_cases hmem : X ∈ line[K, A, B]
  · rw [collinearSignedRatio_eq_iff K (hspan ▸ AffineSubspace.mem_map_of_mem f hmem)
      (fun h => hXB (hf h)), ← f.linear_apply_vsub, ← f.linear_apply_vsub, ← map_smul,
      vsub_eq_collinearSignedRatio_smul K hmem hXB]
  · have hmem' : f X ∉ line[K, f A, f B] := fun hm =>
      hmem ((AffineSubspace.mem_map_iff_mem_of_injective hf).mp (hspan ▸ hm))
    rw [collinearSignedRatio_of_not_mem K (fun h => hmem' h.2),
      collinearSignedRatio_of_not_mem K (fun h => hmem h.2)]

/-- Affine equivalences preserve `collinearSignedRatio`. -/
@[simp, grind =]
theorem collinearSignedRatio_affineEquiv_inv (e : P₁ ≃ᵃ[K] P₂) (A B X : P₁) :
    collinearSignedRatio K (e A) (e B) (e X) = collinearSignedRatio K A B X :=
  collinearSignedRatio_affineMap_injective K e.toAffineMap e.injective A B X

end AffineInvariance

section Barycentric
variable (K : Type*) {V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

private noncomputable def triangleSpanBasis {A B C : P} (hABC : AffineIndependent K ![A, B, C]) :
    AffineBasis (Fin 3) K (affineSpan K (Set.range ![A, B, C])) :=
  ⟨fun i => ⟨![A, B, C] i, subset_affineSpan K _ ⟨i, rfl⟩⟩,
    AffineIndependent.of_comp (affineSpan K (Set.range ![A, B, C])).subtype hABC,
    eq_top_iff.mpr fun y _ => by
      have hy : (y : P) ∈ AffineSubspace.map (affineSpan K (Set.range ![A, B, C])).subtype
          (affineSpan K (Set.range fun j : Fin 3 => (⟨![A, B, C] j,
            subset_affineSpan K _ ⟨j, rfl⟩⟩ : affineSpan K (Set.range ![A, B, C])))) := by
        rw [AffineSubspace.map_span, ← Set.range_comp]; exact y.2
      rcases hy with ⟨z, hz, hzy⟩; exact Subtype.ext hzy ▸ hz⟩

/-- The `i`-th barycentric coordinate affine functional on the affine span of an affinely
independent triangle `![A, B, C]` over an arbitrary field `K`, defined via `AffineBasis`. -/
@[expose] noncomputable def triangleBaryCoord {A B C : P}
    (hABC : AffineIndependent K ![A, B, C]) (i : Fin 3) :
    affineSpan K (Set.range ![A, B, C]) →ᵃ[K] K :=
  ({ toFun := fun j => ⟨![A, B, C] j, subset_affineSpan K _ ⟨j, rfl⟩⟩
     ind' := AffineIndependent.of_comp (affineSpan K (Set.range ![A, B, C])).subtype hABC
     tot' := eq_top_iff.mpr fun y _ => by
       have hy : (y : P) ∈ AffineSubspace.map (affineSpan K (Set.range ![A, B, C])).subtype
           (affineSpan K (Set.range fun j : Fin 3 => (⟨![A, B, C] j,
             subset_affineSpan K _ ⟨j, rfl⟩⟩ : affineSpan K (Set.range ![A, B, C])))) := by
         rw [AffineSubspace.map_span, ← Set.range_comp]; exact y.2
       rcases hy with ⟨z, hz, hzy⟩; exact Subtype.ext hzy ▸ hz } :
    AffineBasis (Fin 3) K (affineSpan K (Set.range ![A, B, C]))).coord i

/-- Definitional unfolding of `triangleBaryCoord` in terms of the canonical `AffineBasis` on
`affineSpan K (Set.range ![A, B, C])`. -/
theorem triangleBaryCoord_def {A B C : P} (hABC : AffineIndependent K ![A, B, C]) (i : Fin 3) :
    triangleBaryCoord K hABC i =
      ({ toFun := fun j => ⟨![A, B, C] j, subset_affineSpan K _ ⟨j, rfl⟩⟩
         ind' := AffineIndependent.of_comp (affineSpan K (Set.range ![A, B, C])).subtype hABC
         tot' := eq_top_iff.mpr fun y _ => by
           have hy : (y : P) ∈ AffineSubspace.map (affineSpan K (Set.range ![A, B, C])).subtype
               (affineSpan K (Set.range fun j : Fin 3 => (⟨![A, B, C] j,
                 subset_affineSpan K _ ⟨j, rfl⟩⟩ : affineSpan K (Set.range ![A, B, C])))) := by
             rw [AffineSubspace.map_span, ← Set.range_comp]; exact y.2
           rcases hy with ⟨z, hz, hzy⟩; exact Subtype.ext hzy ▸ hz } :
        AffineBasis (Fin 3) K (affineSpan K (Set.range ![A, B, C]))).coord i := rfl

/-- Evaluation of `triangleBaryCoord K hABC i` at vertex `A`. -/
@[simp, grind =]
theorem triangleBaryCoord_vertex_zero {A B C : P} (hABC : AffineIndependent K ![A, B, C])
    (hA : A ∈ affineSpan K (Set.range ![A, B, C])) (i : Fin 3) :
    triangleBaryCoord K hABC i ⟨A, hA⟩ = if i = 0 then 1 else 0 :=
  (triangleSpanBasis K hABC).coord_apply i 0

/-- Evaluation of `triangleBaryCoord K hABC i` at vertex `B`. -/
@[simp, grind =]
theorem triangleBaryCoord_vertex_one {A B C : P} (hABC : AffineIndependent K ![A, B, C])
    (hB : B ∈ affineSpan K (Set.range ![A, B, C])) (i : Fin 3) :
    triangleBaryCoord K hABC i ⟨B, hB⟩ = if i = 1 then 1 else 0 :=
  (triangleSpanBasis K hABC).coord_apply i 1

/-- Evaluation of `triangleBaryCoord K hABC i` at vertex `C`. -/
@[simp, grind =]
theorem triangleBaryCoord_vertex_two {A B C : P} (hABC : AffineIndependent K ![A, B, C])
    (hC : C ∈ affineSpan K (Set.range ![A, B, C])) (i : Fin 3) :
    triangleBaryCoord K hABC i ⟨C, hC⟩ = if i = 2 then 1 else 0 :=
  (triangleSpanBasis K hABC).coord_apply i 2

/-- For every point `X` in `affineSpan K (Set.range ![A, B, C])`, the three barycentric
coordinates sum to `1`. -/
@[simp]
theorem sum_triangleBaryCoord {A B C : P} (hABC : AffineIndependent K ![A, B, C])
    (X : affineSpan K (Set.range ![A, B, C])) :
    ∑ i : Fin 3, triangleBaryCoord K hABC i X = 1 :=
  (triangleSpanBasis K hABC).sum_coord_apply_eq_one X

/-- Reconstructing a point `X` in `affineSpan K (Set.range ![A, B, C])` as the affine
combination of `![A, B, C]` weighted by `triangleBaryCoord K hABC · X`. -/
theorem affineCombination_triangleBaryCoord {A B C : P} (hABC : AffineIndependent K ![A, B, C])
    (X : affineSpan K (Set.range ![A, B, C])) :
    Finset.univ.affineCombination K ![A, B, C] (fun i => triangleBaryCoord K hABC i X) =
      (X : P) := by
  have hmap := congrArg (affineSpan K (Set.range ![A, B, C])).subtype
    ((triangleSpanBasis K hABC).affineCombination_coord_eq_self X)
  change (affineSpan K (Set.range ![A, B, C])).subtype
    (Finset.univ.affineCombination K (triangleSpanBasis K hABC)
      (fun i => triangleBaryCoord K hABC i X)) = (X : P) at hmap
  rwa [Finset.map_affineCombination _ _ _ (sum_triangleBaryCoord K hABC X)] at hmap

/-- Evaluating `triangleBaryCoord K hABC i` at an affine combination of `![A, B, C]` with weights
summing to `1`. -/
@[simp]
theorem triangleBaryCoord_affineCombination {A B C : P} (hABC : AffineIndependent K ![A, B, C])
    {w : Fin 3 → K} (hw : ∑ j, w j = 1)
    (hmem : Finset.univ.affineCombination K ![A, B, C] w ∈ affineSpan K (Set.range ![A, B, C]))
    (i : Fin 3) :
    triangleBaryCoord K hABC i ⟨Finset.univ.affineCombination K ![A, B, C] w, hmem⟩ = w i := by
  have hpt : (⟨Finset.univ.affineCombination K ![A, B, C] w, hmem⟩ :
      affineSpan K (Set.range ![A, B, C])) =
      Finset.univ.affineCombination K (triangleSpanBasis K hABC) w :=
    Subtype.ext (Finset.map_affineCombination Finset.univ (triangleSpanBasis K hABC) w hw
      (affineSpan K (Set.range ![A, B, C])).subtype).symm
  rw [hpt]; exact (triangleSpanBasis K hABC).coord_apply_combination_of_mem (Finset.mem_univ i) hw

/-- A point `X` in `affineSpan K (Set.range ![A, B, C])` lies on the side line opposite vertex
`i` if and only if `triangleBaryCoord K hABC i X = 0`. -/
theorem mem_line_opposite_iff_triangleBaryCoord_eq_zero {A B C : P}
    (hABC : AffineIndependent K ![A, B, C])
    (X : affineSpan K (Set.range ![A, B, C])) (i : Fin 3) :
    (X : P) ∈ line[K, ![A, B, C] (i + 1), ![A, B, C] (i + 2)] ↔
      triangleBaryCoord K hABC i X = 0 := by
  let htri : Affine.Triangle K P := ⟨![A, B, C], hABC⟩
  have hs : ({i}ᶜ : Set (Fin 3)) = {i + 1, i + 2} := by
    ext j; fin_cases i <;> fin_cases j <;> decide
  have hface : line[K, htri.points (i + 1), htri.points (i + 2)] =
      affineSpan K (Set.range (htri.faceOpposite i).points) := by
    rw [Affine.Simplex.range_faceOpposite_points]; simp [htri, hs]
  change (X : P) ∈ line[K, htri.points (i + 1), htri.points (i + 2)] ↔ _
  rw [hface, (affineCombination_triangleBaryCoord K hABC X).symm]
  exact Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff
    (s := htri) (sum_triangleBaryCoord K hABC X)

/-- Any point on the line joining two vertices `![A, B, C] i` and `![A, B, C] j` lies in
`affineSpan K (Set.range ![A, B, C])`. -/
theorem mem_triangleSpan_of_mem_side {A B C : P} {i j : Fin 3}
    {X : P} (hX : X ∈ line[K, ![A, B, C] i, ![A, B, C] j]) :
    X ∈ affineSpan K (Set.range ![A, B, C]) :=
  Set.mem_of_mem_of_subset hX (affineSpan_mono K (by rintro y (rfl | rfl) <;> exact ⟨_, rfl⟩))

/-- The signed affine division ratio of a cevian foot `X ∈ line[K, ![A, B, C] j, ![A, B, C] l]`
with `X ≠ ![A, B, C] l` and `j ≠ l` equals the ratio of barycentric coordinates
`triangleBaryCoord K hABC l X / triangleBaryCoord K hABC j X`. -/
theorem collinearSignedRatio_cevianFoot_eq_div {A B C : P}
    (hABC : AffineIndependent K ![A, B, C]) {j l : Fin 3} (hjl : j ≠ l)
    {X : P} (hmem : X ∈ line[K, ![A, B, C] j, ![A, B, C] l]) (hXl : X ≠ ![A, B, C] l) :
    collinearSignedRatio K (![A, B, C] j) (![A, B, C] l) X =
      triangleBaryCoord K hABC l ⟨X, mem_triangleSpan_of_mem_side K hmem⟩ /
        triangleBaryCoord K hABC j ⟨X, mem_triangleSpan_of_mem_side K hmem⟩ := by
  have hXspan := mem_triangleSpan_of_mem_side K hmem
  set r := collinearSignedRatio K (![A, B, C] j) (![A, B, C] l) X
  have h1r : 1 + r ≠ 0 := one_add_collinearSignedRatio_ne_zero K hmem hXl
  let w : Fin 3 → K := Finset.affineCombinationLineMapWeights j l (r / (1 + r))
  have hw_sum : ∑ t : Fin 3, w t = 1 := Finset.sum_affineCombinationLineMapWeights
    Finset.univ (Finset.mem_univ j) (Finset.mem_univ l) (r / (1 + r))
  have hw_comb : Finset.univ.affineCombination K ![A, B, C] w = X := by
    rw [Finset.affineCombination_affineCombinationLineMapWeights Finset.univ ![A, B, C]
      (Finset.mem_univ j) (Finset.mem_univ l) (r / (1 + r))]
    exact lineMap_collinearSignedRatio K hmem hXl
  have hcoord (t : Fin 3) : triangleBaryCoord K hABC t ⟨X, hXspan⟩ = w t := by
    simpa [hw_comb] using
      triangleBaryCoord_affineCombination K hABC hw_sum (hw_comb.symm ▸ hXspan) t
  rw [hcoord l, hcoord j]; dsimp only [w]
  rw [Finset.affineCombinationLineMapWeights_apply_right hjl _,
    Finset.affineCombinationLineMapWeights_apply_left hjl _,
    show 1 - r / (1 + r) = 1 / (1 + r) by field_simp; ring]; field_simp

end Barycentric

section MenelausCeva

variable (K : Type*) {V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

private lemma linearIndependent_vsub_sides {A B C : P}
    (hABC : AffineIndependent K ![A, B, C]) : LinearIndependent K ![B -ᵥ A, C -ᵥ A] := by
  have hc := ((affineIndependent_iff_linearIndependent_vsub K ![A, B, C] 0).mp hABC).comp
    (fun j : Fin 2 => (⟨j.succ, Fin.succ_ne_zero j⟩ : {x : Fin 3 // x ≠ 0}))
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp_all)
  convert hc using 1; ext j; fin_cases j <;> rfl

private structure CevianFrame (A B C D E F : P) (d e f : K) : Prop where
  indep : LinearIndependent K ![B -ᵥ A, C -ᵥ A]
  hd1 : 1 + d ≠ 0
  he1 : 1 + e ≠ 0
  hf1 : 1 + f ≠ 0
  hDA : D -ᵥ A = (1 / (1 + d)) • (B -ᵥ A) + (d / (1 + d)) • (C -ᵥ A)
  hEB : E -ᵥ B = (-1 : K) • (B -ᵥ A) + (1 / (1 + e)) • (C -ᵥ A)
  hFC : F -ᵥ C = (f / (1 + f)) • (B -ᵥ A) + (-1 : K) • (C -ᵥ A)

private lemma mkCevianFrame {A B C D E F : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hD : D ∈ line[K, B, C]) (hDC : D ≠ C) (hE : E ∈ line[K, C, A]) (hEA : E ≠ A)
    (hF : F ∈ line[K, A, B]) (hFB : F ≠ B) :
    CevianFrame K A B C D E F (collinearSignedRatio K B C D)
      (collinearSignedRatio K C A E) (collinearSignedRatio K A B F) := by
  have hd1 := one_add_collinearSignedRatio_ne_zero K hD hDC
  have he1 := one_add_collinearSignedRatio_ne_zero K hE hEA
  have hf1 := one_add_collinearSignedRatio_ne_zero K hF hFB
  have hDl := lineMap_collinearSignedRatio K hD hDC
  have hEl := lineMap_collinearSignedRatio K hE hEA
  have hFl := lineMap_collinearSignedRatio K hF hFB
  set d := collinearSignedRatio K B C D
  set e := collinearSignedRatio K C A E
  set f := collinearSignedRatio K A B F
  have hAC : A -ᵥ C = -(C -ᵥ A) := (neg_vsub_eq_vsub_rev C A).symm
  refine ⟨linearIndependent_vsub_sides K hABC, hd1, he1, hf1, ?_, ?_, ?_⟩
  · rw [← hDl, AffineMap.lineMap_apply, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right C B A, smul_sub,
      ← (show 1 - d / (1 + d) = 1 / (1 + d) by field_simp; ring), sub_smul, one_smul]
    module
  · have hE' : E -ᵥ A = (e / (1 + e)) • (A -ᵥ C) + (C -ᵥ A) := by
      rw [← hEl, AffineMap.lineMap_apply, vadd_vsub_assoc]
    rw [← vsub_add_vsub_cancel E A B, hE', hAC, ← neg_vsub_eq_vsub_rev B A, smul_neg,
      ← (show 1 - e / (1 + e) = 1 / (1 + e) by field_simp; ring)]; module
  · rw [← hFl, AffineMap.lineMap_apply, vadd_vsub_assoc, hAC]
    module

private lemma pair_indep_coeff {v1 v2 : V} (hv : LinearIndependent K ![v1, v2]) {a b : K}
    (h : a • v1 + b • v2 = 0) : a = 0 ∧ b = 0 :=
  (LinearIndependent.pair_iff.mp hv) a b h

/-- **Menelaus's theorem** (bidirectional) over an arbitrary field `K`:
for a non-degenerate triangle `A, B, C` and points `D ∈ line[K, B, C]` (`D ≠ C`),
`E ∈ line[K, C, A]` (`E ≠ A`), `F ∈ line[K, A, B]` (`F ≠ B`), the triple `{D, E, F}`
is collinear if and only if the product of signed division ratios equals `-1`. -/
theorem menelaus_collinear_iff_prod_eq_negOne {A B C D E F : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hD : D ∈ line[K, B, C]) (hDC : D ≠ C)
    (hE : E ∈ line[K, C, A]) (hEA : E ≠ A)
    (hF : F ∈ line[K, A, B]) (hFB : F ≠ B) :
    Collinear K ({D, E, F} : Set P) ↔
      collinearSignedRatio K B C D * collinearSignedRatio K C A E *
        collinearSignedRatio K A B F = -1 := by
  have fr := mkCevianFrame K hABC hD hDC hE hEA hF hFB
  set d := collinearSignedRatio K B C D; set e := collinearSignedRatio K C A E
  set f := collinearSignedRatio K A B F
  let v1 : V := B -ᵥ A; let v2 : V := C -ᵥ A
  have hED : E -ᵥ D = (-(1 / (1 + d))) • v1 + (1 / (1 + e) - d / (1 + d)) • v2 := by
    rw [← vsub_sub_vsub_cancel_right E D A, ← vsub_add_vsub_cancel E B A, fr.hEB, fr.hDA]
    change (-1 : K) • v1 + (1 / (1 + e)) • v2 + v1 - _ = _; module
  have hFD : F -ᵥ D = (f / (1 + f) - 1 / (1 + d)) • v1 + (-(d / (1 + d))) • v2 := by
    rw [← vsub_sub_vsub_cancel_right F D A, ← vsub_add_vsub_cancel F C A, fr.hFC, fr.hDA]
    change (f / (1 + f)) • v1 + (-1 : K) • v2 + v2 - _ = _; module
  have hD_ne_E : D ≠ E := fun h0 => fr.hd1 (by
    simpa [one_div] using (pair_indep_coeff K fr.indep (a := -(1 / (1 + d)))
      (b := 1 / (1 + e) - d / (1 + d)) (by rw [← hED, ← h0, vsub_self])).1)
  have hcol_iff : Collinear K ({D, E, F} : Set P) ↔ ∃ k : K, F -ᵥ D = k • (E -ᵥ D) := by
    refine ⟨fun hcol => ?_, fun ⟨k, hk⟩ => ?_⟩
    · have hFm := hcol.mem_affineSpan_of_mem_of_ne (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hD_ne_E
      rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hFm with ⟨k, hk⟩
      exact ⟨k, by rw [← hk, AffineMap.lineMap_vsub_left]⟩
    · have hFm : F ∈ line[K, D, E] := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨k, by rw [AffineMap.lineMap_apply, ← hk, vsub_vadd]⟩
      convert collinear_insert_of_mem_affineSpan_pair hFm using 1; ext x; simp [or_comm,
        or_left_comm]
  rw [hcol_iff]; constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := pair_indep_coeff K fr.indep
      (a := f / (1 + f) - 1 / (1 + d) - k * (-(1 / (1 + d))))
      (b := -(d / (1 + d)) - k * (1 / (1 + e) - d / (1 + d)))
      (by have hk' := sub_eq_zero.mpr hk; rw [hFD, hED] at hk'; convert hk' using 1; module)
    have hk1 : d * f - 1 + k * (1 + f) = 0 := by
      have hm := congrArg ((1 + d) * (1 + f) * ·) h1
      rw [mul_zero] at hm; rw [← hm]; field_simp [fr.hd1, fr.hf1]; ring
    have hk2 : -d * (1 + e) - k * (1 - d * e) = 0 := by
      have hm := congrArg ((1 + d) * (1 + e) * ·) h2
      rw [mul_zero] at hm; rw [← hm]; field_simp [fr.hd1, fr.he1]; ring
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
      linear_combination -(1 - d * e) * hk1 - (1 + f) * hk2 :
        (1 + d) * (d * e * f + 1) = 0)).resolve_left fr.hd1)
  · intro hprod; refine ⟨(1 - d * f) / (1 + f), ?_⟩
    rw [hFD, hED, smul_add, smul_smul, smul_smul]; congr 2
    · field_simp [fr.hd1, fr.hf1]; ring
    · apply sub_eq_zero.mp; apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero fr.hd1 fr.he1) fr.hf1)
      rw [mul_zero, show (1 + d) * (1 + e) * (1 + f) * (-(d / (1 + d)) -
        (1 - d * f) / (1 + f) * (1 / (1 + e) - d / (1 + d))) =
        -(1 + d) * (d * e * f + 1) by field_simp [fr.hd1, fr.he1, fr.hf1]; ring,
        hprod]; ring

private lemma ceva_line_mem_iff_params {A B C D E F P₀ : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hD : D ∈ line[K, B, C]) (hDC : D ≠ C)
    (hE : E ∈ line[K, C, A]) (hEA : E ≠ A)
    (hF : F ∈ line[K, A, B]) (hFB : F ≠ B) :
    (P₀ ∈ line[K, A, D] ∧ P₀ ∈ line[K, B, E] ∧ P₀ ∈ line[K, C, F]) ↔
      ∃ x y : K, P₀ -ᵥ A = x • (B -ᵥ A) + y • (C -ᵥ A) ∧
        (collinearSignedRatio K B C D * x = y ∧
          collinearSignedRatio K C A E * y = 1 - x - y ∧
          collinearSignedRatio K A B F * (1 - x - y) = x) := by
  have fr := mkCevianFrame K hABC hD hDC hE hEA hF hFB
  set d := collinearSignedRatio K B C D; set e := collinearSignedRatio K C A E
  set f := collinearSignedRatio K A B F
  let v1 : V := B -ᵥ A; let v2 : V := C -ᵥ A
  constructor
  · rintro ⟨hAD, hBE, hCF⟩
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hAD with ⟨t₁, ht₁⟩
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hBE with ⟨t₂, ht₂⟩
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hCF with ⟨t₃, ht₃⟩
    have hP1 : P₀ -ᵥ A = (t₁ / (1 + d)) • v1 + (t₁ * d / (1 + d)) • v2 := by
      rw [← ht₁, AffineMap.lineMap_vsub_left, fr.hDA, smul_add, smul_smul,
        smul_smul]; congr 2 <;> ring
    have hP2 : P₀ -ᵥ A = (1 - t₂) • v1 + (t₂ / (1 + e)) • v2 := by
      rw [← vsub_add_vsub_cancel P₀ B A, ← ht₂, AffineMap.lineMap_vsub_left, fr.hEB]
      change t₂ • ((-1 : K) • v1 + (1 / (1 + e)) • v2) + v1 = _; module
    have hP3 : P₀ -ᵥ A = (t₃ * f / (1 + f)) • v1 + (1 - t₃) • v2 := by
      rw [← vsub_add_vsub_cancel P₀ C A, ← ht₃, AffineMap.lineMap_vsub_left, fr.hFC]
      change t₃ • ((f / (1 + f)) • v1 + (-1 : K) • v2) + v2 = _; module
    have h12 := pair_indep_coeff K fr.indep (a := t₁ / (1 + d) - (1 - t₂))
      (b := t₁ * d / (1 + d) - t₂ / (1 + e)) (by
        have hs : (P₀ -ᵥ A) - (P₀ -ᵥ A) = 0 := sub_self _
        nth_rw 1 [hP1] at hs; rw [hP2] at hs; convert hs using 1; module)
    have h13 := pair_indep_coeff K fr.indep (a := t₁ / (1 + d) - t₃ * f / (1 + f))
      (b := t₁ * d / (1 + d) - (1 - t₃)) (by
        have hs : (P₀ -ᵥ A) - (P₀ -ᵥ A) = 0 := sub_self _
        nth_rw 1 [hP1] at hs; rw [hP3] at hs; convert hs using 1; module)
    refine ⟨t₁ / (1 + d), t₁ * d / (1 + d), hP1, by field_simp [fr.hd1],
      by rw [sub_eq_zero.mp h12.1, sub_eq_zero.mp h12.2]; field_simp [fr.he1]; ring,
      by rw [sub_eq_zero.mp h13.1, sub_eq_zero.mp h13.2]; field_simp [fr.hf1]; ring⟩
  · rintro ⟨x, y, hP0, hdx, hey, hfx⟩
    refine ⟨mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨x * (1 + d), by
      rw [AffineMap.lineMap_apply, show (x * (1 + d)) • (D -ᵥ A) = P₀ -ᵥ A by
        rw [hP0, fr.hDA, smul_add, smul_smul, smul_smul,
          show x * (1 + d) * (1 / (1 + d)) = x by field_simp [fr.hd1],
          show x * (1 + d) * (d / (1 + d)) = y by
            rw [show x * (1 + d) * (d / (1 + d)) = d * x by field_simp [fr.hd1], hdx]],
        vsub_vadd]⟩,
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨y * (1 + e), by
        have hs : (y * (1 + e)) • (E -ᵥ B) = P₀ -ᵥ B := by
          rw [← vsub_sub_vsub_cancel_right P₀ B A, hP0, fr.hEB, smul_add, smul_smul, smul_smul,
            show y * (1 + e) * (-1) = x - 1 by linear_combination -hey,
            show y * (1 + e) * (1 / (1 + e)) = y by field_simp [fr.he1]]
          change (x - 1) • v1 + y • v2 = (x • v1 + y • v2) - v1; module
        rw [AffineMap.lineMap_apply, hs, vsub_vadd]⟩,
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - x - y) * (1 + f), by
        have hs : ((1 - x - y) * (1 + f)) • (F -ᵥ C) = P₀ -ᵥ C := by
          rw [← vsub_sub_vsub_cancel_right P₀ C A, hP0, fr.hFC, smul_add, smul_smul, smul_smul,
            show (1 - x - y) * (1 + f) * (f / (1 + f)) = x by
              rw [show (1 - x - y) * (1 + f) * (f / (1 + f)) = f * (1 - x - y) by
                field_simp [fr.hf1], hfx],
            show (1 - x - y) * (1 + f) * (-1) = y - 1 by linear_combination -hfx]
          change x • v1 + (y - 1) • v2 = (x • v1 + y • v2) - v2; module
        rw [AffineMap.lineMap_apply, hs, vsub_vadd]⟩⟩

private lemma ceva_parallel_iff {A B C D E F : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hD : D ∈ line[K, B, C]) (hDC : D ≠ C)
    (hE : E ∈ line[K, C, A]) (hEA : E ≠ A)
    (hF : F ∈ line[K, A, B]) (hFB : F ≠ B) :
    (line[K, A, D] ∥ line[K, B, E] ∧ line[K, B, E] ∥ line[K, C, F]) ↔
      (1 + collinearSignedRatio K B C D +
        collinearSignedRatio K B C D * collinearSignedRatio K C A E = 0 ∧
       1 + collinearSignedRatio K C A E +
        collinearSignedRatio K C A E * collinearSignedRatio K A B F = 0) := by
  have fr := mkCevianFrame K hABC hD hDC hE hEA hF hFB
  set d := collinearSignedRatio K B C D; set e := collinearSignedRatio K C A E
  set f := collinearSignedRatio K A B F; let v1 : V := B -ᵥ A; let v2 : V := C -ᵥ A
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul,
    AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul]
  constructor
  · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
    obtain ⟨h1a, h1b⟩ := pair_indep_coeff K fr.indep
      (a := (z₁ : K) * (-1) - 1 / (1 + d)) (b := (z₁ : K) * (1 / (1 + e)) - d / (1 + d))
      (by have hs := sub_eq_zero.mpr hz₁
          rw [Units.smul_def, fr.hEB, fr.hDA, smul_add, smul_smul, smul_smul] at hs
          convert hs using 1; module)
    have hde : 1 + d + d * e = 0 := by
      rw [show (z₁ : K) = -(1 / (1 + d)) by linear_combination -h1a] at h1b
      have hm := congrArg ((1 + d) * (1 + e) * ·) h1b; rw [mul_zero] at hm
      linear_combination (by field_simp [fr.hd1, fr.he1]; ring : 1 + d + d * e =
        -(1 + d) * (1 + e) * (-(1 / (1 + d)) * (1 / (1 + e)) - d / (1 + d))) - hm
    obtain ⟨h2a, h2b⟩ := pair_indep_coeff K fr.indep
      (a := (z₂ : K) * (f / (1 + f)) - (-1 : K)) (b := (z₂ : K) * (-1) - 1 / (1 + e))
      (by have hs := sub_eq_zero.mpr hz₂
          rw [Units.smul_def, fr.hFC, fr.hEB, smul_add, smul_smul, smul_smul] at hs
          convert hs using 1; module)
    have hef : 1 + e + e * f = 0 := by
      rw [show (z₂ : K) = -(1 / (1 + e)) by linear_combination -h2b] at h2a
      have hm := congrArg ((1 + e) * (1 + f) * ·) h2a; rw [mul_zero] at hm
      linear_combination (by field_simp [fr.he1, fr.hf1]; ring : 1 + e + e * f =
        (1 + e) * (1 + f) * (-(1 / (1 + e)) * (f / (1 + f)) - (-1))) + hm
    exact ⟨hde, hef⟩
  · rintro ⟨hde, hef⟩
    refine ⟨⟨Units.mk0 (-(1 + d)⁻¹) (neg_ne_zero.mpr (inv_ne_zero fr.hd1)), ?_⟩,
      ⟨Units.mk0 (-(1 + e)⁻¹) (neg_ne_zero.mpr (inv_ne_zero fr.he1)), ?_⟩⟩
    · rw [Units.smul_def, fr.hEB, fr.hDA, smul_add, smul_smul, smul_smul]
      change (-(1 + d)⁻¹ * (-1)) • v1 + (-(1 + d)⁻¹ * (1 / (1 + e))) • v2 =
        (1 / (1 + d)) • v1 + (d / (1 + d)) • v2; congr 2; · simp [one_div]
      · apply sub_eq_zero.mp; apply mul_left_cancel₀ (mul_ne_zero fr.hd1 fr.he1)
        rw [mul_zero, show (1 + d) * (1 + e) * (-(1 + d)⁻¹ * (1 / (1 + e)) -
          d / (1 + d)) = -(1 + d + d * e) by field_simp [fr.hd1, fr.he1]; ring,
          hde, neg_zero]
    · rw [Units.smul_def, fr.hFC, fr.hEB, smul_add, smul_smul, smul_smul]
      change (-(1 + e)⁻¹ * (f / (1 + f))) • v1 + (-(1 + e)⁻¹ * (-1)) • v2 =
        (-1 : K) • v1 + (1 / (1 + e)) • v2; congr 2
      · apply sub_eq_zero.mp; apply mul_left_cancel₀ (mul_ne_zero fr.he1 fr.hf1)
        rw [mul_zero, show (1 + e) * (1 + f) * (-(1 + e)⁻¹ * (f / (1 + f)) -
          (-1)) = 1 + e + e * f by field_simp [fr.he1, fr.hf1]; ring, hef]
      · simp [one_div]

/-- **Unconditional Ceva's theorem** (concurrency or parallel cevians) over an arbitrary field `K`:
for a non-degenerate triangle `A, B, C` and points `D ∈ line[K, B, C]` (`D ≠ C`),
`E ∈ line[K, C, A]` (`E ≠ A`), `F ∈ line[K, A, B]` (`F ≠ B`), the cevians `AD`, `BE`, `CF`
either concur at a point `P₀` or have mutually parallel directions if and only if the product of
signed division ratios equals `1`. -/
theorem ceva_concurrent_or_parallel_iff_prod_eq_one {A B C D E F : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hD : D ∈ line[K, B, C]) (hDC : D ≠ C)
    (hE : E ∈ line[K, C, A]) (hEA : E ≠ A)
    (hF : F ∈ line[K, A, B]) (hFB : F ≠ B) :
    ((∃ P₀ : P, P₀ ∈ line[K, A, D] ∧ P₀ ∈ line[K, B, E] ∧ P₀ ∈ line[K, C, F]) ∨
      (line[K, A, D] ∥ line[K, B, E] ∧ line[K, B, E] ∥ line[K, C, F])) ↔
      collinearSignedRatio K B C D * collinearSignedRatio K C A E *
        collinearSignedRatio K A B F = 1 := by
  set d := collinearSignedRatio K B C D; set e := collinearSignedRatio K C A E
  set f := collinearSignedRatio K A B F
  constructor
  · rintro (⟨P₀, hP0⟩ | hpar)
    · obtain ⟨x, y, _, hdx, hey, hfx⟩ :=
        (ceva_line_mem_iff_params K hABC hD hDC hE hEA hF hFB).mp hP0
      have hx0 : x ≠ 0 := fun hx => one_ne_zero (by
        have hy : y = 0 := by rw [← hdx, hx, mul_zero]
        have h' := hey; rw [hx, hy, mul_zero, sub_zero, sub_zero] at h'; exact h'.symm)
      exact mul_right_cancel₀ hx0 (by
        calc (d * e * f) * x = f * (e * (d * x)) := by ring
          _ = f * (e * y) := by rw [hdx]
          _ = f * (1 - x - y) := by rw [hey]
          _ = 1 * x := by rw [hfx, one_mul])
    · obtain ⟨hde, hef⟩ := (ceva_parallel_iff K hABC hD hDC hE hEA hF hFB).mp hpar
      linear_combination d * hef - hde
  · intro hprod
    have hd0 : d ≠ 0 := fun h => by simp [h] at hprod
    have hf0 : f ≠ 0 := fun h => by simp [h] at hprod
    by_cases hnonpar : 1 + f + d * f = 0
    · right; rw [ceva_parallel_iff K hABC hD hDC hE hEA hF hFB]
      have hde : 1 + d + d * e = 0 := (mul_eq_zero.mp
        (by linear_combination hnonpar + hprod : f * (1 + d + d * e) = 0)).resolve_left hf0
      exact ⟨hde, (mul_eq_zero.mp
        (by linear_combination hde + hprod : d * (1 + e + e * f) = 0)).resolve_left hd0⟩
    · left
      let z : K := (1 + f + d * f)⁻¹; let x : K := f * z; let y : K := d * f * z
      refine ⟨(x • (B -ᵥ A) + y • (C -ᵥ A)) +ᵥ A, ?_⟩
      rw [ceva_line_mem_iff_params K hABC hD hDC hE hEA hF hFB]
      have h1xy : 1 - x - y = z := by linear_combination -(mul_inv_cancel₀ hnonpar)
      refine ⟨x, y, by simp, by simp [x, y]; ring, ?_, by rw [h1xy]⟩
      rw [h1xy, show e * y = (d * e * f) * z by simp [y]; ring, hprod, one_mul]

/-- **Ceva's theorem** (bidirectional) over an arbitrary field `K` under the non-parallelism
condition `1 + r_F + r_D * r_F ≠ 0`:
for a non-degenerate triangle `A, B, C` and points `D ∈ line[K, B, C]` (`D ≠ C`),
`E ∈ line[K, C, A]` (`E ≠ A`), `F ∈ line[K, A, B]` (`F ≠ B`), the cevians `AD`, `BE`, `CF`
concur at a point `P₀` if and only if the product of signed division ratios equals `1`. -/
theorem ceva_concurrent_iff_prod_eq_one {A B C D E F : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hD : D ∈ line[K, B, C]) (hDC : D ≠ C)
    (hE : E ∈ line[K, C, A]) (hEA : E ≠ A)
    (hF : F ∈ line[K, A, B]) (hFB : F ≠ B)
    (hnonpar : 1 + collinearSignedRatio K A B F +
      collinearSignedRatio K B C D * collinearSignedRatio K A B F ≠ 0) :
    (∃ P₀ : P, P₀ ∈ line[K, A, D] ∧ P₀ ∈ line[K, B, E] ∧ P₀ ∈ line[K, C, F]) ↔
      collinearSignedRatio K B C D * collinearSignedRatio K C A E *
        collinearSignedRatio K A B F = 1 := by
  have hmain := ceva_concurrent_or_parallel_iff_prod_eq_one K hABC hD hDC hE hEA hF hFB
  refine ⟨fun h => hmain.mp (Or.inl h), fun hprod => (hmain.mpr hprod).elim id fun hpar =>
    False.elim (hnonpar (by
      obtain ⟨hde, _⟩ := (ceva_parallel_iff K hABC hD hDC hE hEA hF hFB).mp hpar
      have hmul : collinearSignedRatio K A B F * (1 + collinearSignedRatio K B C D +
          collinearSignedRatio K B C D * collinearSignedRatio K C A E) = 0 := by rw [hde, mul_zero]
      linear_combination hmul - hprod))⟩

/-- Over any field of characteristic different from `2` (`[NeZero (2 : K)]`), three sideline points
`D ∈ line[K, B, C]` (`D ≠ C`), `E ∈ line[K, C, A]` (`E ≠ A`), `F ∈ line[K, A, B]` (`F ≠ B`)
cannot be simultaneously Menelaus-collinear and Ceva-concurrent. -/
theorem not_collinear_and_concurrent_of_char_ne_two [NeZero (2 : K)] {A B C D E F : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hD : D ∈ line[K, B, C]) (hDC : D ≠ C)
    (hE : E ∈ line[K, C, A]) (hEA : E ≠ A)
    (hF : F ∈ line[K, A, B]) (hFB : F ≠ B) :
    ¬ (Collinear K ({D, E, F} : Set P) ∧
      ∃ P₀ : P, P₀ ∈ line[K, A, D] ∧ P₀ ∈ line[K, B, E] ∧ P₀ ∈ line[K, C, F]) := by
  rintro ⟨hcol, hconc⟩
  have hm := (menelaus_collinear_iff_prod_eq_negOne K hABC hD hDC hE hEA hF hFB).mp hcol
  have hc := (ceva_concurrent_or_parallel_iff_prod_eq_one K hABC
    hD hDC hE hEA hF hFB).mp (Or.inl hconc)
  exact NeZero.ne (2 : K) (by linear_combination hm - hc)

end MenelausCeva

section EuclideanCorollaries

private lemma affineCombination_vsub_three {K V P : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddTorsor V P] {w : Fin 3 → K} (hw : ∑ i : Fin 3, w i = 1) (pts : Fin 3 → P) :
    Finset.univ.affineCombination K pts w -ᵥ pts 0 =
      w 1 • (pts 1 -ᵥ pts 0) + w 2 • (pts 2 -ᵥ pts 0) := by
  rw [Finset.affineCombination_apply, Finset.weightedVSubOfPoint_vadd_eq_of_sum_eq_one
    (k := K) (s := Finset.univ) w pts hw (Classical.choice (inferInstance : Nonempty P)) (pts 0),
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, vsub_self, smul_zero, zero_add]

private lemma mem_cevians_of_bary {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] {A B C P₀ : P} {w0 w1 w2 : K} (hw_sum : w0 + w1 + w2 = 1)
    (hw12 : w1 + w2 ≠ 0) (hw20 : w2 + w0 ≠ 0) (hw01 : w0 + w1 ≠ 0)
    (hP : P₀ -ᵥ A = w1 • (B -ᵥ A) + w2 • (C -ᵥ A)) :
    P₀ ∈ line[K, A, AffineMap.lineMap B C (w2 / (w1 + w2))] ∧
      P₀ ∈ line[K, B, AffineMap.lineMap C A (w0 / (w2 + w0))] ∧
      P₀ ∈ line[K, C, AffineMap.lineMap A B (w1 / (w0 + w1))] := by
  refine ⟨?_, ?_, ?_⟩
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨w1 + w2, vsub_left_cancel (p := A) (by
      have hD : AffineMap.lineMap B C (w2 / (w1 + w2)) -ᵥ A =
          (1 - w2 / (w1 + w2)) • (B -ᵥ A) + (w2 / (w1 + w2)) • (C -ᵥ A) := by
        rw [← vsub_add_vsub_cancel (AffineMap.lineMap B C _) B A, AffineMap.lineMap_vsub_left,
          ← vsub_sub_vsub_cancel_right C B A]; module
      rw [hP, AffineMap.lineMap_vsub_left, hD, smul_add, smul_smul, smul_smul,
        show (w1 + w2) * (1 - w2 / (w1 + w2)) = w1 by field_simp [hw12]; ring,
        mul_div_cancel₀ w2 hw12])⟩
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨w2 + w0, vsub_left_cancel (p := A) (by
      have hE : AffineMap.lineMap C A (w0 / (w2 + w0)) -ᵥ B =
          (1 - w0 / (w2 + w0)) • (C -ᵥ A) - (B -ᵥ A) := by
        rw [← vsub_add_vsub_cancel (AffineMap.lineMap C A _) C B, AffineMap.lineMap_vsub_left,
          ← vsub_sub_vsub_cancel_right C B A, ← neg_vsub_eq_vsub_rev C A]; module
      rw [hP, ← vsub_add_vsub_cancel (AffineMap.lineMap B _ _) B A, AffineMap.lineMap_vsub_left,
        hE, smul_sub, smul_smul,
        show (w2 + w0) * (1 - w0 / (w2 + w0)) = w2 by field_simp [hw20]; ring,
        eq_sub_of_add_eq (show w1 + (w2 + w0) = 1 by rw [← hw_sum]; ring)]; module)⟩
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨w0 + w1, vsub_left_cancel (p := A) (by
      have hF : AffineMap.lineMap A B (w1 / (w0 + w1)) -ᵥ C =
          (w1 / (w0 + w1)) • (B -ᵥ A) - (C -ᵥ A) := by
        rw [← vsub_add_vsub_cancel (AffineMap.lineMap A B _) A C, AffineMap.lineMap_vsub_left,
          ← neg_vsub_eq_vsub_rev C A]; module
      rw [hP, ← vsub_add_vsub_cancel (AffineMap.lineMap C _ _) C A, AffineMap.lineMap_vsub_left,
        hF, smul_sub, smul_smul, mul_div_cancel₀ w1 hw01,
        eq_sub_of_add_eq (show w2 + (w0 + w1) = 1 by rw [← hw_sum]; ring)]; module)⟩

/-- **Concurrency of medians via Ceva's theorem** over any field `K` with `2 ≠ 0` and `3 ≠ 0`:
the midpoints `D, E, F` of sides `BC, CA, AB` have signed division ratios `1`, product `1`, and
the medians `AD`, `BE`, `CF` concur at the triangle centroid `Finset.univ.centroid K ![A, B, C]`. -/
theorem centroid_concurrent_medians_via_ceva {K V P : Type*} [Field K]
    [NeZero (2 : K)] [NeZero (3 : K)] [AddCommGroup V] [Module K V] [AddTorsor V P]
    {A B C : P} (hABC : AffineIndependent K ![A, B, C]) :
    let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
    let D := midpoint K B C; let E := midpoint K C A; let F := midpoint K A B
    let G := Finset.univ.centroid K ![A, B, C]
    collinearSignedRatio K B C D = 1 ∧ collinearSignedRatio K C A E = 1 ∧
      collinearSignedRatio K A B F = 1 ∧
      G ∈ line[K, A, D] ∧ G ∈ line[K, B, E] ∧ G ∈ line[K, C, F] := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  have hBC := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCA := hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hAB := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h2 := NeZero.ne (2 : K); have h3 := NeZero.ne (3 : K)
  have hmid (X Y : P) : midpoint K X Y =
      AffineMap.lineMap X Y ((3 : K)⁻¹ / ((3 : K)⁻¹ + (3 : K)⁻¹)) := by
    rw [show (3 : K)⁻¹ / ((3 : K)⁻¹ + (3 : K)⁻¹) = (⅟(2 : K) : K) by
      rw [invOf_eq_inv, show (3 : K)⁻¹ + (3 : K)⁻¹ = 2 * (3 : K)⁻¹ by ring]; field_simp [h2, h3],
      midpoint]
  have hG_vsub : Finset.univ.centroid K ![A, B, C] -ᵥ A =
      (3 : K)⁻¹ • (B -ᵥ A) + (3 : K)⁻¹ • (C -ᵥ A) := by
    rw [Finset.centroid_def]
    simpa [Finset.centroidWeights_apply] using affineCombination_vsub_three
      (by rw [Fin.sum_univ_three]; simp only [Finset.centroidWeights_apply,
        show ((Finset.univ : Finset (Fin 3)).card : K) = 3 by simp]; field_simp [h3]; ring :
        (∑ i : Fin 3, Finset.univ.centroidWeights K i) = 1) ![A, B, C]
  have hw2 : (3 : K)⁻¹ + (3 : K)⁻¹ ≠ 0 := by
    rw [show (3 : K)⁻¹ + (3 : K)⁻¹ = 2 * (3 : K)⁻¹ by ring]; exact mul_ne_zero h2 (inv_ne_zero h3)
  obtain ⟨hG1, hG2, hG3⟩ := mem_cevians_of_bary
    (by field_simp [h3]; ring : (3 : K)⁻¹ + (3 : K)⁻¹ + (3 : K)⁻¹ = 1) hw2 hw2 hw2 hG_vsub
  rw [← hmid B C] at hG1; rw [← hmid C A] at hG2; rw [← hmid A B] at hG3
  exact ⟨collinearSignedRatio_midpoint K hBC, collinearSignedRatio_midpoint K hCA,
    collinearSignedRatio_midpoint K hAB, hG1, hG2, hG3⟩

private lemma excenter_weight_ratio {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (T : Affine.Triangle ℝ P) {j l : Fin 3}
    (harea : T.height j * dist (T.points (j + 1)) (T.points (j + 2)) =
      T.height l * dist (T.points (l + 1)) (T.points (l + 2)))
    (hdj : 0 < dist (T.points (j + 1)) (T.points (j + 2)))
    (hdl : 0 < dist (T.points (l + 1)) (T.points (l + 2))) :
    T.excenterWeights ∅ j / dist (T.points (j + 1)) (T.points (j + 2)) =
      T.excenterWeights ∅ l / dist (T.points (l + 1)) (T.points (l + 2)) := by
  classical
  simp only [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
    T.excenterWeightsUnnorm_empty_apply]
  field_simp [(T.height_pos j).ne', (T.height_pos l).ne', hdj.ne', hdl.ne']; linarith

private lemma lineMap_bisector_ratio {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {X Y : P} (hXY : X ≠ Y) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    collinearSignedRatio ℝ X Y (AffineMap.lineMap X Y (y / (x + y))) = y / x := by
  rw [← show (y / x) / (1 + y / x) = y / (x + y) by field_simp]
  exact collinearSignedRatio_lineMap ℝ hXY (by positivity)

/-- **Concurrency of internal angle bisectors via Ceva's theorem**:
for a Euclidean triangle `T` with vertices `A = T.points 0`, `B = T.points 1`, `C = T.points 2`
and opposite side lengths `a = dist B C`, `b = dist C A`, `c = dist A B`, the angle-bisector feet
`D = lineMap B C (c / (b + c))`, `E = lineMap C A (a / (c + a))`, `F = lineMap A B (b / (a + b))`
have signed division ratios `c / b`, `a / c`, `b / a`, satisfy `r_D * r_E * r_F = 1`, and the
three cevians `AD`, `BE`, `CF` concur at `T.incenter`, which bisects the vertex angles. -/
theorem incenter_concurrent_angleBisectors_via_ceva {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P) :
    let A := T.points 0; let B := T.points 1; let C := T.points 2
    let a := dist B C; let b := dist C A; let c := dist A B
    let D := AffineMap.lineMap B C (c / (b + c))
    let E := AffineMap.lineMap C A (a / (c + a))
    let F := AffineMap.lineMap A B (b / (a + b))
    collinearSignedRatio ℝ B C D = c / b ∧
      collinearSignedRatio ℝ C A E = a / c ∧
      collinearSignedRatio ℝ A B F = b / a ∧
      collinearSignedRatio ℝ B C D * collinearSignedRatio ℝ C A E *
        collinearSignedRatio ℝ A B F = 1 ∧
      T.incenter ∈ line[ℝ, A, D] ∧ T.incenter ∈ line[ℝ, B, E] ∧
        T.incenter ∈ line[ℝ, C, F] ∧
      (EuclideanGeometry.angle B A T.incenter = EuclideanGeometry.angle T.incenter A C ∧
       EuclideanGeometry.angle C B T.incenter = EuclideanGeometry.angle T.incenter B A ∧
       EuclideanGeometry.angle A C T.incenter = EuclideanGeometry.angle T.incenter C B) := by
  let A := T.points 0; let B := T.points 1; let C := T.points 2
  let a := dist B C; let b := dist C A; let c := dist A B
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    have hfun : T.points = ![A, B, C] := by ext i; fin_cases i <;> rfl
    rw [← hfun]; exact T.independent
  have ha : 0 < a := dist_pos.mpr (hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb : 0 < b := dist_pos.mpr (hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hc : 0 < c := dist_pos.mpr (hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have hd_r := lineMap_bisector_ratio (dist_pos.mp ha) hb hc
  have he_r := lineMap_bisector_ratio (dist_pos.mp hb) hc ha
  have hf_r := lineMap_bisector_ratio (dist_pos.mp hc) ha hb
  have hht0 : T.height 0 = Real.sin (EuclideanGeometry.angle A B C) * c := by
    simpa [A, B, C, c, dist_comm] using
      T.height_eq_sin_mul_dist (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have h_area01 : T.height 0 * a = T.height 1 * b := by
    have hlaw : Real.sin (EuclideanGeometry.angle B C A) * b =
        Real.sin (EuclideanGeometry.angle A B C) * c := by
      simpa [A, B, C, b, c, dist_comm] using EuclideanGeometry.law_sin B C A
    have hht1 : T.height 1 = Real.sin (EuclideanGeometry.angle B C A) * a := by
      simpa [A, B, C, a, dist_comm] using
        T.height_eq_sin_mul_dist (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
    rw [hht0, hht1, ← hlaw]; ring
  have h_area02 : T.height 0 * a = T.height 2 * c := by
    have hlaw : Real.sin (EuclideanGeometry.angle A B C) * a =
        Real.sin (EuclideanGeometry.angle C A B) * b := by
      simpa [A, B, C, a, b, dist_comm] using EuclideanGeometry.law_sin A B C
    have hht2 : T.height 2 = Real.sin (EuclideanGeometry.angle C A B) * b := by
      simpa [A, B, C, b, dist_comm] using
        T.height_eq_sin_mul_dist (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
    rw [hht0, hht2]; linear_combination c * hlaw
  have hw01 : T.excenterWeights ∅ 0 / a = T.excenterWeights ∅ 1 / b :=
    excenter_weight_ratio T (j := 0) (l := 1) h_area01 ha hb
  have hw02 : T.excenterWeights ∅ 0 / a = T.excenterWeights ∅ 2 / c :=
    excenter_weight_ratio T (j := 0) (l := 2) h_area02 ha hc
  have hS0 : a + b + c ≠ 0 := by positivity
  have hw_ratio : T.excenterWeights ∅ = ![a / (a + b + c), b / (a + b + c), c / (a + b + c)] := by
    classical
    have hsum : ∑ i : Fin 3, T.excenterWeights ∅ i = 1 := by
      rw [T.sum_excenterWeights ∅]
      exact ite_eq_left_iff.mpr fun h => False.elim (h T.excenterExists_empty)
    have hratio : T.excenterWeights ∅ 0 / a = (a + b + c)⁻¹ := by
      have h1eq : T.excenterWeights ∅ 1 = b * (T.excenterWeights ∅ 0 / a) := by
        rw [hw01]; field_simp [hb.ne']
      have h2eq : T.excenterWeights ∅ 2 = c * (T.excenterWeights ∅ 0 / a) := by
        rw [hw02]; field_simp [hc.ne']
      have h0eq : T.excenterWeights ∅ 0 = a * (T.excenterWeights ∅ 0 / a) := by field_simp [ha.ne']
      apply mul_left_cancel₀ hS0; rw [mul_inv_cancel₀ hS0, Fin.sum_univ_three] at *; linarith
    ext i; fin_cases i <;> [change T.excenterWeights ∅ 0 = a / (a + b + c);
      change T.excenterWeights ∅ 1 = b / (a + b + c); change T.excenterWeights ∅ 2 =
        c / (a + b + c)]
    · rw [div_eq_mul_inv, ← hratio]; field_simp [ha.ne']
    · rw [div_eq_mul_inv, ← hratio, hw01]; field_simp [hb.ne']
    · rw [div_eq_mul_inv, ← hratio, hw02]; field_simp [hc.ne']
  have hI_eq : T.incenter -ᵥ A =
      (b / (a + b + c)) • (B -ᵥ A) + (c / (a + b + c)) • (C -ᵥ A) := by
    rw [T.incenter_eq_affineCombination, hw_ratio]
    simpa [A, B, C] using affineCombination_vsub_three
      (show (∑ i : Fin 3, ![a / (a + b + c), b / (a + b + c), c / (a + b + c)] i) = 1 by
        rw [Fin.sum_univ_three]; change a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1
        field_simp [hS0]) T.points
  obtain ⟨hI1, hI2, hI3⟩ := mem_cevians_of_bary
    (show a / (a + b + c) + b / (a + b + c) + c / (a + b + c) = 1 by field_simp [hS0])
    (by positivity) (by positivity) (by positivity) hI_eq
  rw [show (c / (a + b + c)) / (b / (a + b + c) + c / (a + b + c)) = c / (b + c) by
    field_simp [(by positivity : b + c ≠ 0)]] at hI1
  rw [show (a / (a + b + c)) / (c / (a + b + c) + a / (a + b + c)) = a / (c + a) by
    field_simp [(by positivity : c + a ≠ 0)]] at hI2
  rw [show (b / (a + b + c)) / (a / (a + b + c) + b / (a + b + c)) = b / (a + b) by
    field_simp [(by positivity : a + b ≠ 0)]] at hI3
  refine ⟨hd_r, he_r, hf_r, by rw [hd_r, he_r, hf_r]; field_simp, hI1, hI2, hI3,
    by simpa [A, B, C] using T.angle_incenter (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide),
    by simpa [A, B, C] using T.angle_incenter (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide),
    by simpa [A, B, C] using T.angle_incenter (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide)⟩

private lemma altitudeFoot_ratio_and_ne {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {X Y Z Hfoot : P} (hH_mem : Hfoot ∈ line[ℝ, Y, Z])
    (hY_ortho : ⟪Y -ᵥ Hfoot, X -ᵥ Hfoot⟫ = 0) (hZ_ortho : ⟪Z -ᵥ Hfoot, X -ᵥ Hfoot⟫ = 0)
    (hY_nonright : ⟪Z -ᵥ Y, X -ᵥ Y⟫ ≠ 0) (hZ_nonright : ⟪Y -ᵥ Z, X -ᵥ Z⟫ ≠ 0) :
    collinearSignedRatio ℝ Y Z Hfoot = ⟪Z -ᵥ Y, X -ᵥ Y⟫ / ⟪Y -ᵥ Z, X -ᵥ Z⟫ := by
  have hHZ : Hfoot ≠ Z := fun h => hZ_nonright (by rwa [h] at hY_ortho)
  rw [collinearSignedRatio_eq_iff ℝ hH_mem hHZ]
  have hYZ_perp : ⟪Y -ᵥ Z, X -ᵥ Hfoot⟫ = 0 := by
    rw [← vsub_sub_vsub_cancel_right Y Z Hfoot, inner_sub_left, hY_ortho, hZ_ortho, sub_zero]
  have hZY : Z -ᵥ Y = -(Y -ᵥ Z) := (neg_vsub_eq_vsub_rev Y Z).symm
  have hnum : ⟪Z -ᵥ Y, X -ᵥ Y⟫ = ⟪Hfoot -ᵥ Y, Z -ᵥ Y⟫ := by
    rw [← vsub_add_vsub_cancel X Hfoot Y, inner_add_right, hZY, inner_neg_left, hYZ_perp, neg_zero,
      zero_add, real_inner_comm, ← hZY]
  have hden : ⟪Y -ᵥ Z, X -ᵥ Z⟫ = ⟪Z -ᵥ Hfoot, Z -ᵥ Y⟫ := by
    rw [← vsub_add_vsub_cancel X Hfoot Z, inner_add_right, hYZ_perp, zero_add, real_inner_comm,
      show Hfoot -ᵥ Z = -(Z -ᵥ Hfoot) from (neg_vsub_eq_vsub_rev Z Hfoot).symm,
      inner_neg_left, hZY, inner_neg_right]
  have hnorm_pos : 0 < ⟪Z -ᵥ Y, Z -ᵥ Y⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr
      fun h => hY_nonright (by rw [h, vsub_self, inner_zero_left])))
  have hH_vsub := vsub_eq_collinearSignedRatio_smul ℝ hH_mem hHZ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Z -ᵥ Hfoot = t • (Z -ᵥ Y) := by
    rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hH_mem with ⟨t, ht⟩
    exact ⟨1 - t, by rw [← ht, AffineMap.right_vsub_lineMap]⟩
  have ht0 : t ≠ 0 :=
    fun h0 => hHZ (by rw [h0, zero_smul, vsub_eq_zero_iff_eq] at ht; exact ht.symm)
  rw [show ⟪Z -ᵥ Y, X -ᵥ Y⟫ / ⟪Y -ᵥ Z, X -ᵥ Z⟫ = collinearSignedRatio ℝ Y Z Hfoot by
    rw [hnum, hden, hH_vsub, inner_smul_left, starRingEnd_apply, star_trivial,
      mul_div_cancel_right₀]
    rw [ht, inner_smul_left, starRingEnd_apply, star_trivial]; exact mul_ne_zero ht0 hnorm_pos.ne',
    ← hH_vsub]

private lemma orthocenter_faceOpposite_eq_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P) (i : Fin 3) :
    affineSpan ℝ (Set.range (T.faceOpposite i).points) =
      line[ℝ, T.points (i + 1), T.points (i + 2)] := by
  rw [Affine.Simplex.range_faceOpposite_points]
  have hs : ({i}ᶜ : Set (Fin 3)) = {i + 1, i + 2} := by
    ext j; fin_cases i <;> fin_cases j <;> decide
  simp [hs]

/-- **Concurrency of altitudes via Ceva's theorem**:
for a non-right Euclidean triangle `T` with vertices `A = T.points 0`, `B = T.points 1`,
`C = T.points 2` (so none of the three vertex inner products `⟪B -ᵥ A, C -ᵥ A⟫`,
`⟪C -ᵥ B, A -ᵥ B⟫`, `⟪A -ᵥ C, B -ᵥ C⟫` vanishes), the altitude feet `D = T.altitudeFoot 0`,
`E = T.altitudeFoot 1`, `F = T.altitudeFoot 2` lie on the opposite sidelines, satisfy
`collinearSignedRatio ℝ B C D = ⟪C -ᵥ B, A -ᵥ B⟫ / ⟪B -ᵥ C, A -ᵥ C⟫` (and cyclically), have
signed-ratio product `1`, and the three altitudes `AD, BE, CF` concur at `T.orthocenter`. -/
theorem orthocenter_concurrent_altitudes_via_ceva {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Triangle ℝ P)
    (hA_nonright : ⟪T.points 1 -ᵥ T.points 0, T.points 2 -ᵥ T.points 0⟫ ≠ 0)
    (hB_nonright : ⟪T.points 2 -ᵥ T.points 1, T.points 0 -ᵥ T.points 1⟫ ≠ 0)
    (hC_nonright : ⟪T.points 0 -ᵥ T.points 2, T.points 1 -ᵥ T.points 2⟫ ≠ 0) :
    let A := T.points 0; let B := T.points 1; let C := T.points 2
    let D := T.altitudeFoot 0; let E := T.altitudeFoot 1; let F := T.altitudeFoot 2
    (D ∈ line[ℝ, B, C] ∧ E ∈ line[ℝ, C, A] ∧ F ∈ line[ℝ, A, B]) ∧
      collinearSignedRatio ℝ B C D = ⟪C -ᵥ B, A -ᵥ B⟫ / ⟪B -ᵥ C, A -ᵥ C⟫ ∧
      collinearSignedRatio ℝ C A E = ⟪A -ᵥ C, B -ᵥ C⟫ / ⟪C -ᵥ A, B -ᵥ A⟫ ∧
      collinearSignedRatio ℝ A B F = ⟪B -ᵥ A, C -ᵥ A⟫ / ⟪A -ᵥ B, C -ᵥ B⟫ ∧
      collinearSignedRatio ℝ B C D * collinearSignedRatio ℝ C A E *
        collinearSignedRatio ℝ A B F = 1 ∧
      T.orthocenter ∈ line[ℝ, A, D] ∧ T.orthocenter ∈ line[ℝ, B, E] ∧
        T.orthocenter ∈ line[ℝ, C, F] := by
  let A := T.points 0; let B := T.points 1; let C := T.points 2
  let D := T.altitudeFoot 0; let E := T.altitudeFoot 1; let F := T.altitudeFoot 2
  have hD : D ∈ line[ℝ, B, C] :=
    orthocenter_faceOpposite_eq_line T 0 ▸ T.altitudeFoot_mem_affineSpan_faceOpposite 0
  have hE : E ∈ line[ℝ, C, A] :=
    orthocenter_faceOpposite_eq_line T 1 ▸ T.altitudeFoot_mem_affineSpan_faceOpposite 1
  have hF : F ∈ line[ℝ, A, B] :=
    orthocenter_faceOpposite_eq_line T 2 ▸ T.altitudeFoot_mem_affineSpan_faceOpposite 2
  have hA_nr' : ⟪C -ᵥ A, B -ᵥ A⟫ ≠ 0 := by rwa [real_inner_comm]
  have hB_nr' : ⟪A -ᵥ B, C -ᵥ B⟫ ≠ 0 := by rwa [real_inner_comm]
  have hC_nr' : ⟪B -ᵥ C, A -ᵥ C⟫ ≠ 0 := by rwa [real_inner_comm]
  have hd := altitudeFoot_ratio_and_ne hD
    (T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 0) (j := 1) (by decide))
    (T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 0) (j := 2) (by decide))
    hB_nonright hC_nr'
  have he := altitudeFoot_ratio_and_ne hE
    (T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 1) (j := 2) (by decide))
    (T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 1) (j := 0) (by decide))
    hC_nonright hA_nr'
  have hf := altitudeFoot_ratio_and_ne hF
    (T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 2) (j := 0) (by decide))
    (T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := 2) (j := 1) (by decide))
    hA_nonright hB_nr'
  have hprod : collinearSignedRatio ℝ B C D * collinearSignedRatio ℝ C A E *
      collinearSignedRatio ℝ A B F = 1 := by
    rw [hd, he, hf]; dsimp only [A, B, C]
    rw [real_inner_comm (T.points 2 -ᵥ T.points 1) (T.points 0 -ᵥ T.points 1),
      real_inner_comm (T.points 0 -ᵥ T.points 2) (T.points 1 -ᵥ T.points 2),
      real_inner_comm (T.points 1 -ᵥ T.points 0) (T.points 2 -ᵥ T.points 0)]
    field_simp [hA_nr', hB_nr', hC_nr']
  have hO (i : Fin 3) : T.orthocenter ∈ line[ℝ, T.points i, T.altitudeFoot i] := by
    rw [AffineSubspace.affineSpan_pair_comm, T.affineSpan_pair_altitudeFoot_eq_altitude i]
    exact T.orthocenter_mem_altitude
  exact ⟨⟨hD, hE, hF⟩, hd, he, hf, hprod, hO 0, hO 1, hO 2⟩

end EuclideanCorollaries
section DesarguesPappus

private lemma linearIndependent_vsub_pair_of_notMem {K V P : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V P] {O X Y : P}
    (hXY : X ≠ Y) (hO : O ∉ line[K, X, Y]) : LinearIndependent K ![X -ᵥ O, Y -ᵥ O] := by
  have haff := affineIndependent_of_ne_of_notMem_of_mem_of_mem
    hXY hO (left_mem_affineSpan_pair K X Y) (right_mem_affineSpan_pair K X Y)
  have hc := ((affineIndependent_iff_linearIndependent_vsub K ![O, X, Y] 0).mp haff).comp
    (fun j : Fin 2 => (⟨j.succ, Fin.succ_ne_zero j⟩ : {x : Fin 3 // x ≠ 0}))
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp_all)
  convert hc using 1; ext j; fin_cases j <;> rfl

private lemma perspective_ratio_eq_of_parallel {K V P : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V P] {O X Y X' Y' : P} {a b : K}
    (hO : O ∉ line[K, X, Y]) (hX' : X' -ᵥ O = a • (X -ᵥ O)) (hY' : Y' -ᵥ O = b • (Y -ᵥ O))
    (hX_ne : X ≠ O) (hpar : line[K, X, Y] ∥ line[K, X', Y']) : a = b := by
  rcases AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mp hpar with ⟨u, hu⟩
  by_cases hXY : X = Y
  · subst hXY; rw [vsub_self, smul_zero, eq_comm, vsub_eq_zero_iff_eq] at hu
    exact sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul, ← hX', ← hY', hu, sub_self])).resolve_right (vsub_ne_zero.mpr hX_ne))
  · have hlin := linearIndependent_vsub_pair_of_notMem hXY hO
    have h0 : Y' -ᵥ X' = (u : K) • (Y -ᵥ X) := by rw [← hu, Units.smul_def]
    rw [← vsub_sub_vsub_cancel_right Y' X' O, ← vsub_sub_vsub_cancel_right Y X O,
      hX', hY', smul_sub] at h0
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hlin ((u : K) - a) (b - (u : K)) (by
      have h1 := sub_eq_zero.mpr h0; rw [sub_smul, sub_smul]
      calc (u : K) • (X -ᵥ O) - a • (X -ᵥ O) + (b • (Y -ᵥ O) - (u : K) • (Y -ᵥ O)) =
            (b • (Y -ᵥ O) - a • (X -ᵥ O)) - ((u : K) • (Y -ᵥ O) - (u : K) • (X -ᵥ O)) := by abel
        _ = 0 := h1)
    exact (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2).symm

/-- **Affine Desargues's theorem (parallel sides imply perspective rays)** over any division ring
`K`: for a non-degenerate triangle `A, B, C` and a second triangle `A', B', C'` with corresponding
sides parallel (`line[K, A, B] ∥ line[K, A', B']`, `line[K, B, C] ∥ line[K, B', C']`,
`line[K, C, A] ∥ line[K, C', A']`), the joins `AA', BB', CC'` either concur at a common point `O`
or are mutually parallel (`line[K, A, A'] ∥ line[K, B, B'] ∧ line[K, B, B'] ∥ line[K, C, C']`). -/
theorem affine_desargues_parallel_sides {K V P : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V P]
    {A B C A' B' C' : P}
    (hABC : AffineIndependent K ![A, B, C])
    (hAB_par : line[K, A, B] ∥ line[K, A', B'])
    (hBC_par : line[K, B, C] ∥ line[K, B', C'])
    (hCA_par : line[K, C, A] ∥ line[K, C', A']) :
    (∃ O : P, O ∈ line[K, A, A'] ∧ O ∈ line[K, B, B'] ∧ O ∈ line[K, C, C']) ∨
      (line[K, A, A'] ∥ line[K, B, B'] ∧ line[K, B, B'] ∥ line[K, C, C']) := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul] at hAB_par hBC_par hCA_par
  obtain ⟨u, hu⟩ := hAB_par; obtain ⟨v, hv⟩ := hBC_par; obtain ⟨w, hw⟩ := hCA_par
  have hv12 : LinearIndependent K ![B -ᵥ A, C -ᵥ B] := by
    rw [LinearIndependent.pair_iff]; intro s t hst
    have hli2 : LinearIndependent K ![B -ᵥ A, C -ᵥ A] := by
      have hc := ((affineIndependent_iff_linearIndependent_vsub K ![A, B, C] 0).mp hABC).comp
        (fun j : Fin 2 => (⟨j.succ, Fin.succ_ne_zero j⟩ : {x : Fin 3 // x ≠ 0}))
        (fun a b h => by fin_cases a <;> fin_cases b <;> simp_all)
      convert hc using 1; ext j; fin_cases j <;> rfl
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.mp hli2 (s - t) t (by
      rw [← vsub_add_vsub_cancel C B A, smul_add, sub_smul, ← hst]; abel)
    rw [h1, sub_zero] at h0; exact ⟨h0, h1⟩
  have hv_par : LinearIndependent K ![B' -ᵥ A', C' -ᵥ B'] := by
    rw [LinearIndependent.pair_iff]; intro s t hst
    obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.mp hv12 (s * (u⁻¹ : Kˣ)) (t * (v⁻¹ : Kˣ)) (by
      rw [← hu, ← hv, Units.smul_def, Units.smul_def, smul_smul, smul_smul, mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hst])
    exact ⟨(mul_eq_zero.mp hs).resolve_right (Units.ne_zero _),
      (mul_eq_zero.mp ht).resolve_right (Units.ne_zero _)⟩
  have hlin_rel : ((u : K) - (w : K)) • (B' -ᵥ A') + ((v : K) - (w : K)) • (C' -ᵥ B') = 0 := by
    have h0 : (B -ᵥ A) + (C -ᵥ B) + (A -ᵥ C) = 0 := by
      rw [add_comm (B -ᵥ A), vsub_add_vsub_cancel, add_comm, vsub_add_vsub_cancel, vsub_self]
    have hA'C' : A' -ᵥ C' = -((B' -ᵥ A') + (C' -ᵥ B')) := by
      rw [add_comm, vsub_add_vsub_cancel, neg_vsub_eq_vsub_rev]
    rw [← hu, ← hv, ← hw, Units.smul_def, Units.smul_def, Units.smul_def, hA'C', smul_neg,
      smul_add] at h0; rw [sub_smul, sub_smul, ← h0]; abel
  have hu_w : (u : K) = (w : K) :=
    sub_eq_zero.mp (LinearIndependent.pair_iff.mp hv_par _ _ hlin_rel).1
  have hCA_eq : C -ᵥ A = (w : K) • (C' -ᵥ A') := by
    rw [← neg_vsub_eq_vsub_rev A C, ← hw, Units.smul_def, ← neg_vsub_eq_vsub_rev A' C', smul_neg]
  have hB'B : B' -ᵥ B = (1 - (w : K)) • (B' -ᵥ A') + (A' -ᵥ A) := by
    rw [← vsub_add_vsub_cancel B' A' B, ← vsub_add_vsub_cancel A' A B, ← neg_vsub_eq_vsub_rev B A,
      ← hu, Units.smul_def, hu_w, sub_smul, one_smul]; abel
  have hC'C : C' -ᵥ C = (1 - (w : K)) • (C' -ᵥ A') + (A' -ᵥ A) := by
    rw [← vsub_add_vsub_cancel C' A' C, ← vsub_add_vsub_cancel A' A C, ← neg_vsub_eq_vsub_rev C A,
      hCA_eq, sub_smul, one_smul]; abel
  by_cases hw1 : (w : K) = 1
  · right; rw [hw1, sub_self, zero_smul, zero_add] at hB'B hC'C
    rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul,
      AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul]
    exact ⟨⟨1, by rw [one_smul, hB'B]⟩, ⟨1, by rw [one_smul, hC'C, hB'B]⟩⟩
  · left; let t : K := -(w : K) * (1 - (w : K))⁻¹
    have htw : t * (1 - (w : K)) = -(w : K) := by
      simp only [t, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hw1)), mul_one]
    refine ⟨AffineMap.lineMap A A' t, AffineMap.lineMap_mem_affineSpan_pair t A A', ?_, ?_⟩
    · exact (vsub_left_cancel (p := A) (by
        rw [AffineMap.lineMap_vsub_left, ← vsub_add_vsub_cancel (AffineMap.lineMap B B' t) B A,
          AffineMap.lineMap_vsub_left, hB'B, smul_add, smul_smul, htw,
          ← hu, Units.smul_def, hu_w, neg_smul]; abel) :
        AffineMap.lineMap A A' t = AffineMap.lineMap B B' t) ▸
        AffineMap.lineMap_mem_affineSpan_pair t B B'
    · exact (vsub_left_cancel (p := A) (by
        rw [AffineMap.lineMap_vsub_left, ← vsub_add_vsub_cancel (AffineMap.lineMap C C' t) C A,
          AffineMap.lineMap_vsub_left, hC'C, smul_add, smul_smul, htw, hCA_eq, neg_smul]; abel) :
        AffineMap.lineMap A A' t = AffineMap.lineMap C C' t) ▸
        AffineMap.lineMap_mem_affineSpan_pair t C C'

/-- **Affine Desargues's theorem (perspective triangles with two parallel side pairs)** over any
division ring `K`: if triangles `A, B, C` and `A', B', C'` are centrally perspective from `O`
(`A' ∈ line[K, O, A]`, `B' ∈ line[K, O, B]`, `C' ∈ line[K, O, C]`) with `A' ≠ O`,
`O ∉ line[K, A, B]`, `O ∉ line[K, B, C]`, and two pairs of corresponding sides are parallel
(`line[K, A, B] ∥ line[K, A', B']` and `line[K, B, C] ∥ line[K, B', C']`), then the third pair of
sides is also parallel (`line[K, C, A] ∥ line[K, C', A']`). -/
theorem affine_desargues_perspective_parallel {K V P : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V P]
    {O A B C A' B' C' : P}
    (hO_AB : O ∉ line[K, A, B]) (hO_BC : O ∉ line[K, B, C])
    (hA'O : A' ∈ line[K, O, A]) (hA'_ne : A' ≠ O)
    (hB'O : B' ∈ line[K, O, B]) (hC'O : C' ∈ line[K, O, C])
    (hAB_par : line[K, A, B] ∥ line[K, A', B'])
    (hBC_par : line[K, B, C] ∥ line[K, B', C']) :
    line[K, C, A] ∥ line[K, C', A'] := by
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hA'O with ⟨a, ha⟩
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hB'O with ⟨b, hb⟩
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hC'O with ⟨c, hc⟩
  have ha0 : a ≠ 0 := fun h => hA'_ne (by rw [← ha, h, AffineMap.lineMap_apply_zero])
  have hA'v : A' -ᵥ O = a • (A -ᵥ O) := by rw [← ha, AffineMap.lineMap_vsub_left]
  have hB'v : B' -ᵥ O = b • (B -ᵥ O) := by rw [← hb, AffineMap.lineMap_vsub_left]
  have hC'v : C' -ᵥ O = c • (C -ᵥ O) := by rw [← hc, AffineMap.lineMap_vsub_left]
  have hab := perspective_ratio_eq_of_parallel hO_AB hA'v hB'v
    (fun h => hO_AB (h ▸ left_mem_affineSpan_pair K A B)) hAB_par
  have hbc := perspective_ratio_eq_of_parallel hO_BC hB'v hC'v
    (fun h => hO_AB (h ▸ right_mem_affineSpan_pair K A B)) hBC_par
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul']
  exact ⟨Units.mk0 a ha0, by rw [Units.smul_def, Units.val_mk0,
    ← vsub_sub_vsub_cancel_right A' C' O,
    ← vsub_sub_vsub_cancel_right A C O, hA'v, hC'v, ← hbc, ← hab, smul_sub]⟩

/-- **Affine Pappus's theorem (parallel configuration)** over any commutative field `K`:
for points `A, B, C` on one line through `O` and `A', B', C'` on another line through `O` with
`LinearIndependent K ![A -ᵥ O, A' -ᵥ O]` and `C ≠ O`, if `line[K, A, B'] ∥ line[K, B, A']` and
`line[K, B, C'] ∥ line[K, C, B']`, then `line[K, A, C'] ∥ line[K, C, A']`. -/
theorem affine_pappus_parallel {K V P : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddTorsor V P]
    {O A B C A' B' C' : P}
    (h_indep : LinearIndependent K ![A -ᵥ O, A' -ᵥ O]) (hc : C ≠ O)
    (hB_line : B ∈ line[K, O, A]) (hC_line : C ∈ line[K, O, A])
    (hB'_line : B' ∈ line[K, O, A']) (hC'_line : C' ∈ line[K, O, A'])
    (h1 : line[K, A, B'] ∥ line[K, B, A'])
    (h2 : line[K, B, C'] ∥ line[K, C, B']) :
    line[K, A, C'] ∥ line[K, C, A'] := by
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hB_line with ⟨b, hb_eq⟩
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hC_line with ⟨c, hc_eq⟩
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hB'_line with ⟨b', hb'_eq⟩
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp hC'_line with ⟨c', hc'_eq⟩
  have hc0 : c ≠ 0 := fun h => hc (by rw [← hc_eq, h, AffineMap.lineMap_apply_zero])
  have hBv : B -ᵥ O = b • (A -ᵥ O) := by rw [← hb_eq, AffineMap.lineMap_vsub_left]
  have hCv : C -ᵥ O = c • (A -ᵥ O) := by rw [← hc_eq, AffineMap.lineMap_vsub_left]
  have hB'v : B' -ᵥ O = b' • (A' -ᵥ O) := by rw [← hb'_eq, AffineMap.lineMap_vsub_left]
  have hC'v : C' -ᵥ O = c' • (A' -ᵥ O) := by rw [← hc'_eq, AffineMap.lineMap_vsub_left]
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'] at h1 h2 ⊢
  obtain ⟨u, hu⟩ := h1; obtain ⟨w, hw⟩ := h2
  obtain ⟨h1a, h1b⟩ := LinearIndependent.pair_iff.mp h_indep ((u : K) - b) (1 - (u : K) * b') (by
    have h0 : A' -ᵥ B = (u : K) • (B' -ᵥ A) := by rw [← hu, Units.smul_def]
    rw [← vsub_sub_vsub_cancel_right A' B O, ← vsub_sub_vsub_cancel_right B' A O,
      hBv, hB'v, smul_sub] at h0; convert sub_eq_zero.mpr h0 using 1; module)
  obtain ⟨h2a, h2b⟩ :=
    LinearIndependent.pair_iff.mp h_indep ((w : K) * b - c) (b' - (w : K) * c') (by
    have h0 : B' -ᵥ C = (w : K) • (C' -ᵥ B) := by rw [← hw, Units.smul_def]
    rw [← vsub_sub_vsub_cancel_right B' C O, ← vsub_sub_vsub_cancel_right C' B O,
      hBv, hCv, hB'v, hC'v, smul_sub] at h0; convert sub_eq_zero.mpr h0 using 1; module)
  have hcc' : c * c' = 1 := by
    calc c * c' = ((w : K) * b) * c' := by rw [(sub_eq_zero.mp h2a).symm]
      _ = b * ((w : K) * c') := by ring
      _ = b * b' := by rw [← sub_eq_zero.mp h2b]
      _ = 1 := by have h1b' := sub_eq_zero.mp h1b; rw [sub_eq_zero.mp h1a] at h1b'; exact h1b'.symm
  exact ⟨Units.mk0 c hc0, by rw [Units.smul_def, Units.val_mk0, ← vsub_sub_vsub_cancel_right A' C O,
    ← vsub_sub_vsub_cancel_right C' A O, hCv, hC'v, smul_sub, smul_smul, hcc', one_smul]⟩

end DesarguesPappus

section ConcreteWitnesses

private lemma affineIndependent_prod2 {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    AffineIndependent K ![(0, 0), (x, 0), (0, y)] := by
  rw [affineIndependent_iff_linearIndependent_vsub K ![(0, 0), (x, 0), (0, y)] 0,
    Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g ⟨1, by decide⟩ • (x, (0 : K)) + g ⟨2, by decide⟩ • ((0 : K), y) = 0 := by
    have hu : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} :=
      by decide
    rw [hu, Finset.sum_pair (by decide)] at hg; simpa using hg
  obtain ⟨j, hj⟩ := i; fin_cases j
  · exact absurd rfl hj
  · exact (mul_eq_zero.mp (by simpa using congrArg Prod.fst hsum)).resolve_right hx
  · exact (mul_eq_zero.mp (by simpa using congrArg Prod.snd hsum)).resolve_right hy

private lemma rat2_line_mem (t : ℚ) {X Y Z : ℚ × ℚ}
    (h1 : (1 - t) * X.1 + t * Y.1 = Z.1) (h2 : (1 - t) * X.2 + t * Y.2 = Z.2) :
    Z ∈ line[ℚ, X, Y] := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, Prod.ext
  (by rw [AffineMap.lineMap_apply]; change t * (Y.1 - X.1) + X.1 = Z.1; linarith)
  (by rw [AffineMap.lineMap_apply]; change t * (Y.2 - X.2) + X.2 = Z.2; linarith)⟩

private lemma rat2_ratio {X Y Z : ℚ × ℚ} (hmem : Z ∈ line[ℚ, X, Y]) (hZY : Z ≠ Y) {r : ℚ}
    (h1 : Z.1 - X.1 = r * (Y.1 - Z.1)) (h2 : Z.2 - X.2 = r * (Y.2 - Z.2)) :
    collinearSignedRatio ℚ X Y Z = r := (collinearSignedRatio_eq_iff ℚ hmem hZY).mpr
  (Prod.ext (by simpa [vsub_eq_sub] using h1) (by simpa [vsub_eq_sub] using h2))

private lemma zmod5_line_mem (t : ZMod 5) {X Y Z : ZMod 5 × ZMod 5}
    (hx : t * (Y.1 - X.1) + X.1 = Z.1) (hy : t * (Y.2 - X.2) + X.2 = Z.2) :
    Z ∈ line[ZMod 5, X, Y] := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, Prod.ext
  (by simpa [AffineMap.lineMap_apply] using hx) (by simpa [AffineMap.lineMap_apply] using hy)⟩

private lemma zmod5_parallel_double {X Y X' Y' : ZMod 5 × ZMod 5}
    (h : (2 : ZMod 5) • (Y -ᵥ X) = Y' -ᵥ X') : line[ZMod 5, X, Y] ∥ line[ZMod 5, X', Y'] := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mpr
    ⟨Units.mk0 (2 : ZMod 5) (by decide), by rwa [Units.smul_def, Units.val_mk0]⟩

/-- Non-degenerate positive and negative witnesses for `collinearSignedRatio`, Ceva concurrency,
and Menelaus collinearity over `ℚ` in `ℚ × ℚ`. -/
theorem exists_rational_ceva_menelaus_witness :
    let A : ℚ × ℚ := (0, 0); let B : ℚ × ℚ := (2, 0); let C : ℚ × ℚ := (0, 2)
    let D : ℚ × ℚ := (1, 1); let E : ℚ × ℚ := (0, 1); let F : ℚ × ℚ := (1, 0)
    let D_neg : ℚ × ℚ := (-1, 3); let E_neg : ℚ × ℚ := (0, 3 / 2)
    AffineIndependent ℚ ![A, B, C] ∧
      collinearSignedRatio ℚ B C D = 1 ∧
      (∃ P₀ : ℚ × ℚ, P₀ ∈ line[ℚ, A, D] ∧ P₀ ∈ line[ℚ, B, E] ∧ P₀ ∈ line[ℚ, C, F]) ∧
      ¬ Collinear ℚ ({D, E, F} : Set (ℚ × ℚ)) ∧
      Collinear ℚ ({D_neg, E_neg, F} : Set (ℚ × ℚ)) ∧
      collinearSignedRatio ℚ B C D_neg * collinearSignedRatio ℚ C A E_neg *
        collinearSignedRatio ℚ A B F = -1 := by
  let A : ℚ × ℚ := (0, 0); let B : ℚ × ℚ := (2, 0); let C : ℚ × ℚ := (0, 2)
  let D : ℚ × ℚ := (1, 1); let E : ℚ × ℚ := (0, 1); let F : ℚ × ℚ := (1, 0)
  let D_neg : ℚ × ℚ := (-1, 3); let E_neg : ℚ × ℚ := (0, 3 / 2)
  have hABC := affineIndependent_prod2 (K := ℚ) (x := 2) (y := 2) (by norm_num) (by norm_num)
  have hD : D ∈ line[ℚ, B, C] := rat2_line_mem (1 / 2) (by norm_num) (by norm_num)
  have hE : E ∈ line[ℚ, C, A] := rat2_line_mem (1 / 2) (by norm_num) (by norm_num)
  have hF : F ∈ line[ℚ, A, B] := rat2_line_mem (1 / 2) (by norm_num) (by norm_num)
  have hrD := rat2_ratio (r := 1) hD (by decide) (by norm_num) (by norm_num)
  have hrE := rat2_ratio (r := 1) hE (by decide) (by norm_num) (by norm_num)
  have hrF := rat2_ratio (r := 1) hF (by decide) (by norm_num) (by norm_num)
  have hconc : ∃ P₀ : ℚ × ℚ, P₀ ∈ line[ℚ, A, D] ∧ P₀ ∈ line[ℚ, B, E] ∧ P₀ ∈ line[ℚ, C, F] :=
    (ceva_concurrent_iff_prod_eq_one ℚ hABC hD (by decide) hE (by decide) hF (by decide)
      (by rw [hrD, hrF]; norm_num)).mpr (by rw [hrD, hrE, hrF]; norm_num)
  have hnot_col : ¬ Collinear ℚ ({D, E, F} : Set (ℚ × ℚ)) := fun hcol =>
    not_collinear_and_concurrent_of_char_ne_two ℚ hABC hD (by decide) hE (by decide)
      hF (by decide) ⟨hcol, hconc⟩
  have hDn : D_neg ∈ line[ℚ, B, C] := rat2_line_mem (3 / 2) (by norm_num) (by norm_num)
  have hEn : E_neg ∈ line[ℚ, C, A] := rat2_line_mem (1 / 4) (by norm_num) (by norm_num)
  have hrDn := rat2_ratio (r := -3) hDn (by decide) (by norm_num) (by norm_num)
  have hEn_A : E_neg ≠ A := fun h => by have hs := congrArg Prod.snd h; norm_num [E_neg, A] at hs
  have hrEn := rat2_ratio (r := 1 / 3) hEn hEn_A (by norm_num) (by norm_num)
  have hrD_neg_prod : collinearSignedRatio ℚ B C D_neg * collinearSignedRatio ℚ C A E_neg *
      collinearSignedRatio ℚ A B F = -1 := by rw [hrDn, hrEn, hrF]; norm_num
  exact ⟨hABC, hrD, hconc, hnot_col, (menelaus_collinear_iff_prod_eq_negOne ℚ hABC hDn (by decide)
    hEn hEn_A hF (by decide)).mpr hrD_neg_prod, hrD_neg_prod⟩

/-- Non-degenerate Euclidean witness in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) for median/centroid,
incenter/angle-bisector, and orthocenter/altitude concurrency via Ceva's theorem. -/
theorem exists_euclidean_ceva_witness :
    let A : EuclideanSpace ℝ (Fin 2) := 0
    let B : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (4 : ℝ)
    let C : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (3 : ℝ)
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      T.points = ![A, B, C] ∧
      collinearSignedRatio ℝ B C (midpoint ℝ B C) = 1 ∧
      T.incenter ∈ line[ℝ, A, AffineMap.lineMap B C (dist A B / (dist C A + dist A B))] := by
  let A : EuclideanSpace ℝ (Fin 2) := 0
  let B : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
  let C : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 3
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0, Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g ⟨1, by decide⟩ • B + g ⟨2, by decide⟩ • C = 0 := by
      have hu : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} :=
        by decide
      rw [hu, Finset.sum_pair (by decide)] at hg; simpa [A] using hg
    have h4 : g ⟨1, by decide⟩ * 4 = 0 := by
      simpa [B, C, EuclideanSpace.single, PiLp.single_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hsum
    have h3 : g ⟨2, by decide⟩ * 3 = 0 := by
      simpa [B, C, EuclideanSpace.single, PiLp.single_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hsum
    obtain ⟨j, hj⟩ := i; fin_cases j
    · exact absurd rfl hj
    · exact (mul_eq_zero.mp h4).resolve_right (by norm_num)
    · exact (mul_eq_zero.mp h3).resolve_right (by norm_num)
  refine ⟨⟨![A, B, C], hABC⟩, rfl, collinearSignedRatio_midpoint ℝ (fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [EuclideanSpace.single] at h0),
    (incenter_concurrent_angleBisectors_via_ceva ⟨![A, B, C], hABC⟩).2.2.2.2.1⟩

/-- Non-degenerate Desargues and Pappus witnesses over the finite field `ZMod 5`. -/
theorem exists_zmod5_desargues_pappus_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (∃ (O A B C A' B' C' : ZMod 5 × ZMod 5),
      O ∉ line[ZMod 5, A, B] ∧ O ∉ line[ZMod 5, B, C] ∧
      line[ZMod 5, A, B] ∥ line[ZMod 5, A', B'] ∧
      line[ZMod 5, B, C] ∥ line[ZMod 5, B', C'] ∧
      line[ZMod 5, C, A] ∥ line[ZMod 5, C', A']) ∧
    (∃ (O A B C A' B' C' : ZMod 5 × ZMod 5),
      LinearIndependent (ZMod 5) ![A -ᵥ O, A' -ᵥ O] ∧
      line[ZMod 5, A, B'] ∥ line[ZMod 5, B, A'] ∧
      line[ZMod 5, B, C'] ∥ line[ZMod 5, C, B'] ∧
      line[ZMod 5, A, C'] ∥ line[ZMod 5, C, A']) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; refine ⟨?_, ?_⟩
  · let O : ZMod 5 × ZMod 5 := (0, 0); let A : ZMod 5 × ZMod 5 := (1, 0)
    let B : ZMod 5 × ZMod 5 := (0, 1); let C : ZMod 5 × ZMod 5 := (1, 1)
    let A' : ZMod 5 × ZMod 5 := (2, 0); let B' : ZMod 5 × ZMod 5 := (0, 2)
    let C' : ZMod 5 × ZMod 5 := (2, 2)
    have hO_AB : O ∉ line[ZMod 5, A, B] := fun h => by
      rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp h with ⟨t, ht⟩
      have h0 : -t + 1 = 0 := by simpa [AffineMap.lineMap_apply, O, A, B] using congrArg Prod.fst ht
      have h1 : t = 0 := by simpa [AffineMap.lineMap_apply, O, A, B] using congrArg Prod.snd ht
      rw [h1, neg_zero, zero_add] at h0; exact absurd h0 (by decide)
    have hO_BC : O ∉ line[ZMod 5, B, C] := fun h => absurd (by
      rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp h with ⟨_, ht⟩
      simpa [AffineMap.lineMap_apply, O, B, C] using congrArg Prod.snd ht : (1 : ZMod 5) =
        0) (by decide)
    have hAB := zmod5_parallel_double (X := A) (Y := B) (X' := A') (Y' := B') (by ext <;> decide)
    have hBC := zmod5_parallel_double (X := B) (Y := C) (X' := B') (Y' := C') (by ext <;> decide)
    exact ⟨O, A, B, C, A', B', C', hO_AB, hO_BC, hAB, hBC, affine_desargues_perspective_parallel
      hO_AB hO_BC (zmod5_line_mem 2 (by decide) (by decide)) (by decide)
      (zmod5_line_mem 2 (by decide) (by decide)) (zmod5_line_mem 2 (by decide) (by decide))
      hAB hBC⟩
  · let O : ZMod 5 × ZMod 5 := (0, 0); let A : ZMod 5 × ZMod 5 := (1, 0)
    let B : ZMod 5 × ZMod 5 := (2, 0); let C : ZMod 5 × ZMod 5 := (4, 0)
    let A' : ZMod 5 × ZMod 5 := (0, 1); let B' : ZMod 5 × ZMod 5 := (0, 3)
    let C' : ZMod 5 × ZMod 5 := (0, 4)
    have hind : LinearIndependent (ZMod 5) ![A -ᵥ O, A' -ᵥ O] := by
      rw [LinearIndependent.pair_iff]; intro s t hst
      exact ⟨by simpa [A, A', O] using congrArg Prod.fst hst,
        by simpa [A, A', O] using congrArg Prod.snd hst⟩
    have h1 := zmod5_parallel_double (X := A) (Y := B') (X' := B) (Y' := A') (by ext <;> decide)
    have h2 := zmod5_parallel_double (X := B) (Y := C') (X' := C) (Y' := B') (by ext <;> decide)
    exact ⟨O, A, B, C, A', B', C', hind, h1, h2, affine_pappus_parallel hind (by decide)
      (zmod5_line_mem 2 (by decide) (by decide)) (zmod5_line_mem 4 (by decide) (by decide))
      (zmod5_line_mem 3 (by decide) (by decide)) (zmod5_line_mem 4 (by decide) (by decide)) h1 h2⟩

end ConcreteWitnesses
end Geometry.AffineHellyTverberg
