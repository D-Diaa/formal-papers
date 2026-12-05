module

public import PaperLib.Geometry.Hyperbolic.HyperbolicPrism.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Six-Simplex Triangulation and Volume Decomposition of Hyperbolic Quadrilateral Prisms

This module constructs the canonical six-tetrahedron decomposition of a compact three-dimensional
hyperbolic quadrilateral prism along the main interior diagonal from vertex `V₀` (the origin in
Beltrami–Klein coordinates) to vertex `V₇`, proves that all six simplices are nondegenerate,
establishes the exact set-theoretic union `prismKleinRegion = ⋃ k : Fin 6, kleinSimplexHull (S k)`
with pairwise Lebesgue-null overlaps, and deduces the exact volume additivity formula
`prismVolume = ∑ k : Fin 6, simplexVolume (prismSimplex h k)`.

## Main declarations

* `prismBasisEquiv`: linear equivalence `(ℝ × ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)` induced by
  the adapted oblique basis `prismBasis`.
* `convex_kleinHalfSpace`, `convex_prismKleinRegion`: Euclidean convexity of Beltrami–Klein
  half-spaces and of `prismKleinRegion`.
* `prismSimplexIndices`, `prismSimplex`: the six hyperbolic tetrahedra `S₀, …, S₅` sharing the
  interior diagonal `(V₀, V₇)`.
* `isNondegenerateSimplex_prismSimplex`: every `prismSimplex h k` (`k : Fin 6`) is nondegenerate.
* `prismKleinRegion_eq_iUnion_kleinSimplexHull`: exact decomposition of `prismKleinRegion` as the
  union of the six Beltrami–Klein simplex hulls.
* `volume_inter_kleinSimplexHull_prismSimplex_eq_zero`: pairwise overlaps of distinct simplex hulls
  lie in proper linear hyperplanes and have Lebesgue (and hyperbolic) measure zero.
* `prismVolume_eq_sum_simplexVolume`, `prismVolume_eq_sum_projSimplexVolume`: exact decomposition
  of `prismVolume` into the sum of six `simplexVolume` / `projSimplexVolume` terms.
* `prismVolume_pos`: every compact hyperbolic quadrilateral prism has strictly positive volume.
* `isCompactHyperbolicPrism_symmetric_family`, `not_isCompactHyperbolicPrism_right_angled_base`:
  explicit positive (strictly positive volume) and negative non-tautology witnesses for
  `IsCompactHyperbolicPrism`.
-/

public section

open Filter MeasureTheory Set Matrix
open scoped BigOperators InnerProductSpace Topology

namespace TauCeti.Hyperboloid

/-! ### 1. Convexity of Beltrami–Klein Half-Spaces and Oblique Coordinate Equivalence -/

/-- Every closed Beltrami–Klein half-space `kleinHalfSpace u` is convex in `E`. -/
theorem convex_kleinHalfSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℝ × E) : Convex ℝ (kleinHalfSpace u) := by
  intro x hx y hy s t hs ht hst
  rw [mem_kleinHalfSpace, lorentzForm_apply] at hx hy ⊢
  dsimp only at hx hy ⊢
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial, one_mul] at hx hy ⊢
  have h1 : s * (@inner ℝ _ _ x u.2 - u.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hx
  have h2 : t * (@inner ℝ _ _ y u.2 - u.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hy
  have h3 : (s + t) * u.1 = u.1 := by rw [hst, one_mul]
  linarith

/-- The Beltrami–Klein polyhedral region `prismKleinRegion` is convex. -/
theorem convex_prismKleinRegion (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) :
    Convex ℝ (prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :=
  (convex_iInter fun i ↦ convex_kleinHalfSpace (prismNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ i)).inter
    (convex_iInter fun k ↦ convex_kleinHalfSpace (prismTruncNormal θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k))

/-- Inverse oblique coordinate map sending `x ∈ EuclideanSpace ℝ (Fin 3)` to `(a, b, w)`. -/
noncomputable def prismBasisInv (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ℝ × ℝ × ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  let b := x 1 * Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1) /
    (Real.sinh ℓ * Real.sqrt (-G.det))
  let a := x 0 - b * (G.cofactor 0 1 / Real.sqrt (G.cofactor 0 0 * G.cofactor 1 1))
  let w := x 2 * Real.cosh ℓ / Real.sinh ℓ
  (a, b, w)

/-- Linear equivalence between oblique `(a, b, w)` coordinates and `EuclideanSpace ℝ (Fin 3)` for a
compact hyperbolic quadrilateral prism. -/
noncomputable def prismBasisEquiv {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    (ℝ × ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p.1 p.2.1 p.2.2
  invFun := prismBasisInv θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  map_add' p q := by
    simp only [prismBasis_def]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PiLp.add_apply, Prod.fst_add, Prod.snd_add,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> ring
  map_smul' r p := by
    simp only [prismBasis_def]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two] <;> ring
  left_inv p := by
    have hsl : Real.sinh ℓ ≠ 0 := h.sinh_pos.ne'
    have hcl : Real.cosh ℓ ≠ 0 := (Real.cosh_pos ℓ).ne'
    have hsd : Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) ≠ 0 :=
      (Real.sqrt_pos.mpr (neg_pos.mpr h.det_neg)).ne'
    have hden : Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg h.c00_neg h.c11_neg)).ne'
    dsimp only [prismBasisInv]; rw [prismBasis_def]
    simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    ext
    · field_simp [hsl, hsd, hden]; ring
    · field_simp [hsl, hsd, hden]
    · field_simp [hsl, hcl]
  right_inv x := by
    have hsl : Real.sinh ℓ ≠ 0 := h.sinh_pos.ne'
    have hcl : Real.cosh ℓ ≠ 0 := (Real.cosh_pos ℓ).ne'
    have hsd : Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) ≠ 0 :=
      (Real.sqrt_pos.mpr (neg_pos.mpr h.det_neg)).ne'
    have hden : Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg h.c00_neg h.c11_neg)).ne'
    dsimp only [prismBasisInv]; rw [prismBasis_def]
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    · field_simp [hsl, hsd, hden]; ring
    · field_simp [hsl, hsd, hden]
    · field_simp [hsl, hcl]

private lemma prism_pos_aux {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    0 < Real.cosh ℓ ∧ 0 < Real.sinh ℓ ∧ 0 < -G.cofactor 0 0 ∧ 0 < -G.cofactor 1 1 ∧
      0 < -G.det ∧ 0 < Real.sqrt (-G.cofactor 0 0) ∧ 0 < Real.sqrt (-G.cofactor 1 1) :=
  ⟨Real.cosh_pos ℓ, h.sinh_pos, neg_pos.mpr h.c00_neg, neg_pos.mpr h.c11_neg,
    neg_pos.mpr h.det_neg, Real.sqrt_pos.mpr (neg_pos.mpr h.c00_neg),
    Real.sqrt_pos.mpr (neg_pos.mpr h.c11_neg)⟩

@[simp] lemma prismBasisEquiv_apply {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (p : ℝ × ℝ × ℝ) :
    prismBasisEquiv h p = prismBasis θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p.1 p.2.1 p.2.2 := by rfl

lemma prismBasisEquiv_prismVertexCoords {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 8) :
    prismBasisEquiv h (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k) =
      prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ k := by rfl

/-! ### 2. The Six-Simplex Cone Triangulation and Nondegeneracy -/

/-- Vertex-index tuples `(i₀, i₁, i₂, i₃) : Fin 4 → Fin 8` of the six canonical tetrahedra
`S₀, …, S₅` sharing the interior diagonal `(V₀, V₇)`. -/
def prismSimplexIndices : Fin 6 → Fin 4 → Fin 8
  | 0 => ![0, 2, 6, 7]
  | 1 => ![0, 2, 3, 7]
  | 2 => ![0, 4, 6, 7]
  | 3 => ![0, 4, 5, 7]
  | 4 => ![0, 1, 3, 7]
  | 5 => ![0, 1, 5, 7]

@[simp] lemma prismSimplexIndices_zero : prismSimplexIndices 0 = ![0, 2, 6, 7] := by rfl

@[simp] lemma prismSimplexIndices_one : prismSimplexIndices 1 = ![0, 2, 3, 7] := by rfl

@[simp] lemma prismSimplexIndices_two : prismSimplexIndices 2 = ![0, 4, 6, 7] := by rfl

@[simp] lemma prismSimplexIndices_three : prismSimplexIndices 3 = ![0, 4, 5, 7] := by rfl

@[simp] lemma prismSimplexIndices_four : prismSimplexIndices 4 = ![0, 1, 3, 7] := by rfl

@[simp] lemma prismSimplexIndices_five : prismSimplexIndices 5 = ![0, 1, 5, 7] := by rfl

@[simp] lemma prismSimplexIndices_apply_zero (k : Fin 6) : prismSimplexIndices k 0 = 0 := by
  fin_cases k <;> rfl

@[simp] lemma prismSimplexIndices_apply_three (k : Fin 6) : prismSimplexIndices k 3 = 7 := by
  fin_cases k <;> rfl

/-- The `k`-th hyperbolic tetrahedron (`k : Fin 6`) of the canonical six-simplex triangulation of a
compact hyperbolic quadrilateral prism. -/
noncomputable def prismSimplex {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 6) :
    Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  fun j ↦ prismVertex h (prismSimplexIndices k j)

lemma prismSimplex_def {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 6) (j : Fin 4) :
    prismSimplex h k j = prismVertex h (prismSimplexIndices k j) := by rfl

@[simp] lemma kleinCoord_prismSimplex {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 6) (j : Fin 4) :
    kleinCoord (prismSimplex h k j) =
      prismKleinVertex θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k j) :=
  kleinCoord_prismVertex h (prismSimplexIndices k j)

/-- Helper: a `3`-simplex with vertex `0` at `(1, 0)` is nondegenerate whenever the three remaining
Klein-ball vertices are linearly independent in `EuclideanSpace ℝ (Fin 3)`. -/
private lemma isNondegenerateSimplex_of_vertex_zero_klein
    {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
    (hv0 : kleinCoord (v 0) = 0)
    (hli : LinearIndependent ℝ (fun j : Fin 3 ↦ kleinCoord (v j.succ))) :
    IsNondegenerateSimplex v := by
  rw [isNondegenerateSimplex_iff, Fintype.linearIndependent_iff]
  intro c hc
  have h2 : ∑ j : Fin 3, (c j.succ * (v j.succ : ℝ × EuclideanSpace ℝ (Fin 3)).1) •
      kleinCoord (v j.succ) = 0 := by
    have hsnd : (∑ i : Fin 4, c i • (v i : ℝ × EuclideanSpace ℝ (Fin 3))).2 = 0 := by
      rw [hc]; rfl
    rw [Prod.snd_sum, Fin.sum_univ_succ] at hsnd
    have hv0_snd : (v 0 : ℝ × EuclideanSpace ℝ (Fin 3)).2 = 0 := by
      have hk := kleinCoord_def (v 0)
      rw [hv0] at hk
      exact (smul_eq_zero.mp hk.symm).resolve_left (inv_ne_zero (time_pos (v 0)).ne')
    simp only [Prod.smul_snd, hv0_snd, smul_zero, zero_add] at hsnd
    rw [← hsnd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kleinCoord_def, smul_smul, mul_assoc, mul_inv_cancel₀ (time_pos (v j.succ)).ne', mul_one]
  have hsucc_zero : ∀ j : Fin 3, c j.succ = 0 := fun j ↦
    (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h2 j)).resolve_right
      (time_pos (v j.succ)).ne'
  have hfst : (∑ i : Fin 4, c i • (v i : ℝ × EuclideanSpace ℝ (Fin 3))).1 = 0 := by
    rw [hc]; rfl
  rw [Prod.fst_sum, Fin.sum_univ_succ] at hfst
  simp only [Prod.smul_fst, smul_eq_mul, hsucc_zero, zero_mul, Finset.sum_const_zero,
    add_zero] at hfst
  intro i
  refine Fin.cases ?_ hsucc_zero i
  exact (mul_eq_zero.mp hfst).resolve_right (time_pos (v 0)).ne'

/-- Helper: three tuples in `ℝ × ℝ × ℝ` with `3 × 3` determinant nonzero are linearly
independent. -/
private lemma linearIndependent_prod3_of_det_ne_zero (p : Fin 3 → ℝ × ℝ × ℝ)
    (hdet : (Matrix.of fun i : Fin 3 ↦ ![((p i).1), ((p i).2.1), ((p i).2.2)]).det ≠ 0) :
    LinearIndependent ℝ p := by
  let e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q ↦ ![q.1, q.2.1, q.2.2]
      invFun := fun f ↦ (f 0, f 1, f 2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  rw [← LinearMap.linearIndependent_iff e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)]
  change LinearIndependent ℝ (Matrix.of fun i : Fin 3 ↦ ![(p i).1, (p i).2.1, (p i).2.2]).row
  rwa [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Every simplex `prismSimplex h k` (`k : Fin 6`) of a compact hyperbolic quadrilateral prism is
nondegenerate. -/
theorem isNondegenerateSimplex_prismSimplex {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 6) :
    IsNondegenerateSimplex (prismSimplex h k) := by
  obtain ⟨hcl, _, hc00, hc11, hdetG, hs0, hs1⟩ := prism_pos_aux h
  have ht0 := h.t0_pos; have ht1 := h.t1_pos; have hb0 := h.b0_pos; have hb1 := h.b1_pos
  have h03 := h.c03_pos; have h02 := h.c02_pos; have h13 := h.c13_pos; have h12 := h.c12_pos
  refine isNondegenerateSimplex_of_vertex_zero_klein ?_ ?_
  · rw [kleinCoord_prismSimplex]
    have hidx : prismSimplexIndices k 0 = 0 := by fin_cases k <;> rfl
    rw [hidx, prismKleinVertex_def, prismVertexCoords_zero, prismBasis_def]
    ext i; fin_cases i <;> simp
  · have hli_coords : LinearIndependent ℝ
        (fun j : Fin 3 ↦ prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k j.succ)) := by
      refine linearIndependent_prod3_of_det_ne_zero _ ?_
      rw [Matrix.det_fin_three]
      fin_cases k <;>
        simp only [prismSimplexIndices, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          prismVertexCoords_one, prismVertexCoords_two, prismVertexCoords_three,
          prismVertexCoords_four, prismVertexCoords_five, prismVertexCoords_six,
          prismVertexCoords_seven]
      · have hpos : 0 < ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) *
            ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 3 *
              Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) /
              (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)) := by positivity
        linarith
      · have hpos : 0 < ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) *
            ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 *
              Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) /
              (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))) := by positivity
        linarith
      · have hpos : 0 < ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) *
            ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 3 *
              Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) /
              (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det)) := by positivity
        linarith
      · have hpos : 0 < ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) /
            Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) *
            ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 *
              Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) /
              (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))) := by positivity
        linarith
      · have hpos : 0 < ((Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) /
            (Real.cosh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1))) *
            ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 2 *
              Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) /
              (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))) := by positivity
        linarith
      · have hpos : 0 < ((Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) /
            (Real.cosh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0))) *
            ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 2 *
              Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) /
              (Real.cosh ℓ * (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det))) := by positivity
        linarith
    have heq : (fun j : Fin 3 ↦ kleinCoord (prismSimplex h k j.succ)) =
        (prismBasisEquiv h).toLinearMap ∘
          (fun j : Fin 3 ↦ prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k j.succ)) := by
      ext j i; rw [kleinCoord_prismSimplex]; rfl
    rw [heq]
    exact hli_coords.map' (prismBasisEquiv h).toLinearMap
      (LinearMap.ker_eq_bot.mpr (prismBasisEquiv h).injective)

/-! ### 3. Exact Polyhedral Union and Pairwise Null Overlaps -/

section UnionAndNullOverlap

variable {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}

/-- Normalized linear functional for face `n₀` in `(a, b, w)` coordinates (equal to `1` on `Π₀`). -/
noncomputable def prismFaceCoord0 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  let t0 := Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆
  let b0 := Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ
  (p.1 * Real.sqrt (-G.cofactor 1 1) + p.2.1 * (G.cofactor 0 1 / Real.sqrt (-G.cofactor 0 0)) +
    p.2.2 * (t0 - b0 / Real.cosh ℓ)) / t0

/-- Normalized linear functional for face `n₁` in `(a, b, w)` coordinates (equal to `1` on `Π₁`). -/
noncomputable def prismFaceCoord1 (θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  let t1 := Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅
  let b1 := Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ
  (p.1 * (G.cofactor 0 1 / Real.sqrt (-G.cofactor 1 1)) + p.2.1 * Real.sqrt (-G.cofactor 0 0) +
    p.2.2 * (t1 - b1 / Real.cosh ℓ)) / t1

private lemma prismFaceCoord0_smul (r : ℝ) (p : ℝ × ℝ × ℝ) :
    prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (r • p) = r * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p := by
  dsimp only [prismFaceCoord0]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma prismFaceCoord1_smul (r : ℝ) (p : ℝ × ℝ × ℝ) :
    prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (r • p) = r * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p := by
  dsimp only [prismFaceCoord1]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma mem_prismKleinRegion_prismBasis_iff (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    (p : ℝ × ℝ × ℝ) :
    prismBasisEquiv h p ∈ prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧
      prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p ≤ 1 ∧
      prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p ≤ 1 := by
  have hsl : 0 < Real.sinh ℓ := h.sinh_pos
  have hcl : 0 < Real.cosh ℓ := Real.cosh_pos ℓ
  have hsmu : 0 < Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
      Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) := by
    rw [← sin_prismMu h]
    exact Real.sin_pos_of_pos_of_lt_pi (prismMu_mem_Ioo h).1 (prismMu_mem_Ioo h).2
  have ht0 := h.t0_pos; have ht1 := h.t1_pos
  have hf4 : ∀ P : Fin 4 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun hp ↦ ⟨hp 0, hp 1, hp 2, hp 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [prismBasisEquiv_apply, mem_prismKleinRegion_iff, hf4, Fin.forall_fin_two]
  rw [lorentzForm_prismBasis_n0 h, lorentzForm_prismBasis_n1 h, lorentzForm_prismBasis_n2,
    lorentzForm_prismBasis_n3, lorentzForm_prismBasis_u0, lorentzForm_prismBasis_u1]
  have hn0 : (p.1 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
      p.2.1 * ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) +
      p.2.2 * ((Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆) -
        (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / Real.cosh ℓ) -
      (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆)) / Real.sinh ℓ ≤ 0 ↔
      prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p ≤ 1 := by
    rw [div_nonpos_iff]; simp only [not_le.mpr hsl, and_false, hsl.le, and_true, false_or]
    rw [prismFaceCoord0, div_le_one ht0]; exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  have hn1 : (p.1 * ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) +
      p.2.1 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) +
      p.2.2 * ((Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅) -
        (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / Real.cosh ℓ) -
      (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅)) / Real.sinh ℓ ≤ 0 ↔
      prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p ≤ 1 := by
    rw [div_nonpos_iff]; simp only [not_le.mpr hsl, and_false, hsl.le, and_true, false_or]
    rw [prismFaceCoord1, div_le_one ht1]; exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  have hn2 : -p.2.2 * (Real.sinh ℓ / Real.cosh ℓ) ≤ 0 ↔ 0 ≤ p.2.2 := by
    have hth : 0 < Real.sinh ℓ / Real.cosh ℓ := div_pos hsl hcl
    exact ⟨fun hle ↦ by nlinarith, fun hge ↦ by nlinarith⟩
  have hn3 : (p.2.2 - 1) * Real.sinh ℓ ≤ 0 ↔ p.2.2 ≤ 1 :=
    ⟨fun hle ↦ by nlinarith, fun hle ↦ by nlinarith⟩
  have hu0 : -p.1 * (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
      Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) ≤ 0 ↔ 0 ≤ p.1 :=
    ⟨fun hle ↦ by nlinarith, fun hge ↦ by nlinarith⟩
  have hu1 : -p.2.1 * (Real.sinh ℓ * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det) /
      Real.sqrt ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) ≤ 0 ↔ 0 ≤ p.2.1 :=
    ⟨fun hle ↦ by nlinarith, fun hge ↦ by nlinarith⟩
  rw [hn0, hn1, hn2, hn3, hu0, hu1]
  tauto

/-- Values of `(prismFaceCoord0, prismFaceCoord1)` on all eight vertex coordinate triples. -/
private lemma prismFaceCoords_vertex (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    let P := prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let L0 := prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let L1 := prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
    let t0 := Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆
    let b0 := Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ
    let t1 := Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅
    let b1 := Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ
    (L0 (P 0) = 0 ∧ L0 (P 1) = 1 - b0 / (Real.cosh ℓ * t0) ∧ L0 (P 2) = 1 ∧ L0 (P 3) = 1 ∧
     L0 (P 4) = 1 - Real.sinh ℓ ^ 2 * G.cofactor 0 3 / (-G.cofactor 0 0 * t0) ∧
     L0 (P 5) = 1 - Real.sinh ℓ ^ 2 * G.cofactor 0 2 / (Real.cosh ℓ * (-G.cofactor 0 0) * t0) ∧
     L0 (P 6) = 1 ∧ L0 (P 7) = 1) ∧
    (L1 (P 0) = 0 ∧ L1 (P 1) = 1 - b1 / (Real.cosh ℓ * t1) ∧
     L1 (P 2) = 1 - Real.sinh ℓ ^ 2 * G.cofactor 1 3 / (-G.cofactor 1 1 * t1) ∧
     L1 (P 3) = 1 - Real.sinh ℓ ^ 2 * G.cofactor 1 2 / (Real.cosh ℓ * (-G.cofactor 1 1) * t1) ∧
     L1 (P 4) = 1 ∧ L1 (P 5) = 1 ∧ L1 (P 6) = 1 ∧ L1 (P 7) = 1) := by
  have hsl : Real.sinh ℓ ≠ 0 := h.sinh_pos.ne'
  have hcl : Real.cosh ℓ ≠ 0 := (Real.cosh_pos ℓ).ne'
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hs0 : Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) ≠ 0 :=
    (Real.sqrt_pos.mpr hc00).ne'
  have hs1 : Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) ≠ 0 :=
    (Real.sqrt_pos.mpr hc11).ne'
  have ht0 : Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆ ≠ 0 := h.t0_pos.ne'
  have ht1 : Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅ ≠ 0 := h.t1_pos.ne'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [prismFaceCoord0, prismFaceCoord1, prismVertexCoords_zero, prismVertexCoords_one,
      prismVertexCoords_two, prismVertexCoords_three, prismVertexCoords_four,
      prismVertexCoords_five, prismVertexCoords_six, prismVertexCoords_seven]
  · ring
  · field_simp [hcl, ht0]; ring
  · field_simp [hcl, hs0, hs1, ht0]; ring
  · field_simp [hcl, hs0, hs1, ht0]; ring
  · rw [eq_sub_iff_add_eq]
    have hmul : ∀ a b c d : ℝ, c ≠ 0 → d ≠ 0 → (a / d + b / (c * d) = 1 ↔ a * c + b = c * d) :=
      fun a b c d hc hd ↦ by field_simp [hc, hd]
    rw [hmul _ _ _ _ hc00.ne' ht0]
    field_simp [hcl, hs0, hc00.ne', h.c00_neg.ne]; rw [Real.sq_sqrt hc00.le]
    linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 * Real.cosh ℓ *
      (prism_linear_comb_c03 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  · rw [eq_sub_iff_add_eq]
    have hmul : ∀ a b k c d : ℝ, k ≠ 0 → c ≠ 0 → d ≠ 0 →
        (a / d + b / (k * c * d) = 1 ↔ a * (k * c) + b = k * c * d) :=
      fun a b k c d hk hc hd ↦ by field_simp [hk, hc, hd]
    rw [hmul _ _ _ _ _ hcl hc00.ne' ht0]
    field_simp [hcl, hs0, hc00.ne', h.c00_neg.ne]; rw [Real.sq_sqrt hc00.le]
    linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 *
      (prism_linear_comb_c02 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  · rw [div_eq_one_iff_eq ht0]
    field_simp [hcl, hs0, hs1, hdet.ne', h.det_neg.ne]; rw [Real.sq_sqrt hc11.le]
    linear_combination -(Real.cosh ℓ *
      (prism_dual_lin_03 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆) hsl))
  · rw [div_eq_one_iff_eq ht0]
    field_simp [hcl, hs0, hs1, hdet.ne', h.det_neg.ne]; rw [Real.sq_sqrt hc11.le]
    linear_combination -(prism_dual_lin_02 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅)
      (θ₆ := θ₆) hsl)
  · ring
  · field_simp [hcl, ht1]; ring
  · rw [eq_sub_iff_add_eq]
    have hmul : ∀ a b c d : ℝ, c ≠ 0 → d ≠ 0 → (a / d + b / (c * d) = 1 ↔ a * c + b = c * d) :=
      fun a b c d hc hd ↦ by field_simp [hc, hd]
    rw [hmul _ _ _ _ hc11.ne' ht1]
    field_simp [hcl, hs1, hc11.ne', h.c11_neg.ne]; rw [Real.sq_sqrt hc11.le]
    linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 * Real.cosh ℓ *
      (prism_linear_comb_c13 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  · rw [eq_sub_iff_add_eq]
    have hmul : ∀ a b k c d : ℝ, k ≠ 0 → c ≠ 0 → d ≠ 0 →
        (a / d + b / (k * c * d) = 1 ↔ a * (k * c) + b = k * c * d) :=
      fun a b k c d hk hc hd ↦ by field_simp [hk, hc, hd]
    rw [hmul _ _ _ _ _ hcl hc11.ne' ht1]
    field_simp [hcl, hs1, hc11.ne', h.c11_neg.ne]; rw [Real.sq_sqrt hc11.le]
    linear_combination (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 *
      (prism_linear_comb_c12 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  · field_simp [hcl, hs0, hs1, ht1]; ring
  · field_simp [hcl, hs0, hs1, ht1]; ring
  · rw [div_eq_one_iff_eq ht1]
    field_simp [hcl, hs0, hs1, hdet.ne', h.det_neg.ne]; rw [Real.sq_sqrt hc00.le]
    linear_combination -(Real.cosh ℓ *
      (prism_dual_lin_13 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅) (θ₆ := θ₆) hsl))
  · rw [div_eq_one_iff_eq ht1]
    field_simp [hcl, hs0, hs1, hdet.ne', h.det_neg.ne]; rw [Real.sq_sqrt hc00.le]
    linear_combination -(prism_dual_lin_12 (θ₁ := θ₁) (θ₂ := θ₂) (θ₃ := θ₃) (θ₅ := θ₅)
      (θ₆ := θ₆) hsl)

/-- Helper: convex combination of four vertices of a simplex belongs to `kleinSimplexHull`. -/
private lemma mem_kleinSimplexHull_of_bary {v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))}
    {c0 c1 c2 c3 : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hsum : c0 + c1 + c2 + c3 = 1) :
    c0 • kleinCoord (v 0) + c1 • kleinCoord (v 1) + c2 • kleinCoord (v 2) +
      c3 • kleinCoord (v 3) ∈ kleinSimplexHull v := by
  let w : Fin 4 → ℝ := ![c0, c1, c2, c3]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> assumption
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
    rw [Fin.sum_univ_four]; exact hsum
  have hmem := (convex_convexHull ℝ (Set.range fun i ↦ kleinCoord (v i))).sum_mem hw0 hw1
    (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)
  rw [Fin.sum_univ_four, ← kleinSimplexHull_def] at hmem
  simpa [w, add_assoc] using hmem

/-- Every simplex hull `kleinSimplexHull (prismSimplex h k)` is contained in `prismKleinRegion`. -/
theorem kleinSimplexHull_prismSimplex_subset {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) (k : Fin 6) :
    kleinSimplexHull (prismSimplex h k) ⊆ prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  rw [kleinSimplexHull_def]
  refine convexHull_min ?_ (convex_prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
  rintro _ ⟨j, rfl⟩
  dsimp only; rw [kleinCoord_prismSimplex]
  exact prismKleinVertex_mem_prismKleinRegion h (prismSimplexIndices k j)

/-- Positivity of `max (max (L₀ p) (L₁ p)) p.2.2` for any nonzero `p` in the positive octant. -/
private lemma max_prismFaceCoords_pos (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ)
    {p : ℝ × ℝ × ℝ} (ha : 0 ≤ p.1) (hb : 0 ≤ p.2.1) (hw : 0 ≤ p.2.2) (hne : p ≠ (0, 0, 0)) :
    0 < max (max (prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p) (prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p))
      p.2.2 := by
  by_cases hw_pos : 0 < p.2.2
  · exact lt_max_of_lt_right hw_pos
  have hw0 : p.2.2 = 0 := le_antisymm (not_lt.mp hw_pos) hw
  have hc00 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0 := neg_pos.mpr h.c00_neg
  have hc11 : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1 := neg_pos.mpr h.c11_neg
  have hdet : 0 < -(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).det := neg_pos.mpr h.det_neg
  have hs0 : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) :=
    Real.sqrt_pos.mpr hc00
  have hs1 : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) :=
    Real.sqrt_pos.mpr hc11
  have ht0 := h.t0_pos; have ht1 := h.t1_pos
  by_contra hnot
  have hle : max (max (prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p) (prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p))
      p.2.2 ≤ 0 := not_lt.mp hnot
  have hmax01 : max (prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)
      (prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p) ≤ 0 := (le_max_left _ _).trans hle
  have h0_le : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p ≤ 0 := (le_max_left _ _).trans hmax01
  have h1_le : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p ≤ 0 := (le_max_right _ _).trans hmax01
  rw [prismFaceCoord0, hw0, zero_mul, add_zero, div_nonpos_iff] at h0_le
  simp only [not_le.mpr ht0, and_false, ht0.le, and_true, false_or] at h0_le
  rw [prismFaceCoord1, hw0, zero_mul, add_zero, div_nonpos_iff] at h1_le
  simp only [not_le.mpr ht1, and_false, ht1.le, and_true, false_or] at h1_le
  have hj01 := prismGramMatrix_jacobi_01 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  have hu0 : p.1 * (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
      Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) +
      p.2.1 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 ≤ 0 := by
    have hm := mul_nonpos_of_nonpos_of_nonneg h0_le hs0.le
    have heq : (p.1 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
        p.2.1 * ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0))) *
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) =
        p.1 * (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) +
        p.2.1 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 := by
      field_simp [hs0.ne']
    linarith
  have hu1 : p.1 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 +
      p.2.1 * (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) ≤ 0 := by
    have hm := mul_nonpos_of_nonpos_of_nonneg h1_le hs1.le
    have heq : (p.1 * ((prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 /
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) +
        p.2.1 * Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0)) *
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) =
        p.1 * (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 +
        p.2.1 * (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) := by
      field_simp [hs1.ne']
    linarith
  have hsum_le : (p.1 + p.2.1) *
      (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
        Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
        (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1) ≤ 0 := by linarith
  have hdiff_pos : 0 < Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
      Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1) +
      (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 := by
    have hsq_lt : (prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 1 ^ 2 <
        (Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 0 0) *
          Real.sqrt (-(prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ).cofactor 1 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc00.le, Real.sq_sqrt hc11.le]
      nlinarith [mul_pos (pow_pos h.sinh_pos 2) hdet]
    have habs := abs_lt_of_sq_lt_sq' hsq_lt (mul_pos hs0 hs1).le
    linarith [habs.1]
  have hab0 : p.1 + p.2.1 ≤ 0 := nonpos_of_mul_nonpos_left hsum_le hdiff_pos
  have hp1 : p.1 = 0 := by linarith
  have hp2 : p.2.1 = 0 := by linarith
  apply hne
  rcases p with ⟨a, b, w⟩
  simp only at hp1 hp2 hw0
  subst hp1 hp2 hw0; rfl

/-- **Exact Six-Simplex Polyhedral Decomposition**: the Beltrami–Klein polyhedral region of any
compact hyperbolic quadrilateral prism is the union of the six canonical simplex hulls. -/
theorem prismKleinRegion_eq_iUnion_kleinSimplexHull
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    prismKleinRegion θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      ⋃ k : Fin 6, kleinSimplexHull (prismSimplex h k) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset (kleinSimplexHull_prismSimplex_subset h))
  let p := (prismBasisEquiv h).symm x
  have hxp : prismBasisEquiv h p = x := (prismBasisEquiv h).apply_symm_apply x
  rw [← hxp] at hx ⊢
  obtain ⟨ha, hb, hw, hw1, hL0, hL1⟩ := (mem_prismKleinRegion_prismBasis_iff h p).mp hx
  by_cases hp0 : p = (0, 0, 0)
  · rw [hp0]
    refine mem_iUnion.mpr ⟨0, ?_⟩
    have hv0 : prismBasisEquiv h (0, 0, 0) = kleinCoord (prismSimplex h 0 0) := by
      rw [kleinCoord_prismSimplex]; rfl
    rw [hv0]; exact kleinCoord_mem_kleinSimplexHull _ 0
  have hM_pos : 0 < max (max (prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)
      (prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)) p.2.2 := max_prismFaceCoords_pos h ha hb hw hp0
  set M := max (max (prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)
    (prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)) p.2.2
  have hM_le : M ≤ 1 := max_le (max_le hL0 hL1) hw1
  let q : ℝ × ℝ × ℝ := M⁻¹ • p
  have hp_eq : p = M • q := by simp [q, smul_smul, hM_pos.ne']
  have hqa : 0 ≤ q.1 := mul_nonneg (inv_nonneg.mpr hM_pos.le) ha
  have hqb : 0 ≤ q.2.1 := mul_nonneg (inv_nonneg.mpr hM_pos.le) hb
  have hqw : 0 ≤ q.2.2 := mul_nonneg (inv_nonneg.mpr hM_pos.le) hw
  have hqw1 : q.2.2 ≤ 1 := by
    change M⁻¹ * p.2.2 ≤ 1
    rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact le_max_right _ _
  have hqL0 : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q ≤ 1 := by
    rw [prismFaceCoord0_smul, inv_mul_le_iff₀ hM_pos, mul_one]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hqL1 : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q ≤ 1 := by
    rw [prismFaceCoord1_smul, inv_mul_le_iff₀ hM_pos, mul_one]
    exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨hcl, hsl, hc00, hc11, hdet, hs0, hs1⟩ := prism_pos_aux h
  have ht0 := h.t0_pos; have ht1 := h.t1_pos; have hb0 := h.b0_pos; have hb1 := h.b1_pos
  have h03 := h.c03_pos; have h02 := h.c02_pos; have h13 := h.c13_pos; have h12 := h.c12_pos
  have hfc := prismFaceCoords_vertex h
  have hcone : ∀ (k : Fin 6) (u1 u2 u3 : ℝ),
      0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u1 + u2 + u3 = 1 →
      q = u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 1) +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 2) +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 3) →
      prismBasisEquiv h p ∈ kleinSimplexHull (prismSimplex h k) := by
    intro k u1 u2 u3 hu1 hu2 hu3 husum hq_eq
    have hv0_idx : prismSimplexIndices k 0 = 0 := by fin_cases k <;> rfl
    have hv0_coord : prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 0) = 0 := by
      rw [hv0_idx]; rfl
    have hp_comb : p = (1 - M) • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 0) +
        (M * u1) • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 1) +
        (M * u2) • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 2) +
        (M * u3) • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k 3) := by
      rw [hv0_coord, smul_zero, zero_add, hp_eq, hq_eq]
      ext <;> simp [smul_eq_mul] <;> ring
    have hmap := congrArg (prismBasisEquiv h) hp_comb
    simp only [map_add, map_smul, prismBasisEquiv_prismVertexCoords,
      ← kleinCoord_prismSimplex h] at hmap
    rw [hmap]
    exact mem_kleinSimplexHull_of_bary (sub_nonneg.mpr hM_le) (mul_nonneg hM_pos.le hu1)
      (mul_nonneg hM_pos.le hu2) (mul_nonneg hM_pos.le hu3)
      (by linear_combination M * husum)
  have hmax_cases : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q = 1 ∨
      prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q = 1 ∨ q.2.2 = 1 := by
    rcases max_choice (max (prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)
      (prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)) p.2.2 with h1 | h2
    · rcases max_choice (prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p)
        (prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p) with h1a | h1b
      · left; rw [prismFaceCoord0_smul]
        have hMeq : M = prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p := h1.trans h1a
        rw [← hMeq]; exact inv_mul_cancel₀ hM_pos.ne'
      · right; left; rw [prismFaceCoord1_smul]
        have hMeq : M = prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p := h1.trans h1b
        rw [← hMeq]; exact inv_mul_cancel₀ hM_pos.ne'
    · right; right; change M⁻¹ * p.2.2 = 1
      have hMeq : M = p.2.2 := h2
      rw [← hMeq]; exact inv_mul_cancel₀ hM_pos.ne'
  set G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  set B0 := G.cofactor 1 3 * Real.sqrt (-G.cofactor 0 0) / (-G.det)
  set B1 := G.cofactor 1 2 * Real.sqrt (-G.cofactor 0 0) / (Real.cosh ℓ * (-G.det))
  set A0 := G.cofactor 0 3 * Real.sqrt (-G.cofactor 1 1) / (-G.det)
  set A1 := G.cofactor 0 2 * Real.sqrt (-G.cofactor 1 1) / (Real.cosh ℓ * (-G.det))
  have hB0_def : G.cofactor 1 3 * Real.sqrt (-G.cofactor 0 0) / (-G.det) = B0 := rfl
  have hB1_def : G.cofactor 1 2 * Real.sqrt (-G.cofactor 0 0) / (Real.cosh ℓ * (-G.det)) = B1 := rfl
  have hA0_def : G.cofactor 0 3 * Real.sqrt (-G.cofactor 1 1) / (-G.det) = A0 := rfl
  have hA1_def : G.cofactor 0 2 * Real.sqrt (-G.cofactor 1 1) / (Real.cosh ℓ * (-G.det)) = A1 := rfl
  have hB0_pos : 0 < B0 := by positivity
  have hB1_pos : 0 < B1 := by positivity
  have hA0_pos : 0 < A0 := by positivity
  have hA1_pos : 0 < A1 := by positivity
  rcases hmax_cases with hq0_eq | hq1_eq | hqw_eq
  · -- Case 1: `q` lies on face `n0` (`L0 q = 1`).
    by_cases hsplit : B1 * q.2.2 ≤ q.2.1
    · let u3 := q.2.2
      let u2 := (q.2.1 - B1 * q.2.2) / B0
      let u1 := 1 - u2 - u3
      have hq_comb : q = u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 := by
        set r := u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7
        have hr2 : r.2.1 = q.2.1 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_two, prismVertexCoords_six, prismVertexCoords_seven,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, hB0_def, hB1_def]
          field_simp [hB0_pos.ne']; ring
        have hr3 : r.2.2 = q.2.2 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_two, prismVertexCoords_six, prismVertexCoords_seven,
            Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hrL0 : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r = 1 := by
          have hlin : ∀ v1 v2 v3 : ℝ × ℝ × ℝ,
              prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (u1 • v1 + u2 • v2 + u3 • v3) =
                u1 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v1 +
                u2 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v2 +
                u3 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v3 := fun _ _ _ ↦ by
            dsimp only [prismFaceCoord0]
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin, hfc.1.2.2.1, hfc.1.2.2.2.2.2.2.1, hfc.1.2.2.2.2.2.2.2]
          dsimp only [u1]; ring
        have hdiff0 : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r := hq0_eq.trans hrL0.symm
        dsimp only [prismFaceCoord0] at hdiff0
        rw [hr2, hr3, div_eq_div_iff ht0.ne' ht0.ne'] at hdiff0
        have hnum := mul_right_cancel₀ ht0.ne' hdiff0
        have hq1_eq : q.1 = r.1 := mul_right_cancel₀ hs1.ne' (by linarith)
        exact Prod.ext hq1_eq (Prod.ext hr2.symm hr3.symm)
      have hu1_nonneg : 0 ≤ u1 := by
        have hL1_q : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            u1 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2) +
            u2 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6) +
            u3 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7) := by
          rw [hq_comb]; dsimp only [prismFaceCoord1]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2] at hL1_q
        have hgap : 0 < Real.sinh ℓ ^ 2 * G.cofactor 1 3 / (-G.cofactor 1 1 *
            (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅)) := by positivity
        have hprod : 0 ≤ u1 * (Real.sinh ℓ ^ 2 * G.cofactor 1 3 / (-G.cofactor 1 1 *
            (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅))) := by
          have : u1 + u2 + u3 = 1 := by dsimp only [u1]; ring
          linarith [hqL1, hL1_q]
        exact nonneg_of_mul_nonneg_left hprod hgap
      exact mem_iUnion.mpr ⟨0, hcone 0 u1 u2 u3 hu1_nonneg
        (div_nonneg (sub_nonneg.mpr hsplit) hB0_pos.le) hqw (by dsimp only [u1]; ring) hq_comb⟩
    · have hsplit' : q.2.1 < B1 * q.2.2 := not_le.mp hsplit
      let u3 := q.2.1 / B1
      let u2 := q.2.2 - u3
      let u1 := 1 - q.2.2
      have hq_comb : q = u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 := by
        set r := u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7
        have hr2 : r.2.1 = q.2.1 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_two, prismVertexCoords_three, prismVertexCoords_seven,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, hB1_def]
          field_simp [hB1_pos.ne']; ring
        have hr3 : r.2.2 = q.2.2 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_two, prismVertexCoords_three, prismVertexCoords_seven,
            Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hrL0 : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r = 1 := by
          have hlin : ∀ v1 v2 v3 : ℝ × ℝ × ℝ,
              prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (u1 • v1 + u2 • v2 + u3 • v3) =
                u1 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v1 +
                u2 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v2 +
                u3 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v3 := fun _ _ _ ↦ by
            dsimp only [prismFaceCoord0]
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin, hfc.1.2.2.1, hfc.1.2.2.2.1, hfc.1.2.2.2.2.2.2.2]
          dsimp only [u1, u2]; ring
        have hdiff0 : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r := hq0_eq.trans hrL0.symm
        dsimp only [prismFaceCoord0] at hdiff0
        rw [hr2, hr3, div_eq_div_iff ht0.ne' ht0.ne'] at hdiff0
        have hnum := mul_right_cancel₀ ht0.ne' hdiff0
        have hq1_eq : q.1 = r.1 := mul_right_cancel₀ hs1.ne' (by linarith)
        exact Prod.ext hq1_eq (Prod.ext hr2.symm hr3.symm)
      have hu2_nonneg : 0 ≤ u2 := by
        dsimp only [u2, u3]; rw [sub_nonneg, div_le_iff₀ hB1_pos]; linarith
      exact mem_iUnion.mpr ⟨1, hcone 1 u1 u2 u3 (sub_nonneg.mpr hqw1) hu2_nonneg
        (div_nonneg hqb hB1_pos.le) (by dsimp only [u1, u2]; ring) hq_comb⟩
  · -- Case 2: `q` lies on face `n1` (`L1 q = 1`).
    by_cases hsplit : A1 * q.2.2 ≤ q.1
    · let u3 := q.2.2
      let u2 := (q.1 - A1 * q.2.2) / A0
      let u1 := 1 - u2 - u3
      have hq_comb : q = u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 4 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 := by
        set r := u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 4 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7
        have hr1 : r.1 = q.1 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_four, prismVertexCoords_six, prismVertexCoords_seven,
            Prod.fst_add, Prod.smul_fst, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, hA0_def, hA1_def]
          field_simp [hA0_pos.ne']; ring
        have hr3 : r.2.2 = q.2.2 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_four, prismVertexCoords_six, prismVertexCoords_seven,
            Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hrL1 : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r = 1 := by
          have hlin : ∀ v1 v2 v3 : ℝ × ℝ × ℝ,
              prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (u1 • v1 + u2 • v2 + u3 • v3) =
                u1 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v1 +
                u2 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v2 +
                u3 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v3 := fun _ _ _ ↦ by
            dsimp only [prismFaceCoord1]
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin, hfc.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2]
          dsimp only [u1]; ring
        have hdiff1 : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r := hq1_eq.trans hrL1.symm
        dsimp only [prismFaceCoord1] at hdiff1
        rw [hr1, hr3, div_eq_div_iff ht1.ne' ht1.ne'] at hdiff1
        have hnum := mul_right_cancel₀ ht1.ne' hdiff1
        have hq2_eq : q.2.1 = r.2.1 := mul_right_cancel₀ hs0.ne' (by linarith)
        exact Prod.ext hr1.symm (Prod.ext hq2_eq hr3.symm)
      have hu1_nonneg : 0 ≤ u1 := by
        have hL0_q : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            u1 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 4) +
            u2 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 6) +
            u3 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7) := by
          rw [hq_comb]; dsimp only [prismFaceCoord0]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hfc.1.2.2.2.2.1, hfc.1.2.2.2.2.2.2.1, hfc.1.2.2.2.2.2.2.2] at hL0_q
        have hgap : 0 < Real.sinh ℓ ^ 2 * G.cofactor 0 3 / (-G.cofactor 0 0 *
            (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆)) := by positivity
        have hprod : 0 ≤ u1 * (Real.sinh ℓ ^ 2 * G.cofactor 0 3 / (-G.cofactor 0 0 *
            (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆))) := by
          have : u1 + u2 + u3 = 1 := by dsimp only [u1]; ring
          linarith [hqL0, hL0_q]
        exact nonneg_of_mul_nonneg_left hprod hgap
      exact mem_iUnion.mpr ⟨2, hcone 2 u1 u2 u3 hu1_nonneg
        (div_nonneg (sub_nonneg.mpr hsplit) hA0_pos.le) hqw (by dsimp only [u1]; ring) hq_comb⟩
    · have hsplit' : q.1 < A1 * q.2.2 := not_le.mp hsplit
      let u3 := q.1 / A1
      let u2 := q.2.2 - u3
      let u1 := 1 - q.2.2
      have hq_comb : q = u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 4 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 5 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 := by
        set r := u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 4 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 5 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7
        have hr1 : r.1 = q.1 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_four, prismVertexCoords_five, prismVertexCoords_seven,
            Prod.fst_add, Prod.smul_fst, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, hA1_def]
          field_simp [hA1_pos.ne']; ring
        have hr3 : r.2.2 = q.2.2 := by
          dsimp only [r, u1, u2, u3]
          simp only [prismVertexCoords_four, prismVertexCoords_five, prismVertexCoords_seven,
            Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hrL1 : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r = 1 := by
          have hlin : ∀ v1 v2 v3 : ℝ × ℝ × ℝ,
              prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (u1 • v1 + u2 • v2 + u3 • v3) =
                u1 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v1 +
                u2 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v2 +
                u3 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ v3 := fun _ _ _ ↦ by
            dsimp only [prismFaceCoord1]
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hlin, hfc.2.2.2.2.2.1, hfc.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2]
          dsimp only [u1, u2]; ring
        have hdiff1 : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ r := hq1_eq.trans hrL1.symm
        dsimp only [prismFaceCoord1] at hdiff1
        rw [hr1, hr3, div_eq_div_iff ht1.ne' ht1.ne'] at hdiff1
        have hnum := mul_right_cancel₀ ht1.ne' hdiff1
        have hq2_eq : q.2.1 = r.2.1 := mul_right_cancel₀ hs0.ne' (by linarith)
        exact Prod.ext hr1.symm (Prod.ext hq2_eq hr3.symm)
      have hu2_nonneg : 0 ≤ u2 := by
        dsimp only [u2, u3]; rw [sub_nonneg, div_le_iff₀ hA1_pos]; linarith
      exact mem_iUnion.mpr ⟨3, hcone 3 u1 u2 u3 (sub_nonneg.mpr hqw1) hu2_nonneg
        (div_nonneg hqa hA1_pos.le) (by dsimp only [u1, u2]; ring) hq_comb⟩
  · -- Case 3: `q` lies on face `n3` (`q.2.2 = 1`).
    by_cases hsplit : A1 * q.2.1 ≤ B1 * q.1
    · set a3 := (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / (Real.cosh ℓ *
        Real.sqrt (-G.cofactor 1 1))
      have ha3_def : (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) / (Real.cosh ℓ *
        Real.sqrt (-G.cofactor 1 1)) = a3 := rfl
      have ha3_pos : 0 < a3 := by positivity
      let u3 := q.2.1 / B1
      let u2 := (q.1 - A1 * u3) / a3
      let u1 := 1 - u2 - u3
      have hq_comb : q = u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 := by
        ext
        · dsimp only [u1, u2, u3]
          simp only [prismVertexCoords_one, prismVertexCoords_three, prismVertexCoords_seven,
            Prod.fst_add, Prod.smul_fst, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, ha3_def, hA1_def, hB1_def]
          field_simp [ha3_pos.ne', hB1_pos.ne']; ring
        · dsimp only [u1, u2, u3]
          simp only [prismVertexCoords_one, prismVertexCoords_three, prismVertexCoords_seven,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, hB1_def]
          field_simp [hB1_pos.ne']; ring
        · dsimp only [u1]
          simp only [prismVertexCoords_one, prismVertexCoords_three, prismVertexCoords_seven,
            Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linarith [hqw_eq]
      have hu2_nonneg : 0 ≤ u2 := by
        dsimp only [u2, u3]
        refine div_nonneg (sub_nonneg.mpr ?_) ha3_pos.le
        rw [mul_div_assoc', div_le_iff₀ hB1_pos]; linarith
      have hu1_nonneg : 0 ≤ u1 := by
        have hL0_q : prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            u1 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) +
            u2 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 3) +
            u3 * prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7) := by
          rw [hq_comb]; dsimp only [prismFaceCoord0]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hfc.1.2.1, hfc.1.2.2.2.1, hfc.1.2.2.2.2.2.2.2] at hL0_q
        have hgap : 0 < (Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) /
            (Real.cosh ℓ * (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆)) := by positivity
        have hprod : 0 ≤ u1 * ((Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) /
            (Real.cosh ℓ * (Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆))) := by
          have : u1 + u2 + u3 = 1 := by dsimp only [u1]; ring
          linarith [hqL0, hL0_q]
        exact nonneg_of_mul_nonneg_left hprod hgap
      exact mem_iUnion.mpr ⟨4, hcone 4 u1 u2 u3 hu1_nonneg hu2_nonneg
        (div_nonneg hqb hB1_pos.le) (by dsimp only [u1]; ring) hq_comb⟩
    · have hsplit' : B1 * q.1 < A1 * q.2.1 := not_le.mp hsplit
      set b5 := (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / (Real.cosh ℓ *
        Real.sqrt (-G.cofactor 0 0))
      have hb5_def : (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) / (Real.cosh ℓ *
        Real.sqrt (-G.cofactor 0 0)) = b5 := rfl
      have hb5_pos : 0 < b5 := by positivity
      let u3 := q.1 / A1
      let u2 := (q.2.1 - B1 * u3) / b5
      let u1 := 1 - u2 - u3
      have hq_comb : q = u1 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1 +
          u2 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 5 +
          u3 • prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7 := by
        ext
        · dsimp only [u1, u2, u3]
          simp only [prismVertexCoords_one, prismVertexCoords_five, prismVertexCoords_seven,
            Prod.fst_add, Prod.smul_fst, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, hA1_def]
          field_simp [hA1_pos.ne']; ring
        · dsimp only [u1, u2, u3]
          simp only [prismVertexCoords_one, prismVertexCoords_five, prismVertexCoords_seven,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl, hb5_def, hA1_def, hB1_def]
          field_simp [hb5_pos.ne', hA1_pos.ne']; ring
        · dsimp only [u1]
          simp only [prismVertexCoords_one, prismVertexCoords_five, prismVertexCoords_seven,
            Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linarith [hqw_eq]
      have hu2_nonneg : 0 ≤ u2 := by
        dsimp only [u2, u3]
        refine div_nonneg (sub_nonneg.mpr ?_) hb5_pos.le
        rw [mul_div_assoc', div_le_iff₀ hA1_pos]; linarith
      have hu1_nonneg : 0 ≤ u1 := by
        have hL1_q : prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ q =
            u1 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) +
            u2 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 5) +
            u3 * prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 7) := by
          rw [hq_comb]; dsimp only [prismFaceCoord1]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2] at hL1_q
        have hgap : 0 < (Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) /
            (Real.cosh ℓ * (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅)) := by positivity
        have hprod : 0 ≤ u1 * ((Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) /
            (Real.cosh ℓ * (Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅))) := by
          have : u1 + u2 + u3 = 1 := by dsimp only [u1]; ring
          linarith [hqL1, hL1_q]
        exact nonneg_of_mul_nonneg_left hprod hgap
      exact mem_iUnion.mpr ⟨5, hcone 5 u1 u2 u3 hu1_nonneg hu2_nonneg
        (div_nonneg hqa hA1_pos.le) (by dsimp only [u1]; ring) hq_comb⟩

/-- Helper: if a nonzero linear map `f : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ` separates the vertex coordinate
triples of `S i` (`f ≤ 0`) and `S j` (`0 ≤ f`), then the overlap of their hulls has measure zero. -/
private lemma volume_inter_eq_zero_of_separating_linear
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) {i j : Fin 6}
    (f : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) (p₀ : ℝ × ℝ × ℝ) (hp₀ : f p₀ ≠ 0)
    (hi : ∀ m : Fin 4, f (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices i m)) ≤ 0)
    (hj : ∀ m : Fin 4, 0 ≤ f (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices j m))) :
    volume (kleinSimplexHull (prismSimplex h i) ∩ kleinSimplexHull (prismSimplex h j)) = 0 := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := f.comp (prismBasisEquiv h).symm.toLinearMap
  have hker_ne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have hmem : prismBasisEquiv h p₀ ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at hmem
    exact hp₀ hmem
  have hsub_i : kleinSimplexHull (prismSimplex h i) ⊆ L ⁻¹' Iic 0 := by
    rw [kleinSimplexHull_def]
    refine convexHull_min ?_ ((convex_Iic 0).linear_preimage L)
    rintro _ ⟨m, rfl⟩
    dsimp only; rw [kleinCoord_prismSimplex, ← prismBasisEquiv_prismVertexCoords h]
    simp only [Set.mem_preimage, Set.mem_Iic, L, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hi m
  have hsub_j : kleinSimplexHull (prismSimplex h j) ⊆ L ⁻¹' Ici 0 := by
    rw [kleinSimplexHull_def]
    refine convexHull_min ?_ ((convex_Ici 0).linear_preimage L)
    rintro _ ⟨m, rfl⟩
    dsimp only; rw [kleinCoord_prismSimplex, ← prismBasisEquiv_prismVertexCoords h]
    simp only [Set.mem_preimage, Set.mem_Ici, L, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hj m
  have hsub_ker : kleinSimplexHull (prismSimplex h i) ∩ kleinSimplexHull (prismSimplex h j) ⊆
      (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 3))) := fun x ⟨hxi, hxj⟩ ↦
    LinearMap.mem_ker.mpr (le_antisymm (hsub_i hxi) (hsub_j hxj))
  exact measure_mono_null hsub_ker (Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne)

/-- Helper constructing a linear map `(ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ` from coefficients `(α, β, γ)`. -/
private def linForm3 (α β γ : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := α * p.1 + β * p.2.1 + γ * p.2.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

/-- Distinct canonical simplex hulls intersect in a set of Lebesgue measure zero. -/
theorem volume_inter_kleinSimplexHull_prismSimplex_eq_zero
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) {i j : Fin 6} (hij : i ≠ j) :
    volume (kleinSimplexHull (prismSimplex h i) ∩ kleinSimplexHull (prismSimplex h j)) = 0 := by
  wlog hlt : i < j generalizing i j
  · rw [Set.inter_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨hcl, hsl, hc00, hc11, hdet, hs0, hs1⟩ := prism_pos_aux h
  have ht0 := h.t0_pos; have ht1 := h.t1_pos; have hb0 := h.b0_pos; have hb1 := h.b1_pos
  have h03 := h.c03_pos; have h02 := h.c02_pos; have h13 := h.c13_pos; have h12 := h.c12_pos
  have hfc := prismFaceCoords_vertex h
  set G := prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ
  set t0 := Real.cos θ₂ * Real.cosh ℓ + Real.cos θ₆
  set b0 := Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ
  set t1 := Real.cos θ₃ * Real.cosh ℓ + Real.cos θ₅
  set b1 := Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ
  set B1 := G.cofactor 1 2 * Real.sqrt (-G.cofactor 0 0) / (Real.cosh ℓ * (-G.det))
  set A1 := G.cofactor 0 2 * Real.sqrt (-G.cofactor 1 1) / (Real.cosh ℓ * (-G.det))
  have hB1_pos : 0 < B1 := by positivity
  have hA1_pos : 0 < A1 := by positivity
  let f01 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := linForm3
    ((G.cofactor 0 1 / Real.sqrt (-G.cofactor 1 1)) / t1 - Real.sqrt (-G.cofactor 1 1) / t0)
    (Real.sqrt (-G.cofactor 0 0) / t1 - (G.cofactor 0 1 / Real.sqrt (-G.cofactor 0 0)) / t0)
    ((t1 - b1 / Real.cosh ℓ) / t1 - (t0 - b0 / Real.cosh ℓ) / t0)
  have hf01_eq : ∀ p, f01 p = prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p -
      prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p := fun p ↦ by
    simp only [f01, linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismFaceCoord0, prismFaceCoord1,
      G, t0, b0, t1, b1]; ring
  let f03 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := linForm3
    (-(Real.sqrt (-G.cofactor 1 1) / t0))
    (-((G.cofactor 0 1 / Real.sqrt (-G.cofactor 0 0)) / t0))
    (1 - (t0 - b0 / Real.cosh ℓ) / t0)
  have hf03_eq : ∀ p, f03 p = p.2.2 - prismFaceCoord0 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p := fun p ↦ by
    simp only [f03, linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismFaceCoord0, G, t0, b0]; ring
  let f13 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := linForm3
    (-((G.cofactor 0 1 / Real.sqrt (-G.cofactor 1 1)) / t1))
    (-(Real.sqrt (-G.cofactor 0 0) / t1))
    (1 - (t1 - b1 / Real.cosh ℓ) / t1)
  have hf13_eq : ∀ p, f13 p = p.2.2 - prismFaceCoord1 θ₁ θ₂ θ₃ θ₅ θ₆ ℓ p := fun p ↦ by
    simp only [f13, linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismFaceCoord1, G, t1, b1]; ring
  have hf01_ne : f01 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 2) ≠ 0 := by
    rw [hf01_eq, hfc.2.2.2.1, hfc.1.2.2.1]
    have : 0 < Real.sinh ℓ ^ 2 * G.cofactor 1 3 / (-G.cofactor 1 1 * t1) := by positivity
    linarith
  have hf03_ne : f03 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) ≠ 0 := by
    rw [hf03_eq, hfc.1.2.1, prismVertexCoords_one]
    have : 0 < b0 / (Real.cosh ℓ * t0) := by positivity
    linarith
  have hf13_ne : f13 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ 1) ≠ 0 := by
    rw [hf13_eq, hfc.2.2.1, prismVertexCoords_one]
    have : 0 < b1 / (Real.cosh ℓ * t1) := by positivity
    linarith
  have hp13 : 0 < Real.sinh ℓ ^ 2 * G.cofactor 1 3 / (-G.cofactor 1 1 * t1) := by positivity
  have hp12 : 0 < Real.sinh ℓ ^ 2 * G.cofactor 1 2 /
      (Real.cosh ℓ * (-G.cofactor 1 1) * t1) := by positivity
  have hp03 : 0 < Real.sinh ℓ ^ 2 * G.cofactor 0 3 / (-G.cofactor 0 0 * t0) := by positivity
  have hp02 : 0 < Real.sinh ℓ ^ 2 * G.cofactor 0 2 /
      (Real.cosh ℓ * (-G.cofactor 0 0) * t0) := by positivity
  have hpb0 : 0 < b0 / (Real.cosh ℓ * t0) := by positivity
  have hpb1 : 0 < b1 / (Real.cosh ℓ * t1) := by positivity
  have hf01_le : ∀ k : Fin 6, (k = 0 ∨ k = 1) → ∀ m : Fin 4,
      f01 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k m)) ≤ 0 := by
    rintro k (rfl | rfl) m <;> fin_cases m <;>
      (simp only [prismSimplexIndices, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons];
       rw [hf01_eq]) <;>
      linarith [hfc.1.1, hfc.1.2.2.1, hfc.1.2.2.2.1, hfc.1.2.2.2.2.2.2.1, hfc.1.2.2.2.2.2.2.2,
        hfc.2.1, hfc.2.2.2.1, hfc.2.2.2.2.1, hfc.2.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2, hp13, hp12]
  have hf01_ge : ∀ k : Fin 6, (k = 2 ∨ k = 3) → ∀ m : Fin 4,
      0 ≤ f01 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k m)) := by
    rintro k (rfl | rfl) m <;> fin_cases m <;>
      (simp only [prismSimplexIndices, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons];
       rw [hf01_eq]) <;>
      linarith [hfc.1.1, hfc.1.2.2.2.2.1, hfc.1.2.2.2.2.2.1, hfc.1.2.2.2.2.2.2.1,
        hfc.1.2.2.2.2.2.2.2, hfc.2.1, hfc.2.2.2.2.2.1, hfc.2.2.2.2.2.2.1,
        hfc.2.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2, hp03, hp02]
  have hf03_le : ∀ k : Fin 6, (k = 0 ∨ k = 1) → ∀ m : Fin 4,
      f03 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k m)) ≤ 0 := by
    rintro k (rfl | rfl) m <;> fin_cases m <;>
      (simp only [prismSimplexIndices, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons];
       rw [hf03_eq];
       simp only [hfc.1.1, hfc.1.2.2.1, hfc.1.2.2.2.1, hfc.1.2.2.2.2.2.2.1, hfc.1.2.2.2.2.2.2.2];
       simp only [prismVertexCoords_zero, prismVertexCoords_two, prismVertexCoords_three,
         prismVertexCoords_six, prismVertexCoords_seven]) <;> linarith
  have hf03_ge : ∀ k : Fin 6, (k = 4 ∨ k = 5) → ∀ m : Fin 4,
      0 ≤ f03 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k m)) := by
    rintro k (rfl | rfl) m <;> fin_cases m <;>
      (simp only [prismSimplexIndices, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons];
       rw [hf03_eq];
       simp only [hfc.1.1, hfc.1.2.1, hfc.1.2.2.2.1, hfc.1.2.2.2.2.2.1, hfc.1.2.2.2.2.2.2.2];
       simp only [prismVertexCoords_zero, prismVertexCoords_one, prismVertexCoords_three,
         prismVertexCoords_five, prismVertexCoords_seven]) <;> linarith [hpb0, hp02]
  have hf13_le : ∀ k : Fin 6, (k = 2 ∨ k = 3) → ∀ m : Fin 4,
      f13 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k m)) ≤ 0 := by
    rintro k (rfl | rfl) m <;> fin_cases m <;>
      (simp only [prismSimplexIndices, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons];
       rw [hf13_eq];
       simp only [hfc.2.1, hfc.2.2.2.2.2.1, hfc.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.1,
         hfc.2.2.2.2.2.2.2.2];
       simp only [prismVertexCoords_zero, prismVertexCoords_four, prismVertexCoords_five,
         prismVertexCoords_six, prismVertexCoords_seven]) <;> linarith
  have hf13_ge : ∀ k : Fin 6, (k = 4 ∨ k = 5) → ∀ m : Fin 4,
      0 ≤ f13 (prismVertexCoords θ₁ θ₂ θ₃ θ₅ θ₆ ℓ (prismSimplexIndices k m)) := by
    rintro k (rfl | rfl) m <;> fin_cases m <;>
      (simp only [prismSimplexIndices, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons];
       rw [hf13_eq];
       simp only [hfc.2.1, hfc.2.2.1, hfc.2.2.2.2.1, hfc.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2];
       simp only [prismVertexCoords_zero, prismVertexCoords_one, prismVertexCoords_three,
         prismVertexCoords_five, prismVertexCoords_seven]) <;> linarith [hpb1, hp12]
  fin_cases i <;> fin_cases j <;> (try exact absurd hlt (by decide)) <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine volume_inter_eq_zero_of_separating_linear h (linForm3 0 (-1) B1) (0, 1, 0)
      (by simp [linForm3]) (fun m ↦ ?_) (fun m ↦ ?_)
    · have hB0_pos : 0 < G.cofactor 1 3 * Real.sqrt (-G.cofactor 0 0) / (-G.det) := by positivity
      fin_cases m <;>
        simp only [linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismSimplexIndices, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          prismVertexCoords_zero, prismVertexCoords_two, prismVertexCoords_six,
          prismVertexCoords_seven, show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl]
      · linarith
      · linarith
      · linarith
      · dsimp only [B1]; linarith
    · fin_cases m <;>
        simp only [linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismSimplexIndices, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          prismVertexCoords_zero, prismVertexCoords_two, prismVertexCoords_three,
          prismVertexCoords_seven, show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl]
      · linarith
      · linarith
      · linarith [hB1_pos]
      · dsimp only [B1]; linarith
  · exact volume_inter_eq_zero_of_separating_linear h f01 _ hf01_ne
      (hf01_le 0 (Or.inl rfl)) (hf01_ge 2 (Or.inl rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f01 _ hf01_ne
      (hf01_le 0 (Or.inl rfl)) (hf01_ge 3 (Or.inr rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f03 _ hf03_ne
      (hf03_le 0 (Or.inl rfl)) (hf03_ge 4 (Or.inl rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f03 _ hf03_ne
      (hf03_le 0 (Or.inl rfl)) (hf03_ge 5 (Or.inr rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f01 _ hf01_ne
      (hf01_le 1 (Or.inr rfl)) (hf01_ge 2 (Or.inl rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f01 _ hf01_ne
      (hf01_le 1 (Or.inr rfl)) (hf01_ge 3 (Or.inr rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f03 _ hf03_ne
      (hf03_le 1 (Or.inr rfl)) (hf03_ge 4 (Or.inl rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f03 _ hf03_ne
      (hf03_le 1 (Or.inr rfl)) (hf03_ge 5 (Or.inr rfl))
  · refine volume_inter_eq_zero_of_separating_linear h (linForm3 (-1) 0 A1) (1, 0, 0)
      (by simp [linForm3]) (fun m ↦ ?_) (fun m ↦ ?_)
    · have hA0_pos : 0 < G.cofactor 0 3 * Real.sqrt (-G.cofactor 1 1) / (-G.det) := by positivity
      fin_cases m <;>
        simp only [linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismSimplexIndices, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          prismVertexCoords_zero, prismVertexCoords_four, prismVertexCoords_six,
          prismVertexCoords_seven, show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl]
      · linarith
      · linarith
      · linarith
      · dsimp only [A1]; linarith
    · fin_cases m <;>
        simp only [linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismSimplexIndices, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          prismVertexCoords_zero, prismVertexCoords_four, prismVertexCoords_five,
          prismVertexCoords_seven, show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl]
      · linarith
      · linarith
      · linarith [hA1_pos]
      · dsimp only [A1]; linarith
  · exact volume_inter_eq_zero_of_separating_linear h f13 _ hf13_ne
      (hf13_le 2 (Or.inl rfl)) (hf13_ge 4 (Or.inl rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f13 _ hf13_ne
      (hf13_le 2 (Or.inl rfl)) (hf13_ge 5 (Or.inr rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f13 _ hf13_ne
      (hf13_le 3 (Or.inr rfl)) (hf13_ge 4 (Or.inl rfl))
  · exact volume_inter_eq_zero_of_separating_linear h f13 _ hf13_ne
      (hf13_le 3 (Or.inr rfl)) (hf13_ge 5 (Or.inr rfl))
  · refine volume_inter_eq_zero_of_separating_linear h (linForm3 (-B1) A1 0) (1, 0, 0)
      (by simp [linForm3, hB1_pos.ne']) (fun m ↦ ?_) (fun m ↦ ?_)
    · fin_cases m <;>
        simp only [linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismSimplexIndices, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          prismVertexCoords_zero, prismVertexCoords_one, prismVertexCoords_three,
          prismVertexCoords_seven, show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl]
      · linarith
      · linarith
      · have hp : 0 < B1 * ((Real.cos θ₂ + Real.cos θ₆ * Real.cosh ℓ) /
            (Real.cosh ℓ * Real.sqrt (-G.cofactor 1 1))) := by positivity
        linarith
      · dsimp only [A1, B1]; linarith
    · fin_cases m <;>
        simp only [linForm3, LinearMap.coe_mk, AddHom.coe_mk, prismSimplexIndices, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          prismVertexCoords_zero, prismVertexCoords_one, prismVertexCoords_five,
          prismVertexCoords_seven, show prismGramMatrix θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = G from rfl]
      · linarith
      · linarith
      · have hp : 0 < A1 * ((Real.cos θ₃ + Real.cos θ₅ * Real.cosh ℓ) /
            (Real.cosh ℓ * Real.sqrt (-G.cofactor 0 0))) := by positivity
        linarith
      · dsimp only [A1, B1]; linarith

end UnionAndNullOverlap

/-! ### 4. Measurability, Finiteness, and Exact Six-Simplex Volume Additivity -/

private lemma kleinVolumeMeasure_kleinSimplexHull_ne_top {n : ℕ}
    (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))) :
    kleinVolumeMeasure n (kleinSimplexHull v) ≠ ⊤ := by
  rw [kleinVolumeMeasure_apply (measurableSet_kleinSimplexHull v)]
  exact (IntegrableOn.setLIntegral_lt_top
    (integrableOn_kleinVolumeDensity_kleinSimplexHull v)).ne

private lemma kleinVolumeMeasure_inter_prismSimplex_eq_zero {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) {i j : Fin 6} (hij : i ≠ j) :
    kleinVolumeMeasure 3
      (kleinSimplexHull (prismSimplex h i) ∩ kleinSimplexHull (prismSimplex h j)) = 0 := by
  rw [kleinVolumeMeasure_def]
  exact withDensity_absolutelyContinuous volume _
    (volume_inter_kleinSimplexHull_prismSimplex_eq_zero h hij)

/-- **Six-Simplex Volume Decomposition**: the hyperbolic volume of any compact hyperbolic
quadrilateral prism equals the sum of the volumes of its six canonical hyperbolic tetrahedra. -/
theorem prismVolume_eq_sum_simplexVolume {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    prismVolume θ₁ θ₂ θ₃ θ₅ θ₆ ℓ = ∑ k : Fin 6, simplexVolume (prismSimplex h k) := by
  rw [prismVolume_def, prismKleinRegion_eq_iUnion_kleinSimplexHull h]
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Fin 6)))
      (Function.onFun (AEDisjoint (kleinVolumeMeasure 3))
        fun k : Fin 6 ↦ kleinSimplexHull (prismSimplex h k)) :=
    fun i _ j _ hij ↦ kleinVolumeMeasure_inter_prismSimplex_eq_zero h hij
  have hm : ∀ k ∈ (Finset.univ : Finset (Fin 6)),
      NullMeasurableSet (kleinSimplexHull (prismSimplex h k)) (kleinVolumeMeasure 3) :=
    fun k _ ↦ (measurableSet_kleinSimplexHull (prismSimplex h k)).nullMeasurableSet
  have hfin : ∀ k ∈ (Finset.univ : Finset (Fin 6)),
      kleinVolumeMeasure 3 (kleinSimplexHull (prismSimplex h k)) ≠ ⊤ :=
    fun k _ ↦ kleinVolumeMeasure_kleinSimplexHull_ne_top (prismSimplex h k)
  have hunion : (⋃ k : Fin 6, kleinSimplexHull (prismSimplex h k)) =
      ⋃ k ∈ (Finset.univ : Finset (Fin 6)), kleinSimplexHull (prismSimplex h k) := by simp
  rw [hunion, measureReal_biUnion_finset₀ hd hm hfin]
  exact Finset.sum_congr rfl fun k _ ↦ (simplexVolume_def (prismSimplex h k)).symm

/-- **Projective Six-Simplex Volume Formula**: `prismVolume` equals the sum of the six projective
simplex volume integrals `projSimplexVolume (edgeMatrix (prismSimplex h k))`. -/
theorem prismVolume_eq_sum_projSimplexVolume {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    prismVolume θ₁ θ₂ θ₃ θ₅ θ₆ ℓ =
      ∑ k : Fin 6, projSimplexVolume (edgeMatrix (prismSimplex h k)) := by
  rw [prismVolume_eq_sum_simplexVolume h]
  exact Finset.sum_congr rfl fun k _ ↦ simplexVolume_eq_projSimplexVolume_uncond (prismSimplex h k)

/-- Every compact hyperbolic quadrilateral prism has strictly positive volume. -/
theorem prismVolume_pos {θ₁ θ₂ θ₃ θ₅ θ₆ ℓ : ℝ}
    (h : IsCompactHyperbolicPrism θ₁ θ₂ θ₃ θ₅ θ₆ ℓ) :
    0 < prismVolume θ₁ θ₂ θ₃ θ₅ θ₆ ℓ := by
  rw [prismVolume_eq_sum_simplexVolume h]
  exact Finset.sum_pos
    (fun k _ ↦ simplexVolume_pos_iff.mpr (isNondegenerateSimplex_prismSimplex h k))
    Finset.univ_nonempty

/-- Positive non-vacuity family for `IsCompactHyperbolicPrism`: for every `ℓ > 0`, the symmetric
prism `(π / 2, π / 3, π / 3, π / 3, π / 3, ℓ)` is compact with strictly positive volume and
strictly positive `(0, 1)` cofactor. -/
theorem isCompactHyperbolicPrism_symmetric_family {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsCompactHyperbolicPrism (Real.pi / 2) (Real.pi / 3) (Real.pi / 3)
        (Real.pi / 3) (Real.pi / 3) ℓ ∧
      0 < prismVolume (Real.pi / 2) (Real.pi / 3) (Real.pi / 3)
        (Real.pi / 3) (Real.pi / 3) ℓ ∧
      0 < (prismGramMatrix (Real.pi / 2) (Real.pi / 3) (Real.pi / 3)
        (Real.pi / 3) (Real.pi / 3) ℓ).cofactor 0 1 := by
  have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
  have hpi3 : Real.pi / 3 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hch : 1 < Real.cosh ℓ := Real.one_lt_cosh.mpr hℓ.ne'
  have hcompact : IsCompactHyperbolicPrism (Real.pi / 2) (Real.pi / 3) (Real.pi / 3)
      (Real.pi / 3) (Real.pi / 3) ℓ := by
    simp only [isCompactHyperbolicPrism_def, prismGramMatrix_def, Matrix.det_unitDiagSymm4,
      Matrix.cofactor_unitDiagSymm4_zero_zero, Matrix.cofactor_unitDiagSymm4_one_one,
      Matrix.cofactor_unitDiagSymm4_two_two, Matrix.cofactor_unitDiagSymm4_three_three,
      Matrix.cofactor_unitDiagSymm4_zero_two, Matrix.cofactor_unitDiagSymm4_zero_three,
      Matrix.cofactor_unitDiagSymm4_one_two, Matrix.cofactor_unitDiagSymm4_one_three,
      Matrix.cofactor_unitDiagSymm4_two_three, Real.cos_pi_div_two, Real.cos_pi_div_three]
    refine ⟨hpi2, hpi3, hpi3, hpi3, hpi3, hℓ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩ <;> nlinarith
  refine ⟨hcompact, prismVolume_pos hcompact, ?_⟩
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_one, Real.cos_pi_div_two,
    Real.cos_pi_div_three]
  nlinarith

/-- Non-tautology negative witness for `IsCompactHyperbolicPrism`: at
`(π / 3, π / 2, π / 2, π / 2, π / 2, 1)`, the lateral cofactor `c_{02}` vanishes, so the tuple
does not define a compact hyperbolic quadrilateral prism. -/
theorem not_isCompactHyperbolicPrism_right_angled_base :
    ¬ IsCompactHyperbolicPrism (Real.pi / 3) (Real.pi / 2) (Real.pi / 2)
        (Real.pi / 2) (Real.pi / 2) 1 := by
  intro hc
  have hc02 := hc.c02_pos
  rw [prismGramMatrix_def, Matrix.cofactor_unitDiagSymm4_zero_two, Real.cos_pi_div_two] at hc02
  norm_num at hc02

end TauCeti.Hyperboloid
