module

public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Conic.Spectrahedron
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Optimization.LinearProgramming.BoxQuadratic.Defs
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Polytopic Box Linear Matrix Inequalities and Quadratic Lyapunov Dissipation

Vertex reduction for affine linear matrix inequalities (LMIs) over coordinate hyperrectangles,
specialized block LMIs for linear systems with diagonal and scalar gain uncertainty, and shifted
barrier comparison principles for disturbed quadratic Lyapunov functions:

1. **Box vertices and convex-hull characterization (`Optimization.boxVertices`,
   `Optimization.pi_Icc_eq_convexHull_boxVertices`)**: identification of the coordinate box
   $\prod_i [a_i, b_i]$ with the convex hull of its $2^{|\iota|}$ extreme vertices via affine
   transport from `PaperLib.Optimization.unitHypercube`.
2. **Polytopic affine LMI vertex reduction (`Matrix.neg_affineMap_posDef_of_boxVertices`,
   `Matrix.affineMap_le_zero_of_boxVertices`, `Matrix.neg_lmiEval_posDef_of_boxVertices`,
   `Matrix.lmiEval_le_zero_of_boxVertices`)**: convexity of `{M | (-M).PosDef}` and `{M | M ≤ 0}`
   transfers strict or non-strict matrix inequalities from vertices to the full hyperrectangle,
   along with 1D interval specializations.
3. **Diagonal and scalar feedback LMIs (`Matrix.diagFeedbackLMI`, `Matrix.scalarFeedbackLMI`)**:
   block LMI formulations for disturbed linear systems with diagonal or scalar sector gain
   uncertainty, vertex-to-box reduction, and exact quadratic dissipation inequalities.
4. **Quadratic Lyapunov derivatives and barrier decay (`Matrix.hasDerivWithinAt_quadraticForm`,
   `Matrix.dotProduct_mulVec_le_l2OpNorm`, `Matrix.quadraticBarrier_le_affine_exp`,
   `Matrix.le_of_affine_exp_le_of_ge_entryTime`)**: right-derivative chain rule for $x^\top P x$,
   $\ell^2$-operator-norm upper bounds, invariant sublevel barrier comparison under bounded
   disturbances, and explicit entry-time estimates.
5. **Concrete `Fin 2` non-vacuity and sharpness witnesses**: Schur-complement verification of a
   `Fin 2` polytopic feedback LMI and failure of stability when an endpoint vertex check is dropped.

## Main declarations

* `Optimization.boxVertices`, `Optimization.boxVertices_def`, `Optimization.mem_boxVertices_iff`,
  `Optimization.boxVertices_subset_pi_Icc`, `Optimization.finite_boxVertices`,
  `Optimization.pi_Icc_eq_convexHull_boxVertices`.
* `Matrix.neg_affineMap_posDef_of_boxVertices`, `Matrix.affineMap_le_zero_of_boxVertices`,
  `Matrix.neg_lmiEval_posDef_of_boxVertices`, `Matrix.lmiEval_le_zero_of_boxVertices`,
  `Matrix.neg_affineMap_posDef_of_endpoints`.
* `Matrix.diagFeedbackLMI`, `Matrix.diagFeedbackLMI_def`,
  `Matrix.neg_diagFeedbackLMI_posDef_of_vertices`, `Matrix.scalarFeedbackLMI`,
  `Matrix.scalarFeedbackLMI_def`, `Matrix.neg_scalarFeedbackLMI_posDef_of_endpoints`,
  `Matrix.quadraticLyapunov_dissipation_of_neg_diagFeedbackLMI`,
  `Matrix.quadraticLyapunov_dissipation_of_neg_scalarFeedbackLMI`.
* `Matrix.hasDerivWithinAt_quadraticForm`, `Matrix.dotProduct_mulVec_le_l2OpNorm`,
  `Matrix.mul_norm_sq_le_of_sub_smul_posDef`, `Matrix.mul_norm_sq_lt_of_sub_smul_posDef`,
  `Matrix.quadraticBarrier_le_affine_exp`, `Matrix.le_of_affine_exp_le_of_ge_entryTime`.
* `Matrix.exists_diagFeedbackLMI_fin2_witness`,
  `Matrix.not_neg_diagFeedbackLMI_posDef_without_lower_vertex`.
-/

public section

open Filter Set

/-! ### 1. Coordinate Hyperrectangles and Box Vertices -/

namespace Optimization

section BoxVertices

variable {ι : Type*}

/-- The set of extreme vertices `{v | ∀ i, v i = a i ∨ v i = b i}` of the coordinate
hyperrectangle `∏ i, [a i, b i]`. -/
def boxVertices (a b : ι → ℝ) : Set (ι → ℝ) :=
  {v | ∀ i, v i = a i ∨ v i = b i}

/-- Definitional set equality for `Optimization.boxVertices`. -/
lemma boxVertices_def (a b : ι → ℝ) :
    boxVertices a b = {v | ∀ i, v i = a i ∨ v i = b i} := by
  rfl

/-- Membership in `Optimization.boxVertices a b` means `v i = a i ∨ v i = b i` for every `i`. -/
@[simp, grind =]
lemma mem_boxVertices_iff {a b v : ι → ℝ} :
    v ∈ boxVertices a b ↔ ∀ i, v i = a i ∨ v i = b i := by
  rfl

/-- Every vertex in `Optimization.boxVertices a b` belongs to the closed box `∏ i, [a i, b i]`
whenever `a i ≤ b i` for all `i`. -/
theorem boxVertices_subset_pi_Icc {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    boxVertices a b ⊆ Set.univ.pi (fun i ↦ Icc (a i) (b i)) := by
  intro v hv i _
  rcases hv i with h0 | h1
  · rw [h0]; exact ⟨le_rfl, hab i⟩
  · rw [h1]; exact ⟨hab i, le_rfl⟩

/-- For any finite index type `ι`, `Optimization.boxVertices a b` is finite. -/
theorem finite_boxVertices [Finite ι] (a b : ι → ℝ) : (boxVertices a b).Finite := by
  classical
  have hsub : boxVertices a b ⊆ {f : ι → ℝ | ∀ i, f i ∈ ({a i, b i} : Set ℝ)} := by
    intro v hv i
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hv i
  exact (Set.Finite.pi' fun i ↦ (Set.finite_singleton (b i)).insert (a i)).subset hsub

private noncomputable def boxAffineMap (a b : ι → ℝ) : (ι → ℝ) →ᵃ[ℝ] (ι → ℝ) where
  toFun u i := a i + u i * (b i - a i)
  linear :=
    { toFun := fun u i ↦ u i * (b i - a i)
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' p v := by
    ext i
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

/-- Any nonempty coordinate hyperrectangle `∏ i, [a i, b i]` (`a ≤ b`) equals the convex hull of
its extreme vertices `Optimization.boxVertices a b` over a finite index type `ι`. -/
theorem pi_Icc_eq_convexHull_boxVertices [Finite ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) :
    Set.univ.pi (fun i ↦ Icc (a i) (b i)) = convexHull ℝ (boxVertices a b) := by
  classical
  refine Subset.antisymm ?_
    ((convex_pi fun i _ ↦ convex_Icc (a i) (b i)).convexHull_subset_iff.mpr
      (boxVertices_subset_pi_Icc hab))
  intro x hx
  let u : ι → ℝ := fun i ↦ if a i = b i then 0 else (x i - a i) / (b i - a i)
  have hu_box : u ∈ PaperLib.Optimization.unitHypercube ι :=
    PaperLib.Optimization.mem_unitHypercube_iff.mpr fun i ↦ by
      dsimp only [u]
      by_cases heq : a i = b i
      · simp [heq, zero_le_one]
      · have hlt : 0 < b i - a i := sub_pos.mpr (lt_of_le_of_ne (hab i) heq)
        have hmem := hx i trivial
        simp only [heq, ↓reduceIte]
        exact ⟨div_nonneg (sub_nonneg.mpr hmem.1) hlt.le,
          (div_le_one hlt).mpr (sub_le_sub_right hmem.2 (a i))⟩
  have hux : boxAffineMap a b u = x := by
    ext i
    have hmem := hx i trivial
    by_cases heq : a i = b i
    · have hxa : x i = a i := le_antisymm (hmem.2.trans_eq heq.symm) hmem.1
      simp [boxAffineMap, u, heq, hxa]
    · have hne : b i - a i ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      simp only [boxAffineMap, AffineMap.coe_mk, u, heq, ↓reduceIte]
      rw [div_mul_cancel₀ _ hne]
      ring
  have hu_hull : u ∈ convexHull ℝ (PaperLib.Optimization.unitBoxVertices ι) := by
    rwa [← PaperLib.Optimization.unitHypercube_eq_convexHull_vertices]
  have hx_img : x ∈ boxAffineMap a b '' convexHull ℝ (PaperLib.Optimization.unitBoxVertices ι) :=
    ⟨u, hu_hull, hux⟩
  rw [AffineMap.image_convexHull] at hx_img
  refine convexHull_mono ?_ hx_img
  rintro _ ⟨v, hv, rfl⟩ i
  rcases (PaperLib.Optimization.mem_unitBoxVertices_iff.mp hv) i with h0 | h1
  · left; simp [boxAffineMap, h0]
  · right; simp [boxAffineMap, h1]

end BoxVertices

end Optimization

/-! ### 2. Polytopic Matrix Inequalities on Hyperrectangles -/

namespace Matrix

open scoped MatrixOrder RealInnerProductSpace

section PolytopicVertex

variable {ι n : Type*}

/-- **Polytopic strict LMI vertex principle (general affine map)**: if an affine matrix-valued map
`L : (ι → ℝ) →ᵃ[ℝ] Matrix n n ℝ` satisfies `(-(L v)).PosDef` at all vertices `v` of a coordinate
hyperrectangle `∏ i, [a i, b i]` (`∀ i, a i ≤ b i`), then `(-(L d)).PosDef` holds across the entire
hyperrectangle. -/
theorem neg_affineMap_posDef_of_boxVertices [Finite ι] (L : (ι → ℝ) →ᵃ[ℝ] Matrix n n ℝ)
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (hvert : ∀ v ∈ Optimization.boxVertices a b, (-(L v)).PosDef)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (a i) (b i)) :
    (-(L d)).PosDef := by
  have hconv : Convex ℝ {u : ι → ℝ | (-(L u)).PosDef} :=
    Matrix.convex_setOf_neg_posDef.affine_preimage L
  have hd_hull : d ∈ convexHull ℝ (Optimization.boxVertices a b) := by
    rw [← Optimization.pi_Icc_eq_convexHull_boxVertices hab]
    exact fun i _ ↦ hd i
  exact (hconv.convexHull_subset_iff.mpr hvert) hd_hull

/-- **Polytopic non-strict LMI vertex principle (general affine map)**: if an affine matrix-valued
map `L : (ι → ℝ) →ᵃ[ℝ] Matrix n n ℝ` satisfies `L v ≤ 0` at all vertices `v` of `∏ i, [a i, b i]`
(`∀ i, a i ≤ b i`), then `L d ≤ 0` across the entire hyperrectangle. -/
theorem affineMap_le_zero_of_boxVertices [Finite ι] (L : (ι → ℝ) →ᵃ[ℝ] Matrix n n ℝ)
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (hvert : ∀ v ∈ Optimization.boxVertices a b, L v ≤ 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (a i) (b i)) :
    L d ≤ 0 := by
  have hconv : Convex ℝ {u : ι → ℝ | L u ≤ 0} :=
    Matrix.convex_setOf_le_zero.affine_preimage L
  have hd_hull : d ∈ convexHull ℝ (Optimization.boxVertices a b) := by
    rw [← Optimization.pi_Icc_eq_convexHull_boxVertices hab]
    exact fun i _ ↦ hd i
  exact (hconv.convexHull_subset_iff.mpr hvert) hd_hull

private noncomputable def lmiEvalAffineMap [Fintype ι] (H₀ : Matrix n n ℝ)
    (H : ι → Matrix n n ℝ) : (ι → ℝ) →ᵃ[ℝ] Matrix n n ℝ where
  toFun u := lmiEval H₀ H u
  linear :=
    { toFun := fun u ↦ ∑ l : ι, u l • H l
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum] }
  map_vadd' p v := by
    simp only [vadd_eq_add, lmiEval_def, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      LinearMap.coe_mk, AddHom.coe_mk]
    abel

/-- **Polytopic strict LMI vertex principle for pencils `Matrix.lmiEval`**: if
`(-(lmiEval H₀ H v)).PosDef` holds at every vertex `v ∈ Optimization.boxVertices a b`, then
`(-(lmiEval H₀ H d)).PosDef` holds for every `d` in `∏ i, [a i, b i]`. -/
theorem neg_lmiEval_posDef_of_boxVertices [Fintype ι] {H₀ : Matrix n n ℝ}
    {H : ι → Matrix n n ℝ} {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (hvert : ∀ v ∈ Optimization.boxVertices a b, (-(lmiEval H₀ H v)).PosDef)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (a i) (b i)) :
    (-(lmiEval H₀ H d)).PosDef :=
  neg_affineMap_posDef_of_boxVertices (lmiEvalAffineMap H₀ H) hab hvert hd

/-- **Polytopic non-strict LMI vertex principle for pencils `Matrix.lmiEval`**: if
`lmiEval H₀ H v ≤ 0` holds at every vertex `v ∈ Optimization.boxVertices a b`, then
`lmiEval H₀ H d ≤ 0` holds for every `d` in `∏ i, [a i, b i]`. -/
theorem lmiEval_le_zero_of_boxVertices [Fintype ι] {H₀ : Matrix n n ℝ}
    {H : ι → Matrix n n ℝ} {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (hvert : ∀ v ∈ Optimization.boxVertices a b, lmiEval H₀ H v ≤ 0)
    {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc (a i) (b i)) :
    lmiEval H₀ H d ≤ 0 :=
  affineMap_le_zero_of_boxVertices (lmiEvalAffineMap H₀ H) hab hvert hd

/-- **1D interval strict LMI endpoint principle**: if `L : ℝ →ᵃ[ℝ] Matrix n n ℝ` satisfies
`(-(L ρ₀)).PosDef` and `(-(L ρ₁)).PosDef` with `ρ₀ ≤ ρ₁`, then `(-(L ρ)).PosDef` holds for all
`ρ ∈ [ρ₀, ρ₁]`. -/
theorem neg_affineMap_posDef_of_endpoints (L : ℝ →ᵃ[ℝ] Matrix n n ℝ) {ρ₀ ρ₁ : ℝ}
    (hρ : ρ₀ ≤ ρ₁) (h0 : (-(L ρ₀)).PosDef) (h1 : (-(L ρ₁)).PosDef) {ρ : ℝ}
    (hmem : ρ ∈ Icc ρ₀ ρ₁) :
    (-(L ρ)).PosDef := by
  have hconv : Convex ℝ {r : ℝ | (-(L r)).PosDef} :=
    Matrix.convex_setOf_neg_posDef.affine_preimage L
  have hseg : ρ ∈ segment ℝ ρ₀ ρ₁ := by
    rw [segment_eq_Icc hρ]
    exact hmem
  exact hconv.segment_subset h0 h1 hseg

end PolytopicVertex

/-! ### 3. Diagonal and Scalar Feedback LMIs and Quadratic Dissipation -/

section FeedbackLMI

variable {n p l : Type*}

/-- Block LMI matrix for a disturbed linear plant `(A, B, D)` with feedback gain `K`, diagonal
state multiplier `d : n → ℝ`, quadratic Lyapunov matrix `P`, decay rate `τ`, and disturbance gain
`χ`:
`[[ (A + B K diag(d))ᵀ P + P (A + B K diag(d)) + τ P,  P D ], [ (P D)ᵀ,  -χ I ]]`. -/
def diagFeedbackLMI [DecidableEq n] [DecidableEq l] [Fintype p] [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (D : Matrix n l ℝ)
    (P : Matrix n n ℝ) (τ χ : ℝ) (d : n → ℝ) : Matrix (n ⊕ l) (n ⊕ l) ℝ :=
  let Acl := A + B * K * diagonal d
  fromBlocks (Aclᵀ * P + P * Acl + τ • P) (P * D) (P * D)ᵀ (-χ • (1 : Matrix l l ℝ))

/-- Definitional unfolding of `Matrix.diagFeedbackLMI`. -/
lemma diagFeedbackLMI_def [DecidableEq n] [DecidableEq l] [Fintype p] [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (D : Matrix n l ℝ)
    (P : Matrix n n ℝ) (τ χ : ℝ) (d : n → ℝ) :
    diagFeedbackLMI A B K D P τ χ d =
      fromBlocks ((A + B * K * diagonal d)ᵀ * P + P * (A + B * K * diagonal d) + τ • P)
        (P * D) (P * D)ᵀ (-χ • (1 : Matrix l l ℝ)) := by
  rfl

private noncomputable def diagFeedbackLMIAffine [DecidableEq n] [DecidableEq l]
    [Fintype p] [Fintype n] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (D : Matrix n l ℝ) (P : Matrix n n ℝ) (τ χ : ℝ) :
    (n → ℝ) →ᵃ[ℝ] Matrix (n ⊕ l) (n ⊕ l) ℝ where
  toFun := diagFeedbackLMI A B K D P τ χ
  linear :=
    { toFun := fun d ↦
        fromBlocks ((B * K * diagonal d)ᵀ * P + P * (B * K * diagonal d)) 0 0 0
      map_add' := fun d₁ d₂ ↦ by
        rw [fromBlocks_add]
        simp only [add_zero]
        congr 1
        have hdiag : diagonal (d₁ + d₂) = diagonal d₁ + diagonal d₂ := (diagonal_add d₁ d₂).symm
        rw [hdiag, Matrix.mul_add, Matrix.mul_add, transpose_add, Matrix.add_mul]
        abel
      map_smul' := fun c d ↦ by
        rw [RingHom.id_apply, fromBlocks_smul, smul_zero]
        congr 1
        · simp only [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, smul_add]
        · simp only [smul_zero]
        · simp only [smul_zero] }
  map_vadd' p_vec d := by
    simp only [vadd_eq_add, diagFeedbackLMI_def, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fromBlocks_add]
    simp only [zero_add]
    congr 1
    have hdiag : diagonal (d + p_vec) = diagonal d + diagonal p_vec := (diagonal_add d p_vec).symm
    rw [hdiag]
    simp only [Matrix.mul_add, transpose_add, Matrix.add_mul]
    abel

/-- Vertex-to-box reduction for `Matrix.diagFeedbackLMI`: if `(-(diagFeedbackLMI ... v)).PosDef`
holds at all vertices `v ∈ Optimization.boxVertices a b` (`∀ i, a i ≤ b i`), then it holds for
every diagonal parameter `d` in `∏ i, [a i, b i]`. -/
theorem neg_diagFeedbackLMI_posDef_of_vertices [DecidableEq n] [DecidableEq l]
    [Fintype p] [Fintype n] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (D : Matrix n l ℝ) (P : Matrix n n ℝ) (τ χ : ℝ) {a b : n → ℝ} (hab : ∀ i, a i ≤ b i)
    (hvert : ∀ v ∈ Optimization.boxVertices a b,
      (-(diagFeedbackLMI A B K D P τ χ v)).PosDef)
    {d : n → ℝ} (hd : ∀ i, d i ∈ Icc (a i) (b i)) :
    (-(diagFeedbackLMI A B K D P τ χ d)).PosDef :=
  neg_affineMap_posDef_of_boxVertices (diagFeedbackLMIAffine A B K D P τ χ) hab hvert hd

/-- Scalar-gain block LMI matrix for a disturbed linear plant `(A, B, D)` with feedback gain `K`
and scalar gain parameter `ρ : ℝ`:
`[[ (A + ρ • (B K))ᵀ P + P (A + ρ • (B K)) + τ P,  P D ], [ (P D)ᵀ,  -χ I ]]`. -/
def scalarFeedbackLMI [DecidableEq l] [Fintype p] [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (D : Matrix n l ℝ)
    (P : Matrix n n ℝ) (τ χ ρ : ℝ) : Matrix (n ⊕ l) (n ⊕ l) ℝ :=
  let Acl := A + ρ • (B * K)
  fromBlocks (Aclᵀ * P + P * Acl + τ • P) (P * D) (P * D)ᵀ (-χ • (1 : Matrix l l ℝ))

/-- Definitional unfolding of `Matrix.scalarFeedbackLMI`. -/
lemma scalarFeedbackLMI_def [DecidableEq l] [Fintype p] [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (D : Matrix n l ℝ)
    (P : Matrix n n ℝ) (τ χ ρ : ℝ) :
    scalarFeedbackLMI A B K D P τ χ ρ =
      fromBlocks ((A + ρ • (B * K))ᵀ * P + P * (A + ρ • (B * K)) + τ • P)
        (P * D) (P * D)ᵀ (-χ • (1 : Matrix l l ℝ)) := by
  rfl

private noncomputable def scalarFeedbackLMIAffine [DecidableEq l] [Fintype p] [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (D : Matrix n l ℝ)
    (P : Matrix n n ℝ) (τ χ : ℝ) : ℝ →ᵃ[ℝ] Matrix (n ⊕ l) (n ⊕ l) ℝ where
  toFun := scalarFeedbackLMI A B K D P τ χ
  linear :=
    { toFun := fun ρ ↦
        fromBlocks ((ρ • (B * K))ᵀ * P + P * (ρ • (B * K))) 0 0 0
      map_add' := fun ρ₁ ρ₂ ↦ by
        rw [fromBlocks_add]
        simp only [add_zero, add_smul, Matrix.mul_add, Matrix.add_mul, transpose_add]
        congr 1
        abel
      map_smul' := fun c ρ ↦ by
        rw [RingHom.id_apply, fromBlocks_smul, smul_zero]
        congr 1
        · simp only [smul_eq_mul, mul_smul, Matrix.mul_smul, Matrix.smul_mul, transpose_smul,
            smul_add]
        · simp only [smul_zero]
        · simp only [smul_zero] }
  map_vadd' r ρ := by
    simp only [vadd_eq_add, scalarFeedbackLMI_def, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fromBlocks_add]
    simp only [zero_add, add_smul, Matrix.mul_add, Matrix.add_mul, transpose_add]
    congr 1
    abel

/-- Endpoint-to-interval reduction for `Matrix.scalarFeedbackLMI`: if `ρ₀ ≤ ρ₁` and
`(-(scalarFeedbackLMI ...)).PosDef` holds at `ρ₀` and `ρ₁`, then it holds for all `ρ ∈ [ρ₀, ρ₁]`. -/
theorem neg_scalarFeedbackLMI_posDef_of_endpoints [DecidableEq l] [Fintype p] [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ) (D : Matrix n l ℝ)
    (P : Matrix n n ℝ) (τ χ : ℝ) {ρ₀ ρ₁ : ℝ} (hρ : ρ₀ ≤ ρ₁)
    (h0 : (-(scalarFeedbackLMI A B K D P τ χ ρ₀)).PosDef)
    (h1 : (-(scalarFeedbackLMI A B K D P τ χ ρ₁)).PosDef)
    {ρ : ℝ} (hmem : ρ ∈ Icc ρ₀ ρ₁) :
    (-(scalarFeedbackLMI A B K D P τ χ ρ)).PosDef :=
  neg_affineMap_posDef_of_endpoints (scalarFeedbackLMIAffine A B K D P τ χ) hρ h0 h1 hmem

private lemma dotProduct_fromBlocks_sumElim [Fintype n] [Fintype l]
    (M₁₁ : Matrix n n ℝ) (M₁₂ : Matrix n l ℝ) (M₂₂ : Matrix l l ℝ)
    (x : n → ℝ) (f : l → ℝ) :
    Sum.elim x f ⬝ᵥ fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ *ᵥ Sum.elim x f =
      x ⬝ᵥ M₁₁ *ᵥ x + 2 * (x ⬝ᵥ M₁₂ *ᵥ f) + f ⬝ᵥ M₂₂ *ᵥ f := by
  rw [fromBlocks_mulVec]
  have hl : (Sum.elim x f) ∘ Sum.inl = x := rfl
  have hr : (Sum.elim x f) ∘ Sum.inr = f := rfl
  rw [hl, hr]
  simp only [dotProduct, mulVec, Pi.add_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hcross : ∑ i : l, f i * ∑ j : n, M₁₂ᵀ i j * x j =
      ∑ i : n, x i * ∑ j : l, M₁₂ i j * f j := by
    simp_rw [Finset.mul_sum, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h1 : ∑ i : n, x i * (∑ j : n, M₁₁ i j * x j + ∑ j : l, M₁₂ i j * f j) =
      ∑ i : n, x i * ∑ j : n, M₁₁ i j * x j + ∑ i : n, x i * ∑ j : l, M₁₂ i j * f j := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h2 : ∑ i : l, f i * (∑ j : n, M₁₂ᵀ i j * x j + ∑ j : l, M₂₂ i j * f j) =
      ∑ i : l, f i * ∑ j : n, M₁₂ᵀ i j * x j + ∑ i : l, f i * ∑ j : l, M₂₂ i j * f j := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, hcross]
  ring

private lemma quadratic_dissipation_from_block_le_zero [Fintype n] [Fintype l] [DecidableEq l]
    {Acl P : Matrix n n ℝ} (hP : P.IsSymm) (D : Matrix n l ℝ) {τ χ : ℝ}
    (hLMI : fromBlocks (Aclᵀ * P + P * Acl + τ • P) (P * D) (P * D)ᵀ
      (-χ • (1 : Matrix l l ℝ)) ≤ 0)
    (x : n → ℝ) (f : l → ℝ) :
    2 * (x ⬝ᵥ P *ᵥ (Acl *ᵥ x + D *ᵥ f)) ≤ -τ * (x ⬝ᵥ P *ᵥ x) + χ * (f ⬝ᵥ f) := by
  have hquad := dotProduct_mulVec_nonpos_of_le_zero hLMI (Sum.elim x f)
  rw [dotProduct_fromBlocks_sumElim] at hquad
  have hsym1 : x ⬝ᵥ (Aclᵀ * P) *ᵥ x = x ⬝ᵥ P *ᵥ (Acl *ᵥ x) := by
    calc x ⬝ᵥ (Aclᵀ * P) *ᵥ x
        = x ⬝ᵥ Aclᵀ *ᵥ (P *ᵥ x) := by rw [mulVec_mulVec]
      _ = (x ᵥ* Aclᵀ) ⬝ᵥ (P *ᵥ x) := by rw [dotProduct_mulVec]
      _ = (Acl *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [vecMul_transpose]
      _ = (P *ᵥ x) ⬝ᵥ (Acl *ᵥ x) := dotProduct_comm _ _
      _ = (x ᵥ* Pᵀ) ⬝ᵥ (Acl *ᵥ x) := by rw [vecMul_transpose]
      _ = x ⬝ᵥ Pᵀ *ᵥ (Acl *ᵥ x) := by rw [← dotProduct_mulVec]
      _ = x ⬝ᵥ P *ᵥ (Acl *ᵥ x) := by rw [hP.eq]
  have hsym2 : x ⬝ᵥ (P * Acl) *ᵥ x = x ⬝ᵥ P *ᵥ (Acl *ᵥ x) := by rw [mulVec_mulVec]
  have hadd : x ⬝ᵥ (Aclᵀ * P + P * Acl + τ • P) *ᵥ x =
      2 * (x ⬝ᵥ P *ᵥ (Acl *ᵥ x)) + τ * (x ⬝ᵥ P *ᵥ x) := by
    simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, hsym1, hsym2]
    ring
  have hPD : x ⬝ᵥ (P * D) *ᵥ f = x ⬝ᵥ P *ᵥ (D *ᵥ f) := by rw [mulVec_mulVec]
  have hneg : f ⬝ᵥ (-χ • (1 : Matrix l l ℝ)) *ᵥ f = -χ * (f ⬝ᵥ f) := by
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, neg_mul]
  rw [hadd, hPD, hneg] at hquad
  have hdist : 2 * (x ⬝ᵥ P *ᵥ (Acl *ᵥ x + D *ᵥ f)) =
      2 * (x ⬝ᵥ P *ᵥ (Acl *ᵥ x)) + 2 * (x ⬝ᵥ P *ᵥ (D *ᵥ f)) := by
    simp only [mulVec_add, dotProduct_add]; ring
  linarith

/-- **Quadratic Lyapunov dissipation for diagonal feedback LMIs**: if `P.IsSymm` and
`(-(diagFeedbackLMI A B K D P τ χ d)).PosDef`, then along `(A + B K diag(d)) x + D f` we have
`2 xᵀ P ((A + B K diag(d)) x + D f) ≤ -τ xᵀ P x + χ fᵀ f`. -/
theorem quadraticLyapunov_dissipation_of_neg_diagFeedbackLMI [DecidableEq n] [DecidableEq l]
    [Fintype p] [Fintype n] [Fintype l] {A : Matrix n n ℝ} {B : Matrix n p ℝ}
    {K : Matrix p n ℝ} {D : Matrix n l ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) {τ χ : ℝ}
    {d : n → ℝ} (hLMI : (-(diagFeedbackLMI A B K D P τ χ d)).PosDef)
    (x : n → ℝ) (f : l → ℝ) :
    2 * (x ⬝ᵥ P *ᵥ ((A + B * K * diagonal d) *ᵥ x + D *ᵥ f)) ≤
      -τ * (x ⬝ᵥ P *ᵥ x) + χ * (f ⬝ᵥ f) := by
  rw [diagFeedbackLMI_def] at hLMI
  exact quadratic_dissipation_from_block_le_zero hP D
    (Matrix.le_iff.mpr (by simpa [zero_sub] using hLMI.posSemidef)) x f

/-- **Quadratic Lyapunov dissipation for scalar feedback LMIs**: if `P.IsSymm` and
`(-(scalarFeedbackLMI A B K D P τ χ ρ)).PosDef`, then along `(A + ρ B K) x + D f` we have
`2 xᵀ P ((A + ρ B K) x + D f) ≤ -τ xᵀ P x + χ fᵀ f`. -/
theorem quadraticLyapunov_dissipation_of_neg_scalarFeedbackLMI [DecidableEq l]
    [Fintype p] [Fintype n] [Fintype l] {A : Matrix n n ℝ} {B : Matrix n p ℝ}
    {K : Matrix p n ℝ} {D : Matrix n l ℝ} {P : Matrix n n ℝ} (hP : P.IsSymm) {τ χ ρ : ℝ}
    (hLMI : (-(scalarFeedbackLMI A B K D P τ χ ρ)).PosDef) (x : n → ℝ) (f : l → ℝ) :
    2 * (x ⬝ᵥ P *ᵥ ((A + ρ • (B * K)) *ᵥ x + D *ᵥ f)) ≤
      -τ * (x ⬝ᵥ P *ᵥ x) + χ * (f ⬝ᵥ f) := by
  rw [scalarFeedbackLMI_def] at hLMI
  exact quadratic_dissipation_from_block_le_zero hP D
    (Matrix.le_iff.mpr (by simpa [zero_sub] using hLMI.posSemidef)) x f

end FeedbackLMI

/-! ### 4. Quadratic Derivatives, Operator-Norm Bounds, and Barrier Comparison -/

section BarrierDecay

variable {n : Type*}

/-- Right-hand (or arbitrary domain `s`) derivative of the quadratic Lyapunov function
`t ↦ (x t).ofLp ⬝ᵥ P *ᵥ (x t).ofLp` when `P.IsSymm` and `HasDerivWithinAt x x' s t`. -/
theorem hasDerivWithinAt_quadraticForm [Fintype n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) {x : ℝ → EuclideanSpace ℝ n} {x' : EuclideanSpace ℝ n}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun u ↦ (x u).ofLp ⬝ᵥ P *ᵥ (x u).ofLp)
      (2 * ((x t).ofLp ⬝ᵥ P *ᵥ x'.ofLp)) s t := by
  classical
  let L := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) P
  have hLx : HasDerivWithinAt (fun u ↦ L (x u)) (L x') s t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hx
  have hinner := HasDerivWithinAt.inner ℝ hx hLx
  have hfn : (fun u ↦ inner ℝ (x u) (L (x u))) = (fun u ↦ (x u).ofLp ⬝ᵥ P *ᵥ (x u).ofLp) := by
    funext u
    exact Matrix.inner_toEuclideanCLM P (x u) (x u)
  rw [hfn] at hinner
  refine hinner.congr_deriv ?_
  rw [Matrix.inner_toEuclideanCLM P (x t) x', Matrix.inner_toEuclideanCLM P x' (x t)]
  have hsym : x'.ofLp ⬝ᵥ P *ᵥ (x t).ofLp = (x t).ofLp ⬝ᵥ P *ᵥ x'.ofLp := by
    conv_lhs => rw [dotProduct_mulVec, ← hP.eq, vecMul_transpose, dotProduct_comm]
  rw [hsym, two_mul]

section OpNorm
open scoped Matrix.Norms.L2Operator

/-- Upper quadratic bound using the $\ell^2$-operator norm of a matrix:
`x.ofLp ⬝ᵥ P *ᵥ x.ofLp ≤ ‖P‖ * ‖x‖ ^ 2`. -/
theorem dotProduct_mulVec_le_l2OpNorm [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    x.ofLp ⬝ᵥ P *ᵥ x.ofLp ≤ ‖P‖ * ‖x‖ ^ 2 := by
  rw [← Matrix.inner_toEuclideanCLM P x x]
  have hcs : inner ℝ x ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) P) x) ≤
      ‖x‖ * ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) P) x‖ := real_inner_le_norm _ _
  have hop : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) P) x‖ ≤ ‖P‖ * ‖x‖ := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) P).le_opNorm x
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  calc inner ℝ x ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) P) x)
      ≤ ‖x‖ * ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) P) x‖ := hcs
    _ ≤ ‖x‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left hop hn
    _ = ‖P‖ * ‖x‖ ^ 2 := by ring

end OpNorm

/-- Lower quadratic bound from `(P - γ • 1).PosDef`: `γ * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ P *ᵥ x.ofLp`. -/
theorem mul_norm_sq_le_of_sub_smul_posDef [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} {γ : ℝ} (hP : (P - γ • (1 : Matrix n n ℝ)).PosDef)
    (x : EuclideanSpace ℝ n) :
    γ * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
  have hnn : 0 ≤ x.ofLp ⬝ᵥ (P - γ • (1 : Matrix n n ℝ)) *ᵥ x.ofLp := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    have h1 := Matrix.inner_toEuclideanCLM (1 : Matrix n n ℝ) x x
    simp only [map_one, one_apply_eq_self, real_inner_self_eq_norm_sq, one_mulVec] at h1
    exact h1.symm
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hnorm] at hnn
  linarith

/-- Strict lower quadratic bound from `(P - γ • 1).PosDef` when `x ≠ 0`:
`γ * ‖x‖ ^ 2 < x.ofLp ⬝ᵥ P *ᵥ x.ofLp`. -/
theorem mul_norm_sq_lt_of_sub_smul_posDef [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} {γ : ℝ} (hP : (P - γ • (1 : Matrix n n ℝ)).PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    γ * ‖x‖ ^ 2 < x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  have hpos : 0 < x.ofLp ⬝ᵥ (P - γ • (1 : Matrix n n ℝ)) *ᵥ x.ofLp := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx'
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    have h1 := Matrix.inner_toEuclideanCLM (1 : Matrix n n ℝ) x x
    simp only [map_one, one_apply_eq_self, real_inner_self_eq_norm_sq, one_mulVec] at h1
    exact h1.symm
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hnorm] at hpos
  linarith

/-- **Shifted quadratic barrier comparison**: if `0 < τ`, `c < τ * B`, `V` is continuous on
`[0, ∞)` with right derivative `V'` satisfying `V 0 ≤ B` and `V s ≤ B → V' s ≤ -τ * V s + c` for
all `s ≥ 0`, then `V t ≤ B` and `V t ≤ V 0 * exp (-τ * t) + (c / τ) * (1 - exp (-τ * t))` for all
`t ≥ 0`. -/
theorem quadraticBarrier_le_affine_exp {V V' : ℝ → ℝ} {τ c B : ℝ}
    (hτ : 0 < τ) (hcB : c < τ * B) (hV : ContinuousOn V (Ici 0))
    (hVd : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 ≤ B) (hdec : ∀ s ∈ Ici 0, V s ≤ B → V' s ≤ -τ * V s + c)
    {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ B ∧ V t ≤ V 0 * Real.exp (-τ * t) + (c / τ) * (1 - Real.exp (-τ * t)) := by
  let W : ℝ → ℝ := fun s ↦ V s - c / τ
  have hBW : 0 < B - c / τ := sub_pos.mpr ((div_lt_iff₀ hτ).mpr (by linarith))
  have hW : ContinuousOn W (Ici 0) := hV.sub continuousOn_const
  have hWd : ∀ s ∈ Ici 0, HasDerivWithinAt W (V' s) (Ici s) s :=
    fun s hs ↦ (hVd s hs).sub_const (c / τ)
  have hW0 : W 0 ≤ B - c / τ := sub_le_sub_right hV0 (c / τ)
  have hWdec : ∀ s ∈ Ici 0, W s ≤ B - c / τ → V' s ≤ -τ * W s := fun s hs hWs ↦ by
    have hVs : V s ≤ B := by linarith
    have hc : -τ * W s = -τ * V s + c := by
      simp only [W]
      field_simp [hτ.ne']
      ring
    linarith [hdec s hs hVs]
  have hres := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hτ hBW hW hWd hW0 hWdec ht
  simp only [W, sub_zero] at hres
  refine ⟨by linarith [hres.1], ?_⟩
  linarith [hres.2]

/-- Entry-time estimate from an affine-exponential bound
`V t ≤ v0 * exp (-τ * t) + (c / τ) * (1 - exp (-τ * t))`: whenever
`t ≥ max 0 ((1 / τ) * Real.log ((τ * v0 + c) / (τ * r - c)))` with `c < τ * r`, we have
`V t ≤ r`, and strictly `V t < r` if `0 < c` or `v0 = 0`. -/
theorem le_of_affine_exp_le_of_ge_entryTime {τ v0 c r V_t t : ℝ}
    (hτ : 0 < τ) (hv0 : 0 ≤ v0) (hc : 0 ≤ c) (hr : 0 < r) (hcr : c < τ * r)
    (hVt : V_t ≤ v0 * Real.exp (-τ * t) + (c / τ) * (1 - Real.exp (-τ * t)))
    (ht : max 0 ((1 / τ) * Real.log ((τ * v0 + c) / (τ * r - c))) ≤ t) :
    V_t ≤ r ∧ (0 < c ∨ v0 = 0 → V_t < r) := by
  have htT : (1 / τ) * Real.log ((τ * v0 + c) / (τ * r - c)) ≤ t := (le_max_right _ _).trans ht
  have hden : 0 < τ * r - c := sub_pos.mpr hcr
  by_cases hnum0 : τ * v0 + c = 0
  · have h1 : 0 ≤ τ * v0 := mul_nonneg hτ.le hv0
    have h2 : τ * v0 = 0 := by linarith
    have hv0_eq : v0 = 0 := (mul_eq_zero.mp h2).resolve_left hτ.ne'
    have hc_eq : c = 0 := by linarith
    subst hv0_eq hc_eq
    simp only [zero_mul, zero_div, add_zero] at hVt
    exact ⟨hVt.trans hr.le, fun _ ↦ hVt.trans_lt hr⟩
  · have hnum_pos : 0 < τ * v0 + c := lt_of_le_of_ne (by positivity) (Ne.symm hnum0)
    have hlog : Real.log ((τ * v0 + c) / (τ * r - c)) ≤ τ * t := by
      have h1 := mul_le_mul_of_nonneg_left htT hτ.le
      rwa [one_div, mul_inv_cancel_left₀ hτ.ne'] at h1
    have hle_exp : (τ * v0 + c) / (τ * r - c) ≤ Real.exp (τ * t) := by
      rw [← Real.exp_log (div_pos hnum_pos hden)]
      exact Real.exp_le_exp.mpr hlog
    have hinv_exp : Real.exp (-τ * t) ≤ (τ * r - c) / (τ * v0 + c) := by
      rw [neg_mul, Real.exp_neg, le_div_iff₀ hnum_pos, inv_mul_le_iff₀ (Real.exp_pos (τ * t))]
      rw [div_le_iff₀ hden] at hle_exp
      linarith
    have hmain : (v0 + c / τ) * Real.exp (-τ * t) + c / τ ≤ r := by
      have _hcoef_pos : 0 ≤ v0 + c / τ := by positivity
      calc (v0 + c / τ) * Real.exp (-τ * t) + c / τ
          ≤ (v0 + c / τ) * ((τ * r - c) / (τ * v0 + c)) + c / τ := by gcongr
        _ = r := by
            have hrel : v0 + c / τ = (τ * v0 + c) / τ := by
              field_simp [hτ.ne']
            rw [hrel]
            field_simp [hτ.ne', hnum_pos.ne']
            ring
    have hbound1 : V_t ≤ (v0 + c / τ) * Real.exp (-τ * t) + c / τ := by
      have hdiff : v0 * Real.exp (-τ * t) + (c / τ) * (1 - Real.exp (-τ * t)) =
          (v0 + c / τ) * Real.exp (-τ * t) + c / τ - 2 * (c / τ) * Real.exp (-τ * t) := by
        ring
      have hsub : 0 ≤ 2 * (c / τ) * Real.exp (-τ * t) := by positivity
      linarith [hdiff]
    refine ⟨hbound1.trans hmain, fun hc_or_v0 ↦ ?_⟩
    rcases hc_or_v0 with hc_pos | rfl
    · have hlt1 : V_t < (v0 + c / τ) * Real.exp (-τ * t) + c / τ := by
        have hpos_term : 0 < 2 * (c / τ) * Real.exp (-τ * t) := by positivity
        linarith
      exact hlt1.trans_le hmain
    · simp only [zero_mul, zero_add] at hVt
      by_cases hc_zero : c = 0
      · subst hc_zero
        simp only [zero_div, zero_mul] at hVt
        exact hVt.trans_lt hr
      · have _hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_zero)
        have hlt1 : V_t < (0 + c / τ) * Real.exp (-τ * t) + c / τ := by
          have hpos_term : 0 < 2 * (c / τ) * Real.exp (-τ * t) := by positivity
          linarith
        exact hlt1.trans_le hmain

end BarrierDecay

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

private lemma diagonal_posDef_of_pos {n : Type*} [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d).PosDef :=
  Matrix.PosDef.diagonal hd

/-- **Non-vacuity witness (`Fin 2`)**: concrete `2 × 2` plant `(A, B, D)`, feedback `K`, `P = 2 I`,
and sector box `[1, 2]²` where vertex LMIs hold via Schur complement, transferring negative
definiteness of `diagFeedbackLMI` to interior point `![5 / 4, 7 / 4]`. -/
theorem exists_diagFeedbackLMI_fin2_witness :
    ∃ (A B K D P : Matrix (Fin 2) (Fin 2) ℝ) (τ χ : ℝ) (a b d : Fin 2 → ℝ),
      P.IsSymm ∧ 0 < τ ∧ 0 < χ ∧ (∀ i, a i < b i) ∧ (∀ i, d i ∈ Icc (a i) (b i)) ∧
      (∀ v ∈ Optimization.boxVertices a b, (-(diagFeedbackLMI A B K D P τ χ v)).PosDef) ∧
      (-(diagFeedbackLMI A B K D P τ χ d)).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := -1
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let τ : ℝ := 1
  let χ : ℝ := 4
  let a : Fin 2 → ℝ := fun _ ↦ 1
  let b : Fin 2 → ℝ := fun _ ↦ 2
  let d : Fin 2 → ℝ := ![5 / 4, 7 / 4]
  have hP_symm : P.IsSymm := by
    ext i j
    simp [P, Matrix.one_apply, eq_comm]
  have hC : (χ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [show χ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal (fun _ ↦ (4 : ℝ)) by
      ext i j; by_cases hij : i = j <;> simp [χ, hij]]
    exact diagonal_posDef_of_pos (fun _ : Fin 2 ↦ by norm_num)
  have hvert : ∀ v ∈ Optimization.boxVertices a b,
      (-(diagFeedbackLMI A B K D P τ χ v)).PosDef := by
    intro v hv
    rw [diagFeedbackLMI_def]
    have hLMI_eq :
        fromBlocks ((A + B * K * diagonal v)ᵀ * P + P * (A + B * K * diagonal v) + τ • P)
          (P * D) (P * D)ᵀ (-χ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        fromBlocks (diagonal (fun i ↦ -6 - 4 * v i)) ((2 : ℝ) • 1) ((2 : ℝ) • 1)ᵀ
          (-(χ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
      congr 1
      · ext i j
        by_cases hij : i = j
        · subst hij
          simp [A, B, K, P, τ]
          ring
        · simp [A, B, K, P, τ, hij]
      · simp [P, D]
      · simp [P, D]
      · simp
    rw [hLMI_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hC]
    have hschur : -(diagonal (fun i ↦ -6 - 4 * v i) +
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (χ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
            ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) =
        diagonal (fun i ↦ 5 + 4 * v i) := by
      have hinv : (χ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        norm_num [χ]
      rw [hinv]
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i <;> simp <;> ring
      · simp [hij]
    rw [hschur]
    refine diagonal_posDef_of_pos fun i ↦ ?_
    rcases hv i with h0 | h1
    · rw [h0]; simp [a]; norm_num
    · rw [h1]; simp [b]; norm_num
  have hd_mem : ∀ i, d i ∈ Icc (a i) (b i) := fun i ↦ by
    fin_cases i <;> simp [d, a, b] <;> norm_num
  exact ⟨A, B, K, D, P, τ, χ, a, b, d, hP_symm, one_pos, by norm_num [χ],
    fun _ ↦ by norm_num [a, b], hd_mem, hvert,
    neg_diagFeedbackLMI_posDef_of_vertices A B K D P τ χ (fun _ ↦ by norm_num [a, b]) hvert hd_mem⟩

/-- **Sharpness witness (`Fin 2`)**: dropping the lower vertex check on `[0, 2]²` can lose strict
negative definiteness: `diagFeedbackLMI` is negative definite at `[2, 2]` while failing negative
definiteness at `[0, 0]`. -/
theorem not_neg_diagFeedbackLMI_posDef_without_lower_vertex :
    ∃ (A B K D P : Matrix (Fin 2) (Fin 2) ℝ) (τ χ : ℝ),
      (-(diagFeedbackLMI A B K D P τ χ (fun _ ↦ 2))).PosDef ∧
      ¬ (-(diagFeedbackLMI A B K D P τ χ (fun _ ↦ 0))).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := -1
  let D : Matrix (Fin 2) (Fin 2) ℝ := 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let τ : ℝ := 1
  let χ : ℝ := 1
  refine ⟨A, B, K, D, P, τ, χ, ?_, ?_⟩
  · rw [diagFeedbackLMI_def]
    have hC : (χ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
      rw [show χ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal (fun _ ↦ (1 : ℝ)) by
        ext i j; by_cases hij : i = j <;> simp [χ, hij]]
      exact diagonal_posDef_of_pos (fun _ : Fin 2 ↦ one_pos)
    have hLMI_eq :
        fromBlocks ((A + B * K * diagonal (fun _ : Fin 2 ↦ (2 : ℝ)))ᵀ * P +
            P * (A + B * K * diagonal (fun _ : Fin 2 ↦ (2 : ℝ))) + τ • P)
          (P * D) (P * D)ᵀ (-χ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
          (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ (-(χ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
      congr 1
      · ext i j
        by_cases hij : i = j <;> simp [A, B, K, P, τ, hij]
        norm_num
      · simp [D]
      · simp [D]
      · simp
    rw [hLMI_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hC]
    have h1 :
        -((-1 : Matrix (Fin 2) (Fin 2) ℝ) + 0 * (χ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * 0ᵀ) =
          diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      simp [Matrix.diagonal_one]
    rw [h1]
    exact diagonal_posDef_of_pos (fun _ ↦ one_pos)
  · intro hbad
    let x : Fin 2 → ℝ := ![1, 0]
    let f : Fin 2 → ℝ := 0
    let z : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim x f
    have hz : z ≠ 0 := by
      intro h0
      have := congrFun h0 (Sum.inl 0)
      simp [z, x] at this
    have hpos := hbad.dotProduct_mulVec_pos hz
    have hneg_quad : z ⬝ᵥ (-(diagFeedbackLMI A B K D P τ χ (fun _ ↦ 0))) *ᵥ z = -3 := by
      rw [diagFeedbackLMI_def, Matrix.neg_mulVec, dotProduct_neg,
        dotProduct_fromBlocks_sumElim]
      simp [A, B, K, D, P, τ, χ, x, f, dotProduct, mulVec]
      norm_num
    rw [star_trivial z] at hpos
    linarith

end Witnesses

end Matrix
