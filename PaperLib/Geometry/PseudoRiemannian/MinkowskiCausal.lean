module

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace

/-!
# Hyperbolic 3-Space, de Sitter 3-Space, Light Cone, and Timelike Non-Orthogonality

Causal geometry of Minkowski spacetime $E_1^4$ (signature $(-, +, +, +)$) and general signature
$(1, r)$ spaces `(Fin 1 → ℝ) × (Fin r → ℝ)`:

1. The three canonical causal loci in $E_1^4$: upper-sheet hyperbolic 3-space
   `PaperLib.PseudoEuclidean.hyperbolicThreeSpace` ($H^3_+(-1)$), de Sitter 3-space
   `PaperLib.PseudoEuclidean.deSitterThreeSpace` ($S^3_1$), and the punctured light cone
   `PaperLib.PseudoEuclidean.lightCone` ($LC$), with bridges to `pseudoHypersphere`,
   `pseudoHyperbolicHypersphere`, `hyperbolicQuadric`, and `TauCeti.Manifold` causal predicates.
2. Lorentzian reversed Cauchy--Schwarz inequalities and timelike non-orthogonality for general
   `signatureBilin 1 r ℝ` on `(Fin 1 → ℝ) × (Fin r → ℝ)`, together with the
   sharp inner-product bound `≤ -1` (equality iff equal) on the upper hyperboloid sheet.
3. Specialized $E_1^4$ reversed Cauchy--Schwarz, norm inequality
   `PaperLib.PseudoEuclidean.minkowskiNorm_mul_le_abs_minkowskiInner`, future/past sign laws, and
   non-orthogonality on `hyperbolicThreeSpace`.
4. Concrete positive and sharpness witnesses separating `hyperbolicThreeSpace`,
   `deSitterThreeSpace`, and `lightCone` with respect to orthogonal pairs.

## Main definitions

- `PaperLib.PseudoEuclidean.hyperbolicThreeSpace`: upper-sheet hyperbolic 3-space $H^3_+(-1)$.
- `PaperLib.PseudoEuclidean.deSitterThreeSpace`: de Sitter 3-space $S^3_1$.
- `PaperLib.PseudoEuclidean.lightCone`: punctured light cone $LC$ at the origin.

## Main results

- `PaperLib.PseudoEuclidean.mem_hyperbolicThreeSpace_iff`,
  `PaperLib.PseudoEuclidean.mem_deSitterThreeSpace_iff`,
  `PaperLib.PseudoEuclidean.mem_lightCone_iff`,
  `PaperLib.PseudoEuclidean.hyperbolicThreeSpace_subset_pseudoHyperbolicHypersphere`,
  `PaperLib.PseudoEuclidean.isTimelikeVec_of_mem_hyperbolicThreeSpace`,
  `PaperLib.PseudoEuclidean.isSpacelikeVec_of_mem_deSitterThreeSpace`,
  `PaperLib.PseudoEuclidean.isNullVec_of_mem_lightCone`.
- `PaperLib.PseudoEuclidean.sq_spatial_lt_sq_time_of_signatureBilin_lt_zero`,
  `PaperLib.PseudoEuclidean.abs_spatial_dot_lt_abs_time_mul_of_signatureBilin_lt_zero`,
  `PaperLib.PseudoEuclidean.signatureBilin_self_mul_le_sq_of_nonpos`,
  `PaperLib.PseudoEuclidean.signatureBilin_le_neg_sqrt_of_same_sign_causal`,
  `PaperLib.PseudoEuclidean.sqrt_le_signatureBilin_of_opposite_sign_causal`,
  `PaperLib.PseudoEuclidean.abs_signatureBilin_eq_sqrt_iff_exists_smul`,
  `PaperLib.PseudoEuclidean.signatureBilin_ne_zero_of_timelike`,
  `PaperLib.PseudoEuclidean.signatureBilin_ne_zero_of_timelike_of_null`,
  `PaperLib.PseudoEuclidean.signatureBilin_lt_zero_of_future_timelike`,
  `PaperLib.PseudoEuclidean.signatureBilin_le_neg_one_of_hyperbolicUpper`,
  `PaperLib.PseudoEuclidean.signatureBilin_eq_neg_one_of_hyperbolicUpper_iff`,
  `PaperLib.PseudoEuclidean.exists_orthogonal_pair_in_deSitter`,
  `PaperLib.PseudoEuclidean.exists_orthogonal_deSitter_of_hyperbolicUpper`.
- `PaperLib.PseudoEuclidean.sq_spatial_sum_lt_sq_time_of_isTimelikeVec`,
  `PaperLib.PseudoEuclidean.abs_spatial_dot_lt_abs_time_mul_of_timelike`,
  `PaperLib.PseudoEuclidean.minkowskiInner_self_mul_le_sq_of_nonpos`,
  `PaperLib.PseudoEuclidean.minkowskiNorm_mul_le_abs_minkowskiInner`,
  `PaperLib.PseudoEuclidean.minkowskiInner_ne_zero_of_isTimelikeVec`,
  `PaperLib.PseudoEuclidean.minkowskiInner_ne_zero_of_isTimelikeVec_of_mem_lightCone`,
  `PaperLib.PseudoEuclidean.minkowskiInner_lt_zero_of_future_timelike`,
  `PaperLib.PseudoEuclidean.minkowskiInner_le_neg_one_of_mem_hyperbolicThreeSpace`,
  `PaperLib.PseudoEuclidean.minkowskiInner_eq_neg_one_of_mem_hyperbolicThreeSpace_iff`,
  `PaperLib.PseudoEuclidean.minkowskiInner_ne_zero_of_mem_hyperbolicThreeSpace`.
- `PaperLib.PseudoEuclidean.exists_mem_hyperbolicThreeSpace_and_no_orthogonal_pair`,
  `PaperLib.PseudoEuclidean.exists_orthogonal_pair_in_deSitterThreeSpace`,
  `PaperLib.PseudoEuclidean.exists_orthogonal_hyperbolicThreeSpace_deSitterThreeSpace`,
  `PaperLib.PseudoEuclidean.exists_orthogonal_pair_in_lightCone`.

## References

- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, New York, 2006.
  DOI: `10.1007/978-0-387-47322-2`.
- K. L. Duggal and A. Bejancu, *Lightlike Submanifolds of Semi-Riemannian Manifolds and
  Applications*, Springer, 1996. DOI: `10.1007/978-94-017-2089-2`.
- S.-Y. Cheng and S.-T. Yau, *Maximal Space-like Hypersurfaces in the Lorentz-Minkowski Spaces*,
  Ann. of Math. 104(3) (1976), 407--419. DOI: `10.2307/1970963`.
- P. Scott, *The Geometries of 3-Manifolds*, Bull. London Math. Soc. 15(5) (1983), 401--487.
  DOI: `10.1112/blms/15.5.401`.
-/

public section

open scoped BigOperators
open TauCeti.Manifold
open PseudoEuclidean

namespace PaperLib.PseudoEuclidean

/-! ### 1. Causal Loci in `E_1^4`: `H^3_+(-1)`, `S^3_1`, and `LC` -/

section CausalLoci

/-- Upper-sheet hyperbolic 3-space `H^3_+(-1) = {x ∈ E_1^4 | ⟨x, x⟩ = -1 ∧ 0 < x 0}`. -/
def hyperbolicThreeSpace : Set (Fin 4 → ℝ) := {x | minkowskiInner x x = -1 ∧ 0 < x 0}

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.hyperbolicThreeSpace`. -/
lemma hyperbolicThreeSpace_def :
    hyperbolicThreeSpace = {x | minkowskiInner x x = -1 ∧ 0 < x 0} := by rfl

/-- Membership characterization for `PaperLib.PseudoEuclidean.hyperbolicThreeSpace`. -/
@[grind =]
lemma mem_hyperbolicThreeSpace_iff {x : Fin 4 → ℝ} :
    x ∈ hyperbolicThreeSpace ↔ minkowskiInner x x = -1 ∧ 0 < x 0 := by rfl

/-- de Sitter 3-space `S^3_1 = pseudoHypersphere 0 1 = {x ∈ E_1^4 | ⟨x, x⟩ = 1}`. -/
def deSitterThreeSpace : Set (Fin 4 → ℝ) := pseudoHypersphere 0 1

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.deSitterThreeSpace`. -/
lemma deSitterThreeSpace_def : deSitterThreeSpace = pseudoHypersphere 0 1 := by rfl

/-- Membership characterization for `PaperLib.PseudoEuclidean.deSitterThreeSpace`. -/
@[simp, grind =]
lemma mem_deSitterThreeSpace_iff {x : Fin 4 → ℝ} :
    x ∈ deSitterThreeSpace ↔ minkowskiInner x x = 1 := by
  rw [deSitterThreeSpace_def, mem_pseudoHypersphere_iff, sub_zero, one_pow]

/-- Punctured light cone `LC = {x ∈ E_1^4 | x 0 ≠ 0 ∧ ⟨x, x⟩ = 0}` at the origin. -/
def lightCone : Set (Fin 4 → ℝ) := {x | x 0 ≠ 0 ∧ minkowskiInner x x = 0}

/-- Definitional unfolding of `PaperLib.PseudoEuclidean.lightCone`. -/
lemma lightCone_def : lightCone = {x | x 0 ≠ 0 ∧ minkowskiInner x x = 0} := by rfl

/-- Membership characterization for `PaperLib.PseudoEuclidean.lightCone`. -/
@[grind =]
lemma mem_lightCone_iff {x : Fin 4 → ℝ} :
    x ∈ lightCone ↔ x 0 ≠ 0 ∧ minkowskiInner x x = 0 := by rfl

/-- Upper-sheet hyperbolic 3-space sits inside the two-sheeted hyperboloid
`pseudoHyperbolicHypersphere 0 1`. -/
theorem hyperbolicThreeSpace_subset_pseudoHyperbolicHypersphere :
    hyperbolicThreeSpace ⊆ pseudoHyperbolicHypersphere 0 1 := by
  intro x hx
  rw [mem_pseudoHyperbolicHypersphere_iff, sub_zero, one_pow]
  exact (mem_hyperbolicThreeSpace_iff.mp hx).1

/-- A vector lies on `pseudoHyperbolicHypersphere 0 1` iff either it or its negation lies in
`hyperbolicThreeSpace`. -/
theorem mem_pseudoHyperbolicHypersphere_zero_one_iff {x : Fin 4 → ℝ} :
    x ∈ pseudoHyperbolicHypersphere 0 1 ↔
      x ∈ hyperbolicThreeSpace ∨ -x ∈ hyperbolicThreeSpace := by
  rw [mem_pseudoHyperbolicHypersphere_iff, sub_zero, one_pow]
  constructor
  · intro hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      rw [minkowskiInner_apply, h0] at hx
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · refine Or.inr ?_
      rw [mem_hyperbolicThreeSpace_iff]
      refine ⟨?_, by simp [Pi.neg_apply]; linarith⟩
      simpa only [minkowskiInner_apply, Pi.neg_apply, neg_mul, mul_neg, neg_neg] using hx
    · exact Or.inl (mem_hyperbolicThreeSpace_iff.mpr ⟨hx, hgt⟩)
  · rintro (hx | hx)
    · exact (mem_hyperbolicThreeSpace_iff.mp hx).1
    · have h := (mem_hyperbolicThreeSpace_iff.mp hx).1
      simpa only [minkowskiInner_apply, Pi.neg_apply, neg_mul, mul_neg, neg_neg] using h

/-- Every point of `hyperbolicThreeSpace` is timelike for `minkowskiBilin`. -/
theorem isTimelikeVec_of_mem_hyperbolicThreeSpace {x : Fin 4 → ℝ}
    (hx : x ∈ hyperbolicThreeSpace) : IsTimelikeVec minkowskiBilin x := by
  rw [isTimelikeVec_minkowskiBilin_iff, (mem_hyperbolicThreeSpace_iff.mp hx).1]
  norm_num

/-- Every point of `deSitterThreeSpace` is spacelike for `minkowskiBilin`. -/
theorem isSpacelikeVec_of_mem_deSitterThreeSpace {x : Fin 4 → ℝ}
    (hx : x ∈ deSitterThreeSpace) : IsSpacelikeVec minkowskiBilin x := by
  rw [isSpacelikeVec_minkowskiBilin_iff, mem_deSitterThreeSpace_iff.mp hx]
  norm_num

/-- Every point of `lightCone` is null for `minkowskiBilin`. -/
theorem isNullVec_of_mem_lightCone {x : Fin 4 → ℝ} (hx : x ∈ lightCone) :
    IsNullVec minkowskiBilin x :=
  (isNullVec_minkowskiBilin_iff x).mpr (mem_lightCone_iff.mp hx).2

/-- Every point of `lightCone` is nonzero. -/
theorem ne_zero_of_mem_lightCone {x : Fin 4 → ℝ} (hx : x ∈ lightCone) : x ≠ 0 := by
  intro h0
  exact (mem_lightCone_iff.mp hx).1 (by simp [h0])

/-- Equivalence between `x ∈ lightCone` and `x ≠ 0 ∧ minkowskiInner x x = 0`. -/
theorem mem_lightCone_iff_ne_zero {x : Fin 4 → ℝ} :
    x ∈ lightCone ↔ x ≠ 0 ∧ minkowskiInner x x = 0 := by
  rw [mem_lightCone_iff]
  refine ⟨fun ⟨hx0, hxx⟩ ↦ ⟨fun h ↦ hx0 (by simp [h]), hxx⟩, fun ⟨hx, hxx⟩ ↦ ⟨?_, hxx⟩⟩
  intro hx0
  rw [minkowskiInner_apply, hx0] at hxx
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
  have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  apply hx
  ext i
  fin_cases i <;> assumption

/-- `deSitterThreeSpace` is invariant under negation. -/
theorem neg_mem_deSitterThreeSpace_iff {x : Fin 4 → ℝ} :
    -x ∈ deSitterThreeSpace ↔ x ∈ deSitterThreeSpace := by
  simp only [mem_deSitterThreeSpace_iff, minkowskiInner_apply, Pi.neg_apply, neg_mul, mul_neg,
    neg_neg]

/-- `lightCone` is invariant under negation. -/
theorem neg_mem_lightCone_iff {x : Fin 4 → ℝ} : -x ∈ lightCone ↔ x ∈ lightCone := by
  simp only [mem_lightCone_iff, Pi.neg_apply, neg_ne_zero, minkowskiInner_apply, neg_mul, mul_neg,
    neg_neg]

/-- Upper-sheet `hyperbolicThreeSpace` is disjoint from its negation. -/
theorem neg_not_mem_hyperbolicThreeSpace {x : Fin 4 → ℝ} (hx : x ∈ hyperbolicThreeSpace) :
    -x ∉ hyperbolicThreeSpace := by
  intro hneg
  have h1 := (mem_hyperbolicThreeSpace_iff.mp hx).2
  have h2 := (mem_hyperbolicThreeSpace_iff.mp hneg).2
  simp only [Pi.neg_apply] at h2
  linarith

/-- Nonzero scalar multiplication preserves `lightCone`. -/
theorem smul_mem_lightCone_iff {c : ℝ} (hc : c ≠ 0) {x : Fin 4 → ℝ} :
    c • x ∈ lightCone ↔ x ∈ lightCone := by
  have hmul : minkowskiInner (c • x) (c • x) = c ^ 2 * minkowskiInner x x := by
    simp only [minkowskiInner_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [mem_lightCone_iff, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, hmul, mul_eq_zero]
  simp [hc]

/-- `minkowskiInner` expressed via `minkowskiSplitEquiv.symm` and `signatureBilin 1 3 ℝ`. -/
theorem minkowskiInner_eq_signatureBilin_symm (u v : Fin 4 → ℝ) :
    minkowskiInner u v =
      signatureBilin 1 3 ℝ (minkowskiSplitEquiv.symm u) (minkowskiSplitEquiv.symm v) := by
  conv_lhs =>
    rw [← minkowskiSplitEquiv.apply_symm_apply u, ← minkowskiSplitEquiv.apply_symm_apply v]
  exact minkowskiInner_minkowskiSplitEquiv _ _

/-- Bridge identifying `hyperbolicThreeSpace` with the upper sheet of `hyperbolicQuadric 1 3 (-1)`
via `minkowskiSplitEquiv`. -/
theorem minkowskiSplitEquiv_mem_hyperbolicThreeSpace_iff (p : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    minkowskiSplitEquiv p ∈ hyperbolicThreeSpace ↔
      p ∈ hyperbolicQuadric 1 3 (-1) ∧ 0 < p.1 0 := by
  rw [mem_hyperbolicThreeSpace_iff, minkowskiInner_minkowskiSplitEquiv,
    ← signatureQuad_eq_signatureBilin_self, mem_hyperbolicQuadric_iff,
    minkowskiSplitEquiv_apply, Fin.cons_zero]

/-- Bridge identifying `deSitterThreeSpace` with `hyperbolicQuadric 1 3 1` via
`minkowskiSplitEquiv`. -/
theorem minkowskiSplitEquiv_mem_deSitterThreeSpace_iff (p : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    minkowskiSplitEquiv p ∈ deSitterThreeSpace ↔ p ∈ hyperbolicQuadric 1 3 1 := by
  rw [deSitterThreeSpace_def, minkowskiSplitEquiv_mem_pseudoHypersphere_iff, one_pow]

/-- Bridge identifying `lightCone` with the nonzero-time locus of `hyperbolicQuadric 1 3 0` via
`minkowskiSplitEquiv`. -/
theorem minkowskiSplitEquiv_mem_lightCone_iff (p : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    minkowskiSplitEquiv p ∈ lightCone ↔
      p.1 0 ≠ 0 ∧ p ∈ hyperbolicQuadric 1 3 0 := by
  rw [mem_lightCone_iff, minkowskiInner_minkowskiSplitEquiv,
    ← signatureQuad_eq_signatureBilin_self, mem_hyperbolicQuadric_iff,
    minkowskiSplitEquiv_apply, Fin.cons_zero]

end CausalLoci

/-! ### 2. General Signature `(1, r)` Reversed Cauchy--Schwarz and Timelike Non-Orthogonality -/

section Signature1r

private lemma signatureBilin_one_r_apply {r : ℕ} (u v : (Fin 1 → ℝ) × (Fin r → ℝ)) :
    signatureBilin 1 r ℝ u v = -(u.1 0 * v.1 0) + ∑ j : Fin r, u.2 j * v.2 j := by
  rw [signatureBilin_apply, Fin.sum_univ_one]

private lemma signatureBilin_one_r_self {r : ℕ} (u : (Fin 1 → ℝ) × (Fin r → ℝ)) :
    signatureBilin 1 r ℝ u u = -(u.1 0 ^ 2) + ∑ j : Fin r, u.2 j ^ 2 := by
  rw [signatureBilin_one_r_apply, ← sq]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (sq (u.2 j)).symm

/-- Non-strict time-dominance for causal vectors in signature `(1, r)`:
`signatureBilin 1 r ℝ u u ≤ 0` implies `∑ j, u.2 j ^ 2 ≤ u.1 0 ^ 2`. -/
theorem sq_spatial_le_sq_time_of_signatureBilin_nonpos {r : ℕ}
    {u : (Fin 1 → ℝ) × (Fin r → ℝ)} (hu : signatureBilin 1 r ℝ u u ≤ 0) :
    (∑ j : Fin r, u.2 j ^ 2) ≤ u.1 0 ^ 2 := by
  rw [signatureBilin_one_r_self] at hu
  linarith

/-- Strict time-dominance for timelike vectors in signature `(1, r)`:
`signatureBilin 1 r ℝ u u < 0` implies `∑ j, u.2 j ^ 2 < u.1 0 ^ 2`. -/
theorem sq_spatial_lt_sq_time_of_signatureBilin_lt_zero {r : ℕ}
    {u : (Fin 1 → ℝ) × (Fin r → ℝ)} (hu : signatureBilin 1 r ℝ u u < 0) :
    (∑ j : Fin r, u.2 j ^ 2) < u.1 0 ^ 2 := by
  rw [signatureBilin_one_r_self] at hu
  linarith

/-- Every timelike vector in signature `(1, r)` has nonzero time coordinate `u.1 0 ≠ 0`. -/
theorem time_ne_zero_of_signatureBilin_lt_zero {r : ℕ}
    {u : (Fin 1 → ℝ) × (Fin r → ℝ)} (hu : signatureBilin 1 r ℝ u u < 0) : u.1 0 ≠ 0 := by
  have hsq : 0 < u.1 0 ^ 2 :=
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_spatial_lt_sq_time_of_signatureBilin_lt_zero hu)
  exact sq_pos_iff.mp hsq

/-- Spatial Cauchy--Schwarz strictly dominated by time product for two timelike vectors in
signature `(1, r)`: `|∑ j, u.2 j * v.2 j| < |u.1 0 * v.1 0|`. -/
theorem abs_spatial_dot_lt_abs_time_mul_of_signatureBilin_lt_zero {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : signatureBilin 1 r ℝ u u < 0) (hv : signatureBilin 1 r ℝ v v < 0) :
    |∑ j : Fin r, u.2 j * v.2 j| < |u.1 0 * v.1 0| := by
  have hsu : (∑ j : Fin r, u.2 j ^ 2) < u.1 0 ^ 2 :=
    sq_spatial_lt_sq_time_of_signatureBilin_lt_zero hu
  have hsv : (∑ j : Fin r, v.2 j ^ 2) < v.1 0 ^ 2 :=
    sq_spatial_lt_sq_time_of_signatureBilin_lt_zero hv
  have hsu_nn : 0 ≤ ∑ j : Fin r, u.2 j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv0_pos : 0 < v.1 0 ^ 2 := sq_pos_iff.mpr (time_ne_zero_of_signatureBilin_lt_zero hv)
  have hcs : (∑ j : Fin r, u.2 j * v.2 j) ^ 2 ≤
      (∑ j : Fin r, u.2 j ^ 2) * ∑ j : Fin r, v.2 j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 v.2
  have hlt : (∑ j : Fin r, u.2 j * v.2 j) ^ 2 < (u.1 0 * v.1 0) ^ 2 := by
    calc (∑ j : Fin r, u.2 j * v.2 j) ^ 2
        ≤ (∑ j : Fin r, u.2 j ^ 2) * ∑ j : Fin r, v.2 j ^ 2 := hcs
      _ ≤ (∑ j : Fin r, u.2 j ^ 2) * v.1 0 ^ 2 := mul_le_mul_of_nonneg_left hsv.le hsu_nn
      _ < u.1 0 ^ 2 * v.1 0 ^ 2 := mul_lt_mul_of_pos_right hsu hv0_pos
      _ = (u.1 0 * v.1 0) ^ 2 := by ring
  exact sq_lt_sq.mp hlt

/-- **Lorentzian reversed Cauchy--Schwarz inequality** in signature `(1, r)`: for any two causal
vectors (`signatureBilin 1 r ℝ u u ≤ 0` and `signatureBilin 1 r ℝ v v ≤ 0`),
`⟨u, u⟩ * ⟨v, v⟩ ≤ ⟨u, v⟩ ^ 2`. -/
theorem signatureBilin_self_mul_le_sq_of_nonpos {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : signatureBilin 1 r ℝ u u ≤ 0) (hv : signatureBilin 1 r ℝ v v ≤ 0) :
    signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v ≤ signatureBilin 1 r ℝ u v ^ 2 := by
  set su := ∑ j : Fin r, u.2 j ^ 2
  set sv := ∑ j : Fin r, v.2 j ^ 2
  set d := ∑ j : Fin r, u.2 j * v.2 j
  have hsu : su ≤ u.1 0 ^ 2 := sq_spatial_le_sq_time_of_signatureBilin_nonpos hu
  have hsv : sv ≤ v.1 0 ^ 2 := sq_spatial_le_sq_time_of_signatureBilin_nonpos hv
  have hsu_nn : 0 ≤ su := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsv_nn : 0 ≤ sv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set a := Real.sqrt su
  set b := Real.sqrt sv
  have ha : 0 ≤ a := Real.sqrt_nonneg su
  have hb : 0 ≤ b := Real.sqrt_nonneg sv
  have ha_sq : a ^ 2 = su := Real.sq_sqrt hsu_nn
  have hb_sq : b ^ 2 = sv := Real.sq_sqrt hsv_nn
  have ha_le : a ≤ |u.1 0| := by
    rw [← abs_of_nonneg ha]
    exact sq_le_sq.mp (ha_sq.symm ▸ hsu)
  have hb_le : b ≤ |v.1 0| := by
    rw [← abs_of_nonneg hb]
    exact sq_le_sq.mp (hb_sq.symm ▸ hsv)
  have hcs : d ^ 2 ≤ su * sv := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 v.2
  have hd_le : |d| ≤ a * b := by
    rw [← abs_of_nonneg (mul_nonneg ha hb)]
    refine sq_le_sq.mp ?_
    calc d ^ 2 ≤ su * sv := hcs
      _ = a ^ 2 * b ^ 2 := by rw [ha_sq, hb_sq]
      _ = (a * b) ^ 2 := by ring
  have hdiff_nn : 0 ≤ |u.1 0| * |v.1 0| - a * b :=
    sub_nonneg.mpr (mul_le_mul ha_le hb_le hb (abs_nonneg _))
  have habs_le : |u.1 0| * |v.1 0| - a * b ≤ |-(u.1 0 * v.1 0) + d| := by
    have h1 : |u.1 0 * v.1 0| - |d| ≤ |u.1 0 * v.1 0 - d| := abs_sub_abs_le_abs_sub _ _
    have h2 : |u.1 0 * v.1 0 - d| = |-(u.1 0 * v.1 0) + d| := by
      rw [← abs_neg]; congr 1; ring
    rw [abs_mul] at h1
    linarith
  have hsq1 : (|u.1 0| * |v.1 0| - a * b) ^ 2 ≤ (-(u.1 0 * v.1 0) + d) ^ 2 := by
    simpa only [sq_abs] using sq_le_sq' (by linarith) habs_le
  have hsq2 : (|u.1 0| ^ 2 - a ^ 2) * (|v.1 0| ^ 2 - b ^ 2) ≤
      (|u.1 0| * |v.1 0| - a * b) ^ 2 := by
    have halg : (|u.1 0| * |v.1 0| - a * b) ^ 2 - (|u.1 0| ^ 2 - a ^ 2) * (|v.1 0| ^ 2 - b ^ 2) =
        (|u.1 0| * b - |v.1 0| * a) ^ 2 := by ring
    linarith [sq_nonneg (|u.1 0| * b - |v.1 0| * a), halg]
  rw [signatureBilin_one_r_self, signatureBilin_one_r_self, signatureBilin_one_r_apply]
  have hlhs : (-(u.1 0 ^ 2) + su) * (-(v.1 0 ^ 2) + sv) =
      (|u.1 0| ^ 2 - a ^ 2) * (|v.1 0| ^ 2 - b ^ 2) := by
    rw [ha_sq, hb_sq, sq_abs, sq_abs]; ring
  linarith [hlhs, hsq1, hsq2]

private lemma abs_spatial_dot_le_abs_time_mul_of_nonpos {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : signatureBilin 1 r ℝ u u ≤ 0) (hv : signatureBilin 1 r ℝ v v ≤ 0) :
    |∑ j : Fin r, u.2 j * v.2 j| ≤ |u.1 0 * v.1 0| := by
  have hsu := sq_spatial_le_sq_time_of_signatureBilin_nonpos hu
  have hsv := sq_spatial_le_sq_time_of_signatureBilin_nonpos hv
  have hsu_nn : 0 ≤ ∑ j : Fin r, u.2 j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv0_nn : 0 ≤ v.1 0 ^ 2 := sq_nonneg _
  have hcs : (∑ j : Fin r, u.2 j * v.2 j) ^ 2 ≤
      (∑ j : Fin r, u.2 j ^ 2) * ∑ j : Fin r, v.2 j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 v.2
  have hle : (∑ j : Fin r, u.2 j * v.2 j) ^ 2 ≤ (u.1 0 * v.1 0) ^ 2 := by
    calc (∑ j : Fin r, u.2 j * v.2 j) ^ 2
        ≤ (∑ j : Fin r, u.2 j ^ 2) * ∑ j : Fin r, v.2 j ^ 2 := hcs
      _ ≤ (∑ j : Fin r, u.2 j ^ 2) * v.1 0 ^ 2 := mul_le_mul_of_nonneg_left hsv hsu_nn
      _ ≤ u.1 0 ^ 2 * v.1 0 ^ 2 := mul_le_mul_of_nonneg_right hsu hv0_nn
      _ = (u.1 0 * v.1 0) ^ 2 := by ring
  exact sq_le_sq.mp hle

/-- Signed **Lorentzian reversed Cauchy--Schwarz inequality** (same time orientation) in
signature `(1, r)`: for causal `u, v` with `0 < u.1 0 * v.1 0`,
`signatureBilin 1 r ℝ u v ≤ -Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v)`. -/
theorem signatureBilin_le_neg_sqrt_of_same_sign_causal {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : signatureBilin 1 r ℝ u u ≤ 0) (hv : signatureBilin 1 r ℝ v v ≤ 0)
    (huv : 0 < u.1 0 * v.1 0) :
    signatureBilin 1 r ℝ u v ≤
      -Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v) := by
  have hd := abs_spatial_dot_le_abs_time_mul_of_nonpos hu hv
  rw [abs_of_pos huv] at hd
  have hdot : ∑ j : Fin r, u.2 j * v.2 j ≤ |∑ j : Fin r, u.2 j * v.2 j| := le_abs_self _
  have hnonpos : signatureBilin 1 r ℝ u v ≤ 0 := by
    rw [signatureBilin_one_r_apply]
    linarith [hd, hdot]
  have hsqrt : Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v) ≤
      -signatureBilin 1 r ℝ u v := by
    calc Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v)
        ≤ Real.sqrt (signatureBilin 1 r ℝ u v ^ 2) :=
          Real.sqrt_le_sqrt (signatureBilin_self_mul_le_sq_of_nonpos hu hv)
      _ = |signatureBilin 1 r ℝ u v| := Real.sqrt_sq_eq_abs _
      _ = -signatureBilin 1 r ℝ u v := abs_of_nonpos hnonpos
  linarith [hsqrt]

/-- Signed **Lorentzian reversed Cauchy--Schwarz inequality** (opposite time orientation) in
signature `(1, r)`: for causal `u, v` with `u.1 0 * v.1 0 < 0`,
`Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v) ≤ signatureBilin 1 r ℝ u v`. -/
theorem sqrt_le_signatureBilin_of_opposite_sign_causal {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : signatureBilin 1 r ℝ u u ≤ 0) (hv : signatureBilin 1 r ℝ v v ≤ 0)
    (huv : u.1 0 * v.1 0 < 0) :
    Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v) ≤
      signatureBilin 1 r ℝ u v := by
  have hd := abs_spatial_dot_le_abs_time_mul_of_nonpos hu hv
  rw [abs_of_neg huv] at hd
  have hdot : -(∑ j : Fin r, u.2 j * v.2 j) ≤ |∑ j : Fin r, u.2 j * v.2 j| := neg_le_abs _
  have hnonneg : 0 ≤ signatureBilin 1 r ℝ u v := by
    rw [signatureBilin_one_r_apply]
    linarith [hd, hdot]
  calc Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v)
      ≤ Real.sqrt (signatureBilin 1 r ℝ u v ^ 2) :=
        Real.sqrt_le_sqrt (signatureBilin_self_mul_le_sq_of_nonpos hu hv)
    _ = |signatureBilin 1 r ℝ u v| := Real.sqrt_sq_eq_abs _
    _ = signatureBilin 1 r ℝ u v := abs_of_nonneg hnonneg

/-- Two timelike vectors in signature `(1, r)` with `0 < u.1 0 * v.1 0` (same time orientation)
have strictly negative pairing `signatureBilin 1 r ℝ u v < 0`. -/
theorem signatureBilin_lt_zero_of_same_sign_timelike {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : IsTimelikeVec (signatureBilin 1 r ℝ) u)
    (hv : IsTimelikeVec (signatureBilin 1 r ℝ) v)
    (huv : 0 < u.1 0 * v.1 0) : signatureBilin 1 r ℝ u v < 0 := by
  have hu' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) u).mp hu
  have hv' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) v).mp hv
  have hlt := abs_spatial_dot_lt_abs_time_mul_of_signatureBilin_lt_zero hu' hv'
  rw [abs_of_pos huv] at hlt
  have hle : ∑ j : Fin r, u.2 j * v.2 j ≤ |∑ j : Fin r, u.2 j * v.2 j| := le_abs_self _
  rw [signatureBilin_one_r_apply]
  linarith

/-- Two future-pointing timelike vectors in signature `(1, r)` (`0 < u.1 0`, `0 < v.1 0`) have
strictly negative pairing `signatureBilin 1 r ℝ u v < 0`. -/
theorem signatureBilin_lt_zero_of_future_timelike {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : IsTimelikeVec (signatureBilin 1 r ℝ) u) (hu0 : 0 < u.1 0)
    (hv : IsTimelikeVec (signatureBilin 1 r ℝ) v) (hv0 : 0 < v.1 0) :
    signatureBilin 1 r ℝ u v < 0 :=
  signatureBilin_lt_zero_of_same_sign_timelike hu hv (mul_pos hu0 hv0)

/-- Two timelike vectors in signature `(1, r)` with opposite time signs (`u.1 0 * v.1 0 < 0`) have
strictly positive pairing `0 < signatureBilin 1 r ℝ u v`. -/
theorem signatureBilin_pos_of_opposite_timelike {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : IsTimelikeVec (signatureBilin 1 r ℝ) u)
    (hv : IsTimelikeVec (signatureBilin 1 r ℝ) v)
    (huv : u.1 0 * v.1 0 < 0) : 0 < signatureBilin 1 r ℝ u v := by
  have hu' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) u).mp hu
  have hv' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) v).mp hv
  have hlt := abs_spatial_dot_lt_abs_time_mul_of_signatureBilin_lt_zero hu' hv'
  rw [abs_of_neg huv] at hlt
  have hle : -(∑ j : Fin r, u.2 j * v.2 j) ≤ |∑ j : Fin r, u.2 j * v.2 j| := neg_le_abs _
  rw [signatureBilin_one_r_apply]
  linarith

private lemma exists_smul_of_eq_sqrt_of_same_sign {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : IsTimelikeVec (signatureBilin 1 r ℝ) u)
    (hv : IsTimelikeVec (signatureBilin 1 r ℝ) v)
    (huv_pos : 0 < u.1 0 * v.1 0)
    (heq : |signatureBilin 1 r ℝ u v| =
      Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v)) :
    ∃ c : ℝ, v = c • u := by
  have hu' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) u).mp hu
  have hv' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) v).mp hv
  have hneg_uv := signatureBilin_lt_zero_of_same_sign_timelike hu hv huv_pos
  set su := ∑ j : Fin r, u.2 j ^ 2
  set sv := ∑ j : Fin r, v.2 j ^ 2
  set d := ∑ j : Fin r, u.2 j * v.2 j
  set a := Real.sqrt su
  set b := Real.sqrt sv
  have hsu_nn : 0 ≤ su := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsv_nn : 0 ≤ sv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha : 0 ≤ a := Real.sqrt_nonneg su
  have hb : 0 ≤ b := Real.sqrt_nonneg sv
  have ha_sq : a ^ 2 = su := Real.sq_sqrt hsu_nn
  have hb_sq : b ^ 2 = sv := Real.sq_sqrt hsv_nn
  have ha_le : a ≤ |u.1 0| := by
    rw [← abs_of_nonneg ha]
    exact sq_le_sq.mp (ha_sq.symm ▸ (sq_spatial_lt_sq_time_of_signatureBilin_lt_zero hu').le)
  have hb_le : b ≤ |v.1 0| := by
    rw [← abs_of_nonneg hb]
    exact sq_le_sq.mp (hb_sq.symm ▸ (sq_spatial_lt_sq_time_of_signatureBilin_lt_zero hv').le)
  have hdiff_nn : 0 ≤ u.1 0 * v.1 0 - a * b := by
    have hmul : a * b ≤ |u.1 0| * |v.1 0| := mul_le_mul ha_le hb_le hb (abs_nonneg _)
    rw [← abs_mul, abs_of_pos huv_pos] at hmul
    linarith [hmul]
  have hd_le : d ≤ a * b := by
    have hcs : d ^ 2 ≤ su * sv := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 v.2
    have hd_abs : |d| ≤ a * b := by
      rw [← abs_of_nonneg (mul_nonneg ha hb)]
      refine sq_le_sq.mp ?_
      calc d ^ 2 ≤ su * sv := hcs
        _ = a ^ 2 * b ^ 2 := by rw [ha_sq, hb_sq]
        _ = (a * b) ^ 2 := by ring
    exact le_trans (le_abs_self d) hd_abs
  have halg : (u.1 0 * v.1 0 - a * b) ^ 2 - signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v =
      (|u.1 0| * b - |v.1 0| * a) ^ 2 := by
    rw [signatureBilin_one_r_self, signatureBilin_one_r_self]
    change (u.1 0 * v.1 0 - a * b) ^ 2 - (-(u.1 0 ^ 2) + su) * (-(v.1 0 ^ 2) + sv) =
      (|u.1 0| * b - |v.1 0| * a) ^ 2
    rw [← ha_sq, ← hb_sq, sub_sq, sub_sq]
    simp only [mul_pow, sq_abs]
    have hmul : |u.1 0| * b * (|v.1 0| * a) = (u.1 0 * v.1 0) * (a * b) := by
      calc |u.1 0| * b * (|v.1 0| * a) = (|u.1 0| * |v.1 0|) * (a * b) := by ring
        _ = |u.1 0 * v.1 0| * (a * b) := by rw [abs_mul]
        _ = (u.1 0 * v.1 0) * (a * b) := by rw [abs_of_pos huv_pos]
    linarith [hmul, show (u.1 0 * v.1 0 - a * b) ^ 2 =
        (u.1 0 * v.1 0) ^ 2 - 2 * (u.1 0 * v.1 0 * (a * b)) + a ^ 2 * b ^ 2 by ring]
  have hprod_nn : 0 ≤ signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v :=
    mul_nonneg_of_nonpos_of_nonpos hu'.le hv'.le
  have hsqrt_le : Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v) ≤
      u.1 0 * v.1 0 - a * b := by
    have hsq_le :
        signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v ≤ (u.1 0 * v.1 0 - a * b) ^ 2 := by
      linarith [halg, sq_nonneg (|u.1 0| * b - |v.1 0| * a)]
    calc Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v)
        ≤ Real.sqrt ((u.1 0 * v.1 0 - a * b) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = |u.1 0 * v.1 0 - a * b| := Real.sqrt_sq_eq_abs _
      _ = u.1 0 * v.1 0 - a * b := abs_of_nonneg hdiff_nn
  have habs_val : |signatureBilin 1 r ℝ u v| = u.1 0 * v.1 0 - d := by
    rw [abs_of_neg hneg_uv, signatureBilin_one_r_apply]; ring
  have hd_eq : d = a * b := by linarith [heq, habs_val, hsqrt_le, hd_le]
  have hcross : (|u.1 0| * b - |v.1 0| * a) ^ 2 = 0 := by
    have hsq : signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v =
        (u.1 0 * v.1 0 - a * b) ^ 2 := by
      calc signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v
          = (Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v)) ^ 2 :=
            (Real.sq_sqrt hprod_nn).symm
        _ = |signatureBilin 1 r ℝ u v| ^ 2 := by rw [heq]
        _ = (u.1 0 * v.1 0 - a * b) ^ 2 := by rw [habs_val, hd_eq]
    linarith [halg, hsq]
  have hcomb_sq : ∑ j : Fin r, (u.1 0 * v.2 j - v.1 0 * u.2 j) ^ 2 = 0 := by
    have hpt : ∀ j : Fin r, (u.1 0 * v.2 j - v.1 0 * u.2 j) ^ 2 =
        u.1 0 ^ 2 * v.2 j ^ 2 - 2 * (u.1 0 * v.1 0) * (u.2 j * v.2 j) +
          v.1 0 ^ 2 * u.2 j ^ 2 := fun j ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_id : u.1 0 ^ 2 * sv - 2 * (u.1 0 * v.1 0) * d + v.1 0 ^ 2 * su =
        (|u.1 0| * b - |v.1 0| * a) ^ 2 := by
      rw [← ha_sq, ← hb_sq, sub_sq, mul_pow, mul_pow, sq_abs, sq_abs, hd_eq]
      have hmul : |u.1 0| * b * (|v.1 0| * a) = (u.1 0 * v.1 0) * (a * b) := by
        calc |u.1 0| * b * (|v.1 0| * a) = (|u.1 0| * |v.1 0|) * (a * b) := by ring
          _ = |u.1 0 * v.1 0| * (a * b) := by rw [abs_mul]
          _ = (u.1 0 * v.1 0) * (a * b) := by rw [abs_of_pos huv_pos]
      linarith [hmul]
    change u.1 0 ^ 2 * sv - 2 * (u.1 0 * v.1 0) * d + v.1 0 ^ 2 * su = 0
    rw [hsum_id, hcross]
  have hu0 : u.1 0 ≠ 0 := time_ne_zero_of_signatureBilin_lt_zero hu'
  refine ⟨v.1 0 / u.1 0, Prod.ext ?_ ?_⟩
  · ext i
    fin_cases i
    change v.1 0 = (v.1 0 / u.1 0) * u.1 0
    exact (div_mul_cancel₀ (v.1 0) hu0).symm
  · ext j
    change v.2 j = (v.1 0 / u.1 0) * u.2 j
    have hpt0 : (u.1 0 * v.2 j - v.1 0 * u.2 j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hcomb_sq j (Finset.mem_univ j)
    have hpt : u.1 0 * v.2 j = v.1 0 * u.2 j := sub_eq_zero.mp (sq_eq_zero_iff.mp hpt0)
    calc v.2 j = (u.1 0 * v.2 j) / u.1 0 := (mul_div_cancel_left₀ _ hu0).symm
      _ = (v.1 0 * u.2 j) / u.1 0 := by rw [hpt]
      _ = (v.1 0 / u.1 0) * u.2 j := by ring

/-- Equality case of the **Lorentzian reversed Cauchy--Schwarz inequality** for timelike vectors
in signature `(1, r)`:
`|signatureBilin 1 r ℝ u v| = Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v) ↔
∃ c : ℝ, v = c • u`. -/
theorem abs_signatureBilin_eq_sqrt_iff_exists_smul {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : IsTimelikeVec (signatureBilin 1 r ℝ) u)
    (hv : IsTimelikeVec (signatureBilin 1 r ℝ) v) :
    |signatureBilin 1 r ℝ u v| =
        Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ v v) ↔
      ∃ c : ℝ, v = c • u := by
  have hu' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) u).mp hu
  have hv' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) v).mp hv
  constructor
  · intro heq
    have hu0 : u.1 0 ≠ 0 := time_ne_zero_of_signatureBilin_lt_zero hu'
    have hv0 : v.1 0 ≠ 0 := time_ne_zero_of_signatureBilin_lt_zero hv'
    rcases lt_or_gt_of_ne (mul_ne_zero hu0 hv0) with huv_neg | huv_pos
    · have hself_neg : signatureBilin 1 r ℝ (-v) (-v) = signatureBilin 1 r ℝ v v := by
        rw [signatureBilin_one_r_self, signatureBilin_one_r_self]
        simp
      have hv_neg : IsTimelikeVec (signatureBilin 1 r ℝ) (-v) := by
        rw [isTimelikeVec_iff, hself_neg]
        exact hv'
      have heq_neg : |signatureBilin 1 r ℝ u (-v)| =
          Real.sqrt (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ (-v) (-v)) := by
        rw [map_neg, abs_neg, hself_neg]
        exact heq
      have huv_neg_pos : 0 < u.1 0 * (-v).1 0 := by
        change 0 < u.1 0 * (-v.1 0)
        linarith [huv_neg]
      obtain ⟨c, hc⟩ := exists_smul_of_eq_sqrt_of_same_sign hu hv_neg huv_neg_pos heq_neg
      refine ⟨-c, ?_⟩
      calc v = -(-v) := (neg_neg v).symm
        _ = -(c • u) := by rw [hc]
        _ = (-c) • u := (neg_smul c u).symm
    · exact exists_smul_of_eq_sqrt_of_same_sign hu hv huv_pos heq
  · rintro ⟨c, rfl⟩
    have hbil : signatureBilin 1 r ℝ u (c • u) = c * signatureBilin 1 r ℝ u u := by
      rw [map_smul, smul_eq_mul]
    have hbil_self : signatureBilin 1 r ℝ (c • u) (c • u) = c ^ 2 * signatureBilin 1 r ℝ u u := by
      rw [signatureBilin_one_r_self, signatureBilin_one_r_self]
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow,
        ← Finset.mul_sum]
      ring
    rw [hbil, hbil_self, abs_mul,
      show signatureBilin 1 r ℝ u u * (c ^ 2 * signatureBilin 1 r ℝ u u) =
          c ^ 2 * (signatureBilin 1 r ℝ u u * signatureBilin 1 r ℝ u u) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.sqrt_mul_self_eq_abs]

/-- **Timelike-null non-orthogonality in signature `(1, r)`**: a timelike vector cannot be
orthogonal to a nonzero null vector (`signatureBilin 1 r ℝ l l = 0` with `l.1 0 ≠ 0`). -/
theorem signatureBilin_ne_zero_of_timelike_of_null {r : ℕ}
    {u l : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : IsTimelikeVec (signatureBilin 1 r ℝ) u)
    (hl : signatureBilin 1 r ℝ l l = 0) (hl0 : l.1 0 ≠ 0) :
    signatureBilin 1 r ℝ u l ≠ 0 := by
  have hu' := (isTimelikeVec_iff (signatureBilin 1 r ℝ) u).mp hu
  have hsu := sq_spatial_lt_sq_time_of_signatureBilin_lt_zero hu'
  have hsl : ∑ j : Fin r, l.2 j ^ 2 = l.1 0 ^ 2 := by
    rw [signatureBilin_one_r_self] at hl
    linarith [hl]
  have hl0_pos : 0 < l.1 0 ^ 2 := sq_pos_iff.mpr hl0
  have hcs : (∑ j : Fin r, u.2 j * l.2 j) ^ 2 ≤
      (∑ j : Fin r, u.2 j ^ 2) * ∑ j : Fin r, l.2 j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 l.2
  have hlt_sq : (∑ j : Fin r, u.2 j * l.2 j) ^ 2 < (u.1 0 * l.1 0) ^ 2 := by
    calc (∑ j : Fin r, u.2 j * l.2 j) ^ 2
        ≤ (∑ j : Fin r, u.2 j ^ 2) * ∑ j : Fin r, l.2 j ^ 2 := hcs
      _ = (∑ j : Fin r, u.2 j ^ 2) * l.1 0 ^ 2 := by rw [hsl]
      _ < u.1 0 ^ 2 * l.1 0 ^ 2 := mul_lt_mul_of_pos_right hsu hl0_pos
      _ = (u.1 0 * l.1 0) ^ 2 := by ring
  have hlt : |∑ j : Fin r, u.2 j * l.2 j| < |u.1 0 * l.1 0| := sq_lt_sq.mp hlt_sq
  intro hzero
  rw [signatureBilin_one_r_apply] at hzero
  have heq : ∑ j : Fin r, u.2 j * l.2 j = u.1 0 * l.1 0 := by linarith [hzero]
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- **Timelike non-orthogonality in signature `(1, r)`**: no two timelike vectors can be
orthogonal under `signatureBilin 1 r ℝ`. -/
theorem signatureBilin_ne_zero_of_timelike {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : IsTimelikeVec (signatureBilin 1 r ℝ) u)
    (hv : IsTimelikeVec (signatureBilin 1 r ℝ) v) :
    signatureBilin 1 r ℝ u v ≠ 0 := by
  have hu0 : u.1 0 ≠ 0 :=
    time_ne_zero_of_signatureBilin_lt_zero ((isTimelikeVec_iff (signatureBilin 1 r ℝ) u).mp hu)
  have hv0 : v.1 0 ≠ 0 :=
    time_ne_zero_of_signatureBilin_lt_zero ((isTimelikeVec_iff (signatureBilin 1 r ℝ) v).mp hv)
  rcases lt_or_gt_of_ne (mul_ne_zero hu0 hv0) with hneg | hpos
  · exact (signatureBilin_pos_of_opposite_timelike hu hv hneg).ne'
  · exact (signatureBilin_lt_zero_of_same_sign_timelike hu hv hpos).ne

private lemma hyperbolicUpper_sq_identity {r : ℕ} {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : u ∈ hyperbolicQuadric 1 r (-1)) (hv : v ∈ hyperbolicQuadric 1 r (-1)) :
    (u.1 0 * v.1 0) ^ 2 - (1 + ∑ j : Fin r, u.2 j * v.2 j) ^ 2 =
      (∑ j : Fin r, (u.2 j - v.2 j) ^ 2) +
        ((∑ j : Fin r, u.2 j ^ 2) * (∑ j : Fin r, v.2 j ^ 2) -
          (∑ j : Fin r, u.2 j * v.2 j) ^ 2) := by
  have hu' : signatureBilin 1 r ℝ u u = -1 := by
    rw [← signatureQuad_eq_signatureBilin_self]; exact mem_hyperbolicQuadric_iff.mp hu
  have hv' : signatureBilin 1 r ℝ v v = -1 := by
    rw [← signatureQuad_eq_signatureBilin_self]; exact mem_hyperbolicQuadric_iff.mp hv
  rw [signatureBilin_one_r_self] at hu' hv'
  have hu0_sq : u.1 0 ^ 2 = 1 + ∑ j : Fin r, u.2 j ^ 2 := by linarith
  have hv0_sq : v.1 0 ^ 2 = 1 + ∑ j : Fin r, v.2 j ^ 2 := by linarith
  have hsub : ∑ j : Fin r, (u.2 j - v.2 j) ^ 2 =
      (∑ j : Fin r, u.2 j ^ 2) - 2 * (∑ j : Fin r, u.2 j * v.2 j) + ∑ j : Fin r, v.2 j ^ 2 := by
    have hpt : ∀ j : Fin r, (u.2 j - v.2 j) ^ 2 = u.2 j ^ 2 - 2 * (u.2 j * v.2 j) + v.2 j ^ 2 :=
      fun j ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsub]
  calc (u.1 0 * v.1 0) ^ 2 - (1 + ∑ j : Fin r, u.2 j * v.2 j) ^ 2
      = u.1 0 ^ 2 * v.1 0 ^ 2 - (1 + ∑ j : Fin r, u.2 j * v.2 j) ^ 2 := by ring
    _ = (1 + ∑ j : Fin r, u.2 j ^ 2) * (1 + ∑ j : Fin r, v.2 j ^ 2) -
          (1 + ∑ j : Fin r, u.2 j * v.2 j) ^ 2 := by rw [hu0_sq, hv0_sq]
    _ = _ := by ring

/-- Upper-sheet hyperboloid inner-product bound in signature `(1, r)`: any two points `u, v` in
`hyperbolicQuadric 1 r (-1)` with `0 < u.1 0` and `0 < v.1 0` satisfy
`signatureBilin 1 r ℝ u v ≤ -1`. -/
theorem signatureBilin_le_neg_one_of_hyperbolicUpper {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : u ∈ hyperbolicQuadric 1 r (-1)) (hu0 : 0 < u.1 0)
    (hv : v ∈ hyperbolicQuadric 1 r (-1)) (hv0 : 0 < v.1 0) :
    signatureBilin 1 r ℝ u v ≤ -1 := by
  have hid := hyperbolicUpper_sq_identity hu hv
  have hdiff_nn : 0 ≤ ∑ j : Fin r, (u.2 j - v.2 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_nn : 0 ≤ (∑ j : Fin r, u.2 j ^ 2) * (∑ j : Fin r, v.2 j ^ 2) -
      (∑ j : Fin r, u.2 j * v.2 j) ^ 2 :=
    sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 v.2)
  have hsq : (1 + ∑ j : Fin r, u.2 j * v.2 j) ^ 2 ≤ (u.1 0 * v.1 0) ^ 2 := by linarith
  have hmul_pos : 0 < u.1 0 * v.1 0 := mul_pos hu0 hv0
  have hle : 1 + ∑ j : Fin r, u.2 j * v.2 j ≤ u.1 0 * v.1 0 := by
    have habs := sq_le_sq.mp hsq
    rw [abs_of_pos hmul_pos] at habs
    exact le_trans (le_abs_self _) habs
  rw [signatureBilin_one_r_apply]
  linarith

/-- Equality case on the upper hyperboloid sheet in signature `(1, r)`:
`signatureBilin 1 r ℝ u v = -1 ↔ u = v`. -/
theorem signatureBilin_eq_neg_one_of_hyperbolicUpper_iff {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : u ∈ hyperbolicQuadric 1 r (-1)) (hu0 : 0 < u.1 0)
    (hv : v ∈ hyperbolicQuadric 1 r (-1)) (hv0 : 0 < v.1 0) :
    signatureBilin 1 r ℝ u v = -1 ↔ u = v := by
  constructor
  · intro heq
    rw [signatureBilin_one_r_apply] at heq
    have heq' : 1 + ∑ j : Fin r, u.2 j * v.2 j = u.1 0 * v.1 0 := by linarith
    have hid := hyperbolicUpper_sq_identity hu hv
    rw [heq', sub_self] at hid
    have hcs_nn : 0 ≤ (∑ j : Fin r, u.2 j ^ 2) * (∑ j : Fin r, v.2 j ^ 2) -
        (∑ j : Fin r, u.2 j * v.2 j) ^ 2 :=
      sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.2 v.2)
    have hsum_le : ∑ j : Fin r, (u.2 j - v.2 j) ^ 2 ≤ 0 := by linarith
    have hsum_eq : ∑ j : Fin r, (u.2 j - v.2 j) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsnd : u.2 = v.2 := by
      ext j
      have hpt : (u.2 j - v.2 j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hpt)
    have hu' : signatureBilin 1 r ℝ u u = -1 := by
      rw [← signatureQuad_eq_signatureBilin_self]; exact mem_hyperbolicQuadric_iff.mp hu
    have hv' : signatureBilin 1 r ℝ v v = -1 := by
      rw [← signatureQuad_eq_signatureBilin_self]; exact mem_hyperbolicQuadric_iff.mp hv
    rw [signatureBilin_one_r_self] at hu' hv'
    rw [hsnd] at hu'
    have hsq : u.1 0 ^ 2 = v.1 0 ^ 2 := by linarith
    have hfst0 : u.1 0 = v.1 0 := (sq_eq_sq₀ hu0.le hv0.le).mp hsq
    have hfst : u.1 = v.1 := by
      ext i
      fin_cases i
      exact hfst0
    exact Prod.ext hfst hsnd
  · rintro rfl
    rw [← signatureQuad_eq_signatureBilin_self]
    exact mem_hyperbolicQuadric_iff.mp hu

/-- Any two points on the upper hyperboloid sheet in signature `(1, r)` are non-orthogonal. -/
theorem signatureBilin_ne_zero_of_hyperbolicUpper {r : ℕ}
    {u v : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : u ∈ hyperbolicQuadric 1 r (-1)) (hu0 : 0 < u.1 0)
    (hv : v ∈ hyperbolicQuadric 1 r (-1)) (hv0 : 0 < v.1 0) :
    signatureBilin 1 r ℝ u v ≠ 0 := by
  have hle := signatureBilin_le_neg_one_of_hyperbolicUpper hu hu0 hv hv0
  linarith

/-- Whenever `2 ≤ r`, de Sitter space `hyperbolicQuadric 1 r 1` admits a pair of distinct
orthogonal vectors. -/
theorem exists_orthogonal_pair_in_deSitter {r : ℕ} (hr : 2 ≤ r) :
    ∃ u v : (Fin 1 → ℝ) × (Fin r → ℝ),
      u ∈ hyperbolicQuadric 1 r 1 ∧ v ∈ hyperbolicQuadric 1 r 1 ∧ u ≠ v ∧
        signatureBilin 1 r ℝ u v = 0 := by
  let j0 : Fin r := ⟨0, by omega⟩
  let j1 : Fin r := ⟨1, by omega⟩
  have hne : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  refine ⟨(0, Pi.single j0 (1 : ℝ)), (0, Pi.single j1 (1 : ℝ)), ?_, ?_, ?_, ?_⟩
  · rw [mem_hyperbolicQuadric_iff, signatureQuad_eq_signatureBilin_self,
      signatureBilin_inr_piSingle]
    simp
  · rw [mem_hyperbolicQuadric_iff, signatureQuad_eq_signatureBilin_self,
      signatureBilin_inr_piSingle]
    simp
  · intro h
    have hval := congrFun (congrArg Prod.snd h) j0
    dsimp only at hval
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    exact one_ne_zero hval
  · rw [signatureBilin_inr_piSingle]
    simp [hne.symm]

/-- Whenever `1 ≤ r`, every point `u` on the upper hyperboloid sheet `hyperbolicQuadric 1 r (-1)`
(`0 < u.1 0`) admits an orthogonal vector `v ∈ hyperbolicQuadric 1 r 1` in de Sitter space. -/
theorem exists_orthogonal_deSitter_of_hyperbolicUpper {r : ℕ} (hr : 1 ≤ r)
    {u : (Fin 1 → ℝ) × (Fin r → ℝ)}
    (hu : u ∈ hyperbolicQuadric 1 r (-1)) (_hu0 : 0 < u.1 0) :
    ∃ v ∈ hyperbolicQuadric 1 r 1, signatureBilin 1 r ℝ u v = 0 := by
  have hu' : signatureBilin 1 r ℝ u u = -1 := by
    rw [← signatureQuad_eq_signatureBilin_self]
    exact mem_hyperbolicQuadric_iff.mp hu
  rw [signatureBilin_one_r_self] at hu'
  by_cases hzero : ∑ j : Fin r, u.2 j ^ 2 = 0
  · let j0 : Fin r := ⟨0, by omega⟩
    refine ⟨(0, Pi.single j0 (1 : ℝ)), ?_, ?_⟩
    · rw [mem_hyperbolicQuadric_iff, signatureQuad_eq_signatureBilin_self,
        signatureBilin_inr_piSingle]
      simp
    · rw [signatureBilin_piSingle_inr]
      have hsq : u.2 j0 ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero j0 (Finset.mem_univ j0)
      exact sq_eq_zero_iff.mp hsq
  · set s := ∑ j : Fin r, u.2 j ^ 2
    have hs_pos : 0 < s :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hzero)
    set n := Real.sqrt s
    have hn_pos : 0 < n := Real.sqrt_pos.mpr hs_pos
    have hn_sq : n ^ 2 = s := Real.sq_sqrt hs_pos.le
    refine ⟨(fun _ ↦ n, (u.1 0 / n) • u.2), ?_, ?_⟩
    · rw [mem_hyperbolicQuadric_iff, signatureQuad_eq_signatureBilin_self,
        signatureBilin_one_r_self]
      have hsum : ∑ j : Fin r, ((u.1 0 / n) • u.2) j ^ 2 =
          (u.1 0 / n) ^ 2 * s := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, s]
      rw [hsum, div_pow, hn_sq, div_mul_cancel₀ _ hs_pos.ne']
      linarith [hu', hn_sq]
    · rw [signatureBilin_one_r_apply]
      have hsum : ∑ j : Fin r, u.2 j * ((u.1 0 / n) • u.2) j =
          (u.1 0 / n) * s := by
        have hpt : ∀ j : Fin r, u.2 j * ((u.1 0 / n) • u.2) j =
            (u.1 0 / n) * u.2 j ^ 2 := fun j ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        simp only [hpt, ← Finset.mul_sum, s]
      rw [hsum, ← hn_sq]
      field_simp [hn_pos.ne']
      ring

end Signature1r

/-! ### 3. Specialization to Minkowski 4-Space `E_1^4` -/

section Minkowski4

private lemma symm_fst_zero (u : Fin 4 → ℝ) : (minkowskiSplitEquiv.symm u).1 0 = u 0 := rfl

private lemma symm_sum_sq (u : Fin 4 → ℝ) :
    ∑ j : Fin 3, (minkowskiSplitEquiv.symm u).2 j ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [minkowskiSplitEquiv_symm_apply]
  change u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = _
  rfl

private lemma symm_sum_mul (u v : Fin 4 → ℝ) :
    ∑ j : Fin 3, (minkowskiSplitEquiv.symm u).2 j * (minkowskiSplitEquiv.symm v).2 j =
      u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [Fin.sum_univ_three]
  simp only [minkowskiSplitEquiv_symm_apply]
  change u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = _
  rfl

private lemma isTimelikeVec_symm_of_minkowskiBilin {u : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) :
    IsTimelikeVec (signatureBilin 1 3 ℝ) (minkowskiSplitEquiv.symm u) := by
  rw [isTimelikeVec_iff, ← minkowskiInner_eq_signatureBilin_symm]
  exact (isTimelikeVec_minkowskiBilin_iff u).mp hu

/-- Non-strict time-dominance for causal vectors in `E_1^4`:
`minkowskiInner u u ≤ 0` implies `u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2`. -/
theorem sq_spatial_sum_le_sq_time_of_minkowskiInner_nonpos {u : Fin 4 → ℝ}
    (hu : minkowskiInner u u ≤ 0) : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2 := by
  rw [minkowskiInner_eq_signatureBilin_symm] at hu
  have hle := sq_spatial_le_sq_time_of_signatureBilin_nonpos hu
  rwa [symm_sum_sq, symm_fst_zero] at hle

/-- Strict time-dominance for timelike vectors in `E_1^4`:
`IsTimelikeVec minkowskiBilin u` implies `u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2`. -/
theorem sq_spatial_sum_lt_sq_time_of_isTimelikeVec {u : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2 := by
  have hu' := (isTimelikeVec_minkowskiBilin_iff u).mp hu
  rw [minkowskiInner_eq_signatureBilin_symm] at hu'
  have hlt := sq_spatial_lt_sq_time_of_signatureBilin_lt_zero hu'
  rwa [symm_sum_sq, symm_fst_zero] at hlt

/-- Every timelike vector in `E_1^4` has nonzero time coordinate `u 0 ≠ 0`. -/
theorem time_ne_zero_of_isTimelikeVec {u : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) : u 0 ≠ 0 := by
  have hlt := sq_spatial_sum_lt_sq_time_of_isTimelikeVec hu
  have hsq : 0 < u 0 ^ 2 := by
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  exact sq_pos_iff.mp hsq

/-- Spatial Cauchy--Schwarz strictly dominated by time product for two timelike vectors in `E_1^4`:
`|u 1 * v 1 + u 2 * v 2 + u 3 * v 3| < |u 0 * v 0|`. -/
theorem abs_spatial_dot_lt_abs_time_mul_of_timelike {u v : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) (hv : IsTimelikeVec minkowskiBilin v) :
    |u 1 * v 1 + u 2 * v 2 + u 3 * v 3| < |u 0 * v 0| := by
  have hu' := (isTimelikeVec_iff (signatureBilin 1 3 ℝ) _).mp
    (isTimelikeVec_symm_of_minkowskiBilin hu)
  have hv' := (isTimelikeVec_iff (signatureBilin 1 3 ℝ) _).mp
    (isTimelikeVec_symm_of_minkowskiBilin hv)
  have hlt := abs_spatial_dot_lt_abs_time_mul_of_signatureBilin_lt_zero hu' hv'
  rwa [symm_sum_mul, symm_fst_zero, symm_fst_zero] at hlt

/-- **Lorentzian reversed Cauchy--Schwarz inequality** in `E_1^4`: for any `u, v` with
`minkowskiInner u u ≤ 0` and `minkowskiInner v v ≤ 0`,
`minkowskiInner u u * minkowskiInner v v ≤ minkowskiInner u v ^ 2`. -/
theorem minkowskiInner_self_mul_le_sq_of_nonpos {u v : Fin 4 → ℝ}
    (hu : minkowskiInner u u ≤ 0) (hv : minkowskiInner v v ≤ 0) :
    minkowskiInner u u * minkowskiInner v v ≤ minkowskiInner u v ^ 2 := by
  rw [minkowskiInner_eq_signatureBilin_symm u u, minkowskiInner_eq_signatureBilin_symm v v,
    minkowskiInner_eq_signatureBilin_symm u v]
  rw [minkowskiInner_eq_signatureBilin_symm] at hu hv
  exact signatureBilin_self_mul_le_sq_of_nonpos hu hv

/-- Norm form of the **Lorentzian reversed Cauchy--Schwarz inequality** in `E_1^4`:
`minkowskiNorm u * minkowskiNorm v ≤ |minkowskiInner u v|` for causal `u, v`. -/
theorem minkowskiNorm_mul_le_abs_minkowskiInner {u v : Fin 4 → ℝ}
    (hu : minkowskiInner u u ≤ 0) (hv : minkowskiInner v v ≤ 0) :
    minkowskiNorm u * minkowskiNorm v ≤ |minkowskiInner u v| := by
  have hsq : (minkowskiNorm u * minkowskiNorm v) ^ 2 ≤ minkowskiInner u v ^ 2 := by
    rw [mul_pow, minkowskiNorm_def, minkowskiNorm_def, sq_signedNorm, sq_signedNorm,
      ← minkowskiInner_def, ← minkowskiInner_def, abs_of_nonpos hu, abs_of_nonpos hv,
      neg_mul_neg]
    exact minkowskiInner_self_mul_le_sq_of_nonpos hu hv
  have habs := sq_le_sq.mp hsq
  have hnn : 0 ≤ minkowskiNorm u * minkowskiNorm v := by
    rw [minkowskiNorm_def, minkowskiNorm_def]
    exact mul_nonneg (signedNorm_nonneg _ _) (signedNorm_nonneg _ _)
  rwa [abs_of_nonneg hnn] at habs

/-- Two future-pointing timelike vectors in `E_1^4` (`0 < u 0`, `0 < v 0`) satisfy
`minkowskiInner u v < 0`. -/
theorem minkowskiInner_lt_zero_of_future_timelike {u v : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) (hu0 : 0 < u 0)
    (hv : IsTimelikeVec minkowskiBilin v) (hv0 : 0 < v 0) :
    minkowskiInner u v < 0 := by
  rw [minkowskiInner_eq_signatureBilin_symm]
  exact signatureBilin_lt_zero_of_future_timelike (isTimelikeVec_symm_of_minkowskiBilin hu) hu0
    (isTimelikeVec_symm_of_minkowskiBilin hv) hv0

/-- Two timelike vectors in `E_1^4` with opposite time signs (`u 0 * v 0 < 0`) satisfy
`0 < minkowskiInner u v`. -/
theorem minkowskiInner_pos_of_opposite_timelike {u v : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) (hv : IsTimelikeVec minkowskiBilin v)
    (huv : u 0 * v 0 < 0) : 0 < minkowskiInner u v := by
  rw [minkowskiInner_eq_signatureBilin_symm]
  exact signatureBilin_pos_of_opposite_timelike (isTimelikeVec_symm_of_minkowskiBilin hu)
    (isTimelikeVec_symm_of_minkowskiBilin hv) huv

/-- **Timelike non-orthogonality in `E_1^4`**: no two timelike vectors in `E_1^4` can be
orthogonal under `minkowskiInner`. -/
theorem minkowskiInner_ne_zero_of_isTimelikeVec {u v : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) (hv : IsTimelikeVec minkowskiBilin v) :
    minkowskiInner u v ≠ 0 := by
  rw [minkowskiInner_eq_signatureBilin_symm]
  exact signatureBilin_ne_zero_of_timelike (isTimelikeVec_symm_of_minkowskiBilin hu)
    (isTimelikeVec_symm_of_minkowskiBilin hv)

/-- **Timelike-null non-orthogonality in `E_1^4`**: no timelike vector in `E_1^4` can be
orthogonal to a vector in `lightCone`. -/
theorem minkowskiInner_ne_zero_of_isTimelikeVec_of_mem_lightCone {u l : Fin 4 → ℝ}
    (hu : IsTimelikeVec minkowskiBilin u) (hl : l ∈ lightCone) :
    minkowskiInner u l ≠ 0 := by
  rw [minkowskiInner_eq_signatureBilin_symm]
  have hlq :
      signatureBilin 1 3 ℝ (minkowskiSplitEquiv.symm l) (minkowskiSplitEquiv.symm l) = 0 := by
    rw [← minkowskiInner_eq_signatureBilin_symm]
    exact (mem_lightCone_iff.mp hl).2
  have hl0 : (minkowskiSplitEquiv.symm l).1 0 ≠ 0 := by
    rw [symm_fst_zero]
    exact (mem_lightCone_iff.mp hl).1
  exact signatureBilin_ne_zero_of_timelike_of_null
    (isTimelikeVec_symm_of_minkowskiBilin hu) hlq hl0

private lemma hyperbolicThreeSpace_to_upper {u : Fin 4 → ℝ} (hu : u ∈ hyperbolicThreeSpace) :
    minkowskiSplitEquiv.symm u ∈ hyperbolicQuadric 1 3 (-1) ∧
      0 < (minkowskiSplitEquiv.symm u).1 0 := by
  have hu' : minkowskiSplitEquiv (minkowskiSplitEquiv.symm u) ∈ hyperbolicThreeSpace := by
    simpa only [LinearEquiv.apply_symm_apply] using hu
  exact (minkowskiSplitEquiv_mem_hyperbolicThreeSpace_iff (minkowskiSplitEquiv.symm u)).mp hu'

/-- Every pair `u, v ∈ hyperbolicThreeSpace` satisfies `minkowskiInner u v ≤ -1`. -/
theorem minkowskiInner_le_neg_one_of_mem_hyperbolicThreeSpace {u v : Fin 4 → ℝ}
    (hu : u ∈ hyperbolicThreeSpace) (hv : v ∈ hyperbolicThreeSpace) :
    minkowskiInner u v ≤ -1 := by
  obtain ⟨huq, hu0⟩ := hyperbolicThreeSpace_to_upper hu
  obtain ⟨hvq, hv0⟩ := hyperbolicThreeSpace_to_upper hv
  rw [minkowskiInner_eq_signatureBilin_symm]
  exact signatureBilin_le_neg_one_of_hyperbolicUpper huq hu0 hvq hv0

/-- Equality case in `hyperbolicThreeSpace`: `minkowskiInner u v = -1 ↔ u = v`. -/
theorem minkowskiInner_eq_neg_one_of_mem_hyperbolicThreeSpace_iff {u v : Fin 4 → ℝ}
    (hu : u ∈ hyperbolicThreeSpace) (hv : v ∈ hyperbolicThreeSpace) :
    minkowskiInner u v = -1 ↔ u = v := by
  obtain ⟨huq, hu0⟩ := hyperbolicThreeSpace_to_upper hu
  obtain ⟨hvq, hv0⟩ := hyperbolicThreeSpace_to_upper hv
  rw [minkowskiInner_eq_signatureBilin_symm]
  exact (signatureBilin_eq_neg_one_of_hyperbolicUpper_iff huq hu0 hvq hv0).trans
    minkowskiSplitEquiv.symm.injective.eq_iff

/-- **Non-orthogonality on `H^3_+(-1)`**: no two vectors in `hyperbolicThreeSpace` can be
orthogonal (`minkowskiInner u v ≠ 0`). -/
theorem minkowskiInner_ne_zero_of_mem_hyperbolicThreeSpace {u v : Fin 4 → ℝ}
    (hu : u ∈ hyperbolicThreeSpace) (hv : v ∈ hyperbolicThreeSpace) :
    minkowskiInner u v ≠ 0 := by
  have hle := minkowskiInner_le_neg_one_of_mem_hyperbolicThreeSpace hu hv
  linarith

end Minkowski4

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive and negative membership witnesses for
`PaperLib.PseudoEuclidean.hyperbolicThreeSpace`. -/
theorem exists_mem_and_not_mem_hyperbolicThreeSpace :
    (∃ x : Fin 4 → ℝ, x ∈ hyperbolicThreeSpace) ∧
      (∃ x : Fin 4 → ℝ, x ∉ hyperbolicThreeSpace) := by
  refine ⟨⟨![1, 0, 0, 0], ?_⟩, ⟨![0, 1, 0, 0], ?_⟩⟩ <;>
    simp only [mem_hyperbolicThreeSpace_iff, minkowskiInner_apply] <;> norm_num

/-- Sharpness witness distinguishing `hyperbolicThreeSpace` from the two-sheeted hyperboloid
`pseudoHyperbolicHypersphere 0 1`: `![-1, 0, 0, 0]` lies on the lower sheet, not `H^3_+(-1)`. -/
theorem exists_mem_pseudoHyperbolicHypersphere_not_mem_hyperbolicThreeSpace :
    ∃ x : Fin 4 → ℝ, x ∈ pseudoHyperbolicHypersphere 0 1 ∧ x ∉ hyperbolicThreeSpace := by
  refine ⟨![-1, 0, 0, 0], ?_, ?_⟩
  · simp only [mem_pseudoHyperbolicHypersphere_iff, sub_zero, minkowskiInner_apply]; norm_num
  · simp only [mem_hyperbolicThreeSpace_iff, minkowskiInner_apply]; norm_num

/-- Positive and negative membership witnesses for
`PaperLib.PseudoEuclidean.deSitterThreeSpace`. -/
theorem exists_mem_and_not_mem_deSitterThreeSpace :
    (∃ x : Fin 4 → ℝ, x ∈ deSitterThreeSpace) ∧
      (∃ x : Fin 4 → ℝ, x ∉ deSitterThreeSpace) := by
  refine ⟨⟨![0, 1, 0, 0], ?_⟩, ⟨![1, 0, 0, 0], ?_⟩⟩ <;>
    simp only [mem_deSitterThreeSpace_iff, minkowskiInner_apply] <;> norm_num

/-- Positive and negative membership witnesses for `PaperLib.PseudoEuclidean.lightCone`, including
origin exclusion `(0 : Fin 4 → ℝ) ∉ lightCone`. -/
theorem exists_mem_and_not_mem_lightCone :
    (∃ x : Fin 4 → ℝ, x ∈ lightCone) ∧
      ((0 : Fin 4 → ℝ) ∉ lightCone) ∧
      (∃ x : Fin 4 → ℝ, x ∉ lightCone) := by
  refine ⟨⟨![1, 1, 0, 0], ?_⟩, ?_, ⟨![1, 0, 0, 0], ?_⟩⟩ <;>
    simp only [mem_lightCone_iff, minkowskiInner_apply, Pi.zero_apply, ne_eq] <;> norm_num

/-- `PaperLib.PseudoEuclidean.hyperbolicThreeSpace` is nonempty, witnessed by `![1, 0, 0, 0]`. -/
theorem hyperbolicThreeSpace_nonempty : hyperbolicThreeSpace.Nonempty :=
  ⟨![1, 0, 0, 0], by simp only [mem_hyperbolicThreeSpace_iff, minkowskiInner_apply]; norm_num⟩

/-- `PaperLib.PseudoEuclidean.hyperbolicThreeSpace` contains no orthogonal pair. -/
theorem no_orthogonal_pair_in_hyperbolicThreeSpace :
    ¬ ∃ u ∈ hyperbolicThreeSpace, ∃ v ∈ hyperbolicThreeSpace, minkowskiInner u v = 0 := by
  rintro ⟨u, hu, v, hv, huv⟩
  exact minkowskiInner_ne_zero_of_mem_hyperbolicThreeSpace hu hv huv

/-- Non-vacuity and impossibility witness for `H^3_+(-1)`: `hyperbolicThreeSpace` is nonempty yet
admits no orthogonal pair. -/
theorem exists_mem_hyperbolicThreeSpace_and_no_orthogonal_pair :
    hyperbolicThreeSpace.Nonempty ∧
      ¬ ∃ u ∈ hyperbolicThreeSpace, ∃ v ∈ hyperbolicThreeSpace, minkowskiInner u v = 0 :=
  ⟨hyperbolicThreeSpace_nonempty, no_orthogonal_pair_in_hyperbolicThreeSpace⟩

/-- Contrast witness: `deSitterThreeSpace` (`S^3_1`) DOES admit distinct orthogonal pairs,
witnessed by `![0, 1, 0, 0]` and `![0, 0, 1, 0]`. -/
theorem exists_orthogonal_pair_in_deSitterThreeSpace :
    ∃ u ∈ deSitterThreeSpace, ∃ v ∈ deSitterThreeSpace, u ≠ v ∧ minkowskiInner u v = 0 := by
  refine ⟨![0, 1, 0, 0], ?_, ![0, 0, 1, 0], ?_, ?_, ?_⟩
  · simp only [mem_deSitterThreeSpace_iff, minkowskiInner_apply]; norm_num
  · simp only [mem_deSitterThreeSpace_iff, minkowskiInner_apply]; norm_num
  · intro h; have h1 := congrFun h 1; norm_num at h1
  · simp only [minkowskiInner_apply]; norm_num

/-- Contrast witness: a timelike vector in `hyperbolicThreeSpace` (`![1, 0, 0, 0]`) and a
spacelike vector in `deSitterThreeSpace` (`![0, 1, 0, 0]`) CAN be orthogonal. -/
theorem exists_orthogonal_hyperbolicThreeSpace_deSitterThreeSpace :
    ∃ u ∈ hyperbolicThreeSpace, ∃ v ∈ deSitterThreeSpace, minkowskiInner u v = 0 := by
  refine ⟨![1, 0, 0, 0], ?_, ![0, 1, 0, 0], ?_, ?_⟩
  · simp only [mem_hyperbolicThreeSpace_iff, minkowskiInner_apply]; norm_num
  · simp only [mem_deSitterThreeSpace_iff, minkowskiInner_apply]; norm_num
  · simp only [minkowskiInner_apply]; norm_num

/-- Sharpness witness for timelike non-orthogonality: `lightCone` DOES admit orthogonal pairs
(a nonzero null vector is self-orthogonal), so timelikeness cannot be relaxed to nullity. -/
theorem exists_orthogonal_pair_in_lightCone :
    ∃ u ∈ lightCone, ∃ v ∈ lightCone, minkowskiInner u v = 0 := by
  refine ⟨![1, 1, 0, 0], ?_, ![1, 1, 0, 0], ?_, ?_⟩ <;>
    simp only [mem_lightCone_iff, minkowskiInner_apply] <;> norm_num

end Witnesses

end PaperLib.PseudoEuclidean
