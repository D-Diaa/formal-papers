module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTrigonometry

/-!
# Planar Lattice Sails, Cone Support, and Karpenkov's Continuant Reconstruction

Theory of planar integer broken lines, Lattice Length–Sine (LLS) sequences, positively oriented
sail broken lines, convex-hull cone support, and Karpenkov's coordinate reconstruction and
`SL(2, ℤ)`-uniqueness via Euler continuants.

## Main declarations

- **Broken lines and LLS sequences**: `ZLattice.IsBrokenLineLLS`, `ZLattice.isBrokenLineLLS_def`,
  `ZLattice.isBrokenLineLLS_iff`, `ZLattice.IsBrokenLineLLS.even_getElem`,
  `ZLattice.IsBrokenLineLLS.odd_getElem`, `ZLattice.IsBrokenLineLLS.unique`,
  `ZLattice.isBrokenLineLLS_map_affineEquiv`, `ZLattice.isBrokenLineLLS_map_gl`,
  `ZLattice.isBrokenLineLLS_reverse`, `ZLattice.IsBrokenLineLLS.edge_ne_of_pos`.
- **Sail broken lines and unimodular invariance**: `ZLattice.IsSailBrokenLine`,
  `ZLattice.isSailBrokenLine_def`, `ZLattice.isSailBrokenLine_iff`,
  `ZLattice.isSailBrokenLine_map_gl_of_det_eq_one`,
  `ZLattice.isSailBrokenLine_reverse_map_gl_of_det_eq_neg_one`,
  `ZLattice.IsSailBrokenLine.edge_ne_of_three_le`,
  `ZLattice.IsSailBrokenLine.vecDet_primitiveDir_eq_one`,
  `ZLattice.IsSailBrokenLine.primitiveDir_succ_eq`,
  `ZLattice.IsSailBrokenLine.one_le_vecDet_vertex_primitiveDir`,
  `ZLattice.isSailBrokenLine_cone_support`.
- **Canonical sail vertices and Karpenkov's reconstruction**: `ZLattice.canonicalSailVertices`,
  `ZLattice.canonicalSailVertices_def`, `ZLattice.canonicalSailVertices_length`,
  `ZLattice.canonicalSailVertices_head`, `ZLattice.canonicalSailVertices_getElem_succ`,
  `ZLattice.canonicalSailVertices_getLast`, `ZLattice.isSailBrokenLine_canonicalSailVertices`,
  `ZLattice.isBrokenLineLLS_canonicalSailVertices`,
  `ZLattice.existsUnique_gl_map_eq_canonicalSailVertices`,
  `ZLattice.exists_gl_map_eq_canonicalSailVertices`.
- **Domain-authentic witnesses**: `ZLattice.canonicalSailVertices_two_one_three_witness`,
  `ZLattice.exists_and_not_isSailBrokenLine_witness`.
-/

@[expose] public section

open scoped Affine Matrix

namespace ZLattice

/-! ### Broken Lines, LLS Sequences, and Sail Convex-Hull Support -/

/-- A planar integer broken line `V : List (Fin 2 → ℤ)` has **Lattice Length–Sine (LLS) sequence**
`l : List ℤ` if `V` has at least `2` vertices, `l` has length `2 * V.length - 3`, even entries
record edge integer lengths `intLength V[i] V[i + 1]`, and odd entries record vertex integer sines
`intSine V[i] V[i + 1] V[i + 2]`. -/
def IsBrokenLineLLS (V : List (Fin 2 → ℤ)) (l : List ℤ) : Prop :=
  2 ≤ V.length ∧ l.length = 2 * V.length - 3 ∧
    (∀ i (hi : i + 1 < V.length),
      l[2 * i]? = some (intLength V[i] V[i + 1] : ℤ)) ∧
    (∀ i (hi : i + 2 < V.length),
      l[2 * i + 1]? = some (intSine V[i] V[i + 1] V[i + 2] : ℤ))

/-- Defining equation for `ZLattice.IsBrokenLineLLS`. -/
theorem isBrokenLineLLS_def (V : List (Fin 2 → ℤ)) (l : List ℤ) :
    IsBrokenLineLLS V l =
      (2 ≤ V.length ∧ l.length = 2 * V.length - 3 ∧
        (∀ i (hi : i + 1 < V.length),
          l[2 * i]? = some (intLength V[i] V[i + 1] : ℤ)) ∧
        (∀ i (hi : i + 2 < V.length),
          l[2 * i + 1]? = some (intSine V[i] V[i + 1] V[i + 2] : ℤ))) := rfl

/-- Indexed characterization of `IsBrokenLineLLS` via `List.getElem`. -/
@[simp, grind =]
theorem isBrokenLineLLS_iff {V : List (Fin 2 → ℤ)} {l : List ℤ} :
    IsBrokenLineLLS V l ↔
      2 ≤ V.length ∧ l.length = 2 * V.length - 3 ∧
        (∀ i (hi : i + 1 < V.length) (hl : 2 * i < l.length),
          l[2 * i]'hl = (intLength V[i] V[i + 1] : ℤ)) ∧
        (∀ i (hi : i + 2 < V.length) (hl : 2 * i + 1 < l.length),
          l[2 * i + 1]'hl = (intSine V[i] V[i + 1] V[i + 2] : ℤ)) := by
  refine ⟨fun ⟨hV, hlen, he, ho⟩ ↦ ⟨hV, hlen, fun i hi hl ↦ ?_, fun i hi hl ↦ ?_⟩,
    fun ⟨hV, hlen, he, ho⟩ ↦ ⟨hV, hlen, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have h := he i hi
    rw [List.getElem?_eq_getElem hl] at h
    exact Option.some.inj h
  · have h := ho i hi
    rw [List.getElem?_eq_getElem hl] at h
    exact Option.some.inj h
  · have hl : 2 * i < l.length := by omega
    rw [List.getElem?_eq_getElem hl, he i hi hl]
  · have hl : 2 * i + 1 < l.length := by omega
    rw [List.getElem?_eq_getElem hl, ho i hi hl]

theorem IsBrokenLineLLS.even_getElem {V : List (Fin 2 → ℤ)} {l : List ℤ}
    (h : IsBrokenLineLLS V l) {i : ℕ} (hi : i + 1 < V.length)
    (hl : 2 * i < l.length := by have := h.2.1; omega) :
    l[2 * i]'hl = (intLength V[i] V[i + 1] : ℤ) :=
  (isBrokenLineLLS_iff.mp h).2.2.1 i hi hl

theorem IsBrokenLineLLS.odd_getElem {V : List (Fin 2 → ℤ)} {l : List ℤ}
    (h : IsBrokenLineLLS V l) {i : ℕ} (hi : i + 2 < V.length)
    (hl : 2 * i + 1 < l.length := by have := h.2.1; omega) :
    l[2 * i + 1]'hl = (intSine V[i] V[i + 1] V[i + 2] : ℤ) :=
  (isBrokenLineLLS_iff.mp h).2.2.2 i hi hl

theorem IsBrokenLineLLS.unique {V : List (Fin 2 → ℤ)} {l₁ l₂ : List ℤ}
    (h₁ : IsBrokenLineLLS V l₁) (h₂ : IsBrokenLineLLS V l₂) : l₁ = l₂ := by
  have hlen₁ := h₁.2.1
  have hlen₂ := h₂.2.1
  apply List.ext_getElem (hlen₁.trans hlen₂.symm)
  intro m hm₁ hm₂
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : k + 1 < V.length := by omega
    exact (h₁.even_getElem hk hm₁).trans (h₂.even_getElem hk hm₂).symm
  · have hk : k + 2 < V.length := by omega
    exact (h₁.odd_getElem hk hm₁).trans (h₂.odd_getElem hk hm₂).symm

/-- Integer affine equivalences preserve `IsBrokenLineLLS`. -/
theorem isBrokenLineLLS_map_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (V : List (Fin 2 → ℤ)) (l : List ℤ) :
    IsBrokenLineLLS (V.map f) l ↔ IsBrokenLineLLS V l := by
  simp only [isBrokenLineLLS_def, List.length_map, List.getElem_map, intLength_affineEquiv,
    intSine_affineEquiv]

/-- Unimodular matrix multiplication preserves `IsBrokenLineLLS`. -/
theorem isBrokenLineLLS_map_gl (C : GL (Fin 2) ℤ) (V : List (Fin 2 → ℤ)) (l : List ℤ) :
    IsBrokenLineLLS (V.map ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·)) l ↔ IsBrokenLineLLS V l := by
  simp only [isBrokenLineLLS_def, List.length_map, List.getElem_map, intLength_mulVec_gl,
    intSine_mulVec_gl]

private lemma isBrokenLineLLS_reverse_imp {V : List (Fin 2 → ℤ)} {l : List ℤ}
    (h : IsBrokenLineLLS V l) : IsBrokenLineLLS V.reverse l.reverse := by
  have hV := h.1
  have hlen := h.2.1
  rw [isBrokenLineLLS_iff]
  refine ⟨by simp [hV], by simp [hlen], fun i hi hl ↦ ?_, fun i hi hl ↦ ?_⟩
  · rw [List.length_reverse] at hi hl
    rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
    have hj : V.length - 2 - i + 1 < V.length := by omega
    have hidx : l.length - 1 - 2 * i = 2 * (V.length - 2 - i) := by omega
    have hv1 : V.length - 1 - (i + 1) = V.length - 2 - i := by omega
    have hv0 : V.length - 1 - i = V.length - 2 - i + 1 := by omega
    simp only [hidx, hv1, hv0]
    rw [h.even_getElem hj (by omega), intLength_comm]
  · rw [List.length_reverse] at hi hl
    rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
    have hj : V.length - 3 - i + 2 < V.length := by omega
    have hidx : l.length - 1 - (2 * i + 1) = 2 * (V.length - 3 - i) + 1 := by omega
    have hv2 : V.length - 1 - (i + 2) = V.length - 3 - i := by omega
    have hv1 : V.length - 1 - (i + 1) = V.length - 3 - i + 1 := by omega
    have hv0 : V.length - 1 - i = V.length - 3 - i + 2 := by omega
    simp only [hidx, hv2, hv1, hv0]
    rw [h.odd_getElem hj (by omega), intSine_comm]

/-- Reversing both the vertex list `V` and the LLS list `l` preserves `IsBrokenLineLLS`. -/
theorem isBrokenLineLLS_reverse (V : List (Fin 2 → ℤ)) (l : List ℤ) :
    IsBrokenLineLLS V.reverse l.reverse ↔ IsBrokenLineLLS V l :=
  ⟨fun h ↦ by simpa using isBrokenLineLLS_reverse_imp h, isBrokenLineLLS_reverse_imp⟩

/-- A planar integer broken line `V : List (Fin 2 → ℤ)` is a positively oriented **sail broken
line** if `V` has at least `2` vertices, every vertex `V[i]` is primitive, each consecutive pair
satisfies `vecDet V[i] V[i + 1] = intLength V[i] V[i + 1]`, and each interior bend is strictly
convex away from the origin (`0 < vecDet (V[i] - V[i + 1]) (V[i + 2] - V[i + 1])`). -/
def IsSailBrokenLine (V : List (Fin 2 → ℤ)) : Prop :=
  2 ≤ V.length ∧
    (∀ i (hi : i < V.length), IsPrimitiveVec V[i]) ∧
    (∀ i (hi : i + 1 < V.length),
      vecDet V[i] V[i + 1] = (intLength V[i] V[i + 1] : ℤ)) ∧
    (∀ i (hi : i + 2 < V.length),
      0 < vecDet (V[i] - V[i + 1]) (V[i + 2] - V[i + 1]))

/-- Defining equation for `ZLattice.IsSailBrokenLine`. -/
theorem isSailBrokenLine_def (V : List (Fin 2 → ℤ)) :
    IsSailBrokenLine V =
      (2 ≤ V.length ∧
        (∀ i (hi : i < V.length), IsPrimitiveVec V[i]) ∧
        (∀ i (hi : i + 1 < V.length),
          vecDet V[i] V[i + 1] = (intLength V[i] V[i + 1] : ℤ)) ∧
        (∀ i (hi : i + 2 < V.length),
          0 < vecDet (V[i] - V[i + 1]) (V[i + 2] - V[i + 1]))) := rfl

@[simp, grind =]
theorem isSailBrokenLine_iff {V : List (Fin 2 → ℤ)} :
    IsSailBrokenLine V ↔
      2 ≤ V.length ∧
        (∀ i (hi : i < V.length), IsPrimitiveVec V[i]) ∧
        (∀ i (hi : i + 1 < V.length),
          vecDet V[i] V[i + 1] = (intLength V[i] V[i + 1] : ℤ)) ∧
        (∀ i (hi : i + 2 < V.length),
          0 < vecDet (V[i] - V[i + 1]) (V[i + 2] - V[i + 1])) := Iff.rfl

private lemma isSailBrokenLine_map_gl_det_one_imp {C : GL (Fin 2) ℤ}
    (hdet : (C : Matrix (Fin 2) (Fin 2) ℤ).det = 1) {V : List (Fin 2 → ℤ)}
    (hV : IsSailBrokenLine V) :
    IsSailBrokenLine (V.map ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·)) := by
  have hlen := hV.1
  refine ⟨by simp [hlen], fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [List.length_map] at hi
    simpa using (hV.2.1 i hi).mulVec_gl C
  · rw [List.length_map] at hi
    simp only [List.getElem_map, vecDet_mulVec, hdet, one_mul, intLength_mulVec_gl]
    exact hV.2.2.1 i hi
  · rw [List.length_map] at hi
    simp only [List.getElem_map, ← Matrix.mulVec_sub, vecDet_mulVec, hdet, one_mul]
    exact hV.2.2.2 i hi

/-- Orientation-preserving unimodular transformations (`det C = 1`) preserve `IsSailBrokenLine`. -/
theorem isSailBrokenLine_map_gl_of_det_eq_one {C : GL (Fin 2) ℤ}
    (hdet : (C : Matrix (Fin 2) (Fin 2) ℤ).det = 1) (V : List (Fin 2 → ℤ)) :
    IsSailBrokenLine (V.map ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·)) ↔ IsSailBrokenLine V := by
  refine ⟨fun h ↦ ?_, isSailBrokenLine_map_gl_det_one_imp hdet⟩
  have hinv_det : ((C⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    have hmul : ((C : Matrix (Fin 2) (Fin 2) ℤ) * (C⁻¹ : GL (Fin 2) ℤ)).det = 1 := by
      rw [C.mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, hdet, one_mul] at hmul
    exact hmul
  have hmap := isSailBrokenLine_map_gl_det_one_imp hinv_det h
  simpa [List.map_map, Function.comp_def, Matrix.mulVec_mulVec] using hmap

private lemma isSailBrokenLine_reverse_map_gl_det_neg_one_imp {C : GL (Fin 2) ℤ}
    (hdet : (C : Matrix (Fin 2) (Fin 2) ℤ).det = -1) {V : List (Fin 2 → ℤ)}
    (hV : IsSailBrokenLine V) :
    IsSailBrokenLine ((V.map ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·)).reverse) := by
  have hlen := hV.1
  refine ⟨by simp [hlen], fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [List.length_reverse, List.length_map] at hi
    simp only [List.getElem_reverse, List.length_map, List.getElem_map]
    exact (hV.2.1 (V.length - 1 - i) (by omega)).mulVec_gl C
  · simp only [List.length_reverse, List.length_map] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    simp only [List.length_map, List.getElem_map, vecDet_mulVec, hdet, intLength_mulVec_gl]
    have hj : V.length - 2 - i + 1 < V.length := by omega
    have hv1 : V.length - 1 - (i + 1) = V.length - 2 - i := by omega
    have hv0 : V.length - 1 - i = V.length - 2 - i + 1 := by omega
    simp only [hv1, hv0]
    rw [vecDet_swap V[V.length - 2 - i] V[V.length - 2 - i + 1], hV.2.2.1 _ hj, intLength_comm]
    ring
  · simp only [List.length_reverse, List.length_map] at hi
    rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
    simp only [List.length_map, List.getElem_map, ← Matrix.mulVec_sub, vecDet_mulVec, hdet]
    have hj : V.length - 3 - i + 2 < V.length := by omega
    have hv2 : V.length - 1 - (i + 2) = V.length - 3 - i := by omega
    have hv1 : V.length - 1 - (i + 1) = V.length - 3 - i + 1 := by omega
    have hv0 : V.length - 1 - i = V.length - 3 - i + 2 := by omega
    simp only [hv2, hv1, hv0]
    rw [vecDet_swap (V[V.length - 3 - i] - V[V.length - 3 - i + 1])]
    linarith [hV.2.2.2 _ hj]

/-- Orientation-reversing unimodular transformations (`det C = -1`) followed by vertex reversal
preserve `IsSailBrokenLine`. -/
theorem isSailBrokenLine_reverse_map_gl_of_det_eq_neg_one {C : GL (Fin 2) ℤ}
    (hdet : (C : Matrix (Fin 2) (Fin 2) ℤ).det = -1) (V : List (Fin 2 → ℤ)) :
    IsSailBrokenLine ((V.map ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·)).reverse) ↔
      IsSailBrokenLine V := by
  refine ⟨fun h ↦ ?_, isSailBrokenLine_reverse_map_gl_det_neg_one_imp hdet⟩
  have hinv_det : ((C⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
    have hmul : ((C : Matrix (Fin 2) (Fin 2) ℤ) * (C⁻¹ : GL (Fin 2) ℤ)).det = 1 := by
      rw [C.mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, hdet] at hmul
    linarith
  have hmap := isSailBrokenLine_reverse_map_gl_det_neg_one_imp hinv_det h
  simpa [List.map_reverse, List.map_map, Function.comp_def, Matrix.mulVec_mulVec] using hmap

/-- When a sail broken line has at least `3` vertices, every edge `[V[i], V[i + 1]]` is
non-degenerate (`V[i] ≠ V[i + 1]`). -/
theorem IsSailBrokenLine.edge_ne_of_three_le {V : List (Fin 2 → ℤ)} (hV : IsSailBrokenLine V)
    (hlen : 3 ≤ V.length) {i : ℕ} (hi : i + 1 < V.length) : V[i] ≠ V[i + 1] := by
  intro heq
  by_cases hi2 : i + 2 < V.length
  · have hb := hV.2.2.2 i hi2
    rw [heq, sub_self, vecDet_zero_left] at hb
    exact lt_irrefl 0 hb
  · have hi_pos : 1 ≤ i := by omega
    have hb := hV.2.2.2 (i - 1) (by omega)
    have hidx1 : i - 1 + 1 = i := by omega
    have hidx2 : i - 1 + 2 = i + 1 := by omega
    simp only [hidx1, hidx2, ← heq, sub_self, vecDet_zero_right] at hb
    exact lt_irrefl 0 hb

/-- If a broken line `V` has an LLS sequence `l` with strictly positive entries (`∀ a ∈ l, 0 < a`),
then every edge `[V[i], V[i + 1]]` is non-degenerate (`V[i] ≠ V[i + 1]`). -/
theorem IsBrokenLineLLS.edge_ne_of_pos {V : List (Fin 2 → ℤ)} {l : List ℤ}
    (hlls : IsBrokenLineLLS V l) (hpos : ∀ a ∈ l, 0 < a) {i : ℕ} (hi : i + 1 < V.length) :
    V[i] ≠ V[i + 1] := by
  have hllen := hlls.2.1
  have hl_bound : 2 * i < l.length := by omega
  have hmem : l[2 * i]'hl_bound ∈ l := List.getElem_mem _
  have hl_pos : 0 < l[2 * i]'hl_bound := hpos _ hmem
  rw [hlls.even_getElem hi hl_bound] at hl_pos
  intro heq
  rw [heq, intLength_self, Nat.cast_zero] at hl_pos
  exact lt_irrefl 0 hl_pos

/-- On a sail broken line `V` whose edge `[V[i], V[i + 1]]` is non-degenerate (`V[i] ≠ V[i + 1]`),
both endpoints have determinant `1` against the primitive edge direction
`w := primitiveDir (V[i + 1] - V[i])`. -/
theorem IsSailBrokenLine.vecDet_primitiveDir_eq_one {V : List (Fin 2 → ℤ)}
    (hV : IsSailBrokenLine V) {i : ℕ} (hi : i + 1 < V.length) (hne : V[i] ≠ V[i + 1]) :
    vecDet V[i] (primitiveDir (V[i + 1] - V[i])) = 1 ∧
      vecDet V[i + 1] (primitiveDir (V[i + 1] - V[i])) = 1 := by
  set w := primitiveDir (V[i + 1] - V[i])
  have hd_pos : 0 < intLength V[i] V[i + 1] := intLength_pos_of_ne hne
  have hd_ne : (intLength V[i] V[i + 1] : ℤ) ≠ 0 := by positivity
  have hfact : (intLength V[i] V[i + 1] : ℤ) • w = V[i + 1] - V[i] :=
    sub_eq_intLength_smul_primitiveDir V[i] V[i + 1]
  have hdet_sub : vecDet V[i] (V[i + 1] - V[i]) = (intLength V[i] V[i + 1] : ℤ) := by
    rw [vecDet_sub_right, vecDet_self, sub_zero]
    exact hV.2.2.1 i hi
  have h1 : vecDet V[i] w = 1 := by
    rw [← hfact, vecDet_smul_right] at hdet_sub
    exact mul_left_cancel₀ hd_ne (hdet_sub.trans (mul_one _).symm)
  refine ⟨h1, ?_⟩
  have hV1 : V[i + 1] = V[i] + (intLength V[i] V[i + 1] : ℤ) • w := by
    rw [hfact, add_sub_cancel]
  rw [hV1, vecDet_add_left, vecDet_smul_left, vecDet_self, mul_zero, add_zero, h1]

/-- At any interior vertex `V[i + 1]` of a sail broken line, the primitive edge direction
`w_{i+1} := primitiveDir (V[i + 2] - V[i + 1])` decomposes as
`w_{i+1} = intSine V[i] V[i + 1] V[i + 2] • V[i + 1] + primitiveDir (V[i + 1] - V[i])`, with
`0 < intSine V[i] V[i + 1] V[i + 2]`. -/
theorem IsSailBrokenLine.primitiveDir_succ_eq {V : List (Fin 2 → ℤ)}
    (hV : IsSailBrokenLine V) {i : ℕ} (hi : i + 2 < V.length) :
    primitiveDir (V[i + 2] - V[i + 1]) =
      (intSine V[i] V[i + 1] V[i + 2] : ℤ) • V[i + 1] + primitiveDir (V[i + 1] - V[i]) ∧
      0 < intSine V[i] V[i + 1] V[i + 2] := by
  have hlen3 : 3 ≤ V.length := by omega
  have hne₀ : V[i] ≠ V[i + 1] := hV.edge_ne_of_three_le hlen3 (by omega)
  have hne₁ : V[i + 1] ≠ V[i + 2] := hV.edge_ne_of_three_le hlen3 hi
  set w₀ := primitiveDir (V[i + 1] - V[i])
  set w₁ := primitiveDir (V[i + 2] - V[i + 1])
  have hw₀ : vecDet V[i + 1] w₀ = 1 :=
    (hV.vecDet_primitiveDir_eq_one (by omega) hne₀).2
  have hw₁ : vecDet V[i + 1] w₁ = 1 :=
    (hV.vecDet_primitiveDir_eq_one hi hne₁).1
  have hcram := vecDet_smul_eq V[i + 1] w₀ w₁
  rw [hw₀, one_smul, hw₁, one_smul] at hcram
  have hbend_pos : 0 < vecDet (V[i] - V[i + 1]) (V[i + 2] - V[i + 1]) := hV.2.2.2 i hi
  have hf₀ : V[i] - V[i + 1] = -((intLength V[i] V[i + 1] : ℤ) • w₀) := by
    rw [sub_eq_intLength_smul_primitiveDir V[i] V[i + 1]]; abel
  have hf₁ : V[i + 2] - V[i + 1] = (intLength V[i + 1] V[i + 2] : ℤ) • w₁ :=
    (sub_eq_intLength_smul_primitiveDir V[i + 1] V[i + 2]).symm
  have hdet_bend : vecDet (V[i] - V[i + 1]) (V[i + 2] - V[i + 1]) =
      (intLength V[i] V[i + 1] : ℤ) * (intLength V[i + 1] V[i + 2] : ℤ) * vecDet w₁ w₀ := by
    rw [hf₀, hf₁, vecDet_neg_left, vecDet_smul_left, vecDet_smul_right, vecDet_swap w₀ w₁]
    ring
  have hprod_pos : (0 : ℤ) < (intLength V[i] V[i + 1] : ℤ) * (intLength V[i + 1] V[i + 2] : ℤ) :=
    mul_pos (Nat.cast_pos.mpr (intLength_pos_of_ne hne₀))
      (Nat.cast_pos.mpr (intLength_pos_of_ne hne₁))
  have hw₁w₀_pos : 0 < vecDet w₁ w₀ := by nlinarith
  have hsine : (intSine V[i] V[i + 1] V[i + 2] : ℤ) = vecDet w₁ w₀ := by
    rw [intSine_eq_abs_vecDet_primitiveDir hne₀ hne₁.symm]
    have hdir₀ : primitiveDir (V[i] - V[i + 1]) = -w₀ := by
      have hneg : V[i] - V[i + 1] = -(V[i + 1] - V[i]) := by abel
      rw [hneg, primitiveDir_neg]
    have hdet_eq : vecDet (primitiveDir (V[i] - V[i + 1])) w₁ = vecDet w₁ w₀ := by
      rw [hdir₀, vecDet_neg_left, vecDet_swap w₁ w₀, neg_neg]
    change (|vecDet (primitiveDir (V[i] - V[i + 1])) w₁|.toNat : ℤ) = vecDet w₁ w₀
    rw [hdet_eq, abs_of_pos hw₁w₀_pos, Int.toNat_of_nonneg hw₁w₀_pos.le]
  rw [hsine]
  exact ⟨hcram, intSine_pos_of_vecDet_ne_zero hbend_pos.ne'⟩

private lemma isSailBrokenLine_right_support {V : List (Fin 2 → ℤ)}
    (hV : IsSailBrokenLine V) (hlen3 : 3 ≤ V.length) :
    ∀ d : ℕ, ∀ m (hm : m + 1 + d < V.length),
      (0 < vecDet V[m + 1] V[m + 1 + d] ∨ d = 0) ∧
        1 ≤ vecDet V[m + 1 + d] (primitiveDir (V[m + 1] - V[m])) ∧
        (0 < d → 1 < vecDet V[m + 1 + d] (primitiveDir (V[m + 1] - V[m])))
  | 0, m, hm => by
    have h1 := (hV.vecDet_primitiveDir_eq_one hm (hV.edge_ne_of_three_le hlen3 hm)).2
    exact ⟨Or.inr rfl, by simp [h1], fun hd ↦ absurd hd (lt_irrefl 0)⟩
  | d + 1, m, hm => by
    have hm_step : m + 2 < V.length := by omega
    have hih := isSailBrokenLine_right_support hV hlen3 d (m + 1) (by omega)
    have hidx : m + 1 + (d + 1) = (m + 1) + 1 + d := by omega
    simp only [← hidx] at hih
    have hl_pos : (0 : ℤ) < (intLength V[m + 1] V[m + 2] : ℤ) :=
      Nat.cast_pos.mpr (intLength_pos_of_ne (hV.edge_ne_of_three_le hlen3 hm_step))
    have hdet_pos : 0 < vecDet V[m + 1] V[m + 1 + (d + 1)] := by
      rcases d with _ | d'
      · simpa [hV.2.2.1 (m + 1) hm_step] using hl_pos
      · have hV1_eq : V[m + 1] =
            V[m + 2] - (intLength V[m + 1] V[m + 2] : ℤ) • primitiveDir (V[m + 2] - V[m + 1]) := by
          rw [sub_eq_intLength_smul_primitiveDir]; abel
        have hrel : vecDet V[m + 1] V[m + 1 + (d' + 2)] =
            vecDet V[m + 2] V[m + 1 + (d' + 2)] +
              (intLength V[m + 1] V[m + 2] : ℤ) *
                vecDet V[m + 1 + (d' + 2)] (primitiveDir (V[m + 2] - V[m + 1])) := by
          conv_lhs => rw [hV1_eq]
          rw [vecDet_sub_left, vecDet_smul_left, vecDet_swap (primitiveDir _)]
          ring
        have hpos_ih : 0 < vecDet V[m + 2] V[m + 1 + (d' + 2)] :=
          hih.1.resolve_right (Nat.succ_ne_zero d')
        nlinarith [hih.2.1]
    obtain ⟨hw_rec, hsine_pos⟩ := hV.primitiveDir_succ_eq hm_step
    have hsine_pos_z : (0 : ℤ) < (intSine V[m] V[m + 1] V[m + 2] : ℤ) :=
      Nat.cast_pos.mpr hsine_pos
    have hwm : vecDet V[m + 1 + (d + 1)] (primitiveDir (V[m + 1] - V[m])) =
        vecDet V[m + 1 + (d + 1)] (primitiveDir (V[m + 2] - V[m + 1])) +
          (intSine V[m] V[m + 1] V[m + 2] : ℤ) * vecDet V[m + 1] V[m + 1 + (d + 1)] := by
      have hw_sub : primitiveDir (V[m + 1] - V[m]) =
          primitiveDir (V[m + 2] - V[m + 1]) - (intSine V[m] V[m + 1] V[m + 2] : ℤ) • V[m + 1] :=
        eq_sub_of_add_eq' hw_rec.symm
      rw [hw_sub, vecDet_sub_right, vecDet_smul_right, vecDet_swap V[m + 1 + (d + 1)] V[m + 1]]
      ring
    have hgt1 : 1 < vecDet V[m + 1 + (d + 1)] (primitiveDir (V[m + 1] - V[m])) := by
      nlinarith [hih.2.1]
    exact ⟨Or.inl hdet_pos, hgt1.le, fun _ ↦ hgt1⟩

/-- On any sail broken line `V` with non-degenerate edge `[V[i], V[i + 1]]`, every vertex `V[j]`
satisfies `1 ≤ vecDet V[j] (primitiveDir (V[i + 1] - V[i]))`, with strict inequality when
`j < i` or `i + 1 < j`. -/
theorem IsSailBrokenLine.one_le_vecDet_vertex_primitiveDir {V : List (Fin 2 → ℤ)}
    (hV : IsSailBrokenLine V) {i j : ℕ} (hi : i + 1 < V.length) (hj : j < V.length)
    (hne : V[i] ≠ V[i + 1]) :
    1 ≤ vecDet V[j] (primitiveDir (V[i + 1] - V[i])) ∧
      ((j < i ∨ i + 1 < j) → 1 < vecDet V[j] (primitiveDir (V[i + 1] - V[i]))) := by
  by_cases hlen2 : V.length = 2
  · have hi0 : i = 0 := by omega
    subst hi0
    obtain ⟨h0, h1⟩ := hV.vecDet_primitiveDir_eq_one hi hne
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨by simp [h0], fun h ↦ by omega⟩
    · exact ⟨by simp [h1], fun h ↦ by omega⟩
  · have hlen3 : 3 ≤ V.length := by omega
    by_cases hji : j = i
    · subst hji
      have h0 := (hV.vecDet_primitiveDir_eq_one hi hne).1
      exact ⟨by simp [h0], fun h ↦ by omega⟩
    · by_cases hji1 : i < j
      · have hj_bound : i + 1 + (j - (i + 1)) < V.length := by omega
        have hright := isSailBrokenLine_right_support hV hlen3 (j - (i + 1)) i hj_bound
        have hjeq : V[i + 1 + (j - (i + 1))] = V[j] := by congr 1; omega
        rw [hjeq] at hright
        exact ⟨hright.2.1, fun h ↦ hright.2.2 (by omega)⟩
      · have hjlt : j < i := by omega
        let J : Matrix (Fin 2) (Fin 2) ℤ :=
          Matrix.of fun r c ↦ if r = c then (if r = 0 then 1 else -1) else 0
        have hJ_det : J.det = -1 := by
          rw [Matrix.det_fin_two]; decide
        let CJ : GL (Fin 2) ℤ :=
          Matrix.GeneralLinearGroup.mk'' J (by rw [hJ_det]; exact isUnit_neg_one)
        have hCJ_det : (CJ : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := hJ_det
        let W := (V.map ((CJ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·)).reverse
        have hW : IsSailBrokenLine W :=
          (isSailBrokenLine_reverse_map_gl_of_det_eq_neg_one hCJ_det V).mpr hV
        have hW_len : W.length = V.length := by simp [W]
        have hlen3_W : 3 ≤ W.length := by omega
        have hm_bound : (V.length - 2 - i) + 1 + (i - j) < W.length := by omega
        have hright := isSailBrokenLine_right_support hW hlen3_W (i - j) (V.length - 2 - i) hm_bound
        have hgt := hright.2.2 (by omega)
        have hW_j : W[(V.length - 2 - i) + 1 + (i - j)] =
            (CJ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ V[j] := by
          have hidx : V.length - 1 - ((V.length - 2 - i) + 1 + (i - j)) = j := by omega
          simp only [W, List.getElem_reverse, List.length_map, List.getElem_map, hidx]
        have hW_m1 : W[(V.length - 2 - i) + 1] =
            (CJ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ V[i] := by
          have hidx : V.length - 1 - ((V.length - 2 - i) + 1) = i := by omega
          simp only [W, List.getElem_reverse, List.length_map, List.getElem_map, hidx]
        have hW_m : W[V.length - 2 - i] =
            (CJ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ V[i + 1] := by
          have hidx : V.length - 1 - (V.length - 2 - i) = i + 1 := by omega
          simp only [W, List.getElem_reverse, List.length_map, List.getElem_map, hidx]
        have hw_eq : primitiveDir (W[(V.length - 2 - i) + 1] - W[V.length - 2 - i]) =
            -((CJ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ primitiveDir (V[i + 1] - V[i])) := by
          rw [hW_m1, hW_m, ← Matrix.mulVec_sub, primitiveDir_mulVec_gl]
          have hsub : V[i] - V[i + 1] = -(V[i + 1] - V[i]) := by abel
          rw [hsub, primitiveDir_neg, Matrix.mulVec_neg]
        have hdet_eq :
            vecDet W[(V.length - 2 - i) + 1 + (i - j)]
              (primitiveDir (W[(V.length - 2 - i) + 1] - W[V.length - 2 - i])) =
            vecDet V[j] (primitiveDir (V[i + 1] - V[i])) := by
          rw [hW_j, hw_eq, vecDet_neg_right, vecDet_mulVec, hCJ_det]
          ring
        rw [hdet_eq] at hgt
        exact ⟨hgt.le, fun _ ↦ hgt⟩

/-- **Sail Convex-Hull / Cone Support Theorem**: for any sail broken line `V` whose edges are
non-degenerate (`∀ k, V[k] ≠ V[k + 1]`, automatic when `3 ≤ V.length` or when `V` has a positive
LLS sequence) and any edge index `i` (`i + 1 < V.length`), setting
`w := primitiveDir (V[i + 1] - V[i])`:
1. `vecDet V[i] w = 1` and `vecDet V[i + 1] w = 1`;
2. every vertex `V[j]` (`j < V.length`) satisfies `1 ≤ vecDet V[j] w` (strictly `> 1` for
   `j < i` or `i + 1 < j`);
3. every nonzero lattice point `P : Fin 2 → ℤ` in the rational nonnegative cone spanned by the
   boundary rays `V[0]` and `V[V.length - 1]` satisfies `1 ≤ vecDet P w`. -/
theorem isSailBrokenLine_cone_support {V : List (Fin 2 → ℤ)} (hV : IsSailBrokenLine V)
    (hne : ∀ k (hk : k + 1 < V.length), V[k] ≠ V[k + 1])
    {i : ℕ} (hi : i + 1 < V.length) :
    (vecDet V[i] (primitiveDir (V[i + 1] - V[i])) = 1 ∧
      vecDet V[i + 1] (primitiveDir (V[i + 1] - V[i])) = 1) ∧
    (∀ j (hj : j < V.length),
      1 ≤ vecDet V[j] (primitiveDir (V[i + 1] - V[i])) ∧
        ((j < i ∨ i + 1 < j) → 1 < vecDet V[j] (primitiveDir (V[i + 1] - V[i])))) ∧
    (∀ P : Fin 2 → ℤ, P ≠ 0 →
      (∃ α β : ℚ, 0 ≤ α ∧ 0 ≤ β ∧
        (P 0 : ℚ) = α * ((V[0]'(by omega)) 0 : ℚ) +
          β * ((V[V.length - 1]'(by omega)) 0 : ℚ) ∧
        (P 1 : ℚ) = α * ((V[0]'(by omega)) 1 : ℚ) +
          β * ((V[V.length - 1]'(by omega)) 1 : ℚ)) →
      1 ≤ vecDet P (primitiveDir (V[i + 1] - V[i]))) := by
  refine ⟨hV.vecDet_primitiveDir_eq_one hi (hne i hi),
    fun j hj ↦ hV.one_le_vecDet_vertex_primitiveDir hi hj (hne i hi), ?_⟩
  intro P hP ⟨α, β, hα, hβ, hp0, hp1⟩
  set w := primitiveDir (V[i + 1] - V[i])
  have h0_ge : (1 : ℚ) ≤ (vecDet (V[0]'(by omega)) w : ℚ) := by
    exact_mod_cast (hV.one_le_vecDet_vertex_primitiveDir hi (by omega) (hne i hi)).1
  have hlast_ge : (1 : ℚ) ≤ (vecDet (V[V.length - 1]'(by omega)) w : ℚ) := by
    exact_mod_cast (hV.one_le_vecDet_vertex_primitiveDir hi (by omega) (hne i hi)).1
  have hab_pos : 0 < α + β := by
    by_contra! hab
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    subst hα0 hβ0
    apply hP
    ext idx
    fin_cases idx
    · simp only [zero_mul, add_zero] at hp0
      exact Int.cast_eq_zero.mp hp0
    · simp only [zero_mul, add_zero] at hp1
      exact Int.cast_eq_zero.mp hp1
  have hdet_q : (vecDet P w : ℚ) =
      α * (vecDet (V[0]'(by omega)) w : ℚ) +
        β * (vecDet (V[V.length - 1]'(by omega)) w : ℚ) := by
    simp only [vecDet_def, Int.cast_sub, Int.cast_mul, hp0, hp1]
    ring
  have hpos_q : (0 : ℚ) < (vecDet P w : ℚ) := by nlinarith
  have hpos_z : 0 < vecDet P w := by exact_mod_cast hpos_q
  omega

/-! ### Canonical Sail Vertices and Karpenkov's Coordinate Reconstruction -/

/-- The **canonical sail vertex sequence** associated to an odd-length integer list `l`, starting
at `![1, 0]` and reconstructing subsequent vertices via Euler continuants of odd prefixes of `l`:
`v_{j+1} = ![K((l.take (2 * j + 1)).tail), K(l.take (2 * j + 1))]`. -/
def canonicalSailVertices (l : List ℤ) : List (Fin 2 → ℤ) :=
  ![1, 0] :: (List.range (l.length / 2 + 1)).map fun j ↦
    fun idx ↦ if idx = 0 then GenContFract.continuant ((l.take (2 * j + 1)).tail)
      else GenContFract.continuant (l.take (2 * j + 1))

/-- Defining formula for `ZLattice.canonicalSailVertices`. -/
theorem canonicalSailVertices_def (l : List ℤ) :
    canonicalSailVertices l =
      ![1, 0] :: (List.range (l.length / 2 + 1)).map fun j ↦
        fun idx ↦ if idx = 0 then GenContFract.continuant ((l.take (2 * j + 1)).tail)
          else GenContFract.continuant (l.take (2 * j + 1)) := rfl

@[simp, grind =]
theorem canonicalSailVertices_length (l : List ℤ) :
    (canonicalSailVertices l).length = l.length / 2 + 2 := by
  simp [canonicalSailVertices]

@[simp, grind =]
theorem canonicalSailVertices_head (l : List ℤ) :
    (canonicalSailVertices l)[0]'(by simp [canonicalSailVertices]) = ![1, 0] := rfl

@[simp, grind =]
theorem canonicalSailVertices_getElem_succ (l : List ℤ) {j : ℕ}
    (hj : j + 1 < (canonicalSailVertices l).length) :
    (canonicalSailVertices l)[j + 1]'hj =
      ![GenContFract.continuant ((l.take (2 * j + 1)).tail),
        GenContFract.continuant (l.take (2 * j + 1))] := by
  simp only [canonicalSailVertices, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
  ext idx
  fin_cases idx <;> rfl

/-- For any odd-length list `l`, the final vertex of `canonicalSailVertices l` equals
`![GenContFract.continuant l.tail, GenContFract.continuant l]`. -/
theorem canonicalSailVertices_getLast {l : List ℤ} (hodd : Odd l.length) :
    (canonicalSailVertices l)[(canonicalSailVertices l).length - 1]'(by simp) =
      ![GenContFract.continuant l.tail, GenContFract.continuant l] := by
  obtain ⟨k, hk⟩ := hodd
  have hlen : (canonicalSailVertices l).length = k + 2 := by
    rw [canonicalSailVertices_length, hk]; omega
  have hsub : (canonicalSailVertices l).length - 1 = k + 1 := by omega
  have hbound : k + 1 < (canonicalSailVertices l).length := by omega
  have hidx : (canonicalSailVertices l)[(canonicalSailVertices l).length - 1]'(by simp) =
      (canonicalSailVertices l)[k + 1]'hbound := by congr 1
  rw [hidx, canonicalSailVertices_getElem_succ, ← hk, List.take_length]

private def sailAuxDir (l : List ℤ) (j : ℕ) : Fin 2 → ℤ :=
  ![GenContFract.continuantMatrix (l.take (2 * j)) 1 0,
    GenContFract.continuantMatrix (l.take (2 * j)) 0 0]

private lemma canonicalSailVertices_eq_continuantMatrix_col_one (l : List ℤ) {j : ℕ}
    (hj : j + 1 < (canonicalSailVertices l).length) (hodd : Odd l.length) :
    (canonicalSailVertices l)[j]'(by omega) =
      ![GenContFract.continuantMatrix (l.take (2 * j)) 1 1,
        GenContFract.continuantMatrix (l.take (2 * j)) 0 1] := by
  cases j with
  | zero =>
    rw [canonicalSailVertices_head]
    ext idx; fin_cases idx <;> simp
  | succ m =>
    rw [canonicalSailVertices_getElem_succ]
    obtain ⟨k, hk⟩ := hodd
    rw [canonicalSailVertices_length] at hj
    have hm_bound : 2 * m + 1 < l.length := by omega
    have htake : l.take (2 * (m + 1)) = l.take (2 * m + 1) ++ [l[2 * m + 1]'hm_bound] := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem hm_bound]
      rfl
    have h2m_pos : 0 < l.length := by omega
    have htake_cons : l.take (2 * m + 1) =
        (l[0]'h2m_pos) :: (l.take (2 * m + 1)).tail := by
      have hne : l.take (2 * m + 1) ≠ [] := by
        intro hnil
        rcases List.take_eq_nil_iff.mp hnil with h0 | hl
        · omega
        · simp [hl] at h2m_pos
      conv_lhs => rw [← List.cons_head_tail hne]
      congr 1
      rw [List.head_eq_getElem_zero]
      simp
    ext idx
    fin_cases idx
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      conv_rhs => rw [htake, htake_cons, GenContFract.continuantMatrix_one_one]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [htake, GenContFract.continuantMatrix_zero_one]

private lemma canonicalSailVertices_succ_eq_continuantMatrix_col_zero (l : List ℤ) {j : ℕ}
    (hj : j + 1 < (canonicalSailVertices l).length) (hodd : Odd l.length) :
    (canonicalSailVertices l)[j + 1]'hj =
      ![GenContFract.continuantMatrix (l.take (2 * j + 1)) 1 0,
        GenContFract.continuantMatrix (l.take (2 * j + 1)) 0 0] := by
  rw [canonicalSailVertices_getElem_succ]
  obtain ⟨k, hk⟩ := hodd
  have hpos : 0 < l.length := by omega
  have htake_cons : l.take (2 * j + 1) = (l[0]'hpos) :: (l.take (2 * j + 1)).tail := by
    have hne : l.take (2 * j + 1) ≠ [] := by
      intro hnil
      rcases List.take_eq_nil_iff.mp hnil with h0 | hl
      · omega
      · simp [hl] at hpos
    conv_lhs => rw [← List.cons_head_tail hne]
    congr 1
    rw [List.head_eq_getElem_zero]
    simp
  ext idx
  fin_cases idx
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    conv_rhs => rw [htake_cons, GenContFract.continuantMatrix_one_zero]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      GenContFract.continuantMatrix_zero_zero]

private lemma vecDet_canonicalSailVertices_sailAuxDir (l : List ℤ) {j : ℕ}
    (hj : j + 1 < (canonicalSailVertices l).length) (hodd : Odd l.length) :
    vecDet ((canonicalSailVertices l)[j]'(by omega)) (sailAuxDir l j) = 1 := by
  rw [canonicalSailVertices_eq_continuantMatrix_col_one l hj hodd]
  have hdet := GenContFract.det_continuantMatrix (l.take (2 * j))
  have hlen_even : Even (l.take (2 * j)).length := by
    obtain ⟨k, hk⟩ := hodd
    rw [canonicalSailVertices_length] at hj
    rw [List.length_take, min_eq_left (by omega)]
    exact even_two_mul j
  obtain ⟨r, hr⟩ := hlen_even
  rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow] at hdet
  rw [Matrix.det_fin_two] at hdet
  simp only [sailAuxDir, vecDet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linarith

private lemma canonicalSailVertices_step_eq (l : List ℤ) {j : ℕ}
    (hj : j + 1 < (canonicalSailVertices l).length) (hodd : Odd l.length) :
    ∀ (hl : 2 * j < l.length),
      (canonicalSailVertices l)[j + 1]'hj =
        (canonicalSailVertices l)[j]'(by omega) + (l[2 * j]'hl) • sailAuxDir l j ∧
      (j + 2 < (canonicalSailVertices l).length →
        ∀ hl₁ : 2 * j + 1 < l.length,
          sailAuxDir l (j + 1) =
            (l[2 * j + 1]'hl₁) • (canonicalSailVertices l)[j + 1]'hj + sailAuxDir l j) := by
  intro hl0
  obtain ⟨k, hk⟩ := hodd
  have hM1 : GenContFract.continuantMatrix (l.take (2 * j + 1)) =
      GenContFract.continuantMatrix (l.take (2 * j)) *
        GenContFract.simpStepMatrix (l[2 * j]'hl0) := by
    have htake : l.take (2 * j + 1) = l.take (2 * j) ++ [l[2 * j]'hl0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hl0]; rfl
    rw [htake, GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_singleton]
  have hv_eq := canonicalSailVertices_succ_eq_continuantMatrix_col_zero l hj ⟨k, hk⟩
  refine ⟨?_, fun hj2 hl₁ ↦ ?_⟩
  · rw [hv_eq, canonicalSailVertices_eq_continuantMatrix_col_one l hj ⟨k, hk⟩]
    ext idx
    fin_cases idx <;>
      simp only [Fin.zero_eta, Fin.mk_one, hM1, Matrix.mul_apply, Fin.sum_univ_two, sailAuxDir,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, GenContFract.simpStepMatrix_zero_zero,
        GenContFract.simpStepMatrix_one_zero] <;>
      ring
  · have hM2 : GenContFract.continuantMatrix (l.take (2 * (j + 1))) =
        GenContFract.continuantMatrix (l.take (2 * j + 1)) *
          GenContFract.simpStepMatrix (l[2 * j + 1]'hl₁) := by
      have htake : l.take (2 * (j + 1)) = l.take (2 * j + 1) ++ [l[2 * j + 1]'hl₁] := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem hl₁]; rfl
      rw [htake, GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_singleton]
    have hw_old : sailAuxDir l j =
        ![GenContFract.continuantMatrix (l.take (2 * j + 1)) 1 1,
          GenContFract.continuantMatrix (l.take (2 * j + 1)) 0 1] := by
      ext idx
      fin_cases idx <;>
        simp [hM1, Matrix.mul_apply, Fin.sum_univ_two, sailAuxDir]
    rw [hv_eq, hw_old]
    ext idx
    fin_cases idx <;>
      simp only [Fin.zero_eta, Fin.mk_one, sailAuxDir, hM2, Matrix.mul_apply, Fin.sum_univ_two,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, GenContFract.simpStepMatrix_zero_zero,
        GenContFract.simpStepMatrix_one_zero] <;>
      ring

private lemma isPrimitiveVec_of_vecDet_eq_one {u v : Fin 2 → ℤ} (h : vecDet u v = 1) :
    IsPrimitiveVec u := by
  rw [isPrimitiveVec_iff]
  have hdvd : (Int.gcd (u 0) (u 1) : ℤ) ∣ vecDet u v := by
    rw [vecDet_def]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  rw [h] at hdvd
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd)

/-- **Canonical Sail Realization**: for any odd-length list `l : List ℤ` of strictly positive
integers (`∀ a ∈ l, 0 < a`), `canonicalSailVertices l` is a positively oriented sail broken line. -/
theorem isSailBrokenLine_canonicalSailVertices {l : List ℤ}
    (hodd : Odd l.length) (hpos : ∀ a ∈ l, 0 < a) :
    IsSailBrokenLine (canonicalSailVertices l) := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨by simp, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hj_next : j + 1 < (canonicalSailVertices l).length
    · exact isPrimitiveVec_of_vecDet_eq_one
        (vecDet_canonicalSailVertices_sailAuxDir l hj_next ⟨k, hk⟩)
    · cases j with
      | zero =>
        rw [canonicalSailVertices_head, isPrimitiveVec_iff]
        decide
      | succ m =>
        have hm_len : m + 1 < (canonicalSailVertices l).length := hj
        have hl0 : 2 * m < l.length := by rw [canonicalSailVertices_length] at hm_len; omega
        have hstep := (canonicalSailVertices_step_eq l hm_len ⟨k, hk⟩ hl0).1
        have hdet_w := vecDet_canonicalSailVertices_sailAuxDir l hm_len ⟨k, hk⟩
        apply isPrimitiveVec_of_vecDet_eq_one (v := sailAuxDir l m)
        rw [hstep, vecDet_add_left, vecDet_smul_left, vecDet_self, mul_zero, add_zero, hdet_w]
  · have hl0 : 2 * j < l.length := by rw [canonicalSailVertices_length] at hj; omega
    have ha_pos : 0 < l[2 * j]'hl0 := hpos _ (List.getElem_mem _)
    have hstep := (canonicalSailVertices_step_eq l hj ⟨k, hk⟩ hl0).1
    have hsub : (canonicalSailVertices l)[j + 1]'hj - (canonicalSailVertices l)[j]'(by omega) =
        (l[2 * j]'hl0) • sailAuxDir l j := (eq_sub_of_add_eq' hstep.symm).symm
    have hdet_w := vecDet_canonicalSailVertices_sailAuxDir l hj ⟨k, hk⟩
    have hw_prim : IsPrimitiveVec (sailAuxDir l j) := by
      apply isPrimitiveVec_of_vecDet_eq_one (v := -(canonicalSailVertices l)[j]'(by omega))
      rw [vecDet_neg_right, vecDet_swap, neg_neg, hdet_w]
    have hlen_eq : (intLength ((canonicalSailVertices l)[j]'(by omega))
        ((canonicalSailVertices l)[j + 1]'hj) : ℤ) = l[2 * j]'hl0 := by
      rw [intLength_eq_intLength_zero_sub, hsub, intLength_sub_zero]
      simp only [Pi.smul_apply, smul_eq_mul, Int.gcd_mul_left, isPrimitiveVec_iff.mp hw_prim,
        mul_one, Int.natAbs_of_nonneg ha_pos.le]
    rw [hlen_eq, hstep, vecDet_add_right, vecDet_self, zero_add, vecDet_smul_right, hdet_w, mul_one]
  · have hl0 : 2 * j < l.length := by rw [canonicalSailVertices_length] at hj; omega
    have hl1 : 2 * j + 1 < l.length := by rw [canonicalSailVertices_length] at hj; omega
    have hl2 : 2 * (j + 1) < l.length := by rw [canonicalSailVertices_length] at hj; omega
    have ha0 : 0 < l[2 * j]'hl0 := hpos _ (List.getElem_mem _)
    have ha1 : 0 < l[2 * j + 1]'hl1 := hpos _ (List.getElem_mem _)
    have ha2 : 0 < l[2 * (j + 1)]'hl2 := hpos _ (List.getElem_mem _)
    have hstep0 := canonicalSailVertices_step_eq l (by omega : j + 1 < _) ⟨k, hk⟩ hl0
    have hstep1 := canonicalSailVertices_step_eq l hj ⟨k, hk⟩ hl2
    have hsub0 : (canonicalSailVertices l)[j]'(by omega) -
        (canonicalSailVertices l)[j + 1]'(by omega) = -((l[2 * j]'hl0) • sailAuxDir l j) := by
      rw [hstep0.1]; abel
    have hsub1 : (canonicalSailVertices l)[j + 2]'hj -
        (canonicalSailVertices l)[j + 1]'(by omega) =
        (l[2 * (j + 1)]'hl2) • sailAuxDir l (j + 1) :=
      (eq_sub_of_add_eq' hstep1.1.symm).symm
    have hw_rec := hstep0.2 hj hl1
    have hdet_v1_w0 :
        vecDet ((canonicalSailVertices l)[j + 1]'(by omega)) (sailAuxDir l j) = 1 := by
      have hdet0 := vecDet_canonicalSailVertices_sailAuxDir l (by omega : j + 1 < _) ⟨k, hk⟩
      rw [hstep0.1, vecDet_add_left, vecDet_smul_left, vecDet_self, mul_zero, add_zero, hdet0]
    have hdet_b : vecDet ((canonicalSailVertices l)[j]'(by omega) -
        (canonicalSailVertices l)[j + 1]'(by omega))
        ((canonicalSailVertices l)[j + 2]'hj - (canonicalSailVertices l)[j + 1]'(by omega)) =
        (l[2 * j]'hl0) * (l[2 * j + 1]'hl1) * (l[2 * (j + 1)]'hl2) := by
      rw [hsub0, hsub1, vecDet_neg_left, vecDet_smul_left, vecDet_smul_right, hw_rec,
        vecDet_add_right, vecDet_self, add_zero, vecDet_smul_right,
        vecDet_swap ((canonicalSailVertices l)[j + 1]'(by omega)) (sailAuxDir l j), hdet_v1_w0]
      ring
    rw [hdet_b]
    exact mul_pos (mul_pos ha0 ha1) ha2

/-- **Karpenkov's Coordinate Reconstruction Theorem (2008)**: for any odd-length list `l : List ℤ`
of strictly positive integers (`∀ a ∈ l, 0 < a`), `canonicalSailVertices l` realizes `l` as its
Lattice Length–Sine sequence. -/
theorem isBrokenLineLLS_canonicalSailVertices {l : List ℤ}
    (hodd : Odd l.length) (hpos : ∀ a ∈ l, 0 < a) :
    IsBrokenLineLLS (canonicalSailVertices l) l := by
  have hsail := isSailBrokenLine_canonicalSailVertices hodd hpos
  obtain ⟨k, hk⟩ := hodd
  rw [isBrokenLineLLS_iff]
  refine ⟨by simp, by simp [hk]; omega, fun j hj hl0 ↦ ?_, fun j hj hl1 ↦ ?_⟩
  · have hstep := (canonicalSailVertices_step_eq l hj ⟨k, hk⟩ hl0).1
    have hdet_w := vecDet_canonicalSailVertices_sailAuxDir l hj ⟨k, hk⟩
    have hdet_edge := hsail.2.2.1 j hj
    have hdet_lhs : vecDet ((canonicalSailVertices l)[j]'(by omega))
        ((canonicalSailVertices l)[j + 1]'hj) = l[2 * j]'hl0 := by
      rw [hstep, vecDet_add_right, vecDet_self, zero_add, vecDet_smul_right, hdet_w, mul_one]
    exact hdet_lhs.symm.trans hdet_edge
  · have hlen3 : 3 ≤ (canonicalSailVertices l).length := by omega
    have hne0 := hsail.edge_ne_of_three_le hlen3 (by omega : j + 1 < _)
    have hne1 := hsail.edge_ne_of_three_le hlen3 hj
    have hl0 : 2 * j < l.length := by omega
    have hl2 : 2 * (j + 1) < l.length := by omega
    have ha0 : 0 < l[2 * j]'hl0 := hpos _ (List.getElem_mem _)
    have ha1 : 0 < l[2 * j + 1]'hl1 := hpos _ (List.getElem_mem _)
    have ha2 : 0 < l[2 * (j + 1)]'hl2 := hpos _ (List.getElem_mem _)
    have hstep0 := canonicalSailVertices_step_eq l (by omega : j + 1 < _) ⟨k, hk⟩ hl0
    have hstep1 := canonicalSailVertices_step_eq l hj ⟨k, hk⟩ hl2
    have hw0_prim : IsPrimitiveVec (sailAuxDir l j) := by
      apply isPrimitiveVec_of_vecDet_eq_one (v := -(canonicalSailVertices l)[j]'(by omega))
      rw [vecDet_neg_right, vecDet_swap, neg_neg]
      exact vecDet_canonicalSailVertices_sailAuxDir l (by omega) ⟨k, hk⟩
    have hw1_prim : IsPrimitiveVec (sailAuxDir l (j + 1)) := by
      apply isPrimitiveVec_of_vecDet_eq_one (v := -(canonicalSailVertices l)[j + 1]'(by omega))
      rw [vecDet_neg_right, vecDet_swap, neg_neg]
      exact vecDet_canonicalSailVertices_sailAuxDir l hj ⟨k, hk⟩
    have hdir0 : primitiveDir ((canonicalSailVertices l)[j]'(by omega) -
        (canonicalSailVertices l)[j + 1]'(by omega)) = -sailAuxDir l j := by
      have hsub : (canonicalSailVertices l)[j]'(by omega) -
          (canonicalSailVertices l)[j + 1]'(by omega) = -((l[2 * j]'hl0) • sailAuxDir l j) := by
        rw [hstep0.1]; abel
      rw [hsub, primitiveDir_neg, primitiveDir_smul_pos ha0,
        primitiveDir_eq_self_of_isPrimitiveVec hw0_prim]
    have hdir1 : primitiveDir ((canonicalSailVertices l)[j + 2]'hj -
        (canonicalSailVertices l)[j + 1]'(by omega)) = sailAuxDir l (j + 1) := by
      have hsub : (canonicalSailVertices l)[j + 2]'hj -
          (canonicalSailVertices l)[j + 1]'(by omega) =
          (l[2 * (j + 1)]'hl2) • sailAuxDir l (j + 1) :=
        (eq_sub_of_add_eq' hstep1.1.symm).symm
      rw [hsub, primitiveDir_smul_pos ha2, primitiveDir_eq_self_of_isPrimitiveVec hw1_prim]
    have hdet_v1_w0 :
        vecDet ((canonicalSailVertices l)[j + 1]'(by omega)) (sailAuxDir l j) = 1 := by
      have hdet0 := vecDet_canonicalSailVertices_sailAuxDir l (by omega : j + 1 < _) ⟨k, hk⟩
      rw [hstep0.1, vecDet_add_left, vecDet_smul_left, vecDet_self, mul_zero, add_zero, hdet0]
    have hw_rec := hstep0.2 hj hl1
    rw [intSine_eq_abs_vecDet_primitiveDir hne0 hne1.symm, hdir0, hdir1]
    have hdet_dirs : vecDet (-sailAuxDir l j) (sailAuxDir l (j + 1)) = l[2 * j + 1]'hl1 := by
      rw [hw_rec, vecDet_neg_left, vecDet_add_right, vecDet_self, add_zero, vecDet_smul_right,
        vecDet_swap ((canonicalSailVertices l)[j + 1]'(by omega)) (sailAuxDir l j), hdet_v1_w0]
      ring
    rw [hdet_dirs, abs_of_pos ha1, Int.toNat_of_nonneg ha1.le]

/-- **Uniqueness of Sail Reconstruction up to `SL(2, ℤ)`**: if `V` is a sail broken line with
odd-length positive LLS sequence `l`, then there exists a unique unimodular matrix
`C : GL (Fin 2) ℤ` with `det C = 1` mapping `V` to `canonicalSailVertices l`. -/
theorem existsUnique_gl_map_eq_canonicalSailVertices {V : List (Fin 2 → ℤ)} {l : List ℤ}
    (hV : IsSailBrokenLine V) (hlls : IsBrokenLineLLS V l)
    (hodd : Odd l.length) (hpos : ∀ a ∈ l, 0 < a) :
    ∃! C : GL (Fin 2) ℤ, (C : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      V.map ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·) = canonicalSailVertices l := by
  obtain ⟨k, hk⟩ := hodd
  have hV_len : V.length = k + 2 := by have := hV.1; have := hlls.2.1; omega
  have hne : ∀ m (hm : m + 1 < V.length), V[m] ≠ V[m + 1] :=
    fun m hm ↦ hlls.edge_ne_of_pos hpos hm
  have h01 : 0 + 1 < V.length := by omega
  set v₀ := V[0]'(by omega)
  set w₀ := primitiveDir (V[1]'h01 - v₀)
  have hdet0 : vecDet v₀ w₀ = 1 := (hV.vecDet_primitiveDir_eq_one h01 (hne 0 h01)).1
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if j = 0 then v₀ i else w₀ i
  have hM_det : M.det = 1 := by rw [← vecDet_eq_det_ofCols, hdet0]
  let B : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' M (by rw [hM_det]; exact isUnit_one)
  have hB_det : (B : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := hM_det
  have hB_inv_det : ((B⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    have hmul : ((B : Matrix (Fin 2) (Fin 2) ℤ) * (B⁻¹ : GL (Fin 2) ℤ)).det = 1 := by
      rw [B.mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, hB_det, one_mul] at hmul
    exact hmul
  have hB_e0 : (B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = v₀ := by
    ext i; fin_cases i <;> simp [B, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB_e1 : (B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = w₀ := by
    ext i; fin_cases i <;> simp [B, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hstep_ind : ∀ j (hj : j < k + 2),
      V[j]'(by omega) = (B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        ((canonicalSailVertices l)[j]'(by simp [canonicalSailVertices_length, hk]; omega)) ∧
      (∀ hj1 : j + 1 < k + 2,
        primitiveDir (V[j + 1]'(by omega) - V[j]'(by omega)) =
          (B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ sailAuxDir l j) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨?_, fun _ ↦ ?_⟩
      · simpa [canonicalSailVertices] using hB_e0.symm
      · have hw0_canon : sailAuxDir l 0 = ![0, 1] := by
          ext i; fin_cases i <;> simp [sailAuxDir]
        simpa [hw0_canon] using hB_e1.symm
    | succ m ih =>
      intro hj
      obtain ⟨ih_v, ih_w⟩ := ih (by omega)
      have hm1 : m + 1 < k + 2 := hj
      have hm_v : m + 1 < V.length := by omega
      have hm_c : m + 1 < (canonicalSailVertices l).length := by
        rw [canonicalSailVertices_length, hk]; omega
      have hl0 : 2 * m < l.length := by omega
      have hstep_c := canonicalSailVertices_step_eq l hm_c ⟨k, hk⟩ hl0
      have hV_step : V[m + 1]'hm_v =
          V[m]'(by omega) + (l[2 * m]'hl0) • primitiveDir (V[m + 1]'hm_v - V[m]'(by omega)) := by
        rw [hlls.even_getElem hm_v hl0, sub_eq_intLength_smul_primitiveDir, add_sub_cancel]
      have hv_next : V[m + 1]'hm_v =
          (B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ((canonicalSailVertices l)[m + 1]'hm_c) := by
        rw [hV_step, ih_w hm1, ih_v, hstep_c.1, Matrix.mulVec_add, Matrix.mulVec_smul]
      refine ⟨hv_next, fun hm2 ↦ ?_⟩
      have hm2_v : m + 2 < V.length := by omega
      have hm2_c : m + 2 < (canonicalSailVertices l).length := by
        rw [canonicalSailVertices_length, hk]; omega
      have hl1 : 2 * m + 1 < l.length := by omega
      have hw_V := (hV.primitiveDir_succ_eq hm2_v).1
      rw [← hlls.odd_getElem hm2_v hl1] at hw_V
      rw [hw_V, ih_w hm1, hv_next, hstep_c.2 hm2_c hl1, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hB_map : (canonicalSailVertices l).map ((B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·) = V := by
    apply List.ext_getElem
    · rw [List.length_map, canonicalSailVertices_length, hk, hV_len]; omega
    · intro j hj1 hj2
      rw [List.getElem_map]
      exact ((hstep_ind j (by omega)).1).symm
  refine ⟨B⁻¹, ⟨hB_inv_det, ?_⟩, fun C ⟨hC_det, hC_map⟩ ↦ ?_⟩
  · rw [← hB_map, List.map_map, Function.comp_def]
    simp [Matrix.mulVec_mulVec]
  · have hCB_e0 : ((C * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![1, 0] := by
      have h0 := congr_arg (fun L ↦ L[0]?) hC_map
      have hv0_eq : V[0]? = some v₀ := List.getElem?_eq_getElem (by omega)
      simp only [List.getElem?_map, hv0_eq, Option.map_some, canonicalSailVertices,
        List.getElem?_cons_zero, Option.some.injEq] at h0
      rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hB_e0, h0]
    have hCB_e1 : ((C * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![0, 1] := by
      have h1 := congr_arg (fun L ↦ L[1]?) hC_map
      have hv1_eq : V[1]? = some (V[1]'h01) := List.getElem?_eq_getElem h01
      have hc1_eq : (canonicalSailVertices l)[1]? =
          some ((canonicalSailVertices l)[1]'(by simp [canonicalSailVertices])) :=
        List.getElem?_eq_getElem (by simp [canonicalSailVertices])
      simp only [List.getElem?_map, hv1_eq, hc1_eq, Option.map_some, Option.some.injEq] at h1
      have hsub : (C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (V[1]'h01 - v₀) =
          (canonicalSailVertices l)[1]'(by simp [canonicalSailVertices]) -
            (![1, 0] : Fin 2 → ℤ) := by
        rw [Matrix.mulVec_sub, h1]
        have h0 := congr_arg (fun L ↦ L[0]?) hC_map
        have hv0_eq : V[0]? = some v₀ := List.getElem?_eq_getElem (by omega)
        simp only [List.getElem?_map, hv0_eq, Option.map_some, canonicalSailVertices,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        rw [h0]
      have hdir := congr_arg primitiveDir hsub
      rw [primitiveDir_mulVec_gl] at hdir
      have hl0_bound : 2 * 0 < l.length := by omega
      have hc1_step := (canonicalSailVertices_step_eq l
        (by simp [canonicalSailVertices] : 0 + 1 < _) ⟨k, hk⟩ hl0_bound).1
      have hc1_sub : (canonicalSailVertices l)[1]'(by simp [canonicalSailVertices]) -
          (![1, 0] : Fin 2 → ℤ) = (l[0]'(by omega)) • (![0, 1] : Fin 2 → ℤ) := by
        have hw0_canon : sailAuxDir l 0 = ![0, 1] := by
          ext i; fin_cases i <;> simp [sailAuxDir]
        have hstep' : (canonicalSailVertices l)[1]'(by simp [canonicalSailVertices]) =
            (![1, 0] : Fin 2 → ℤ) + (l[0]'(by omega)) • (![0, 1] : Fin 2 → ℤ) := by
          simpa [hw0_canon] using hc1_step
        exact (eq_sub_of_add_eq' hstep'.symm).symm
      have hl0_pos : 0 < l[0]'(by omega) := hpos _ (List.getElem_mem _)
      have he1_prim : IsPrimitiveVec ![0, 1] := by rw [isPrimitiveVec_iff]; decide
      rw [hc1_sub, primitiveDir_smul_pos hl0_pos, primitiveDir_eq_self_of_isPrimitiveVec he1_prim]
        at hdir
      rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hB_e1, hdir]
    have hCB_one : C * B = 1 := by
      ext r c
      fin_cases r <;> fin_cases c
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hCB_e0 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hCB_e1 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hCB_e0 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hCB_e1 1
    exact eq_inv_of_mul_eq_one_left hCB_one

/-- Forward-direction corollary of `existsUnique_gl_map_eq_canonicalSailVertices`. -/
theorem exists_gl_map_eq_canonicalSailVertices {V : List (Fin 2 → ℤ)} {l : List ℤ}
    (hV : IsSailBrokenLine V) (hlls : IsBrokenLineLLS V l)
    (hodd : Odd l.length) (hpos : ∀ a ∈ l, 0 < a) :
    ∃ C : GL (Fin 2) ℤ, (C : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      V.map ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·) = canonicalSailVertices l :=
  (existsUnique_gl_map_eq_canonicalSailVertices hV hlls hodd hpos).exists

/-! ### Concrete Domain-Authentic Witnesses -/

/-- Concrete verification of `canonicalSailVertices [2, 1, 3] = [![1, 0], ![1, 2], ![4, 11]]`,
together with its positive sail and LLS properties. -/
theorem canonicalSailVertices_two_one_three_witness :
    canonicalSailVertices [2, 1, 3] = [![1, 0], ![1, 2], ![4, 11]] ∧
      IsSailBrokenLine [![1, 0], ![1, 2], ![4, 11]] ∧
      IsBrokenLineLLS [![1, 0], ![1, 2], ![4, 11]] [2, 1, 3] := by
  have heq : canonicalSailVertices [2, 1, 3] = [![1, 0], ![1, 2], ![4, 11]] := by
    apply List.ext_getElem (by decide)
    intro i hi1 hi2
    have hi3 : i < 3 := by simpa using hi2
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [canonicalSailVertices_head]; rfl
    · rw [canonicalSailVertices_getElem_succ]
      ext idx; fin_cases idx <;> norm_num
    · rw [canonicalSailVertices_getElem_succ]
      ext idx; fin_cases idx <;> norm_num
  have hodd : Odd ([2, 1, 3] : List ℤ).length := ⟨1, rfl⟩
  have hpos : ∀ a ∈ ([2, 1, 3] : List ℤ), 0 < a := by decide
  refine ⟨heq, ?_, ?_⟩
  · rw [← heq]
    exact isSailBrokenLine_canonicalSailVertices hodd hpos
  · rw [← heq]
    exact isBrokenLineLLS_canonicalSailVertices hodd hpos

/-- Non-vacuity and non-tautology witnesses for `IsSailBrokenLine` on `Fin 2 → ℤ`:
`[![1, 0], ![1, 2], ![4, 11]]` is a sail broken line, whereas its orientation-reversed counterpart
`[![4, 11], ![1, 2], ![1, 0]]` and the non-primitive pair `[![2, 0], ![0, 1]]` are not. -/
theorem exists_and_not_isSailBrokenLine_witness :
    IsSailBrokenLine [![1, 0], ![1, 2], ![4, 11]] ∧
      ¬ IsSailBrokenLine [![4, 11], ![1, 2], ![1, 0]] ∧
      ¬ IsSailBrokenLine [![2, 0], ![0, 1]] := by
  refine ⟨canonicalSailVertices_two_one_three_witness.2.1, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hedge := h.2.2.1 0 (by decide)
    revert hedge
    decide
  · have hprim := isPrimitiveVec_iff.mp (h.2.1 0 (by decide))
    revert hprim
    decide

end ZLattice
