/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.LinearProgramming.PolyhedralVertex

/-!
# Cartesian Products of Polyhedra and Separable Bilinear Vertex Attainment

Reusable finite-dimensional theory over `ℝ` for extreme points of Cartesian product polyhedra and
Konno's separable bilinear polyhedral vertex-attainment theorem. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Optimization.prodPolyhedronEquiv`: coordinate-splitting linear equivalence identifying
  `(n₁ ⊕ n₂) → ℝ` with `(n₁ → ℝ) × (n₂ → ℝ)`.

## Main results

* `Optimization.extremePoints_prod`, `Optimization.mem_extremePoints_prod`: extreme points commute
  with Cartesian products.
* `Optimization.prodPolyhedronEquiv_def`, `Optimization.prodPolyhedronEquiv_apply`,
  `Optimization.prodPolyhedronEquiv_symm_apply`,
  `Optimization.image_prodPolyhedronEquiv_fromBlocks`,
  `Optimization.image_extremePoints_prodPolyhedronEquiv_fromBlocks`: block-diagonal half-space
  polyhedron and extreme-point transport under `prodPolyhedronEquiv`.
* `Optimization.isLineFreeMatrix_fromBlocks_iff`, `Optimization.isLineFreeMatrix_fromBlocks`:
  characterization of line-freeness for block-diagonal matrices `Matrix.fromBlocks A₁ 0 0 A₂`.
* `Optimization.exists_extremePoint_isMaxOn_bilinear_prod`,
  `Optimization.exists_extremePoint_isMaxOn_bilinear_sum`,
  `Optimization.sSup_bilinear_prod_eq_extremePoints`: Konno's separable bilinear polyhedral
  vertex-attainment theorem in product, sum-indexed block, and supremum forms.

## References

* H. Konno, *A cutting plane algorithm for solving bilinear programs*, Math. Program. **11**
  (1976), 14–27, `doi:10.1007/bf01580367`.
* M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002, `doi:10.1007/978-1-4757-3532-1`.
* M. S. Bazaraa, J. J. Jarvis, and H. D. Sherali, *Linear Programming and Network Flows*, 4th ed.,
  Wiley, 2009, `doi:10.1002/9780471703778`.

## Tags

linear programming, bilinear programming, polyhedra, extreme points, vertex attainment
-/

public section

open scoped Matrix

namespace Optimization

section ProdPolyhedra

private lemma fromBlocks_diag_mulVec {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ n₁ ℝ) (A₂ : Matrix m₂ n₂ ℝ) (w : (n₁ ⊕ n₂) → ℝ) :
    Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ w =
      Sum.elim (A₁ *ᵥ (w ∘ Sum.inl)) (A₂ *ᵥ (w ∘ Sum.inr)) := by
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]

/-- Extreme points commute with Cartesian products:
`Set.extremePoints ℝ (S₁ ×ˢ S₂) = Set.extremePoints ℝ S₁ ×ˢ Set.extremePoints ℝ S₂`. -/
theorem extremePoints_prod {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (S₁ : Set E) (S₂ : Set F) :
    Set.extremePoints ℝ (S₁ ×ˢ S₂) = Set.extremePoints ℝ S₁ ×ˢ Set.extremePoints ℝ S₂ :=
  _root_.extremePoints_prod S₁ S₂

/-- A pair `(x, y)` belongs to `Set.extremePoints ℝ (S₁ ×ˢ S₂)` if and only if `x` belongs to
`Set.extremePoints ℝ S₁` and `y` belongs to `Set.extremePoints ℝ S₂`. -/
@[grind =]
theorem mem_extremePoints_prod {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {S₁ : Set E} {S₂ : Set F} {x : E} {y : F} :
    (x, y) ∈ Set.extremePoints ℝ (S₁ ×ˢ S₂) ↔
      x ∈ Set.extremePoints ℝ S₁ ∧ y ∈ Set.extremePoints ℝ S₂ := by
  rw [extremePoints_prod, Set.mem_prod]

/-- Linear equivalence identifying `(n₁ ⊕ n₂) → ℝ` with `(n₁ → ℝ) × (n₂ → ℝ)`. -/
@[expose] def prodPolyhedronEquiv (n₁ n₂ : Type*) :
    ((n₁ ⊕ n₂) → ℝ) ≃ₗ[ℝ] (n₁ → ℝ) × (n₂ → ℝ) :=
  LinearEquiv.sumArrowLequivProdArrow n₁ n₂ ℝ ℝ

/-- Definitional equality for `Optimization.prodPolyhedronEquiv`. -/
lemma prodPolyhedronEquiv_def (n₁ n₂ : Type*) :
    prodPolyhedronEquiv n₁ n₂ = LinearEquiv.sumArrowLequivProdArrow n₁ n₂ ℝ ℝ :=
  rfl

/-- Applying `Optimization.prodPolyhedronEquiv` splits a sum-indexed vector into its left and
right components. -/
@[simp, grind =]
lemma prodPolyhedronEquiv_apply (n₁ n₂ : Type*) (w : (n₁ ⊕ n₂) → ℝ) :
    prodPolyhedronEquiv n₁ n₂ w = (w ∘ Sum.inl, w ∘ Sum.inr) :=
  rfl

/-- Applying the inverse of `Optimization.prodPolyhedronEquiv` combines a pair of vectors via
`Sum.elim`. -/
@[simp, grind =]
lemma prodPolyhedronEquiv_symm_apply (n₁ n₂ : Type*) (w : (n₁ → ℝ) × (n₂ → ℝ)) :
    (prodPolyhedronEquiv n₁ n₂).symm w = Sum.elim w.1 w.2 := by
  ext (i | j) <;> rfl

/-- The linear equivalence `prodPolyhedronEquiv n₁ n₂` maps the block-diagonal half-space
polyhedron `(Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂)` onto the
Cartesian product `A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂`. -/
theorem image_prodPolyhedronEquiv_fromBlocks {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ n₁ ℝ) (b₁ : m₁ → ℝ) (A₂ : Matrix m₂ n₂ ℝ) (b₂ : m₂ → ℝ) :
    prodPolyhedronEquiv n₁ n₂ ''
        (Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂) =
      A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂ := by
  ext ⟨u, v⟩
  rw [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hwEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwEq
    rw [Matrix.mem_halfspacePolyhedron_iff, fromBlocks_diag_mulVec] at hw
    exact ⟨fun i ↦ by simpa using hw (Sum.inl i), fun j ↦ by simpa using hw (Sum.inr j)⟩
  · rintro ⟨hu, hv⟩
    refine ⟨Sum.elim u v, ?_, by ext <;> rfl⟩
    rw [Matrix.mem_halfspacePolyhedron_iff, fromBlocks_diag_mulVec]
    rintro (i | j)
    · simpa [Function.comp_def] using hu i
    · simpa [Function.comp_def] using hv j

/-- The linear equivalence `prodPolyhedronEquiv n₁ n₂` maps the extreme points of
`(Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂)` onto the product
`Set.extremePoints ℝ (A₁.halfspacePolyhedron b₁) ×ˢ`
`Set.extremePoints ℝ (A₂.halfspacePolyhedron b₂)`. -/
theorem image_extremePoints_prodPolyhedronEquiv_fromBlocks
    {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ n₁ ℝ) (b₁ : m₁ → ℝ) (A₂ : Matrix m₂ n₂ ℝ) (b₂ : m₂ → ℝ) :
    prodPolyhedronEquiv n₁ n₂ ''
        Set.extremePoints ℝ ((Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂)) =
      Set.extremePoints ℝ (A₁.halfspacePolyhedron b₁) ×ˢ
        Set.extremePoints ℝ (A₂.halfspacePolyhedron b₂) := by
  rw [image_extremePoints, image_prodPolyhedronEquiv_fromBlocks, extremePoints_prod]

/-- Block-diagonal matrix formation `Matrix.fromBlocks A₁ 0 0 A₂` is line-free if and only if
both `A₁` and `A₂` are line-free. -/
theorem isLineFreeMatrix_fromBlocks_iff {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ n₁ ℝ) (A₂ : Matrix m₂ n₂ ℝ) :
    LinearProgramming.IsLineFreeMatrix (Matrix.fromBlocks A₁ 0 0 A₂) ↔
      LinearProgramming.IsLineFreeMatrix A₁ ∧ LinearProgramming.IsLineFreeMatrix A₂ := by
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨h₁, h₂⟩ w hw ↦ ?_⟩
  · have hSum : Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ Sum.elim u 0 = 0 := by
      rw [fromBlocks_diag_mulVec]
      ext (i | j) <;> simp [hu]
    exact funext fun i ↦ congrFun (h (Sum.elim u 0) hSum) (Sum.inl i)
  · have hSum : Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ Sum.elim 0 v = 0 := by
      rw [fromBlocks_diag_mulVec]
      ext (i | j) <;> simp [hv]
    exact funext fun j ↦ congrFun (h (Sum.elim 0 v) hSum) (Sum.inr j)
  · rw [fromBlocks_diag_mulVec] at hw
    have hw₁ : w ∘ Sum.inl = 0 := h₁ (w ∘ Sum.inl) (funext fun i ↦ congrFun hw (Sum.inl i))
    have hw₂ : w ∘ Sum.inr = 0 := h₂ (w ∘ Sum.inr) (funext fun j ↦ congrFun hw (Sum.inr j))
    ext (i | j)
    · exact congrFun hw₁ i
    · exact congrFun hw₂ j

/-- If `A₁` and `A₂` are line-free, then `Matrix.fromBlocks A₁ 0 0 A₂` is line-free. -/
theorem isLineFreeMatrix_fromBlocks {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix m₁ n₁ ℝ} {A₂ : Matrix m₂ n₂ ℝ}
    (h₁ : LinearProgramming.IsLineFreeMatrix A₁)
    (h₂ : LinearProgramming.IsLineFreeMatrix A₂) :
    LinearProgramming.IsLineFreeMatrix (Matrix.fromBlocks A₁ 0 0 A₂) :=
  (isLineFreeMatrix_fromBlocks_iff A₁ A₂).mpr ⟨h₁, h₂⟩

end ProdPolyhedra

section BilinearVertexAttainment

private lemma dotProduct_add_transpose_mulVec {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (a₂ : n₂ → ℝ) (Q : Matrix n₁ n₂ ℝ) (u : n₁ → ℝ) (v : n₂ → ℝ) :
    (a₂ + Qᵀ *ᵥ u) ⬝ᵥ v = a₂ ⬝ᵥ v + u ⬝ᵥ (Q *ᵥ v) := by
  rw [add_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

private lemma dotProduct_add_mulVec_left {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (a₁ : n₁ → ℝ) (Q : Matrix n₁ n₂ ℝ) (u : n₁ → ℝ) (v : n₂ → ℝ) :
    (a₁ + Q *ᵥ v) ⬝ᵥ u = a₁ ⬝ᵥ u + u ⬝ᵥ (Q *ᵥ v) := by
  rw [add_dotProduct, dotProduct_comm (Q *ᵥ v) u]

/-- **Separable Bilinear Polyhedral Vertex Attainment (Konno 1976)**: over Cartesian products
`P₁ ×ˢ P₂` of nonempty line-free half-space polyhedra `P₁ = A₁.halfspacePolyhedron b₁` and
`P₂ = A₂.halfspacePolyhedron b₂`, if the separable bilinear objective
`w ↦ a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)` is bounded above on `P₁ ×ˢ P₂`, then its global
maximum is attained at a pair of extreme points `(uStar, vStar)` with
`uStar ∈ Set.extremePoints ℝ P₁` and `vStar ∈ Set.extremePoints ℝ P₂`. -/
theorem exists_extremePoint_isMaxOn_bilinear_prod
    {m₁ m₂ n₁ n₂ : Type*} [Finite m₁] [Fintype n₁] [Finite m₂] [Fintype n₂]
    {A₁ : Matrix m₁ n₁ ℝ} {b₁ : m₁ → ℝ} {A₂ : Matrix m₂ n₂ ℝ} {b₂ : m₂ → ℝ}
    {a₁ : n₁ → ℝ} {a₂ : n₂ → ℝ} {Q : Matrix n₁ n₂ ℝ}
    (hne₁ : (A₁.halfspacePolyhedron b₁).Nonempty)
    (hne₂ : (A₂.halfspacePolyhedron b₂).Nonempty)
    (hline₁ : LinearProgramming.IsLineFreeMatrix A₁)
    (hline₂ : LinearProgramming.IsLineFreeMatrix A₂)
    (hbdd : BddAbove ((fun w : (n₁ → ℝ) × (n₂ → ℝ) ↦
      a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)) ''
      (A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂))) :
    ∃ uStar ∈ Set.extremePoints ℝ (A₁.halfspacePolyhedron b₁),
      ∃ vStar ∈ Set.extremePoints ℝ (A₂.halfspacePolyhedron b₂),
        ∀ u ∈ A₁.halfspacePolyhedron b₁, ∀ v ∈ A₂.halfspacePolyhedron b₂,
          a₁ ⬝ᵥ u + a₂ ⬝ᵥ v + u ⬝ᵥ (Q *ᵥ v) ≤
            a₁ ⬝ᵥ uStar + a₂ ⬝ᵥ vStar + uStar ⬝ᵥ (Q *ᵥ vStar) := by
  classical
  let P₁ : Set (n₁ → ℝ) := A₁.halfspacePolyhedron b₁
  let P₂ : Set (n₂ → ℝ) := A₂.halfspacePolyhedron b₂
  let E₁ : Set (n₁ → ℝ) := Set.extremePoints ℝ P₁
  let E₂ : Set (n₂ → ℝ) := Set.extremePoints ℝ P₂
  let obj : (n₁ → ℝ) × (n₂ → ℝ) → ℝ := fun w ↦
    a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)
  obtain ⟨M, hM⟩ := hbdd
  -- Step 1: Choose a maximizer `(uStar, vStar)` over the nonempty finite set `E₁ ×ˢ E₂`.
  have hE₁Fin : E₁.Finite := finite_extremePoints_halfspacePolyhedron A₁ b₁
  have hE₂Fin : E₂.Finite := finite_extremePoints_halfspacePolyhedron A₂ b₂
  obtain ⟨x₁, hx₁Ext⟩ :=
    LinearProgramming.nonempty_extremePoints_of_isLineFreeMatrix hne₁ hline₁
  obtain ⟨x₂, hx₂Ext⟩ :=
    LinearProgramming.nonempty_extremePoints_of_isLineFreeMatrix hne₂ hline₂
  have hProdFin : (E₁ ×ˢ E₂).Finite := hE₁Fin.prod hE₂Fin
  have hProdNe : hProdFin.toFinset.Nonempty :=
    ⟨(x₁, x₂), hProdFin.mem_toFinset.mpr ⟨hx₁Ext, hx₂Ext⟩⟩
  obtain ⟨⟨uStar, vStar⟩, hMemFin, hMaxExt⟩ :=
    Finset.exists_max_image hProdFin.toFinset obj hProdNe
  rw [Set.Finite.mem_toFinset] at hMemFin
  rcases hMemFin with ⟨huStar, hvStar⟩
  refine ⟨uStar, huStar, vStar, hvStar, fun u hu v hv ↦ ?_⟩
  -- Step 2: Fix `u ∈ P₁` and replace `v` by an extreme point `v' ∈ E₂` improving `obj`.
  have hbdd₂ : BddAbove (((a₂ + Qᵀ *ᵥ u) ⬝ᵥ ·) '' P₂) := by
    refine ⟨M - a₁ ⬝ᵥ u, ?_⟩
    rintro _ ⟨v', hv', rfl⟩
    have hObj : obj (u, v') ≤ M := hM ⟨(u, v'), ⟨hu, hv'⟩, rfl⟩
    dsimp only [obj] at hObj ⊢
    rw [dotProduct_add_transpose_mulVec]
    linarith
  obtain ⟨v', hv'Ext, hv'Max⟩ :=
    LinearProgramming.exists_extremePoint_isMaxOn_halfspacePolyhedron hne₂ hline₂ hbdd₂
  have hv'Mem : v' ∈ P₂ := extremePoints_subset hv'Ext
  have hStep₁ : obj (u, v) ≤ obj (u, v') := by
    have hLe : (a₂ + Qᵀ *ᵥ u) ⬝ᵥ v ≤ (a₂ + Qᵀ *ᵥ u) ⬝ᵥ v' := hv'Max hv
    rw [dotProduct_add_transpose_mulVec, dotProduct_add_transpose_mulVec] at hLe
    dsimp only [obj]
    linarith
  -- Step 3: Fix `v' ∈ E₂` and replace `u` by an extreme point `u' ∈ E₁` improving `obj`.
  have hbdd₁ : BddAbove (((a₁ + Q *ᵥ v') ⬝ᵥ ·) '' P₁) := by
    refine ⟨M - a₂ ⬝ᵥ v', ?_⟩
    rintro _ ⟨u', hu', rfl⟩
    have hObj : obj (u', v') ≤ M := hM ⟨(u', v'), ⟨hu', hv'Mem⟩, rfl⟩
    dsimp only [obj] at hObj ⊢
    rw [dotProduct_add_mulVec_left]
    linarith
  obtain ⟨u', hu'Ext, hu'Max⟩ :=
    LinearProgramming.exists_extremePoint_isMaxOn_halfspacePolyhedron hne₁ hline₁ hbdd₁
  have hStep₂ : obj (u, v') ≤ obj (u', v') := by
    have hLe : (a₁ + Q *ᵥ v') ⬝ᵥ u ≤ (a₁ + Q *ᵥ v') ⬝ᵥ u' := hu'Max hu
    rw [dotProduct_add_mulVec_left, dotProduct_add_mulVec_left] at hLe
    dsimp only [obj]
    linarith
  -- Step 4: Chain `obj (u, v) ≤ obj (u, v') ≤ obj (u', v') ≤ obj (uStar, vStar)`.
  exact hStep₁.trans (hStep₂.trans (hMaxExt (u', v') (hProdFin.mem_toFinset.mpr ⟨hu'Ext, hv'Ext⟩)))

/-- Direct sum-indexed block formulation of separable bilinear polyhedral vertex attainment on
`(Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂)`. -/
theorem exists_extremePoint_isMaxOn_bilinear_sum
    {m₁ m₂ n₁ n₂ : Type*} [Finite m₁] [Fintype n₁] [Finite m₂] [Fintype n₂]
    {A₁ : Matrix m₁ n₁ ℝ} {b₁ : m₁ → ℝ} {A₂ : Matrix m₂ n₂ ℝ} {b₂ : m₂ → ℝ}
    {a₁ : n₁ → ℝ} {a₂ : n₂ → ℝ} {Q : Matrix n₁ n₂ ℝ}
    (hne₁ : (A₁.halfspacePolyhedron b₁).Nonempty)
    (hne₂ : (A₂.halfspacePolyhedron b₂).Nonempty)
    (hline₁ : LinearProgramming.IsLineFreeMatrix A₁)
    (hline₂ : LinearProgramming.IsLineFreeMatrix A₂)
    (hbdd : BddAbove ((fun w : (n₁ ⊕ n₂) → ℝ ↦
      a₁ ⬝ᵥ (w ∘ Sum.inl) + a₂ ⬝ᵥ (w ∘ Sum.inr) +
        (w ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (w ∘ Sum.inr))) ''
      (Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂))) :
    ∃ wStar ∈ Set.extremePoints ℝ
        ((Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂)),
      IsMaxOn (fun w : (n₁ ⊕ n₂) → ℝ ↦
        a₁ ⬝ᵥ (w ∘ Sum.inl) + a₂ ⬝ᵥ (w ∘ Sum.inr) +
          (w ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (w ∘ Sum.inr)))
        ((Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂)) wStar := by
  let P : Set ((n₁ ⊕ n₂) → ℝ) :=
    (Matrix.fromBlocks A₁ 0 0 A₂).halfspacePolyhedron (Sum.elim b₁ b₂)
  let objProd : (n₁ → ℝ) × (n₂ → ℝ) → ℝ := fun w ↦
    a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)
  have hbddProd :
      BddAbove (objProd '' (A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂)) := by
    rw [← image_prodPolyhedronEquiv_fromBlocks, ← Set.image_comp]
    simpa [Function.comp_def, objProd] using hbdd
  obtain ⟨uStar, huStar, vStar, hvStar, hMax⟩ :=
    exists_extremePoint_isMaxOn_bilinear_prod hne₁ hne₂ hline₁ hline₂ hbddProd
  let wStar : (n₁ ⊕ n₂) → ℝ := (prodPolyhedronEquiv n₁ n₂).symm (uStar, vStar)
  have hwStarImage : prodPolyhedronEquiv n₁ n₂ wStar ∈
      prodPolyhedronEquiv n₁ n₂ '' Set.extremePoints ℝ P := by
    rw [image_extremePoints_prodPolyhedronEquiv_fromBlocks, LinearEquiv.apply_symm_apply]
    exact ⟨huStar, hvStar⟩
  obtain ⟨w', hw'Ext, hw'Eq⟩ := hwStarImage
  have hwStarExt : wStar ∈ Set.extremePoints ℝ P :=
    (prodPolyhedronEquiv n₁ n₂).injective hw'Eq ▸ hw'Ext
  refine ⟨wStar, hwStarExt, fun w hw ↦ ?_⟩
  have hwProd : prodPolyhedronEquiv n₁ n₂ w ∈
      A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂ := by
    rw [← image_prodPolyhedronEquiv_fromBlocks]
    exact ⟨w, hw, rfl⟩
  have hLe := hMax (w ∘ Sum.inl) hwProd.1 (w ∘ Sum.inr) hwProd.2
  have hwStarInl : wStar ∘ Sum.inl = uStar := by ext i; rfl
  have hwStarInr : wStar ∘ Sum.inr = vStar := by ext j; rfl
  simpa [hwStarInl, hwStarInr] using hLe

/-- For nonempty line-free half-space polyhedra `P₁ = A₁.halfspacePolyhedron b₁` and
`P₂ = A₂.halfspacePolyhedron b₂` with bounded-above separable bilinear objective, the supremum over
`P₁ ×ˢ P₂` equals the supremum over `Set.extremePoints ℝ P₁ ×ˢ Set.extremePoints ℝ P₂`. -/
theorem sSup_bilinear_prod_eq_extremePoints
    {m₁ m₂ n₁ n₂ : Type*} [Finite m₁] [Fintype n₁] [Finite m₂] [Fintype n₂]
    {A₁ : Matrix m₁ n₁ ℝ} {b₁ : m₁ → ℝ} {A₂ : Matrix m₂ n₂ ℝ} {b₂ : m₂ → ℝ}
    {a₁ : n₁ → ℝ} {a₂ : n₂ → ℝ} {Q : Matrix n₁ n₂ ℝ}
    (hne₁ : (A₁.halfspacePolyhedron b₁).Nonempty)
    (hne₂ : (A₂.halfspacePolyhedron b₂).Nonempty)
    (hline₁ : LinearProgramming.IsLineFreeMatrix A₁)
    (hline₂ : LinearProgramming.IsLineFreeMatrix A₂)
    (hbdd : BddAbove ((fun w : (n₁ → ℝ) × (n₂ → ℝ) ↦
      a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)) ''
      (A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂))) :
    sSup ((fun w : (n₁ → ℝ) × (n₂ → ℝ) ↦
      a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)) ''
      (A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂)) =
    sSup ((fun w : (n₁ → ℝ) × (n₂ → ℝ) ↦
      a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)) ''
      (Set.extremePoints ℝ (A₁.halfspacePolyhedron b₁) ×ˢ
        Set.extremePoints ℝ (A₂.halfspacePolyhedron b₂))) := by
  let obj : (n₁ → ℝ) × (n₂ → ℝ) → ℝ := fun w ↦
    a₁ ⬝ᵥ w.1 + a₂ ⬝ᵥ w.2 + w.1 ⬝ᵥ (Q *ᵥ w.2)
  obtain ⟨uStar, huStar, vStar, hvStar, hMax⟩ :=
    exists_extremePoint_isMaxOn_bilinear_prod hne₁ hne₂ hline₁ hline₂ hbdd
  have hGreatProd : IsGreatest
      (obj '' (A₁.halfspacePolyhedron b₁ ×ˢ A₂.halfspacePolyhedron b₂))
      (obj (uStar, vStar)) :=
    ⟨⟨(uStar, vStar), ⟨extremePoints_subset huStar, extremePoints_subset hvStar⟩, rfl⟩,
      by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hMax u hu v hv⟩
  have hGreatExt : IsGreatest
      (obj '' (Set.extremePoints ℝ (A₁.halfspacePolyhedron b₁) ×ˢ
        Set.extremePoints ℝ (A₂.halfspacePolyhedron b₂)))
      (obj (uStar, vStar)) :=
    ⟨⟨(uStar, vStar), ⟨huStar, hvStar⟩, rfl⟩,
      by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
         exact hMax u (extremePoints_subset hu) v (extremePoints_subset hv)⟩
  rw [hGreatProd.csSup_eq, hGreatExt.csSup_eq]

end BilinearVertexAttainment

end Optimization
