module

public import PaperLib.AlgebraicGeometry.DuVal.BlowupChart

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Codimension-Two Coordinate-Axis Blowups and Binary Monomial Blowup Trees

This module constructs codimension-two coordinate-axis blowup charts (`{X_i = X_j = 0}`, `i ≠ j`) in
arbitrary dimension `d` together with finite binary trees of coordinate-axis blowups and their
composite unimodular monomial charts:
1. **Codimension-two axis blowup charts**: polynomial coordinate family `axisBlowupPoly`,
   `R`-algebra endomorphism `axisBlowupEnd`, point map `axisBlowupMap`, formal Jacobian determinant
   `u_i`, and factorization of 3-dimensional origin blowups into two codimension-two axis blowups.
2. **Binary axis-blowup trees and monomial leaf charts**: inductive tree `AxisBlowupTree d`, leaf
   index type `AxisBlowupLeaf T` (with `DecidableEq`, `Fintype`, `Nonempty`, and tree-grafting
   `AxisBlowupTree.bind` / `AxisBlowupLeaf.bindEquiv`), composite `ℕ`-exponent matrix `leafMatrix`
   with `det = 1` over `ℤ`, positive row/column sums, formal Jacobian exponent `leafJacExp`,
   polynomial/monomial leaf maps with formal Jacobian determinant `∏ s, u s ^ leafJacExp T l s`,
   torus injectivity over domains, closed unit polydisk covering over normed fields, and nonnegative
   integer cone subdivision.

## Main declarations

* `AlgebraicGeometry.axisBlowupPoly`, `AlgebraicGeometry.axisBlowupEnd`,
  `AlgebraicGeometry.axisBlowupMap`, `AlgebraicGeometry.det_jacobiMatrixAt_axisBlowupPoly`,
  `AlgebraicGeometry.originBlowupEnd_fin3_eq_axisBlowupEnd_comp`.
* `AlgebraicGeometry.AxisBlowupTree`, `AlgebraicGeometry.AxisBlowupLeaf`,
  `AlgebraicGeometry.AxisBlowupTree.bind`, `AlgebraicGeometry.AxisBlowupLeaf.bindEquiv`.
* `AlgebraicGeometry.axisStepMatrix`, `AlgebraicGeometry.leafMatrix`,
  `AlgebraicGeometry.leafJacExp`, `AlgebraicGeometry.leafChartPoly`,
  `AlgebraicGeometry.leafChartEnd`, `AlgebraicGeometry.leafChartMap`.
* `AlgebraicGeometry.det_leafMatrix_int`, `AlgebraicGeometry.det_jacobiMatrixAt_leafChartPoly`,
  `AlgebraicGeometry.forall_leafChartMap_ne_zero_iff`, `AlgebraicGeometry.injOn_leafChartMap_torus`,
  `AlgebraicGeometry.leafChartMap_mem_polydisk`,
  `AlgebraicGeometry.exists_leaf_mem_polydisk_leafChartMap_eq`,
  `AlgebraicGeometry.exists_leaf_cone_combination`,
  `AlgebraicGeometry.exists_nontrivial_axisBlowupTree_witness`.
-/

public section

namespace AlgebraicGeometry

open Matrix MvPolynomial TauCeti

private lemma det_eq_diag_of_rows_id {R : Type*} [CommRing R] {d : ℕ} (M : Matrix (Fin d) (Fin d) R)
    (j : Fin d) (hj : ∀ r, r ≠ j → ∀ s, M r s = if s = r then 1 else 0) : M.det = M j j := by
  let : NeZero d := ⟨j.pos.ne'⟩; let e : Fin d ≃ Fin d := Equiv.swap (0 : Fin d) j
  have htri : (reindex e e M).IsUpperTriangular := fun a b hab ↦ by
    have hab' : b < a := hab
    have haj : e.symm a ≠ j := fun h ↦
      (ne_of_gt ((Fin.zero_le b).trans_lt hab')) (by simpa [e] using congrArg e h)
    exact (hj _ haj _).trans (ite_eq_right fun h ↦ (ne_of_lt hab') (e.symm.injective h))
  rw [← det_reindex_self e, det_of_isUpperTriangular htri, Finset.prod_eq_single 0]
  · change M (e.symm 0) (e.symm 0) = M j j; simp [e]
  · intro a _ ha0
    exact (hj _ (fun h ↦ ha0 (by simpa [e] using congrArg e h)) _).trans (ite_eq_left rfl)
  · exact fun h0 ↦ absurd (Finset.mem_univ _) h0

/-! ### Section 1: Codimension-Two Axis Blowup Charts -/

section AxisBlowupChart

/-- Polynomial coordinates of the `(i, j)` axis-blowup chart (`j ↦ X i * X j`, `k ↦ X k`). -/
noncomputable def axisBlowupPoly (R : Type*) [CommSemiring R] (d : ℕ) (i j : Fin d) :
    Fin d → MvPolynomial (Fin d) R := fun k ↦ if k = j then X i * X j else X k

theorem axisBlowupPoly_def (R : Type*) [CommSemiring R] (d : ℕ) (i j k : Fin d) :
    axisBlowupPoly R d i j k = if k = j then X i * X j else X k := by rfl

@[simp] theorem axisBlowupPoly_target (R : Type*) [CommSemiring R] (d : ℕ) (i j : Fin d) :
    axisBlowupPoly R d i j j = X i * X j := by rw [axisBlowupPoly_def, ite_eq_left rfl]

@[simp] theorem axisBlowupPoly_of_ne (R : Type*) [CommSemiring R] (d : ℕ) {i j k : Fin d}
    (h : k ≠ j) : axisBlowupPoly R d i j k = X k := by rw [axisBlowupPoly_def, ite_eq_right h]

/-- `R`-algebra endomorphism of `R[X₀, …, X_{d-1}]` for the `(i, j)` axis-blowup chart. -/
noncomputable def axisBlowupEnd (R : Type*) [CommSemiring R] (d : ℕ) (i j : Fin d) :
    MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R := aeval (axisBlowupPoly R d i j)

theorem axisBlowupEnd_def (R : Type*) [CommSemiring R] (d : ℕ) (i j : Fin d) :
    axisBlowupEnd R d i j = aeval (axisBlowupPoly R d i j) := by rfl

@[simp] theorem axisBlowupEnd_X_target (R : Type*) [CommSemiring R] (d : ℕ) (i j : Fin d) :
    axisBlowupEnd R d i j (X j) = X i * X j := by
  rw [axisBlowupEnd_def, aeval_X, axisBlowupPoly_target]

@[simp] theorem axisBlowupEnd_X_of_ne (R : Type*) [CommSemiring R] (d : ℕ) {i j k : Fin d}
    (h : k ≠ j) : axisBlowupEnd R d i j (X k) = X k := by
  rw [axisBlowupEnd_def, aeval_X, axisBlowupPoly_of_ne R d h]

/-- Point map `R^d → R^d` of the `(i, j)` axis-blowup chart (`j ↦ u i * u j`, `k ↦ u k`). -/
def axisBlowupMap {R : Type*} [Mul R] (d : ℕ) (i j : Fin d) (u : Fin d → R) : Fin d → R :=
  fun k ↦ if k = j then u i * u j else u k

theorem axisBlowupMap_def {R : Type*} [Mul R] (d : ℕ) (i j : Fin d) (u : Fin d → R) (k : Fin d) :
  axisBlowupMap d i j u k = if k = j then u i * u j else u k := by rfl

@[simp] theorem axisBlowupMap_target {R : Type*} [Mul R] (d : ℕ) (i j : Fin d) (u : Fin d → R) :
    axisBlowupMap d i j u j = u i * u j := by rw [axisBlowupMap_def, ite_eq_left rfl]

@[simp] theorem axisBlowupMap_of_ne {R : Type*} [Mul R] (d : ℕ) {i j k : Fin d} (h : k ≠ j)
    (u : Fin d → R) : axisBlowupMap d i j u k = u k := by rw [axisBlowupMap_def, ite_eq_right h]

@[simp] theorem eval_axisBlowupPoly {R : Type*} [CommSemiring R] (d : ℕ) (i j k : Fin d)
    (u : Fin d → R) : eval u (axisBlowupPoly R d i j k) = axisBlowupMap d i j u k := by
  by_cases h : k = j <;> simp [h]

@[simp] theorem eval_axisBlowupEnd {R : Type*} [CommSemiring R] (d : ℕ) (i j : Fin d)
    (p : MvPolynomial (Fin d) R) (u : Fin d → R) :
    eval u (axisBlowupEnd R d i j p) = eval (axisBlowupMap d i j u) p :=
  AlgHom.congr_fun (algHom_ext (A := R) (g := aeval (axisBlowupMap d i j u))
    (f := (aeval u).comp (axisBlowupEnd R d i j)) fun k ↦ by simp [axisBlowupEnd_def]) p

/-- For `i ≠ j`, the Jacobian determinant of `axisBlowupPoly R d i j` at `u` equals `u i`. -/
theorem det_jacobiMatrixAt_axisBlowupPoly (R : Type*) [CommRing R] {d : ℕ} {i j : Fin d}
    (hij : i ≠ j) (u : Fin d → R) : (jacobiMatrixAt (axisBlowupPoly R d i j) u).det = u i := by
  rw [det_eq_diag_of_rows_id _ j fun r hr s ↦ by
    rw [jacobiMatrixAt_apply, axisBlowupPoly_of_ne R d hr, pderiv_X]
    by_cases hsr : s = r <;> simp [hsr]]
  rw [jacobiMatrixAt_apply, axisBlowupPoly_target, Derivation.leibniz, pderiv_X_self,
    pderiv_X_of_ne hij]; simp

/-- In dimension `3`, if `j₁ ≠ j₂` are distinct from `i`, `originBlowupEnd R 2 i` factors as
`(axisBlowupEnd R 3 i j₂).comp (axisBlowupEnd R 3 i j₁)`. -/
theorem originBlowupEnd_fin3_eq_axisBlowupEnd_comp (R : Type*) [CommSemiring R]
    {i j₁ j₂ : Fin 3} (h1 : j₁ ≠ i) (h2 : j₂ ≠ i) (h12 : j₁ ≠ j₂) :
    originBlowupEnd R 2 i = (axisBlowupEnd R 3 i j₂).comp (axisBlowupEnd R 3 i j₁) :=
  algHom_ext fun k ↦ by fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k <;> simp_all

end AxisBlowupChart

/-! ### Section 2: Binary Axis-Blowup Trees and Monomial Charts -/

section AxisBlowupTree

/-- A finite binary tree of codimension-two coordinate-axis blowups in dimension `d`. -/
inductive AxisBlowupTree (d : ℕ) : Type
  /-- A single unblown-up chart carrying the identity exponent matrix. -/
  | leaf : AxisBlowupTree d
  /-- Split along distinct coordinate indices `i ≠ j` into left and right blowup subtrees. -/
  | branch (i j : Fin d) (hij : i ≠ j) (left right : AxisBlowupTree d) : AxisBlowupTree d

/-- Path indexing a leaf of a finite binary axis-blowup tree `T`. -/
inductive AxisBlowupLeaf : {d : ℕ} → AxisBlowupTree d → Type
  /-- The unique leaf of `AxisBlowupTree.leaf`. -/
  | here {d : ℕ} : AxisBlowupLeaf (.leaf : AxisBlowupTree d)
  /-- A leaf in the left subtree of a branching node. -/
  | left {d : ℕ} {i j : Fin d} {hij : i ≠ j} {L₁ L₂ : AxisBlowupTree d}
      (l : AxisBlowupLeaf L₁) : AxisBlowupLeaf (.branch i j hij L₁ L₂)
  /-- A leaf in the right subtree of a branching node. -/
  | right {d : ℕ} {i j : Fin d} {hij : i ≠ j} {L₁ L₂ : AxisBlowupTree d}
      (r : AxisBlowupLeaf L₂) : AxisBlowupLeaf (.branch i j hij L₁ L₂)

/-- Equivalence between leaves of `AxisBlowupTree.leaf` and `Unit`. -/
def AxisBlowupLeaf.equivUnit {d : ℕ} : AxisBlowupLeaf (.leaf : AxisBlowupTree d) ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ .here, fun l ↦ by cases l; rfl, fun _ ↦ by rfl⟩

@[simp] theorem AxisBlowupLeaf.equivUnit_apply {d : ℕ}
    (l : AxisBlowupLeaf (.leaf : AxisBlowupTree d)) : l.equivUnit = () := by rfl

@[simp] theorem AxisBlowupLeaf.equivUnit_symm_apply {d : ℕ} (u : Unit) :
    (AxisBlowupLeaf.equivUnit (d := d)).symm u = .here := by rfl

/-- Equivalence between leaves of `AxisBlowupTree.branch` and the sum of subtree leaves. -/
def AxisBlowupLeaf.equivSum {d : ℕ} {i j : Fin d} {hij : i ≠ j} {L₁ L₂ : AxisBlowupTree d} :
    AxisBlowupLeaf (.branch i j hij L₁ L₂) ≃ AxisBlowupLeaf L₁ ⊕ AxisBlowupLeaf L₂ :=
  ⟨fun | .left l => Sum.inl l | .right r => Sum.inr r,
    fun | Sum.inl l => .left l | Sum.inr r => .right r,
    fun l ↦ by cases l <;> rfl, fun s ↦ by cases s <;> rfl⟩

@[simp] theorem AxisBlowupLeaf.equivSum_left {d : ℕ} {i j : Fin d} {hij : i ≠ j}
    {L₁ L₂ : AxisBlowupTree d} (l : AxisBlowupLeaf L₁) :
    (AxisBlowupLeaf.left (hij := hij) (L₂ := L₂) l).equivSum = Sum.inl l := by rfl

@[simp] theorem AxisBlowupLeaf.equivSum_right {d : ℕ} {i j : Fin d} {hij : i ≠ j}
    {L₁ L₂ : AxisBlowupTree d} (r : AxisBlowupLeaf L₂) :
    (AxisBlowupLeaf.right (hij := hij) (L₁ := L₁) r).equivSum = Sum.inr r := by rfl

@[simp] theorem AxisBlowupLeaf.equivSum_symm_inl {d : ℕ} {i j : Fin d} {hij : i ≠ j}
    {L₁ L₂ : AxisBlowupTree d} (l : AxisBlowupLeaf L₁) :
    (AxisBlowupLeaf.equivSum (hij := hij) (L₁ := L₁) (L₂ := L₂)).symm (Sum.inl l) = .left l := by
  rfl

@[simp] theorem AxisBlowupLeaf.equivSum_symm_inr {d : ℕ} {i j : Fin d} {hij : i ≠ j}
    {L₁ L₂ : AxisBlowupTree d} (r : AxisBlowupLeaf L₂) :
    (AxisBlowupLeaf.equivSum (hij := hij) (L₁ := L₁) (L₂ := L₂)).symm (Sum.inr r) = .right r := by
  rfl

/-- Leaves of any finite binary axis-blowup tree have decidable equality. -/
instance instDecidableEqAxisBlowupLeaf {d : ℕ} :
    (T : AxisBlowupTree d) → DecidableEq (AxisBlowupLeaf T)
  | .leaf => Equiv.decidableEq AxisBlowupLeaf.equivUnit
  | .branch _ _ _ L₁ L₂ =>
    let := instDecidableEqAxisBlowupLeaf L₁; let := instDecidableEqAxisBlowupLeaf L₂
    Equiv.decidableEq AxisBlowupLeaf.equivSum

/-- Every finite binary axis-blowup tree has finitely many leaves. -/
instance instFintypeAxisBlowupLeaf {d : ℕ} : (T : AxisBlowupTree d) → Fintype (AxisBlowupLeaf T)
  | .leaf => Fintype.ofEquiv Unit AxisBlowupLeaf.equivUnit.symm
  | .branch _ _ _ L₁ L₂ =>
    let := instFintypeAxisBlowupLeaf L₁; let := instFintypeAxisBlowupLeaf L₂
    Fintype.ofEquiv _ AxisBlowupLeaf.equivSum.symm

/-- Every finite binary axis-blowup tree has at least one leaf. -/
instance instNonemptyAxisBlowupLeaf {d : ℕ} (T : AxisBlowupTree d) : Nonempty (AxisBlowupLeaf T) :=
  by induction T with | leaf => exact ⟨.here⟩ | branch _ _ _ _ _ ih _ => exact ⟨.left ih.some⟩

/-- Graft a family `F` of continuation axis-blowup trees onto the leaves of `T`. -/
@[expose] def AxisBlowupTree.bind {d : ℕ} :
    (T : AxisBlowupTree d) → (AxisBlowupLeaf T → AxisBlowupTree d) → AxisBlowupTree d
  | .leaf, F => F .here
  | .branch i j hij L₁ L₂, F =>
    .branch i j hij (L₁.bind fun l ↦ F (.left l)) (L₂.bind fun r ↦ F (.right r))

@[simp] theorem AxisBlowupTree.bind_leaf {d : ℕ}
    (F : AxisBlowupLeaf (.leaf : AxisBlowupTree d) → AxisBlowupTree d) :
    AxisBlowupTree.leaf.bind F = F .here := by rfl

@[simp] theorem AxisBlowupTree.bind_branch {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (L₁ L₂ : AxisBlowupTree d) (F : AxisBlowupLeaf (.branch i j hij L₁ L₂) → AxisBlowupTree d) :
    (AxisBlowupTree.branch i j hij L₁ L₂).bind F =
      .branch i j hij (L₁.bind fun l ↦ F (.left l)) (L₂.bind fun r ↦ F (.right r)) := by rfl

private def bindToSigma {d : ℕ} : (T : AxisBlowupTree d) → (F : AxisBlowupLeaf T → AxisBlowupTree d)
    → AxisBlowupLeaf (T.bind F) → Σ l : AxisBlowupLeaf T, AxisBlowupLeaf (F l)
  | .leaf, _ => fun l' ↦ ⟨.here, l'⟩
  | .branch _ _ _ L₁ L₂, F => fun
    | .left l' => let p := bindToSigma L₁ (fun l ↦ F (.left l)) l'; ⟨.left p.1, p.2⟩
    | .right r' => let p := bindToSigma L₂ (fun r ↦ F (.right r)) r'; ⟨.right p.1, p.2⟩

private def sigmaToBind {d : ℕ} : (T : AxisBlowupTree d) → (F : AxisBlowupLeaf T → AxisBlowupTree d)
    → (Σ l : AxisBlowupLeaf T, AxisBlowupLeaf (F l)) → AxisBlowupLeaf (T.bind F)
  | .leaf, _, ⟨.here, l'⟩ => l'
  | .branch _ _ _ L₁ _, F, ⟨.left l, l''⟩ => .left (sigmaToBind L₁ (fun a ↦ F (.left a)) ⟨l, l''⟩)
  | .branch _ _ _ _ L₂, F, ⟨.right r, r''⟩ =>
    .right (sigmaToBind L₂ (fun a ↦ F (.right a)) ⟨r, r''⟩)

/-- Canonical equivalence between leaves of `T.bind F` and dependent pairs `(l, l')`. -/
def AxisBlowupLeaf.bindEquiv {d : ℕ} (T : AxisBlowupTree d)
    (F : AxisBlowupLeaf T → AxisBlowupTree d) :
    AxisBlowupLeaf (T.bind F) ≃ Σ l : AxisBlowupLeaf T, AxisBlowupLeaf (F l) where
  toFun := bindToSigma T F
  invFun := sigmaToBind T F
  left_inv l := by
    induction T with
    | leaf => rfl
    | branch _ _ _ _ _ ihL ihR =>
      cases l with
      | left l' => exact congrArg AxisBlowupLeaf.left (ihL _ l')
      | right r' => exact congrArg AxisBlowupLeaf.right (ihR _ r')
  right_inv p := by
    induction T with
    | leaf => rcases p with ⟨⟨⟩, _⟩; rfl
    | branch _ _ _ L₁ L₂ ihL ihR =>
      rcases p with ⟨l, l''⟩; cases l with
      | left l =>
        exact congrArg (fun q : Σ a, _ ↦
          (⟨.left q.1, q.2⟩ : Σ x : AxisBlowupLeaf (.branch _ _ _ L₁ L₂), AxisBlowupLeaf (F x)))
          (ihL (fun a ↦ F (.left a)) ⟨l, l''⟩)
      | right r =>
        exact congrArg (fun q : Σ a, _ ↦
          (⟨.right q.1, q.2⟩ : Σ x : AxisBlowupLeaf (.branch _ _ _ L₁ L₂), AxisBlowupLeaf (F x)))
          (ihR (fun a ↦ F (.right a)) ⟨r, l''⟩)

@[simp] theorem AxisBlowupLeaf.bindEquiv_leaf_apply {d : ℕ}
    (F : AxisBlowupLeaf (.leaf : AxisBlowupTree d) → AxisBlowupTree d)
    (l' : AxisBlowupLeaf (F .here)) :
    AxisBlowupLeaf.bindEquiv (.leaf : AxisBlowupTree d) F l' = ⟨.here, l'⟩ := by rfl

@[simp] theorem AxisBlowupLeaf.bindEquiv_leaf_symm_apply {d : ℕ}
    (F : AxisBlowupLeaf (.leaf : AxisBlowupTree d) → AxisBlowupTree d)
    (l' : AxisBlowupLeaf (F .here)) :
    (AxisBlowupLeaf.bindEquiv (.leaf : AxisBlowupTree d) F).symm ⟨.here, l'⟩ = l' := by rfl

/-- Elementary `d × d` exponent matrix replacing column `j` of `1` by `col i + col j`. -/
def axisStepMatrix (d : ℕ) (i j : Fin d) : Matrix (Fin d) (Fin d) ℕ :=
  fun r s ↦ (if r = s then 1 else 0) + (if r = i ∧ s = j then 1 else 0)

theorem axisStepMatrix_def (d : ℕ) (i j r s : Fin d) :
    axisStepMatrix d i j r s = (if r = s then 1 else 0) + (if r = i ∧ s = j then 1 else 0) := by rfl

/-- Composite `d × d` natural-number exponent matrix `V_ℓ` associated with leaf `l` of `T`. -/
def leafMatrix {d : ℕ} : (T : AxisBlowupTree d) → AxisBlowupLeaf T → Matrix (Fin d) (Fin d) ℕ
  | .leaf, .here => 1
  | .branch i j _ L₁ _, .left l => axisStepMatrix d i j * leafMatrix L₁ l
  | .branch i j _ _ L₂, .right r => axisStepMatrix d j i * leafMatrix L₂ r

@[simp] theorem leafMatrix_here {d : ℕ} : leafMatrix (.leaf : AxisBlowupTree d) .here = 1 := by rfl

@[simp] theorem leafMatrix_left {d : ℕ} (i j : Fin d) (hij : i ≠ j) (L₁ L₂ : AxisBlowupTree d)
    (l : AxisBlowupLeaf L₁) :
    leafMatrix (.branch i j hij L₁ L₂) (.left l) = axisStepMatrix d i j * leafMatrix L₁ l := by rfl

@[simp] theorem leafMatrix_right {d : ℕ} (i j : Fin d) (hij : i ≠ j) (L₁ L₂ : AxisBlowupTree d)
    (r : AxisBlowupLeaf L₂) :
    leafMatrix (.branch i j hij L₁ L₂) (.right r) = axisStepMatrix d j i * leafMatrix L₂ r := by rfl

/-- On `T.bind F`, `leafMatrix` multiplies the leaf matrix of `T` by that of `F`. -/
theorem leafMatrix_bind {d : ℕ} (T : AxisBlowupTree d)
    (F : AxisBlowupLeaf T → AxisBlowupTree d) (l : AxisBlowupLeaf (T.bind F)) :
    leafMatrix (T.bind F) l = leafMatrix T (AxisBlowupLeaf.bindEquiv T F l).1 *
      leafMatrix (F (AxisBlowupLeaf.bindEquiv T F l).1) (AxisBlowupLeaf.bindEquiv T F l).2 := by
  induction T with
  | leaf => change leafMatrix (F .here) l = 1 * leafMatrix (F .here) l; rw [Matrix.one_mul]
  | branch i j _ _ _ ihL ihR =>
    cases l with
    | left l' =>
      exact (congrArg (axisStepMatrix d i j * ·) (ihL (fun a ↦ F (.left a)) l')).trans
        (Matrix.mul_assoc _ _ _).symm
    | right r' =>
      exact (congrArg (axisStepMatrix d j i * ·) (ihR (fun a ↦ F (.right a)) r')).trans
        (Matrix.mul_assoc _ _ _).symm

/-- Formal Jacobian exponent `h_ℓ(s) = (∑_r (V_ℓ)_{r, s}) - 1` of leaf `l` at coordinate `s`. -/
def leafJacExp {d : ℕ} (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) (s : Fin d) : ℕ :=
  (∑ r : Fin d, leafMatrix T l r s) - 1

theorem leafJacExp_def {d : ℕ} (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) (s : Fin d) :
    leafJacExp T l s = (∑ r : Fin d, leafMatrix T l r s) - 1 := by rfl

@[simp] theorem leafJacExp_here {d : ℕ} (s : Fin d) :
    leafJacExp (.leaf : AxisBlowupTree d) .here s = 0 := by simp [leafJacExp_def, Matrix.one_apply]

/-- Composite polynomial coordinate family of leaf `l`, defined inductively via `aeval`. -/
noncomputable def leafChartPoly (R : Type*) [CommSemiring R] {d : ℕ} :
    (T : AxisBlowupTree d) → AxisBlowupLeaf T → Fin d → MvPolynomial (Fin d) R
  | .leaf, .here => X
  | .branch i j _ L₁ _, .left l => fun r ↦ aeval (leafChartPoly R L₁ l) (axisBlowupPoly R d j i r)
  | .branch i j _ _ L₂, .right r' =>
    fun r ↦ aeval (leafChartPoly R L₂ r') (axisBlowupPoly R d i j r)

@[simp] theorem leafChartPoly_here (R : Type*) [CommSemiring R] {d : ℕ} :
    leafChartPoly R (.leaf : AxisBlowupTree d) .here = X := by rfl

@[simp] theorem leafChartPoly_left (R : Type*) [CommSemiring R] {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (L₁ L₂ : AxisBlowupTree d) (l : AxisBlowupLeaf L₁) (r : Fin d) :
    leafChartPoly R (.branch i j hij L₁ L₂) (.left l) r =
      aeval (leafChartPoly R L₁ l) (axisBlowupPoly R d j i r) := by rfl

@[simp] theorem leafChartPoly_right (R : Type*) [CommSemiring R] {d : ℕ} (i j : Fin d)
    (hij : i ≠ j) (L₁ L₂ : AxisBlowupTree d) (r' : AxisBlowupLeaf L₂) (r : Fin d) :
    leafChartPoly R (.branch i j hij L₁ L₂) (.right r') r =
      aeval (leafChartPoly R L₂ r') (axisBlowupPoly R d i j r) := by rfl

private lemma mul_axisStep_apply {d : ℕ} (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℕ)
    (r s : Fin d) : (axisStepMatrix d i j * M) r s = M r s + if r = i then M j s else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ x : Fin d, axisStepMatrix d i j r x * M x s =
      (if x = r then M x s else 0) + (if r = i then if x = j then M x s else 0 else 0) := fun x ↦ by
    rw [axisStepMatrix_def, add_mul]; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']; by_cases hri : r = i <;> simp [hri]

private lemma prod_pow_one_matrix {M : Type*} [CommMonoid M] {d : ℕ} (f : Fin d → M) (r : Fin d) :
    (∏ s : Fin d, f s ^ (1 : Matrix (Fin d) (Fin d) ℕ) r s) = f r := by
  rw [Finset.prod_eq_single r]; · simp
  · intro s _ hsr; rw [Matrix.one_apply]; simp [hsr.symm]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

private lemma prod_mul_axisStep {M : Type*} [CommMonoid M] {d : ℕ} (a b : Fin d)
    (A : Matrix (Fin d) (Fin d) ℕ) (u : Fin d → M) :
    (fun r ↦ ∏ s : Fin d, u s ^ (axisStepMatrix d a b * A) r s) =
      axisBlowupMap d b a (fun r ↦ ∏ s : Fin d, u s ^ A r s) := by
  ext r; simp_rw [mul_axisStep_apply]; by_cases hra : r = a
  · subst hra; simp only [↓reduceIte, axisBlowupMap_target, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [pow_add, mul_comm]
  · simp [hra]

/-- `leafChartPoly R T l` equals the monomial family `r ↦ ∏ s, X s ^ leafMatrix T l r s`. -/
theorem leafChartPoly_eq_prod_X_pow (R : Type*) [CommSemiring R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) (r : Fin d) :
    leafChartPoly R T l r = ∏ s : Fin d, X s ^ leafMatrix T l r s := by
  induction T generalizing r with
  | leaf => cases l; exact (prod_pow_one_matrix X r).symm
  | branch i j _ L₁ L₂ ihL ihR =>
    have haev : ∀ (a b : Fin d) (f : Fin d → MvPolynomial (Fin d) R),
        aeval f (axisBlowupPoly R d b a r) = axisBlowupMap d b a f r := fun a b f ↦ by
      by_cases hra : r = a <;> simp [hra]
    cases l with
    | left l =>
      rw [leafChartPoly_left, haev, show leafChartPoly R L₁ l = _ from funext (ihL l),
        ← congrFun (prod_mul_axisStep i j (leafMatrix L₁ l) X) r, leafMatrix_left]
    | right r' =>
      rw [leafChartPoly_right, haev, show leafChartPoly R L₂ r' = _ from funext (ihR r'),
        ← congrFun (prod_mul_axisStep j i (leafMatrix L₂ r') X) r, leafMatrix_right]

/-- Composite `R`-algebra endomorphism pulling polynomials back along leaf `l` of `T`. -/
noncomputable def leafChartEnd (R : Type*) [CommSemiring R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
  aeval (leafChartPoly R T l)

theorem leafChartEnd_def (R : Type*) [CommSemiring R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) : leafChartEnd R T l = aeval (leafChartPoly R T l) := by rfl

/-- Monomial point map `π_ℓ : R^d → R^d` associated with leaf `l` of `T`. -/
def leafChartMap {R : Type*} [CommMonoid R] {d : ℕ} (T : AxisBlowupTree d) (l : AxisBlowupLeaf T)
    (u : Fin d → R) : Fin d → R := fun r ↦ ∏ s : Fin d, u s ^ leafMatrix T l r s

theorem leafChartMap_def {R : Type*} [CommMonoid R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) (u : Fin d → R) (r : Fin d) :
    leafChartMap T l u r = ∏ s : Fin d, u s ^ leafMatrix T l r s := by rfl

@[simp] theorem leafChartMap_here {R : Type*} [CommMonoid R] {d : ℕ} (u : Fin d → R) :
    leafChartMap (.leaf : AxisBlowupTree d) .here u = u := funext (prod_pow_one_matrix u)

theorem leafChartMap_left {R : Type*} [CommMonoid R] {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (L₁ L₂ : AxisBlowupTree d) (l : AxisBlowupLeaf L₁) (u : Fin d → R) :
    leafChartMap (.branch i j hij L₁ L₂) (.left l) u = axisBlowupMap d j i (leafChartMap L₁ l u) :=
  prod_mul_axisStep i j (leafMatrix L₁ l) u

theorem leafChartMap_right {R : Type*} [CommMonoid R] {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (L₁ L₂ : AxisBlowupTree d) (r' : AxisBlowupLeaf L₂) (u : Fin d → R) :
    leafChartMap (.branch i j hij L₁ L₂) (.right r') u =
      axisBlowupMap d i j (leafChartMap L₂ r' u) := prod_mul_axisStep j i (leafMatrix L₂ r') u

@[simp] theorem eval_leafChartPoly {R : Type*} [CommSemiring R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) (r : Fin d) (u : Fin d → R) :
    eval u (leafChartPoly R T l r) = leafChartMap T l u r := by
  rw [leafChartPoly_eq_prod_X_pow, leafChartMap_def, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

@[simp] theorem eval_leafChartEnd {R : Type*} [CommSemiring R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) (p : MvPolynomial (Fin d) R) (u : Fin d → R) :
    eval u (leafChartEnd R T l p) = eval (leafChartMap T l u) p :=
  AlgHom.congr_fun (algHom_ext (A := R) (g := aeval (leafChartMap T l u))
    (f := (aeval u).comp (leafChartEnd R T l)) fun _ ↦ by simp [leafChartEnd_def]) p

/-- Over `ℤ`, the composite exponent matrix `leafMatrix T l` of every leaf has determinant `1`. -/
theorem det_leafMatrix_int {d : ℕ} (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) :
    ((leafMatrix T l).map Int.ofNat).det = 1 := by
  have hstep : ∀ {i j : Fin d}, i ≠ j → ((axisStepMatrix d i j).map Int.ofNat).det = 1 :=
    fun {i j} hij ↦ by
      rw [det_eq_diag_of_rows_id _ i fun r hri s ↦ by
        change Int.ofNat (axisStepMatrix d i j r s) = _
        by_cases hrs : r = s
        · subst hrs; simp [axisStepMatrix_def, hri]
        · simp [axisStepMatrix_def, hri, hrs, Ne.symm hrs]]
      change Int.ofNat (axisStepMatrix d i j i i) = 1; simp [axisStepMatrix_def, hij]
  have hc : ∀ A : Matrix (Fin d) (Fin d) ℕ, A.map Int.ofNat = (Nat.castRingHom ℤ).mapMatrix A :=
    fun _ ↦ rfl
  induction T with
  | leaf => cases l; rw [leafMatrix_here, hc, map_one, det_one]
  | branch _ _ hij _ _ ihL ihR =>
    cases l with
    | left _ => rw [leafMatrix_left, hc, map_mul, det_mul, ← hc, ← hc, hstep hij, ihL, one_mul]
    | right _ =>
      rw [leafMatrix_right, hc, map_mul, det_mul, ← hc, ← hc, hstep hij.symm, ihR, one_mul]

/-- Every row sum of `leafMatrix T l` is at least `1`. -/
theorem row_sum_leafMatrix_pos {d : ℕ} (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) (r : Fin d) :
    1 ≤ ∑ s : Fin d, leafMatrix T l r s := by
  induction T generalizing r with
  | leaf =>
    cases l; exact le_trans (by simp)
      (Finset.single_le_sum (f := fun s ↦ (1 : Matrix (Fin d) (Fin d) ℕ) r s)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  | branch _ _ _ _ _ ihL ihR =>
    cases l <;> simp only [leafMatrix_left, leafMatrix_right, mul_axisStep_apply,
      Finset.sum_add_distrib] <;> exact le_trans (by solve_by_elim) (Nat.le_add_right _ _)

/-- Every column sum of `leafMatrix T l` is at least `1`. -/
theorem col_sum_leafMatrix_pos {d : ℕ} (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) (s : Fin d) :
    1 ≤ ∑ r : Fin d, leafMatrix T l r s := by
  induction T generalizing s with
  | leaf =>
    cases l; exact le_trans (by simp)
      (Finset.single_le_sum (f := fun r ↦ (1 : Matrix (Fin d) (Fin d) ℕ) r s)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s))
  | branch _ _ _ _ _ ihL ihR =>
    cases l <;> simp only [leafMatrix_left, leafMatrix_right, mul_axisStep_apply,
      Finset.sum_add_distrib] <;> exact le_trans (by solve_by_elim) (Nat.le_add_right _ _)

/-- Adding `1` to `leafJacExp T l s` recovers the `s`-th column sum of `leafMatrix T l`. -/
theorem leafJacExp_add_one {d : ℕ} (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) (s : Fin d) :
    leafJacExp T l s + 1 = ∑ r : Fin d, leafMatrix T l r s :=
  Nat.sub_add_cancel (col_sum_leafMatrix_pos T l s)

/-- Every leaf monomial chart sends the origin `0` to `0`. -/
@[simp] theorem leafChartMap_zero {R : Type*} [CommSemiring R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) : leafChartMap T l (0 : Fin d → R) = 0 := funext fun r ↦ by
  have hpos := row_sum_leafMatrix_pos T l r
  have ⟨s, hs⟩ : ∃ s, leafMatrix T l r s ≠ 0 := by by_contra h; push Not at h; simp [h] at hpos
  exact Finset.prod_eq_zero (Finset.mem_univ s) (zero_pow hs)

/-- The Jacobian determinant of `leafChartPoly R T l` at `u` equals `∏ s, u s ^ leafJacExp T l s`.
-/
theorem det_jacobiMatrixAt_leafChartPoly (R : Type*) [CommRing R] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) (u : Fin d → R) :
    (jacobiMatrixAt (leafChartPoly R T l) u).det = ∏ s : Fin d, u s ^ leafJacExp T l s := by
  have hstep : ∀ {a b : Fin d}, a ≠ b → ∀ (T' : AxisBlowupTree d) (l' : AxisBlowupLeaf T'),
      (jacobiMatrixAt (leafChartPoly R T' l') u).det = ∏ s, u s ^ leafJacExp T' l' s →
      (jacobiMatrixAt (fun r ↦ aeval (leafChartPoly R T' l') (axisBlowupPoly R d b a r)) u).det =
        ∏ s, u s ^ ((∑ r, (axisStepMatrix d a b * leafMatrix T' l') r s) - 1) :=
    fun {a b} hab T' l' ih ↦ by
      rw [det_jacobiMatrixAt_aeval_comp,
        show (fun k ↦ eval u (leafChartPoly R T' l' k)) = leafChartMap T' l' u from
          funext fun k ↦ eval_leafChartPoly T' l' k u,
        det_jacobiMatrixAt_axisBlowupPoly R hab.symm, ih, leafChartMap_def,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ ?_; rw [← pow_add]; congr 1
      have hcol : (∑ r, (axisStepMatrix d a b * leafMatrix T' l') r s) =
          (∑ r, leafMatrix T' l' r s) + leafMatrix T' l' b s := by
        simp [mul_axisStep_apply, Finset.sum_add_distrib]
      have := col_sum_leafMatrix_pos T' l' s; rw [leafJacExp_def, hcol]; omega
  induction T with
  | leaf =>
    cases l; rw [show jacobiMatrixAt (leafChartPoly R (.leaf : AxisBlowupTree d) .here) u = 1 by
      ext r s; rw [leafChartPoly_here, jacobiMatrixAt_apply, pderiv_X, Matrix.one_apply]
      by_cases hrs : r = s <;> simp [hrs], det_one]; simp
  | branch _ _ hij L₁ L₂ ihL ihR =>
    cases l with
    | left l => exact hstep hij L₁ l (ihL l)
    | right r' => exact hstep hij.symm L₂ r' (ihR r')

/-- Over a domain `R`, all coordinates of `leafChartMap T l u` are nonzero iff all `u s ≠ 0`. -/
theorem forall_leafChartMap_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) (u : Fin d → R) :
    (∀ r : Fin d, leafChartMap T l u r ≠ 0) ↔ ∀ s : Fin d, u s ≠ 0 := by
  refine ⟨fun h s hus ↦ ?_, fun h r ↦ ?_⟩
  · have hpos := col_sum_leafMatrix_pos T l s
    have ⟨r, hr⟩ : ∃ r, leafMatrix T l r s ≠ 0 := by by_contra h0; push Not at h0; simp [h0] at hpos
    exact h r (Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hus, zero_pow hr]))
  · rw [leafChartMap_def, Finset.prod_ne_zero_iff]; exact fun s _ ↦ pow_ne_zero _ (h s)

/-- Over an integral domain `R`, `leafChartMap T l` is injective on `{u | ∀ s, u s ≠ 0}`. -/
theorem injOn_leafChartMap_torus {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (T : AxisBlowupTree d) (l : AxisBlowupLeaf T) :
    Set.InjOn (leafChartMap (R := R) T l) {u : Fin d → R | ∀ s, u s ≠ 0} := by
  have hstep : ∀ {a b : Fin d}, a ≠ b →
      Set.InjOn (axisBlowupMap (R := R) d a b) {u : Fin d → R | ∀ s, u s ≠ 0} :=
    fun {a b} hab u hu v _ huv ↦ funext fun k ↦ by
      by_cases hkb : k = b
      · subst hkb; have ha : u a = v a := by simpa [axisBlowupMap_of_ne d hab] using congrFun huv a
        have hk : u a * u k = v a * v k := by simpa [axisBlowupMap_target] using congrFun huv k
        exact mul_left_cancel₀ (hu a) (ha ▸ hk)
      · simpa [axisBlowupMap_of_ne d hkb] using congrFun huv k
  induction T with
  | leaf => cases l; intro _ _ _ _ huv; simpa using huv
  | branch _ _ hij L₁ L₂ ihL ihR =>
    cases l with
    | left l =>
      intro u hu v hv huv; rw [leafChartMap_left, leafChartMap_left] at huv
      exact ihL l hu hv (hstep hij.symm ((forall_leafChartMap_ne_zero_iff L₁ l u).mpr hu)
        ((forall_leafChartMap_ne_zero_iff L₁ l v).mpr hv) huv)
    | right r =>
      intro u hu v hv huv; rw [leafChartMap_right, leafChartMap_right] at huv
      exact ihR r hu hv (hstep hij ((forall_leafChartMap_ne_zero_iff L₂ r u).mpr hu)
        ((forall_leafChartMap_ne_zero_iff L₂ r v).mpr hv) huv)

/-- Over any normed field `K`, `leafChartMap T l` preserves the closed unit polydisk. -/
theorem leafChartMap_mem_polydisk {K : Type*} [NormedField K] {d : ℕ} (T : AxisBlowupTree d)
    (l : AxisBlowupLeaf T) {u : Fin d → K} (hu : ∀ s : Fin d, ‖u s‖ ≤ 1) (r : Fin d) :
    ‖leafChartMap T l u r‖ ≤ 1 := by
  rw [← coe_nnNorm, leafChartMap_def, nnNorm_prod]
  exact_mod_cast Finset.prod_le_one fun s _ ↦ by
    rw [nnNorm_pow]; exact pow_le_one₀ (by positivity) (by exact_mod_cast hu s)

/-- Over any normed field `K`, the closed unit polydisk is covered across the leaves of `T`. -/
theorem exists_leaf_mem_polydisk_leafChartMap_eq {K : Type*} [NormedField K] {d : ℕ}
    (T : AxisBlowupTree d) {x : Fin d → K} (hx : ∀ r : Fin d, ‖x r‖ ≤ 1) :
    ∃ (l : AxisBlowupLeaf T) (u : Fin d → K), (∀ s, ‖u s‖ ≤ 1) ∧ leafChartMap T l u = x := by
  have hlift : ∀ {a b : Fin d}, a ≠ b → ∀ {x : Fin d → K}, (∀ r, ‖x r‖ ≤ 1) → ‖x a‖ ≤ ‖x b‖ →
      ∃ y : Fin d → K, (∀ k, ‖y k‖ ≤ 1) ∧ axisBlowupMap d b a y = x :=
    fun {a b} hab {x} hx hle ↦ ⟨fun k ↦ if k = a then x a / x b else x k, fun k ↦ by
      dsimp only; split_ifs
      · by_cases hxb : x b = 0; · simp [hxb]
        · rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hxb)).mpr hle
      · exact hx k, funext fun k ↦ by
      by_cases hka : k = a
      · subst hka; simp only [axisBlowupMap_target, hab.symm, ↓reduceIte]
        by_cases hxb : x b = 0
        · simp [hxb, norm_le_zero_iff.mp (by simpa [hxb] using hle)]
        · exact mul_div_cancel₀ (x k) hxb
      · simp [hka]⟩
  induction T generalizing x with
  | leaf => exact ⟨.here, x, hx, leafChartMap_here x⟩
  | branch _ _ hij _ _ ihL ihR =>
    rcases le_total ‖x _‖ ‖x _‖ with hle | hle
    · obtain ⟨y, hy, hyx⟩ := hlift hij hx hle; obtain ⟨l, u, hu, hlu⟩ := ihL hy
      exact ⟨.left l, u, hu, by rw [leafChartMap_left, hlu, hyx]⟩
    · obtain ⟨y, hy, hyx⟩ := hlift hij.symm hx hle; obtain ⟨r, u, hu, hru⟩ := ihR hy
      exact ⟨.right r, u, hu, by rw [leafChartMap_right, hru, hyx]⟩

/-- Nonnegative cone subdivision: every `w : Fin d → ℕ` lies in the nonnegative integer cone
spanned by the columns of `leafMatrix T l` for some leaf `l`. -/
theorem exists_leaf_cone_combination {d : ℕ} (T : AxisBlowupTree d) (w : Fin d → ℕ) :
    ∃ (l : AxisBlowupLeaf T) (c : Fin d → ℕ), ∀ r, w r = ∑ s, leafMatrix T l r s * c s := by
  induction T generalizing w with
  | leaf =>
    refine ⟨.here, w, fun r ↦ ?_⟩; rw [leafMatrix_here, Finset.sum_eq_single r]; · simp
    · intro s _ hsr; rw [Matrix.one_apply]; simp [hsr.symm]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  | branch i j hij L₁ L₂ ihL ihR =>
    have hstep : ∀ {a b : Fin d}, a ≠ b → ∀ (M : Matrix (Fin d) (Fin d) ℕ) (c : Fin d → ℕ),
        w b ≤ w a → (∀ r, (if r = a then w a - w b else w r) = ∑ s, M r s * c s) →
        ∀ r, w r = ∑ s, (axisStepMatrix d a b * M) r s * c s := fun {a b} hab M c hle hc r ↦ by
      simp only [mul_axisStep_apply, add_mul, Finset.sum_add_distrib]
      by_cases hra : r = a; · subst hra; simp [← hc, hab.symm, Nat.sub_add_cancel hle]
      · simp [hra, ← hc]
    rcases le_total (w j) (w i) with hle | hle
    · obtain ⟨l, c, hc⟩ := ihL (fun t ↦ if t = i then w i - w j else w t)
      exact ⟨.left l, c, hstep hij (leafMatrix L₁ l) c hle hc⟩
    · obtain ⟨r', c, hc⟩ := ihR (fun t ↦ if t = j then w j - w i else w t)
      exact ⟨.right r', c, hstep hij.symm (leafMatrix L₂ r') c hle hc⟩

/-- Concrete non-vacuity witness on a two-step `AxisBlowupTree 3`: unimodular non-identity
composite exponent matrix, nontrivial Jacobian exponent `leafJacExp = ![0, 1, 2]`, and unit
polydisk covering at `(1/2, 1/3, 1/6) ∈ ℝ³`. -/
theorem exists_nontrivial_axisBlowupTree_witness :
    let T : AxisBlowupTree 3 :=
      .branch 0 1 (by decide) (.branch 1 2 (by decide) .leaf .leaf) .leaf
    let l : AxisBlowupLeaf T := .left (.left .here)
    leafMatrix T l ≠ 1 ∧ ((leafMatrix T l).map Int.ofNat).det = 1 ∧
      leafJacExp T l 1 = 1 ∧ leafJacExp T l 2 = 2 ∧
      (jacobiMatrixAt (leafChartPoly ℚ T l) ![2, 3, 5]).det = 75 ∧
      ∃ (l₀ : AxisBlowupLeaf T) (u : Fin 3 → ℝ),
        (∀ s, ‖u s‖ ≤ 1) ∧ leafChartMap T l₀ u = ![1 / 2, 1 / 3, 1 / 6] := by
  intro T l
  refine ⟨fun h1 ↦ ?_, det_leafMatrix_int T l, by decide, by decide, ?_,
    exists_leaf_mem_polydisk_leafChartMap_eq T fun r ↦ by fin_cases r <;> norm_num⟩
  · have h01 : leafMatrix T l 0 1 = 1 := by decide
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℕ) 0 1 = 0 := by decide
    exact absurd (h01.symm.trans (congrFun (congrFun h1 0) 1)) (by rw [hone]; decide)
  · rw [det_jacobiMatrixAt_leafChartPoly, Fin.prod_univ_three]
    have h0 : leafJacExp T l 0 = 0 := by decide
    have h1 : leafJacExp T l 1 = 1 := by decide
    have h2 : leafJacExp T l 2 = 2 := by decide
    rw [h0, h1, h2]; norm_num

end AxisBlowupTree

end AlgebraicGeometry
