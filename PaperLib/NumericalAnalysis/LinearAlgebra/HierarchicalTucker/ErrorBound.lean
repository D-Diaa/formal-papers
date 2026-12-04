module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalTucker.LayerResiduals
import PaperLib.NumericalAnalysis.LinearAlgebra.HierarchicalTucker.FrobTruncatedSVD

/-!
# Constructive Leaves-to-Root Hierarchical Tucker SVD Error Bounds

This module develops the bottom-up Hierarchical Tucker frontier tree
(`PaperLib.HierarchicalTucker.PartialHT`), single-layer and multi-layer constructive runners
(`PaperLib.HierarchicalTucker.stepPartialHT`, `PaperLib.HierarchicalTucker.runPartialHT`,
`PaperLib.HierarchicalTucker.runPartialHTBuildFromInit`,
`PaperLib.HierarchicalTucker.runPartialHTBuildFromInit_spec`), and the constructive leaves-to-root
HT-SVD approximation theorems for order-`d` tensors (`2d - 3` error terms) inside
`namespace PaperLib.HierarchicalTucker`.

## Main definitions

* `PaperLib.HierarchicalTucker.PartialHT`,
  `PaperLib.HierarchicalTucker.PartialHT.FrontierIndex`,
  `PaperLib.HierarchicalTucker.PartialHT.basisMat`,
  `PaperLib.HierarchicalTucker.PartialHT.IsOrthonormal`,
  `PaperLib.HierarchicalTucker.PartialHT.closeOne`,
  `PaperLib.HierarchicalTucker.PartialHT.init`,
  `PaperLib.HierarchicalTucker.PartialHT.frontierIndexEquivOfDepthLt`,
  `PaperLib.HierarchicalTucker.PartialHT.AgreesFrom`,
  `PaperLib.HierarchicalTucker.PartialHT.AgreesFrom.frontierEquiv`.
* `PaperLib.HierarchicalTucker.truncSVDOnFrontier`,
  `PaperLib.HierarchicalTucker.stepPartialHTBuild`,
  `PaperLib.HierarchicalTucker.runPartialHTBuild`,
  `PaperLib.HierarchicalTucker.runPartialHTBuildFromInit`.

## Main results

* `PaperLib.HierarchicalTucker.PartialHT.isOrthonormalCols_basisMat`,
  `PaperLib.HierarchicalTucker.PartialHT.isOrthonormal_closeOne`,
  `PaperLib.HierarchicalTucker.PartialHT.basisMat_closeOne`,
  `PaperLib.HierarchicalTucker.PartialHT.isOrthonormal_init`,
  `PaperLib.HierarchicalTucker.PartialHT.basisMat_eq_one_submatrix_of_depth_lt`.
* `PaperLib.HierarchicalTucker.truncSVDOnFrontier_spec`,
  `PaperLib.HierarchicalTucker.stepPartialHT`, `PaperLib.HierarchicalTucker.runPartialHT`,
  `PaperLib.HierarchicalTucker.runPartialHTBuildFromInit_spec`.
* `PaperLib.HierarchicalTucker.ht_total_error_of_nodewise_bound`,
  `PaperLib.HierarchicalTucker.exists_ht_leaves_to_root_nodewise`.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012.
  `doi:10.1007/978-3-642-28027-6`
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997.
  `doi:10.1137/1.9780898719574`
* L. Grasedyck, *Hierarchical Singular Value Decomposition of Tensors*, SIAM J. Matrix Anal.
  Appl. 31 (2010), 2029–2054. `doi:10.1137/090764189`
-/

public section

namespace PaperLib.HierarchicalTucker

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius Kronecker

section ConstructiveHTSVD

/-- Bottom-up HT frontier tree at remaining depth `m : ℕ`. -/
inductive PartialHT {d : ℕ} (n : Fin d → ℕ) : DimTree (Fin d) → ℕ → Type
  | done {t : DimTree (Fin d)} (rt : RankTree t) (B : HTBasisTree n rt) : PartialHT n t 0
  | leaf (a : Fin d) (m : ℕ) : PartialHT n (.leaf a) (m + 1)
  | node {l r : DimTree (Fin d)} {m : ℕ} (left : PartialHT n l m) (right : PartialHT n r m) :
      PartialHT n (.node l r) (m + 1)

namespace PartialHT

/-- Active frontier index type of `P : PartialHT n t m`. -/
@[expose, reducible] def FrontierIndex {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → PartialHT n t m → Type
  | _, 0, .done rt _ => Fin rt.rootRank
  | .leaf a, _ + 1, .leaf _ _ => Fin (n a)
  | .node _ _, _ + 1, .node left right => left.FrontierIndex × right.FrontierIndex

/-- Finite type instance on `PartialHT.FrontierIndex`. -/
instance instFintypeFrontierIndex {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t m) → Fintype P.FrontierIndex
  | _, 0, .done rt _ => inferInstanceAs (Fintype (Fin rt.rootRank))
  | .leaf a, _ + 1, .leaf _ _ => inferInstanceAs (Fintype (Fin (n a)))
  | .node _ _, _ + 1, .node left right =>
      let _ := left.instFintypeFrontierIndex; let _ := right.instFintypeFrontierIndex
      inferInstanceAs (Fintype (left.FrontierIndex × right.FrontierIndex))

/-- Decidable equality instance on `PartialHT.FrontierIndex`. -/
instance instDecidableEqFrontierIndex {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t m) → DecidableEq P.FrontierIndex
  | _, 0, .done rt _ => inferInstanceAs (DecidableEq (Fin rt.rootRank))
  | .leaf a, _ + 1, .leaf _ _ => inferInstanceAs (DecidableEq (Fin (n a)))
  | .node _ _, _ + 1, .node left right =>
      let _ := left.instDecidableEqFrontierIndex; let _ := right.instDecidableEqFrontierIndex
      inferInstanceAs (DecidableEq (left.FrontierIndex × right.FrontierIndex))

/-- Full basis matrix `Matrix (t.Index n) P.FrontierIndex ℝ` represented by `P`. -/
def basisMat {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t m) → Matrix (t.Index n) P.FrontierIndex ℝ
  | _, 0, .done _ B => B.basisMat
  | .leaf a, _ + 1, .leaf _ _ => (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ)
  | .node _ _, _ + 1, .node left right => left.basisMat ⊗ₖ right.basisMat

/-- Orthonormality predicate for a `PartialHT` frontier tree. -/
def IsOrthonormal {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → PartialHT n t m → Prop
  | _, 0, .done _ B => B.IsOrthonormal
  | .leaf _, _ + 1, .leaf _ _ => True
  | .node _ _, _ + 1, .node left right => left.IsOrthonormal ∧ right.IsOrthonormal

/-- If `P.IsOrthonormal`, then `P.basisMat` has orthonormal columns. -/
theorem isOrthonormalCols_basisMat {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → {P : PartialHT n t m} → P.IsOrthonormal →
      P.basisMat.IsOrthonormalCols
  | _, 0, .done _ _, hP => HTBasisTree.isOrthonormalCols_basisMat hP
  | .leaf _, _ + 1, .leaf _ _, _ => Matrix.isOrthonormalCols_one
  | .node _ _, _ + 1, .node _ _, hP =>
      (isOrthonormalCols_basisMat hP.1).kronecker (isOrthonormalCols_basisMat hP.2)

/-- Close a layer-`1` frontier `P : PartialHT n t 1` into `(rt : RankTree t) × HTBasisTree n rt`.
-/
def closeOne {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → (P : PartialHT n t 1) → {rk : ℕ} →
      Matrix P.FrontierIndex (Fin rk) ℝ → (rt : RankTree t) × HTBasisTree n rt
  | .leaf _, .leaf _ _, rk, U => ⟨RankTree.leaf rk, HTBasisTree.leaf U⟩
  | .node _ _, .node (.done rl Bl) (.done rr Br), rk, U =>
      ⟨RankTree.node rk rl rr, HTBasisTree.node Bl Br U⟩

@[simp, grind =] theorem rootRank_closeOne {d : ℕ} {n : Fin d → ℕ} {t : DimTree (Fin d)}
    (P : PartialHT n t 1) {rk : ℕ} (U : Matrix P.FrontierIndex (Fin rk) ℝ) :
    (P.closeOne U).1.rootRank = rk := by
  cases P with
  | leaf _ _ => rfl
  | node left right => cases left; cases right; rfl

/-- `closeOne` preserves `IsOrthonormal` when the closing matrix has orthonormal columns. -/
theorem isOrthonormal_closeOne {d : ℕ} {n : Fin d → ℕ} {t : DimTree (Fin d)}
    {P : PartialHT n t 1} (hP : P.IsOrthonormal) {rk : ℕ}
    {U : Matrix P.FrontierIndex (Fin rk) ℝ} (hU : U.IsOrthonormalCols) :
    (P.closeOne U).2.IsOrthonormal := by
  cases P with
  | leaf _ _ => exact hU
  | node left right => cases left; cases right; exact ⟨hP.1, hP.2, hU⟩

/-- Basis matrix of `P.closeOne U` equals `P.basisMat * U` up to `rootRank_closeOne`. -/
theorem basisMat_closeOne {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → (P : PartialHT n t 1) → {rk : ℕ} →
      (U : Matrix P.FrontierIndex (Fin rk) ℝ) →
      (P.closeOne U).2.basisMat =
        (P.basisMat * U).submatrix id (finCongr (P.rootRank_closeOne U))
  | .leaf a, .leaf _ _, rk, U => by
      let U' : Matrix (Fin (n a)) (Fin rk) ℝ := U
      have hL : ((PartialHT.leaf (n := n) a 0).closeOne U).2.basisMat = U' :=
        HTBasisTree.basisMat_leaf _
      have hR : (PartialHT.leaf (n := n) a 0).basisMat * U =
          (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ) * U' := rfl
      rw [hL, hR, Matrix.one_mul]; rfl
  | .node _ _, .node (.done _ _) (.done _ _), _, _ => rfl

/-- Initial uninitialized `PartialHT` frontier at any depth `m > t.depth`. -/
def init {d : ℕ} (n : Fin d → ℕ) :
    (t : DimTree (Fin d)) → (m : ℕ) → t.depth < m → PartialHT n t m
  | _, 0, hm => absurd hm (Nat.not_lt_zero _)
  | .leaf a, m + 1, _ => .leaf a m
  | .node l r, m + 1, hm =>
      have hl : l.depth < m := by simp only [DimTree.depth_node] at hm; omega
      have hr : r.depth < m := by simp only [DimTree.depth_node] at hm; omega
      .node (init n l m hl) (init n r m hr)

/-- Every uninitialized `PartialHT.init` frontier is orthonormal. -/
theorem isOrthonormal_init {d : ℕ} (n : Fin d → ℕ) :
    (t : DimTree (Fin d)) → (m : ℕ) → (hm : t.depth < m) → (init n t m hm).IsOrthonormal
  | _, 0, hm => absurd hm (Nat.not_lt_zero _)
  | .leaf _, _ + 1, _ => trivial
  | .node l r, m + 1, hm =>
      have hl : l.depth < m := by simp only [DimTree.depth_node] at hm; omega
      have hr : r.depth < m := by simp only [DimTree.depth_node] at hm; omega
      ⟨isOrthonormal_init n l m hl, isOrthonormal_init n r m hr⟩

/-- Equivalence `P.FrontierIndex ≃ t.Index n` whenever `t.depth < m`. -/
def frontierIndexEquivOfDepthLt {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t m) → t.depth < m →
      P.FrontierIndex ≃ t.Index n
  | _, 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | .leaf _, _ + 1, .leaf _ _, _ => Equiv.refl _
  | .node l r, m + 1, .node left right, hm =>
      have hl : l.depth < m := by simp only [DimTree.depth_node] at hm; omega
      have hr : r.depth < m := by simp only [DimTree.depth_node] at hm; omega
      (left.frontierIndexEquivOfDepthLt hl).prodCongr (right.frontierIndexEquivOfDepthLt hr)

private lemma frontierIndexEquivOfDepthLt_node {d : ℕ} {n : Fin d → ℕ} {l r : DimTree (Fin d)}
    {m : ℕ} (left : PartialHT n l m) (right : PartialHT n r m)
    (hm : (DimTree.node l r).depth < m + 1) :
    (PartialHT.node left right).frontierIndexEquivOfDepthLt hm =
      (left.frontierIndexEquivOfDepthLt (by simp [DimTree.depth_node] at hm; omega)).prodCongr
        (right.frontierIndexEquivOfDepthLt (by simp [DimTree.depth_node] at hm; omega)) := rfl

/-- Beyond `t.depth`, `P.basisMat` is the identity matrix up to `frontierIndexEquivOfDepthLt`. -/
theorem basisMat_eq_one_submatrix_of_depth_lt {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t m) → (hm : t.depth < m) →
      P.basisMat = (1 : Matrix (t.Index n) (t.Index n) ℝ).submatrix id
        (P.frontierIndexEquivOfDepthLt hm)
  | _, 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | .leaf _, _ + 1, .leaf _ _, _ => rfl
  | .node l r, m + 1, .node left right, hm => by
      have hl : l.depth < m := by simp only [DimTree.depth_node] at hm; omega
      have hr : r.depth < m := by simp only [DimTree.depth_node] at hm; omega
      change left.basisMat ⊗ₖ right.basisMat = _
      rw [basisMat_eq_one_submatrix_of_depth_lt left hl,
        basisMat_eq_one_submatrix_of_depth_lt right hr, frontierIndexEquivOfDepthLt_node]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change _ = Matrix.submatrix (1 : Matrix (l.Index n × r.Index n) (l.Index n × r.Index n) ℝ)
        id ((left.frontierIndexEquivOfDepthLt hl).prodCongr
          (right.frontierIndexEquivOfDepthLt hr)) (i₁, i₂) (j₁, j₂)
      simp only [Matrix.kronecker_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        Equiv.prodCongr_apply]
      by_cases h1 : i₁ = (left.frontierIndexEquivOfDepthLt hl) j₁ <;>
        by_cases h2 : i₂ = (right.frontierIndexEquivOfDepthLt hr) j₂ <;> simp [h1, h2]

/-- Witness that a completed `HTBasisTree n rt` agrees with `P : PartialHT n t m` on all closed
subtrees at remaining depth `≥ m`. -/
def AgreesFrom {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → PartialHT n t m →
    {rt : RankTree t} → HTBasisTree n rt → Prop
  | _, 0, .done rt' B', rt, B => rt' = rt ∧ HEq B' B
  | .leaf _, _ + 1, .leaf _ _, .leaf _, .leaf _ => True
  | .node _ _, _ + 1, .node left right, .node _ _ _, .node Bl Br _ =>
      left.AgreesFrom Bl ∧ right.AgreesFrom Br

/-- Canonical index equivalence `P.FrontierIndex ≃ rt.LayerIndex n m` induced by `P.AgreesFrom B`.
-/
def AgreesFrom.frontierEquiv {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {m : ℕ} → {P : PartialHT n t m} →
    {rt : RankTree t} → {B : HTBasisTree n rt} →
    P.AgreesFrom B → P.FrontierIndex ≃ rt.LayerIndex n m
  | _, 0, .done _ _, _, _, h => finCongr (congrArg RankTree.rootRank h.1)
  | .leaf _, _ + 1, .leaf _ _, .leaf _, .leaf _, _ => Equiv.refl _
  | .node _ _, _ + 1, .node _ _, .node _ _ _, .node _ _ _, h =>
      h.1.frontierEquiv.prodCongr h.2.frontierEquiv

/-- A closed frontier `PartialHT.done rt B` agrees with `B`. -/
lemma AgreesFrom.done {d : ℕ} {n : Fin d → ℕ} {t : DimTree (Fin d)} {rt : RankTree t}
    (B : HTBasisTree n rt) : (PartialHT.done rt B).AgreesFrom B :=
  ⟨rfl, .rfl⟩

/-- An internal-node frontier agrees with `HTBasisTree.node Bl Br U` whenever its left and right
subfrontiers agree with `Bl` and `Br`. -/
lemma AgreesFrom.node {d : ℕ} {n : Fin d → ℕ} {l r : DimTree (Fin d)} {m rk : ℕ}
    {rl : RankTree l} {rr : RankTree r} {left : PartialHT n l m} {right : PartialHT n r m}
    {Bl : HTBasisTree n rl} {Br : HTBasisTree n rr}
    (U : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ)
    (hl : left.AgreesFrom Bl) (hr : right.AgreesFrom Br) :
    (PartialHT.node left right).AgreesFrom (.node Bl Br U) :=
  ⟨hl, hr⟩

/-- Any layer-`1` frontier `P` agrees with the basis tree `(P.closeOne U).2` produced by closing
`P` with `U`. -/
lemma AgreesFrom.closeOne {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → (P : PartialHT n t 1) → {rk : ℕ} →
    (U : Matrix P.FrontierIndex (Fin rk) ℝ) → P.AgreesFrom (P.closeOne U).2
  | .leaf _, .leaf _ _, _, _ => trivial
  | .node _ _, .node (.done _ _) (.done _ _), _, _ => ⟨⟨rfl, .rfl⟩, ⟨rfl, .rfl⟩⟩

end PartialHT

private lemma transpose_one_submatrix_mul {α α' γ : Type*} [Fintype α] [DecidableEq α]
    (e : α' ≃ α) (Y : Matrix α γ ℝ) :
    ((1 : Matrix α α ℝ).submatrix id e)ᵀ * Y = Y.submatrix e id := by
  ext j b; rw [Matrix.mul_apply]; simp [Matrix.one_apply]

private lemma frobenius_norm_submatrix_equiv {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β) (A : Matrix α β ℝ) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    ← e₁.sum_comp (fun i ↦ ∑ j : β, A i j * A i j)]
  exact Finset.sum_congr rfl fun i _ ↦ e₂.sum_comp fun j ↦ A (e₁ i) j * A (e₁ i) j

/-- Constructive Frobenius error-truncated SVD column basis on an arbitrary finite row/column
index pair `(α, β)` at tolerance `tol ≥ 0`, having rank `PaperLib.Matrix.frobTruncRank`. -/
noncomputable def truncSVDOnFrontier {α β : Type*} [Fintype α] [Fintype β]
    (C : Matrix α β ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    (rk : ℕ) × Matrix α (Fin rk) ℝ :=
  let eα := Fintype.equivFin α; let eβ := Fintype.equivFin β
  let Cflat := C.submatrix eα.symm eβ.symm
  ⟨PaperLib.Matrix.frobTruncRank Cflat tol,
    (Classical.choose (PaperLib.Matrix.exists_isFrobTruncatedSVD Cflat htol)).submatrix eα id⟩

/-- Specification of `truncSVDOnFrontier`: the returned matrix has orthonormal columns,
its orthogonal-projection residual has Frobenius norm at most `tol`, and the squared Frobenius
norm drop is at most `tol ^ 2`. -/
theorem truncSVDOnFrontier_spec {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (C : Matrix α β ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    let res := truncSVDOnFrontier C htol
    res.2.IsOrthonormalCols ∧
      ‖(1 - res.2 * res.2ᵀ) * C‖ ≤ tol ∧
      ‖C‖ ^ 2 - ‖res.2ᵀ * C‖ ^ 2 ≤ tol ^ 2 := by
  let eα := Fintype.equivFin α; let eβ := Fintype.equivFin β
  let Cflat := C.submatrix eα.symm eβ.symm
  have hUflat := Classical.choose_spec (PaperLib.Matrix.exists_isFrobTruncatedSVD Cflat htol)
  let Uflat := Classical.choose (PaperLib.Matrix.exists_isFrobTruncatedSVD Cflat htol)
  let U : Matrix α (Fin (PaperLib.Matrix.frobTruncRank Cflat tol)) ℝ := Uflat.submatrix eα id
  have hU : U.IsOrthonormalCols := hUflat.isOrthonormalCols.submatrix_left eα
  have hsub : (1 - U * Uᵀ) * C = ((1 - Uflat * Uflatᵀ) * Cflat).submatrix eα eβ := by
    ext a b
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.submatrix_apply,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    have h1 : C a b = Cflat (eα a) (eβ b) := by simp [Cflat]
    have h2 : ((U * Uᵀ) * C) a b = ((Uflat * Uflatᵀ) * Cflat) (eα a) (eβ b) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [← eα.sum_comp (fun x ↦ (Uflat * Uflatᵀ) (eα a) x * Cflat x (eβ b))]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      simp [Matrix.mul_apply, U, Cflat]
    rw [h1, h2]
  have hres : ‖(1 - U * Uᵀ) * C‖ ≤ tol := by
    rw [hsub, frobenius_norm_submatrix_equiv eα eβ]
    exact hUflat.norm_residual_le
  refine ⟨hU, hres, ?_⟩
  change ‖C‖ ^ 2 - ‖Uᵀ * C‖ ^ 2 ≤ tol ^ 2
  rw [← PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq hU C]
  exact pow_le_pow_left₀ (norm_nonneg _) hres 2

/-- **Single-layer constructive bottom-up frontier builder**: advances `P : PartialHT n t (m + 1)`
to remaining depth `m` using `truncSVDOnFrontier` at tolerance `tol ≥ 0`. -/
noncomputable def stepPartialHTBuild {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β] :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t (m + 1)) →
    (C : Matrix P.FrontierIndex β ℝ) → {tol : ℝ} → 0 ≤ tol →
    (P' : PartialHT n t m) × Matrix P.FrontierIndex P'.FrontierIndex ℝ
  | .leaf _, 0, .leaf _ _, C, _, htol =>
      let res := truncSVDOnFrontier C htol
      ⟨.done (.leaf res.1) (.leaf res.2), res.2⟩
  | .node _ _, 0, .node (.done rl Bl) (.done rr Br), C, _, htol =>
      let res := truncSVDOnFrontier C htol
      ⟨.done (.node res.1 rl rr) (.node Bl Br res.2), res.2⟩
  | .leaf a, m + 1, .leaf _ _, _, _, _ =>
      ⟨.leaf a m, (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ)⟩
  | .node _ _, _ + 1, .node left right, C, _, htol =>
      let ⟨Pl', Ll⟩ := stepPartialHTBuild left (flattenLeft C) htol
      let ⟨Pr', Lr⟩ := stepPartialHTBuild right (flattenRight C) htol
      ⟨.node Pl' Pr', Ll ⊗ₖ Lr⟩

/-- **Multi-layer constructive bottom-up frontier builder**: iterates `stepPartialHTBuild` for `s`
layers from `lo + s` down to `lo`. -/
noncomputable def runPartialHTBuild {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β]
    {t : DimTree (Fin d)} (lo : ℕ) :
    (s : ℕ) → (P : PartialHT n t (lo + s)) → (C : Matrix P.FrontierIndex β ℝ) →
    {tol : ℝ} → 0 ≤ tol →
    (P' : PartialHT n t lo) × Matrix P.FrontierIndex P'.FrontierIndex ℝ
  | 0, P, _, _, _ => ⟨P, 1⟩
  | s + 1, P, C, _, htol =>
      let ⟨P_mid, L⟩ := stepPartialHTBuild P C htol
      let ⟨P', Q'⟩ := runPartialHTBuild lo s P_mid (Lᵀ * C) htol
      ⟨P', L * Q'⟩

private lemma PartialHT.AgreesFrom.step {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β] :
    {t : DimTree (Fin d)} → {m : ℕ} → {P : PartialHT n t (m + 1)} →
    {C : Matrix P.FrontierIndex β ℝ} → {tol : ℝ} → {htol : 0 ≤ tol} →
    {rt : RankTree t} → {B : HTBasisTree n rt} →
    (stepPartialHTBuild P C htol).1.AgreesFrom B → P.AgreesFrom B
  | .leaf _, 0, .leaf _ _, _, _, _, .leaf _, .leaf _, _ => trivial
  | .node _ _, 0, .node (.done _ _) (.done _ _), _, _, _, .node _ _ _, .node _ _ _, h => by
      obtain ⟨hrt, hB⟩ := h
      cases hrt; cases hB
      exact ⟨⟨rfl, .rfl⟩, ⟨rfl, .rfl⟩⟩
  | .leaf _, _ + 1, .leaf _ _, _, _, _, .leaf _, .leaf _, _ => trivial
  | .node _ _, _ + 1, .node _ _, _, _, _, .node _ _ _, .node _ _ _, h => ⟨h.1.step, h.2.step⟩

private lemma frobenius_norm_one_sub_mul_transpose_submatrix_right {α β β' γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [Fintype β'] [Fintype γ]
    (U : Matrix α γ ℝ) (eβ : β' ≃ β) (C : Matrix α β ℝ) :
    ‖(1 - U * Uᵀ) * C.submatrix id eβ‖ = ‖(1 - U * Uᵀ) * C‖ := by
  have h : (1 - U * Uᵀ) * C.submatrix id eβ = ((1 - U * Uᵀ) * C).submatrix id eβ := by
    ext i b'; simp [Matrix.mul_apply]
  rw [h]
  exact frobenius_norm_submatrix_equiv (Equiv.refl α) eβ _

private lemma layerResiduals_mem_of_submatrix_right {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → {rt : RankTree t} → (B : HTBasisTree n rt) → (k : ℕ) →
    {γ₁ γ₂ : Type*} → [Fintype γ₁] → [Fintype γ₂] → (eγ : γ₂ ≃ γ₁) →
    (M : Matrix (rt.LayerIndex n (k + 1)) γ₁ ℝ) → {x : ℝ} →
    x ∈ B.layerResiduals k (M.submatrix id eγ) → x ∈ B.layerResiduals k M
  | .leaf _, .leaf _, .leaf _, 0, _, _, _, _, _, _, _, hx => by
      rw [HTBasisTree.layerResiduals_leaf_zero, List.mem_singleton] at hx ⊢
      rwa [frobenius_norm_one_sub_mul_transpose_submatrix_right] at hx
  | .leaf _, .leaf _, .leaf _, _ + 1, _, _, _, _, _, _, _, hx => by
      rw [HTBasisTree.layerResiduals_leaf_succ] at hx; cases hx
  | .node _ _, .node _ _ _, .node _ _ _, 0, _, _, _, _, _, _, _, hx => by
      rw [HTBasisTree.layerResiduals_node_zero, List.mem_singleton] at hx ⊢
      rwa [frobenius_norm_one_sub_mul_transpose_submatrix_right] at hx
  | .node _ _, .node _ _ _, .node Bl Br _, k + 1, _, _, _, _, eγ, M, _, hx => by
      rw [HTBasisTree.layerResiduals_node_succ, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · have hfl : flattenLeft (M.submatrix id eγ) =
            (flattenLeft M).submatrix id ((Equiv.refl _).prodCongr eγ) := by
          ext i₁ ⟨j₂, b⟩; simp [flattenLeft_apply]
        rw [hfl] at hx
        exact Or.inl (layerResiduals_mem_of_submatrix_right Bl k ((Equiv.refl _).prodCongr eγ)
          (flattenLeft M) hx)
      · have hfr : flattenRight (M.submatrix id eγ) =
            (flattenRight M).submatrix id ((Equiv.refl _).prodCongr eγ) := by
          ext i₂ ⟨j₁, b⟩; simp [flattenRight_apply]
        rw [hfr] at hx
        exact Or.inr (layerResiduals_mem_of_submatrix_right Br k ((Equiv.refl _).prodCongr eγ)
          (flattenRight M) hx)

private lemma stepPartialHTBuild_layer_props {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β] :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t (m + 1)) →
    (C : Matrix P.FrontierIndex β ℝ) → {tol : ℝ} → (htol : 0 ≤ tol) →
    {rt : RankTree t} → {B : HTBasisTree n rt} →
    (hB : (stepPartialHTBuild P C htol).1.AgreesFrom B) →
    (∀ x y, (stepPartialHTBuild P C htol).2 x y =
      B.layerMat m (hB.step.frontierEquiv x) (hB.frontierEquiv y)) ∧
    (∀ r ∈ B.layerResiduals m (C.submatrix hB.step.frontierEquiv.symm id), r ≤ tol)
  | .leaf a, 0, .leaf _ _, C, _, htol, .leaf _, .leaf _, hB => by
      obtain ⟨hrt, hBeq⟩ := hB
      cases hrt; cases hBeq
      let C' : Matrix (Fin (n a)) β ℝ := C
      have hspec := truncSVDOnFrontier_spec C' htol
      refine ⟨fun _ _ ↦ rfl, fun r hr ↦ ?_⟩
      change r ∈ (HTBasisTree.leaf (truncSVDOnFrontier C' htol).2).layerResiduals 0 C' at hr
      rw [HTBasisTree.layerResiduals_leaf_zero, List.mem_singleton] at hr
      exact hr ▸ hspec.2.1
  | .node l r, 0, .node (.done rl Bl) (.done rr Br), C, _, htol, .node _ _ _, .node _ _ _, hB => by
      obtain ⟨hrt, hBeq⟩ := hB
      cases hrt; cases hBeq
      let C' : Matrix (Fin rl.rootRank × Fin rr.rootRank) β ℝ := C
      have hspec := truncSVDOnFrontier_spec C' htol
      refine ⟨fun _ _ ↦ rfl, fun r hr ↦ ?_⟩
      change r ∈ (HTBasisTree.node Bl Br (truncSVDOnFrontier C' htol).2).layerResiduals 0 C' at hr
      rw [HTBasisTree.layerResiduals_node_zero, List.mem_singleton] at hr
      exact hr ▸ hspec.2.1
  | .leaf a, m + 1, .leaf _ _, _, _, _, .leaf _, .leaf _, _ => by
      refine ⟨fun _ _ ↦ rfl, fun r hr ↦ ?_⟩
      rw [HTBasisTree.layerResiduals_leaf_succ] at hr; cases hr
  | .node l r, m + 1, .node left right, C, _, htol, .node _ rl rr, .node Bl Br U, hB => by
      let C' : Matrix (left.FrontierIndex × right.FrontierIndex) β ℝ := C
      obtain ⟨hmatl, hresl⟩ := stepPartialHTBuild_layer_props left (flattenLeft C') htol hB.1
      obtain ⟨hmatr, hresr⟩ := stepPartialHTBuild_layer_props right (flattenRight C') htol hB.2
      refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ ?_, fun res hres ↦ ?_⟩
      · change ((stepPartialHTBuild left (flattenLeft C') htol).2 ⊗ₖ
            (stepPartialHTBuild right (flattenRight C') htol).2) (x₁, x₂) (y₁, y₂) =
          (Bl.layerMat m ⊗ₖ Br.layerMat m)
            (hB.1.step.frontierEquiv x₁, hB.2.step.frontierEquiv x₂)
            (hB.1.frontierEquiv y₁, hB.2.frontierEquiv y₂)
        simp only [Matrix.kronecker_apply]
        rw [hmatl x₁ y₁, hmatr x₂ y₂]
      · rw [HTBasisTree.layerResiduals_node_succ, List.mem_append] at hres
        have hflL : flattenLeft (C'.submatrix (hB.1.step.frontierEquiv.prodCongr
            hB.2.step.frontierEquiv).symm id) =
            ((flattenLeft C').submatrix hB.1.step.frontierEquiv.symm id).submatrix id
              (hB.2.step.frontierEquiv.symm.prodCongr (Equiv.refl β)) := by
          ext i₁ ⟨j₂, b⟩; simp [flattenLeft_apply]
        have hflR : flattenRight (C'.submatrix (hB.1.step.frontierEquiv.prodCongr
            hB.2.step.frontierEquiv).symm id) =
            ((flattenRight C').submatrix hB.2.step.frontierEquiv.symm id).submatrix id
              (hB.1.step.frontierEquiv.symm.prodCongr (Equiv.refl β)) := by
          ext i₂ ⟨j₁, b⟩; simp [flattenRight_apply]
        rcases hres with hres | hres
        · change res ∈ Bl.layerResiduals m
            (flattenLeft (C'.submatrix (hB.1.step.frontierEquiv.prodCongr
              hB.2.step.frontierEquiv).symm id)) at hres
          rw [hflL] at hres
          exact hresl res (layerResiduals_mem_of_submatrix_right Bl m _ _ hres)
        · change res ∈ Br.layerResiduals m
            (flattenRight (C'.submatrix (hB.1.step.frontierEquiv.prodCongr
              hB.2.step.frontierEquiv).symm id)) at hres
          rw [hflR] at hres
          exact hresr res (layerResiduals_mem_of_submatrix_right Br m _ _ hres)

private lemma stepPartialHTBuild_spec {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β] :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t (m + 1)) → P.IsOrthonormal →
    (C : Matrix P.FrontierIndex β ℝ) → {tol : ℝ} → (htol : 0 ≤ tol) →
    let step := stepPartialHTBuild P C htol
    step.1.IsOrthonormal ∧ step.2.IsOrthonormalCols ∧ step.1.basisMat = P.basisMat * step.2 ∧
      ‖C‖ ^ 2 - ‖step.2ᵀ * C‖ ^ 2 ≤ (t.layerNodeCount m : ℝ) * tol ^ 2
  | .leaf a, 0, .leaf _ _, _, C, tol, htol => by
      let C' : Matrix (Fin (n a)) β ℝ := C
      have hspec := truncSVDOnFrontier_spec C' htol
      let U := (truncSVDOnFrontier C' htol).2
      refine ⟨hspec.1, hspec.1, ?_, ?_⟩
      · change (HTBasisTree.leaf U).basisMat = (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ) * U
        rw [HTBasisTree.basisMat_leaf, Matrix.one_mul]
      · change ‖C'‖ ^ 2 - ‖Uᵀ * C'‖ ^ 2 ≤ ((DimTree.leaf a).layerNodeCount 0 : ℝ) * tol ^ 2
        rw [DimTree.layerNodeCount_zero, Nat.cast_one, one_mul]
        exact hspec.2.2
  | .node l r, 0, .node (.done rl Bl) (.done rr Br), hP, C, tol, htol => by
      let C' : Matrix (Fin rl.rootRank × Fin rr.rootRank) β ℝ := C
      have hspec := truncSVDOnFrontier_spec C' htol
      let U := (truncSVDOnFrontier C' htol).2
      refine ⟨⟨hP.1, hP.2, hspec.1⟩, hspec.1, rfl, ?_⟩
      change ‖C'‖ ^ 2 - ‖Uᵀ * C'‖ ^ 2 ≤ ((DimTree.node l r).layerNodeCount 0 : ℝ) * tol ^ 2
      rw [DimTree.layerNodeCount_zero, Nat.cast_one, one_mul]
      exact hspec.2.2
  | .leaf a, m + 1, .leaf _ _, _, C, _, _ => by
      let C' : Matrix (Fin (n a)) β ℝ := C
      refine ⟨trivial, Matrix.isOrthonormalCols_one, ?_, ?_⟩
      · change (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ) =
          (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ) * (1 : Matrix (Fin (n a)) (Fin (n a)) ℝ)
        exact (Matrix.one_mul _).symm
      · change ‖C'‖ ^ 2 - ‖(1 : Matrix (Fin (n a)) (Fin (n a)) ℝ)ᵀ * C'‖ ^ 2 ≤ _
        rw [Matrix.transpose_one, Matrix.one_mul, sub_self, DimTree.layerNodeCount_leaf_succ,
          Nat.cast_zero, zero_mul]
  | .node l r, m + 1, .node left right, hP, C, _, htol => by
      have ihl := stepPartialHTBuild_spec left hP.1 (flattenLeft C) htol
      have ihr := stepPartialHTBuild_spec right hP.2 (flattenRight C) htol
      refine ⟨⟨ihl.1, ihr.1⟩, ihl.2.1.kronecker ihr.2.1, ?_, ?_⟩
      · change (stepPartialHTBuild left _ htol).1.basisMat ⊗ₖ
            (stepPartialHTBuild right _ htol).1.basisMat =
          (left.basisMat ⊗ₖ right.basisMat) *
            ((stepPartialHTBuild left _ htol).2 ⊗ₖ (stepPartialHTBuild right _ htol).2)
        rw [← Matrix.mul_kronecker_mul, ihl.2.2.1, ihr.2.2.1]
      · have h2 := twoMode_sq_frobeniusNorm_sub_kronecker_mul_le ihl.2.1 ihr.2.1 C
        rw [PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq ihl.2.1 (flattenLeft C),
          PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq ihr.2.1 (flattenRight C)] at h2
        rw [DimTree.layerNodeCount_node_succ, Nat.cast_add, add_mul]
        exact h2.trans (add_le_add ihl.2.2.2 ihr.2.2.2)

private lemma runPartialHTBuild_spec {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β]
    {t : DimTree (Fin d)} (lo s : ℕ) (P : PartialHT n t (lo + s)) (hP : P.IsOrthonormal)
    (C : Matrix P.FrontierIndex β ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    let run := runPartialHTBuild lo s P C htol
    run.1.IsOrthonormal ∧ run.2.IsOrthonormalCols ∧ run.1.basisMat = P.basisMat * run.2 ∧
      ‖C‖ ^ 2 - ‖run.2ᵀ * C‖ ^ 2 ≤
        (∑ k ∈ Finset.Ico lo (lo + s), (t.layerNodeCount k : ℝ)) * tol ^ 2 := by
  induction s with
  | zero =>
      dsimp only [runPartialHTBuild]
      refine ⟨hP, Matrix.isOrthonormalCols_one, (Matrix.mul_one _).symm, ?_⟩
      rw [Matrix.transpose_one, Matrix.one_mul, sub_self]
      simp
  | succ s ih =>
      have hmid := stepPartialHTBuild_spec P hP C htol
      let step := stepPartialHTBuild P C htol
      have htail := ih step.1 hmid.1 (step.2ᵀ * C)
      let tail := runPartialHTBuild lo s step.1 (step.2ᵀ * C) htol
      dsimp only [runPartialHTBuild]
      refine ⟨htail.1, hmid.2.1.mul htail.2.1, ?_, ?_⟩
      · change tail.1.basisMat = P.basisMat * (step.2 * tail.2)
        rw [htail.2.2.1, hmid.2.2.1, Matrix.mul_assoc]
      · change ‖C‖ ^ 2 - ‖(step.2 * tail.2)ᵀ * C‖ ^ 2 ≤ _
        have herr_mid : ‖C‖ ^ 2 - ‖step.2ᵀ * C‖ ^ 2 ≤
            (t.layerNodeCount (lo + s) : ℝ) * tol ^ 2 := hmid.2.2.2
        have herr_tail : ‖step.2ᵀ * C‖ ^ 2 - ‖tail.2ᵀ * (step.2ᵀ * C)‖ ^ 2 ≤
            (∑ k ∈ Finset.Ico lo (lo + s), (t.layerNodeCount k : ℝ)) * tol ^ 2 := htail.2.2.2
        rw [Matrix.transpose_mul, Matrix.mul_assoc,
          show Finset.Ico lo (lo + (s + 1)) = insert (lo + s) (Finset.Ico lo (lo + s)) from by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), add_mul]
        linarith

private lemma runPartialHTBuild_residuals {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β]
    {t : DimTree (Fin d)} (lo s : ℕ) (hs : lo + s ≤ t.depth + 1)
    (P : PartialHT n t (lo + s)) (C : Matrix P.FrontierIndex β ℝ)
    {tol : ℝ} (htol : 0 ≤ tol) {rt : RankTree t} {B : HTBasisTree n rt}
    (Y_tree : Matrix (t.Index n) β ℝ)
    (hB : (runPartialHTBuild lo s P C htol).1.AgreesFrom B) :
    ∃ hP : P.AgreesFrom B,
      (C = (B.layerContracted Y_tree (lo + s)).submatrix hP.frontierEquiv id →
        ∀ k ∈ Finset.Ico lo (lo + s),
          ∀ r ∈ B.layerResiduals k (B.layerContracted Y_tree (k + 1)), r ≤ tol) := by
  induction s with
  | zero =>
      exact ⟨hB, fun _ k hk ↦ by simp at hk⟩
  | succ s ih =>
      obtain ⟨hmid, hres_tail⟩ := ih (by omega) (stepPartialHTBuild P C htol).1
        ((stepPartialHTBuild P C htol).2ᵀ * C) hB
      let hP : P.AgreesFrom B := hmid.step
      refine ⟨hP, fun hC k hk ↦ ?_⟩
      obtain ⟨hmat, hres_top⟩ := stepPartialHTBuild_layer_props (m := lo + s) P C htol hmid
      have hC_unsub : B.layerContracted Y_tree (lo + s + 1) =
          C.submatrix hP.frontierEquiv.symm id := by
        change B.layerContracted Y_tree (lo + (s + 1)) = _
        rw [hC]; ext i b; simp
      have hmid_eq : (stepPartialHTBuild P C htol).2ᵀ * C =
          (B.layerContracted Y_tree (lo + s)).submatrix hmid.frontierEquiv id := by
        rw [B.layerContracted_of_le_depth Y_tree (by omega : lo + s ≤ t.depth), hC_unsub]
        ext y b
        change (∑ x : P.FrontierIndex, (stepPartialHTBuild P C htol).2 x y * C x b) =
          ∑ x : rt.LayerIndex n (lo + s + 1),
            B.layerMat (lo + s) x (hmid.frontierEquiv y) *
              (C.submatrix hP.frontierEquiv.symm id) x b
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (hP.frontierEquiv.sum_comp _)
        rw [hmat x y]
        simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
      simp only [Finset.mem_Ico] at hk
      by_cases htop : k = lo + s
      · subst htop
        rw [hC_unsub]
        exact hres_top
      · exact hres_tail hmid_eq k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩)

/-- **Single-layer bottom-up frontier step**: advances `P : PartialHT n t (m + 1)` to layer `m`. -/
theorem stepPartialHT {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β] :
    {t : DimTree (Fin d)} → {m : ℕ} → (P : PartialHT n t (m + 1)) → P.IsOrthonormal →
      (C : Matrix P.FrontierIndex β ℝ) → {tol : ℝ} → 0 ≤ tol →
      ∃ (P' : PartialHT n t m) (L : Matrix P.FrontierIndex P'.FrontierIndex ℝ),
        P'.IsOrthonormal ∧ L.IsOrthonormalCols ∧ P'.basisMat = P.basisMat * L ∧
          ‖C‖ ^ 2 - ‖Lᵀ * C‖ ^ 2 ≤ (t.layerNodeCount m : ℝ) * tol ^ 2 := by
  intro t m P hP C tol htol
  have h := stepPartialHTBuild_spec P hP C htol
  exact ⟨(stepPartialHTBuild P C htol).1, (stepPartialHTBuild P C htol).2,
    h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Multi-layer bottom-up runner**: iterates `stepPartialHT` for `s` layers from `lo + s` down
to `lo`. -/
theorem runPartialHT {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β] {t : DimTree (Fin d)}
    (lo s : ℕ) (P : PartialHT n t (lo + s)) (hP : P.IsOrthonormal)
    (C : Matrix P.FrontierIndex β ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    ∃ (P' : PartialHT n t lo) (Q : Matrix P.FrontierIndex P'.FrontierIndex ℝ),
      P'.IsOrthonormal ∧ Q.IsOrthonormalCols ∧ P'.basisMat = P.basisMat * Q ∧
        ‖C‖ ^ 2 - ‖Qᵀ * C‖ ^ 2 ≤
          (∑ k ∈ Finset.Ico lo (lo + s), (t.layerNodeCount k : ℝ)) * tol ^ 2 := by
  have h := runPartialHTBuild_spec lo s P hP C htol
  exact ⟨(runPartialHTBuild lo s P C htol).1, (runPartialHTBuild lo s P C htol).2,
    h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private lemma agreesFrom_init_frontierEquiv {d : ℕ} {n : Fin d → ℕ} :
    (t : DimTree (Fin d)) → (m : ℕ) → (hm : t.depth < m) →
    {rt : RankTree t} → {B : HTBasisTree n rt} →
    (hinit : (PartialHT.init n t m hm).AgreesFrom B) →
    hinit.frontierEquiv =
      ((PartialHT.init n t m hm).frontierIndexEquivOfDepthLt hm).trans
        (rt.layerIndexEquivOfDepthLt n hm).symm
  | _, 0, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | .leaf _, _ + 1, _, .leaf _, .leaf _, _ =>
      Equiv.ext fun _ ↦ by
        simp only [Equiv.trans_apply, RankTree.layerIndexEquivOfDepthLt_leaf, Equiv.refl_symm,
          Equiv.refl_apply]
        rfl
  | .node l r, m + 1, hm, .node _ rl rr, .node Bl Br _, hinit => by
      refine Equiv.ext fun ⟨x₁, x₂⟩ ↦ ?_
      have hl_lt : l.depth < m := by simp only [DimTree.depth_node] at hm; omega
      have hr_lt : r.depth < m := by simp only [DimTree.depth_node] at hm; omega
      have h1 := Equiv.congr_fun (agreesFrom_init_frontierEquiv l m hl_lt hinit.1) x₁
      have h2 := Equiv.congr_fun (agreesFrom_init_frontierEquiv r m hr_lt hinit.2) x₂
      simp only [Equiv.trans_apply, RankTree.layerIndexEquivOfDepthLt_node,
        Equiv.prodCongr_symm] at h1 h2 ⊢
      exact Prod.ext h1 h2

/-- Constructive multi-layer bottom-up frontier builder initialized from `PartialHT.init` at
starting depth `lo + s = t.depth + 1`. -/
noncomputable def runPartialHTBuildFromInit {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β]
    {t : DimTree (Fin d)} {lo s : ℕ} (hs : lo + s = t.depth + 1)
    (Y_tree : Matrix (t.Index n) β ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    PartialHT n t lo :=
  have hm : t.depth < lo + s := by omega
  let P_init := PartialHT.init n t (lo + s) hm
  let Y0 : Matrix P_init.FrontierIndex β ℝ :=
    Y_tree.submatrix (P_init.frontierIndexEquivOfDepthLt hm) id
  (runPartialHTBuild lo s P_init Y0 htol).1

/-- Correctness specification of `runPartialHTBuildFromInit`: produces an orthonormal frontier at
remaining depth `lo`, bounds the squared Frobenius norm drop across `lo ≤ k < lo + s`, and bounds
all nodewise layer residuals of any agreeing completed `HTBasisTree` by `tol`. -/
theorem runPartialHTBuildFromInit_spec {d : ℕ} {n : Fin d → ℕ} {β : Type*} [Fintype β]
    {t : DimTree (Fin d)} {lo s : ℕ} (hs : lo + s = t.depth + 1)
    (Y_tree : Matrix (t.Index n) β ℝ) {tol : ℝ} (htol : 0 ≤ tol) :
    let P' := runPartialHTBuildFromInit hs Y_tree htol
    P'.IsOrthonormal ∧
      ‖Y_tree‖ ^ 2 - ‖P'.basisMatᵀ * Y_tree‖ ^ 2 ≤
        (∑ k ∈ Finset.Ico lo (lo + s), (t.layerNodeCount k : ℝ)) * tol ^ 2 ∧
      ∀ {rt : RankTree t} (B : HTBasisTree n rt), P'.AgreesFrom B →
        ∀ k ∈ Finset.Ico lo (lo + s),
          ∀ r ∈ B.layerResiduals k (B.layerContracted Y_tree (k + 1)), r ≤ tol := by
  have hm : t.depth < lo + s := by omega
  let P_init := PartialHT.init n t (lo + s) hm
  let Y0 : Matrix P_init.FrontierIndex β ℝ :=
    Y_tree.submatrix (P_init.frontierIndexEquivOfDepthLt hm) id
  have hrun := runPartialHTBuild_spec lo s P_init (PartialHT.isOrthonormal_init n t (lo + s) hm)
    Y0 htol
  have hQ_eq : (runPartialHTBuildFromInit hs Y_tree htol).basisMatᵀ * Y_tree =
      (runPartialHTBuild lo s P_init Y0 htol).2ᵀ * Y0 := by
    change (runPartialHTBuild lo s P_init Y0 htol).1.basisMatᵀ * Y_tree = _
    rw [hrun.2.2.1, Matrix.transpose_mul, Matrix.mul_assoc,
      P_init.basisMat_eq_one_submatrix_of_depth_lt hm, transpose_one_submatrix_mul]
  have hY0 : ‖Y0‖ = ‖Y_tree‖ :=
    frobenius_norm_submatrix_equiv (P_init.frontierIndexEquivOfDepthLt hm) (Equiv.refl β) Y_tree
  refine ⟨hrun.1, ?_, fun {rt} B hB ↦ ?_⟩
  · have h2 := hrun.2.2.2
    rw [hY0, ← hQ_eq] at h2
    exact h2
  · obtain ⟨hinit, hres⟩ := runPartialHTBuild_residuals lo s (by omega) P_init Y0 htol Y_tree hB
    refine hres ?_
    rw [B.layerContracted_of_depth_lt Y_tree hm, Matrix.submatrix_submatrix,
      agreesFrom_init_frontierEquiv t (lo + s) hm hinit]
    ext x b
    simp only [Y0, P_init, Matrix.submatrix_apply, Function.comp_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply, id_eq]

attribute [local irreducible] runPartialHTBuildFromInit

private lemma kronecker_mulVec_uncurry {α₁ β₁ α₂ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (A₁ : Matrix α₁ β₁ ℝ) (A₂ : Matrix α₂ β₂ ℝ) (X : Matrix β₁ β₂ ℝ) :
    (A₁ ⊗ₖ A₂) *ᵥ (fun ij : β₁ × β₂ ↦ X ij.1 ij.2) =
      fun p : α₁ × α₂ ↦ (A₁ * X * A₂ᵀ) p.1 p.2 := by
  ext ⟨i₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ ↦ by ring

private lemma submatrix_mul_submatrix_equiv {α β₁ β₂ γ : Type*} [Fintype β₁] [Fintype β₂]
    (e : β₁ ≃ β₂) (A : Matrix α β₂ ℝ) (B : Matrix β₂ γ ℝ) :
    A.submatrix id e * B.submatrix e id = A * B := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp (fun x ↦ A i x * B x j)

private lemma sum_layerNodeCount_Ico_node {d : ℕ} (hd : 2 ≤ d) {l r : DimTree (Fin d)}
    (ht : (DimTree.node l r).ValidModes) :
    (∑ k ∈ Finset.Ico 1 (1 + (DimTree.node l r).depth),
        ((DimTree.node l r).layerNodeCount k : ℝ)) = 2 * (d : ℝ) - 2 ∧
      (∑ k ∈ Finset.Ico 2 (2 + ((DimTree.node l r).depth - 1)),
        ((DimTree.node l r).layerNodeCount k : ℝ)) = 2 * (d : ℝ) - 4 := by
  have hpos := (DimTree.node l r).sum_layerNodeCount_Icc_one_eq
  rw [DimTree.numLeaves_eq_of_validModes ht] at hpos
  have hdep : 1 ≤ (DimTree.node l r).depth := by simp [DimTree.depth_node]
  have h1 : ∑ k ∈ Finset.Ico 1 (1 + (DimTree.node l r).depth),
      (DimTree.node l r).layerNodeCount k = 2 * d - 2 := by
    rw [← hpos]; congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsplit : Finset.Icc 1 (DimTree.node l r).depth =
      insert 1 (Finset.Ico 2 (2 + ((DimTree.node l r).depth - 1))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), DimTree.layerNodeCount_node_succ,
    DimTree.layerNodeCount_zero, DimTree.layerNodeCount_zero] at hpos
  refine ⟨by rw [← Nat.cast_sum, h1, Nat.cast_sub (by omega), Nat.cast_mul]; norm_num,
    by rw [← Nat.cast_sum, show ∑ k ∈ Finset.Ico 2 (2 + ((DimTree.node l r).depth - 1)),
      (DimTree.node l r).layerNodeCount k = 2 * d - 4 by omega, Nat.cast_sub (by omega),
      Nat.cast_mul]; norm_num⟩

private lemma frobeniusNorm_sq_eq_sum_sq_tree {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) : ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

private lemma layerResiduals_nonneg {d : ℕ} {n : Fin d → ℕ} {t : DimTree (Fin d)}
    {rt : RankTree t} (B : HTBasisTree n rt) (k : ℕ) {β : Type*} [Fintype β]
    (C : Matrix (rt.LayerIndex n (k + 1)) β ℝ) :
    ∀ x ∈ B.layerResiduals k C, 0 ≤ x := by
  induction B generalizing k β with
  | leaf mat =>
      intro x hx
      cases k with
      | zero =>
          rw [HTBasisTree.layerResiduals_leaf_zero, List.mem_singleton] at hx
          rw [hx]; exact norm_nonneg _
      | succ k => rw [HTBasisTree.layerResiduals_leaf_succ] at hx; cases hx
  | node left right mat ihl ihr =>
      intro x hx
      cases k with
      | zero =>
          rw [HTBasisTree.layerResiduals_node_zero, List.mem_singleton] at hx
          rw [hx]; exact norm_nonneg _
      | succ k =>
          rw [HTBasisTree.layerResiduals_node_succ, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ihl k (flattenLeft C) x hx
          · exact ihr k (flattenRight C) x hx

private lemma list_map_sq_sum_le_of_nonneg_le {L : List ℝ} {tol : ℝ}
    (h0 : ∀ x ∈ L, 0 ≤ x) (hle : ∀ x ∈ L, x ≤ tol) :
    (L.map (· ^ 2)).sum ≤ (L.length : ℝ) * tol ^ 2 := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      have ha0 : 0 ≤ a := h0 a List.mem_cons_self
      have hale : a ≤ tol := hle a List.mem_cons_self
      have hsq : a ^ 2 ≤ tol ^ 2 := pow_le_pow_left₀ ha0 hale 2
      have htail := ih (fun x hx ↦ h0 x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hle x (List.mem_cons_of_mem a hx))
      linarith

private noncomputable def frontierIdMat (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix α (Fin (Fintype.card α)) ℝ :=
  (1 : Matrix α α ℝ).submatrix id (Fintype.equivFin α).symm

private lemma isOrthonormalCols_frontierIdMat (α : Type*) [Fintype α] [DecidableEq α] :
    (frontierIdMat α).IsOrthonormalCols := by
  classical
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  simp only [frontierIdMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single ((Fintype.equivFin α).symm i)]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma frontierIdMat_mul_transpose (α : Type*) [Fintype α] [DecidableEq α] :
    frontierIdMat α * (frontierIdMat α)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fintype.equivFin α i)]
  · simp [frontierIdMat, Matrix.one_apply, eq_comm]
  · intro x _ hx
    have hne : i ≠ (Fintype.equivFin α).symm x := by
      intro h; exact hx (by rw [h, Equiv.apply_symm_apply])
    simp [frontierIdMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma closeOne_id_basisMat {d : ℕ} {n : Fin d → ℕ} {t : DimTree (Fin d)}
    (P : PartialHT n t 1) :
    (P.closeOne (frontierIdMat P.FrontierIndex)).2.basisMat =
      P.basisMat.submatrix id
        ((finCongr (P.rootRank_closeOne (frontierIdMat P.FrontierIndex))).trans
          (Fintype.equivFin P.FrontierIndex).symm) := by
  classical
  have hmul : P.basisMat * frontierIdMat P.FrontierIndex =
      P.basisMat.submatrix id (Fintype.equivFin P.FrontierIndex).symm := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ((Fintype.equivFin P.FrontierIndex).symm j)]
    · simp [frontierIdMat, Matrix.one_apply]
    · intro x _ hx; simp [frontierIdMat, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [P.basisMat_closeOne, hmul]
  rfl

private lemma closeOne_layerResiduals_zero {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → (P : PartialHT n t 1) → {rk : ℕ} →
    (U : Matrix P.FrontierIndex (Fin rk) ℝ) → (hU : U * Uᵀ = 1) →
    {β : Type*} → [Fintype β] →
    (M : Matrix ((P.closeOne U).1.LayerIndex n 1) β ℝ) →
    (P.closeOne U).2.layerResiduals 0 M = [0]
  | .leaf a, .leaf _ _, rk, U, hU, β, _, M => by
      let U' : Matrix (Fin (n a)) (Fin rk) ℝ := U
      let M' : Matrix ((RankTree.leaf rk).LayerIndex n 1) β ℝ := M
      change (HTBasisTree.leaf U').layerResiduals 0 M' = [0]
      have hU' : U' * U'ᵀ = 1 := hU
      rw [HTBasisTree.layerResiduals_leaf_zero, hU', sub_self, Matrix.zero_mul, norm_zero]
  | .node _ _, .node (.done rl Bl) (.done rr Br), rk, U, hU, β, _, M => by
      let U' : Matrix (Fin rl.rootRank × Fin rr.rootRank) (Fin rk) ℝ := U
      let M' : Matrix ((RankTree.node rk rl rr).LayerIndex n 1) β ℝ := M
      change (HTBasisTree.node Bl Br U').layerResiduals 0 M' = [0]
      have hU' : U' * U'ᵀ = 1 := hU
      rw [HTBasisTree.layerResiduals_node_zero, hU', sub_self, Matrix.zero_mul, norm_zero]

private noncomputable def closeOneLayerIdxEquiv {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → (P : PartialHT n t 1) → {rk₁ rk₂ : ℕ} →
    (U₁ : Matrix P.FrontierIndex (Fin rk₁) ℝ) →
    (U₂ : Matrix P.FrontierIndex (Fin rk₂) ℝ) → (j : ℕ) →
    (P.closeOne U₁).1.LayerIndex n (j + 1) ≃ (P.closeOne U₂).1.LayerIndex n (j + 1)
  | .leaf _, .leaf _ _, _, _, _, _, _ => Equiv.refl _
  | .node _ _, .node (.done _ _) (.done _ _), _, _, _, _, _ => Equiv.refl _

private lemma closeOne_layerIndexEquivOfDepthLt {d : ℕ} {n : Fin d → ℕ} :
    {t : DimTree (Fin d)} → (P : PartialHT n t 1) → {rk₁ rk₂ : ℕ} →
    (U₁ : Matrix P.FrontierIndex (Fin rk₁) ℝ) →
    (U₂ : Matrix P.FrontierIndex (Fin rk₂) ℝ) → (m : ℕ) → (h : t.depth < m + 1) →
    (P.closeOne U₁).1.layerIndexEquivOfDepthLt n h =
      (closeOneLayerIdxEquiv P U₁ U₂ m).trans
        ((P.closeOne U₂).1.layerIndexEquivOfDepthLt n h)
  | .leaf _, .leaf _ _, rk₁, rk₂, _, _, _, h => by
      change (RankTree.leaf rk₁).layerIndexEquivOfDepthLt n h =
        (Equiv.refl _).trans ((RankTree.leaf rk₂).layerIndexEquivOfDepthLt n h)
      rw [RankTree.layerIndexEquivOfDepthLt_leaf, RankTree.layerIndexEquivOfDepthLt_leaf]
      rfl
  | .node _ _, .node (.done rl _) (.done rr _), rk₁, rk₂, _, _, _, h => by
      change (RankTree.node rk₁ rl rr).layerIndexEquivOfDepthLt n h =
        (Equiv.refl _).trans ((RankTree.node rk₂ rl rr).layerIndexEquivOfDepthLt n h)
      rw [RankTree.layerIndexEquivOfDepthLt_node, RankTree.layerIndexEquivOfDepthLt_node]
      rfl

private lemma node_closeOne_layerContracted_add_two {d : ℕ} {n : Fin d → ℕ}
    {l r : DimTree (Fin d)} (Pl : PartialHT n l 1) (Pr : PartialHT n r 1)
    {rkL₁ rkL₂ rkR₁ rkR₂ : ℕ}
    (UL₁ : Matrix Pl.FrontierIndex (Fin rkL₁) ℝ)
    (UL₂ : Matrix Pl.FrontierIndex (Fin rkL₂) ℝ)
    (UR₁ : Matrix Pr.FrontierIndex (Fin rkR₁) ℝ)
    (UR₂ : Matrix Pr.FrontierIndex (Fin rkR₂) ℝ)
    {β : Type*} (Y : Matrix ((DimTree.node l r).Index n) β ℝ) (j : ℕ) :
    let B₁ : HTBasisTree n (.node 0 (Pl.closeOne UL₁).1 (Pr.closeOne UR₁).1) :=
      .node (Pl.closeOne UL₁).2 (Pr.closeOne UR₁).2 0
    let B₂ : HTBasisTree n (.node 0 (Pl.closeOne UL₂).1 (Pr.closeOne UR₂).1) :=
      .node (Pl.closeOne UL₂).2 (Pr.closeOne UR₂).2 0
    B₁.layerContracted Y (j + 2) =
      (B₂.layerContracted Y (j + 2)).submatrix
        ((closeOneLayerIdxEquiv Pl UL₁ UL₂ j).prodCongr
          (closeOneLayerIdxEquiv Pr UR₁ UR₂ j)) id := by
  intro B₁ B₂
  have hbase : ∀ m, (hgt : (DimTree.node l r).depth < m + 2) →
      B₁.layerContracted Y (m + 2) =
        (B₂.layerContracted Y (m + 2)).submatrix
          ((closeOneLayerIdxEquiv Pl UL₁ UL₂ m).prodCongr
            (closeOneLayerIdxEquiv Pr UR₁ UR₂ m)) id := by
    intro m hgt
    rw [B₁.layerContracted_of_depth_lt Y hgt, B₂.layerContracted_of_depth_lt Y hgt]
    ext ⟨i₁, i₂⟩ b
    simp only [Matrix.submatrix_apply, id_eq, RankTree.layerIndexEquivOfDepthLt_node,
      Equiv.prodCongr_apply]
    rw [closeOne_layerIndexEquivOfDepthLt Pl UL₁ UL₂ m,
      closeOne_layerIndexEquivOfDepthLt Pr UR₁ UR₂ m]
    rfl
  have hind : ∀ s m, (DimTree.node l r).depth + 1 - (m + 2) ≤ s →
      B₁.layerContracted Y (m + 2) =
        (B₂.layerContracted Y (m + 2)).submatrix
          ((closeOneLayerIdxEquiv Pl UL₁ UL₂ m).prodCongr
            (closeOneLayerIdxEquiv Pr UR₁ UR₂ m)) id := by
    intro s
    induction s with
    | zero =>
        intro m hs
        exact hbase m (by omega)
    | succ s ih =>
        intro m hs
        by_cases hgt : (DimTree.node l r).depth < m + 2
        · exact hbase m hgt
        · have hle : m + 2 ≤ (DimTree.node l r).depth := Nat.not_lt.mp hgt
          rw [B₁.layerContracted_of_le_depth Y hle, B₂.layerContracted_of_le_depth Y hle,
            ih (m + 1) (by omega)]
          cases Pl with
          | leaf _ _ =>
              cases Pr with
              | leaf _ _ => rfl
              | node ql qr => cases ql; cases qr; rfl
          | node pl pr =>
              cases pl; cases pr
              cases Pr with
              | leaf _ _ => rfl
              | node ql qr => cases ql; cases qr; rfl
  exact hind ((DimTree.node l r).depth + 1 - (j + 2)) j le_rfl

private lemma node_closeOne_layerResiduals_add_two {d : ℕ} {n : Fin d → ℕ}
    {l r : DimTree (Fin d)} (Pl : PartialHT n l 1) (Pr : PartialHT n r 1)
    {rkL₁ rkL₂ rkR₁ rkR₂ : ℕ}
    (UL₁ : Matrix Pl.FrontierIndex (Fin rkL₁) ℝ)
    (UL₂ : Matrix Pl.FrontierIndex (Fin rkL₂) ℝ)
    (UR₁ : Matrix Pr.FrontierIndex (Fin rkR₁) ℝ)
    (UR₂ : Matrix Pr.FrontierIndex (Fin rkR₂) ℝ)
    {β : Type*} [Fintype β] (j : ℕ)
    (M : Matrix ((RankTree.node 0 (Pl.closeOne UL₂).1 (Pr.closeOne UR₂).1).LayerIndex n
      (j + 3)) β ℝ) :
    (HTBasisTree.node (Pl.closeOne UL₁).2 (Pr.closeOne UR₁).2
        (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2)
      (M.submatrix ((closeOneLayerIdxEquiv Pl UL₁ UL₂ (j + 1)).prodCongr
        (closeOneLayerIdxEquiv Pr UR₁ UR₂ (j + 1))) id) =
    (HTBasisTree.node (Pl.closeOne UL₂).2 (Pr.closeOne UR₂).2
        (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M := by
  cases Pl with
  | leaf a _ =>
      let UL₁' : Matrix (Fin (n a)) (Fin rkL₁) ℝ := UL₁
      let UL₂' : Matrix (Fin (n a)) (Fin rkL₂) ℝ := UL₂
      cases Pr with
      | leaf b _ =>
          let UR₁' : Matrix (Fin (n b)) (Fin rkR₁) ℝ := UR₁
          let UR₂' : Matrix (Fin (n b)) (Fin rkR₂) ℝ := UR₂
          let M' : Matrix ((RankTree.node 0 (.leaf rkL₂) (.leaf rkR₂)).LayerIndex n (j + 3)) β ℝ :=
            M
          have hsub : M.submatrix ((closeOneLayerIdxEquiv (.leaf a 0) UL₁ UL₂ (j + 1)).prodCongr
              (closeOneLayerIdxEquiv (.leaf b 0) UR₁ UR₂ (j + 1))) id = M := by
            ext ⟨_, _⟩ _; rfl
          rw [hsub]
          change (HTBasisTree.node (HTBasisTree.leaf UL₁') (HTBasisTree.leaf UR₁')
              (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M' =
            (HTBasisTree.node (HTBasisTree.leaf UL₂') (HTBasisTree.leaf UR₂')
              (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M'
          simp only [HTBasisTree.layerResiduals_node_succ, HTBasisTree.layerResiduals_leaf_succ]
      | node ql qr =>
          cases ql with
          | done rql Bql =>
              cases qr with
              | done rqr Bqr =>
                  let UR₁' : Matrix (Fin rql.rootRank × Fin rqr.rootRank) (Fin rkR₁) ℝ := UR₁
                  let UR₂' : Matrix (Fin rql.rootRank × Fin rqr.rootRank) (Fin rkR₂) ℝ := UR₂
                  let M' : Matrix ((RankTree.node 0 (.leaf rkL₂)
                      (.node rkR₂ rql rqr)).LayerIndex n (j + 3)) β ℝ := M
                  have hsub : M.submatrix
                      ((closeOneLayerIdxEquiv (.leaf a 0) UL₁ UL₂ (j + 1)).prodCongr
                        (closeOneLayerIdxEquiv (.node (.done rql Bql) (.done rqr Bqr))
                          UR₁ UR₂ (j + 1))) id = M := by
                    ext ⟨_, _⟩ _; rfl
                  rw [hsub]
                  change (HTBasisTree.node (HTBasisTree.leaf UL₁') (HTBasisTree.node Bql Bqr UR₁')
                      (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M' =
                    (HTBasisTree.node (HTBasisTree.leaf UL₂') (HTBasisTree.node Bql Bqr UR₂')
                      (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M'
                  simp only [HTBasisTree.layerResiduals_node_succ,
                    HTBasisTree.layerResiduals_leaf_succ]
  | node pl pr =>
      cases pl with
      | done rpl Bpl =>
          cases pr with
          | done rpr Bpr =>
              let UL₁' : Matrix (Fin rpl.rootRank × Fin rpr.rootRank) (Fin rkL₁) ℝ := UL₁
              let UL₂' : Matrix (Fin rpl.rootRank × Fin rpr.rootRank) (Fin rkL₂) ℝ := UL₂
              cases Pr with
              | leaf b _ =>
                  let UR₁' : Matrix (Fin (n b)) (Fin rkR₁) ℝ := UR₁
                  let UR₂' : Matrix (Fin (n b)) (Fin rkR₂) ℝ := UR₂
                  let M' : Matrix ((RankTree.node 0 (.node rkL₂ rpl rpr)
                      (.leaf rkR₂)).LayerIndex n (j + 3)) β ℝ := M
                  have hsub : M.submatrix
                      ((closeOneLayerIdxEquiv (.node (.done rpl Bpl) (.done rpr Bpr))
                          UL₁ UL₂ (j + 1)).prodCongr
                        (closeOneLayerIdxEquiv (.leaf b 0) UR₁ UR₂ (j + 1))) id = M := by
                    ext ⟨_, _⟩ _; rfl
                  rw [hsub]
                  change (HTBasisTree.node (HTBasisTree.node Bpl Bpr UL₁') (HTBasisTree.leaf UR₁')
                      (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M' =
                    (HTBasisTree.node (HTBasisTree.node Bpl Bpr UL₂') (HTBasisTree.leaf UR₂')
                      (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M'
                  simp only [HTBasisTree.layerResiduals_node_succ,
                    HTBasisTree.layerResiduals_leaf_succ]
              | node ql qr =>
                  cases ql with
                  | done rql Bql =>
                      cases qr with
                      | done rqr Bqr =>
                          let UR₁' : Matrix (Fin rql.rootRank × Fin rqr.rootRank) (Fin rkR₁) ℝ :=
                            UR₁
                          let UR₂' : Matrix (Fin rql.rootRank × Fin rqr.rootRank) (Fin rkR₂) ℝ :=
                            UR₂
                          let M' : Matrix ((RankTree.node 0 (.node rkL₂ rpl rpr)
                              (.node rkR₂ rql rqr)).LayerIndex n (j + 3)) β ℝ := M
                          have hsub : M.submatrix
                              ((closeOneLayerIdxEquiv (.node (.done rpl Bpl) (.done rpr Bpr))
                                  UL₁ UL₂ (j + 1)).prodCongr
                                (closeOneLayerIdxEquiv (.node (.done rql Bql) (.done rqr Bqr))
                                  UR₁ UR₂ (j + 1))) id = M := by
                            ext ⟨_, _⟩ _; rfl
                          rw [hsub]
                          change (HTBasisTree.node (HTBasisTree.node Bpl Bpr UL₁')
                              (HTBasisTree.node Bql Bqr UR₁')
                              (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M' =
                            (HTBasisTree.node (HTBasisTree.node Bpl Bpr UL₂')
                              (HTBasisTree.node Bql Bqr UR₂')
                              (0 : Matrix _ (Fin 0) ℝ)).layerResiduals (j + 2) M'
                          simp only [HTBasisTree.layerResiduals_node_succ]

/-- **Nodewise-to-global error implication for single tensors (`2d - 3` error terms)**: if
child trees `(Bl, Br)` arise by closing a layer-`1` orthonormal frontier `(Pl, Pr)` with
`U_L, U_R` such that every nodewise residual at layers `2 ≤ ℓ ≤ depth` is bounded by
`ε_nw = ε_abs / √(2d - 3)` and the root-pair two-sided SVD residual satisfies
`‖M₁ - U_L * C0 * U_Rᵀ‖_F ≤ ε_nw`, then `‖Y - Ỹ‖_F ≤ ε_abs`. -/
theorem ht_total_error_of_nodewise_bound {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    {l r : DimTree (Fin d)} (ht : (DimTree.node l r).ValidModes)
    {Pl : PartialHT n l 1} {Pr : PartialHT n r 1} (hPl : Pl.IsOrthonormal) (hPr : Pr.IsOrthonormal)
    {rkL rkR : ℕ}
    {U_L : Matrix Pl.FrontierIndex (Fin rkL) ℝ}
    {U_R : Matrix Pr.FrontierIndex (Fin rkR) ℝ}
    (Y : ((j : Fin d) → Fin (n j)) → ℝ)
    (C0 : Matrix (Fin (Pl.closeOne U_L).1.rootRank) (Fin (Pr.closeOne U_R).1.rootRank) ℝ)
    {epsAbs : ℝ} (heps : 0 ≤ epsAbs)
    (hres_upper : ∀ ℓ ∈ Finset.Icc 2 (DimTree.node l r).depth,
      let B_aux : HTBasisTree n (.node 0 (Pl.closeOne U_L).1 (Pr.closeOne U_R).1) :=
        .node (Pl.closeOne U_L).2 (Pr.closeOne U_R).2 (Matrix.of fun _ _ ↦ (0 : ℝ))
      let Y_col : Matrix ((DimTree.node l r).Index n) Unit ℝ :=
        Matrix.of fun i _ ↦ ((DimTree.node l r).tensorEquiv ht n ℝ).symm Y i
      ∀ e ∈ B_aux.layerResiduals ℓ (B_aux.layerContracted Y_col (ℓ + 1)),
        e ≤ epsAbs / Real.sqrt (2 * (d : ℝ) - 3))
    (hres_root :
      let Y_col : Matrix ((DimTree.node l r).Index n) Unit ℝ :=
        Matrix.of fun i _ ↦ ((DimTree.node l r).tensorEquiv ht n ℝ).symm Y i
      let M1 : Matrix Pl.FrontierIndex Pr.FrontierIndex ℝ :=
        Matrix.of fun p q ↦ (((Pl.basisMat ⊗ₖ Pr.basisMat)ᵀ * Y_col) (p, q) ())
      let C0' : Matrix (Fin rkL) (Fin rkR) ℝ :=
        C0.submatrix (finCongr (Pl.rootRank_closeOne U_L).symm)
          (finCongr (Pr.rootRank_closeOne U_R).symm)
      ‖M1 - U_L * C0' * U_Rᵀ‖ ≤ epsAbs / Real.sqrt (2 * (d : ℝ) - 3)) :
    Matrix.frobeniusNorm
      (Y - (DimTree.node l r).tensorEquiv ht n ℝ
        (((Pl.closeOne U_L).2.basisMat ⊗ₖ (Pr.closeOne U_R).2.basisMat) *ᵥ
          (fun ij ↦ C0 ij.1 ij.2))) ≤ epsAbs := by
  classical
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 3 := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let epsNw : ℝ := epsAbs / Real.sqrt (2 * (d : ℝ) - 3)
  let Y_tree := (DimTree.node l r).tensorEquiv ht n ℝ |>.symm Y
  let Y_col : Matrix ((DimTree.node l r).Index n) Unit ℝ := Matrix.of fun i _ ↦ Y_tree i
  let Q_prod := Pl.basisMat ⊗ₖ Pr.basisMat
  have hQ_prod : Q_prod.IsOrthonormalCols :=
    (PartialHT.isOrthonormalCols_basisMat hPl).kronecker (PartialHT.isOrthonormalCols_basisMat hPr)
  let idL := frontierIdMat Pl.FrontierIndex
  let idR := frontierIdMat Pr.FrontierIndex
  have hidL : idL.IsOrthonormalCols := isOrthonormalCols_frontierIdMat _
  have hidR : idR.IsOrthonormalCols := isOrthonormalCols_frontierIdMat _
  let zId : Matrix (Fin (Pl.closeOne idL).1.rootRank × Fin (Pr.closeOne idR).1.rootRank)
      (Fin 0) ℝ := 0
  let zAux : Matrix (Fin (Pl.closeOne U_L).1.rootRank × Fin (Pr.closeOne U_R).1.rootRank)
      (Fin 0) ℝ := 0
  let B_id : HTBasisTree n (.node 0 (Pl.closeOne idL).1 (Pr.closeOne idR).1) :=
    .node (Pl.closeOne idL).2 (Pr.closeOne idR).2 zId
  let B_aux : HTBasisTree n (.node 0 (Pl.closeOne U_L).1 (Pr.closeOne U_R).1) :=
    .node (Pl.closeOne U_L).2 (Pr.closeOne U_R).2 zAux
  have htele := HTBasisTree.sq_frobeniusNorm_sub_kronecker_basisMat_proj_le
    (PartialHT.isOrthonormal_closeOne (U := idL) hPl hidL)
    (PartialHT.isOrthonormal_closeOne (U := idR) hPr hidR)
    zId Y_col
  have hid_proj :
      ((Pl.closeOne idL).2.basisMat ⊗ₖ (Pr.closeOne idR).2.basisMat) *
        (((Pl.closeOne idL).2.basisMat ⊗ₖ (Pr.closeOne idR).2.basisMat)ᵀ * Y_col) =
      Q_prod * (Q_prodᵀ * Y_col) := by
    rw [closeOne_id_basisMat Pl, closeOne_id_basisMat Pr]
    let eL_id := (finCongr (Pl.rootRank_closeOne idL)).trans
      (Fintype.equivFin Pl.FrontierIndex).symm
    let eR_id := (finCongr (Pr.rootRank_closeOne idR)).trans
      (Fintype.equivFin Pr.FrontierIndex).symm
    let e := eL_id.prodCongr eR_id
    have hkron : (Pl.basisMat.submatrix id eL_id ⊗ₖ Pr.basisMat.submatrix id eR_id) =
        Q_prod.submatrix id e := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl
    rw [hkron, Matrix.transpose_submatrix,
      ← Matrix.mul_assoc, submatrix_mul_submatrix_equiv e Q_prod Q_prodᵀ, Matrix.mul_assoc]
  have hlayer1_id :
      ((B_id.layerResiduals 1 (B_id.layerContracted Y_col 2)).map (· ^ 2)).sum = 0 := by
    have h1 : B_id.layerResiduals 1 (B_id.layerContracted Y_col 2) = [0, 0] := by
      dsimp only [B_id]
      rw [HTBasisTree.layerResiduals_node_succ,
        closeOne_layerResiduals_zero Pl idL (frontierIdMat_mul_transpose _),
        closeOne_layerResiduals_zero Pr idR (frontierIdMat_mul_transpose _)]
      rfl
    rw [h1]; norm_num
  have herr_Ico : ‖Y_col‖ ^ 2 - ‖Q_prodᵀ * Y_col‖ ^ 2 ≤ (2 * (d : ℝ) - 4) * epsNw ^ 2 := by
    have hproj_id :
        ‖Y_col - ((Pl.closeOne idL).2.basisMat ⊗ₖ (Pr.closeOne idR).2.basisMat) *
          (((Pl.closeOne idL).2.basisMat ⊗ₖ (Pr.closeOne idR).2.basisMat)ᵀ * Y_col)‖ ^ 2 =
        ‖Y_col‖ ^ 2 - ‖Q_prodᵀ * Y_col‖ ^ 2 := by
      rw [hid_proj, ← PaperLib.Matrix.sq_frobeniusNorm_sub_proj_eq_sub_sq hQ_prod Y_col,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hsplit : Finset.Icc 1 (DimTree.node l r).depth =
        insert 1 (Finset.Icc 2 (DimTree.node l r).depth) := by
      have hdep : 1 ≤ (DimTree.node l r).depth := by simp [DimTree.depth_node]
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbound := htele.2
    rw [hproj_id, hsplit, Finset.sum_insert (by simp), hlayer1_id, zero_add] at hbound
    refine hbound.trans ?_
    calc ∑ k ∈ Finset.Icc 2 (DimTree.node l r).depth,
            ((B_id.layerResiduals k (B_id.layerContracted Y_col (k + 1))).map (· ^ 2)).sum
        ≤ ∑ k ∈ Finset.Icc 2 (DimTree.node l r).depth,
            (((DimTree.node l r).layerNodeCount k : ℝ) * epsNw ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
          have hcon := node_closeOne_layerContracted_add_two Pl Pr idL U_L idR U_R Y_col (j + 1)
          have hres_eq : B_id.layerResiduals (j + 2) (B_id.layerContracted Y_col (j + 3)) =
              B_aux.layerResiduals (j + 2) (B_aux.layerContracted Y_col (j + 3)) := by
            change B_id.layerResiduals (j + 2) (B_id.layerContracted Y_col ((j + 1) + 2)) =
              B_aux.layerResiduals (j + 2) (B_aux.layerContracted Y_col ((j + 1) + 2))
            rw [hcon]
            exact node_closeOne_layerResiduals_add_two Pl Pr idL U_L idR U_R j _
          rw [hres_eq, ← B_aux.length_layerResiduals (j + 2) (B_aux.layerContracted Y_col (j + 3))]
          have hB_aux_eq : B_aux = .node (Pl.closeOne U_L).2 (Pr.closeOne U_R).2
              (Matrix.of fun _ _ ↦ (0 : ℝ)) := by
            congr 1
          exact list_map_sq_sum_le_of_nonneg_le
            (layerResiduals_nonneg B_aux (j + 2) _)
            (fun e he ↦ hres_upper (j + 2) hk e (hB_aux_eq ▸ he))
      _ = (∑ k ∈ Finset.Ico 2 (2 + ((DimTree.node l r).depth - 1)),
            ((DimTree.node l r).layerNodeCount k : ℝ)) * epsNw ^ 2 := by
          rw [← Finset.sum_mul]
          congr 1; congr 1
          have hdep : 1 ≤ (DimTree.node l r).depth := by simp [DimTree.depth_node]
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      _ = (2 * (d : ℝ) - 4) * epsNw ^ 2 := by
          rw [(sum_layerNodeCount_Ico_node hd ht).2]
  let eL := finCongr (Pl.rootRank_closeOne U_L); let eR := finCongr (Pr.rootRank_closeOne U_R)
  let U_L' := U_L.submatrix id eL; let U_R' := U_R.submatrix id eR
  have hBl_mat : (Pl.closeOne U_L).2.basisMat = Pl.basisMat * U_L' := by
    rw [Pl.basisMat_closeOne U_L]; ext i j; simp [Matrix.mul_apply, U_L', eL]
  have hBr_mat : (Pr.closeOne U_R).2.basisMat = Pr.basisMat * U_R' := by
    rw [Pr.basisMat_closeOne U_R]; ext i j; simp [Matrix.mul_apply, U_R', eR]
  let M1 : Matrix Pl.FrontierIndex Pr.FrontierIndex ℝ :=
    Matrix.of fun p q ↦ (Q_prodᵀ * Y_col) (p, q) ()
  let C0' : Matrix (Fin rkL) (Fin rkR) ℝ :=
    C0.submatrix (finCongr (Pl.rootRank_closeOne U_L).symm)
      (finCongr (Pr.rootRank_closeOne U_R).symm)
  have herr_root : ‖M1 - U_L' * C0 * U_R'ᵀ‖ ^ 2 ≤ epsNw ^ 2 := by
    have hcast : U_L' * C0 * U_R'ᵀ = U_L * C0' * U_Rᵀ := by
      have hC0_eq : C0 = C0'.submatrix eL eR := by
        ext i j; simp [C0', eL, eR]
      have hL : U_L' * C0 = (U_L * C0').submatrix id eR := by
        rw [hC0_eq]
        have hsub : C0'.submatrix eL eR = (C0'.submatrix id eR).submatrix eL id := rfl
        rw [hsub, submatrix_mul_submatrix_equiv eL U_L (C0'.submatrix id eR)]
        ext p j; simp [Matrix.mul_apply]
      rw [hL]
      have hR : U_R'ᵀ = U_Rᵀ.submatrix eR id := rfl
      rw [hR, submatrix_mul_submatrix_equiv eR (U_L * C0') U_Rᵀ]
    rw [hcast]
    exact pow_le_pow_left₀ (norm_nonneg _) hres_root 2
  let approx_vec : (DimTree.node l r).Index n → ℝ :=
    ((Pl.closeOne U_L).2.basisMat ⊗ₖ (Pr.closeOne U_R).2.basisMat) *ᵥ (fun ij ↦ C0 ij.1 ij.2)
  let Z_col : Matrix ((DimTree.node l r).Index n) Unit ℝ := Matrix.of fun i _ ↦ approx_vec i
  have hZ_eq : Z_col = Q_prod * Matrix.of (fun pq _ ↦ (U_L' * C0 * U_R'ᵀ) pq.1 pq.2) := by
    have hvec : approx_vec = Q_prod *ᵥ (fun pq ↦ (U_L' * C0 * U_R'ᵀ) pq.1 pq.2) := by
      dsimp only [approx_vec]
      rw [hBl_mat, hBr_mat, Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec,
        kronecker_mulVec_uncurry]
    ext i _; exact congrFun hvec i
  have hnorm_diff :
      Matrix.frobeniusNorm (Y - (DimTree.node l r).tensorEquiv ht n ℝ approx_vec) ^ 2 =
        ‖Y_col - Z_col‖ ^ 2 := by
    rw [show Y - (DimTree.node l r).tensorEquiv ht n ℝ approx_vec =
        (DimTree.node l r).tensorEquiv ht n ℝ (Y_tree - approx_vec) by
      rw [map_sub, LinearEquiv.apply_symm_apply], DimTree.frobeniusNorm_tensorEquiv,
      Real.sq_sqrt (show 0 ≤ (Y_tree - approx_vec) ⬝ᵥ (Y_tree - approx_vec) from
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _),
      frobeniusNorm_sq_eq_sum_sq_tree]
    simp [dotProduct, Y_col, Z_col, sq]
  rw [← sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _) heps, hnorm_diff, hZ_eq,
    hQ_prod.frobenius_norm_sq_sub_mul]
  have h1 : ‖Q_prodᵀ * Y_col - Matrix.of (fun pq _ ↦ (U_L' * C0 * U_R'ᵀ) pq.1 pq.2)‖ ^ 2 =
      ‖M1 - U_L' * C0 * U_R'ᵀ‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_sq_tree, frobeniusNorm_sq_eq_sum_sq_tree, Fintype.sum_prod_type]
    simp [M1]
  have hsum_eps : (2 * (d : ℝ) - 3) * epsNw ^ 2 = epsAbs ^ 2 := by
    dsimp only [epsNw]; rw [div_pow, Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  rw [h1]; linarith [herr_root, herr_Ico, hsum_eps]

/-- **Constructive nodewise HT-SVD approximation theorem** (`2d - 3` error terms). -/
theorem exists_ht_leaves_to_root_nodewise {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (t : DimTree (Fin d)) (ht : t.ValidModes)
    (Y : ((j : Fin d) → Fin (n j)) → ℝ) {epsAbs : ℝ} (heps : 0 ≤ epsAbs) :
    ∃ (l r : DimTree (Fin d)) (heq : t = .node l r) (rl : RankTree l) (rr : RankTree r)
      (Bl : HTBasisTree n rl) (Br : HTBasisTree n rr)
      (C0 : Matrix (Fin rl.rootRank) (Fin rr.rootRank) ℝ),
      Bl.IsOrthonormal ∧ Br.IsOrthonormal ∧
        (∀ ℓ ∈ Finset.Icc 2 (DimTree.node l r).depth,
          let B_aux : HTBasisTree n (.node 0 rl rr) :=
            .node Bl Br (Matrix.of fun _ _ ↦ (0 : ℝ))
          let Y_col : Matrix ((DimTree.node l r).Index n) Unit ℝ :=
            Matrix.of fun i _ ↦ ((DimTree.node l r).tensorEquiv (heq ▸ ht) n ℝ).symm Y i
          ∀ e ∈ B_aux.layerResiduals ℓ (B_aux.layerContracted Y_col (ℓ + 1)),
            e ≤ epsAbs / Real.sqrt (2 * (d : ℝ) - 3)) ∧
        Matrix.frobeniusNorm
          (Y - (DimTree.node l r).tensorEquiv (heq ▸ ht) n ℝ
            ((Bl.basisMat ⊗ₖ Br.basisMat) *ᵥ
              (fun ij : Fin rl.rootRank × Fin rr.rootRank ↦ C0 ij.1 ij.2))) ≤ epsAbs := by
  have hleaves : 2 ≤ t.numLeaves := by rwa [t.numLeaves_eq_of_validModes ht]
  obtain ⟨l, r, rfl⟩ := t.exists_node_of_two_le_numLeaves hleaves
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 3 := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let epsNw : ℝ := epsAbs / Real.sqrt (2 * (d : ℝ) - 3)
  have hepsNw : 0 ≤ epsNw := div_nonneg heps (Real.sqrt_nonneg _)
  let Y_tree := (DimTree.node l r).tensorEquiv ht n ℝ |>.symm Y
  let Y_col : Matrix ((DimTree.node l r).Index n) Unit ℝ := Matrix.of fun i _ ↦ Y_tree i
  have hm_eq : 2 + ((DimTree.node l r).depth - 1) = (DimTree.node l r).depth + 1 := by
    simp only [DimTree.depth_node]; omega
  have hbuild := runPartialHTBuildFromInit_spec hm_eq Y_col hepsNw
  obtain ⟨hP2, herr2, hres2⟩ := hbuild
  rcases hP2_eq : runPartialHTBuildFromInit hm_eq Y_col hepsNw with _ | _ | ⟨Pl, Pr⟩
  have hP2' : (PartialHT.node Pl Pr).IsOrthonormal := hP2_eq ▸ hP2
  have herr2' : ‖Y_col‖ ^ 2 - ‖(PartialHT.node Pl Pr).basisMatᵀ * Y_col‖ ^ 2 ≤
      (∑ k ∈ Finset.Ico 2 (2 + ((DimTree.node l r).depth - 1)),
        ((DimTree.node l r).layerNodeCount k : ℝ)) * epsNw ^ 2 := hP2_eq ▸ herr2
  let Q_prod := Pl.basisMat ⊗ₖ Pr.basisMat
  have hQ_prod : Q_prod.IsOrthonormalCols :=
    (PartialHT.isOrthonormalCols_basisMat hP2'.1).kronecker
      (PartialHT.isOrthonormalCols_basisMat hP2'.2)
  have herr_Ico : ‖Y_col‖ ^ 2 - ‖Q_prodᵀ * Y_col‖ ^ 2 ≤ (2 * (d : ℝ) - 4) * epsNw ^ 2 := by
    change ‖Y_col‖ ^ 2 - ‖Q_prodᵀ * Y_col‖ ^ 2 ≤ _ at herr2'
    rwa [(sum_layerNodeCount_Ico_node hd ht).2] at herr2'
  let M1 : Matrix Pl.FrontierIndex Pr.FrontierIndex ℝ :=
    Matrix.of fun p q ↦ (Q_prodᵀ * Y_col) (p, q) ()
  obtain ⟨rk, U_L, U_R, hU_L, hU_R, herr_root0⟩ := PaperLib.Matrix.exists_svd_pair_approx M1 hepsNw
  let closedL := Pl.closeOne U_L; let closedR := Pr.closeOne U_R
  let eL := finCongr (Pl.rootRank_closeOne U_L); let eR := finCongr (Pr.rootRank_closeOne U_R)
  let U_L' := U_L.submatrix id eL; let U_R' := U_R.submatrix id eR
  have hBl_mat : closedL.2.basisMat = Pl.basisMat * U_L' := by
    rw [Pl.basisMat_closeOne U_L]; ext i j; simp [Matrix.mul_apply, U_L', eL]
  have hBr_mat : closedR.2.basisMat = Pr.basisMat * U_R' := by
    rw [Pr.basisMat_closeOne U_R]; ext i j; simp [Matrix.mul_apply, U_R', eR]
  let C0 : Matrix (Fin closedL.1.rootRank) (Fin closedR.1.rootRank) ℝ := U_L'ᵀ * M1 * U_R'
  have herr_root : ‖M1 - U_L' * C0 * U_R'ᵀ‖ ^ 2 ≤ epsNw ^ 2 := by
    have hUL : U_L' * U_L'ᵀ = U_L * U_Lᵀ := submatrix_mul_submatrix_equiv eL U_L U_Lᵀ
    have hUR : U_R' * U_R'ᵀ = U_R * U_Rᵀ := submatrix_mul_submatrix_equiv eR U_R U_Rᵀ
    have hcast : U_L' * C0 * U_R'ᵀ = U_L * (U_Lᵀ * M1 * U_R) * U_Rᵀ := by
      dsimp only [C0]
      calc U_L' * (U_L'ᵀ * M1 * U_R') * U_R'ᵀ
          = (U_L' * U_L'ᵀ) * M1 * (U_R' * U_R'ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (U_L * U_Lᵀ) * M1 * (U_R * U_Rᵀ) := by rw [hUL, hUR]
        _ = U_L * (U_Lᵀ * M1 * U_R) * U_Rᵀ := by simp only [Matrix.mul_assoc]
    rw [hcast]; exact pow_le_pow_left₀ (norm_nonneg _) herr_root0 2
  let approx_vec : (DimTree.node l r).Index n → ℝ :=
    (closedL.2.basisMat ⊗ₖ closedR.2.basisMat) *ᵥ (fun ij ↦ C0 ij.1 ij.2)
  let Z_col : Matrix ((DimTree.node l r).Index n) Unit ℝ := Matrix.of fun i _ ↦ approx_vec i
  have hZ_eq : Z_col = Q_prod * Matrix.of (fun pq _ ↦ (U_L' * C0 * U_R'ᵀ) pq.1 pq.2) := by
    have hvec : approx_vec = Q_prod *ᵥ (fun pq ↦ (U_L' * C0 * U_R'ᵀ) pq.1 pq.2) := by
      dsimp only [approx_vec]
      rw [hBl_mat, hBr_mat, Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec,
        kronecker_mulVec_uncurry]
    ext i _; exact congrFun hvec i
  have hnorm_diff :
      Matrix.frobeniusNorm (Y - (DimTree.node l r).tensorEquiv ht n ℝ approx_vec) ^ 2 =
        ‖Y_col - Z_col‖ ^ 2 := by
    rw [show Y - (DimTree.node l r).tensorEquiv ht n ℝ approx_vec =
        (DimTree.node l r).tensorEquiv ht n ℝ (Y_tree - approx_vec) by
      rw [map_sub, LinearEquiv.apply_symm_apply], DimTree.frobeniusNorm_tensorEquiv,
      Real.sq_sqrt (show 0 ≤ (Y_tree - approx_vec) ⬝ᵥ (Y_tree - approx_vec) from
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _),
      frobeniusNorm_sq_eq_sum_sq_tree]
    simp [dotProduct, Y_col, Z_col, sq]
  refine ⟨l, r, rfl, closedL.1, closedR.1, closedL.2, closedR.2, C0,
    PartialHT.isOrthonormal_closeOne hP2'.1 hU_L,
    PartialHT.isOrthonormal_closeOne hP2'.2 hU_R, ?_, ?_⟩
  · intro ℓ hℓ; dsimp only; intro e he
    let zMat : Matrix (Fin closedL.1.rootRank × Fin closedR.1.rootRank) (Fin 0) ℝ :=
      Matrix.of fun _ _ ↦ 0
    have hag0 : (PartialHT.node Pl Pr).AgreesFrom (HTBasisTree.node closedL.2 closedR.2 zMat) :=
      ⟨PartialHT.AgreesFrom.closeOne Pl U_L, PartialHT.AgreesFrom.closeOne Pr U_R⟩
    have hag : (runPartialHTBuildFromInit hm_eq Y_col hepsNw).AgreesFrom
        (HTBasisTree.node closedL.2 closedR.2 zMat) := hP2_eq.symm ▸ hag0
    have hℓ_ico : ℓ ∈ Finset.Ico 2 (2 + ((DimTree.node l r).depth - 1)) := by
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hℓ ⊢; omega
    exact hres2 (HTBasisTree.node closedL.2 closedR.2 zMat) hag ℓ hℓ_ico e he
  · rw [← sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _) heps, hnorm_diff, hZ_eq,
      hQ_prod.frobenius_norm_sq_sub_mul]
    have h1 : ‖Q_prodᵀ * Y_col - Matrix.of (fun pq _ ↦ (U_L' * C0 * U_R'ᵀ) pq.1 pq.2)‖ ^ 2 =
        ‖M1 - U_L' * C0 * U_R'ᵀ‖ ^ 2 := by
      rw [frobeniusNorm_sq_eq_sum_sq_tree, frobeniusNorm_sq_eq_sum_sq_tree, Fintype.sum_prod_type]
      simp [M1]
    have hsum_eps : (2 * (d : ℝ) - 3) * epsNw ^ 2 = epsAbs ^ 2 := by
      dsimp only [epsNw]; rw [div_pow, Real.sq_sqrt hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
    rw [h1]; linarith [herr_root, herr_Ico, hsum_eps]

end ConstructiveHTSVD

end PaperLib.HierarchicalTucker
