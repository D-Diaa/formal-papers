module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Block

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SeparableExtraction
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Matrix.PosDef

/-!
# Set-Completely Positive Matrix Cones, Block Embeddings, and Generalized StQP Reformulations

Given a proper cone $K \subseteq \mathbb{R}^V$ on a finite index set $V$, the
*set-completely positive matrix cone* $\mathcal{C}_K \subseteq \mathbb{S}^V$ is the conic hull of
rank-one symmetric outer products $\{v v^\top : v \in K\}$. This module develops:

1. **Outer-product pairing, continuity, and block symmetric matrices**:
   `PaperLib.Matrix.SymmFrobenius.inner_outerSelf_outerSelf`,
   `PaperLib.Matrix.SymmFrobenius.continuous_outerSelf`,
   `PaperLib.Matrix.SymmFrobenius.fromBlocks`, and zero-padding embeddings `inlBlock`, `inrBlock`,
   `sigmaBlock`, and `diagBlock`.
2. **The set-completely positive proper cone**: `PaperLib.ProperCone.setCompletelyPositive K`,
   proving closedness via Conic Carathéodory
   (`PointedCone.exists_linearIndependent_pos_sum_of_mem_hull`), trace coercivity, and
   Bolzano–Weierstrass compactness; finite-sum and convex-hull characterizations; monotonicity;
   entrywise nonnegativity for $K = \mathbb{R}_+^V$; and the spectral-theorem identity
   $\mathcal{C}_{\mathbb{R}^V} = \mathbb{S}_+^V$.
3. **Product cones and block extraction**: `PaperLib.ProperCone.prodSum`,
   `PaperLib.ProperCone.mem_setCompletelyPositive_prodLp_fst`,
   `PaperLib.ProperCone.mem_setCompletelyPositive_prodLp_snd`,
   `PaperLib.ProperCone.fromBlocks_zero_mem_setCompletelyPositive_prodLp`, and
   `PaperLib.ProperCone.piSigma`.
4. **Trace-slice compactness, extreme points, and generalized StQP reformulation**:
   `PaperLib.ProperCone.isCompact_setCompletelyPositive_slice`,
   `PaperLib.ProperCone.nonempty_setCompletelyPositive_slice`,
   `PaperLib.ProperCone.mem_extremePoints_setCompletelyPositive_slice_iff`,
   `PaperLib.ProperCone.exists_isMinOn_outerSelf_setCompletelyPositive_slice`, and
   `PaperLib.ProperCone.sInf_inner_setCompletelyPositive_slice_eq`.
5. **Nontrivial `Fin 2` and `Fin 1 ⊕ Fin 1` witnesses**: positive-definite membership in
   $\mathcal{C}_{\mathbb{R}_+^2}$, strict separation
   $\mathcal{C}_{\mathbb{R}_+^2} < \mathbb{S}_+^2$, extreme vs. non-extreme slice points, and
   nonzero off-diagonal block membership.

## Main definitions

- `PaperLib.EuclideanSpace.inlZeroPad`, `PaperLib.EuclideanSpace.inrZeroPad`,
  `PaperLib.EuclideanSpace.sumFst`, `PaperLib.EuclideanSpace.sumSnd`,
  `PaperLib.EuclideanSpace.sigmaZeroPad`, `PaperLib.EuclideanSpace.sigmaRestrict`.
- `PaperLib.Matrix.SymmFrobenius.fromBlocks`, `PaperLib.Matrix.SymmFrobenius.inlBlock`,
  `PaperLib.Matrix.SymmFrobenius.inrBlock`, `PaperLib.Matrix.SymmFrobenius.sigmaBlock`,
  `PaperLib.Matrix.SymmFrobenius.diagBlock`.
- `PaperLib.ProperCone.setCompletelyPositive`, `PaperLib.ProperCone.prodSum`,
  `PaperLib.ProperCone.piSigma`.

## Main results

- `PaperLib.Matrix.SymmFrobenius.inner_outerSelf_outerSelf`,
  `PaperLib.Matrix.SymmFrobenius.continuous_outerSelf`.
- `PaperLib.ProperCone.setCompletelyPositive_def`,
  `PaperLib.ProperCone.mem_setCompletelyPositive_iff_mem_convexHull`,
  `PaperLib.ProperCone.mem_setCompletelyPositive_iff_exists_fin_sum`,
  `PaperLib.ProperCone.outerSelf_mem_setCompletelyPositive`,
  `PaperLib.ProperCone.setCompletelyPositive_mono`,
  `PaperLib.ProperCone.setCompletelyPositive_le_psdCone`,
  `PaperLib.ProperCone.nonneg_of_mem_setCompletelyPositive_nonnegOrthant`,
  `PaperLib.ProperCone.setCompletelyPositive_top_eq_psdCone`.
- `PaperLib.ProperCone.mem_setCompletelyPositive_prodLp_fst`,
  `PaperLib.ProperCone.mem_setCompletelyPositive_prodLp_snd`,
  `PaperLib.ProperCone.fromBlocks_zero_mem_setCompletelyPositive_prodLp`.
- `PaperLib.ProperCone.isCompact_setCompletelyPositive_slice`,
  `PaperLib.ProperCone.nonempty_setCompletelyPositive_slice`,
  `PaperLib.ProperCone.mem_extremePoints_setCompletelyPositive_slice_iff`,
  `PaperLib.ProperCone.exists_isMinOn_outerSelf_setCompletelyPositive_slice`,
  `PaperLib.ProperCone.sInf_inner_setCompletelyPositive_slice_eq`.

## References

- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003.
  DOI: `10.1142/9789812795212`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  DOI: `10.1515/9781400873173`.
- I. M. Bomze, M. Dür, E. de Klerk, C. Roos, A. J. Quist, and T. Terlaky,
  *On Copositive Programming and Standard Quadratic Optimization Problems*,
  J. Global Optim. 18 (2000), 301–320. DOI: `10.1023/a:1026583532263`.
- S. Burer, *On the copositive representation of binary and continuous nonconvex quadratic
  programs*, Math. Program. 120 (2009), 479–495. DOI: `10.1007/s10107-008-0223-z`.
- G. Eichfelder and J. Povh, *On the set-semidefinite representation of nonconvex quadratic
  programs over arbitrary feasible sets*, Optim. Lett. 7 (2013), 1373–1386.
  DOI: `10.1007/s11590-012-0450-3`.
-/

public section

open scoped Matrix

/-! ### Outer-product trace, pairing, continuity, and block symmetric matrices -/

namespace PaperLib.EuclideanSpace

/-- Zero-pads `u : EuclideanSpace ℝ V₁` on the right summand into `EuclideanSpace ℝ (V₁ ⊕ V₂)`. -/
def inlZeroPad {V₁ V₂ : Type*} (u : EuclideanSpace ℝ V₁) : EuclideanSpace ℝ (V₁ ⊕ V₂) :=
  WithLp.toLp 2 (Sum.elim u.ofLp 0)

@[simp, grind =] lemma inlZeroPad_apply_inl {V₁ V₂ : Type*} (u : EuclideanSpace ℝ V₁) (i : V₁) :
    (inlZeroPad (V₂ := V₂) u).ofLp (Sum.inl i) = u.ofLp i := by rfl
@[simp, grind =] lemma inlZeroPad_apply_inr {V₁ V₂ : Type*} (u : EuclideanSpace ℝ V₁) (j : V₂) :
    (inlZeroPad (V₂ := V₂) u).ofLp (Sum.inr j) = 0 := by rfl

/-- Zero-pads `w : EuclideanSpace ℝ V₂` on the left summand into `EuclideanSpace ℝ (V₁ ⊕ V₂)`. -/
def inrZeroPad {V₁ V₂ : Type*} (w : EuclideanSpace ℝ V₂) : EuclideanSpace ℝ (V₁ ⊕ V₂) :=
  WithLp.toLp 2 (Sum.elim 0 w.ofLp)

@[simp, grind =] lemma inrZeroPad_apply_inl {V₁ V₂ : Type*} (w : EuclideanSpace ℝ V₂) (i : V₁) :
    (inrZeroPad (V₁ := V₁) w).ofLp (Sum.inl i) = 0 := by rfl
@[simp, grind =] lemma inrZeroPad_apply_inr {V₁ V₂ : Type*} (w : EuclideanSpace ℝ V₂) (j : V₂) :
    (inrZeroPad (V₁ := V₁) w).ofLp (Sum.inr j) = w.ofLp j := by rfl

/-- Extracts the left-summand component of `v : EuclideanSpace ℝ (V₁ ⊕ V₂)`. -/
def sumFst {V₁ V₂ : Type*} (v : EuclideanSpace ℝ (V₁ ⊕ V₂)) : EuclideanSpace ℝ V₁ :=
  WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i))

@[simp, grind =] lemma sumFst_apply {V₁ V₂ : Type*} (v : EuclideanSpace ℝ (V₁ ⊕ V₂)) (i : V₁) :
    (sumFst v).ofLp i = v.ofLp (Sum.inl i) := by rfl

/-- Extracts the right-summand component of `v : EuclideanSpace ℝ (V₁ ⊕ V₂)`. -/
def sumSnd {V₁ V₂ : Type*} (v : EuclideanSpace ℝ (V₁ ⊕ V₂)) : EuclideanSpace ℝ V₂ :=
  WithLp.toLp 2 (fun j ↦ v.ofLp (Sum.inr j))

@[simp, grind =] lemma sumSnd_apply {V₁ V₂ : Type*} (v : EuclideanSpace ℝ (V₁ ⊕ V₂)) (j : V₂) :
    (sumSnd v).ofLp j = v.ofLp (Sum.inr j) := by rfl

@[simp] lemma sumFst_inlZeroPad {V₁ V₂ : Type*} (u : EuclideanSpace ℝ V₁) :
    sumFst (inlZeroPad (V₂ := V₂) u) = u := by ext i; simp
@[simp] lemma sumSnd_inlZeroPad {V₁ V₂ : Type*} (u : EuclideanSpace ℝ V₁) :
    sumSnd (inlZeroPad (V₂ := V₂) u) = 0 := by ext j; simp
@[simp] lemma sumFst_inrZeroPad {V₁ V₂ : Type*} (w : EuclideanSpace ℝ V₂) :
    sumFst (inrZeroPad (V₁ := V₁) w) = 0 := by ext i; simp
@[simp] lemma sumSnd_inrZeroPad {V₁ V₂ : Type*} (w : EuclideanSpace ℝ V₂) :
    sumSnd (inrZeroPad (V₁ := V₁) w) = w := by ext j; simp

/-- Zero-pads `u : EuclideanSpace ℝ (V s)` into the `s`-th block of
`EuclideanSpace ℝ (Σ t, V t)`. -/
def sigmaZeroPad {S : Type*} [DecidableEq S] {V : S → Type*} (s : S)
    (u : EuclideanSpace ℝ (V s)) : EuclideanSpace ℝ (Σ t, V t) :=
  WithLp.toLp 2 (fun p : Σ t, V t ↦ if h : p.1 = s then u.ofLp (h ▸ p.2) else 0)

@[simp, grind =] lemma sigmaZeroPad_apply {S : Type*} [DecidableEq S] {V : S → Type*}
    (s : S) (u : EuclideanSpace ℝ (V s)) (p : Σ t, V t) :
    (sigmaZeroPad s u).ofLp p = if h : p.1 = s then u.ofLp (h ▸ p.2) else 0 := by rfl

/-- Restricts `v : EuclideanSpace ℝ (Σ t, V t)` to its `s`-th block `EuclideanSpace ℝ (V s)`. -/
def sigmaRestrict {S : Type*} {V : S → Type*} (s : S)
    (v : EuclideanSpace ℝ (Σ t, V t)) : EuclideanSpace ℝ (V s) :=
  WithLp.toLp 2 (fun i ↦ v.ofLp ⟨s, i⟩)

@[simp, grind =] lemma sigmaRestrict_apply {S : Type*} {V : S → Type*} (s : S)
    (v : EuclideanSpace ℝ (Σ t, V t)) (i : V s) :
    (sigmaRestrict s v).ofLp i = v.ofLp ⟨s, i⟩ := by rfl

end PaperLib.EuclideanSpace

namespace PaperLib.Matrix.SymmFrobenius

open _root_.Matrix (SymmFrobenius)
open _root_.Matrix.SymmFrobenius

/-- The Frobenius inner product of two rank-one symmetric outer products `outerSelf a` and
`outerSelf v` equals `(inner ℝ a v) ^ 2`. -/
theorem inner_outerSelf_outerSelf {V : Type*} [Fintype V]
    (a v : EuclideanSpace ℝ V) :
    inner ℝ (outerSelf a) (outerSelf v) = (inner ℝ a v) ^ 2 := by
  rw [inner_outerSelf_left, PiLp.inner_apply]
  simp only [toMatrix_outerSelf_apply, dotProduct, Matrix.mulVec, RCLike.inner_apply, conj_trivial]
  calc ∑ i : V, a.ofLp i * ∑ j : V, (v.ofLp i * v.ofLp j) * a.ofLp j
    _ = ∑ i : V, ∑ j : V, (a.ofLp i * v.ofLp i) * (a.ofLp j * v.ofLp j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : V, a.ofLp i * v.ofLp i) * (∑ j : V, a.ofLp j * v.ofLp j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : V, v.ofLp i * a.ofLp i) ^ 2 := by
        simp_rw [mul_comm (a.ofLp _) (v.ofLp _)]; exact (sq _).symm

/-- Continuity of `Matrix.SymmFrobenius.outerSelf : EuclideanSpace ℝ V → SymmFrobenius V`. -/
theorem continuous_outerSelf {V : Type*} [Fintype V] :
    Continuous (outerSelf : EuclideanSpace ℝ V → SymmFrobenius V) := by
  classical
  let E : V → V → SymmFrobenius V := fun i j ↦
    ofIsSymm
      (Matrix.of fun k l : V ↦
        (if i = k ∧ j = l then (1 / 2 : ℝ) else 0) +
          (if j = k ∧ i = l then (1 / 2 : ℝ) else 0))
      (by
        ext k l
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        rw [add_comm]
        simp only [and_comm])
  have hE : ∀ i j k l : V, (E i j).toMatrix k l =
      (if i = k ∧ j = l then (1 / 2 : ℝ) else 0) +
        (if j = k ∧ i = l then (1 / 2 : ℝ) else 0) :=
    fun _ _ _ _ ↦ rfl
  have hexpr : (outerSelf : EuclideanSpace ℝ V → SymmFrobenius V) =
      fun v ↦ ∑ i : V, ∑ j : V, (v.ofLp i * v.ofLp j) • E i j := by
    ext v k l
    simp only [toMatrix_outerSelf_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      hE, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ite_and,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x x_1 ↦
        if x = k then if x_1 = l then v.ofLp x * v.ofLp x_1 * (1 / 2 : ℝ) else 0 else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hexpr]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).smul continuous_const

/-- Constructs a block symmetric matrix in `Matrix.SymmFrobenius (V₁ ⊕ V₂)` from diagonal
symmetric blocks `X : SymmFrobenius V₁`, `Y : SymmFrobenius V₂` and lower-left block
`Z : Matrix V₂ V₁ ℝ`. -/
def fromBlocks {V₁ V₂ : Type*} (X : SymmFrobenius V₁) (Z : Matrix V₂ V₁ ℝ)
    (Y : SymmFrobenius V₂) : SymmFrobenius (V₁ ⊕ V₂) :=
  ofIsSymm
    (Matrix.of fun a b : V₁ ⊕ V₂ ↦ match a, b with
      | Sum.inl i, Sum.inl j => X.toMatrix i j
      | Sum.inl i, Sum.inr j => Z j i
      | Sum.inr i, Sum.inl j => Z i j
      | Sum.inr i, Sum.inr j => Y.toMatrix i j)
    (by
      ext a b
      rcases a with i | i <;> rcases b with j | j
      · exact X.toMatrix_apply_comm j i
      · rfl
      · rfl
      · exact Y.toMatrix_apply_comm j i)

/-- Definitional matrix formula for `PaperLib.Matrix.SymmFrobenius.fromBlocks`. -/
lemma fromBlocks_def {V₁ V₂ : Type*} (X : SymmFrobenius V₁) (Z : Matrix V₂ V₁ ℝ)
    (Y : SymmFrobenius V₂) :
    (fromBlocks X Z Y).toMatrix = Matrix.fromBlocks X.toMatrix Zᵀ Z Y.toMatrix := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> rfl

/-- Underlying matrix of `PaperLib.Matrix.SymmFrobenius.fromBlocks X Z Y`. -/
@[simp] theorem toMatrix_fromBlocks {V₁ V₂ : Type*} (X : SymmFrobenius V₁)
    (Z : Matrix V₂ V₁ ℝ) (Y : SymmFrobenius V₂) :
    (fromBlocks X Z Y).toMatrix = Matrix.fromBlocks X.toMatrix Zᵀ Z Y.toMatrix :=
  fromBlocks_def X Z Y

@[simp, grind =] lemma toMatrix_fromBlocks_inl_inl {V₁ V₂ : Type*} (X : SymmFrobenius V₁)
    (Z : Matrix V₂ V₁ ℝ) (Y : SymmFrobenius V₂) (i j : V₁) :
    (fromBlocks X Z Y).toMatrix (Sum.inl i) (Sum.inl j) = X.toMatrix i j := by rfl
@[simp, grind =] lemma toMatrix_fromBlocks_inl_inr {V₁ V₂ : Type*} (X : SymmFrobenius V₁)
    (Z : Matrix V₂ V₁ ℝ) (Y : SymmFrobenius V₂) (i : V₁) (j : V₂) :
    (fromBlocks X Z Y).toMatrix (Sum.inl i) (Sum.inr j) = Z j i := by rfl
@[simp, grind =] lemma toMatrix_fromBlocks_inr_inl {V₁ V₂ : Type*} (X : SymmFrobenius V₁)
    (Z : Matrix V₂ V₁ ℝ) (Y : SymmFrobenius V₂) (i : V₂) (j : V₁) :
    (fromBlocks X Z Y).toMatrix (Sum.inr i) (Sum.inl j) = Z i j := by rfl
@[simp, grind =] lemma toMatrix_fromBlocks_inr_inr {V₁ V₂ : Type*} (X : SymmFrobenius V₁)
    (Z : Matrix V₂ V₁ ℝ) (Y : SymmFrobenius V₂) (i j : V₂) :
    (fromBlocks X Z Y).toMatrix (Sum.inr i) (Sum.inr j) = Y.toMatrix i j := by rfl

/-- Block extensionality for `Matrix.SymmFrobenius (V₁ ⊕ V₂)`: two block symmetric matrices agree
iff their `(inl, inl)`, `(inr, inl)`, and `(inr, inr)` entries agree. -/
@[ext] theorem fromBlocks_ext {V₁ V₂ : Type*} {M₁ M₂ : SymmFrobenius (V₁ ⊕ V₂)}
    (h₁₁ : ∀ i j, M₁.toMatrix (Sum.inl i) (Sum.inl j) = M₂.toMatrix (Sum.inl i) (Sum.inl j))
    (h₂₁ : ∀ i j, M₁.toMatrix (Sum.inr i) (Sum.inl j) = M₂.toMatrix (Sum.inr i) (Sum.inl j))
    (h₂₂ : ∀ i j, M₁.toMatrix (Sum.inr i) (Sum.inr j) = M₂.toMatrix (Sum.inr i) (Sum.inr j)) :
    M₁ = M₂ := by
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · exact h₁₁ i j
  · rw [M₁.toMatrix_apply_comm (Sum.inl i) (Sum.inr j),
      M₂.toMatrix_apply_comm (Sum.inl i) (Sum.inr j)]
    exact h₂₁ j i
  · exact h₂₁ i j
  · exact h₂₂ i j

@[simp] theorem fromBlocks_inj {V₁ V₂ : Type*} {X₁ X₂ : SymmFrobenius V₁}
    {Z₁ Z₂ : Matrix V₂ V₁ ℝ} {Y₁ Y₂ : SymmFrobenius V₂} :
    fromBlocks X₁ Z₁ Y₁ = fromBlocks X₂ Z₂ Y₂ ↔ X₁ = X₂ ∧ Z₁ = Z₂ ∧ Y₁ = Y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j; exact congrArg (fun M : SymmFrobenius (V₁ ⊕ V₂) ↦ M.toMatrix (Sum.inl i) (Sum.inl j)) h
  · ext i j; exact congrArg (fun M : SymmFrobenius (V₁ ⊕ V₂) ↦ M.toMatrix (Sum.inr i) (Sum.inl j)) h
  · ext i j; exact congrArg (fun M : SymmFrobenius (V₁ ⊕ V₂) ↦ M.toMatrix (Sum.inr i) (Sum.inr j)) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

@[simp] theorem fromBlocks_zero {V₁ V₂ : Type*} :
    fromBlocks (0 : SymmFrobenius V₁) (0 : Matrix V₂ V₁ ℝ) (0 : SymmFrobenius V₂) = 0 := by
  ext i j <;> simp

theorem fromBlocks_add {V₁ V₂ : Type*} (X₁ X₂ : SymmFrobenius V₁)
    (Z₁ Z₂ : Matrix V₂ V₁ ℝ) (Y₁ Y₂ : SymmFrobenius V₂) :
    fromBlocks (X₁ + X₂) (Z₁ + Z₂) (Y₁ + Y₂) = fromBlocks X₁ Z₁ Y₁ + fromBlocks X₂ Z₂ Y₂ := by
  ext i j <;> simp

theorem fromBlocks_smul {V₁ V₂ : Type*} (r : ℝ) (X : SymmFrobenius V₁)
    (Z : Matrix V₂ V₁ ℝ) (Y : SymmFrobenius V₂) :
    fromBlocks (r • X) (r • Z) (r • Y) = r • fromBlocks X Z Y := by
  ext i j <;> simp

/-- Frobenius inner product of two block symmetric matrices in `Matrix.SymmFrobenius (V₁ ⊕ V₂)`. -/
theorem inner_fromBlocks {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (X₁ : SymmFrobenius V₁) (Z₁ : Matrix V₂ V₁ ℝ) (Y₁ : SymmFrobenius V₂)
    (X₂ : SymmFrobenius V₁) (Z₂ : Matrix V₂ V₁ ℝ) (Y₂ : SymmFrobenius V₂) :
    inner ℝ (fromBlocks X₁ Z₁ Y₁) (fromBlocks X₂ Z₂ Y₂) =
      inner ℝ X₁ X₂ + 2 * (Z₁ * Z₂ᵀ).trace + inner ℝ Y₁ Y₂ := by
  rw [inner_eq_sum, inner_eq_sum, inner_eq_sum]
  simp only [Fintype.sum_sum_type, toMatrix_fromBlocks_inl_inl, toMatrix_fromBlocks_inl_inr,
    toMatrix_fromBlocks_inr_inl, toMatrix_fromBlocks_inr_inr, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a₁ a₂ ↦ Z₁ a₂ a₁ * Z₂ a₂ a₁), two_mul]
  simp only [add_assoc, add_left_comm, add_comm]

@[simp] theorem inner_fromBlocks_zero_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (X₁ : SymmFrobenius V₁) (Y₁ : SymmFrobenius V₂)
    (X₂ : SymmFrobenius V₁) (Z₂ : Matrix V₂ V₁ ℝ) (Y₂ : SymmFrobenius V₂) :
    inner ℝ (fromBlocks X₁ 0 Y₁) (fromBlocks X₂ Z₂ Y₂) = inner ℝ X₁ X₂ + inner ℝ Y₁ Y₂ := by
  rw [inner_fromBlocks, Matrix.zero_mul, Matrix.trace_zero, mul_zero, add_zero]

@[simp] theorem inner_fromBlocks_zero_right {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (X₁ : SymmFrobenius V₁) (Z₁ : Matrix V₂ V₁ ℝ) (Y₁ : SymmFrobenius V₂)
    (X₂ : SymmFrobenius V₁) (Y₂ : SymmFrobenius V₂) :
    inner ℝ (fromBlocks X₁ Z₁ Y₁) (fromBlocks X₂ 0 Y₂) = inner ℝ X₁ X₂ + inner ℝ Y₁ Y₂ := by
  rw [inner_fromBlocks, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero, mul_zero,
    add_zero]

/-- Zero-padded upper-left block embedding `SymmFrobenius V₁ → SymmFrobenius (V₁ ⊕ V₂)`. -/
def inlBlock {V₁ V₂ : Type*} (X : SymmFrobenius V₁) : SymmFrobenius (V₁ ⊕ V₂) :=
  fromBlocks X 0 0

lemma inlBlock_def {V₁ V₂ : Type*} (X : SymmFrobenius V₁) :
    inlBlock (V₂ := V₂) X = fromBlocks X 0 0 := by rfl
@[simp] theorem inlBlock_zero {V₁ V₂ : Type*} :
    inlBlock (V₂ := V₂) (0 : SymmFrobenius V₁) = 0 := fromBlocks_zero
theorem inlBlock_add {V₁ V₂ : Type*} (X₁ X₂ : SymmFrobenius V₁) :
    inlBlock (V₂ := V₂) (X₁ + X₂) = inlBlock X₁ + inlBlock X₂ := by
  simp only [inlBlock_def, ← fromBlocks_add, add_zero]
@[simp] theorem inlBlock_outerSelf {V₁ V₂ : Type*} (u : EuclideanSpace ℝ V₁) :
    inlBlock (V₂ := V₂) (outerSelf u) = outerSelf (EuclideanSpace.inlZeroPad u) := by
  ext i j <;> simp [inlBlock_def]

/-- Zero-padded lower-right block embedding `SymmFrobenius V₂ → SymmFrobenius (V₁ ⊕ V₂)`. -/
def inrBlock {V₁ V₂ : Type*} (Y : SymmFrobenius V₂) : SymmFrobenius (V₁ ⊕ V₂) :=
  fromBlocks 0 0 Y

lemma inrBlock_def {V₁ V₂ : Type*} (Y : SymmFrobenius V₂) :
    inrBlock (V₁ := V₁) Y = fromBlocks 0 0 Y := by rfl
@[simp] theorem inrBlock_zero {V₁ V₂ : Type*} :
    inrBlock (V₁ := V₁) (0 : SymmFrobenius V₂) = 0 := fromBlocks_zero
theorem inrBlock_add {V₁ V₂ : Type*} (Y₁ Y₂ : SymmFrobenius V₂) :
    inrBlock (V₁ := V₁) (Y₁ + Y₂) = inrBlock Y₁ + inrBlock Y₂ := by
  simp only [inrBlock_def, ← fromBlocks_add, add_zero]
@[simp] theorem inrBlock_outerSelf {V₁ V₂ : Type*} (w : EuclideanSpace ℝ V₂) :
    inrBlock (V₁ := V₁) (outerSelf w) = outerSelf (EuclideanSpace.inrZeroPad w) := by
  ext i j <;> simp [inrBlock_def]

theorem inlBlock_add_inrBlock {V₁ V₂ : Type*} (X : SymmFrobenius V₁) (Y : SymmFrobenius V₂) :
    inlBlock X + inrBlock Y = fromBlocks X 0 Y := by
  simp only [inlBlock_def, inrBlock_def, ← fromBlocks_add, add_zero, zero_add]

/-- Zero-padded `s`-th diagonal block embedding `SymmFrobenius (V s) → SymmFrobenius (Σ t, V t)`. -/
def sigmaBlock {S : Type*} [DecidableEq S] {V : S → Type*} (s : S)
    (X : SymmFrobenius (V s)) : SymmFrobenius (Σ t, V t) :=
  ofIsSymm
    (Matrix.of fun p q : Σ t, V t ↦
      if hp : p.1 = s then if hq : q.1 = s then X.toMatrix (hp ▸ p.2) (hq ▸ q.2) else 0 else 0)
    (by
      ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with h₂ h₁ h₁
      · exact X.toMatrix_apply_comm (h₂ ▸ i₂) (h₁ ▸ i₁)
      · rfl
      · rfl
      · rfl)

@[simp, grind =] lemma toMatrix_sigmaBlock_apply {S : Type*} [DecidableEq S] {V : S → Type*}
    (s : S) (X : SymmFrobenius (V s)) (p q : Σ t, V t) :
    (sigmaBlock s X).toMatrix p q =
      if hp : p.1 = s then
        if hq : q.1 = s then X.toMatrix (hp ▸ p.2) (hq ▸ q.2) else 0
      else 0 := by rfl

@[simp] theorem sigmaBlock_zero {S : Type*} [DecidableEq S] {V : S → Type*} (s : S) :
    sigmaBlock s (0 : SymmFrobenius (V s)) = 0 := by
  ext p q; simp only [toMatrix_sigmaBlock_apply, map_zero, Matrix.zero_apply]; split_ifs <;> rfl

theorem sigmaBlock_add {S : Type*} [DecidableEq S] {V : S → Type*} (s : S)
    (X Y : SymmFrobenius (V s)) :
    sigmaBlock s (X + Y) = sigmaBlock s X + sigmaBlock s Y := by
  ext p q; simp only [toMatrix_sigmaBlock_apply, map_add, Matrix.add_apply]; split_ifs <;> simp

@[simp] theorem sigmaBlock_outerSelf {S : Type*} [DecidableEq S] {V : S → Type*}
    (s : S) (u : EuclideanSpace ℝ (V s)) :
    sigmaBlock s (outerSelf u) = outerSelf (EuclideanSpace.sigmaZeroPad s u) := by
  ext p q
  simp only [toMatrix_sigmaBlock_apply, toMatrix_outerSelf_apply,
    EuclideanSpace.sigmaZeroPad_apply]
  split_ifs <;> simp

/-- Extracts the `s`-th diagonal block `SymmFrobenius (V s)` of `M : SymmFrobenius (Σ t, V t)`. -/
def diagBlock {S : Type*} {V : S → Type*} (s : S)
    (M : SymmFrobenius (Σ t, V t)) : SymmFrobenius (V s) :=
  ofIsSymm (Matrix.of fun i j : V s ↦ M.toMatrix ⟨s, i⟩ ⟨s, j⟩)
    (by ext i j; exact M.toMatrix_apply_comm ⟨s, j⟩ ⟨s, i⟩)

@[simp, grind =] lemma toMatrix_diagBlock_apply {S : Type*} {V : S → Type*} (s : S)
    (M : SymmFrobenius (Σ t, V t)) (i j : V s) :
    (diagBlock s M).toMatrix i j = M.toMatrix ⟨s, i⟩ ⟨s, j⟩ := by rfl

@[simp] theorem diagBlock_sigmaBlock_self {S : Type*} [DecidableEq S] {V : S → Type*}
    (s : S) (X : SymmFrobenius (V s)) :
    diagBlock s (sigmaBlock s X) = X := by
  ext i j; simp

end PaperLib.Matrix.SymmFrobenius

/-! ### Set-completely positive proper cone and basic properties -/

namespace PaperLib.ProperCone

open _root_.ProperCone

section SetCompletelyPositive

private lemma exists_fin_sum_le_finrank_of_mem_hull {V : Type*} [Finite V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {X : Matrix.SymmFrobenius V}
    (hX : X ∈ PointedCone.hull ℝ
      (Matrix.SymmFrobenius.outerSelf '' (K : Set (EuclideanSpace ℝ V)))) :
    ∃ (r : ℕ) (_ : r ≤ Module.finrank ℝ (Matrix.SymmFrobenius V))
      (v : Fin r → EuclideanSpace ℝ V),
      (∀ i, v i ∈ K) ∧ X = ∑ i, Matrix.SymmFrobenius.outerSelf (v i) := by
  obtain ⟨m, hm, c, Y, hc_pos, hY_mem, _, hsum⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hX
  choose u huK hu_eq using hY_mem
  refine ⟨m, hm, fun i ↦ Real.sqrt (c i) • u i,
    fun i ↦ K.smul_mem (huK i) (Real.sqrt_nonneg _), ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt (hc_pos i).le, hu_eq i]

private lemma exists_finrank_sum_of_mem_hull {V : Type*} [Finite V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {X : Matrix.SymmFrobenius V}
    (hX : X ∈ PointedCone.hull ℝ
      (Matrix.SymmFrobenius.outerSelf '' (K : Set (EuclideanSpace ℝ V)))) :
    ∃ v : Fin (Module.finrank ℝ (Matrix.SymmFrobenius V)) → EuclideanSpace ℝ V,
      (∀ i, v i ∈ K) ∧ X = ∑ i, Matrix.SymmFrobenius.outerSelf (v i) := by
  obtain ⟨r, hr, u, huK, hu_sum⟩ := exists_fin_sum_le_finrank_of_mem_hull hX
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
  let w : Fin (r + d) → EuclideanSpace ℝ V := Fin.append u (fun _ ↦ 0)
  refine ⟨w ∘ finCongr hd, fun i ↦ ?_, ?_⟩
  · dsimp only [Function.comp_apply]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) (finCongr hd i)
    · simpa [w] using huK j
    · simp [w]
  · dsimp only [Function.comp_apply]
    rw [Fintype.sum_equiv (finCongr hd) _ (fun i ↦ Matrix.SymmFrobenius.outerSelf (w i))
      (fun _ ↦ rfl), Fin.sum_univ_add]
    simp [w, hu_sum]

/-- Closedness of the pointed conic hull of `{outerSelf v | v ∈ K}` for a proper cone `K`. -/
theorem isClosed_hull_outerSelf {V : Type*} [Fintype V]
    (K : ProperCone ℝ (EuclideanSpace ℝ V)) :
    IsClosed (PointedCone.hull ℝ
      (Matrix.SymmFrobenius.outerSelf '' (K : Set (EuclideanSpace ℝ V))) :
      Set (Matrix.SymmFrobenius V)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq X hseq hlim
  let N : ℕ := Module.finrank ℝ (Matrix.SymmFrobenius V)
  choose v hvK hv_sum using fun n ↦ exists_finrank_sum_of_mem_hull (hseq n)
  have htrace_cont : Continuous (fun Y : Matrix.SymmFrobenius V ↦ Y.toMatrix.trace) :=
    continuous_finsetSum Finset.univ fun k _ ↦ Matrix.SymmFrobenius.continuous_toMatrix_apply k k
  have htrace_lim :
      Filter.Tendsto (fun n ↦ (seq n).toMatrix.trace) Filter.atTop (nhds X.toMatrix.trace) :=
    (htrace_cont.tendsto X).comp hlim
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ htrace_lim).subset_closedBall 0
  let R : ℝ := Real.sqrt (max M 0)
  have hv_ball : ∀ n : ℕ, v n ∈ Metric.closedBall (0 : Fin N → EuclideanSpace ℝ V) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hnorm_sq : ‖v n i‖ ^ 2 ≤ max M 0 := by
      calc ‖v n i‖ ^ 2
        _ = (Matrix.SymmFrobenius.outerSelf (v n i)).toMatrix.trace :=
            (Matrix.SymmFrobenius.trace_toMatrix_outerSelf (v n i)).symm
        _ ≤ ∑ j : Fin N, (Matrix.SymmFrobenius.outerSelf (v n j)).toMatrix.trace :=
            Finset.single_le_sum
              (f := fun j : Fin N ↦ (Matrix.SymmFrobenius.outerSelf (v n j)).toMatrix.trace)
              (fun j _ ↦ by
                rw [Matrix.SymmFrobenius.trace_toMatrix_outerSelf]; exact sq_nonneg _)
              (Finset.mem_univ i)
        _ = (seq n).toMatrix.trace := by rw [hv_sum n, map_sum, Matrix.trace_sum]
        _ ≤ ‖(seq n).toMatrix.trace‖ := le_abs_self _
        _ ≤ M := by simpa using hM ⟨n, rfl⟩
        _ ≤ max M 0 := le_max_left M 0
    exact (Real.le_sqrt (norm_nonneg _) (le_max_right M 0)).mpr hnorm_sq
  obtain ⟨v_star, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin N → EuclideanSpace ℝ V) R).tendsto_subseq hv_ball
  have hv_star_mem : ∀ i : Fin N, v_star i ∈ K := fun i ↦
    K.isClosed.mem_of_tendsto ((continuous_apply i).tendsto v_star |>.comp hφ_lim)
      (Filter.Eventually.of_forall fun n ↦ hvK (φ n) i)
  have hsum_cont : Continuous
      (fun w : Fin N → EuclideanSpace ℝ V ↦ ∑ i : Fin N, Matrix.SymmFrobenius.outerSelf (w i)) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      Matrix.SymmFrobenius.continuous_outerSelf.comp (continuous_apply i)
  have houter_lim :
      Filter.Tendsto (fun n ↦ ∑ i : Fin N, Matrix.SymmFrobenius.outerSelf (v (φ n) i))
        Filter.atTop (nhds (∑ i : Fin N, Matrix.SymmFrobenius.outerSelf (v_star i))) :=
    (hsum_cont.tendsto v_star).comp hφ_lim
  have hseq_sub :
      (fun n ↦ ∑ i : Fin N, Matrix.SymmFrobenius.outerSelf (v (φ n) i)) = fun n ↦ seq (φ n) :=
    funext fun n ↦ (hv_sum (φ n)).symm
  rw [hseq_sub] at houter_lim
  have hX_eq : X = ∑ i : Fin N, Matrix.SymmFrobenius.outerSelf (v_star i) :=
    tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) houter_lim
  rw [hX_eq]
  exact Submodule.sum_mem _ fun i _ ↦ PointedCone.subset_hull ⟨v_star i, hv_star_mem i, rfl⟩

/-- The *set-completely positive matrix cone* $\mathcal{C}_K \subseteq \mathbb{S}^V$ associated
with a proper cone $K \subseteq \mathbb{R}^V$, defined as the conic hull of
$\{v v^\top : v \in K\}$. -/
noncomputable def setCompletelyPositive {V : Type*} [Fintype V]
    (K : ProperCone ℝ (EuclideanSpace ℝ V)) : ProperCone ℝ (Matrix.SymmFrobenius V) where
  toSubmodule :=
    PointedCone.hull ℝ (Matrix.SymmFrobenius.outerSelf '' (K : Set (EuclideanSpace ℝ V)))
  isClosed' := isClosed_hull_outerSelf K

/-- Definitional carrier equality for `PaperLib.ProperCone.setCompletelyPositive`. -/
lemma setCompletelyPositive_def {V : Type*} [Fintype V]
    (K : ProperCone ℝ (EuclideanSpace ℝ V)) :
    (setCompletelyPositive K : Set (Matrix.SymmFrobenius V)) =
      (PointedCone.hull ℝ (Matrix.SymmFrobenius.outerSelf '' (K : Set (EuclideanSpace ℝ V))) :
        Set (Matrix.SymmFrobenius V)) := by rfl

@[simp, grind =] lemma mem_setCompletelyPositive_iff {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {X : Matrix.SymmFrobenius V} :
    X ∈ setCompletelyPositive K ↔
      X ∈ PointedCone.hull ℝ
        (Matrix.SymmFrobenius.outerSelf '' (K : Set (EuclideanSpace ℝ V))) := .rfl

/-- Every rank-one symmetric outer product `outerSelf v` with `v ∈ K` belongs to
`PaperLib.ProperCone.setCompletelyPositive K`. -/
theorem outerSelf_mem_setCompletelyPositive {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {v : EuclideanSpace ℝ V} (hv : v ∈ K) :
    Matrix.SymmFrobenius.outerSelf v ∈ setCompletelyPositive K :=
  PointedCone.subset_hull ⟨v, hv, rfl⟩

/-- Finite-sum characterization of `PaperLib.ProperCone.setCompletelyPositive K`. -/
theorem mem_setCompletelyPositive_iff_exists_fin_sum {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {X : Matrix.SymmFrobenius V} :
    X ∈ setCompletelyPositive K ↔
      ∃ (r : ℕ) (v : Fin r → EuclideanSpace ℝ V),
        (∀ i, v i ∈ K) ∧ X = ∑ i, Matrix.SymmFrobenius.outerSelf (v i) := by
  constructor
  · intro hX
    obtain ⟨r, _, v, hvK, hsum⟩ := exists_fin_sum_le_finrank_of_mem_hull hX
    exact ⟨r, v, hvK, hsum⟩
  · rintro ⟨r, v, hvK, rfl⟩
    exact Submodule.sum_mem (setCompletelyPositive K).toSubmodule
      fun i _ ↦ outerSelf_mem_setCompletelyPositive (hvK i)

/-- Convex-hull characterization of `PaperLib.ProperCone.setCompletelyPositive K`. -/
theorem mem_setCompletelyPositive_iff_mem_convexHull {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {X : Matrix.SymmFrobenius V} :
    X ∈ setCompletelyPositive K ↔
      X ∈ convexHull ℝ
        (Matrix.SymmFrobenius.outerSelf '' (K : Set (EuclideanSpace ℝ V))) := by
  constructor
  · intro hX
    obtain ⟨r, v, hvK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
    rcases r with _ | k
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact subset_convexHull ℝ _ ⟨0, K.zero_mem, Matrix.SymmFrobenius.outerSelf_zero⟩
    · let c : ℝ := ((k + 1 : ℕ) : ℝ)
      have hc_pos : 0 < c := by positivity
      let w : Fin (k + 1) → ℝ := fun _ ↦ c⁻¹
      let z : Fin (k + 1) → Matrix.SymmFrobenius V :=
        fun i ↦ Matrix.SymmFrobenius.outerSelf (Real.sqrt c • v i)
      refine mem_convexHull_of_exists_fintype w z (fun _ ↦ inv_nonneg.mpr hc_pos.le) ?_ ?_ ?_
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hc_pos.ne'
      · intro i; exact ⟨Real.sqrt c • v i, K.smul_mem (hvK i) (Real.sqrt_nonneg c), rfl⟩
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [w, z]
        rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt hc_pos.le, smul_smul,
          inv_mul_cancel₀ hc_pos.ne', one_smul]
  · exact fun hX ↦ convexHull_min (fun _ hy ↦ PointedCone.subset_hull hy)
      (setCompletelyPositive K).convex hX

/-- Monotonicity of `PaperLib.ProperCone.setCompletelyPositive`: if `K₁ ≤ K₂`, then
`setCompletelyPositive K₁ ≤ setCompletelyPositive K₂`. -/
theorem setCompletelyPositive_mono {V : Type*} [Fintype V]
    {K₁ K₂ : ProperCone ℝ (EuclideanSpace ℝ V)} (h : K₁ ≤ K₂) :
    setCompletelyPositive K₁ ≤ setCompletelyPositive K₂ :=
  Submodule.span_mono (Set.image_mono h)

/-- Every set-completely positive matrix cone is contained in `ProperCone.psdCone V`. -/
theorem setCompletelyPositive_le_psdCone {V : Type*} [Fintype V]
    (K : ProperCone ℝ (EuclideanSpace ℝ V)) :
    setCompletelyPositive K ≤ psdCone V := by
  intro X hX
  obtain ⟨r, v, _, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  exact Submodule.sum_mem (psdCone V).toSubmodule fun i _ ↦ outerSelf_mem_psdCone (v i)

/-- Every set-completely positive matrix cone is salient. -/
theorem isSalient_setCompletelyPositive {V : Type*} [Fintype V]
    (K : ProperCone ℝ (EuclideanSpace ℝ V)) :
    (setCompletelyPositive K).IsSalient :=
  (isSalient_psdCone V).anti (setCompletelyPositive_le_psdCone K)

/-- Every matrix in `setCompletelyPositive (nonnegOrthant V)` has nonnegative entries. -/
theorem nonneg_of_mem_setCompletelyPositive_nonnegOrthant {V : Type*} [Fintype V]
    {X : Matrix.SymmFrobenius V}
    (hX : X ∈ setCompletelyPositive (nonnegOrthant V)) (i j : V) :
    0 ≤ X.toMatrix i j := by
  obtain ⟨r, v, hvK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hvK k i) (hvK k j)

/-- For the total cone `⊤ : ProperCone ℝ (EuclideanSpace ℝ V)`, `setCompletelyPositive ⊤`
coincides with the positive semidefinite cone `psdCone V` by the real spectral theorem. -/
@[simp] theorem setCompletelyPositive_top_eq_psdCone (V : Type*) [Fintype V] :
    setCompletelyPositive (⊤ : ProperCone ℝ (EuclideanSpace ℝ V)) = psdCone V := by
  refine le_antisymm (setCompletelyPositive_le_psdCone ⊤) fun X hX ↦ ?_
  classical
  rw [mem_psdCone_iff] at hX
  let U : Matrix V V ℝ := hX.isHermitian.eigenvectorUnitary
  let lam : V → ℝ := hX.isHermitian.eigenvalues
  let v : V → EuclideanSpace ℝ V := fun k ↦ WithLp.toLp 2 fun i ↦ Real.sqrt (lam k) * U i k
  have hX_sum : X = ∑ k : V, Matrix.SymmFrobenius.outerSelf (v k) := by
    ext i j
    have hspec : X.toMatrix i j = ((U * Matrix.diagonal lam) * Uᴴ) i j := by
      conv_lhs => rw [hX.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    rw [hspec]
    simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, star_trivial,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlam : 0 ≤ lam k := hX.eigenvalues_nonneg k
    calc U i k * lam k * U j k
      _ = U i k * (Real.sqrt (lam k) * Real.sqrt (lam k)) * U j k := by
          rw [Real.mul_self_sqrt hlam]
      _ = (Real.sqrt (lam k) * U i k) * (Real.sqrt (lam k) * U j k) := by ring
  rw [hX_sum]
  exact Submodule.sum_mem (setCompletelyPositive ⊤).toSubmodule
    fun k _ ↦ outerSelf_mem_setCompletelyPositive trivial

@[simp] theorem setCompletelyPositive_bot (V : Type*) [Fintype V] :
    setCompletelyPositive (⊥ : ProperCone ℝ (EuclideanSpace ℝ V)) = ⊥ := by
  refine le_antisymm (fun X hX ↦ ?_) bot_le
  obtain ⟨r, v, hv, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  have hzero : ∀ i : Fin r, Matrix.SymmFrobenius.outerSelf (v i) = 0 := fun i ↦ by
    have hvi : v i = 0 := hv i
    rw [hvi, Matrix.SymmFrobenius.outerSelf_zero]
  simp [hzero]

end SetCompletelyPositive

/-! ### Product cones, block extraction, and block-diagonal embeddings -/

section ProductCones

/-- Pulls back the $L^2$ product cone `K₁.prodLp K₂` along `PiLp.sumPiLpEquivProdLpPiLp 2` to form
a proper cone in `EuclideanSpace ℝ (V₁ ⊕ V₂)`. -/
noncomputable def prodSum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)) :
    ProperCone ℝ (EuclideanSpace ℝ (V₁ ⊕ V₂)) :=
  (K₁.prodLp K₂).comap
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : V₁ ⊕ V₂ ↦ ℝ)).toContinuousLinearEquiv

lemma prodSum_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)) (K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)) :
    prodSum K₁ K₂ = (K₁.prodLp K₂).comap
      (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : V₁ ⊕ V₂ ↦ ℝ)).toContinuousLinearEquiv := by
  rfl

@[simp, grind =] theorem mem_prodSum_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {v : EuclideanSpace ℝ (V₁ ⊕ V₂)} :
    v ∈ prodSum K₁ K₂ ↔ EuclideanSpace.sumFst v ∈ K₁ ∧ EuclideanSpace.sumSnd v ∈ K₂ := by
  rw [prodSum_def, mem_comap, mem_prodLp_iff]; rfl

theorem inlZeroPad_mem_prodSum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {u : EuclideanSpace ℝ V₁} (hu : u ∈ K₁) :
    EuclideanSpace.inlZeroPad (V₂ := V₂) u ∈ prodSum K₁ K₂ := by
  rw [mem_prodSum_iff, EuclideanSpace.sumFst_inlZeroPad, EuclideanSpace.sumSnd_inlZeroPad]
  exact ⟨hu, K₂.zero_mem⟩

theorem inrZeroPad_mem_prodSum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {w : EuclideanSpace ℝ V₂} (hw : w ∈ K₂) :
    EuclideanSpace.inrZeroPad (V₁ := V₁) w ∈ prodSum K₁ K₂ := by
  rw [mem_prodSum_iff, EuclideanSpace.sumFst_inrZeroPad, EuclideanSpace.sumSnd_inrZeroPad]
  exact ⟨K₁.zero_mem, hw⟩

/-- Subcone extraction for the upper-left diagonal block of a block symmetric matrix in
`setCompletelyPositive (prodSum K₁ K₂)`. -/
theorem mem_setCompletelyPositive_prodLp_fst {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {X : Matrix.SymmFrobenius V₁} {Z : Matrix V₂ V₁ ℝ} {Y : Matrix.SymmFrobenius V₂}
    (h : Matrix.SymmFrobenius.fromBlocks X Z Y ∈
      setCompletelyPositive (prodSum K₁ K₂)) :
    X ∈ setCompletelyPositive K₁ := by
  obtain ⟨r, v, hvK, hsum⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp h
  refine mem_setCompletelyPositive_iff_exists_fin_sum.mpr
    ⟨r, fun k ↦ EuclideanSpace.sumFst (v k), fun k ↦ (mem_prodSum_iff.mp (hvK k)).1, ?_⟩
  ext i j
  rw [← Matrix.SymmFrobenius.toMatrix_fromBlocks_inl_inl X Z Y i j, hsum]
  simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    EuclideanSpace.sumFst_apply]

/-- Subcone extraction for the lower-right diagonal block of a block symmetric matrix in
`setCompletelyPositive (prodSum K₁ K₂)`. -/
theorem mem_setCompletelyPositive_prodLp_snd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {X : Matrix.SymmFrobenius V₁} {Z : Matrix V₂ V₁ ℝ} {Y : Matrix.SymmFrobenius V₂}
    (h : Matrix.SymmFrobenius.fromBlocks X Z Y ∈
      setCompletelyPositive (prodSum K₁ K₂)) :
    Y ∈ setCompletelyPositive K₂ := by
  obtain ⟨r, v, hvK, hsum⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp h
  refine mem_setCompletelyPositive_iff_exists_fin_sum.mpr
    ⟨r, fun k ↦ EuclideanSpace.sumSnd (v k), fun k ↦ (mem_prodSum_iff.mp (hvK k)).2, ?_⟩
  ext i j
  rw [← Matrix.SymmFrobenius.toMatrix_fromBlocks_inr_inr X Z Y i j, hsum]
  simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    EuclideanSpace.sumSnd_apply]

/-- Zero-padded upper-left block embedding into `setCompletelyPositive (prodSum K₁ K₂)`. -/
theorem inlBlock_mem_setCompletelyPositive_prodSum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {X : Matrix.SymmFrobenius V₁} (hX : X ∈ setCompletelyPositive K₁) :
    Matrix.SymmFrobenius.inlBlock (V₂ := V₂) X ∈ setCompletelyPositive (prodSum K₁ K₂) := by
  obtain ⟨r, u, huK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  refine mem_setCompletelyPositive_iff_exists_fin_sum.mpr
    ⟨r, fun k ↦ EuclideanSpace.inlZeroPad (u k), fun k ↦ inlZeroPad_mem_prodSum (huK k), ?_⟩
  clear hX
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Matrix.SymmFrobenius.inlBlock_add,
      Matrix.SymmFrobenius.inlBlock_outerSelf]
    exact congrArg _ (ih (fun k ↦ u k.succ) (fun k ↦ huK k.succ))

/-- Zero-padded lower-right block embedding into `setCompletelyPositive (prodSum K₁ K₂)`. -/
theorem inrBlock_mem_setCompletelyPositive_prodSum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {Y : Matrix.SymmFrobenius V₂} (hY : Y ∈ setCompletelyPositive K₂) :
    Matrix.SymmFrobenius.inrBlock (V₁ := V₁) Y ∈ setCompletelyPositive (prodSum K₁ K₂) := by
  obtain ⟨r, w, hwK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hY
  refine mem_setCompletelyPositive_iff_exists_fin_sum.mpr
    ⟨r, fun k ↦ EuclideanSpace.inrZeroPad (w k), fun k ↦ inrZeroPad_mem_prodSum (hwK k), ?_⟩
  clear hY
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Matrix.SymmFrobenius.inrBlock_add,
      Matrix.SymmFrobenius.inrBlock_outerSelf]
    exact congrArg _ (ih (fun k ↦ w k.succ) (fun k ↦ hwK k.succ))

/-- Block-diagonal embedding: if `X ∈ setCompletelyPositive K₁` and
`Y ∈ setCompletelyPositive K₂`, then `fromBlocks X 0 Y ∈ setCompletelyPositive (prodSum K₁ K₂)`. -/
theorem fromBlocks_zero_mem_setCompletelyPositive_prodLp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {X : Matrix.SymmFrobenius V₁} {Y : Matrix.SymmFrobenius V₂}
    (hX : X ∈ setCompletelyPositive K₁) (hY : Y ∈ setCompletelyPositive K₂) :
    Matrix.SymmFrobenius.fromBlocks X 0 Y ∈ setCompletelyPositive (prodSum K₁ K₂) := by
  rw [← Matrix.SymmFrobenius.inlBlock_add_inrBlock]
  exact (setCompletelyPositive (prodSum K₁ K₂)).add_mem
    (inlBlock_mem_setCompletelyPositive_prodSum hX)
    (inrBlock_mem_setCompletelyPositive_prodSum hY)

theorem fromBlocks_zero_mem_setCompletelyPositive_prodLp_iff
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ V₁)} {K₂ : ProperCone ℝ (EuclideanSpace ℝ V₂)}
    {X : Matrix.SymmFrobenius V₁} {Y : Matrix.SymmFrobenius V₂} :
    Matrix.SymmFrobenius.fromBlocks X 0 Y ∈ setCompletelyPositive (prodSum K₁ K₂) ↔
      X ∈ setCompletelyPositive K₁ ∧ Y ∈ setCompletelyPositive K₂ :=
  ⟨fun h ↦ ⟨mem_setCompletelyPositive_prodLp_fst h, mem_setCompletelyPositive_prodLp_snd h⟩,
    fun ⟨hX, hY⟩ ↦ fromBlocks_zero_mem_setCompletelyPositive_prodLp hX hY⟩

/-- Indexed product cone of a family `K : ∀ s : S, ProperCone ℝ (EuclideanSpace ℝ (V s))`
inside `EuclideanSpace ℝ (Σ s, V s)`. -/
noncomputable def piSigma {S : Type*} {V : S → Type*}
    (K : ∀ s, ProperCone ℝ (EuclideanSpace ℝ (V s))) :
    ProperCone ℝ (EuclideanSpace ℝ (Σ s, V s)) where
  carrier := {v | ∀ s, EuclideanSpace.sigmaRestrict s v ∈ K s}
  add_mem' {a b} ha hb s := by
    have heq : EuclideanSpace.sigmaRestrict s (a + b) =
        EuclideanSpace.sigmaRestrict s a + EuclideanSpace.sigmaRestrict s b := by ext i; simp
    rw [heq]; exact (K s).add_mem (ha s) (hb s)
  zero_mem' s := by
    have heq : EuclideanSpace.sigmaRestrict s (0 : EuclideanSpace ℝ (Σ t, V t)) = 0 := by
      ext i; simp
    rw [heq]; exact (K s).zero_mem
  smul_mem' c {a} ha s := by
    have heq : EuclideanSpace.sigmaRestrict s (c • a) = c • EuclideanSpace.sigmaRestrict s a := by
      ext i; simp
    rw [heq]; exact (K s).smul_mem (ha s) c.2
  isClosed' := by
    rw [show {v : EuclideanSpace ℝ (Σ s, V s) | ∀ s, EuclideanSpace.sigmaRestrict s v ∈ K s} =
      ⋂ s : S, (fun v : EuclideanSpace ℝ (Σ t, V t) ↦ EuclideanSpace.sigmaRestrict s v) ⁻¹'
        (K s : Set (EuclideanSpace ℝ (V s))) by ext v; simp]
    exact isClosed_iInter fun s ↦ (K s).isClosed.preimage
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (⟨s, i⟩ : Σ t, V t)))

@[grind =] theorem mem_piSigma_iff {S : Type*} {V : S → Type*}
    {K : ∀ s, ProperCone ℝ (EuclideanSpace ℝ (V s))}
    {v : EuclideanSpace ℝ (Σ s, V s)} :
    v ∈ piSigma K ↔ ∀ s, EuclideanSpace.sigmaRestrict s v ∈ K s := .rfl

/-- Zero-padding embeds `K s` into `PaperLib.ProperCone.piSigma K`. -/
theorem sigmaZeroPad_mem_piSigma {S : Type*} [DecidableEq S] {V : S → Type*}
    {K : ∀ s, ProperCone ℝ (EuclideanSpace ℝ (V s))}
    (s : S) {u : EuclideanSpace ℝ (V s)} (hu : u ∈ K s) :
    EuclideanSpace.sigmaZeroPad s u ∈ piSigma K := by
  intro t
  by_cases hts : t = s
  · subst hts
    have heq : EuclideanSpace.sigmaRestrict t (EuclideanSpace.sigmaZeroPad t u) = u := by
      ext i; simp
    rwa [heq]
  · have heq : EuclideanSpace.sigmaRestrict t (EuclideanSpace.sigmaZeroPad s u) = 0 := by
      ext i; simp [hts]
    rw [heq]; exact (K t).zero_mem

/-- Zero-padded `s`-th diagonal block embedding into `setCompletelyPositive (piSigma K)`. -/
theorem sigmaBlock_mem_setCompletelyPositive_piSigma {S : Type*} [Fintype S] [DecidableEq S]
    {V : S → Type*} [∀ s, Fintype (V s)] {K : ∀ s, ProperCone ℝ (EuclideanSpace ℝ (V s))}
    (s : S) {X : Matrix.SymmFrobenius (V s)} (hX : X ∈ setCompletelyPositive (K s)) :
    Matrix.SymmFrobenius.sigmaBlock s X ∈ setCompletelyPositive (piSigma K) := by
  obtain ⟨r, u, huK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  refine mem_setCompletelyPositive_iff_exists_fin_sum.mpr
    ⟨r, fun k ↦ EuclideanSpace.sigmaZeroPad s (u k),
      fun k ↦ sigmaZeroPad_mem_piSigma s (huK k), ?_⟩
  clear hX
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Matrix.SymmFrobenius.sigmaBlock_add,
      Matrix.SymmFrobenius.sigmaBlock_outerSelf]
    exact congrArg _ (ih (fun k ↦ u k.succ) (fun k ↦ huK k.succ))

/-- Block-diagonal sum embedding into `setCompletelyPositive (piSigma K)`. -/
theorem sum_sigmaBlock_mem_setCompletelyPositive_piSigma {S : Type*} [Fintype S] [DecidableEq S]
    {V : S → Type*} [∀ s, Fintype (V s)] {K : ∀ s, ProperCone ℝ (EuclideanSpace ℝ (V s))}
    {X : ∀ s, Matrix.SymmFrobenius (V s)}
    (hX : ∀ s, X s ∈ setCompletelyPositive (K s)) :
    (∑ s : S, Matrix.SymmFrobenius.sigmaBlock s (X s)) ∈ setCompletelyPositive (piSigma K) :=
  Submodule.sum_mem (setCompletelyPositive (piSigma K)).toSubmodule
    fun s _ ↦ sigmaBlock_mem_setCompletelyPositive_piSigma s (hX s)

/-- Subcone extraction of the `s`-th diagonal block from `setCompletelyPositive (piSigma K)`. -/
theorem diagBlock_mem_setCompletelyPositive_of_mem_piSigma {S : Type*} [Fintype S]
    {V : S → Type*} [∀ s, Fintype (V s)] {K : ∀ s, ProperCone ℝ (EuclideanSpace ℝ (V s))}
    {M : Matrix.SymmFrobenius (Σ t, V t)} (hM : M ∈ setCompletelyPositive (piSigma K))
    (s : S) :
    Matrix.SymmFrobenius.diagBlock s M ∈ setCompletelyPositive (K s) := by
  obtain ⟨r, v, hvK, hsum⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hM
  refine mem_setCompletelyPositive_iff_exists_fin_sum.mpr
    ⟨r, fun k ↦ EuclideanSpace.sigmaRestrict s (v k), fun k ↦ hvK k s, ?_⟩
  ext i j
  rw [Matrix.SymmFrobenius.toMatrix_diagBlock_apply, hsum]
  simp only [map_sum, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    EuclideanSpace.sigmaRestrict_apply]

end ProductCones

/-! ### Trace-slice compactness, extreme points, and generalized StQP reformulations -/

section TraceSliceAndExtremePoints

private lemma exists_pos_mul_norm_le_inner_of_mem_interior_innerDual
    {V : Type*} [Fintype V] {K : ProperCone ℝ (EuclideanSpace ℝ V)}
    {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V))) :
    ∃ δ > 0, ∀ v ∈ K, δ * ‖v‖ ≤ inner ℝ a v := by
  have hadj : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).adjoint a = a := by
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  obtain ⟨δ, hδ, hbound⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_adjoint_mem_interior (hadj ▸ ha)
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  simpa [real_inner_comm] using hbound v hv

/-- Norm coercivity on `setCompletelyPositive K` for `a ∈ interior (innerDual K)`. -/
theorem exists_pos_sq_mul_norm_le_inner_outerSelf
    {V : Type*} [Fintype V] {K : ProperCone ℝ (EuclideanSpace ℝ V)}
    {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V))) :
    ∃ δ > 0, ∀ X ∈ setCompletelyPositive K,
      δ ^ 2 * ‖X‖ ≤ inner ℝ (Matrix.SymmFrobenius.outerSelf a) X := by
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_mem_interior_innerDual ha
  refine ⟨δ, hδ, fun X hX ↦ ?_⟩
  obtain ⟨r, v, hvK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  have hterm : ∀ i : Fin r,
      δ ^ 2 * ‖Matrix.SymmFrobenius.outerSelf (v i)‖ ≤
        inner ℝ (Matrix.SymmFrobenius.outerSelf a) (Matrix.SymmFrobenius.outerSelf (v i)) := by
    intro i
    have h1 : 0 ≤ δ * ‖v i‖ := mul_nonneg hδ.le (norm_nonneg _)
    have h2 : δ * ‖v i‖ ≤ inner ℝ a (v i) := hbound (v i) (hvK i)
    have hsq : (δ * ‖v i‖) ^ 2 ≤ (inner ℝ a (v i)) ^ 2 := (sq_le_sq₀ h1 (h1.trans h2)).mpr h2
    rw [Matrix.SymmFrobenius.norm_outerSelf, Matrix.SymmFrobenius.inner_outerSelf_outerSelf]
    linarith [show (δ * ‖v i‖) ^ 2 = δ ^ 2 * ‖v i‖ ^ 2 by ring]
  calc δ ^ 2 * ‖∑ i : Fin r, Matrix.SymmFrobenius.outerSelf (v i)‖
    _ ≤ δ ^ 2 * ∑ i : Fin r, ‖Matrix.SymmFrobenius.outerSelf (v i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg δ)
    _ = ∑ i : Fin r, δ ^ 2 * ‖Matrix.SymmFrobenius.outerSelf (v i)‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin r,
          inner ℝ (Matrix.SymmFrobenius.outerSelf a) (Matrix.SymmFrobenius.outerSelf (v i)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = inner ℝ (Matrix.SymmFrobenius.outerSelf a)
          (∑ i : Fin r, Matrix.SymmFrobenius.outerSelf (v i)) := (inner_sum _ _ _).symm

/-- Any `X ∈ setCompletelyPositive K` pairing to `0` with `outerSelf a` vanishes when
`a ∈ interior (innerDual K)`. -/
theorem eq_zero_of_mem_setCompletelyPositive_of_inner_outerSelf_eq_zero
    {V : Type*} [Fintype V] {K : ProperCone ℝ (EuclideanSpace ℝ V)}
    {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V)))
    {X : Matrix.SymmFrobenius V} (hX : X ∈ setCompletelyPositive K)
    (h0 : inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = 0) :
    X = 0 := by
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_sq_mul_norm_le_inner_outerSelf ha
  have hle : ‖X‖ * δ ^ 2 ≤ 0 := by rw [mul_comm, ← h0]; exact hbound X hX
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hle (sq_pos_of_pos hδ))

private lemma inner_outerSelf_nonneg_of_mem_setCompletelyPositive
    {V : Type*} [Fintype V] {K : ProperCone ℝ (EuclideanSpace ℝ V)}
    (w : EuclideanSpace ℝ V) {Z : Matrix.SymmFrobenius V}
    (hZ : Z ∈ setCompletelyPositive K) :
    0 ≤ inner ℝ (Matrix.SymmFrobenius.outerSelf w) Z := by
  obtain ⟨r, z, _, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hZ
  rw [inner_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf]; exact sq_nonneg _

/-- Trace coercivity bound on `setCompletelyPositive K` for any `a ∈ interior (innerDual K)`. -/
theorem trace_le_of_mem_setCompletelyPositive_slice {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V))) :
    ∃ δ > 0, ∀ X ∈ setCompletelyPositive K,
      δ ^ 2 * X.toMatrix.trace ≤ inner ℝ (Matrix.SymmFrobenius.outerSelf a) X := by
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_mem_interior_innerDual ha
  refine ⟨δ, hδ, fun X hX ↦ ?_⟩
  obtain ⟨r, v, hvK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  rw [map_sum, Matrix.trace_sum, Finset.mul_sum, inner_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Matrix.SymmFrobenius.trace_toMatrix_outerSelf,
    Matrix.SymmFrobenius.inner_outerSelf_outerSelf]
  have h1 : 0 ≤ δ * ‖v i‖ := mul_nonneg hδ.le (norm_nonneg _)
  have h2 : δ * ‖v i‖ ≤ inner ℝ a (v i) := hbound (v i) (hvK i)
  have hsq : (δ * ‖v i‖) ^ 2 ≤ (inner ℝ a (v i)) ^ 2 := (sq_le_sq₀ h1 (h1.trans h2)).mpr h2
  linarith [show (δ * ‖v i‖) ^ 2 = δ ^ 2 * ‖v i‖ ^ 2 by ring]

/-- Compactness of every hyperplane trace slice
`{X ∈ setCompletelyPositive K | inner ℝ (outerSelf a) X = d}` when
`a ∈ interior (ProperCone.innerDual K)`. -/
theorem isCompact_setCompletelyPositive_slice {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V)))
    (d : ℝ) :
    IsCompact {X : Matrix.SymmFrobenius V |
      X ∈ setCompletelyPositive K ∧
        inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = d} := by
  have hclosed : IsClosed {X : Matrix.SymmFrobenius V |
      X ∈ setCompletelyPositive K ∧
        inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = d} :=
    (setCompletelyPositive K).isClosed.inter
      (isClosed_singleton.preimage
        (continuous_const.inner (continuous_id : Continuous fun X : Matrix.SymmFrobenius V ↦ X)))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [isBounded_iff_forall_norm_le]
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_sq_mul_norm_le_inner_outerSelf ha
  refine ⟨d / δ ^ 2, fun X ⟨hXK, hXd⟩ ↦ ?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm, ← hXd]
  exact hbound X hXK

/-- Nonemptiness of the hyperplane trace slice
`{X ∈ setCompletelyPositive K | inner ℝ (outerSelf a) X = d}` when `a ∈ interior (innerDual K)`,
`0 ≤ d`, and `d = 0 ∨ (K : Set _) ≠ {0}`. -/
theorem nonempty_setCompletelyPositive_slice {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V)))
    {d : ℝ} (hd : 0 ≤ d) (hne : d = 0 ∨ (K : Set (EuclideanSpace ℝ V)) ≠ {0}) :
    {X : Matrix.SymmFrobenius V |
      X ∈ setCompletelyPositive K ∧
        inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = d}.Nonempty := by
  rcases hne with rfl | hK
  · exact ⟨0, (setCompletelyPositive K).zero_mem, inner_zero_right _⟩
  · have hex : ∃ v ∈ K, v ≠ 0 := by
      by_contra! hall
      exact hK (Set.eq_singleton_iff_unique_mem.mpr ⟨K.zero_mem, hall⟩)
    obtain ⟨v, hvK, hv0⟩ := hex
    obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_mem_interior_innerDual ha
    have hav_pos : 0 < inner ℝ a v :=
      lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.mpr hv0)) (hbound v hvK)
    let t : ℝ := Real.sqrt d / inner ℝ a v
    have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg d) hav_pos.le
    refine ⟨Matrix.SymmFrobenius.outerSelf (t • v),
      outerSelf_mem_setCompletelyPositive (K.smul_mem hvK ht), ?_⟩
    rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf, inner_smul_right,
      div_mul_cancel₀ _ hav_pos.ne', Real.sq_sqrt hd]

private lemma exists_outerSelf_of_mem_extremePoints_slice
    {V : Type*} [Fintype V] {K : ProperCone ℝ (EuclideanSpace ℝ V)}
    {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V)))
    (d : ℝ) :
    ∀ (r : ℕ) (v : Fin r → EuclideanSpace ℝ V),
      (∀ i, v i ∈ K) →
      (∑ i, Matrix.SymmFrobenius.outerSelf (v i)) ∈ Set.extremePoints ℝ
        {Y : Matrix.SymmFrobenius V |
          Y ∈ setCompletelyPositive K ∧
            inner ℝ (Matrix.SymmFrobenius.outerSelf a) Y = d} →
      ∃ u ∈ K, Matrix.SymmFrobenius.outerSelf u =
        ∑ i, Matrix.SymmFrobenius.outerSelf (v i) ∧
        inner ℝ (Matrix.SymmFrobenius.outerSelf a)
          (Matrix.SymmFrobenius.outerSelf u) = d := by
  intro r
  induction r with
  | zero =>
    intro v _ hextr
    have hd0 : inner ℝ (Matrix.SymmFrobenius.outerSelf a) (0 : Matrix.SymmFrobenius V) = d := by
      have hmem := hextr.1; simpa using hmem.2
    rw [inner_zero_right] at hd0
    exact ⟨0, K.zero_mem, by simp [hd0]⟩
  | succ r ih =>
    intro v hvK hextr
    set X₀ : Matrix.SymmFrobenius V := Matrix.SymmFrobenius.outerSelf (v 0)
    set Y : Matrix.SymmFrobenius V := ∑ i : Fin r, Matrix.SymmFrobenius.outerSelf (v i.succ)
    have hsum_eq : ∑ i : Fin (r + 1), Matrix.SymmFrobenius.outerSelf (v i) = X₀ + Y :=
      Fin.sum_univ_succ _
    have hX₀K : X₀ ∈ setCompletelyPositive K := outerSelf_mem_setCompletelyPositive (hvK 0)
    have hYK : Y ∈ setCompletelyPositive K :=
      Submodule.sum_mem _ fun i _ ↦ outerSelf_mem_setCompletelyPositive (hvK i.succ)
    set d₁ : ℝ := inner ℝ (Matrix.SymmFrobenius.outerSelf a) X₀
    set d₂ : ℝ := inner ℝ (Matrix.SymmFrobenius.outerSelf a) Y
    have hd₁_nn : 0 ≤ d₁ := inner_outerSelf_nonneg_of_mem_setCompletelyPositive a hX₀K
    have hd₂_nn : 0 ≤ d₂ := inner_outerSelf_nonneg_of_mem_setCompletelyPositive a hYK
    have hd_sum : d₁ + d₂ = d := by
      have hmem := hextr.1; rw [hsum_eq] at hmem
      simpa [d₁, d₂, inner_add_right] using hmem.2
    rcases eq_or_lt_of_le hd₁_nn with hd₁0 | hd₁_pos
    · have hX₀0 : X₀ = 0 :=
        eq_zero_of_mem_setCompletelyPositive_of_inner_outerSelf_eq_zero ha hX₀K hd₁0.symm
      have hY_eq : ∑ i : Fin (r + 1), Matrix.SymmFrobenius.outerSelf (v i) = Y := by
        rw [hsum_eq, hX₀0, zero_add]
      rw [hY_eq] at hextr ⊢
      exact ih (fun i ↦ v i.succ) (fun i ↦ hvK i.succ) hextr
    · rcases eq_or_lt_of_le hd₂_nn with hd₂0 | hd₂_pos
      · have hY0 : Y = 0 :=
          eq_zero_of_mem_setCompletelyPositive_of_inner_outerSelf_eq_zero ha hYK hd₂0.symm
        have hX₀_eq : ∑ i : Fin (r + 1), Matrix.SymmFrobenius.outerSelf (v i) = X₀ := by
          rw [hsum_eq, hY0, add_zero]
        exact ⟨v 0, hvK 0, hX₀_eq.symm, by change d₁ = d; linarith⟩
      · have hd_pos : 0 < d := by linarith
        let X₁ : Matrix.SymmFrobenius V := (d / d₁) • X₀
        let X₂ : Matrix.SymmFrobenius V := (d / d₂) • Y
        have hX₁K : X₁ ∈ setCompletelyPositive K :=
          (setCompletelyPositive K).smul_mem hX₀K (div_nonneg hd_pos.le hd₁_nn)
        have hX₂K : X₂ ∈ setCompletelyPositive K :=
          (setCompletelyPositive K).smul_mem hYK (div_nonneg hd_pos.le hd₂_nn)
        have hX₁d : inner ℝ (Matrix.SymmFrobenius.outerSelf a) X₁ = d := by
          dsimp [X₁]; rw [inner_smul_right]; exact div_mul_cancel₀ d hd₁_pos.ne'
        have hX₂d : inner ℝ (Matrix.SymmFrobenius.outerSelf a) X₂ = d := by
          dsimp [X₂]; rw [inner_smul_right]; exact div_mul_cancel₀ d hd₂_pos.ne'
        have hseg : (∑ i : Fin (r + 1), Matrix.SymmFrobenius.outerSelf (v i)) ∈
            openSegment ℝ X₁ X₂ := by
          refine ⟨d₁ / d, d₂ / d, div_pos hd₁_pos hd_pos, div_pos hd₂_pos hd_pos, ?_, ?_⟩
          · rw [← add_div, hd_sum, div_self hd_pos.ne']
          · dsimp [X₁, X₂]
            rw [smul_smul, smul_smul, div_mul_div_cancel₀ hd_pos.ne', div_self hd₁_pos.ne',
              div_mul_div_cancel₀ hd_pos.ne', div_self hd₂_pos.ne', one_smul, one_smul, hsum_eq]
        have hX₁_eq : X₁ = ∑ i : Fin (r + 1), Matrix.SymmFrobenius.outerSelf (v i) :=
          (mem_extremePoints_iff_left.mp hextr).2 X₁ ⟨hX₁K, hX₁d⟩ X₂ ⟨hX₂K, hX₂d⟩ hseg
        refine ⟨Real.sqrt (d / d₁) • v 0, K.smul_mem (hvK 0) (Real.sqrt_nonneg _), ?_, ?_⟩
        · rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt (div_nonneg hd_pos.le hd₁_nn)]
          exact hX₁_eq
        · rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt (div_nonneg hd_pos.le hd₁_nn)]
          exact hX₁d

/-- Extreme-point characterization of a trace slice of
`PaperLib.ProperCone.setCompletelyPositive K`: when `a ∈ interior (ProperCone.innerDual K)`,
the extreme points of `{X ∈ setCompletelyPositive K | inner ℝ (outerSelf a) X = d}` are precisely
its rank-one elements `outerSelf v` (`v ∈ K`). -/
theorem mem_extremePoints_setCompletelyPositive_slice_iff {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V)))
    (d : ℝ) (X : Matrix.SymmFrobenius V) :
    X ∈ Set.extremePoints ℝ
      {Y : Matrix.SymmFrobenius V |
        Y ∈ setCompletelyPositive K ∧
          inner ℝ (Matrix.SymmFrobenius.outerSelf a) Y = d} ↔
      ∃ v ∈ K, Matrix.SymmFrobenius.outerSelf v = X ∧
        inner ℝ (Matrix.SymmFrobenius.outerSelf a)
          (Matrix.SymmFrobenius.outerSelf v) = d := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨r, v, hvK, rfl⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hX.1.1
    exact exists_outerSelf_of_mem_extremePoints_slice ha d r v hvK hX
  · rintro ⟨v, hvK, rfl, hvd⟩
    refine mem_extremePoints_iff_left.mpr
      ⟨⟨outerSelf_mem_setCompletelyPositive hvK, hvd⟩,
        fun Y₁ ⟨hY₁K, hY₁d⟩ Y₂ ⟨hY₂K, hY₂d⟩ hseg ↦ ?_⟩
    rcases hseg with ⟨t₁, t₂, ht₁, ht₂, ht₁₂, hcomb⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · have hY₁0 : Y₁ = 0 :=
        eq_zero_of_mem_setCompletelyPositive_of_inner_outerSelf_eq_zero ha hY₁K hY₁d
      have hv0 : Matrix.SymmFrobenius.outerSelf v = 0 :=
        eq_zero_of_mem_setCompletelyPositive_of_inner_outerSelf_eq_zero ha
          (outerSelf_mem_setCompletelyPositive hvK) hvd
      rw [hY₁0, hv0]
    · have hv_ne : v ≠ 0 := fun hv0 ↦ by
        rw [hv0, Matrix.SymmFrobenius.outerSelf_zero, inner_zero_right] at hvd
        exact hd0 hvd.symm
      have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
      obtain ⟨r, u, _, hu_sum⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hY₁K
      let c : Fin r → ℝ := fun i ↦ inner ℝ v (u i) / ‖v‖ ^ 2
      have hu_eq : ∀ i : Fin r, u i = c i • v := by
        intro i
        let w : EuclideanSpace ℝ V := u i - c i • v
        have hwv : inner ℝ w v = 0 := by
          dsimp [w, c]
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hv_sq_pos.ne', real_inner_comm, sub_self]
        have hw_comb :
            inner ℝ (Matrix.SymmFrobenius.outerSelf w) (Matrix.SymmFrobenius.outerSelf v) = 0 := by
          rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf, hwv, sq, zero_mul]
        rw [← hcomb, inner_add_right, inner_smul_right, inner_smul_right] at hw_comb
        have hY₁_nn : 0 ≤ inner ℝ (Matrix.SymmFrobenius.outerSelf w) Y₁ :=
          inner_outerSelf_nonneg_of_mem_setCompletelyPositive w hY₁K
        have hY₂_nn : 0 ≤ inner ℝ (Matrix.SymmFrobenius.outerSelf w) Y₂ :=
          inner_outerSelf_nonneg_of_mem_setCompletelyPositive w hY₂K
        have hwY₁ : inner ℝ (Matrix.SymmFrobenius.outerSelf w) Y₁ = 0 := by nlinarith
        rw [hu_sum, inner_sum] at hwY₁
        have hwui_sq : (inner ℝ w (u i)) ^ 2 = 0 := by
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by
            rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf]; exact sq_nonneg _)).mp
            hwY₁ i (Finset.mem_univ i)
          rwa [Matrix.SymmFrobenius.inner_outerSelf_outerSelf] at hzero
        have hwui : inner ℝ w (u i) = 0 := sq_eq_zero_iff.mp hwui_sq
        have hww : inner ℝ w w = 0 := by
          calc inner ℝ w w = inner ℝ w (u i - c i • v) := rfl
            _ = inner ℝ w (u i) - c i * inner ℝ w v := by rw [inner_sub_right, inner_smul_right]
            _ = 0 := by rw [hwui, hwv, mul_zero, sub_zero]
        exact sub_eq_zero.mp (real_inner_self_nonpos.mp hww.le)
      have hY₁_smul : Y₁ = (∑ i : Fin r, c i ^ 2) • Matrix.SymmFrobenius.outerSelf v := by
        rw [hu_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [hu_eq i, Matrix.SymmFrobenius.outerSelf_smul]
      have hsum_c : ∑ i : Fin r, c i ^ 2 = 1 := by
        have hd_eq : (∑ i : Fin r, c i ^ 2) * d = 1 * d := by
          calc (∑ i : Fin r, c i ^ 2) * d
            _ = (∑ i : Fin r, c i ^ 2) *
                  inner ℝ (Matrix.SymmFrobenius.outerSelf a)
                    (Matrix.SymmFrobenius.outerSelf v) := by rw [hvd]
            _ = inner ℝ (Matrix.SymmFrobenius.outerSelf a)
                  ((∑ i : Fin r, c i ^ 2) • Matrix.SymmFrobenius.outerSelf v) :=
                (inner_smul_right _ _ _).symm
            _ = inner ℝ (Matrix.SymmFrobenius.outerSelf a) Y₁ := by rw [← hY₁_smul]
            _ = d := hY₁d
            _ = 1 * d := (one_mul d).symm
        exact mul_right_cancel₀ hd0 hd_eq
      rw [hY₁_smul, hsum_c, one_smul]

/-- **Generalized StQP rank-one attainment**: when `a ∈ interior (ProperCone.innerDual K)`,
`0 ≤ d`, and `d = 0 ∨ (K : Set _) ≠ {0}`, every symmetric objective `Q` attains its minimum over
the trace slice `{X ∈ setCompletelyPositive K | inner ℝ (outerSelf a) X = d}` at a rank-one
matrix `outerSelf v` (`v ∈ K`). -/
theorem exists_isMinOn_outerSelf_setCompletelyPositive_slice {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V)))
    {d : ℝ} (hd : 0 ≤ d) (hne : d = 0 ∨ (K : Set (EuclideanSpace ℝ V)) ≠ {0})
    (Q : Matrix.SymmFrobenius V) :
    ∃ v ∈ K, inner ℝ (Matrix.SymmFrobenius.outerSelf a)
        (Matrix.SymmFrobenius.outerSelf v) = d ∧
      IsMinOn (fun X : Matrix.SymmFrobenius V ↦ inner ℝ Q X)
        {X : Matrix.SymmFrobenius V |
          X ∈ setCompletelyPositive K ∧
            inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = d}
        (Matrix.SymmFrobenius.outerSelf v) := by
  obtain ⟨X_star, ⟨hXK, hXd⟩, hmin⟩ := (isCompact_setCompletelyPositive_slice ha d).exists_isMinOn
    (nonempty_setCompletelyPositive_slice ha hd hne)
    ((continuous_inner (𝕜 := ℝ)).comp (continuous_const.prodMk continuous_id)).continuousOn
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hX0 : X_star = 0 :=
      eq_zero_of_mem_setCompletelyPositive_of_inner_outerSelf_eq_zero ha hXK hXd
    refine ⟨0, K.zero_mem, by simp, fun X hX ↦ ?_⟩
    rw [Matrix.SymmFrobenius.outerSelf_zero, ← hX0]
    exact hmin hX
  · obtain ⟨r, v, hvK, hv_sum⟩ := mem_setCompletelyPositive_iff_exists_fin_sum.mp hXK
    let I : Finset (Fin r) := Finset.univ.filter fun i ↦ v i ≠ 0
    have hI_sub : ∀ (f : Fin r → ℝ), (∀ i, v i = 0 → f i = 0) →
        ∑ i : Fin r, f i = ∑ i ∈ I, f i := fun f hf0 ↦
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
        hf0 i (by by_contra hne0; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩))).symm
    have hI_nonempty : I.Nonempty := by
      by_contra! hI_empty
      have hX0 : X_star = 0 := by
        rw [hv_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : v i = 0 := by
          by_contra hne0
          have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩
          rw [hI_empty] at hmem; exact Finset.notMem_empty i hmem
        rw [hi, Matrix.SymmFrobenius.outerSelf_zero]
      rw [hX0, inner_zero_right] at hXd
      exact hd_pos.ne' hXd.symm
    obtain ⟨δ, hδ, hbound⟩ := exists_pos_mul_norm_le_inner_of_mem_interior_innerDual ha
    let di : Fin r → ℝ := fun i ↦
      inner ℝ (Matrix.SymmFrobenius.outerSelf a) (Matrix.SymmFrobenius.outerSelf (v i))
    have hdi_pos : ∀ i ∈ I, 0 < di i := fun i hi ↦ by
      have hav : 0 < inner ℝ a (v i) :=
        lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.mpr (Finset.mem_filter.mp hi).2))
          (hbound (v i) (hvK i))
      dsimp [di]; rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf]; exact sq_pos_of_pos hav
    let u : Fin r → EuclideanSpace ℝ V := fun i ↦ Real.sqrt (d / di i) • v i
    obtain ⟨i₀, hi₀, hi₀_min⟩ :=
      Finset.exists_min_image I (fun i ↦ inner ℝ Q (Matrix.SymmFrobenius.outerSelf (u i)))
        hI_nonempty
    have hu_mem : ∀ i ∈ I, u i ∈ K ∧
        inner ℝ (Matrix.SymmFrobenius.outerSelf a) (Matrix.SymmFrobenius.outerSelf (u i)) = d :=
      fun i hi ↦ ⟨K.smul_mem (hvK i) (Real.sqrt_nonneg _), by
        have hsq : Real.sqrt (d / di i) ^ 2 = d / di i :=
          Real.sq_sqrt (div_nonneg hd_pos.le (hdi_pos i hi).le)
        dsimp [u]
        rw [Matrix.SymmFrobenius.outerSelf_smul, hsq, inner_smul_right]
        exact div_mul_cancel₀ d (hdi_pos i hi).ne'⟩
    refine ⟨u i₀, (hu_mem i₀ hi₀).1, (hu_mem i₀ hi₀).2, fun X hX ↦ ?_⟩
    have hsum_di : ∑ i ∈ I, di i = d := by
      rw [← hI_sub di fun i hvi0 ↦ by simp [di, hvi0], ← inner_sum, ← hv_sum, hXd]
    have hle_mul :
        d * inner ℝ Q (Matrix.SymmFrobenius.outerSelf (u i₀)) ≤ d * inner ℝ Q X_star := by
      calc d * inner ℝ Q (Matrix.SymmFrobenius.outerSelf (u i₀))
        _ = (∑ i ∈ I, di i) * inner ℝ Q (Matrix.SymmFrobenius.outerSelf (u i₀)) := by rw [hsum_di]
        _ = ∑ i ∈ I, di i * inner ℝ Q (Matrix.SymmFrobenius.outerSelf (u i₀)) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ I, di i * inner ℝ Q (Matrix.SymmFrobenius.outerSelf (u i)) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hi₀_min i hi) (hdi_pos i hi).le
        _ = d * ∑ i ∈ I, inner ℝ Q (Matrix.SymmFrobenius.outerSelf (v i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hdi := hdi_pos i hi
            have hsq : Real.sqrt (d / di i) ^ 2 = d / di i :=
              Real.sq_sqrt (div_nonneg hd_pos.le hdi.le)
            dsimp [u]
            rw [Matrix.SymmFrobenius.outerSelf_smul, hsq, inner_smul_right]
            field_simp
        _ = d * ∑ i : Fin r, inner ℝ Q (Matrix.SymmFrobenius.outerSelf (v i)) := by
            rw [← hI_sub (fun i ↦ inner ℝ Q (Matrix.SymmFrobenius.outerSelf (v i)))
              fun i hvi0 ↦ by simp [hvi0]]
        _ = d * inner ℝ Q X_star := by rw [← inner_sum, ← hv_sum]
    exact (le_of_mul_le_mul_left hle_mul hd_pos).trans (hmin hX)

/-- **Generalized StQP optimal-value equivalence**: under `a ∈ interior (ProperCone.innerDual K)`,
`0 ≤ d`, and `d = 0 ∨ (K : Set _) ≠ {0}`, the infimum of `inner ℝ Q X` over the trace slice
`{X ∈ setCompletelyPositive K | inner ℝ (outerSelf a) X = d}` equals the infimum of the
quadratic form `v ⬝ᵥ (Q *ᵥ v)` over `{v ∈ K | (inner ℝ a v) ^ 2 = d}`. -/
theorem sInf_inner_setCompletelyPositive_slice_eq {V : Type*} [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {a : EuclideanSpace ℝ V}
    (ha : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ V)) :
      Set (EuclideanSpace ℝ V)))
    {d : ℝ} (hd : 0 ≤ d) (hne : d = 0 ∨ (K : Set (EuclideanSpace ℝ V)) ≠ {0})
    (Q : Matrix.SymmFrobenius V) :
    sInf ((fun X : Matrix.SymmFrobenius V ↦ inner ℝ Q X) ''
      {X : Matrix.SymmFrobenius V |
        X ∈ setCompletelyPositive K ∧
          inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = d}) =
      sInf ((fun v : EuclideanSpace ℝ V ↦ v.ofLp ⬝ᵥ (Q.toMatrix *ᵥ v.ofLp)) ''
        {v : EuclideanSpace ℝ V | v ∈ K ∧ inner ℝ a v ^ 2 = d}) := by
  obtain ⟨v_star, hv_star, hvd_star, hmin⟩ :=
    exists_isMinOn_outerSelf_setCompletelyPositive_slice ha hd hne Q
  have hS_eq :
      sInf ((fun X : Matrix.SymmFrobenius V ↦ inner ℝ Q X) ''
        {X : Matrix.SymmFrobenius V |
          X ∈ setCompletelyPositive K ∧
            inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = d}) =
        inner ℝ Q (Matrix.SymmFrobenius.outerSelf v_star) := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨inner ℝ Q (Matrix.SymmFrobenius.outerSelf v_star),
        by rintro _ ⟨X, hX, rfl⟩; exact hmin hX⟩
        ⟨Matrix.SymmFrobenius.outerSelf v_star,
          ⟨outerSelf_mem_setCompletelyPositive hv_star, hvd_star⟩, rfl⟩
    · exact le_csInf ⟨inner ℝ Q (Matrix.SymmFrobenius.outerSelf v_star),
        ⟨Matrix.SymmFrobenius.outerSelf v_star,
          ⟨outerSelf_mem_setCompletelyPositive hv_star, hvd_star⟩, rfl⟩⟩
        (by rintro _ ⟨X, hX, rfl⟩; exact hmin hX)
  have hv_star_in : v_star ∈ {v : EuclideanSpace ℝ V | v ∈ K ∧ inner ℝ a v ^ 2 = d} :=
    ⟨hv_star, by rwa [← Matrix.SymmFrobenius.inner_outerSelf_outerSelf]⟩
  have hF_eq :
      sInf ((fun v : EuclideanSpace ℝ V ↦ v.ofLp ⬝ᵥ (Q.toMatrix *ᵥ v.ofLp)) ''
        {v : EuclideanSpace ℝ V | v ∈ K ∧ inner ℝ a v ^ 2 = d}) =
        v_star.ofLp ⬝ᵥ (Q.toMatrix *ᵥ v_star.ofLp) := by
    have hle : ∀ v ∈ {v : EuclideanSpace ℝ V | v ∈ K ∧ inner ℝ a v ^ 2 = d},
        v_star.ofLp ⬝ᵥ (Q.toMatrix *ᵥ v_star.ofLp) ≤ v.ofLp ⬝ᵥ (Q.toMatrix *ᵥ v.ofLp) := by
      rintro v ⟨hvK, hvd⟩
      rw [← Matrix.SymmFrobenius.inner_outerSelf_right Q v_star,
        ← Matrix.SymmFrobenius.inner_outerSelf_right Q v]
      exact hmin ⟨outerSelf_mem_setCompletelyPositive hvK,
        by rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf]; exact hvd⟩
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨v_star.ofLp ⬝ᵥ (Q.toMatrix *ᵥ v_star.ofLp),
        by rintro _ ⟨v, hv, rfl⟩; exact hle v hv⟩ ⟨v_star, hv_star_in, rfl⟩
    · exact le_csInf ⟨v_star.ofLp ⬝ᵥ (Q.toMatrix *ᵥ v_star.ofLp),
        ⟨v_star, hv_star_in, rfl⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hle v hv)
  rw [hS_eq, hF_eq, Matrix.SymmFrobenius.inner_outerSelf_right]

end TraceSliceAndExtremePoints

/-! ### Concrete `Fin 2` and block product witnesses -/

section FinTwoWitnesses

/-- Positive-definite membership witness in `setCompletelyPositive (nonnegOrthant (Fin 2))`. -/
theorem exists_posDef_mem_setCompletelyPositive_nonnegOrthant_fin_two :
    ∃ X : Matrix.SymmFrobenius (Fin 2),
      X ∈ setCompletelyPositive (nonnegOrthant (Fin 2)) ∧ X.toMatrix.PosDef ∧ X ≠ 0 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let X : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.outerSelf v₀ + Matrix.SymmFrobenius.outerSelf v₁
  have hv₀ : v₀ ∈ nonnegOrthant (Fin 2) := by
    rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num [v₀]
  have hv₁ : v₁ ∈ nonnegOrthant (Fin 2) := by
    rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num [v₁]
  refine ⟨X, (setCompletelyPositive (nonnegOrthant (Fin 2))).add_mem
    (outerSelf_mem_setCompletelyPositive hv₀) (outerSelf_mem_setCompletelyPositive hv₁), ?_, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos X.isHermitian_toMatrix fun x hx ↦ ?_
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0; apply hx; ext i; fin_cases i <;> simp [h0]
    have hval : star x ⬝ᵥ X.toMatrix.mulVec x = (x 0 + x 1) ^ 2 + x 0 ^ 2 := by
      simp only [X, map_add, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, star_trivial,
        dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply, v₀, v₁]
      norm_num; ring
    rw [hval]
    rcases hx01 with h0 | h1
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h0)
    · by_cases hsum : x 0 + x 1 = 0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero fun h0 ↦ h1 (by linarith))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hsum) (sq_nonneg _)
  · intro h0
    have h11 : X.toMatrix 1 1 = 0 := by rw [h0, map_zero]; rfl
    have h1 : X.toMatrix 1 1 = 1 := by
      simp [X, v₀, v₁, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    linarith

/-- Non-membership witness separating `setCompletelyPositive (nonnegOrthant (Fin 2))` from
`psdCone (Fin 2)`. -/
theorem exists_mem_psdCone_not_mem_setCompletelyPositive_nonnegOrthant_fin_two :
    ∃ X : Matrix.SymmFrobenius (Fin 2),
      X ∈ psdCone (Fin 2) ∧ X ≠ 0 ∧ X ∉ setCompletelyPositive (nonnegOrthant (Fin 2)) := by
  let w : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  let X : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.outerSelf w
  refine ⟨X, outerSelf_mem_psdCone w, ?_, ?_⟩
  · intro h0
    have h00 : X.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
    have h1 : X.toMatrix 0 0 = 1 := by simp [X, w, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    linarith
  · intro hcp
    have h01 := nonneg_of_mem_setCompletelyPositive_nonnegOrthant hcp 0 1
    have hneg : X.toMatrix 0 1 = -1 := by simp [X, w, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    linarith

/-- Trace-slice extreme-point and non-extreme-point witness on `nonnegOrthant (Fin 2)`. -/
theorem exists_extremePoint_and_nonExtremePoint_setCompletelyPositive_slice_fin_two :
    let K := nonnegOrthant (Fin 2)
    let a : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let S : Set (Matrix.SymmFrobenius (Fin 2)) :=
      {X | X ∈ setCompletelyPositive K ∧ inner ℝ (Matrix.SymmFrobenius.outerSelf a) X = 1}
    a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ∧
      Matrix.SymmFrobenius.outerSelf !₂[1 / 2, 1 / 2] ∈ Set.extremePoints ℝ S ∧
      ((1 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf !₂[1, 0] +
        (1 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf !₂[0, 1]) ∈ S ∧
      ((1 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf !₂[1, 0] +
        (1 / 2 : ℝ) • Matrix.SymmFrobenius.outerSelf !₂[0, 1]) ∉ Set.extremePoints ℝ S := by
  intro K a S
  have ha_int : a ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, mem_interior_nonnegOrthant_iff,
      Fin.forall_fin_two]
    norm_num [a]
  have hv_mem : (!₂[1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ K := by
    rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num
  have hv_d : inner ℝ (Matrix.SymmFrobenius.outerSelf a)
      (Matrix.SymmFrobenius.outerSelf (!₂[1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hextr : Matrix.SymmFrobenius.outerSelf !₂[1 / 2, 1 / 2] ∈ Set.extremePoints ℝ S :=
    (mem_extremePoints_setCompletelyPositive_slice_iff ha_int 1 _).mpr
      ⟨!₂[1 / 2, 1 / 2], hv_mem, rfl, hv_d⟩
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.outerSelf !₂[1, 0]
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.outerSelf !₂[0, 1]
  have hE₀K : E₀ ∈ setCompletelyPositive K := outerSelf_mem_setCompletelyPositive (by
    rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num)
  have hE₁K : E₁ ∈ setCompletelyPositive K := outerSelf_mem_setCompletelyPositive (by
    rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num)
  have hE₀d : inner ℝ (Matrix.SymmFrobenius.outerSelf a) E₀ = 1 := by
    dsimp [E₀]; rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hE₁d : inner ℝ (Matrix.SymmFrobenius.outerSelf a) E₁ = 1 := by
    dsimp [E₁]; rw [Matrix.SymmFrobenius.inner_outerSelf_outerSelf, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hmidS : (1 / 2 : ℝ) • E₀ + (1 / 2 : ℝ) • E₁ ∈ S := by
    refine ⟨(setCompletelyPositive K).convex hE₀K hE₁K (by norm_num) (by norm_num) (by norm_num),
      ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right, hE₀d, hE₁d]; norm_num
  have hnot_extr : (1 / 2 : ℝ) • E₀ + (1 / 2 : ℝ) • E₁ ∉ Set.extremePoints ℝ S := by
    rw [mem_extremePoints_setCompletelyPositive_slice_iff ha_int 1]
    rintro ⟨v, -, hv_eq, -⟩
    have h00 : ((1 / 2 : ℝ) • E₀ + (1 / 2 : ℝ) • E₁).toMatrix 0 0 = 1 / 2 := by
      simp [E₀, E₁, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    have h11 : ((1 / 2 : ℝ) • E₀ + (1 / 2 : ℝ) • E₁).toMatrix 1 1 = 1 / 2 := by
      simp [E₀, E₁, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    have h01 : ((1 / 2 : ℝ) • E₀ + (1 / 2 : ℝ) • E₁).toMatrix 0 1 = 0 := by
      simp [E₀, E₁, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    rw [← hv_eq] at h00 h11 h01
    simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply] at h00 h11 h01
    have hprod : (v.ofLp 0 * v.ofLp 1) ^ 2 = (v.ofLp 0 * v.ofLp 0) * (v.ofLp 1 * v.ofLp 1) := by
      ring
    rw [h01, h00, h11] at hprod; norm_num at hprod
  exact ⟨ha_int, hextr, hmidS, hnot_extr⟩

/-- Block product witness on `Fin 1 ⊕ Fin 1` with both zero and nonzero off-diagonal blocks. -/
theorem exists_fromBlocks_mem_setCompletelyPositive_prodSum_fin_one :
    let K₁ := nonnegOrthant (Fin 1)
    let X : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.outerSelf !₂[1]
    let Y : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.outerSelf !₂[2]
    let Z : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    Matrix.SymmFrobenius.fromBlocks X 0 Y ∈ setCompletelyPositive (prodSum K₁ K₁) ∧
      Matrix.SymmFrobenius.fromBlocks X Z Y ∈ setCompletelyPositive (prodSum K₁ K₁) ∧
      Z ≠ 0 := by
  intro K₁ X Y Z
  have hX : X ∈ setCompletelyPositive K₁ := outerSelf_mem_setCompletelyPositive (by
    rw [mem_nonnegOrthant_iff]; intro i; fin_cases i; norm_num)
  have hY : Y ∈ setCompletelyPositive K₁ := outerSelf_mem_setCompletelyPositive (by
    rw [mem_nonnegOrthant_iff]; intro i; fin_cases i; norm_num)
  let v₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![1] ![1])
  let v₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![0] ![Real.sqrt 3])
  have hv₁ : v₁ ∈ prodSum K₁ K₁ := by
    rw [mem_prodSum_iff, mem_nonnegOrthant_iff, mem_nonnegOrthant_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [v₁], fun j ↦ by fin_cases j; simp [v₁]⟩
  have hv₂ : v₂ ∈ prodSum K₁ K₁ := by
    rw [mem_prodSum_iff, mem_nonnegOrthant_iff, mem_nonnegOrthant_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [v₂],
      fun j ↦ by fin_cases j; simp [v₂, Real.sqrt_nonneg]⟩
  have hblock_eq : Matrix.SymmFrobenius.fromBlocks X Z Y =
      Matrix.SymmFrobenius.outerSelf v₁ + Matrix.SymmFrobenius.outerSelf v₂ := by
    apply Matrix.SymmFrobenius.fromBlocks_ext
    · intro i j; rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
      simp [X, v₁, v₂, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    · intro i j; rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
      simp [Z, v₁, v₂, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    · intro i j; rcases Subsingleton.elim i 0 with rfl; rcases Subsingleton.elim j 0 with rfl
      simp [Y, v₁, v₂, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]; norm_num
  refine ⟨fromBlocks_zero_mem_setCompletelyPositive_prodLp hX hY, ?_, ?_⟩
  · rw [hblock_eq]
    exact (setCompletelyPositive (prodSum K₁ K₁)).add_mem
      (outerSelf_mem_setCompletelyPositive hv₁) (outerSelf_mem_setCompletelyPositive hv₂)
  · intro hZ; have h00 : Z 0 0 = 0 := by rw [hZ]; rfl
    exact one_ne_zero (show (1 : ℝ) = 0 from h00)

end FinTwoWitnesses

end PaperLib.ProperCone
