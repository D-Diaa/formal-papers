module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.StarSubalgebra
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Matrix Elements, Bounded-Geometry Schur Estimates, and the Uniform Roe Algebra

Operator-matrix calculus on $\ell^2$-spaces over arbitrary index types, diagonal multipliers and
coordinate projections, rectangular kernel propagation and the bounded-geometry Schur operator-norm
estimate, and the uniform Roe $C^*$-algebra $C_u^*(X)$ of a pseudometric space $X$.

## Main declarations

- `lp.ell2Basis`, `lp.matrixElem`, `lp.ext_matrixElem`, `lp.matrixElem_adjoint`,
  `lp.matrixElem_comp`, `lp.matrixElem_rankOne`: coordinate basis and matrix calculus on $\ell^2$.
- `lp.star_diagonalCLM`, `lp.diagonalStarAlgHom`, `BoundedContinuousFunction.toEll2Diagonal`,
  `lp.diagSeq`, `lp.diagPart`, `lp.offDiagPart`, `lp.subsetProj`,
  `lp.matrixElem_mul_diagonalCLM_sub`: diagonal $*$-embeddings, extraction, projections, and
  commutator formulas.
- `ContinuousLinearMap.HasKernelPropagationLE`, `ContinuousLinearMap.HasFiniteKernelPropagation`,
  `lp.mkKernelCLM`, `lp.norm_le_of_ncard_matrixElem_le`: kernel propagation and Schur norm bound.
- `Metric.HasPropagationLE`, `Metric.HasFinitePropagation`,
  `Metric.finitePropagationStarSubalgebra`, `Metric.uniformRoeAlgebra`,
  `Metric.isClosed_uniformRoeAlgebra`, `Metric.coe_compactTwoSidedIdeal_subset_uniformRoeAlgebra`,
  `lp.intShiftCLM`, `Metric.hasPropagationLE_one_intShiftCLM`,
  `Metric.intShiftCLM_mem_uniformRoeAlgebra`, `Metric.intReflectCLM_notMem_uniformRoeAlgebra`:
  $C_u^*(X)$, compact ideal inclusion, and $\mathbb{Z}$ separation witnesses.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal lp

/-! ### Section 1: Orthonormal Coordinate Basis and Matrix Elements on $\ell^2$ -/

namespace lp
section Ell2Basis
variable {X : Type*}

/-- Standard unit coordinate vector $\delta_x \in \ell^2(X, \mathbb{C})$ supported at $x \in X$
with value $1$, defined classically without a `[DecidableEq X]` binder. -/
noncomputable def ell2Basis (X : Type*) (x : X) : ℓ^2(X, ℂ) := by
  classical exact lp.single 2 x (1 : ℂ)

@[simp, grind =] theorem ell2Basis_apply_self (x : X) : ell2Basis X x x = 1 := by
  classical simp [ell2Basis]

@[simp] theorem ell2Basis_apply_of_ne {x y : X} (h : y ≠ x) : ell2Basis X x y = 0 := by
  classical simp [ell2Basis, Pi.single_eq_of_ne h]

/-- Every standard coordinate vector $\delta_x \in \ell^2(X, \mathbb{C})$ has unit norm. -/
@[simp, grind =] theorem norm_ell2Basis (x : X) : ‖ell2Basis X x‖ = 1 := by
  classical rw [ell2Basis, lp.norm_single (p := (2 : ℝ≥0∞)) (by norm_num), norm_one]

/-- Pairing $\delta_x$ on the left in $\ell^2(X, \mathbb{C})$ extracts the $x$-th coordinate. -/
@[simp, grind =] theorem inner_ell2Basis_left (x : X) (f : ℓ^2(X, ℂ)) :
    ⟪ell2Basis X x, f⟫_ℂ = f x := by classical simp [ell2Basis, lp.inner_single_left]

@[simp, grind =] theorem inner_ell2Basis_right (f : ℓ^2(X, ℂ)) (x : X) :
    ⟪f, ell2Basis X x⟫_ℂ = star (f x) := by
  rw [← inner_conj_symm, inner_ell2Basis_left, starRingEnd_apply]

/-- Self-inner product of $\delta_x \in \ell^2(X, \mathbb{C})$ equals $1$. -/
@[grind =] theorem inner_ell2Basis_self (x : X) : ⟪ell2Basis X x, ell2Basis X x⟫_ℂ = 1 := by
  rw [inner_ell2Basis_left, ell2Basis_apply_self]

/-- Distinct standard coordinate vectors in $\ell^2(X, \mathbb{C})$ are orthogonal. -/
theorem inner_ell2Basis_eq_zero_of_ne {x y : X} (h : x ≠ y) :
    ⟪ell2Basis X x, ell2Basis X y⟫_ℂ = 0 := by rw [inner_ell2Basis_left, ell2Basis_apply_of_ne h]
end Ell2Basis

section MatrixElem
variable {X Y Z : Type*}

/-- The $(x, y)$ matrix element $\langle \delta_x, a \delta_y \rangle_{\mathbb{C}}$ of a bounded
linear operator $a : \ell^2(Y, \mathbb{C}) \to \ell^2(X, \mathbb{C})$. -/
noncomputable def matrixElem (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (x : X) (y : Y) : ℂ :=
  ⟪ell2Basis X x, a (ell2Basis Y y)⟫_ℂ

section MatrixElemBasic
variable (a b : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (x : X) (y : Y)

theorem matrixElem_def : matrixElem a x y = ⟪ell2Basis X x, a (ell2Basis Y y)⟫_ℂ := (rfl)

@[grind =] theorem matrixElem_apply : matrixElem a x y = a (ell2Basis Y y) x := by
  rw [matrixElem_def, inner_ell2Basis_left]

@[simp, grind =] theorem matrixElem_zero :
    matrixElem (0 : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) x y = 0 := by simp [matrixElem_def]

@[simp, grind =] theorem matrixElem_add :
    matrixElem (a + b) x y = matrixElem a x y + matrixElem b x y := by simp [matrixElem_def]

@[simp, grind =] theorem matrixElem_sub :
    matrixElem (a - b) x y = matrixElem a x y - matrixElem b x y := by simp [matrixElem_def]

@[simp, grind =] theorem matrixElem_neg : matrixElem (-a) x y = -matrixElem a x y := by
  simp [matrixElem_def]

@[simp, grind =] theorem matrixElem_smul (c : ℂ) :
    matrixElem (c • a) x y = c * matrixElem a x y := by simp [matrixElem_def]

/-- Every matrix entry of a bounded $\ell^2$-operator has norm at most the operator norm. -/
theorem norm_matrixElem_le : ‖matrixElem a x y‖ ≤ ‖a‖ := by
  calc
    ‖matrixElem a x y‖ ≤ ‖ell2Basis X x‖ * ‖a (ell2Basis Y y)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖a‖ * ‖ell2Basis Y y‖) := by rw [norm_ell2Basis]; gcongr; exact a.le_opNorm _
    _ = ‖a‖ := by rw [norm_ell2Basis, mul_one, one_mul]

/-- Matrix elements of the Hilbert-space adjoint are conjugate-transposed. -/
@[simp, grind =] theorem matrixElem_adjoint :
    matrixElem (ContinuousLinearMap.adjoint a) y x = star (matrixElem a x y) := by
  rw [matrixElem_def, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    starRingEnd_apply, matrixElem_def]
end MatrixElemBasic

theorem matrixElem_id (x y : X) :
    matrixElem (ContinuousLinearMap.id ℂ ℓ^2(X, ℂ)) x y = ell2Basis X y x := by
  rw [matrixElem_apply, ContinuousLinearMap.id_apply]

theorem matrixElem_one (x y : X) :
    matrixElem (1 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) x y = ell2Basis X y x := matrixElem_id x y

@[simp] theorem matrixElem_id_self (x : X) :
    matrixElem (ContinuousLinearMap.id ℂ ℓ^2(X, ℂ)) x x = 1 := by
  rw [matrixElem_id, ell2Basis_apply_self]

@[simp] theorem matrixElem_id_of_ne {x y : X} (h : x ≠ y) :
    matrixElem (ContinuousLinearMap.id ℂ ℓ^2(X, ℂ)) x y = 0 := by
  rw [matrixElem_id, ell2Basis_apply_of_ne h]

@[simp] theorem matrixElem_one_self (x : X) :
    matrixElem (1 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) x x = 1 := matrixElem_id_self x

@[simp] theorem matrixElem_one_of_ne {x y : X} (h : x ≠ y) :
    matrixElem (1 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) x y = 0 := matrixElem_id_of_ne h

/-- Bounded linear operators $\ell^2(Y, \mathbb{C}) \to \ell^2(X, \mathbb{C})$ are uniquely
determined by their matrix elements. -/
theorem ext_matrixElem {a b : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (h : ∀ x y, matrixElem a x y = matrixElem b x y) : a = b := by
  classical
  have hbasis (y : Y) : a (ell2Basis Y y) = b (ell2Basis Y y) := by
    ext x; simpa only [matrixElem_apply] using h x y
  have hsingle (y : Y) (c : ℂ) : a (lp.single 2 y c) = b (lp.single 2 y c) := by
    have hsc : lp.single (E := fun _ : Y ↦ ℂ) 2 y c = c • ell2Basis Y y := by
      ext z; by_cases hz : z = y
      · subst hz; simp [ell2Basis_apply_self]
      · simp [lp.single_apply, Pi.single_eq_of_ne hz, ell2Basis_apply_of_ne hz]
    rw [hsc, map_smul, map_smul, hbasis]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hsum : HasSum (fun y ↦ lp.single 2 y (f y)) f := lp.hasSum_single (by norm_num) f
  have ha : HasSum (fun y ↦ a (lp.single 2 y (f y))) (a f) := hsum.map a a.continuous
  simp_rw [hsingle] at ha; exact ha.unique (hsum.map b b.continuous)

/-- Matrix elements of `star a` on $\ell^2(X, \mathbb{C})$ are conjugate-transposed. -/
@[simp, grind =] theorem matrixElem_star (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (x y : X) :
    matrixElem (star a) x y = star (matrixElem a y x) := by
  rw [ContinuousLinearMap.star_eq_adjoint, matrixElem_adjoint]

private lemma hasSum_matrixElem_mul (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ))
    (b : ℓ^2(Z, ℂ) →L[ℂ] ℓ^2(Y, ℂ)) (x : X) (z : Z) :
    HasSum (fun y : Y ↦ matrixElem a x y * matrixElem b y z) (matrixElem (a.comp b) x z) := by
  let u : ℓ^2(Y, ℂ) := ContinuousLinearMap.adjoint a (ell2Basis X x)
  let v : ℓ^2(Y, ℂ) := b (ell2Basis Z z)
  have hterm (y : Y) : ⟪u y, v y⟫_ℂ = matrixElem a x y * matrixElem b y z := by
    have hu : u y = star (matrixElem a x y) := by
      rw [← matrixElem_adjoint]; exact (matrixElem_apply _ y x).symm
    rw [hu, (matrixElem_apply b y z).symm, RCLike.inner_apply, starRingEnd_apply, star_star,
      mul_comm]
  have hlhs : ⟪u, v⟫_ℂ = matrixElem (a.comp b) x z := by
    dsimp only [u, v]
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, matrixElem_def]
  rw [← hlhs, show ⟪u, v⟫_ℂ = ∑' y : Y, ⟪u y, v y⟫_ℂ from rfl]
  simpa only [hterm] using (lp.summable_inner (𝕜 := ℂ) u v).hasSum

/-- Summability of $\sum_{y \in Y} a_{x,y} b_{y,z}$ for bounded operators on $\ell^2$-spaces. -/
theorem summable_matrixElem_mul (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (b : ℓ^2(Z, ℂ) →L[ℂ] ℓ^2(Y, ℂ))
    (x : X) (z : Z) : Summable (fun y : Y ↦ matrixElem a x y * matrixElem b y z) :=
  (hasSum_matrixElem_mul a b x z).summable

/-- Matrix multiplication formula for composition of bounded operators between $\ell^2$-spaces. -/
theorem matrixElem_comp (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (b : ℓ^2(Z, ℂ) →L[ℂ] ℓ^2(Y, ℂ))
    (x : X) (z : Z) : matrixElem (a.comp b) x z = ∑' y : Y, matrixElem a x y * matrixElem b y z :=
  (hasSum_matrixElem_mul a b x z).tsum_eq.symm

/-- Matrix multiplication formula for multiplication in $\mathcal{B}(\ell^2(X, \mathbb{C}))$. -/
theorem matrixElem_mul (a b : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (x z : X) :
    matrixElem (a * b) x z = ∑' y : X, matrixElem a x y * matrixElem b y z :=
  matrixElem_comp a b x z

/-- Matrix elements of `InnerProductSpace.rankOne ℂ u v` equal $u(x) \overline{v(y)}$. -/
@[simp, grind =] theorem matrixElem_rankOne (u : ℓ^2(X, ℂ)) (v : ℓ^2(Y, ℂ)) (x : X) (y : Y) :
    matrixElem (InnerProductSpace.rankOne ℂ u v) x y = u x * star (v y) := by
  rw [matrixElem_def, InnerProductSpace.inner_right_rankOne_apply, inner_ell2Basis_left,
    inner_ell2Basis_right]
end MatrixElem

/-! ### Section 2: Diagonal Multipliers, Diagonal Extraction, Projections, and Commutators -/

section Diagonal
variable {X Y : Type*}

private lemma diagonalCLM_ell2Basis (d : ℓ^∞(X, ℂ)) (x : X) :
    diagonalCLM (p := 2) d (ell2Basis X x) = d x • ell2Basis X x := by
  ext y; by_cases hy : y = x
  · subst hy; simp [ell2Basis_apply_self]
  · simp [ell2Basis_apply_of_ne hy]

@[simp, grind =] theorem matrixElem_diagonalCLM_self (d : ℓ^∞(X, ℂ)) (x : X) :
    matrixElem (diagonalCLM (p := 2) d) x x = d x := by
  rw [matrixElem_apply, diagonalCLM_apply, ell2Basis_apply_self, mul_one]

@[simp] theorem matrixElem_diagonalCLM_of_ne (d : ℓ^∞(X, ℂ)) {x y : X} (h : x ≠ y) :
    matrixElem (diagonalCLM (p := 2) d) x y = 0 := by
  rw [matrixElem_apply, diagonalCLM_apply, ell2Basis_apply_of_ne h, mul_zero]

@[simp, grind =] theorem matrixElem_diagonalCLM_comp (d : ℓ^∞(X, ℂ))
    (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (x : X) (y : Y) :
    matrixElem ((diagonalCLM (p := 2) d).comp a) x y = d x * matrixElem a x y := by
  rw [matrixElem_apply, ContinuousLinearMap.comp_apply, diagonalCLM_apply, matrixElem_apply]

@[simp, grind =] theorem matrixElem_comp_diagonalCLM (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ))
    (d : ℓ^∞(Y, ℂ)) (x : X) (y : Y) :
    matrixElem (a.comp (diagonalCLM (p := 2) d)) x y = matrixElem a x y * d y := by
  rw [matrixElem_apply, ContinuousLinearMap.comp_apply, diagonalCLM_ell2Basis, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, matrixElem_apply, mul_comm]

@[simp, grind =] theorem matrixElem_diagonalCLM_mul (d : ℓ^∞(X, ℂ))
    (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (x y : X) :
    matrixElem (diagonalCLM (p := 2) d * a) x y = d x * matrixElem a x y :=
  matrixElem_diagonalCLM_comp d a x y

@[simp, grind =] theorem matrixElem_mul_diagonalCLM (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ))
    (d : ℓ^∞(X, ℂ)) (x y : X) :
    matrixElem (a * diagonalCLM (p := 2) d) x y = matrixElem a x y * d y :=
  matrixElem_comp_diagonalCLM a d x y

/-- The Hilbert-space adjoint of a diagonal multiplier on $\ell^2(X, \mathbb{C})$ is the diagonal
multiplier of the conjugated sequence. -/
@[simp, grind =] theorem star_diagonalCLM (d : ℓ^∞(X, ℂ)) :
    star (diagonalCLM (p := 2) d) = diagonalCLM (p := 2) (star d) := by
  refine ext_matrixElem fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    rw [matrixElem_star, matrixElem_diagonalCLM_self, matrixElem_diagonalCLM_self, lp.star_apply]
  · rw [matrixElem_star, matrixElem_diagonalCLM_of_ne d (Ne.symm hxy), star_zero,
      matrixElem_diagonalCLM_of_ne (star d) hxy]

variable (X) in
/-- Isometric unital $*$-algebra embedding $\ell^\infty(X, \mathbb{C}) \hookrightarrow
\mathcal{B}(\ell^2(X, \mathbb{C}))$ acting by coordinatewise multiplication. -/
noncomputable def diagonalStarAlgHom : ℓ^∞(X, ℂ) →⋆ₐ[ℂ] (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) where
  toFun := diagonalCLM (p := 2)
  map_one' := diagonalCLM_one; map_mul' := diagonalCLM_mul
  map_zero' := diagonalCLM_zero; map_add' := diagonalCLM_add
  commutes' c := by ext f x; simp [Algebra.algebraMap_eq_smul_one]
  map_star' d := (star_diagonalCLM d).symm

theorem diagonalStarAlgHom_eq_diagonalCLM (d : ℓ^∞(X, ℂ)) :
    diagonalStarAlgHom X d = diagonalCLM (p := 2) d := (rfl)

@[simp, grind =] theorem diagonalStarAlgHom_apply (d : ℓ^∞(X, ℂ)) (f : ℓ^2(X, ℂ)) (x : X) :
    diagonalStarAlgHom X d f x = d x * f x := by
  rw [diagonalStarAlgHom_eq_diagonalCLM, diagonalCLM_apply]

/-- `lp.diagonalStarAlgHom` preserves norms identically. -/
@[simp, grind =] theorem norm_diagonalStarAlgHom (d : ℓ^∞(X, ℂ)) :
    ‖diagonalStarAlgHom X d‖ = ‖d‖ := by rw [diagonalStarAlgHom_eq_diagonalCLM, norm_diagonalCLM]

@[simp, grind =] theorem matrixElem_diagonalStarAlgHom_self (d : ℓ^∞(X, ℂ)) (x : X) :
    matrixElem (diagonalStarAlgHom X d) x x = d x := by
  rw [diagonalStarAlgHom_eq_diagonalCLM, matrixElem_diagonalCLM_self]

@[simp] theorem matrixElem_diagonalStarAlgHom_of_ne (d : ℓ^∞(X, ℂ)) {x y : X} (h : x ≠ y) :
    matrixElem (diagonalStarAlgHom X d) x y = 0 := by
  rw [diagonalStarAlgHom_eq_diagonalCLM, matrixElem_diagonalCLM_of_ne d h]

/-- Bounded diagonal sequence $x \mapsto a_{x,x}$ of $a \in \mathcal{B}(\ell^2(X, \mathbb{C}))$. -/
noncomputable def diagSeq (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) : ℓ^∞(X, ℂ) :=
  ⟨fun x ↦ matrixElem a x x,
    memℓp_infty ⟨‖a‖, by rintro _ ⟨x, rfl⟩; exact norm_matrixElem_le a x x⟩⟩

/-- Diagonal part $\mathrm{diag}(a) \in \mathcal{B}(\ell^2(X, \mathbb{C}))$ of $a$. -/
noncomputable def diagPart (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
  diagonalCLM (p := 2) (diagSeq a)

/-- Off-diagonal part $a - \mathrm{diag}(a) \in \mathcal{B}(\ell^2(X, \mathbb{C}))$ of $a$. -/
noncomputable def offDiagPart (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
  a - diagPart a
section DiagExtractAPI
variable (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (d : ℓ^∞(X, ℂ)) (f : ℓ^2(X, ℂ)) (x y : X)
theorem diagSeq_def : ⇑(diagSeq a) = fun x ↦ matrixElem a x x := (rfl)

@[simp, grind =] theorem diagSeq_apply : diagSeq a x = matrixElem a x x := (rfl)

/-- Extracting the diagonal sequence of an operator is norm-contractive. -/
theorem norm_diagSeq_le : ‖diagSeq a‖ ≤ ‖a‖ :=
  lp.norm_le_of_forall_le (norm_nonneg a) fun z ↦ norm_matrixElem_le a z z

@[simp, grind =] theorem diagSeq_diagonalCLM : diagSeq (diagonalCLM (p := 2) d) = d := by
  ext z; simp

theorem diagPart_def : diagPart a = diagonalCLM (p := 2) (diagSeq a) := (rfl)

@[simp, grind =] theorem diagPart_apply : diagPart a f x = matrixElem a x x * f x :=
  diagonalCLM_apply (diagSeq a) f x

/-- Taking the diagonal part of an operator on $\ell^2(X, \mathbb{C})$ is norm-contractive. -/
theorem norm_diagPart_le : ‖diagPart a‖ ≤ ‖a‖ := by
  rw [diagPart_def, norm_diagonalCLM]; exact norm_diagSeq_le a

@[simp, grind =] theorem matrixElem_diagPart_self :
    matrixElem (diagPart a) x x = matrixElem a x x := by
  rw [diagPart_def, matrixElem_diagonalCLM_self, diagSeq_apply]

@[simp, grind =] theorem diagPart_diagonalCLM :
    diagPart (diagonalCLM (p := 2) d) = diagonalCLM (p := 2) d := by
  rw [diagPart_def, diagSeq_diagonalCLM]

theorem offDiagPart_def : offDiagPart a = a - diagPart a := (rfl)

theorem diagPart_add_offDiagPart : diagPart a + offDiagPart a = a := add_sub_cancel _ _

@[simp, grind =] theorem matrixElem_offDiagPart_self : matrixElem (offDiagPart a) x x = 0 := by
  rw [offDiagPart_def, matrixElem_sub, matrixElem_diagPart_self, sub_self]

/-- Matrix element formula for the commutator $a M_d - M_d a$ with a diagonal multiplier. -/
theorem matrixElem_mul_diagonalCLM_sub :
    matrixElem (a * diagonalCLM (p := 2) d - diagonalCLM (p := 2) d * a) x y =
      matrixElem a x y * (d y - d x) := by
  rw [matrixElem_sub, matrixElem_mul_diagonalCLM, matrixElem_diagonalCLM_mul, mul_sub,
    mul_comm (matrixElem a x y) (d x)]

/-- Matrix element formula for the commutator $M_d a - a M_d$ with a diagonal multiplier. -/
theorem matrixElem_diagonalCLM_mul_sub :
    matrixElem (diagonalCLM (p := 2) d * a - a * diagonalCLM (p := 2) d) x y =
      (d x - d y) * matrixElem a x y := by
  rw [matrixElem_sub, matrixElem_diagonalCLM_mul, matrixElem_mul_diagonalCLM, sub_mul,
    mul_comm (d y) (matrixElem a x y)]
end DiagExtractAPI

@[simp] theorem matrixElem_diagPart_of_ne (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {x y : X} (h : x ≠ y) :
    matrixElem (diagPart a) x y = 0 := by rw [diagPart_def, matrixElem_diagonalCLM_of_ne _ h]

@[simp] theorem matrixElem_offDiagPart_of_ne (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {x y : X}
    (h : x ≠ y) : matrixElem (offDiagPart a) x y = matrixElem a x y := by
  rw [offDiagPart_def, matrixElem_sub, matrixElem_diagPart_of_ne a h, sub_zero]

private noncomputable def indicatorSeq (D : Set X) : ℓ^∞(X, ℂ) :=
  ⟨D.indicator 1, memℓp_infty ⟨1, by rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ D <;> simp [hx]⟩⟩

/-- Orthogonal coordinate projection $P_D \in \mathcal{B}(\ell^2(X, \mathbb{C}))$ onto $D$. -/
noncomputable def subsetProj (D : Set X) : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
  diagonalCLM (p := 2) (indicatorSeq D)

private lemma subsetProj_eq (D : Set X) : subsetProj D = diagonalCLM (p := 2) (indicatorSeq D) :=
  (rfl)

@[simp, grind =] theorem subsetProj_apply (D : Set X) (f : ℓ^2(X, ℂ)) (x : X) :
    subsetProj D f x = D.indicator (1 : X → ℂ) x * f x :=
  diagonalCLM_apply (indicatorSeq D) f x

/-- Every coordinate projection `lp.subsetProj D` is self-adjoint. -/
@[simp, grind =] theorem star_subsetProj (D : Set X) : star (subsetProj D) = subsetProj D := by
  rw [subsetProj_eq, star_diagonalCLM]; congr 1; ext x
  change star (D.indicator (1 : X → ℂ) x) = D.indicator (1 : X → ℂ) x
  by_cases hx : x ∈ D <;> simp [hx]

/-- Every coordinate projection `lp.subsetProj D` is idempotent. -/
@[simp, grind =] theorem subsetProj_mul_self (D : Set X) :
    subsetProj D * subsetProj D = subsetProj D := by
  ext f x; change subsetProj D (subsetProj D f) x = subsetProj D f x
  by_cases hx : x ∈ D <;> simp [hx]

/-- Every coordinate projection `lp.subsetProj D` has operator norm at most $1$. -/
theorem norm_subsetProj_le (D : Set X) : ‖subsetProj D‖ ≤ 1 := by
  rw [subsetProj_eq, norm_diagonalCLM]
  refine lp.norm_le_of_forall_le zero_le_one fun x ↦ ?_
  change ‖D.indicator (1 : X → ℂ) x‖ ≤ 1; by_cases hx : x ∈ D <;> simp [hx]

/-- Matrix element formula for a two-sided coordinate compression $P_D a P_E$. -/
@[simp, grind =] theorem matrixElem_subsetProj_mul_mul_subsetProj (D E : Set X)
    (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) (x y : X) :
    matrixElem (subsetProj D * a * subsetProj E) x y =
      D.indicator (1 : X → ℂ) x * matrixElem a x y * E.indicator (1 : X → ℂ) y := by
  rw [subsetProj_eq, subsetProj_eq, matrixElem_mul_diagonalCLM, matrixElem_diagonalCLM_mul]; rfl
end Diagonal
end lp

namespace BoundedContinuousFunction
section ToEll2Diagonal
variable {X : Type*} [TopologicalSpace X]

private noncomputable def toLpInftyAux (f : X →ᵇ ℂ) : ℓ^∞(X, ℂ) :=
  ⟨⇑f, memℓp_infty ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm x⟩⟩

variable (X) in
/-- Canonical isometric unital $*$-homomorphism $(X \to_b \mathbb{C}) \hookrightarrow
\mathcal{B}(\ell^2(X, \mathbb{C}))$ acting by pointwise multiplication. -/
noncomputable def toEll2Diagonal : (X →ᵇ ℂ) →⋆ₐ[ℂ] (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  (lp.diagonalStarAlgHom X).comp
    { toFun := toLpInftyAux, map_one' := by ext x; rfl, map_mul' := fun _ _ ↦ by ext x; rfl,
      map_zero' := by ext x; rfl, map_add' := fun _ _ ↦ by ext x; rfl,
      commutes' := fun _ ↦ by ext x; rfl, map_star' := fun _ ↦ by ext x; rfl }

private lemma toEll2Diagonal_eq (f : X →ᵇ ℂ) :
    toEll2Diagonal X f = lp.diagonalCLM (p := 2) (toLpInftyAux f) := (rfl)

@[simp, grind =] theorem toEll2Diagonal_apply (f : X →ᵇ ℂ) (g : ℓ^2(X, ℂ)) (x : X) :
    toEll2Diagonal X f g x = f x * g x := by rw [toEll2Diagonal_eq, lp.diagonalCLM_apply]; rfl

@[simp, grind =] theorem matrixElem_toEll2Diagonal_self (f : X →ᵇ ℂ) (x : X) :
    lp.matrixElem (toEll2Diagonal X f) x x = f x := by
  rw [toEll2Diagonal_eq, lp.matrixElem_diagonalCLM_self]; rfl

@[simp] theorem matrixElem_toEll2Diagonal_of_ne (f : X →ᵇ ℂ) {x y : X} (h : x ≠ y) :
    lp.matrixElem (toEll2Diagonal X f) x y = 0 := by
  rw [toEll2Diagonal_eq, lp.matrixElem_diagonalCLM_of_ne _ h]

/-- For every topological space $X$, `BoundedContinuousFunction.toEll2Diagonal X` is isometric. -/
@[simp, grind =] theorem norm_toEll2Diagonal (f : X →ᵇ ℂ) : ‖toEll2Diagonal X f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [toEll2Diagonal_eq, lp.norm_diagonalCLM]
    exact lp.norm_le_of_forall_le (norm_nonneg f) fun x ↦ f.norm_coe_le_norm x
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    exact fun x ↦ matrixElem_toEll2Diagonal_self f x ▸ lp.norm_matrixElem_le _ x x
end ToEll2Diagonal
end BoundedContinuousFunction

/-! ### Section 3: Rectangular Kernel Propagation and Bounded-Geometry Schur Estimate -/

namespace ContinuousLinearMap
section KernelPropagation
variable {X Y Z : Type*}

/-- A bounded operator $a : \ell^2(Y, \mathbb{C}) \to \ell^2(X, \mathbb{C})$ has kernel propagation
at most $r$ under $\delta : X \to Y \to \mathbb{R}$ if $a_{x,y} = 0$ whenever $\delta(x, y) > r$. -/
def HasKernelPropagationLE (δ : X → Y → ℝ) (r : ℝ) (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) : Prop :=
  ∀ x y, r < δ x y → lp.matrixElem a x y = 0

/-- A bounded operator $a : \ell^2(Y, \mathbb{C}) \to \ell^2(X, \mathbb{C})$ has *finite kernel
propagation* under $\delta : X \to Y \to \mathbb{R}$ if it has kernel propagation $\le r$ ($r \ge
0$). -/
def HasFiniteKernelPropagation (δ : X → Y → ℝ) (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ HasKernelPropagationLE δ r a

section KernelPropagationAPI
variable {δ : X → Y → ℝ} {r s : ℝ} {a b : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)}

theorem hasKernelPropagationLE_def (δ : X → Y → ℝ) (r : ℝ) (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :
    HasKernelPropagationLE δ r a = (∀ x y, r < δ x y → lp.matrixElem a x y = 0) := (rfl)

@[simp, grind =] theorem hasKernelPropagationLE_iff :
    HasKernelPropagationLE δ r a ↔ ∀ x y, r < δ x y → lp.matrixElem a x y = 0 := Iff.rfl

theorem HasKernelPropagationLE.mono (ha : HasKernelPropagationLE δ r a) (hrs : r ≤ s) :
    HasKernelPropagationLE δ s a := fun x y hlt ↦ ha x y (hrs.trans_lt hlt)

theorem HasKernelPropagationLE.zero (δ : X → Y → ℝ) (r : ℝ) :
    HasKernelPropagationLE δ r (0 : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  fun _ _ _ ↦ lp.matrixElem_zero _ _

theorem HasKernelPropagationLE.add (ha : HasKernelPropagationLE δ r a)
    (hb : HasKernelPropagationLE δ r b) : HasKernelPropagationLE δ r (a + b) :=
  fun x y h ↦ by rw [lp.matrixElem_add, ha x y h, hb x y h, add_zero]

theorem HasKernelPropagationLE.neg (ha : HasKernelPropagationLE δ r a) :
    HasKernelPropagationLE δ r (-a) := fun x y h ↦ by rw [lp.matrixElem_neg, ha x y h, neg_zero]

theorem HasKernelPropagationLE.sub (ha : HasKernelPropagationLE δ r a)
    (hb : HasKernelPropagationLE δ r b) : HasKernelPropagationLE δ r (a - b) :=
  fun x y h ↦ by rw [lp.matrixElem_sub, ha x y h, hb x y h, sub_self]

theorem HasKernelPropagationLE.smul (c : ℂ) (ha : HasKernelPropagationLE δ r a) :
    HasKernelPropagationLE δ r (c • a) :=
  fun x y h ↦ by rw [lp.matrixElem_smul, ha x y h, mul_zero]

theorem HasKernelPropagationLE.diagonalCLM_comp (d : ℓ^∞(X, ℂ))
    (ha : HasKernelPropagationLE δ r a) :
    HasKernelPropagationLE δ r ((lp.diagonalCLM (p := 2) d).comp a) :=
  fun x y h ↦ by rw [lp.matrixElem_diagonalCLM_comp, ha x y h, mul_zero]

theorem HasKernelPropagationLE.comp_diagonalCLM (ha : HasKernelPropagationLE δ r a)
    (d : ℓ^∞(Y, ℂ)) : HasKernelPropagationLE δ r (a.comp (lp.diagonalCLM (p := 2) d)) :=
  fun x y h ↦ by rw [lp.matrixElem_comp_diagonalCLM, ha x y h, zero_mul]

theorem HasKernelPropagationLE.subsetProj_comp (D : Set X) (ha : HasKernelPropagationLE δ r a) :
    HasKernelPropagationLE δ r ((lp.subsetProj D).comp a) := by
  intro x y h; rw [lp.matrixElem_apply, comp_apply, lp.subsetProj_apply, ← lp.matrixElem_apply,
    ha x y h, mul_zero]

theorem HasKernelPropagationLE.comp_subsetProj (ha : HasKernelPropagationLE δ r a) (E : Set Y) :
    HasKernelPropagationLE δ r (a.comp (lp.subsetProj E)) := by
  intro x y h
  have hb : lp.subsetProj E (lp.ell2Basis Y y) = E.indicator (1 : Y → ℂ) y • lp.ell2Basis Y y := by
    ext z; by_cases hz : z = y
    · subst hz; simp
    · simp [lp.ell2Basis_apply_of_ne hz]
  rw [lp.matrixElem_apply, comp_apply, hb, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← lp.matrixElem_apply, ha x y h, mul_zero]

theorem hasFiniteKernelPropagation_def (δ : X → Y → ℝ) (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :
    HasFiniteKernelPropagation δ a = (∃ r : ℝ, 0 ≤ r ∧ HasKernelPropagationLE δ r a) := (rfl)

@[simp, grind =] theorem hasFiniteKernelPropagation_iff :
    HasFiniteKernelPropagation δ a ↔ ∃ r : ℝ, 0 ≤ r ∧ HasKernelPropagationLE δ r a := Iff.rfl

theorem HasFiniteKernelPropagation.zero (δ : X → Y → ℝ) :
    HasFiniteKernelPropagation δ (0 : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  ⟨0, le_rfl, HasKernelPropagationLE.zero δ 0⟩

theorem HasFiniteKernelPropagation.add (ha : HasFiniteKernelPropagation δ a)
    (hb : HasFiniteKernelPropagation δ b) : HasFiniteKernelPropagation δ (a + b) :=
  let ⟨r₁, hr₁, ha⟩ := ha; let ⟨r₂, _, hb⟩ := hb
  ⟨max r₁ r₂, le_max_of_le_left hr₁, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩

theorem HasFiniteKernelPropagation.neg (ha : HasFiniteKernelPropagation δ a) :
    HasFiniteKernelPropagation δ (-a) := let ⟨r, hr, ha⟩ := ha; ⟨r, hr, ha.neg⟩

theorem HasFiniteKernelPropagation.sub (ha : HasFiniteKernelPropagation δ a)
    (hb : HasFiniteKernelPropagation δ b) : HasFiniteKernelPropagation δ (a - b) :=
  let ⟨r₁, hr₁, ha⟩ := ha; let ⟨r₂, _, hb⟩ := hb
  ⟨max r₁ r₂, le_max_of_le_left hr₁, (ha.mono (le_max_left _ _)).sub (hb.mono (le_max_right _ _))⟩

theorem HasFiniteKernelPropagation.smul (c : ℂ) (ha : HasFiniteKernelPropagation δ a) :
    HasFiniteKernelPropagation δ (c • a) := let ⟨r, hr, ha⟩ := ha; ⟨r, hr, ha.smul c⟩

theorem HasFiniteKernelPropagation.diagonalCLM_comp (d : ℓ^∞(X, ℂ))
    (ha : HasFiniteKernelPropagation δ a) :
    HasFiniteKernelPropagation δ ((lp.diagonalCLM (p := 2) d).comp a) :=
  let ⟨r, hr, ha⟩ := ha; ⟨r, hr, ha.diagonalCLM_comp d⟩

theorem HasFiniteKernelPropagation.comp_diagonalCLM (ha : HasFiniteKernelPropagation δ a)
    (d : ℓ^∞(Y, ℂ)) : HasFiniteKernelPropagation δ (a.comp (lp.diagonalCLM (p := 2) d)) :=
  let ⟨r, hr, ha⟩ := ha; ⟨r, hr, ha.comp_diagonalCLM d⟩

theorem HasFiniteKernelPropagation.subsetProj_comp (D : Set X)
    (ha : HasFiniteKernelPropagation δ a) :
    HasFiniteKernelPropagation δ ((lp.subsetProj D).comp a) :=
  let ⟨r, hr, ha⟩ := ha; ⟨r, hr, ha.subsetProj_comp D⟩

theorem HasFiniteKernelPropagation.comp_subsetProj (ha : HasFiniteKernelPropagation δ a)
    (E : Set Y) : HasFiniteKernelPropagation δ (a.comp (lp.subsetProj E)) :=
  let ⟨r, hr, ha⟩ := ha; ⟨r, hr, ha.comp_subsetProj E⟩
end KernelPropagationAPI
/-- Under a symmetric cost $\delta : X \to X \to \mathbb{R}$, kernel propagation $\le r$ is
preserved by `ContinuousLinearMap.adjoint`. -/
theorem HasKernelPropagationLE.adjoint_of_symm {δ : X → X → ℝ} (hδ : ∀ x y, δ x y = δ y x)
    {r : ℝ} {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : HasKernelPropagationLE δ r a) :
    HasKernelPropagationLE δ r (ContinuousLinearMap.adjoint a) :=
  fun x y h ↦ by rw [lp.matrixElem_adjoint, ha y x (hδ x y ▸ h), star_zero]

theorem HasFiniteKernelPropagation.adjoint_of_symm {δ : X → X → ℝ} (hδ : ∀ x y, δ x y = δ y x)
    {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} (ha : HasFiniteKernelPropagation δ a) :
    HasFiniteKernelPropagation δ (ContinuousLinearMap.adjoint a) :=
  let ⟨r, hr, ha⟩ := ha; ⟨r, hr, ha.adjoint_of_symm hδ⟩

/-- Subadditivity of kernel propagation under composition whenever
$\delta_{13}(x, z) \le \delta_{12}(x, y) + \delta_{23}(y, z)$. -/
theorem HasKernelPropagationLE.comp {δ₁₂ : X → Y → ℝ} {δ₂₃ : Y → Z → ℝ} {δ₁₃ : X → Z → ℝ}
    (htri : ∀ x y z, δ₁₃ x z ≤ δ₁₂ x y + δ₂₃ y z) {r₁ r₂ : ℝ}
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} {b : ℓ^2(Z, ℂ) →L[ℂ] ℓ^2(Y, ℂ)}
    (ha : HasKernelPropagationLE δ₁₂ r₁ a) (hb : HasKernelPropagationLE δ₂₃ r₂ b) :
    HasKernelPropagationLE δ₁₃ (r₁ + r₂) (a.comp b) := by
  intro x z hxz
  have hzero (y : Y) : lp.matrixElem a x y * lp.matrixElem b y z = 0 := by
    have hsum : r₁ + r₂ < δ₁₂ x y + δ₂₃ y z := hxz.trans_le (htri x y z)
    by_cases hxy : r₁ < δ₁₂ x y
    · rw [ha x y hxy, zero_mul]
    · rw [hb y z (by linarith), mul_zero]
  rw [lp.matrixElem_comp]; simp_rw [hzero, tsum_zero]

theorem HasFiniteKernelPropagation.comp {δ₁₂ : X → Y → ℝ} {δ₂₃ : Y → Z → ℝ} {δ₁₃ : X → Z → ℝ}
    (htri : ∀ x y z, δ₁₃ x z ≤ δ₁₂ x y + δ₂₃ y z)
    {a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)} {b : ℓ^2(Z, ℂ) →L[ℂ] ℓ^2(Y, ℂ)}
    (ha : HasFiniteKernelPropagation δ₁₂ a) (hb : HasFiniteKernelPropagation δ₂₃ b) :
    HasFiniteKernelPropagation δ₁₃ (a.comp b) :=
  let ⟨r₁, hr₁, ha⟩ := ha; let ⟨r₂, hr₂, hb⟩ := hb
  ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ha.comp htri hb⟩
end KernelPropagation
end ContinuousLinearMap

namespace lp
section SchurKernel
variable {X Y : Type*}

private lemma schur_partial_sum_sq_le (K : X → Y → ℂ) {N : ℕ} {M : ℝ}
    (hrow_fin : ∀ x, {y | K x y ≠ 0}.Finite) (hrow_card : ∀ x, {y | K x y ≠ 0}.ncard ≤ N)
    (hcol_fin : ∀ y, {x | K x y ≠ 0}.Finite) (hcol_card : ∀ y, {x | K x y ≠ 0}.ncard ≤ N)
    (hK : ∀ x y, ‖K x y‖ ≤ M) (f : ℓ^2(Y, ℂ)) (s : Finset X) :
    ∑ x ∈ s, ‖∑ y ∈ (hrow_fin x).toFinset, K x y * f y‖ ^ 2 ≤ ((N : ℝ) * M * ‖f‖) ^ 2 := by
  classical
  let R : X → Finset Y := fun x ↦ (hrow_fin x).toFinset
  have hrow_sq (x : X) : ‖∑ y ∈ R x, K x y * f y‖ ^ 2 ≤ (N : ℝ) * ∑ y ∈ R x, M ^ 2 * ‖f y‖ ^ 2 := by
    have h1 : ‖∑ y ∈ R x, K x y * f y‖ ≤ ∑ y ∈ R x, (1 : ℝ) * ‖K x y * f y‖ := by
      simpa using norm_sum_le (R x) (fun y ↦ K x y * f y)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R x) (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖K x y * f y‖)
    have hcard : ∑ y ∈ R x, (1 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hc : (R x).card ≤ N := by
        simpa [R, Set.ncard_eq_toFinset_card _ (hrow_fin x)] using hrow_card x
      simpa using hc
    have hterm : ∑ y ∈ R x, ‖K x y * f y‖ ^ 2 ≤ ∑ y ∈ R x, M ^ 2 * ‖f y‖ ^ 2 :=
      Finset.sum_le_sum fun y _ ↦ by rw [norm_mul, mul_pow]; gcongr; exact hK x y
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans (by gcongr))
  let T : Finset Y := s.biUnion R
  have hexpand (x : X) (hx : x ∈ s) : ∑ y ∈ R x, M ^ 2 * ‖f y‖ ^ 2 =
      ∑ y ∈ T, (if K x y ≠ 0 then (1 : ℝ) else 0) * (M ^ 2 * ‖f y‖ ^ 2) := by
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem R hx)]
    · exact Finset.sum_congr rfl fun y hy ↦ by
        have hyK : K x y ≠ 0 := by simpa [R] using hy
        simp [hyK]
    · intro y _ hyR; have hyK : ¬ K x y ≠ 0 := by simpa [R] using hyR
      simp [hyK]
  have hcol_sum (y : Y) : (∑ x ∈ s, if K x y ≠ 0 then (1 : ℝ) else 0) ≤ (N : ℝ) := by
    have hfilt : (s.filter fun x ↦ K x y ≠ 0) ⊆ (hcol_fin y).toFinset := fun x hx ↦
      (hcol_fin y).mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    have hcard := (Finset.card_le_card hfilt).trans
      (by simpa [Set.ncard_eq_toFinset_card _ (hcol_fin y)] using hcol_card y)
    rw [Finset.sum_boole]; exact_mod_cast hcard
  have hfT : ∑ y ∈ T, ‖f y‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f T
  calc
    ∑ x ∈ s, ‖∑ y ∈ R x, K x y * f y‖ ^ 2
        ≤ (N : ℝ) * ∑ x ∈ s, ∑ y ∈ T, (if K x y ≠ 0 then (1 : ℝ) else 0) * (M ^ 2 * ‖f y‖ ^ 2) :=
          (Finset.sum_le_sum fun x _ ↦ hrow_sq x).trans_eq
            (by rw [← Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl hexpand))
    _ = (N : ℝ) * ∑ y ∈ T, (∑ x ∈ s, if K x y ≠ 0 then (1 : ℝ) else 0) * (M ^ 2 * ‖f y‖ ^ 2) := by
          rw [Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm)
    _ ≤ (N : ℝ) * ∑ y ∈ T, (N : ℝ) * (M ^ 2 * ‖f y‖ ^ 2) := by gcongr with y; exact hcol_sum y
    _ = (N : ℝ) ^ 2 * M ^ 2 * ∑ y ∈ T, ‖f y‖ ^ 2 := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ ((N : ℝ) * M * ‖f‖) ^ 2 := by nlinarith [sq_nonneg ((N : ℝ) * M)]
section MkKernel
variable (K : X → Y → ℂ) {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
  (hrow_fin : ∀ x, {y | K x y ≠ 0}.Finite) (hrow_card : ∀ x, {y | K x y ≠ 0}.ncard ≤ N)
  (hcol_fin : ∀ y, {x | K x y ≠ 0}.Finite) (hcol_card : ∀ y, {x | K x y ≠ 0}.ncard ≤ N)
  (hK : ∀ x y, ‖K x y‖ ≤ M)
/-- Bounded linear operator $\ell^2(Y, \mathbb{C}) \to \ell^2(X, \mathbb{C})$ constructed from a
matrix kernel $K : X \to Y \to \mathbb{C}$ whose row and column supports have cardinality at most
$N$ and whose entries satisfy $\|K(x, y)\| \le M$. -/
noncomputable def mkKernelCLM : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∑ y ∈ (hrow_fin x).toFinset, K x y * f y, memℓp_gen
        (summable_of_sum_le (fun _ ↦ by positivity) (c := ((N : ℝ) * M * ‖f‖) ^ 2) fun s ↦ by
          simpa [Real.rpow_two] using
            schur_partial_sum_sq_le K hrow_fin hrow_card hcol_fin hcol_card hK f s)⟩
      map_add' := fun f g ↦ by
        ext x; change ∑ y ∈ (hrow_fin x).toFinset, K x y * (f y + g y) =
          (∑ y ∈ (hrow_fin x).toFinset, K x y * f y) + ∑ y ∈ (hrow_fin x).toFinset, K x y * g y
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext x; simp [lp.coeFn_smul, Finset.mul_sum, mul_left_comm] }
    ((N : ℝ) * M) fun f ↦ lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ by
      simpa [Real.rpow_two] using
        schur_partial_sum_sq_le K hrow_fin hrow_card hcol_fin hcol_card hK f s

@[simp, grind =] theorem mkKernelCLM_apply (f : ℓ^2(Y, ℂ)) (x : X) :
    mkKernelCLM K hM hrow_fin hrow_card hcol_fin hcol_card hK f x = ∑' y : Y, K x y * f y := by
  change ∑ y ∈ (hrow_fin x).toFinset, K x y * f y = ∑' y : Y, K x y * f y
  refine (tsum_eq_sum fun y hy ↦ ?_).symm
  have hy0 : K x y = 0 := by by_contra hne; exact hy ((hrow_fin x).mem_toFinset.mpr hne)
  rw [hy0, zero_mul]

/-- The matrix elements of `lp.mkKernelCLM K ...` recover the kernel $K$ identically. -/
@[simp, grind =] theorem matrixElem_mkKernelCLM (x : X) (y : Y) :
    matrixElem (mkKernelCLM K hM hrow_fin hrow_card hcol_fin hcol_card hK) x y = K x y := by
  rw [matrixElem_apply, mkKernelCLM_apply, tsum_eq_single y]
  · rw [ell2Basis_apply_self, mul_one]
  · intro z hz; rw [ell2Basis_apply_of_ne hz, mul_zero]

/-- Operator-norm bound $\|T_K\| \le N M$ for `lp.mkKernelCLM`. -/
theorem norm_mkKernelCLM_le :
    ‖mkKernelCLM K hM hrow_fin hrow_card hcol_fin hcol_card hK‖ ≤ N * M :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _
end MkKernel
/-- **Schur operator-norm estimate**: if $a : \ell^2(Y, \mathbb{C}) \to \ell^2(X, \mathbb{C})$ has
at most $N$ nonzero matrix entries in every row and column, and every matrix entry has norm at most
$M \ge 0$, then $\|a\| \le N M$. -/
theorem norm_le_of_ncard_matrixElem_le (a : ℓ^2(Y, ℂ) →L[ℂ] ℓ^2(X, ℂ)) {N : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hrow_fin : ∀ x, {y | matrixElem a x y ≠ 0}.Finite)
    (hrow_card : ∀ x, {y | matrixElem a x y ≠ 0}.ncard ≤ N)
    (hcol_fin : ∀ y, {x | matrixElem a x y ≠ 0}.Finite)
    (hcol_card : ∀ y, {x | matrixElem a x y ≠ 0}.ncard ≤ N)
    (hbound : ∀ x y, ‖matrixElem a x y‖ ≤ M) : ‖a‖ ≤ N * M := by
  have heq : a = mkKernelCLM (matrixElem a) hM hrow_fin hrow_card hcol_fin hcol_card hbound :=
    ext_matrixElem fun x y ↦ (matrixElem_mkKernelCLM _ hM _ _ _ _ _ x y).symm
  rw [heq]; exact norm_mkKernelCLM_le (matrixElem a) hM hrow_fin hrow_card hcol_fin hcol_card hbound
end SchurKernel
end lp

/-! ### Section 4: Propagation and the Uniform Roe $C^*$-Algebra $C_u^*(X)$ -/

namespace Metric
section Propagation
variable {X : Type*} [PseudoMetricSpace X]
/-- Metric propagation at most $r$ ($a_{x,y} = 0$ whenever $\mathrm{dist}(x, y) > r$). -/
def HasPropagationLE (r : ℝ) (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) : Prop :=
  ContinuousLinearMap.HasKernelPropagationLE dist r a

/-- Finite metric propagation ($\exists r \ge 0$, `Metric.HasPropagationLE r a`). -/
def HasFinitePropagation (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) : Prop :=
  ContinuousLinearMap.HasFiniteKernelPropagation dist a
section PropagationAPI
variable {r s : ℝ} {a b : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)}

theorem hasPropagationLE_def (r : ℝ) (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :
    HasPropagationLE r a = ContinuousLinearMap.HasKernelPropagationLE dist r a := (rfl)

@[simp, grind =] theorem hasPropagationLE_iff :
    HasPropagationLE r a ↔ ∀ x y : X, r < dist x y → lp.matrixElem a x y = 0 := Iff.rfl

theorem HasPropagationLE.mono (ha : HasPropagationLE r a) (hrs : r ≤ s) : HasPropagationLE s a :=
  ContinuousLinearMap.HasKernelPropagationLE.mono ha hrs

theorem HasPropagationLE.zero (r : ℝ) : HasPropagationLE r (0 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  ContinuousLinearMap.HasKernelPropagationLE.zero dist r

theorem hasPropagationLE_zero_diagonalCLM (d : ℓ^∞(X, ℂ)) :
    HasPropagationLE 0 (lp.diagonalCLM (p := 2) d) :=
  fun _ _ hdist ↦ lp.matrixElem_diagonalCLM_of_ne d (fun h ↦ by subst h; simp at hdist)

theorem HasPropagationLE.one (hr : 0 ≤ r) :
    HasPropagationLE r (1 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) := by
  change HasPropagationLE r (ContinuousLinearMap.id ℂ ℓ^2(X, ℂ))
  rw [← lp.diagonalCLM_one]; exact (hasPropagationLE_zero_diagonalCLM 1).mono hr

theorem HasPropagationLE.add (ha : HasPropagationLE r a) (hb : HasPropagationLE r b) :
    HasPropagationLE r (a + b) := ContinuousLinearMap.HasKernelPropagationLE.add ha hb

theorem HasPropagationLE.neg (ha : HasPropagationLE r a) : HasPropagationLE r (-a) :=
  ContinuousLinearMap.HasKernelPropagationLE.neg ha

theorem HasPropagationLE.sub (ha : HasPropagationLE r a) (hb : HasPropagationLE r b) :
    HasPropagationLE r (a - b) := ContinuousLinearMap.HasKernelPropagationLE.sub ha hb

theorem HasPropagationLE.smul (c : ℂ) (ha : HasPropagationLE r a) :
    HasPropagationLE r (c • a) := ContinuousLinearMap.HasKernelPropagationLE.smul c ha

theorem HasPropagationLE.star (ha : HasPropagationLE r a) : HasPropagationLE r (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.HasKernelPropagationLE.adjoint_of_symm dist_comm ha

theorem HasPropagationLE.mul (ha : HasPropagationLE r a) (hb : HasPropagationLE s b) :
    HasPropagationLE (r + s) (a * b) :=
  ContinuousLinearMap.HasKernelPropagationLE.comp dist_triangle ha hb

/-- **Bounded-geometry Schur estimate**: if $a \in \mathcal{B}(\ell^2(X, \mathbb{C}))$ has
propagation $\le r$, closed $r$-balls have cardinality $\le N$, and $\|a_{x,y}\| \le M$ ($M \ge 0$),
then $\|a\| \le N M$. -/
theorem HasPropagationLE.norm_le_of_closedBall_ncard_le (ha : HasPropagationLE r a)
    {N : ℕ} {M : ℝ} (hM : 0 ≤ M) (hball_fin : ∀ x : X, (Metric.closedBall x r).Finite)
    (hball_card : ∀ x : X, (Metric.closedBall x r).ncard ≤ N)
    (hbound : ∀ x y : X, ‖lp.matrixElem a x y‖ ≤ M) : ‖a‖ ≤ N * M := by
  have hrow_sub (x : X) : {y | lp.matrixElem a x y ≠ 0} ⊆ Metric.closedBall x r := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_comm]; by_contra hlt; exact hy (ha x y (not_le.mp hlt))
  have hcol_sub (y : X) : {x | lp.matrixElem a x y ≠ 0} ⊆ Metric.closedBall y r := fun x hx ↦ by
    rw [Metric.mem_closedBall]; by_contra hlt; exact hx (ha x y (not_le.mp hlt))
  exact lp.norm_le_of_ncard_matrixElem_le a hM
    (fun x ↦ (hball_fin x).subset (hrow_sub x))
    (fun x ↦ (Set.ncard_le_ncard (hrow_sub x) (hball_fin x)).trans (hball_card x))
    (fun y ↦ (hball_fin y).subset (hcol_sub y))
    (fun y ↦ (Set.ncard_le_ncard (hcol_sub y) (hball_fin y)).trans (hball_card y))
    hbound

theorem hasFinitePropagation_def (a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :
    HasFinitePropagation a = ContinuousLinearMap.HasFiniteKernelPropagation dist a := (rfl)

@[simp, grind =] theorem hasFinitePropagation_iff :
    HasFinitePropagation a ↔ ∃ r : ℝ, 0 ≤ r ∧ HasPropagationLE r a := Iff.rfl

theorem HasPropagationLE.hasFinitePropagation (hr : 0 ≤ r) (ha : HasPropagationLE r a) :
    HasFinitePropagation a := ⟨r, hr, ha⟩

theorem HasFinitePropagation.zero : HasFinitePropagation (0 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  ContinuousLinearMap.HasFiniteKernelPropagation.zero dist

theorem hasFinitePropagation_diagonalCLM (d : ℓ^∞(X, ℂ)) :
    HasFinitePropagation (lp.diagonalCLM (p := 2) d) :=
  ⟨0, le_rfl, hasPropagationLE_zero_diagonalCLM d⟩

theorem HasFinitePropagation.one : HasFinitePropagation (1 : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  (HasPropagationLE.one le_rfl).hasFinitePropagation le_rfl

theorem HasFinitePropagation.add (ha : HasFinitePropagation a) (hb : HasFinitePropagation b) :
    HasFinitePropagation (a + b) := ContinuousLinearMap.HasFiniteKernelPropagation.add ha hb

theorem HasFinitePropagation.neg (ha : HasFinitePropagation a) : HasFinitePropagation (-a) :=
  ContinuousLinearMap.HasFiniteKernelPropagation.neg ha

theorem HasFinitePropagation.sub (ha : HasFinitePropagation a) (hb : HasFinitePropagation b) :
    HasFinitePropagation (a - b) := ContinuousLinearMap.HasFiniteKernelPropagation.sub ha hb

theorem HasFinitePropagation.smul (c : ℂ) (ha : HasFinitePropagation a) :
    HasFinitePropagation (c • a) := ContinuousLinearMap.HasFiniteKernelPropagation.smul c ha

theorem HasFinitePropagation.star (ha : HasFinitePropagation a) :
    HasFinitePropagation (star a) := let ⟨r, hr, ha⟩ := ha; ⟨r, hr, HasPropagationLE.star ha⟩

theorem HasFinitePropagation.mul (ha : HasFinitePropagation a) (hb : HasFinitePropagation b) :
    HasFinitePropagation (a * b) :=
  ContinuousLinearMap.HasFiniteKernelPropagation.comp dist_triangle ha hb
end PropagationAPI

private lemma hasFinitePropagation_of_supported_finset (s : Finset X)
    {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (hs : ∀ x y, (x ∉ s ∨ y ∉ s) → lp.matrixElem a x y = 0) : HasFinitePropagation a := by
  let R : ℝ≥0 := (s ×ˢ s).sup fun p ↦ Real.toNNReal (dist p.1 p.2)
  refine ⟨(R : ℝ), NNReal.coe_nonneg R, fun x y hdist ↦ hs x y ?_⟩
  by_contra hmem; push Not at hmem
  have hle : Real.toNNReal (dist x y) ≤ R :=
    Finset.le_sup (f := fun p : X × X ↦ Real.toNNReal (dist p.1 p.2)) (b := (x, y))
      (Finset.mem_product.mpr hmem)
  exact hdist.not_ge (by simpa [Real.coe_toNNReal _ dist_nonneg] using (NNReal.coe_le_coe.mpr hle))

variable (X) in
/-- Unital $*$-subalgebra $\mathbb{C}_u[X] \subseteq \mathcal{B}(\ell^2(X, \mathbb{C}))$ of bounded
finite-propagation operators on a pseudometric space $X$. -/
noncomputable def finitePropagationStarSubalgebra :
    StarSubalgebra ℂ (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) where
  carrier := {a | HasFinitePropagation a}
  mul_mem' ha hb := ha.mul hb; one_mem' := HasFinitePropagation.one
  add_mem' ha hb := ha.add hb; zero_mem' := HasFinitePropagation.zero
  algebraMap_mem' c := Algebra.algebraMap_eq_smul_one (A := ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) c ▸
    HasFinitePropagation.one.smul c
  star_mem' ha := ha.star

@[simp, grind =] theorem mem_finitePropagationStarSubalgebra {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)} :
    a ∈ finitePropagationStarSubalgebra X ↔ HasFinitePropagation a := Iff.rfl

variable (X) in
/-- The **uniform Roe algebra** $C_u^*(X)$ of a pseudometric space $X$, defined as the
operator-norm closure of `Metric.finitePropagationStarSubalgebra X`. -/
noncomputable def uniformRoeAlgebra : StarSubalgebra ℂ (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)) :=
  (finitePropagationStarSubalgebra X).topologicalClosure

variable (X) in
theorem uniformRoeAlgebra_def :
    uniformRoeAlgebra X = (finitePropagationStarSubalgebra X).topologicalClosure := (rfl)

variable (X) in
theorem coe_uniformRoeAlgebra :
    (uniformRoeAlgebra X : Set (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ))) =
      closure {a | HasFinitePropagation a} :=
  (finitePropagationStarSubalgebra X).topologicalClosure_coe

variable (X) in
/-- `Metric.uniformRoeAlgebra X` is closed in operator norm; consequently Mathlib synthesizes
`CStarAlgebra (Metric.uniformRoeAlgebra X)` automatically. -/
instance isClosed_uniformRoeAlgebra :
    IsClosed (uniformRoeAlgebra X : Set (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ))) :=
  (finitePropagationStarSubalgebra X).isClosed_topologicalClosure

theorem HasFinitePropagation.mem_uniformRoeAlgebra {a : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (ha : HasFinitePropagation a) : a ∈ uniformRoeAlgebra X :=
  (finitePropagationStarSubalgebra X).le_topologicalClosure ha

/-- Every operator in the image of `lp.diagonalStarAlgHom X` lies in $C_u^*(X)$. -/
theorem diagonalStarAlgHom_mem_uniformRoeAlgebra (d : ℓ^∞(X, ℂ)) :
    lp.diagonalStarAlgHom X d ∈ uniformRoeAlgebra X := by
  rw [lp.diagonalStarAlgHom_eq_diagonalCLM]
  exact (hasFinitePropagation_diagonalCLM d).mem_uniformRoeAlgebra

/-- Every bounded continuous function $f \in C_b(X, \mathbb{C})$ acts via
`BoundedContinuousFunction.toEll2Diagonal X f` inside $C_u^*(X)$. -/
theorem toEll2Diagonal_mem_uniformRoeAlgebra (f : X →ᵇ ℂ) :
    BoundedContinuousFunction.toEll2Diagonal X f ∈ uniformRoeAlgebra X :=
  HasFinitePropagation.mem_uniformRoeAlgebra ⟨0, le_rfl, fun _ _ hdist ↦
    BoundedContinuousFunction.matrixElem_toEll2Diagonal_of_ne f
      (fun h ↦ by subst h; simp at hdist)⟩

/-- Every rank-one operator `InnerProductSpace.rankOne ℂ u v` on $\ell^2(X, \mathbb{C})$ lies in
$C_u^*(X)$. -/
theorem rankOne_mem_uniformRoeAlgebra (u v : ℓ^2(X, ℂ)) :
    InnerProductSpace.rankOne ℂ u v ∈ uniformRoeAlgebra X := by
  classical
  let P : Finset X → ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
    lp.diagonalTruncation (p := 2) (1 : ℓ^∞(X, ℂ))
  have hP_u : Tendsto (fun s ↦ P s u) atTop (𝓝 u) := by
    simpa [P] using lp.tendsto_diagonalTruncation_apply (p := 2) (by norm_num) (1 : ℓ^∞(X, ℂ)) u
  have hP_v : Tendsto (fun s ↦ P s v) atTop (𝓝 v) := by
    simpa [P] using lp.tendsto_diagonalTruncation_apply (p := 2) (by norm_num) (1 : ℓ^∞(X, ℂ)) v
  have hP_norm (s : Finset X) : ‖P s v‖ ≤ ‖v‖ := by
    refine lp.norm_mono (by norm_num) fun x ↦ ?_
    dsimp only [P]; rw [lp.diagonalTruncation_apply]; split_ifs <;> simp
  have hlim : Tendsto (fun s ↦ ‖P s u - u‖ * ‖v‖ + ‖u‖ * ‖P s v - v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hP_u).mul_const ‖v‖).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hP_v).const_mul ‖u‖)
  have htend : Tendsto (fun s ↦ InnerProductSpace.rankOne ℂ (P s u) (P s v))
      atTop (𝓝 (InnerProductSpace.rankOne ℂ u v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hlim
    have hdecomp : InnerProductSpace.rankOne ℂ (P s u) (P s v) - InnerProductSpace.rankOne ℂ u v =
        InnerProductSpace.rankOne ℂ (P s u - u) (P s v) +
          InnerProductSpace.rankOne ℂ u (P s v - v) := by
      ext f x
      simp only [sub_apply, add_apply, InnerProductSpace.rankOne_apply, inner_sub_left,
        lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hdecomp]; refine (norm_add_le _ _).trans ?_
    rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]; gcongr; exact hP_norm s
  have hmem (s : Finset X) :
      InnerProductSpace.rankOne ℂ (P s u) (P s v) ∈ finitePropagationStarSubalgebra X := by
    refine hasFinitePropagation_of_supported_finset s fun x y hxy ↦ ?_
    rw [lp.matrixElem_rankOne]; rcases hxy with hx | hy <;> simp [P, *]
  rw [← SetLike.mem_coe, coe_uniformRoeAlgebra]
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

private lemma mem_uniformRoeAlgebra_of_hasFiniteRange {R : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ)}
    (hR : (R : ℓ^2(X, ℂ) →ₗ[ℂ] ℓ^2(X, ℂ)).HasFiniteRange) : R ∈ uniformRoeAlgebra X := by
  let W : Submodule ℂ ℓ^2(X, ℂ) := LinearMap.range (R : ℓ^2(X, ℂ) →ₗ[ℂ] ℓ^2(X, ℂ))
  have : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).mp hR
  let b := stdOrthonormalBasis ℂ W
  have hsum : R = ∑ i, InnerProductSpace.rankOne ℂ (b i : ℓ^2(X, ℂ))
      (ContinuousLinearMap.adjoint R (b i : ℓ^2(X, ℂ))) := by
    ext f x
    let w : W := ⟨R f, LinearMap.mem_range_self _ f⟩
    have hval : (∑ i, ⟪b i, w⟫_ℂ • (b i : ℓ^2(X, ℂ))) = R f := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg W.subtype (b.sum_repr' w)
    rw [← hval, sum_apply]; simp only [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ⟪b i, w⟫_ℂ = ⟪ContinuousLinearMap.adjoint R (b i : ℓ^2(X, ℂ)), f⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [InnerProductSpace.rankOne_apply, ← hinner]
  rw [hsum]; exact (uniformRoeAlgebra X).sum_mem fun _ _ ↦ rankOne_mem_uniformRoeAlgebra _ _

variable (X) in
/-- The compact operator ideal $\mathcal{K}(\ell^2(X, \mathbb{C}))$ is contained in the uniform Roe
algebra $C_u^*(X)$ for every pseudometric space $X$. -/
theorem coe_compactTwoSidedIdeal_subset_uniformRoeAlgebra :
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ ℓ^2(X, ℂ) :
      Set (ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ))) ⊆ uniformRoeAlgebra X := by
  rw [ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
  exact closure_minimal (fun _ hR ↦ mem_uniformRoeAlgebra_of_hasFiniteRange hR)
    (isClosed_uniformRoeAlgebra X)

/-- On any nonempty pseudometric space $X$, $C_u^*(X)$ is nontrivial ($0 \ne 1$). -/
instance instNontrivialUniformRoeAlgebra [Nonempty X] : Nontrivial (uniformRoeAlgebra X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have hm := congrArg (fun T ↦ lp.matrixElem T x₀ x₀) (congrArg Subtype.val h01)
  simp at hm
end Propagation
end Metric

/-! ### Section 5: Concrete Benchmark and Separation Witnesses on $\mathbb{Z}$ -/

namespace lp
private noncomputable def equivCLM {X : Type*} (σ : X ≃ X) : ℓ^2(X, ℂ) →L[ℂ] ℓ^2(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ f (σ x), (memℓp_gen_iff (by norm_num)).mpr
        (σ.summable_iff.mpr ((lp.memℓp f).summable (by norm_num)))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal))
        (σ.tsum_eq fun x ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal))

/-- Unitary bilateral right shift $(S f)(n) = f(n - 1)$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def intShiftCLM : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ) := equivCLM (Equiv.subRight (1 : ℤ))

@[simp, grind =] theorem intShiftCLM_apply (f : ℓ^2(ℤ, ℂ)) (n : ℤ) :
    intShiftCLM f n = f (n - 1) := (rfl)

@[simp, grind =] theorem intShiftCLM_ell2Basis (n : ℤ) :
    intShiftCLM (ell2Basis ℤ n) = ell2Basis ℤ (n + 1) := by
  ext m; by_cases hm : m = n + 1
  · subst hm; simp
  · have hne : m - 1 ≠ n := by omega
    simp [hm, hne]

/-- Matrix elements of the bilateral shift on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem matrixElem_intShiftCLM (m n : ℤ) :
    matrixElem intShiftCLM m n = if m = n + 1 then 1 else 0 := by
  rw [matrixElem_apply, intShiftCLM_ell2Basis]
  split_ifs with hm
  · subst hm; exact ell2Basis_apply_self _
  · exact ell2Basis_apply_of_ne hm

/-- Unitary coordinate reflection $(R f)(n) = f(-n)$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def intReflectCLM : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ) := equivCLM (Equiv.neg ℤ)

@[simp, grind =] theorem intReflectCLM_apply (f : ℓ^2(ℤ, ℂ)) (n : ℤ) :
    intReflectCLM f n = f (-n) := (rfl)

@[simp, grind =] theorem matrixElem_intReflectCLM_neg (n : ℤ) :
    matrixElem intReflectCLM n (-n) = 1 := by
  rw [matrixElem_apply, intReflectCLM_apply, ell2Basis_apply_self]
end lp

namespace Metric
/-- The bilateral shift on $\ell^2(\mathbb{Z}, \mathbb{C})$ has metric propagation $\le 1$. -/
theorem hasPropagationLE_one_intShiftCLM : HasPropagationLE 1 lp.intShiftCLM := by
  intro m n hdist; rw [lp.matrixElem_intShiftCLM]
  refine ite_eq_right_iff.mpr fun hmn ↦ ?_
  subst hmn; have hd : dist (n + 1 : ℤ) n = 1 := by rw [Int.dist_eq]; push_cast; norm_num
  linarith

/-- Propagation $\le 1$ is sharp for `lp.intShiftCLM`: it fails for every $r < 1$. -/
theorem not_hasPropagationLE_intShiftCLM_of_lt_one {r : ℝ} (hr : r < 1) :
    ¬ HasPropagationLE r lp.intShiftCLM := by
  intro h; have h0 := h 1 0 (by simpa [Int.dist_eq] using hr)
  rw [lp.matrixElem_intShiftCLM] at h0; simp at h0

/-- The bilateral shift `lp.intShiftCLM` lies in the uniform Roe algebra $C_u^*(\mathbb{Z})$. -/
theorem intShiftCLM_mem_uniformRoeAlgebra : lp.intShiftCLM ∈ uniformRoeAlgebra ℤ :=
  (hasPropagationLE_one_intShiftCLM.hasFinitePropagation zero_le_one).mem_uniformRoeAlgebra

/-- The bilateral shift `lp.intShiftCLM` is not compact, witnessing
$\mathcal{K}(\ell^2(\mathbb{Z}, \mathbb{C})) \subsetneq C_u^*(\mathbb{Z})$. -/
theorem intShiftCLM_notMem_compactTwoSidedIdeal :
    lp.intShiftCLM ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ ℓ^2(ℤ, ℂ) := by
  rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]; intro hK
  have hu (k : ℕ) : ‖lp.ell2Basis ℤ k‖ ≤ 1 := (lp.norm_ell2Basis (k : ℤ)).le
  obtain ⟨m, n, hmn, hdist⟩ := hK.exists_dist_lt_of_norm_le hu zero_lt_one
  change dist (lp.intShiftCLM (lp.ell2Basis ℤ m)) (lp.intShiftCLM (lp.ell2Basis ℤ n)) < 1 at hdist
  rw [lp.intShiftCLM_ell2Basis, lp.intShiftCLM_ell2Basis] at hdist
  have hne : ((m : ℤ) + 1) ≠ ((n : ℤ) + 1) := by omega
  have hsq : dist (lp.ell2Basis ℤ ((m : ℤ) + 1)) (lp.ell2Basis ℤ ((n : ℤ) + 1)) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℂ, lp.norm_ell2Basis, lp.norm_ell2Basis,
      lp.inner_ell2Basis_eq_zero_of_ne hne, RCLike.zero_re, mul_zero, sub_zero]
    norm_num
  nlinarith [dist_nonneg (x := lp.ell2Basis ℤ ((m : ℤ) + 1)) (y := lp.ell2Basis ℤ ((n : ℤ) + 1))]

/-- The reflection operator `lp.intReflectCLM` does not lie in $C_u^*(\mathbb{Z})$, witnessing
$C_u^*(\mathbb{Z}) \subsetneq \mathcal{B}(\ell^2(\mathbb{Z}, \mathbb{C}))$. -/
theorem intReflectCLM_notMem_uniformRoeAlgebra :
    lp.intReflectCLM ∉ uniformRoeAlgebra ℤ := by
  rw [← SetLike.mem_coe, coe_uniformRoeAlgebra, Metric.mem_closure_iff]; push Not
  refine ⟨1, zero_lt_one, fun a ⟨r, hr0, ha⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt r
  have hdist_k : r < dist (k : ℤ) (-(k : ℤ)) := by
    rw [Int.dist_eq]; push_cast; have hk_pos : (0 : ℝ) < (k : ℝ) := hr0.trans_lt hk
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]; linarith
  rw [dist_eq_norm]
  calc (1 : ℝ) = ‖lp.matrixElem (lp.intReflectCLM - a) (k : ℤ) (-(k : ℤ))‖ := by
        rw [lp.matrixElem_sub, lp.matrixElem_intReflectCLM_neg, ha _ _ hdist_k]; simp
    _ ≤ ‖lp.intReflectCLM - a‖ := lp.norm_matrixElem_le _ _ _
end Metric
end
