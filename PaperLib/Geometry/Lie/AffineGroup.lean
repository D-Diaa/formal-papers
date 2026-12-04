module

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import PaperLib.Geometry.Lie.MatrixLieGroup.Flow
public import PaperLib.Geometry.Euclidean.SpecialEuclidean.Basic
public import PaperLib.Topology.GeometricManifolds.RigidAction
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import TauCeti.Geometry.Lie.Subgroup.Units

/-!
# Affine Matrix Lie Groups $\mathrm{Aff}_n(\mathbb{K})$, Actions, and Subgroups

This module develops the general $n$-dimensional affine matrix Lie group
$\mathrm{Aff}_n(\mathbb{K}) \le \mathrm{GL}_{n+1}(\mathbb{K})$
(`PaperLib.Matrix.affineMatrixSubgroup`),
its block decomposition, affine and continuous-affine actions on $\mathbb{K}^n$ and Euclidean space,
its Lie algebra $\mathfrak{aff}_n(\mathbb{R})$ of dimension $n(n+1)$, smoothness of the affine
action on Cartan's embedded manifold structure, the canonical embedding of $\mathrm{SE}(3)$ into
$\mathrm{Aff}_3(\mathbb{R})$, and the closed translation and positive homothety-translation
subgroups, proved under standard Lean axioms.
-/

public section

open Filter Set Topology PaperLib.Matrix
open scoped ContDiff Manifold Matrix

namespace Matrix

/-! ### 1. Block Decomposition and Product Equivalence for `Aff_n(𝕂)` -/

section BlockDecomposition
variable {n : ℕ} {𝕂 : Type*}

/-- Block-affine `(n + 1) × (n + 1)` matrix with linear block `A`, translation column `b`,
and bottom row `(0, ..., 0, 1)`. -/
@[expose] def affineMatrix [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂 :=
  Matrix.of fun i j ↦
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else b ⟨i.val, hi⟩
    else if j.val < n then 0 else 1

theorem affineMatrix_def [Zero 𝕂] [One 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) :
    affineMatrix A b = Matrix.of fun i j ↦
      if hi : i.val < n then
        if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else b ⟨i.val, hi⟩
      else if j.val < n then 0 else 1 := rfl

@[simp] theorem affineMatrix_apply [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) (i j : Fin (n + 1)) :
    affineMatrix A b i j =
      if hi : i.val < n then
        if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else b ⟨i.val, hi⟩
      else if j.val < n then 0 else 1 := rfl

@[grind =] theorem affineMatrix_castSucc_castSucc [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) (i j : Fin n) :
    affineMatrix A b i.castSucc j.castSucc = A i j := by simp [i.isLt, j.isLt]

@[grind =] theorem affineMatrix_castSucc_last [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) (i : Fin n) :
    affineMatrix A b i.castSucc (Fin.last n) = b i := by simp [i.isLt]

@[grind =] theorem affineMatrix_last_castSucc [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) (j : Fin n) :
    affineMatrix A b (Fin.last n) j.castSucc = 0 := by simp [j.isLt]

@[grind =] theorem affineMatrix_last_last [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) :
    affineMatrix A b (Fin.last n) (Fin.last n) = 1 := by simp

@[simp] theorem affineMatrix_one [Zero 𝕂] [One 𝕂] :
    affineMatrix (1 : Matrix (Fin n) (Fin n) 𝕂) 0 = 1 := by
  classical
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [ne_comm.mp (Fin.castSucc_ne_last j')]
  · simp [Fin.castSucc_ne_last]
  · simp [Matrix.one_apply, Fin.castSucc_inj]

/-- Multiplication law for block-affine matrices. -/
theorem affineMatrix_mul [Semiring 𝕂]
    (A₁ A₂ : Matrix (Fin n) (Fin n) 𝕂) (b₁ b₂ : Fin n → 𝕂) :
    affineMatrix A₁ b₁ * affineMatrix A₂ b₂ = affineMatrix (A₁ * A₂) (b₁ + A₁ *ᵥ b₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
    simp [Matrix.mulVec, dotProduct, add_comm, Matrix.mul_apply]

/-- Determinant of a block-affine matrix equals the determinant of its linear block. -/
@[simp] theorem det_affineMatrix [CommRing 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) : (affineMatrix A b).det = A.det := by
  rw [Matrix.det_succ_row (affineMatrix A b) (Fin.last n), Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin n, (-1 : 𝕂) ^ ((Fin.last n : Fin (n + 1)).val + j.castSucc.val) *
      affineMatrix A b (Fin.last n) j.castSucc *
      ((affineMatrix A b).submatrix (Fin.last n).succAbove j.castSucc.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  have hsub : (affineMatrix A b).submatrix (Fin.last n).succAbove (Fin.last n).succAbove = A := by
    ext i j; rw [Matrix.submatrix_apply,
      Fin.succAbove_last]; exact affineMatrix_castSucc_castSucc ..
  have hpow : (-1 : 𝕂) ^ ((Fin.last n : Fin (n + 1)).val + (Fin.last n : Fin (n + 1)).val) = 1 :=
    by simp [← two_mul, pow_mul]
  rw [hsum, zero_add, affineMatrix_last_last, hsub, hpow, one_mul, one_mul]

theorem affineMatrix_mem_affineMatrixSubgroup [CommRing 𝕂]
    {g : GL (Fin (n + 1)) 𝕂} {A : Matrix (Fin n) (Fin n) 𝕂} {b : Fin n → 𝕂}
    (h : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) = affineMatrix A b) :
    g ∈ affineMatrixSubgroup n 𝕂 := by
  rw [mem_affineMatrixSubgroup_iff, h]
  exact Fin.lastCases (by simp) (fun j' ↦ by simp [Fin.castSucc_ne_last])

/-- Package `(A : GL (Fin n) 𝕂, b : Fin n → 𝕂)` as a unit in `GL (Fin (n + 1)) 𝕂`. -/
@[expose] def affineMatrixGL [CommRing 𝕂] (A : GL (Fin n) 𝕂) (b : Fin n → 𝕂) :
    GL (Fin (n + 1)) 𝕂 where
  val := affineMatrix (A : Matrix (Fin n) (Fin n) 𝕂) b
  inv := affineMatrix (Units.val A⁻¹) (-(Units.val A⁻¹ *ᵥ b))
  val_inv := by rw [affineMatrix_mul, Matrix.mulVec_neg, Matrix.mulVec_mulVec]; simp
  inv_val := by rw [affineMatrix_mul]; simp

@[simp, grind =] theorem coe_affineMatrixGL [CommRing 𝕂] (A : GL (Fin n) 𝕂) (b : Fin n → 𝕂) :
    (affineMatrixGL A b : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) =
      affineMatrix (A : Matrix (Fin n) (Fin n) 𝕂) b := rfl

theorem affineMatrixGL_mem [CommRing 𝕂] (A : GL (Fin n) 𝕂) (b : Fin n → 𝕂) :
    affineMatrixGL A b ∈ affineMatrixSubgroup n 𝕂 :=
  affineMatrix_mem_affineMatrixSubgroup (coe_affineMatrixGL A b)

/-- Upper-left `n × n` linear block of an `(n + 1) × (n + 1)` matrix. -/
@[expose] def affineLinearBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 := Matrix.of fun i j ↦ g i.castSucc j.castSucc

theorem affineLinearBlock_def (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) :
    affineLinearBlock g = Matrix.of fun i j ↦ g i.castSucc j.castSucc := rfl

@[simp] theorem affineLinearBlock_apply (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (i j : Fin n) :
    affineLinearBlock g i j = g i.castSucc j.castSucc := rfl

/-- Upper-right `n`-vector translation column of an `(n + 1) × (n + 1)` matrix. -/
@[expose] def affineTransVec (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) : Fin n → 𝕂 :=
  fun i ↦ g i.castSucc (Fin.last n)

theorem affineTransVec_def (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) :
    affineTransVec g = fun i ↦ g i.castSucc (Fin.last n) := rfl

@[simp] theorem affineTransVec_apply (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (i : Fin n) :
    affineTransVec g i = g i.castSucc (Fin.last n) := rfl

@[simp] theorem affineLinearBlock_affineMatrix [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) :
    affineLinearBlock (affineMatrix A b) = A := by ext i j; simp

@[simp] theorem affineTransVec_affineMatrix [Zero 𝕂] [One 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) (b : Fin n → 𝕂) :
    affineTransVec (affineMatrix A b) = b := by ext i; simp

@[simp] theorem affineLinearBlock_one [Zero 𝕂] [One 𝕂] :
    affineLinearBlock (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) = 1 := by
  classical
  ext i j; simp [Matrix.one_apply, Fin.castSucc_inj]

@[simp] theorem affineTransVec_one [Zero 𝕂] [One 𝕂] :
    affineTransVec (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) = 0 := by
  ext i; simp [Fin.castSucc_ne_last]

theorem affineMatrix_affineLinearBlock_affineTransVec [Zero 𝕂] [One 𝕂]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂}
    (hrow : ∀ j : Fin (n + 1), M (Fin.last n) j = if j = Fin.last n then 1 else 0) :
    affineMatrix (affineLinearBlock M) (affineTransVec M) = M := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [hrow, Fin.castSucc_ne_last]

theorem affineLinearBlock_mul_of_last [Semiring 𝕂]
    (M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) {M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂}
    (hM₂ : ∀ j : Fin n, M₂ (Fin.last n) j.castSucc = 0) :
    affineLinearBlock (M₁ * M₂) = affineLinearBlock M₁ * affineLinearBlock M₂ := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hM₂ j]

theorem affineTransVec_mul_of_last [Semiring 𝕂]
    (M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) {M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂}
    (hM₂ : M₂ (Fin.last n) (Fin.last n) = 1) :
    affineTransVec (M₁ * M₂) = affineTransVec M₁ + affineLinearBlock M₁ *ᵥ affineTransVec M₂ := by
  ext i; simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hM₂, Matrix.mulVec, dotProduct, add_comm]

/-- Invertible linear block of an element `g ∈ affineMatrixSubgroup n 𝕂`. -/
@[expose] def affineLinearBlockGL [CommRing 𝕂] (g : affineMatrixSubgroup n 𝕂) : GL (Fin n) 𝕂 where
  val := affineLinearBlock (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂)
  inv := affineLinearBlock (Units.val g.1⁻¹)
  val_inv := by
    have h : ∀ j : Fin n, (Units.val g.1⁻¹) (Fin.last n) j.castSucc = 0 := fun j ↦ by
      simpa [Fin.castSucc_ne_last] using mem_affineMatrixSubgroup_iff.mp (g⁻¹).2 j.castSucc
    rw [← affineLinearBlock_mul_of_last _ h]; simp
  inv_val := by
    have h : ∀ j : Fin n, (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) j.castSucc =
      0 :=
      fun j ↦ by simpa [Fin.castSucc_ne_last] using mem_affineMatrixSubgroup_iff.mp g.2 j.castSucc
    rw [← affineLinearBlock_mul_of_last _ h]; simp

@[simp, grind =] theorem coe_affineLinearBlockGL [CommRing 𝕂] (g : affineMatrixSubgroup n 𝕂) :
    (affineLinearBlockGL g : Matrix (Fin n) (Fin n) 𝕂) =
      affineLinearBlock (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) := rfl

/-- Canonical bijection `Aff_n(𝕂) ≃ GL_n(𝕂) × 𝕂^n`. -/
@[expose] def affineMatrixSubgroupEquivProd (n : ℕ) (𝕂 : Type*) [CommRing 𝕂] :
    affineMatrixSubgroup n 𝕂 ≃ GL (Fin n) 𝕂 × (Fin n → 𝕂) where
  toFun g := (affineLinearBlockGL g, affineTransVec (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂))
  invFun p := ⟨affineMatrixGL p.1 p.2, affineMatrixGL_mem p.1 p.2⟩
  left_inv g := Subtype.ext <| Units.ext <|
    affineMatrix_affineLinearBlock_affineTransVec (mem_affineMatrixSubgroup_iff.mp g.2)
  right_inv _ := Prod.ext (Units.ext (affineLinearBlock_affineMatrix _ _))
    (affineTransVec_affineMatrix _ _)

@[simp, grind =] theorem affineMatrixSubgroupEquivProd_fst [CommRing 𝕂]
    (g : affineMatrixSubgroup n 𝕂) :
    (affineMatrixSubgroupEquivProd n 𝕂 g).1 = affineLinearBlockGL g := rfl

@[simp, grind =] theorem affineMatrixSubgroupEquivProd_snd [CommRing 𝕂]
    (g : affineMatrixSubgroup n 𝕂) :
    (affineMatrixSubgroupEquivProd n 𝕂 g).2 =
      affineTransVec (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) := rfl

theorem affineMatrixSubgroupEquivProd_mul [CommRing 𝕂] (g₁ g₂ : affineMatrixSubgroup n 𝕂) :
    affineMatrixSubgroupEquivProd n 𝕂 (g₁ * g₂) =
      (affineLinearBlockGL g₁ * affineLinearBlockGL g₂,
        affineTransVec (g₁.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) +
          affineLinearBlock (g₁.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) *ᵥ
            affineTransVec (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂)) := by
  have hb : ∀ j : Fin n, (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) j.castSucc =
    0 :=
    fun j ↦ by simpa [Fin.castSucc_ne_last] using mem_affineMatrixSubgroup_iff.mp g₂.2 j.castSucc
  have hl : (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) (Fin.last n) = 1 := by
    simpa using mem_affineMatrixSubgroup_iff.mp g₂.2 (Fin.last n)
  exact Prod.ext (Units.ext (affineLinearBlock_mul_of_last _ hb)) (affineTransVec_mul_of_last _ hl)

end BlockDecomposition

/-! ### 2. Affine Equivalences and Continuous Euclidean Action of `Aff_n` -/

namespace affineMatrixSubgroup
section AffineAction
variable {n : ℕ} {𝕂 : Type*}

/-- Canonical affine automorphism `(Fin n → 𝕂) ≃ᵃ[𝕂] (Fin n → 𝕂)` of `g ∈ Aff_n(𝕂)`. -/
@[expose] def toAffineEquiv [CommRing 𝕂] (g : affineMatrixSubgroup n 𝕂) :
    (Fin n → 𝕂) ≃ᵃ[𝕂] (Fin n → 𝕂) :=
  AffineEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (Matrix.mulVecLin (affineLinearBlockGL g : Matrix (Fin n) (Fin n) 𝕂))
      (Matrix.mulVecLin (Units.val (affineLinearBlockGL g)⁻¹))
      (LinearMap.ext fun v ↦ by
        change (affineLinearBlockGL g : Matrix (Fin n) (Fin n) 𝕂) *ᵥ
            (Units.val (affineLinearBlockGL g)⁻¹ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
      (LinearMap.ext fun v ↦ by
        change Units.val (affineLinearBlockGL g)⁻¹ *ᵥ
            ((affineLinearBlockGL g : Matrix (Fin n) (Fin n) 𝕂) *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]))
    0 (affineTransVec (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂))

@[simp, grind =] theorem toAffineEquiv_apply [CommRing 𝕂]
    (g : affineMatrixSubgroup n 𝕂) (v : Fin n → 𝕂) :
    toAffineEquiv g v =
      affineTransVec (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) +
        affineLinearBlock (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) *ᵥ v := by
  simp [toAffineEquiv, add_comm]

theorem toAffineEquiv_one [CommRing 𝕂] :
    toAffineEquiv (1 : affineMatrixSubgroup n 𝕂) = AffineEquiv.refl 𝕂 (Fin n → 𝕂) := by ext v; simp

theorem toAffineEquiv_mul [CommRing 𝕂] (g₁ g₂ : affineMatrixSubgroup n 𝕂) :
    toAffineEquiv (g₁ * g₂) = (toAffineEquiv g₂).trans (toAffineEquiv g₁) := by
  ext v; have hp := affineMatrixSubgroupEquivProd_mul g₁ g₂
  have hl : affineLinearBlock ((g₁ * g₂).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) =
      affineLinearBlock (g₁.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) *
        affineLinearBlock (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) :=
    congrArg (fun p ↦ (p.1 : Matrix (Fin n) (Fin n) 𝕂)) hp
  have hs := congrArg Prod.snd hp
  simp only [affineMatrixSubgroupEquivProd_snd] at hs
  simp only [toAffineEquiv_apply, AffineEquiv.trans_apply]
  rw [hs, hl, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

theorem toAffineEquiv_inv_apply [CommRing 𝕂]
    (g : affineMatrixSubgroup n 𝕂) (v : Fin n → 𝕂) :
    toAffineEquiv g⁻¹ v = (toAffineEquiv g).symm v := by
  have h : toAffineEquiv g (toAffineEquiv g⁻¹ v) = v := by
    have hm := congrFun (congrArg DFunLike.coe (toAffineEquiv_mul g g⁻¹)) v
    simpa [toAffineEquiv_one] using hm.symm
  exact (toAffineEquiv g).injective (h.trans ((toAffineEquiv g).apply_symm_apply v).symm)

/-- Standard affine action of `PaperLib.Matrix.affineMatrixSubgroup n ℝ` on
`EuclideanSpace ℝ (Fin n)`. -/
instance instMulActionEuclideanSpace :
    MulAction (affineMatrixSubgroup n ℝ) (EuclideanSpace ℝ (Fin n)) where
  smul g x := WithLp.toLp 2 (toAffineEquiv g (WithLp.ofLp x))
  one_smul x := by
    change WithLp.toLp 2 (toAffineEquiv (1 : affineMatrixSubgroup n ℝ) (WithLp.ofLp x)) = x
    rw [toAffineEquiv_one]; rfl
  mul_smul g₁ g₂ x := congrArg (WithLp.toLp 2)
    (congrFun (congrArg DFunLike.coe (toAffineEquiv_mul g₁ g₂)) (WithLp.ofLp x))

@[simp, grind =] theorem smul_apply (g : affineMatrixSubgroup n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    g • x = WithLp.toLp 2
      (affineTransVec (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) +
        affineLinearBlock (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ WithLp.ofLp x) := by
  change WithLp.toLp 2 (toAffineEquiv g (WithLp.ofLp x)) = _; rw [toAffineEquiv_apply]

theorem toAffineEquiv_mulVec_snoc [CommRing 𝕂] (g : affineMatrixSubgroup n 𝕂) (v : Fin n → 𝕂) :
    (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) *ᵥ Fin.snoc v 1 =
      Fin.snoc (toAffineEquiv g v) 1 := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · have hb := mem_affineMatrixSubgroup_iff.mp g.2
    have h0 : ∀ j : Fin n, (g.1 : Matrix _ _ 𝕂) (Fin.last n) j.castSucc = 0 := fun j ↦ by
      simpa [Fin.castSucc_ne_last] using hb j.castSucc
    have h1 : (g.1 : Matrix _ _ 𝕂) (Fin.last n) (Fin.last n) = 1 := by simpa using hb (Fin.last n)
    simp [h0, h1]
  · simp [toAffineEquiv_apply, Matrix.mulVec, dotProduct, add_comm]

@[simp, grind =] theorem hom_mulVec_snoc
    (g : affineMatrixSubgroup n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Fin.snoc (WithLp.ofLp x) 1 =
      Fin.snoc (WithLp.ofLp (g • x)) 1 :=
  toAffineEquiv_mulVec_snoc g (WithLp.ofLp x)

/-- Group homomorphism `Aff_n(ℝ) →* (EuclideanSpace ℝ (Fin n) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin n))`. -/
@[expose] noncomputable def toContinuousAffineEquiv (n : ℕ) :
    affineMatrixSubgroup n ℝ →* (EuclideanSpace ℝ (Fin n) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun g := let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toAffineEquiv
    (e.trans ((toAffineEquiv g).trans e.symm)).toContinuousAffineEquiv
  map_one' := ContinuousAffineEquiv.ext fun x ↦ by
    change WithLp.toLp 2 (toAffineEquiv (1 : affineMatrixSubgroup n ℝ) (WithLp.ofLp x)) = x
    simp [toAffineEquiv_one]
  map_mul' g₁ g₂ := ContinuousAffineEquiv.ext fun x ↦ by
    change WithLp.toLp 2 (toAffineEquiv (g₁ * g₂) (WithLp.ofLp x)) =
      WithLp.toLp 2 (toAffineEquiv g₁ (toAffineEquiv g₂ (WithLp.ofLp x)))
    rw [toAffineEquiv_mul, AffineEquiv.trans_apply]

@[simp, grind =] theorem toContinuousAffineEquiv_apply
    (g : affineMatrixSubgroup n ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    toContinuousAffineEquiv n g x = g • x := rfl

theorem toContinuousAffineEquiv_injective (n : ℕ) :
    Function.Injective (toContinuousAffineEquiv n) := by
  intro g₁ g₂ h
  have happly : ∀ v : Fin n → ℝ, toAffineEquiv g₁ v = toAffineEquiv g₂ v := fun v ↦ by
    simpa [toContinuousAffineEquiv_apply, smul_apply, toAffineEquiv_apply] using
      congrArg WithLp.ofLp (DFunLike.congr_fun h (WithLp.toLp 2 v))
  have hb : affineTransVec (g₁.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineTransVec (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    simpa [toAffineEquiv_apply] using happly 0
  have hA : affineLinearBlock (g₁.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineLinearBlock (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    ext i j; have hj := congrFun (happly (Pi.single j 1)) i; have h0 := congrFun (happly 0) i
    simp only [toAffineEquiv_apply, Pi.add_apply, Matrix.mulVec_single, op_smul_eq_smul,
      one_smul, Matrix.col_apply] at hj
    simp only [toAffineEquiv_apply, Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at h0
    linarith
  apply Subtype.ext; apply Units.ext
  rw [← affineMatrix_affineLinearBlock_affineTransVec (mem_affineMatrixSubgroup_iff.mp g₁.2),
    ← affineMatrix_affineLinearBlock_affineTransVec (mem_affineMatrixSubgroup_iff.mp g₂.2), hA, hb]

end AffineAction
end affineMatrixSubgroup

/-! ### 3. Lie Algebra $\mathfrak{aff}_n(\mathbb{R})$, Dimension, Velocity, and Smoothness -/

section LieAlgebraAndSmoothness
open scoped Matrix.Norms.Operator

private noncomputable def entryCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma entryCLM_apply {m : ℕ} (i j : Fin m) (M : Matrix (Fin m) (Fin m) ℝ) :
    entryCLM i j M = M i j := rfl

private noncomputable def blockCLM {n : ℕ} :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := affineLinearBlock, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma blockCLM_apply {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    blockCLM M = affineLinearBlock M := rfl

private lemma exp_smul_commute {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    NormedSpace.exp (t • X) * X = X * NormedSpace.exp (t • X) := by
  have hexp : ∀ s, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • X))
      (NormedSpace.exp (s • X) * X) s :=
    ((autonomous_matrix_ode_iff 1 X (fun r ↦ NormedSpace.exp (r • X))).mpr (fun _ ↦ by simp)).1
  have hC : (∀ s, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • X) * X)
      ((NormedSpace.exp (s • X) * X) * X) s) ∧ NormedSpace.exp ((0 : ℝ) • X) * X = X :=
    ⟨fun s ↦ (hexp s).mul_const X, by simp⟩
  simpa using (autonomous_matrix_ode_iff X X (fun r ↦ NormedSpace.exp (r • X) * X)).mp hC t

private lemma affineLinearBlock_exp_smul_eq {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (a : ℝ)
    (hrow : ∀ j, X (Fin.last n) j = 0) (hblk : affineLinearBlock X = a • 1) (t : ℝ) :
    affineLinearBlock (NormedSpace.exp (t • X)) = Real.exp (t * a) • 1 := by
  have hexp : ∀ s, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • X))
      (NormedSpace.exp (s • X) * X) s :=
    ((autonomous_matrix_ode_iff 1 X (fun r ↦ NormedSpace.exp (r • X))).mpr (fun _ ↦ by simp)).1
  have hB : (∀ s, HasDerivAt (fun r : ℝ ↦ affineLinearBlock (NormedSpace.exp (r • X)))
      (affineLinearBlock (NormedSpace.exp (s • X)) * (a • (1 : Matrix (Fin n) (Fin n) ℝ))) s) ∧
      affineLinearBlock (NormedSpace.exp ((0 : ℝ) • X)) = 1 := by
    refine ⟨fun s ↦ ?_, by simp⟩
    have h := blockCLM.hasFDerivAt.comp_hasDerivAt s (hexp s)
    change HasDerivAt (fun r : ℝ ↦ affineLinearBlock (NormedSpace.exp (r • X)))
      (affineLinearBlock (NormedSpace.exp (s • X) * X)) s at h
    rw [affineLinearBlock_mul_of_last _ fun j ↦ hrow j.castSucc, hblk] at h
    exact h
  have hD : (∀ s, HasDerivAt (fun r : ℝ ↦ Real.exp (r * a) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((Real.exp (s * a) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (a • 1)) s) ∧
      Real.exp ((0 : ℝ) * a) • (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    refine ⟨fun s ↦ ?_, by simp⟩
    have h := ((hasDerivAt_id s).mul_const a).exp.smul_const (1 : Matrix (Fin n) (Fin n) ℝ)
    refine h.congr_deriv ?_
    simp [smul_smul, mul_comm]
  exact ((autonomous_matrix_ode_iff 1 (a • 1) _).mp hB t).trans
    ((autonomous_matrix_ode_iff 1 (a • 1) _).mp hD t).symm

/-- Characterization of the Lie algebra $\mathfrak{aff}_n(\mathbb{R})$ by vanishing bottom row. -/
@[grind =] theorem mem_matrixLieSubmodule_affineMatrixSubgroup_iff {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    X ∈ matrixLieSubmodule (affineMatrixSubgroup n ℝ) ↔ ∀ j, X (Fin.last n) j = 0 := by
  constructor
  · intro hX j
    obtain ⟨γ, _, hmem, _, hderiv⟩ := mem_matrixLieSubmodule_iff_exists_hasDerivAt.mp hX
    have h1 := (entryCLM (Fin.last n) j).hasFDerivAt.comp_hasDerivAt 0 hderiv
    have hconst : entryCLM (Fin.last n) j ∘ γ = fun _ ↦ if j = Fin.last n then 1 else 0 := by
      funext t; obtain ⟨g, hg, hgt⟩ := hmem t
      dsimp [entryCLM]; rw [← hgt]; exact mem_affineMatrixSubgroup_iff.mp hg j
    exact h1.unique (by rw [hconst]; exact hasDerivAt_const 0 _)
  · intro hrow t; rw [mem_affineMatrixSubgroup_iff, coe_expGL]; intro j
    have hexp : ∀ s, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • X))
        (X * NormedSpace.exp (s • X)) s := fun s ↦ by
      rw [← exp_smul_commute X s]
      exact ((autonomous_matrix_ode_iff 1 X (fun r ↦ NormedSpace.exp (r • X))).mpr
        (fun _ ↦ by simp)).1 s
    have hzero : ∀ s, HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • X)) (Fin.last n) j) 0 s :=
      fun s ↦ by
        have h := (entryCLM (Fin.last n) j).hasFDerivAt.comp_hasDerivAt s (hexp s)
        change HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • X)) (Fin.last n) j)
          ((X * NormedSpace.exp (s • X)) (Fin.last n) j) s at h
        have hmul : (X * NormedSpace.exp (s • X)) (Fin.last n) j = 0 := by
          simp [Matrix.mul_apply, hrow]
        rwa [hmul] at h
    simpa [Matrix.one_apply, eq_comm] using is_const_of_deriv_eq_zero
      (fun s ↦ (hzero s).differentiableAt) (fun s ↦ (hzero s).deriv) t 0

/-- Standard basis elements `E_{i, j}` (`0 ≤ i < n`, `0 ≤ j ≤ n`) of
$\mathfrak{aff}_n(\mathbb{R})$. -/
@[expose] noncomputable def affineLieBasisMatrix (n : ℕ) (p : Fin n × Fin (n + 1)) :
    matrixLieSubmodule (affineMatrixSubgroup n ℝ) :=
  ⟨Matrix.single p.1.castSucc p.2 (1 : ℝ),
    mem_matrixLieSubmodule_affineMatrixSubgroup_iff.mpr fun j ↦ by simp [Fin.castSucc_ne_last p.1]⟩

@[simp, grind =] theorem coe_affineLieBasisMatrix (n : ℕ) (p : Fin n × Fin (n + 1)) :
    ((affineLieBasisMatrix n p : matrixLieSubmodule (affineMatrixSubgroup n ℝ)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = Matrix.single p.1.castSucc p.2 1 := rfl

private noncomputable def affineLieSubmoduleBasis (n : ℕ) :
    Module.Basis (Fin n × Fin (n + 1)) ℝ (matrixLieSubmodule (affineMatrixSubgroup n ℝ)) :=
  Module.Basis.mk (v := affineLieBasisMatrix n)
    (Fintype.linearIndependent_iff.mpr fun c hc p ↦ by
      have hp := congrArg (fun M : matrixLieSubmodule (affineMatrixSubgroup n ℝ) ↦
        (M.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) p.1.castSucc p.2) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, coe_affineLieBasisMatrix,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        Fin.castSucc_inj, ← Prod.ext_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ZeroMemClass.coe_zero, Matrix.zero_apply] at hp
      exact hp)
    (fun X _ ↦ by
      have hX : X = ∑ p : Fin n × Fin (n + 1), X.1 p.1.castSucc p.2 • affineLieBasisMatrix n p := by
        apply Subtype.ext; ext i j
        simp only [Submodule.coe_sum, Submodule.coe_smul, coe_affineLieBasisMatrix,
          Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [mem_matrixLieSubmodule_affineMatrixSubgroup_iff.mp X.2 j, Fin.castSucc_ne_last]
        · rw [Fintype.sum_prod_type]
          simp [Fin.castSucc_inj, ite_and]
      rw [hX]; exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,
        rfl⟩))

theorem finrank_matrixLieSubmodule_affineMatrixSubgroup (n : ℕ) :
    Module.finrank ℝ (matrixLieSubmodule (affineMatrixSubgroup n ℝ)) = n * (n + 1) := by
  rw [Module.finrank_eq_card_basis (affineLieSubmoduleBasis n), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

section LieModelEquiv
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] matrixGroupChartedSpace matrixGroupLieGroup

/-- Local `SeminormedAddCommGroup` shortcut on `matrixLieModel G`. -/
noncomputable local instance instSeminormedAddCommGroupMatrixLieModel
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℝ)) :
    SeminormedAddCommGroup (matrixLieModel G) :=
  inferInstance

/-- Local `NormedSpace ℝ` shortcut on `matrixLieModel G`. -/
noncomputable local instance instNormedSpaceMatrixLieModel
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℝ)) :
    NormedSpace ℝ (matrixLieModel G) :=
  inferInstance

private lemma injective_mvfderiv_coe_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℝ)) [IsMatrixLieGroup G] :
    Function.Injective (mvfderiv 𝓘(ℝ, matrixLieModel G)
      (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G)) := by
  rw [TauCeti.injective_mvfderiv_iff]
  have hcomp : mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ)
      ((Units.val : GL ι ℝ → Matrix ι ι ℝ) ∘ (Subtype.val : G → GL ι ℝ)) (1 : G) =
      (mfderiv 𝓘(ℝ, Matrix ι ι ℝ) 𝓘(ℝ, Matrix ι ι ℝ) Units.val (1 : GL ι ℝ)).comp
        (mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ) (Subtype.val : G → GL ι ℝ) (1 : G)) :=
    mfderiv_comp (1 : G)
      ((Units.contMDiff_val (𝕜 := ℝ) (R := Matrix ι ι ℝ) (n := ∞)
        (1 : GL ι ℝ)).mdifferentiableAt (by simp))
      (((matrixEmbeddedLieData G).contMDiff_subtypeVal (1 : G)).mdifferentiableAt (by simp))
  change Function.Injective (mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ)
    ((Units.val : GL ι ℝ → Matrix ι ι ℝ) ∘ (Subtype.val : G → GL ι ℝ)) (1 : G))
  rw [hcomp, ContinuousLinearMap.coe_comp]
  refine Function.Injective.comp ?_
    ((matrixEmbeddedLieData G).injective_mfderiv_subtypeVal (1 : G))
  have hext : (Units.val : GL ι ℝ → Matrix ι ι ℝ) = extChartAt 𝓘(ℝ, Matrix ι ι ℝ) (1 : GL ι ℝ) := by
    funext u; simp [extChartAt]
  rw [hext, mfderiv_extChartAt_self]
  exact fun _ _ h ↦ h

private lemma mvfderiv_coe_one_mem_matrixLieSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℝ)) [IsMatrixLieGroup G] (v : matrixLieModel G) :
    mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G) v ∈
      matrixLieSubmodule G := by
  let _ : CompleteSpace (matrixLieModel G) := FiniteDimensional.completeSpace ℝ (matrixLieModel G)
  let _ : LieGroup 𝓘(ℝ, matrixLieModel G) (minSmoothness ℝ 3) G :=
    LieGroup.minSmoothness_of_isRCLikeNormedField
  let _ : T2Space G := (𝓘(ℝ, matrixLieModel G)).t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold 𝓘(ℝ, matrixLieModel G) G := ContMDiffMul.boundarylessManifold
  let ιG : G → Matrix ι ι ℝ := fun x ↦ (x.1 : Matrix ι ι ℝ)
  let η : ℝ → G := mulInvariantIntegralCurve (I := 𝓘(ℝ, matrixLieModel G)) (G := G) v (1 : G)
  have hη0 : η 0 = 1 := mulInvariantIntegralCurve_zero v (1 : G)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ((η s).1 : Matrix ι ι ℝ))
      (mvfderiv 𝓘(ℝ, matrixLieModel G) ιG (η t) (mulInvariantVectorField v (η t))) t := by
    intro t
    have hι : MDifferentiableAt 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ) ιG (η t) :=
      ((contMDiff_coe_matrixLieGroup G (n := ⊤)) (η t)).mdifferentiableAt (by simp)
    exact TauCeti.Manifold.hasDerivAt_comp_curve hι
      (isMIntegralCurve_mulInvariantIntegralCurve v (1 : G) t)
  refine mem_matrixLieSubmodule_iff_exists_hasDerivAt.mpr
    ⟨fun s : ℝ ↦ ((η s).1 : Matrix ι ι ℝ), fun t ↦ (hderiv t).differentiableAt,
      fun t ↦ ⟨(η t).1, (η t).2, rfl⟩,
      by simp [hη0], ?_⟩
  have h0 := hderiv 0
  rw [hη0, mulInvariantVectorField_one v] at h0
  exact h0

private noncomputable def mvfderivCoeOneLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℝ)) [IsMatrixLieGroup G] :
    matrixLieModel G →ₗ[ℝ] matrixLieSubmodule G where
  toFun v := ⟨mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G) v,
    mvfderiv_coe_one_mem_matrixLieSubmodule G v⟩
  map_add' u v := Subtype.ext
    ((mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G)).map_add u v)
  map_smul' c u := Subtype.ext
    ((mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G)).map_smul c u)

/-- Linear equivalence
`PaperLib.Matrix.matrixLieModel G ≃ₗ[ℝ] PaperLib.Matrix.matrixLieSubmodule G`. -/
noncomputable def matrixLieModelEquivSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℝ)) [IsMatrixLieGroup G] : matrixLieModel G ≃ₗ[ℝ] matrixLieSubmodule G :=
  LinearEquiv.ofBijective (mvfderivCoeOneLinear G)
    ⟨fun u v h ↦ injective_mvfderiv_coe_one G (congrArg Subtype.val h),
     fun X ↦ ⟨(leftInvariantGlobalFlow G X).intrinsicVectorField (1 : G), Subtype.ext <| by
       change mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G)
         ((leftInvariantGlobalFlow G X).intrinsicVectorField (1 : G)) = X.1
       rw [(leftInvariantGlobalFlow G X).mvfderiv_coe_intrinsicVectorField (1 : G),
         matrixVectorField_leftInvariantGlobalFlow_one]⟩⟩

end LieModelEquiv

/-- Real dimension `dim aff_n(ℝ) = n * (n + 1)` of Cartan's Lie-group model `matrixLieModel`. -/
theorem finrank_matrixLieModel_affineMatrixSubgroup (n : ℕ) :
    Module.finrank ℝ (matrixLieModel (affineMatrixSubgroup n ℝ)) = n * (n + 1) := by
  rw [(matrixLieModelEquivSubmodule (affineMatrixSubgroup n ℝ)).finrank_eq,
    finrank_matrixLieSubmodule_affineMatrixSubgroup n]

private lemma contDiff_affineActionVec (n : ℕ) :
    ContDiff ℝ ∞ (fun q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × (Fin n → ℝ) ↦
      affineTransVec q.1 + affineLinearBlock q.1 *ᵥ q.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have ht : ContDiff ℝ ∞ (fun q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × (Fin n → ℝ) ↦
      entryCLM i.castSucc (Fin.last n) q.1) :=
    (entryCLM i.castSucc (Fin.last n)).contDiff.comp contDiff_fst
  have hl : ContDiff ℝ ∞ (fun q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × (Fin n → ℝ) ↦
      ∑ j : Fin n, entryCLM i.castSucc j.castSucc q.1 * q.2 j) :=
    ContDiff.sum fun j _ ↦ ((entryCLM i.castSucc j.castSucc).contDiff.comp contDiff_fst).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.comp contDiff_snd)
  simpa [Matrix.mulVec, dotProduct] using ht.add hl

end LieAlgebraAndSmoothness

section ManifoldVelocityAndAction
open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] matrixGroupChartedSpace matrixGroupLieGroup

local instance instIsManifoldMatrixLieGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (GL ι ℝ)} [IsMatrixLieGroup G] (n : ℕ∞) :
    IsManifold 𝓘(ℝ, matrixLieModel G) n G :=
  IsManifold.of_le (m := (n : ℕ∞ω)) (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- Smoothness of the exponential one-parameter curve `t ↦ expGL (t • X)` into `G`. -/
theorem contMDiff_expGL_smul {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]
    {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G] (X : matrixLieSubmodule G) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, matrixLieModel G) ∞
      (fun t : ℝ ↦ (⟨expGL (t • X.1), mem_matrixLieSubmodule_iff.mp X.2 t⟩ : G)) := by
  rw [contMDiff_curve_iff_contDiff_coe_matrix]
  simpa [matrixOneParameterSubgroup_apply] using
    contDiff_coe_oneParameterSubgroup (matrixOneParameterSubgroup G X)

/-- Pushing the velocity of `γ : ℝ → G` forward along `G → Matrix ι ι ℝ` gives its derivative. -/
theorem mfderiv_coe_curveVelocity_eq_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (GL ι ℝ)} [IsMatrixLieGroup G] {γ : ℝ → G} {t : ℝ} {V : Matrix ι ι ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, matrixLieModel G) γ t)
    (hderiv : HasDerivAt (fun s : ℝ ↦ ((γ s).1 : Matrix ι ι ℝ)) V t) :
    mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ)
      (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (γ t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, matrixLieModel G) γ t) = V := by
  let ιG : G → Matrix ι ι ℝ := fun x ↦ (x.1 : Matrix ι ι ℝ)
  have hι : MDifferentiableAt 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ) ιG (γ t) :=
    ((contMDiff_coe_matrixLieGroup G (n := ⊤)) (γ t)).mdifferentiableAt (by simp)
  exact (TauCeti.Manifold.hasDerivAt_comp_curve hι
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).unique hderiv

@[simp] theorem coe_matrixLieModelEquivSubmodule_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℝ)) [IsMatrixLieGroup G] (v : matrixLieModel G) :
    ((matrixLieModelEquivSubmodule G v : matrixLieSubmodule G) : Matrix ι ι ℝ) =
      mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G) v := by
  simp [matrixLieModelEquivSubmodule, mvfderivCoeOneLinear]

/-- Under `matrixLieModelEquivSubmodule`, the initial velocity of a curve `γ : ℝ → G` with `γ 0 = 1`
recovers the ambient matrix derivative at `0`. -/
theorem matrixLieModelEquivSubmodule_curveVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (GL ι ℝ)} [IsMatrixLieGroup G] {γ : ℝ → G} {V : Matrix ι ι ℝ}
    (h0 : γ 0 = 1) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, matrixLieModel G) γ 0)
    (hderiv : HasDerivAt (fun s : ℝ ↦ ((γ s).1 : Matrix ι ι ℝ)) V 0) :
    ((matrixLieModelEquivSubmodule G
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, matrixLieModel G) γ 0) : matrixLieSubmodule G) :
      Matrix ι ι ℝ) = V := by
  let v : matrixLieModel G := TauCeti.Manifold.curveVelocity 𝓘(ℝ, matrixLieModel G) γ 0
  change ((matrixLieModelEquivSubmodule G v : matrixLieSubmodule G) : Matrix ι ι ℝ) = V
  rw [coe_matrixLieModelEquivSubmodule_apply]
  have h1 : mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ)
      (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (γ 0) v = V :=
    mfderiv_coe_curveVelocity_eq_of_hasDerivAt hγ hderiv
  have h2 : mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ)
      (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (γ 0) v =
      mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : Matrix ι ι ℝ)) (1 : G) v :=
    congrArg (fun x : G ↦ mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix ι ι ℝ)
      (fun y : G ↦ (y.1 : Matrix ι ι ℝ)) x v) h0
  exact h2.symm.trans h1

/-- Joint `C^∞` smoothness of the affine action `(g, x) ↦ g • x` on `Aff_n(ℝ) × ℝ^n`. -/
theorem contMDiff_affineMatrixSubgroup_smul (n : ℕ) :
    ContMDiff (𝓘(ℝ, matrixLieModel (affineMatrixSubgroup n ℝ)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p : affineMatrixSubgroup n ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1 • p.2) := by
  let eLp := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv
  have hcomp : ContMDiff (𝓘(ℝ, matrixLieModel (affineMatrixSubgroup n ℝ)).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p : affineMatrixSubgroup n ℝ × EuclideanSpace ℝ (Fin n) ↦
        eLp.symm (affineTransVec (p.1.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) +
          affineLinearBlock (p.1.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ eLp p.2)) :=
    eLp.symm.contDiff.contMDiff.comp <| (contDiff_affineActionVec n).contMDiff.comp <|
      ((contMDiff_coe_matrixLieGroup (affineMatrixSubgroup n ℝ) (n := ⊤)).comp
        contMDiff_fst).prodMk_space (eLp.contDiff.contMDiff.comp contMDiff_snd)
  exact hcomp.congr fun p ↦ by simp [affineMatrixSubgroup.smul_apply, eLp]

/-- For fixed `x : EuclideanSpace ℝ (Fin n)`, the map `g ↦ g⁻¹ • x` is `C^∞`. -/
theorem contMDiff_affineMatrixSubgroup_inv_smul (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ContMDiff 𝓘(ℝ, matrixLieModel (affineMatrixSubgroup n ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun g : affineMatrixSubgroup n ℝ ↦ g⁻¹ • x) := by
  let G := affineMatrixSubgroup n ℝ
  have hinvM : ContMDiff 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∞
      (fun g : G ↦ ((g⁻¹ : G).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
    have hGL : ContMDiff 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∞
        (fun u : GL (Fin (n + 1)) ℝ ↦ ((u⁻¹ : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
      (Units.contMDiff_val (𝕜 := ℝ) (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).comp
        (contMDiff_inv 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∞)
    exact hGL.comp (matrixEmbeddedLieData G).contMDiff_subtypeVal
  let eLp := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv
  have hcomp : ContMDiff 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun g : G ↦ eLp.symm (affineTransVec ((g⁻¹).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) +
        affineLinearBlock ((g⁻¹).1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ eLp x)) :=
    eLp.symm.contDiff.contMDiff.comp <| (contDiff_affineActionVec n).contMDiff.comp <|
      hinvM.prodMk_space contMDiff_const
  exact hcomp.congr fun g ↦ by simp [affineMatrixSubgroup.smul_apply, eLp]

end ManifoldVelocityAndAction

/-! ### 4. Translation Subgroup and Positive Homothety-Translation Subgroup -/

section SubgroupsOfAff

/-- Translation subgroup `T_n(𝕂) ≤ Aff_n(𝕂)` with linear block `1`. -/
@[expose] def translationMatrixSubgroup (n : ℕ) (𝕂 : Type*) [CommRing 𝕂] :
    Subgroup (GL (Fin (n + 1)) 𝕂) where
  carrier := {g | g ∈ affineMatrixSubgroup n 𝕂 ∧
    affineLinearBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) = 1}
  one_mem' := ⟨(affineMatrixSubgroup n 𝕂).one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨(affineMatrixSubgroup n 𝕂).mul_mem ha.1 hb.1, by
    have hb0 : ∀ j : Fin n, (b : Matrix _ _ 𝕂) (Fin.last n) j.castSucc = 0 := fun j ↦ by
      simpa [Fin.castSucc_ne_last] using mem_affineMatrixSubgroup_iff.mp hb.1 j.castSucc
    rw [Units.val_mul, affineLinearBlock_mul_of_last _ hb0, ha.2, hb.2, Matrix.mul_one]⟩
  inv_mem' {a} ha := ⟨(affineMatrixSubgroup n 𝕂).inv_mem ha.1, by
    have ha0 : ∀ j : Fin n, (a : Matrix _ _ 𝕂) (Fin.last n) j.castSucc = 0 := fun j ↦ by
      simpa [Fin.castSucc_ne_last] using mem_affineMatrixSubgroup_iff.mp ha.1 j.castSucc
    have h1 : affineLinearBlock (Units.val a⁻¹ * (a : Matrix _ _ 𝕂)) = affineLinearBlock 1 := by
      rw [a.inv_mul]
    rwa [affineLinearBlock_mul_of_last _ ha0, ha.2, Matrix.mul_one, affineLinearBlock_one] at h1⟩

@[simp, grind =] theorem mem_translationMatrixSubgroup_iff {n : ℕ} {𝕂 : Type*} [CommRing 𝕂]
    {g : GL (Fin (n + 1)) 𝕂} :
    g ∈ translationMatrixSubgroup n 𝕂 ↔
      g ∈ affineMatrixSubgroup n 𝕂 ∧
        affineLinearBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) = 1 := Iff.rfl

theorem translationMatrixSubgroup_le_affineMatrixSubgroup (n : ℕ) (𝕂 : Type*) [CommRing 𝕂] :
    translationMatrixSubgroup n 𝕂 ≤ affineMatrixSubgroup n 𝕂 := fun _ h ↦ h.1

theorem translationMatrixSubgroup_comm {n : ℕ} {𝕂 : Type*} [CommRing 𝕂]
    (g₁ g₂ : translationMatrixSubgroup n 𝕂) : g₁ * g₂ = g₂ * g₁ := by
  apply Subtype.ext; apply Units.ext
  have h1 := mem_translationMatrixSubgroup_iff.mp g₁.2
  have h2 := mem_translationMatrixSubgroup_iff.mp g₂.2
  have hm1 := affineMatrix_affineLinearBlock_affineTransVec (mem_affineMatrixSubgroup_iff.mp h1.1)
  have hm2 := affineMatrix_affineLinearBlock_affineTransVec (mem_affineMatrixSubgroup_iff.mp h2.1)
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [← hm1, ← hm2, h1.2, h2.2, affineMatrix_mul, affineMatrix_mul]
  simp only [Matrix.one_mulVec]
  have hadd : affineTransVec (g₁.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) +
      affineTransVec (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) =
      affineTransVec (g₂.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) +
      affineTransVec (g₁.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) := add_comm _ _
  rw [hadd]

instance instIsMatrixLieGroupTranslation (n : ℕ) (𝕂 : Type*) [RCLike 𝕂] :
    IsMatrixLieGroup (translationMatrixSubgroup n 𝕂) := by
  refine ⟨?_⟩
  rw [show (translationMatrixSubgroup n 𝕂 : Set (GL (Fin (n + 1)) 𝕂)) =
    (affineMatrixSubgroup n 𝕂 : Set (GL (Fin (n + 1)) 𝕂)) ∩
      ⋂ p : Fin n × Fin n, {g : GL (Fin (n + 1)) 𝕂 |
        (g : Matrix _ _ 𝕂) p.1.castSucc p.2.castSucc = (1 : Matrix (Fin n) (Fin n) 𝕂) p.1 p.2} by
    ext g; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_translationMatrixSubgroup_iff]
    exact and_congr_right fun _ ↦
      ⟨fun h p ↦ by simp [← h], fun h ↦ by ext i j; exact h (i, j)⟩]
  exact IsMatrixLieGroup.isClosed.inter <| isClosed_iInter fun p ↦
    isClosed_eq (Units.continuous_val.matrix_elem p.1.castSucc p.2.castSucc) continuous_const

section LieSubgroupsCalc
open scoped Matrix.Norms.Operator

@[grind =] theorem mem_matrixLieSubmodule_translationMatrixSubgroup_iff {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    X ∈ matrixLieSubmodule (translationMatrixSubgroup n ℝ) ↔
      (∀ j : Fin (n + 1), X (Fin.last n) j = 0) ∧ affineLinearBlock X = 0 := by
  constructor
  · intro hX
    refine ⟨mem_matrixLieSubmodule_affineMatrixSubgroup_iff.mp
      (fun t ↦ (mem_translationMatrixSubgroup_iff.mp (hX t)).1), ?_⟩
    obtain ⟨γ, _, hmem, _, hderiv⟩ := mem_matrixLieSubmodule_iff_exists_hasDerivAt.mp hX
    have hconst : blockCLM ∘ γ = fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) := by
      funext t; obtain ⟨g, hg, hgt⟩ := hmem t
      dsimp [blockCLM]; rw [← hgt]; exact (mem_translationMatrixSubgroup_iff.mp hg).2
    exact (blockCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv).unique
      (by rw [hconst]; exact hasDerivAt_const 0 _)
  · rintro ⟨hrow, hblk⟩ t
    exact ⟨mem_matrixLieSubmodule_affineMatrixSubgroup_iff.mpr hrow t,
      by simpa [coe_expGL] using affineLinearBlock_exp_smul_eq 0 hrow (by simpa using hblk) t⟩

private noncomputable def translationLieBasis (n : ℕ) :
    Module.Basis (Fin n) ℝ (matrixLieSubmodule (translationMatrixSubgroup n ℝ)) :=
  let v : Fin n → matrixLieSubmodule (translationMatrixSubgroup n ℝ) := fun i ↦
    ⟨Matrix.single i.castSucc (Fin.last n) (1 : ℝ),
      mem_matrixLieSubmodule_translationMatrixSubgroup_iff.mpr
        ⟨fun j ↦ by simp [Fin.castSucc_ne_last i],
          by ext a b; simp [(Fin.castSucc_ne_last b).symm]⟩⟩
  Module.Basis.mk (v := v)
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hi := congrArg (fun M : matrixLieSubmodule (translationMatrixSubgroup n ℝ) ↦
        (M.1 : Matrix _ _ ℝ) i.castSucc (Fin.last n)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, v] at hi
      simpa [Fin.castSucc_inj] using hi)
    (fun X _ ↦ by
      obtain ⟨hrow, hblk⟩ := mem_matrixLieSubmodule_translationMatrixSubgroup_iff.mp X.2
      have hX : X = ∑ i : Fin n, X.1 i.castSucc (Fin.last n) • v i := by
        apply Subtype.ext; ext a b
        simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.single_apply, smul_eq_mul, v]
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [hrow]
        · simp [hrow]
        · simp [Fin.castSucc_inj]
        · have hab : X.1 a'.castSucc b'.castSucc = 0 := by
            simpa using congrFun (congrFun hblk a') b'
          simp [hab, (Fin.castSucc_ne_last b').symm]
      rw [hX]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,
        rfl⟩))

theorem finrank_matrixLieModel_translationMatrixSubgroup (n : ℕ) :
    Module.finrank ℝ (matrixLieModel (translationMatrixSubgroup n ℝ)) = n := by
  rw [(matrixLieModelEquivSubmodule (translationMatrixSubgroup n ℝ)).finrank_eq,
    Module.finrank_eq_card_basis (translationLieBasis n), Fintype.card_fin]

/-- Positive homothety-translation subgroup `H_n^+(𝕂) ≤ Aff_n(𝕂)` with linear block `c • 1`. -/
@[expose] def homothetyTranslationSubgroup (n : ℕ) (𝕂 : Type*)
    [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] :
    Subgroup (GL (Fin (n + 1)) 𝕂) where
  carrier := {g | g ∈ affineMatrixSubgroup n 𝕂 ∧
    ∃ c : 𝕂, 0 < c ∧ affineLinearBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) = c • 1}
  one_mem' := ⟨(affineMatrixSubgroup n 𝕂).one_mem, 1, zero_lt_one, by simp⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨haA, c₁, hc₁, haB⟩; rcases hb with ⟨hbA, c₂, hc₂, hbB⟩
    refine ⟨(affineMatrixSubgroup n 𝕂).mul_mem haA hbA, c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
    have hb0 : ∀ j : Fin n, (b : Matrix _ _ 𝕂) (Fin.last n) j.castSucc = 0 := fun j ↦ by
      simpa [Fin.castSucc_ne_last] using mem_affineMatrixSubgroup_iff.mp hbA j.castSucc
    rw [Units.val_mul, affineLinearBlock_mul_of_last _ hb0, haB, hbB]
    simp [smul_smul, mul_comm]
  inv_mem' {a} ha := by
    rcases ha with ⟨haA, c, hc, haB⟩
    refine ⟨(affineMatrixSubgroup n 𝕂).inv_mem haA, c⁻¹, inv_pos.mpr hc, ?_⟩
    have ha0 : ∀ j : Fin n, (a : Matrix _ _ 𝕂) (Fin.last n) j.castSucc = 0 := fun j ↦ by
      simpa [Fin.castSucc_ne_last] using mem_affineMatrixSubgroup_iff.mp haA j.castSucc
    have h1 : affineLinearBlock (Units.val a⁻¹ * (a : Matrix _ _ 𝕂)) = 1 := by
      rw [a.inv_mul, affineLinearBlock_one]
    rw [affineLinearBlock_mul_of_last _ ha0, haB, Matrix.mul_smul, Matrix.mul_one] at h1
    calc affineLinearBlock (Units.val a⁻¹)
      _ = c⁻¹ • (c • affineLinearBlock (Units.val a⁻¹)) := by rw [inv_smul_smul₀ hc.ne']
      _ = c⁻¹ • 1 := by rw [h1]

@[simp, grind =] theorem mem_homothetyTranslationSubgroup_iff {n : ℕ} {𝕂 : Type*}
    [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {g : GL (Fin (n + 1)) 𝕂} :
    g ∈ homothetyTranslationSubgroup n 𝕂 ↔
      g ∈ affineMatrixSubgroup n 𝕂 ∧
        ∃ c : 𝕂, 0 < c ∧ affineLinearBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) = c • 1 :=
  Iff.rfl

theorem homothetyTranslationSubgroup_le_affineMatrixSubgroup (n : ℕ) (𝕂 : Type*)
    [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] :
    homothetyTranslationSubgroup n 𝕂 ≤ affineMatrixSubgroup n 𝕂 := fun _ h ↦ h.1

theorem translationMatrixSubgroup_le_homothetyTranslationSubgroup (n : ℕ) (𝕂 : Type*)
    [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] :
    translationMatrixSubgroup n 𝕂 ≤ homothetyTranslationSubgroup n 𝕂 :=
  fun _ h ↦ ⟨h.1, 1, zero_lt_one, by simp [h.2]⟩

instance instIsMatrixLieGroupHomothetyTranslation (n : ℕ) :
    IsMatrixLieGroup (homothetyTranslationSubgroup n ℝ) := by
  refine ⟨?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : (homothetyTranslationSubgroup 0 ℝ : Set (GL (Fin 1) ℝ)) = {1} := by
      ext g; simp only [SetLike.mem_coe, mem_homothetyTranslationSubgroup_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hg, _⟩ ↦ Units.ext (by
        ext i j; fin_cases i; fin_cases j; dsimp
        simpa using mem_affineMatrixSubgroup_iff.mp hg 0),
        fun h ↦ h ▸ ⟨(affineMatrixSubgroup 0 ℝ).one_mem, 1, zero_lt_one, by simp⟩⟩
    rw [hbot]; exact isClosed_singleton
  · let i₀ : Fin n := ⟨0, hn⟩
    have hset : (homothetyTranslationSubgroup n ℝ : Set (GL (Fin (n + 1)) ℝ)) =
        (affineMatrixSubgroup n ℝ : Set (GL (Fin (n + 1)) ℝ)) ∩
        (⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {g : GL (Fin (n + 1)) ℝ |
          (g : Matrix _ _ ℝ) p.1.1.castSucc p.1.2.castSucc = 0}) ∩
        (⋂ i : Fin n, {g : GL (Fin (n + 1)) ℝ |
          (g : Matrix _ _ ℝ) i.castSucc i.castSucc =
            (g : Matrix _ _ ℝ) i₀.castSucc i₀.castSucc}) ∩
        {g : GL (Fin (n + 1)) ℝ | 0 ≤ (g : Matrix _ _ ℝ) i₀.castSucc i₀.castSucc} := by
      ext g; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe,
        mem_homothetyTranslationSubgroup_iff, Subtype.forall, Prod.forall]
      refine ⟨fun ⟨hg, c, hc, hblk⟩ ↦ ?_, fun ⟨⟨⟨hg, hoff⟩, hdiag⟩, hnn⟩ ↦ ?_⟩
      · have hd (i : Fin n) : (g : Matrix _ _ ℝ) i.castSucc i.castSucc = c := by
          simpa using congrFun (congrFun hblk i) i
        exact ⟨⟨⟨hg, fun i j hij ↦ by simpa [hij] using congrFun (congrFun hblk i) j⟩,
          fun i ↦ by rw [hd i, hd i₀]⟩, (hd i₀).symm ▸ hc.le⟩
      · let c := (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i₀.castSucc i₀.castSucc
        have hblk : affineLinearBlock (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = c • 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; exact (hdiag i).trans (by simp [c])
          · simp [hoff i j hij, hij]
        have hdet : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = c ^ n := by
          rw [← affineMatrix_affineLinearBlock_affineTransVec (mem_affineMatrixSubgroup_iff.mp hg),
            det_affineMatrix, hblk, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
        have hu : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
        exact ⟨hg, c, lt_of_le_of_ne hnn fun hc0 ↦ hu (by rw [hdet, ← hc0, zero_pow hn.ne']), hblk⟩
    rw [hset]
    have hc (i j : Fin (n + 1)) : Continuous fun g : GL (Fin (n + 1)) ℝ ↦
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := Units.continuous_val.matrix_elem i j
    exact ((IsMatrixLieGroup.isClosed.inter (isClosed_iInter
      fun (p : {p : Fin n × Fin n // p.1 ≠ p.2}) ↦
        isClosed_eq (hc p.1.1.castSucc p.1.2.castSucc) continuous_const)).inter
      (isClosed_iInter fun (i : Fin n) ↦
        isClosed_eq (hc i.castSucc i.castSucc) (hc i₀.castSucc i₀.castSucc))).inter
      (isClosed_le continuous_const (hc i₀.castSucc i₀.castSucc))

@[grind =] theorem mem_matrixLieSubmodule_homothetyTranslationSubgroup_iff {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    X ∈ matrixLieSubmodule (homothetyTranslationSubgroup n ℝ) ↔
      (∀ j : Fin (n + 1), X (Fin.last n) j = 0) ∧ ∃ a : ℝ, affineLinearBlock X = a • 1 := by
  constructor
  · intro hX
    have hrow := mem_matrixLieSubmodule_affineMatrixSubgroup_iff.mp
      (fun t ↦ (mem_homothetyTranslationSubgroup_iff.mp (hX t)).1)
    refine ⟨hrow, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by ext i; exact Fin.elim0 i⟩
    · let i₀ : Fin n := ⟨0, hn⟩
      let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        blockCLM - (entryCLM i₀.castSucc i₀.castSucc).smulRight (1 : Matrix (Fin n) (Fin n) ℝ)
      obtain ⟨γ, _, hmem, _, hderiv⟩ := mem_matrixLieSubmodule_iff_exists_hasDerivAt.mp hX
      have hconst : S ∘ γ = 0 := by
        funext t; obtain ⟨g, hg, hgt⟩ := hmem t
        obtain ⟨_, c, _, hblk⟩ := mem_homothetyTranslationSubgroup_iff.mp hg
        have hc : (g : Matrix _ _ ℝ) i₀.castSucc i₀.castSucc = c := by
          simpa using congrFun (congrFun hblk i₀) i₀
        change blockCLM (γ t) - entryCLM i₀.castSucc i₀.castSucc (γ t) • 1 = 0
        rw [← hgt, blockCLM_apply, entryCLM_apply, hblk, hc, sub_self]
      have h0 : S X = 0 := (S.hasFDerivAt.comp_hasDerivAt 0 hderiv).unique
        (by rw [hconst]; exact hasDerivAt_const 0 _)
      refine ⟨X i₀.castSucc i₀.castSucc, sub_eq_zero.mp ?_⟩
      simpa [S] using h0
  · rintro ⟨hrow, a, hblk⟩ t
    exact ⟨mem_matrixLieSubmodule_affineMatrixSubgroup_iff.mpr hrow t, Real.exp (t * a),
      Real.exp_pos _, by simpa [coe_expGL] using affineLinearBlock_exp_smul_eq a hrow hblk t⟩

private noncomputable def homothetyTranslationBasis {n : ℕ} (hn : 0 < n) :
    Module.Basis (Unit ⊕ Fin n) ℝ (matrixLieSubmodule (homothetyTranslationSubgroup n ℝ)) :=
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ if i.val < n ∧ i = j then 1 else 0
  let v : (Unit ⊕ Fin n) → matrixLieSubmodule (homothetyTranslationSubgroup n ℝ)
    | Sum.inl () => ⟨D, mem_matrixLieSubmodule_homothetyTranslationSubgroup_iff.mpr
        ⟨fun j ↦ by simp [D], 1, by ext i j; by_cases hij : i = j <;> simp [D, i.isLt, hij]⟩⟩
    | Sum.inr i => ⟨Matrix.single i.castSucc (Fin.last n) 1,
        mem_matrixLieSubmodule_homothetyTranslationSubgroup_iff.mpr
          ⟨fun j ↦ by simp [Fin.castSucc_ne_last i],
            0, by ext a b; simp [(Fin.castSucc_ne_last b).symm]⟩⟩
  Module.Basis.mk (v := v)
    (Fintype.linearIndependent_iff.mpr fun c hc s ↦ by
      cases s with
      | inl u =>
        cases u
        have h0 := congrArg (fun M : matrixLieSubmodule (homothetyTranslationSubgroup n ℝ) ↦
          (M.1 : Matrix _ _ ℝ) (⟨0, hn⟩ : Fin n).castSucc (⟨0, hn⟩ : Fin n).castSucc) hc
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, Submodule.coe_add, Submodule.coe_sum,
          Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          ZeroMemClass.coe_zero, Matrix.zero_apply, v, D, Matrix.of_apply, Fin.val_castSucc, hn,
          and_self, ↓reduceIte, smul_eq_mul, mul_one, Matrix.single_apply, Fin.castSucc_inj,
          (Fin.castSucc_ne_last (⟨0, hn⟩ : Fin n)).symm, and_false, mul_zero,
          Finset.sum_const_zero, add_zero] at h0
        exact h0
      | inr i =>
        have hi := congrArg (fun M : matrixLieSubmodule (homothetyTranslationSubgroup n ℝ) ↦
          (M.1 : Matrix _ _ ℝ) i.castSucc (Fin.last n)) hc
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, Submodule.coe_add, Submodule.coe_sum,
          Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          ZeroMemClass.coe_zero, Matrix.zero_apply, v, D, Matrix.of_apply, Fin.val_castSucc,
          i.isLt, Fin.castSucc_ne_last, and_false, ↓reduceIte, smul_eq_mul, mul_zero,
          Matrix.single_apply, Fin.castSucc_inj, and_true, mul_ite, mul_one, Finset.sum_ite_eq',
          Finset.mem_univ, zero_add] at hi
        exact hi)
    (fun X _ ↦ by
      obtain ⟨hrow, a, hblk⟩ := mem_matrixLieSubmodule_homothetyTranslationSubgroup_iff.mp X.2
      have hX : X = a • v (Sum.inl ()) +
        ∑ i : Fin n, X.1 i.castSucc (Fin.last n) • v (Sum.inr i) := by
        apply Subtype.ext; ext p q
        simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Matrix.add_apply,
          Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, v]
        refine Fin.lastCases ?_ (fun p' ↦ ?_) p <;> refine Fin.lastCases ?_ (fun q' ↦ ?_) q
        · simp [hrow, D]
        · simp [hrow, D]
        · simp [D, Fin.castSucc_inj, Fin.castSucc_ne_last]
        · have hpq := congrFun (congrFun hblk p') q'
          by_cases h : p' = q'
          · subst h; simp [D, p'.isLt, (Fin.castSucc_ne_last p').symm,
              show X.1 p'.castSucc p'.castSucc = a by simpa using hpq]
          · simp [D, Fin.castSucc_inj, (Fin.castSucc_ne_last q').symm, h,
              show X.1 p'.castSucc q'.castSucc = 0 by simpa [h] using hpq]
      rw [hX]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (),
        rfl⟩))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i,
          rfl⟩)))

theorem finrank_matrixLieModel_homothetyTranslationSubgroup (n : ℕ) :
    Module.finrank ℝ (matrixLieModel (homothetyTranslationSubgroup n ℝ)) =
      if n = 0 then 0 else n + 1 := by
  rw [(matrixLieModelEquivSubmodule (homothetyTranslationSubgroup n ℝ)).finrank_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, Module.finrank_zero_iff]
    refine ⟨fun X Y ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
    fin_cases i; fin_cases j
    change (X.1 : Matrix (Fin 1) (Fin 1) ℝ) (Fin.last 0) 0 =
      (Y.1 : Matrix (Fin 1) (Fin 1) ℝ) (Fin.last 0) 0
    rw [(mem_matrixLieSubmodule_homothetyTranslationSubgroup_iff.mp X.2).1 0,
      (mem_matrixLieSubmodule_homothetyTranslationSubgroup_iff.mp Y.2).1 0]
  · simp only [hn.ne', ↓reduceIte]
    rw [Module.finrank_eq_card_basis (homothetyTranslationBasis hn), Fintype.card_sum,
      Fintype.card_unique, Fintype.card_fin, add_comm]

theorem finrank_matrixLieModel_homothetyTranslationSubgroup_of_pos {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (matrixLieModel (homothetyTranslationSubgroup n ℝ)) = n + 1 := by
  simp [finrank_matrixLieModel_homothetyTranslationSubgroup n, hn.ne']

end LieSubgroupsCalc
end SubgroupsOfAff

/-! ### 5. Concrete Dimension and Non-Commutativity Witnesses -/

section Witnesses

theorem finrank_matrixLieModel_affineMatrixSubgroup_three :
    Module.finrank ℝ (matrixLieModel (affineMatrixSubgroup 3 ℝ)) = 12 := by
  norm_num [finrank_matrixLieModel_affineMatrixSubgroup 3]

theorem finrank_matrixLieModel_homothetyTranslationSubgroup_three :
    Module.finrank ℝ (matrixLieModel (homothetyTranslationSubgroup 3 ℝ)) = 4 := by
  norm_num [finrank_matrixLieModel_homothetyTranslationSubgroup_of_pos (by decide : 0 < 3)]

theorem affineMatrixSubgroup_not_commutative {n : ℕ} (hn : 0 < n) :
    ∃ g₁ g₂ : affineMatrixSubgroup n ℝ, g₁ * g₂ ≠ g₂ * g₁ := by
  let M : GL (Fin n) ℝ := Units.mkOfMulEqOne ((2 : ℝ) • 1) ((2⁻¹ : ℝ) • 1)
    (by simp)
  let g₁ : affineMatrixSubgroup n ℝ := ⟨affineMatrixGL M 0, affineMatrixGL_mem _ _⟩
  let g₂ : affineMatrixSubgroup n ℝ := ⟨affineMatrixGL 1 (fun _ ↦ 1), affineMatrixGL_mem _ _⟩
  refine ⟨g₁, g₂, fun h ↦ ?_⟩
  have he := congrFun (congrFun (congrArg (fun g : affineMatrixSubgroup n ℝ ↦
    (g.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) h) (⟨0, hn⟩ : Fin n).castSucc) (Fin.last n)
  simp only [g₁, g₂, Subgroup.coe_mul, Units.val_mul, coe_affineMatrixGL, affineMatrix_mul,
    affineMatrix_castSucc_last, M, Units.val_mkOfMulEqOne, Matrix.smul_mulVec, Matrix.one_mulVec,
    zero_add, Pi.smul_apply, smul_eq_mul, mul_one, Matrix.mulVec_zero, add_zero] at he
  norm_num at he

end Witnesses
end Matrix

/-! ### 6. Canonical Embedding `SE(3) →* Aff_3(ℝ)` -/

namespace PaperLib.SpecialEuclidean.Group3

/-- Embed `PaperLib.SpecialEuclidean.Group3` into `PaperLib.Matrix.affineMatrixSubgroup 3 ℝ` via
`toHomMatrix`. -/
@[expose] def toAffineMatrixSubgroupHom :
    PaperLib.SpecialEuclidean.Group3 →* PaperLib.Matrix.affineMatrixSubgroup 3 ℝ where
  toFun T :=
    ⟨Units.mkOfMulEqOne (toHomMatrix T) (toHomMatrix T⁻¹)
      (by rw [← toHomMatrix_mul, mul_inv_cancel, toHomMatrix_one]),
      PaperLib.Matrix.mem_affineMatrixSubgroup_iff.mpr fun j ↦
        Fin.lastCases (by simp)
          (fun j' ↦ by simp only [Units.val_mkOfMulEqOne, toHomMatrix_last_castSucc,
            Fin.castSucc_ne_last, ↓reduceIte]) j⟩
  map_one' := Subtype.ext <| Units.ext toHomMatrix_one
  map_mul' T₁ T₂ := Subtype.ext <| Units.ext (toHomMatrix_mul T₁ T₂)

@[simp, grind =] theorem coe_toAffineMatrixSubgroupHom (T : PaperLib.SpecialEuclidean.Group3) :
    ((toAffineMatrixSubgroupHom T : GL (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) =
      toHomMatrix T := rfl

theorem toAffineMatrixSubgroupHom_injective : Function.Injective toAffineMatrixSubgroupHom :=
  fun _ _ h ↦ toHomMatrix_injective (congrArg (fun g : PaperLib.Matrix.affineMatrixSubgroup 3 ℝ ↦
    (g.1 : Matrix (Fin 4) (Fin 4) ℝ)) h)

@[grind =] theorem toAffineMatrixSubgroupHom_smul
    (T : PaperLib.SpecialEuclidean.Group3) (x : EuclideanSpace ℝ (Fin 3)) :
    toAffineMatrixSubgroupHom T • x = WithLp.toLp 2 (T • WithLp.ofLp x) := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  simp only [Matrix.affineMatrixSubgroup.smul_apply, coe_toAffineMatrixSubgroupHom,
    WithLp.equiv_apply]
  ext i; simp [smul_def, Matrix.affineTransVec_apply, Matrix.affineLinearBlock_apply,
    Matrix.mulVec, dotProduct]

end PaperLib.SpecialEuclidean.Group3
