/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Coordinate Vector Norms, Induced Logarithmic Norms, and Orthant-Monotonicity

Develops positive-definite coordinate norms (`Matrix.CoordinateNorm`) on finite-dimensional real
coordinate spaces `n → ℝ`, their canonical normed-space wrappers (`Matrix.WithCoordinateNorm`),
induced continuous linear maps (`Matrix.toNormCLM`), spectral-abscissa and matrix-exponential
bounds via `ContinuousLinearMap.logNorm`, the Bauer--Stoer--Witzgall characterization of monotonic
and absolute norms, and Gries--Funderlic--Lavrič characterizations of orthant-monotonic norms.

## Main declarations

* `Matrix.CoordinateNorm`, `Matrix.WithCoordinateNorm`, `Matrix.toCoordinateNorm`,
  `Matrix.ofCoordinateNorm`, `Matrix.toNormCLM`, `Matrix.CoordinateNorm.ofLp`,
  `Matrix.CoordinateNorm.scale`, `Matrix.logNorm_toNormCLM_scale`.
* `Matrix.norm_exp_toNormCLM_le_exp_logNorm`, `Matrix.re_eigenvalue_le_logNorm`,
  `Matrix.isHurwitzStable_of_logNorm_neg`.
* `Matrix.CoordinateNorm.IsMonotonic`, `Matrix.CoordinateNorm.IsAbsolute`,
  `Matrix.CoordinateNorm.isMonotonic_iff_isAbsolute`,
  `Matrix.CoordinateNorm.isMonotonic_iff_opNorm_toNormCLM_diagonal`,
  `Matrix.CoordinateNorm.IsMonotonic.opNorm_toNormCLM_le_abs`,
  `Matrix.CoordinateNorm.IsMonotonic.opNorm_toNormCLM_mono`,
  `Matrix.CoordinateNorm.IsMonotonic.logNorm_toNormCLM_mono_of_isMetzler`.
* `Matrix.CoordinateNorm.IsOrthantMonotonic`,
  `Matrix.CoordinateNorm.isOrthantMonotonic_iff_update_zero`,
  `Matrix.CoordinateNorm.IsMonotonic.isOrthantMonotonic`,
  `Matrix.CoordinateNorm.isOrthantMonotonic_iff_opNorm_toNormCLM_diagonal_nonneg`.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace Matrix

/-! ### Positive-definite coordinate norms and induced matrix operators -/

section CoordinateNormDef
variable {n : Type*}

/-- A positive-definite real seminorm (i.e., a vector norm) on the coordinate space `n → ℝ`. -/
structure CoordinateNorm (n : Type*) extends Seminorm ℝ (n → ℝ) where
  /-- Positive definiteness: only the zero vector has norm zero. -/
  eq_zero_of_apply_eq_zero' : ∀ x : n → ℝ, toFun x = 0 → x = 0

instance instFunLikeCoordinateNorm : FunLike (CoordinateNorm n) (n → ℝ) ℝ where
  coe ν := ν.toFun
  coe_injective := by
    rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ h
    have hs : s₁ = s₂ := DFunLike.coe_injective h
    subst hs
    rfl

instance instSeminormClassCoordinateNorm :
    SeminormClass (CoordinateNorm n) ℝ (n → ℝ) where
  map_zero ν := ν.map_zero'
  map_add_le_add ν := ν.add_le'
  map_neg_eq_map ν := ν.neg'
  map_smul_eq_mul ν := ν.smul'

@[ext]
theorem CoordinateNorm.ext {ν₁ ν₂ : CoordinateNorm n} (h : ∀ x, ν₁ x = ν₂ x) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

/-- If `ν x = 0` for a coordinate norm `ν`, then `x = 0`. -/
theorem CoordinateNorm.eq_zero_of_apply_eq_zero (ν : CoordinateNorm n) {x : n → ℝ}
    (hx : ν x = 0) : x = 0 :=
  ν.eq_zero_of_apply_eq_zero' x hx

/-- Every nonzero vector has strictly positive `ν`-norm. -/
theorem CoordinateNorm.pos_of_ne_zero (ν : CoordinateNorm n) {x : n → ℝ} (hx : x ≠ 0) :
    0 < ν x := by
  rcases lt_or_eq_of_le (apply_nonneg ν x) with hpos | h0
  · exact hpos
  · exact absurd (ν.eq_zero_of_apply_eq_zero h0.symm) hx

/-- Type synonym for `n → ℝ` equipped with a specific coordinate norm `ν : CoordinateNorm n`. -/
@[expose] def WithCoordinateNorm (_ν : CoordinateNorm n) : Type _ := n → ℝ

instance instNormedAddCommGroupWithCoordinateNorm (ν : CoordinateNorm n) :
    NormedAddCommGroup (WithCoordinateNorm ν) :=
  let _inst : AddCommGroup (WithCoordinateNorm ν) := (inferInstance : AddCommGroup (n → ℝ))
  { toAddCommGroup := _inst
    norm x := ν x
    dist x y := ν (x - y)
    dist_self x := by
      have h0 : ((x : n → ℝ) - (x : n → ℝ)) = 0 := sub_self _
      exact (congrArg ν h0).trans (map_zero ν)
    dist_comm x y := by
      have hneg : ((x : n → ℝ) - (y : n → ℝ)) = -((y : n → ℝ) - (x : n → ℝ)) := (neg_sub _ _).symm
      exact (congrArg ν hneg).trans (map_neg_eq_map ν _)
    dist_triangle x y z := by
      have hsub : (x : n → ℝ) - (z : n → ℝ) =
          ((x : n → ℝ) - (y : n → ℝ)) + ((y : n → ℝ) - (z : n → ℝ)) := by abel
      exact (congrArg ν hsub).trans_le (map_add_le_add ν _ _)
    edist_dist x y := (ENNReal.ofReal_eq_coe_nnreal (apply_nonneg ν _)).symm
    dist_eq x y := by
      have hneg : ((x : n → ℝ) - (y : n → ℝ)) = -(-(x : n → ℝ) + (y : n → ℝ)) := by
        rw [neg_add', neg_neg, sub_eq_add_neg, add_comm]
      exact (congrArg ν hneg).trans (map_neg_eq_map ν _)
    eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp (ν.eq_zero_of_apply_eq_zero h) }

instance instSMulWithCoordinateNorm (ν : CoordinateNorm n) :
    SMul ℝ (WithCoordinateNorm ν) where
  smul := @HSMul.hSMul ℝ (n → ℝ) (n → ℝ) inferInstance

instance instModuleWithCoordinateNorm (ν : CoordinateNorm n) :
    Module ℝ (WithCoordinateNorm ν) where
  one_smul := fun (x : n → ℝ) ↦ one_smul ℝ x
  mul_smul := fun c d (x : n → ℝ) ↦ mul_smul c d x
  smul_zero := fun c ↦ (smul_zero c : c • (0 : n → ℝ) = 0)
  smul_add := fun c (x y : n → ℝ) ↦ smul_add c x y
  add_smul := fun c d (x : n → ℝ) ↦ add_smul c d x
  zero_smul := fun (x : n → ℝ) ↦ zero_smul ℝ x

/-- Canonical linear equivalence from `n → ℝ` to `WithCoordinateNorm ν`. -/
@[expose] def toCoordinateNorm (ν : CoordinateNorm n) : (n → ℝ) ≃ₗ[ℝ] WithCoordinateNorm ν where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical linear equivalence from `WithCoordinateNorm ν` to `n → ℝ`. -/
@[expose] def ofCoordinateNorm (ν : CoordinateNorm n) : WithCoordinateNorm ν ≃ₗ[ℝ] (n → ℝ) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toCoordinateNorm_ofCoordinateNorm (ν : CoordinateNorm n) (x : WithCoordinateNorm ν) :
    toCoordinateNorm ν (ofCoordinateNorm ν x) = x := rfl

@[simp, grind =]
theorem ofCoordinateNorm_toCoordinateNorm (ν : CoordinateNorm n) (x : n → ℝ) :
    ofCoordinateNorm ν (toCoordinateNorm ν x) = x := rfl

instance instNormedSpaceWithCoordinateNorm (ν : CoordinateNorm n) :
    NormedSpace ℝ (WithCoordinateNorm ν) where
  norm_smul_le c x := by
    have hsmul : ofCoordinateNorm ν (c • x) = c • ofCoordinateNorm ν x := rfl
    calc ‖c • x‖ = ν (ofCoordinateNorm ν (c • x)) := rfl
      _ = ν (c • ofCoordinateNorm ν x) := by rw [hsmul]
      _ = |c| * ν (ofCoordinateNorm ν x) := map_smul_eq_mul ν c _
      _ ≤ ‖c‖ * ‖x‖ := by rw [Real.norm_eq_abs]; rfl

instance instFiniteDimensionalWithCoordinateNorm [Finite n] (ν : CoordinateNorm n) :
    FiniteDimensional ℝ (WithCoordinateNorm ν) :=
  (toCoordinateNorm ν).finiteDimensional

@[simp, grind =]
theorem norm_toCoordinateNorm (ν : CoordinateNorm n) (x : n → ℝ) :
    ‖toCoordinateNorm ν x‖ = ν x := rfl

@[simp, grind =]
theorem norm_ofCoordinateNorm (ν : CoordinateNorm n) (x : WithCoordinateNorm ν) :
    ν (ofCoordinateNorm ν x) = ‖x‖ := rfl

section FintypeMatrix
variable [Fintype n]

/-- The continuous real-linear endomorphism on `WithCoordinateNorm ν` induced by `A`. -/
@[expose] noncomputable def toNormCLM (ν : CoordinateNorm n) (A : Matrix n n ℝ) :
    WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν :=
  ((toCoordinateNorm ν).toLinearMap.comp
    ((Matrix.mulVecLin A).comp (ofCoordinateNorm ν).toLinearMap)).toContinuousLinearMap

/-- Definitional unfolding of `Matrix.toNormCLM`. -/
theorem toNormCLM_def (ν : CoordinateNorm n) (A : Matrix n n ℝ) :
    toNormCLM ν A = ((toCoordinateNorm ν).toLinearMap.comp
      ((Matrix.mulVecLin A).comp (ofCoordinateNorm ν).toLinearMap)).toContinuousLinearMap := rfl

@[simp, grind =]
theorem ofCoordinateNorm_toNormCLM_apply (ν : CoordinateNorm n) (A : Matrix n n ℝ)
    (x : WithCoordinateNorm ν) :
    ofCoordinateNorm ν (toNormCLM ν A x) = A *ᵥ ofCoordinateNorm ν x := rfl

@[simp, grind =]
theorem toNormCLM_apply_toCoordinateNorm (ν : CoordinateNorm n) (A : Matrix n n ℝ) (x : n → ℝ) :
    toNormCLM ν A (toCoordinateNorm ν x) = toCoordinateNorm ν (A *ᵥ x) := rfl

@[simp, grind =]
theorem toNormCLM_zero (ν : CoordinateNorm n) : toNormCLM ν (0 : Matrix n n ℝ) = 0 := by
  ext x; apply (ofCoordinateNorm ν).injective; ext i; simp

@[simp, grind =]
theorem toNormCLM_one [DecidableEq n] (ν : CoordinateNorm n) :
    toNormCLM ν (1 : Matrix n n ℝ) = 1 := by
  ext x; apply (ofCoordinateNorm ν).injective; ext i; simp

@[simp, grind =]
theorem toNormCLM_add (ν : CoordinateNorm n) (A B : Matrix n n ℝ) :
    toNormCLM ν (A + B) = toNormCLM ν A + toNormCLM ν B := by
  ext x; apply (ofCoordinateNorm ν).injective; ext i; simp [add_mulVec]

@[simp, grind =]
theorem toNormCLM_neg (ν : CoordinateNorm n) (A : Matrix n n ℝ) :
    toNormCLM ν (-A) = -toNormCLM ν A := by
  ext x; apply (ofCoordinateNorm ν).injective; ext i; simp [neg_mulVec]

@[simp, grind =]
theorem toNormCLM_sub (ν : CoordinateNorm n) (A B : Matrix n n ℝ) :
    toNormCLM ν (A - B) = toNormCLM ν A - toNormCLM ν B := by
  ext x; apply (ofCoordinateNorm ν).injective; ext i; simp [sub_mulVec]

@[simp, grind =]
theorem toNormCLM_smul (ν : CoordinateNorm n) (c : ℝ) (A : Matrix n n ℝ) :
    toNormCLM ν (c • A) = c • toNormCLM ν A := by
  ext x; apply (ofCoordinateNorm ν).injective; ext i; simp [smul_mulVec]

@[simp, grind =]
theorem toNormCLM_mul (ν : CoordinateNorm n) (A B : Matrix n n ℝ) :
    toNormCLM ν (A * B) = toNormCLM ν A ∘L toNormCLM ν B := by
  ext x; apply (ofCoordinateNorm ν).injective; ext i; simp [mulVec_mulVec]

/-- Continuity of `A ↦ Matrix.toNormCLM ν A`. -/
theorem continuous_toNormCLM (ν : CoordinateNorm n) :
    Continuous (toNormCLM ν : Matrix n n ℝ → WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := toNormCLM ν, map_add' := toNormCLM_add ν, map_smul' := toNormCLM_smul ν }

/-- Operator-norm upper bound from coordinate-space inequality `ν (A *ᵥ x) ≤ C * ν x`. -/
theorem opNorm_toNormCLM_le (ν : CoordinateNorm n) (A : Matrix n n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℝ, ν (A *ᵥ x) ≤ C * ν x) : ‖toNormCLM ν A‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ h (ofCoordinateNorm ν x)

/-- Lower bound on `‖toNormCLM ν A‖` evaluated at any nonzero vector `x`. -/
theorem le_opNorm_toNormCLM_of_ne_zero (ν : CoordinateNorm n) (A : Matrix n n ℝ) {x : n → ℝ}
    (hx : x ≠ 0) : ν (A *ᵥ x) / ν x ≤ ‖toNormCLM ν A‖ := by
  rw [div_le_iff₀ (ν.pos_of_ne_zero hx)]
  exact (toNormCLM ν A).le_opNorm (toCoordinateNorm ν x)

/-- On a nonempty index type, `WithCoordinateNorm ν` is nontrivial. -/
instance instNontrivialWithCoordinateNorm (ν : CoordinateNorm n) [Nonempty n] :
    Nontrivial (WithCoordinateNorm ν) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨0, toCoordinateNorm ν (fun _ ↦ 1), fun h ↦ ?_⟩
  have h0 : ofCoordinateNorm ν (0 : WithCoordinateNorm ν) i₀ =
      ofCoordinateNorm ν (toCoordinateNorm ν (fun _ ↦ 1)) i₀ :=
    congrArg (fun x : WithCoordinateNorm ν ↦ ofCoordinateNorm ν x i₀) h
  simp at h0

/-- The standard `ℓ^p` norm (`1 ≤ p ≤ ∞`) packaged as a `CoordinateNorm`. -/
@[expose] noncomputable def CoordinateNorm.ofLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : CoordinateNorm n where
  toFun x := ‖WithLp.toLp p x‖
  map_zero' := by simp
  add_le' x y := norm_add_le (WithLp.toLp p x) (WithLp.toLp p y)
  neg' x := norm_neg (WithLp.toLp p x)
  smul' c x := by
    change ‖c • WithLp.toLp p x‖ = |c| * ‖WithLp.toLp p x‖
    rw [norm_smul, Real.norm_eq_abs]
  eq_zero_of_apply_eq_zero' x hx := by
    have h0 : WithLp.toLp p x = 0 := norm_eq_zero.mp hx
    exact congrArg WithLp.ofLp h0

@[simp, grind =]
theorem CoordinateNorm.ofLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : n → ℝ) :
    CoordinateNorm.ofLp p x = ‖WithLp.toLp p x‖ := rfl

/-- The induced matrix norm for `CoordinateNorm.ofLp p` agrees with `‖toLpCLM p A‖`. -/
theorem opNorm_toNormCLM_ofLp [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n ℝ) :
    ‖toNormCLM (CoordinateNorm.ofLp p) A‖ = ‖toLpCLM p A‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_toNormCLM_le _ _ (norm_nonneg _) fun x ↦ ?_
    simpa only [CoordinateNorm.ofLp_apply, toLpCLM_apply, WithLp.ofLp_toLp] using
      (toLpCLM p A).le_opNorm (WithLp.toLp p x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hle := (toNormCLM (CoordinateNorm.ofLp p) A).le_opNorm
      (toCoordinateNorm (CoordinateNorm.ofLp p) (WithLp.ofLp x))
    rwa [toNormCLM_apply_toCoordinateNorm, norm_toCoordinateNorm, norm_toCoordinateNorm,
      CoordinateNorm.ofLp_apply, CoordinateNorm.ofLp_apply, WithLp.toLp_ofLp,
      ← toLpCLM_apply] at hle

/-- The induced matrix logarithmic norm for `CoordinateNorm.ofLp p` agrees with `lpLogNorm p A`. -/
theorem logNorm_toNormCLM_ofLp [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix n n ℝ) :
    (toNormCLM (CoordinateNorm.ofLp p) A).logNorm = lpLogNorm p A := by
  rw [ContinuousLinearMap.logNorm_eq_sInf, lpLogNorm_def, ContinuousLinearMap.logNorm_eq_sInf]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    have h1 : ‖(1 : WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p) →L[ℝ]
        WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p))‖ =
        ‖(1 : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ))‖ := by
      rw [← toNormCLM_one, opNorm_toNormCLM_ofLp, toLpCLM_one]
    have h2 : ‖(1 : WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p) →L[ℝ]
        WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p)) +
        h • toNormCLM (CoordinateNorm.ofLp p) A‖ =
        ‖(1 : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ)) + h • toLpCLM p A‖ := by
      rw [← toNormCLM_one, ← toNormCLM_smul, ← toNormCLM_add, opNorm_toNormCLM_ofLp,
        toLpCLM_add, toLpCLM_one, toLpCLM_smul]
    rw [h1, h2]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    have h1 : ‖(1 : WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p) →L[ℝ]
        WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p))‖ =
        ‖(1 : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ))‖ := by
      rw [← toNormCLM_one, opNorm_toNormCLM_ofLp, toLpCLM_one]
    have h2 : ‖(1 : WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p) →L[ℝ]
        WithCoordinateNorm (CoordinateNorm.ofLp (n := n) p)) +
        h • toNormCLM (CoordinateNorm.ofLp p) A‖ =
        ‖(1 : WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ)) + h • toLpCLM p A‖ := by
      rw [← toNormCLM_one, ← toNormCLM_smul, ← toNormCLM_add, opNorm_toNormCLM_ofLp,
        toLpCLM_add, toLpCLM_one, toLpCLM_smul]
    rw [h1, h2]

end FintypeMatrix

/-- Diagonally scaled coordinate norm `x ↦ ν (fun i ↦ d i * x i)` for `∀ i, d i ≠ 0`. -/
@[expose] def CoordinateNorm.scale (ν : CoordinateNorm n) (d : n → ℝ) (hd : ∀ i, d i ≠ 0) :
    CoordinateNorm n where
  toFun x := ν (fun i ↦ d i * x i)
  map_zero' := by
    have h0 : (fun i ↦ d i * (0 : n → ℝ) i) = 0 := by ext i; simp
    rw [h0, map_zero]
  add_le' x y := by
    have h : (fun i ↦ d i * (x + y) i) = (fun i ↦ d i * x i) + (fun i ↦ d i * y i) := by
      ext i; simp [mul_add]
    rw [h]
    exact map_add_le_add ν _ _
  neg' x := by
    have h : (fun i ↦ d i * (-x) i) = -(fun i ↦ d i * x i) := by
      ext i; simp
    rw [h, map_neg_eq_map]
  smul' c x := by
    have h : (fun i ↦ d i * (c • x) i) = c • (fun i ↦ d i * x i) := by
      ext i; simp [mul_left_comm]
    rw [h, map_smul_eq_mul, Real.norm_eq_abs]
  eq_zero_of_apply_eq_zero' x hx := by
    have h0 := ν.eq_zero_of_apply_eq_zero hx
    ext i
    have hi := congrFun h0 i
    exact (mul_eq_zero.mp hi).resolve_left (hd i)

@[simp, grind =]
theorem CoordinateNorm.scale_apply (ν : CoordinateNorm n) (d : n → ℝ) (hd : ∀ i, d i ≠ 0)
    (x : n → ℝ) : ν.scale d hd x = ν (fun i ↦ d i * x i) := rfl

section FintypeMatrixScale
variable [Fintype n]

/-- Operator norm under diagonal norm scaling equals the original norm of `diag(d) A diag(d⁻¹)`. -/
theorem opNorm_toNormCLM_scale [DecidableEq n] (ν : CoordinateNorm n) (d : n → ℝ)
    (hd : ∀ i, d i ≠ 0) (A : Matrix n n ℝ) :
    ‖toNormCLM (ν.scale d hd) A‖ =
      ‖toNormCLM ν (Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹))‖ := by
  have hmul : ∀ x : n → ℝ,
      (fun i ↦ d i * (A *ᵥ x) i) =
        (Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹)) *ᵥ (fun i ↦ d i * x i) := by
    intro x
    ext i
    simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum, inv_mul_cancel_left₀ (hd _)]
  refine le_antisymm ?_ ?_
  · refine opNorm_toNormCLM_le _ _ (norm_nonneg _) fun x ↦ ?_
    change ν (fun i ↦ d i * (A *ᵥ x) i) ≤ _ * ν (fun i ↦ d i * x i)
    rw [hmul]
    exact (toNormCLM ν _).le_opNorm (toCoordinateNorm ν (fun i ↦ d i * x i))
  · refine opNorm_toNormCLM_le _ _ (norm_nonneg _) fun y ↦ ?_
    let x : n → ℝ := fun i ↦ (d i)⁻¹ * y i
    have hy : (fun i ↦ d i * x i) = y := by
      ext i; simp [x, mul_inv_cancel_left₀ (hd i)]
    have hstep := (toNormCLM (ν.scale d hd) A).le_opNorm (toCoordinateNorm (ν.scale d hd) x)
    change ν (fun i ↦ d i * (A *ᵥ x) i) ≤ _ * ν (fun i ↦ d i * x i) at hstep
    rw [hmul, hy] at hstep
    exact hstep

/-- Matrix logarithmic norm under diagonal norm scaling satisfies
`μ_{ν, d}(A) = μ_ν(diag(d) A diag(d⁻¹))`. -/
theorem logNorm_toNormCLM_scale [DecidableEq n] (ν : CoordinateNorm n) (d : n → ℝ)
    (hd : ∀ i, d i ≠ 0) (A : Matrix n n ℝ) :
    (toNormCLM (ν.scale d hd) A).logNorm =
      (toNormCLM ν (Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹))).logNorm := by
  have hconj (h : ℝ) :
      Matrix.diagonal d * (1 + h • A) * Matrix.diagonal (fun i ↦ (d i)⁻¹) =
        1 + h • (Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹)) := by
    ext i j
    have hleft : ∀ M : Matrix n n ℝ,
        (Matrix.diagonal d * M * Matrix.diagonal (fun k ↦ (d k)⁻¹)) i j =
          d i * M i j * (d j)⁻¹ := by
      intro M
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
    calc (Matrix.diagonal d * ((1 : Matrix n n ℝ) + h • A) *
            Matrix.diagonal (fun k ↦ (d k)⁻¹)) i j
      _ = d i * ((1 : Matrix n n ℝ) i j + h * A i j) * (d j)⁻¹ := by
          rw [hleft, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      _ = (1 + h • (Matrix.diagonal d * A * Matrix.diagonal (fun k ↦ (d k)⁻¹))) i j := by
          rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hleft A]
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.one_apply_eq]
            field_simp [hd i]
          · simp only [Matrix.one_apply_ne hij, zero_add]
            ring
  rw [ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    have h1 : ‖(1 : WithCoordinateNorm (ν.scale d hd) →L[ℝ] WithCoordinateNorm (ν.scale d hd))‖ =
        ‖(1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν)‖ := by
      rw [← toNormCLM_one, opNorm_toNormCLM_scale]
      have h1' := hconj 0
      simp only [zero_smul, add_zero] at h1'
      rw [h1', toNormCLM_one]
    have h2 : ‖(1 : WithCoordinateNorm (ν.scale d hd) →L[ℝ] WithCoordinateNorm (ν.scale d hd)) +
        h • toNormCLM (ν.scale d hd) A‖ =
        ‖(1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν) +
          h • toNormCLM ν (Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹))‖ := by
      rw [← toNormCLM_one, ← toNormCLM_smul, ← toNormCLM_add, opNorm_toNormCLM_scale, hconj,
        toNormCLM_add, toNormCLM_one, toNormCLM_smul]
    rw [h1, h2]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h, hh, ?_⟩
    have h1 : ‖(1 : WithCoordinateNorm (ν.scale d hd) →L[ℝ] WithCoordinateNorm (ν.scale d hd))‖ =
        ‖(1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν)‖ := by
      rw [← toNormCLM_one, opNorm_toNormCLM_scale]
      have h1' := hconj 0
      simp only [zero_smul, add_zero] at h1'
      rw [h1', toNormCLM_one]
    have h2 : ‖(1 : WithCoordinateNorm (ν.scale d hd) →L[ℝ] WithCoordinateNorm (ν.scale d hd)) +
        h • toNormCLM (ν.scale d hd) A‖ =
        ‖(1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν) +
          h • toNormCLM ν (Matrix.diagonal d * A * Matrix.diagonal (fun i ↦ (d i)⁻¹))‖ := by
      rw [← toNormCLM_one, ← toNormCLM_smul, ← toNormCLM_add, opNorm_toNormCLM_scale, hconj,
        toNormCLM_add, toNormCLM_one, toNormCLM_smul]
    rw [h1, h2]

/-! ### Exponential and spectral abscissa bounds -/

/-- Ström's exponential bound: `‖exp(toNormCLM ν A)‖ ≤ exp(logNorm(toNormCLM ν A))`. -/
theorem norm_exp_toNormCLM_le_exp_logNorm (ν : CoordinateNorm n) (A : Matrix n n ℝ) :
    ‖NormedSpace.exp (toNormCLM ν A)‖ ≤ Real.exp (toNormCLM ν A).logNorm := by
  have hprop := ODE.norm_l1LinearPropagator_le_exp_logNorm
    (A := fun _ : ℝ ↦ toNormCLM ν A) zero_le_one
    MeasureTheory.aestronglyMeasurable_const
    (MeasureTheory.integrableOn_const (hs := by simp))
  rw [ODE.l1LinearPropagator_const, sub_zero, one_smul, intervalIntegral.integral_const,
    sub_zero, one_smul] at hprop
  exact hprop

/-- Every complex eigenvalue `z` of `A` satisfies `Re(z) ≤ logNorm(toNormCLM ν A)`. -/
theorem re_eigenvalue_le_logNorm (ν : CoordinateNorm n) (A : Matrix n n ℝ) {z : ℂ}
    {v : n → ℂ} (hv : v ≠ 0) (heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z.re ≤ (toNormCLM ν A).logNorm := by
  classical
  let u : n → ℝ := fun i ↦ (v i).re
  let w : n → ℝ := fun i ↦ (v i).im
  have huw : u ≠ 0 ∨ w ≠ 0 := by
    by_contra! h0
    apply hv
    ext i
    exact Complex.ext (congrFun h0.1 i) (congrFun h0.2 i)
  have hAu : A *ᵥ u = z.re • u - z.im • w := by
    ext i
    have hi := congrArg Complex.re (congrFun heig i)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_re, u, w] using hi
  have hAw : A *ᵥ w = z.im • u + z.re • w := by
    ext i
    have hi := congrArg Complex.im (congrFun heig i)
    simpa [Matrix.mulVec, dotProduct, Complex.mul_im, mul_comm, add_comm, u, w] using hi
  let γ : ℝ → n → ℝ := fun θ ↦ Real.cos θ • u + Real.sin θ • w
  have hγ_cont : Continuous (fun θ : ℝ ↦ ν (γ θ)) := by
    have hγ' : Continuous γ :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact continuous_norm.comp ((toCoordinateNorm ν).continuous_of_finiteDimensional.comp hγ')
  obtain ⟨θ₀, _, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn
      (⟨(0 : ℝ), left_mem_Icc.mpr (by positivity)⟩ : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty)
      hγ_cont.continuousOn
  have hγ_period : ∀ θ : ℝ, ν (γ (θ + 2 * Real.pi)) = ν (γ θ) := fun θ ↦ by
    simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hγ_sub_period : ∀ θ : ℝ, ν (γ (θ - 2 * Real.pi)) = ν (γ θ) := fun θ ↦ by
    simpa [sub_add_cancel] using (hγ_period (θ - 2 * Real.pi)).symm
  have hγ_global_max : ∀ θ : ℝ, ν (γ θ) ≤ ν (γ θ₀) := by
    intro θ
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
        dsimp [θ', k]; linarith
      · have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        dsimp [θ', k]; linarith
    have hθ_eq : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
    have hnat_pos : ∀ m : ℕ, ν (γ (θ' + (m : ℝ) * (2 * Real.pi))) = ν (γ θ') := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : θ' + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (θ' + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hstep, hγ_period, ih]
    have hnat_neg : ∀ m : ℕ, ν (γ (θ' - (m : ℝ) * (2 * Real.pi))) = ν (γ θ') := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : θ' - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (θ' - (m : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
        rw [hstep, hγ_sub_period, ih]
    rw [hθ_eq]
    rcases Int.eq_nat_or_neg k with ⟨m, hk | hk⟩
    · rw [hk, Int.cast_natCast, hnat_pos m]; exact hθ₀_max hθ'_mem
    · rw [hk, Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg, hnat_neg m]
      exact hθ₀_max hθ'_mem
  have hM_pos : 0 < ν (γ θ₀) := by
    rcases huw with hu | hw
    · refine lt_of_lt_of_le (ν.pos_of_ne_zero hu) ?_
      have h0 : γ 0 = u := by simp [γ]
      rw [← h0]; exact hγ_global_max 0
    · refine lt_of_lt_of_le (ν.pos_of_ne_zero hw) ?_
      have hpi2 : γ (Real.pi / 2) = w := by simp [γ]
      rw [← hpi2]; exact hγ_global_max (Real.pi / 2)
  have hNontriv : Nontrivial (WithCoordinateNorm ν) :=
    ⟨0, toCoordinateNorm ν (γ θ₀), fun h ↦ by
      have h0 : ‖toCoordinateNorm ν (γ θ₀)‖ = ‖(0 : WithCoordinateNorm ν)‖ := congrArg norm h.symm
      rw [norm_toCoordinateNorm, norm_zero] at h0
      linarith⟩
  have h_quot_le : ∀ h : ℝ, 0 < h →
      (‖(1 : ℂ) + (h : ℂ) * z‖ - 1) / h ≤
        (‖(1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν) + h • toNormCLM ν A‖ - 1) / h := by
    intro h hh
    let a : ℝ := 1 + h * z.re
    let b : ℝ := h * z.im
    have hnorm_c : ‖(1 : ℂ) + (h : ℂ) * z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : ((1 : ℂ) + (h : ℂ) * z).re = a := by simp [a]
      have him : ((1 : ℂ) + (h : ℂ) * z).im = b := by simp [b]
      rw [hre, him, sq, sq]
    let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hop_bound :
        r * ν (γ θ₀) ≤
          ‖(1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν) + h • toNormCLM ν A‖ *
            ν (γ θ₀) := by
      rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
      · rw [← hr0, zero_mul]
        exact mul_nonneg (norm_nonneg _) (apply_nonneg ν _)
      · let w₀ : ℂ := ⟨a, b⟩
        have hw₀_norm : ‖w₀‖ = r := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp [w₀, r, sq]
        let φ : ℝ := w₀.arg
        have ha_eq : 1 + h * z.re = r * Real.cos φ := by
          change a = r * Real.cos φ
          rw [← hw₀_norm, Complex.norm_mul_cos_arg]
        have hb_eq : h * z.im = r * Real.sin φ := by
          change b = r * Real.sin φ
          rw [← hw₀_norm, Complex.norm_mul_sin_arg]
        have hact' : ((1 : Matrix n n ℝ) + h • A) *ᵥ γ (θ₀ + φ) = r • γ θ₀ := by
          rw [add_mulVec, one_mulVec, smul_mulVec]
          dsimp [γ]
          rw [mulVec_add, mulVec_smul, mulVec_smul, hAu, hAw]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Real.cos_add, Real.sin_add]
          calc (Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ) * u i +
              (Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ) * w i +
              h * ((Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ) *
                (z.re * u i - z.im * w i) +
                (Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ) *
                (z.im * u i + z.re * w i))
            _ = (1 + h * z.re) * (Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ) * u i +
                (1 + h * z.re) * (Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ) * w i +
                (h * z.im) * (Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ) * u i -
                (h * z.im) * (Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ) * w i := by
              ring
            _ = (r * Real.cos φ) * (Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ) * u i +
                (r * Real.cos φ) * (Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ) * w i +
                (r * Real.sin φ) * (Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ) * u i -
                (r * Real.sin φ) * (Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ) * w i := by
              rw [ha_eq, hb_eq]
            _ = r * ((Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.cos θ₀ * u i +
                (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sin θ₀ * w i) := by ring
            _ = r * (Real.cos θ₀ * u i + Real.sin θ₀ * w i) := by
              rw [Real.cos_sq_add_sin_sq]; ring
        have hstep := ((1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν) +
          h • toNormCLM ν A).le_opNorm (toCoordinateNorm ν (γ (θ₀ + φ)))
        rw [← toNormCLM_one, ← toNormCLM_smul, ← toNormCLM_add,
          toNormCLM_apply_toCoordinateNorm, norm_toCoordinateNorm, norm_toCoordinateNorm,
          hact', map_smul_eq_mul, Real.norm_of_nonneg hr_nonneg,
          toNormCLM_add, toNormCLM_one, toNormCLM_smul] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left (hγ_global_max (θ₀ + φ)) (norm_nonneg _))
    have hr_le : r ≤ ‖(1 : WithCoordinateNorm ν →L[ℝ] WithCoordinateNorm ν) + h • toNormCLM ν A‖ :=
      le_of_mul_le_mul_right hop_bound hM_pos
    rw [hnorm_c]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hr_le 1) hh.le
  have h_re_le_quot : ∀ h : ℝ, 0 < h → z.re ≤ (‖(1 : ℂ) + (h : ℂ) * z‖ - 1) / h := by
    intro h hh
    rw [le_div_iff₀ hh, le_sub_iff_add_le]
    have hre : 1 + z.re * h ≤ ((1 : ℂ) + (h : ℂ) * z).re := by simp [mul_comm]
    linarith [hre.trans (Complex.re_le_norm _)]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    ((toNormCLM ν A).tendsto_div_norm_one_add_smul_sub_one_nhdsGT)
    (by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact (h_re_le_quot h hh).trans (h_quot_le h hh))

/-- Negative induced matrix logarithmic norm implies Hurwitz stability. -/
theorem isHurwitzStable_of_logNorm_neg [DecidableEq n] (ν : CoordinateNorm n) {A : Matrix n n ℝ}
    (h : (toNormCLM ν A).logNorm < 0) : A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  exact (re_eigenvalue_le_logNorm ν A hv heig).trans_lt h

end FintypeMatrixScale

/-! ### Monotonic, absolute, and orthant-monotonic coordinate norms -/

/-- A coordinate norm `ν` is **monotonic** if `∀ i, |x i| ≤ |y i|` implies `ν x ≤ ν y`. -/
def CoordinateNorm.IsMonotonic (ν : CoordinateNorm n) : Prop :=
  ∀ x y : n → ℝ, (∀ i, |x i| ≤ |y i|) → ν x ≤ ν y

/-- Definitional unfolding of `CoordinateNorm.IsMonotonic`. -/
theorem CoordinateNorm.isMonotonic_def (ν : CoordinateNorm n) :
    ν.IsMonotonic = (∀ x y : n → ℝ, (∀ i, |x i| ≤ |y i|) → ν x ≤ ν y) := by rfl

/-- Characterization of `CoordinateNorm.IsMonotonic`. -/
theorem CoordinateNorm.isMonotonic_iff {ν : CoordinateNorm n} :
    ν.IsMonotonic ↔ ∀ x y : n → ℝ, (∀ i, |x i| ≤ |y i|) → ν x ≤ ν y := by rfl

/-- Apply `CoordinateNorm.IsMonotonic` to vectors `x, y : n → ℝ`. -/
theorem CoordinateNorm.IsMonotonic.apply {ν : CoordinateNorm n} (hν : ν.IsMonotonic)
    {x y : n → ℝ} (hxy : ∀ i, |x i| ≤ |y i|) : ν x ≤ ν y := by
  exact hν x y hxy

/-- A coordinate norm `ν` is **absolute** if `ν x = ν (fun i ↦ |x i|)` for all `x`. -/
def CoordinateNorm.IsAbsolute (ν : CoordinateNorm n) : Prop :=
  ∀ x : n → ℝ, ν x = ν (fun i ↦ |x i|)

/-- Definitional unfolding of `CoordinateNorm.IsAbsolute`. -/
theorem CoordinateNorm.isAbsolute_def (ν : CoordinateNorm n) :
    ν.IsAbsolute = (∀ x : n → ℝ, ν x = ν (fun i ↦ |x i|)) := by rfl

/-- Characterization of `CoordinateNorm.IsAbsolute`. -/
theorem CoordinateNorm.isAbsolute_iff {ν : CoordinateNorm n} :
    ν.IsAbsolute ↔ ∀ x : n → ℝ, ν x = ν (fun i ↦ |x i|) := by rfl

/-- Apply `CoordinateNorm.IsAbsolute` to a vector `x : n → ℝ`. -/
theorem CoordinateNorm.IsAbsolute.apply {ν : CoordinateNorm n} (hν : ν.IsAbsolute)
    (x : n → ℝ) : ν x = ν (fun i ↦ |x i|) := by
  exact hν x

private lemma CoordinateNorm.IsAbsolute.le_of_entrywise_abs_le [Finite n]
    {ν : CoordinateNorm n} (habs : ν.IsAbsolute) {x y : n → ℝ} (hxy : ∀ i, |x i| ≤ |y i|) :
    ν x ≤ ν y := by
  classical
  have := Fintype.ofFinite n
  rw [habs x, habs y]
  suffices h : ∀ (s : Finset n) (z : n → ℝ), (∀ i, 0 ≤ z i) → (∀ i, |x i| ≤ z i) →
      ν (fun i ↦ if i ∈ s then |x i| else z i) ≤ ν z by
    have h1 := h Finset.univ (fun i ↦ |y i|) (fun i ↦ abs_nonneg _) hxy
    simpa using h1
  intro s
  induction s using Finset.induction_on with
  | empty => intro z _ _; simp
  | @insert j s hj ih =>
    intro z hz hxz
    let z' : n → ℝ := Function.update z j (|x j|)
    have hz' : ∀ i, 0 ≤ z' i := by
      intro i; by_cases hij : i = j
      · subst hij; simp [z']
      · simp [z', hij, hz i]
    have hxz' : ∀ i, |x i| ≤ z' i := by
      intro i; by_cases hij : i = j
      · subst hij; simp [z']
      · simp [z', hij, hxz i]
    have hstep1 : ν (fun i ↦ if i ∈ insert j s then |x i| else z i) =
        ν (fun i ↦ if i ∈ s then |x i| else z' i) := by
      congr 1; ext i
      by_cases hij : i = j
      · subst hij; simp [z', hj]
      · simp [z', hij]
    rw [hstep1]
    refine (ih z' hz' hxz').trans ?_
    rcases eq_or_lt_of_le (hz j) with hzj0 | hzj_pos
    · have hxj0 : |x j| = 0 := le_antisymm (by linarith [hxz j, hzj0]) (abs_nonneg _)
      have heq : z' = z := by
        ext i; by_cases hij : i = j
        · subst hij; simp [z', hxj0, ← hzj0]
        · simp [z', hij]
      rw [heq]
    · let α : ℝ := |x j| / z j
      have hα0 : 0 ≤ α := div_nonneg (abs_nonneg _) hzj_pos.le
      have hα1 : α ≤ 1 := (div_le_one hzj_pos).mpr (hxz j)
      let z_flip : n → ℝ := Function.update z j (-z j)
      have hflip_norm : ν z_flip = ν z := by
        rw [habs z_flip, habs z]
        congr 1; ext i
        by_cases hij : i = j
        · subst hij; simp [z_flip]
        · simp [z_flip, hij]
      have hcomb : z' = ((1 + α) / 2) • z + ((1 - α) / 2) • z_flip := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp only [z', z_flip, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]
          field_simp [hzj_pos.ne']
          ring
        · simp only [z', z_flip, Function.update_of_ne hij, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
      calc ν z'
        _ = ν (((1 + α) / 2) • z + ((1 - α) / 2) • z_flip) := by rw [hcomb]
        _ ≤ ν (((1 + α) / 2) • z) + ν (((1 - α) / 2) • z_flip) := map_add_le_add ν _ _
        _ = ((1 + α) / 2) * ν z + ((1 - α) / 2) * ν z_flip := by
          rw [map_smul_eq_mul, map_smul_eq_mul,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
        _ = ν z := by rw [hflip_norm]; ring

/-- **Bauer--Stoer--Witzgall (1961)**: a coordinate norm on `n → ℝ` is monotonic if and only if
it is absolute. -/
theorem CoordinateNorm.isMonotonic_iff_isAbsolute [Finite n] (ν : CoordinateNorm n) :
    ν.IsMonotonic ↔ ν.IsAbsolute := by
  constructor
  · intro hmono x
    exact le_antisymm (hmono x _ fun i ↦ by simp) (hmono _ x fun i ↦ by simp)
  · intro habs x y hxy
    exact habs.le_of_entrywise_abs_le hxy

/-- Every `ℓ^p` norm (`1 ≤ p ≤ ∞`) is monotonic (and hence absolute). -/
theorem CoordinateNorm.isMonotonic_ofLp [Fintype n] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (CoordinateNorm.ofLp (n := n) p).IsMonotonic := by
  rw [CoordinateNorm.isMonotonic_iff_isAbsolute]
  intro x
  simp only [CoordinateNorm.ofLp_apply]
  rcases p.dichotomy with rfl | hp1
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    congr 1; ext i; simp
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    congr 2; ext i; simp

/-- Diagonal scaling preserves monotonicity of coordinate norms. -/
theorem CoordinateNorm.IsMonotonic.scale {ν : CoordinateNorm n} (hν : ν.IsMonotonic)
    (d : n → ℝ) (hd : ∀ i, d i ≠ 0) : (ν.scale d hd).IsMonotonic := by
  intro x y hxy
  refine hν _ _ fun i ↦ ?_
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxy i) (abs_nonneg _)

section FintypeMonotonicMatrix
variable [Fintype n]

/-- For a monotonic norm, `‖toNormCLM ν A‖ ≤ ‖toNormCLM ν (A.map abs)‖`. -/
theorem CoordinateNorm.IsMonotonic.opNorm_toNormCLM_le_abs {ν : CoordinateNorm n}
    (hν : ν.IsMonotonic) (A : Matrix n n ℝ) :
    ‖toNormCLM ν A‖ ≤ ‖toNormCLM ν (A.map abs)‖ := by
  refine opNorm_toNormCLM_le _ _ (norm_nonneg _) fun x ↦ ?_
  have habs_x : ν (fun i ↦ |x i|) = ν x := ((ν.isMonotonic_iff_isAbsolute.mp hν) x).symm
  have h1 : ν (A *ᵥ x) ≤ ν (A.map abs *ᵥ fun i ↦ |x i|) := by
    refine hν _ _ fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    calc abs (∑ j, A i j * x j)
      _ ≤ ∑ j, abs (A i j * x j) := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, abs (A i j) * abs (x j) := by simp [abs_mul]
      _ ≤ abs (∑ j, abs (A i j) * abs (x j)) := le_abs_self _
  calc ν (A *ᵥ x)
    _ ≤ ν (A.map abs *ᵥ fun i ↦ |x i|) := h1
    _ ≤ ‖toNormCLM ν (A.map abs)‖ * ν (fun i ↦ |x i|) :=
      (toNormCLM ν (A.map abs)).le_opNorm (toCoordinateNorm ν (fun i ↦ |x i|))
    _ = ‖toNormCLM ν (A.map abs)‖ * ν x := by rw [habs_x]

/-- For a monotonic norm, `0 ≤ A ≤ B` entrywise implies `‖toNormCLM ν A‖ ≤ ‖toNormCLM ν B‖`. -/
theorem CoordinateNorm.IsMonotonic.opNorm_toNormCLM_mono {ν : CoordinateNorm n}
    (hν : ν.IsMonotonic) {A B : Matrix n n ℝ} (hA : A.IsEntrywiseNonneg)
    (hAB : ∀ i j, A i j ≤ B i j) : ‖toNormCLM ν A‖ ≤ ‖toNormCLM ν B‖ := by
  refine opNorm_toNormCLM_le _ _ (norm_nonneg _) fun x ↦ ?_
  have habs_x : ν (fun i ↦ |x i|) = ν x := ((ν.isMonotonic_iff_isAbsolute.mp hν) x).symm
  have h1 : ν (A *ᵥ x) ≤ ν (B *ᵥ fun i ↦ |x i|) := by
    refine hν _ _ fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    calc abs (∑ j, A i j * x j)
      _ ≤ ∑ j, abs (A i j * x j) := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, A i j * abs (x j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hA i j)]
      _ ≤ ∑ j, B i j * abs (x j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
      _ ≤ abs (∑ j, B i j * abs (x j)) := le_abs_self _
  calc ν (A *ᵥ x)
    _ ≤ ν (B *ᵥ fun i ↦ |x i|) := h1
    _ ≤ ‖toNormCLM ν B‖ * ν (fun i ↦ |x i|) :=
      (toNormCLM ν B).le_opNorm (toCoordinateNorm ν (fun i ↦ |x i|))
    _ = ‖toNormCLM ν B‖ * ν x := by rw [habs_x]

/-- For a monotonic norm, if `A` is Metzler and `A ≤ B` entrywise (so `B` is also Metzler), then
`logNorm(toNormCLM ν A) ≤ logNorm(toNormCLM ν B)`. -/
theorem CoordinateNorm.IsMonotonic.logNorm_toNormCLM_mono_of_isMetzler
    {ν : CoordinateNorm n} (hν : ν.IsMonotonic) {A B : Matrix n n ℝ} (hA : A.IsMetzler)
    (hAB : ∀ i j, A i j ≤ B i j) :
    (toNormCLM ν A).logNorm ≤ (toNormCLM ν B).logNorm := by
  classical
  obtain ⟨τ₀, hτ₀, hnonneg⟩ := Matrix.isMetzler_iff_exists_pos_forall_one_add_smul_nonneg A |>.mp hA
  refine le_of_tendsto_of_tendsto (toNormCLM ν A).tendsto_div_norm_one_add_smul_nhdsGT
    (toNormCLM ν B).tendsto_div_norm_one_add_smul_nhdsGT ?_
  filter_upwards [Ioo_mem_nhdsGT hτ₀] with h hh
  have h1A : ((1 : Matrix n n ℝ) + h • A).IsEntrywiseNonneg := hnonneg h hh
  have h1AB : ∀ i j, ((1 : Matrix n n ℝ) + h • A) i j ≤ ((1 : Matrix n n ℝ) + h • B) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [mul_le_mul_of_nonneg_left (hAB i i) hh.1.le]
    · simp [hij, mul_le_mul_of_nonneg_left (hAB i j) hh.1.le]
  have hop := hν.opNorm_toNormCLM_mono h1A h1AB
  rw [toNormCLM_add, toNormCLM_one, toNormCLM_smul, toNormCLM_add, toNormCLM_one,
    toNormCLM_smul] at hop
  exact div_le_div_of_nonneg_right (sub_le_sub_right hop _) hh.1.le

end FintypeMonotonicMatrix

/-- A coordinate norm `ν` is **orthant-monotonic** if `x_i y_i ≥ 0` and `|x_i| ≤ |y_i|` for all
`i` implies `ν x ≤ ν y`. -/
def CoordinateNorm.IsOrthantMonotonic (ν : CoordinateNorm n) : Prop :=
  ∀ x y : n → ℝ, (∀ i, 0 ≤ x i * y i ∧ |x i| ≤ |y i|) → ν x ≤ ν y

/-- Definitional unfolding of `CoordinateNorm.IsOrthantMonotonic`. -/
theorem CoordinateNorm.isOrthantMonotonic_def (ν : CoordinateNorm n) :
    ν.IsOrthantMonotonic =
      (∀ x y : n → ℝ, (∀ i, 0 ≤ x i * y i ∧ |x i| ≤ |y i|) → ν x ≤ ν y) := by rfl

/-- Characterization of `CoordinateNorm.IsOrthantMonotonic`. -/
theorem CoordinateNorm.isOrthantMonotonic_iff {ν : CoordinateNorm n} :
    ν.IsOrthantMonotonic ↔
      ∀ x y : n → ℝ, (∀ i, 0 ≤ x i * y i ∧ |x i| ≤ |y i|) → ν x ≤ ν y := by rfl

/-- Apply `CoordinateNorm.IsOrthantMonotonic` to vectors `x, y : n → ℝ`. -/
theorem CoordinateNorm.IsOrthantMonotonic.apply {ν : CoordinateNorm n}
    (hν : ν.IsOrthantMonotonic) {x y : n → ℝ}
    (hxy : ∀ i, 0 ≤ x i * y i ∧ |x i| ≤ |y i|) : ν x ≤ ν y := by
  exact hν x y hxy

/-- Every monotonic coordinate norm is orthant-monotonic. -/
theorem CoordinateNorm.IsMonotonic.isOrthantMonotonic {ν : CoordinateNorm n}
    (hν : ν.IsMonotonic) : ν.IsOrthantMonotonic :=
  fun x y hxy ↦ hν x y fun i ↦ (hxy i).2

/-- Diagonal scaling preserves orthant-monotonicity of coordinate norms. -/
theorem CoordinateNorm.IsOrthantMonotonic.scale {ν : CoordinateNorm n}
    (hν : ν.IsOrthantMonotonic) (d : n → ℝ) (hd : ∀ i, d i ≠ 0) :
    (ν.scale d hd).IsOrthantMonotonic := by
  intro x y hxy
  refine hν _ _ fun i ↦ ⟨?_, ?_⟩
  · have hmul : (d i * x i) * (d i * y i) = (d i) ^ 2 * (x i * y i) := by ring
    rw [hmul]
    exact mul_nonneg (sq_nonneg _) (hxy i).1
  · simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (hxy i).2 (abs_nonneg _)

/-- **Coordinate-projection characterization**: `ν` is orthant-monotonic if and only if zeroing
any single coordinate never increases `ν`. -/
theorem CoordinateNorm.isOrthantMonotonic_iff_update_zero [Finite n] [DecidableEq n]
    (ν : CoordinateNorm n) :
    ν.IsOrthantMonotonic ↔ ∀ (x : n → ℝ) (j : n), ν (Function.update x j 0) ≤ ν x := by
  have := Fintype.ofFinite n
  constructor
  · intro hom x j
    refine hom (Function.update x j 0) x fun i ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, mul_self_nonneg]
  · intro hproj x y hxy
    suffices h : ∀ (s : Finset n) (z : n → ℝ),
        (∀ i ∉ s, z i = y i) → (∀ i ∈ s, z i = x i) → ν z ≤ ν y by
      exact h Finset.univ x (by simp) (fun i _ ↦ rfl)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z hz _
      have heq : z = y := funext fun i ↦ hz i (Finset.notMem_empty i)
      rw [heq]
    | @insert j s hj ih =>
      intro z hz_out hz_in
      let z_prev : n → ℝ := Function.update z j (y j)
      have hz_prev_le : ν z_prev ≤ ν y := by
        refine ih z_prev ?_ ?_
        · intro i hi
          by_cases hij : i = j
          · subst hij; simp [z_prev]
          · simp [z_prev, hij, hz_out i (by simp [hi, hij])]
        · intro i hi
          have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [z_prev, hij, hz_in i (Finset.mem_insert_of_mem hi)]
      have hstep : ν z ≤ ν z_prev := by
        have hzj : z j = x j := hz_in j (Finset.mem_insert_self j s)
        rcases eq_or_ne (y j) 0 with hyj0 | hyj_ne
        · have hxj0 : x j = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hyj0] using (hxy j).2)
            (abs_nonneg _))
          have heq : z = z_prev := by
            ext i; by_cases hij : i = j
            · subst hij; simp [z_prev, hzj, hxj0, hyj0]
            · simp [z_prev, hij]
          rw [heq]
        · let t₀ : ℝ := x j / y j
          have ht_bounds : 0 ≤ t₀ ∧ t₀ ≤ 1 := by
            refine ⟨?_, ?_⟩
            · rw [div_nonneg_iff]
              rcases lt_trichotomy (y j) 0 with hy_neg | hy0 | hy_pos
              · right
                refine ⟨?_, hy_neg.le⟩
                by_contra! hx_pos
                nlinarith [(hxy j).1]
              · exact absurd hy0 hyj_ne
              · left
                refine ⟨?_, hy_pos.le⟩
                by_contra! hx_neg
                nlinarith [(hxy j).1]
            · rcases lt_trichotomy (y j) 0 with hy_neg | hy0 | hy_pos
              · rw [div_le_iff_of_neg hy_neg]
                have hx_nonpos : x j ≤ 0 := by
                  by_contra! hx_pos; nlinarith [(hxy j).1]
                have habs := (hxy j).2
                rw [abs_of_nonpos hx_nonpos, abs_of_neg hy_neg] at habs
                linarith
              · exact absurd hy0 hyj_ne
              · rw [div_le_one hy_pos]
                have hx_nonneg : 0 ≤ x j := by
                  by_contra! hx_neg; nlinarith [(hxy j).1]
                have habs := (hxy j).2
                rw [abs_of_nonneg hx_nonneg, abs_of_pos hy_pos] at habs
                linarith
          have hz_comb : z = t₀ • z_prev + (1 - t₀) • Function.update z_prev j 0 := by
            ext i
            by_cases hij : i = j
            · subst hij
              simp only [z_prev, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                hzj, t₀]
              field_simp [hyj_ne]
              ring
            · simp only [z_prev, Function.update_of_ne hij, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul]
              ring
          have hproj_mul : (1 - t₀) * ν (Function.update z_prev j 0) ≤ (1 - t₀) * ν z_prev :=
            mul_le_mul_of_nonneg_left (hproj z_prev j) (by linarith [ht_bounds.2])
          calc ν z
            _ = ν (t₀ • z_prev + (1 - t₀) • Function.update z_prev j 0) := by rw [hz_comb]
            _ ≤ ν (t₀ • z_prev) + ν ((1 - t₀) • Function.update z_prev j 0) :=
              map_add_le_add ν _ _
            _ = t₀ * ν z_prev + (1 - t₀) * ν (Function.update z_prev j 0) := by
              rw [map_smul_eq_mul, map_smul_eq_mul,
                Real.norm_of_nonneg ht_bounds.1, Real.norm_of_nonneg (by linarith [ht_bounds.2])]
            _ ≤ t₀ * ν z_prev + (1 - t₀) * ν z_prev := by linarith
            _ = ν z_prev := by ring
      exact hstep.trans hz_prev_le

section FintypeOrthantMatrix
variable [Fintype n]

/-- **Funderlic's Theorem (1979)**: a coordinate norm `ν` is orthant-monotonic if and only if
`‖toNormCLM ν (Matrix.diagonal d)‖ = max_i d_i` for every nonnegative `d : n → ℝ`. -/
theorem CoordinateNorm.isOrthantMonotonic_iff_opNorm_toNormCLM_diagonal_nonneg
    [DecidableEq n] [Nonempty n] (ν : CoordinateNorm n) :
    ν.IsOrthantMonotonic ↔
      ∀ d : n → ℝ, (∀ i, 0 ≤ d i) →
        ‖toNormCLM ν (Matrix.diagonal d)‖ = Finset.univ.sup' Finset.univ_nonempty d := by
  constructor
  · intro hom d hd
    set M := Finset.univ.sup' Finset.univ_nonempty d
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    have hM_nonneg : 0 ≤ M := by
      change 0 ≤ Finset.univ.sup' Finset.univ_nonempty d
      rw [hi₀]
      exact hd i₀
    refine le_antisymm ?_ ?_
    · refine opNorm_toNormCLM_le _ _ hM_nonneg fun x ↦ ?_
      have hle : ν (Matrix.diagonal d *ᵥ x) ≤ ν (M • x) := by
        refine hom _ _ fun i ↦ ?_
        have hdi : 0 ≤ d i := hd i
        have hdiM : d i ≤ M := Finset.le_sup' d (Finset.mem_univ i)
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        refine ⟨?_, ?_⟩
        · have hprod : (d i * x i) * (M * x i) = (d i * M) * (x i) ^ 2 := by ring
          rw [hprod]
          exact mul_nonneg (mul_nonneg hdi hM_nonneg) (sq_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_nonneg hdi, abs_of_nonneg hM_nonneg]
          exact mul_le_mul_of_nonneg_right hdiM (abs_nonneg _)
      rw [map_smul_eq_mul, Real.norm_of_nonneg hM_nonneg] at hle
      exact hle
    · let ei : n → ℝ := Pi.single i₀ 1
      have hei_ne : ei ≠ 0 := by
        intro h0
        have h1 := congrFun h0 i₀
        simp [ei] at h1
      have hmul_ei : Matrix.diagonal d *ᵥ ei = M • ei := by
        ext i
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [ei, M, hi₀]
        · simp [ei, hii₀]
      have hstep := le_opNorm_toNormCLM_of_ne_zero ν (Matrix.diagonal d) hei_ne
      rw [hmul_ei, map_smul_eq_mul, Real.norm_of_nonneg hM_nonneg,
        mul_div_cancel_right₀ _ (ν.pos_of_ne_zero hei_ne).ne'] at hstep
      exact hstep
  · intro hdiag x y hxy
    let d : n → ℝ := fun i ↦ if y i = 0 then 0 else |x i| / |y i|
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
      dsimp [d]; split_ifs
      · exact le_rfl
      · exact div_nonneg (abs_nonneg _) (abs_nonneg _)
    have hd_le_one : ∀ i, d i ≤ 1 := fun i ↦ by
      dsimp [d]; split_ifs with hy0
      · exact zero_le_one
      · exact (div_le_one (abs_pos.mpr hy0)).mpr (hxy i).2
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty d ≤ 1 :=
      Finset.sup'_le _ _ fun i _ ↦ hd_le_one i
    have hmul : Matrix.diagonal d *ᵥ y = x := by
      ext i
      simp only [Matrix.mulVec_diagonal, d]
      split_ifs with hy0
      · rw [hy0, mul_zero]
        have hx0 : |x i| ≤ 0 := by simpa [hy0] using (hxy i).2
        exact (abs_eq_zero.mp (le_antisymm hx0 (abs_nonneg _))).symm
      · rcases lt_trichotomy (y i) 0 with hy_neg | hy0' | hy_pos
        · have hx_nonpos : x i ≤ 0 := by
            by_contra! hx_pos; nlinarith [(hxy i).1]
          rw [abs_of_nonpos hx_nonpos, abs_of_neg hy_neg]
          field_simp [hy0]
        · exact absurd hy0' hy0
        · have hx_nonneg : 0 ≤ x i := by
            by_contra! hx_neg; nlinarith [(hxy i).1]
          rw [abs_of_nonneg hx_nonneg, abs_of_pos hy_pos]
          field_simp [hy0]
    have hstep := (toNormCLM ν (Matrix.diagonal d)).le_opNorm (toCoordinateNorm ν y)
    change ν (Matrix.diagonal d *ᵥ y) ≤ ‖toNormCLM ν (Matrix.diagonal d)‖ * ν y at hstep
    rw [hmul, hdiag d hd_nonneg] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_right hsup_le (apply_nonneg ν y)).trans_eq (one_mul _))

/-- **Bauer--Stoer--Witzgall diagonal characterization**: `ν` is monotonic if and only if
`‖toNormCLM ν (Matrix.diagonal d)‖ = max_i |d_i|` for every `d : n → ℝ`. -/
theorem CoordinateNorm.isMonotonic_iff_opNorm_toNormCLM_diagonal
    [DecidableEq n] [Nonempty n] (ν : CoordinateNorm n) :
    ν.IsMonotonic ↔
      ∀ d : n → ℝ,
        ‖toNormCLM ν (Matrix.diagonal d)‖ =
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|) := by
  constructor
  · intro hmono d
    set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|)
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |d i|)
    have hM_nonneg : 0 ≤ M := by
      change 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|)
      rw [hi₀]
      exact abs_nonneg (d i₀)
    refine le_antisymm ?_ ?_
    · refine opNorm_toNormCLM_le _ _ hM_nonneg fun x ↦ ?_
      have hle : ν (Matrix.diagonal d *ᵥ x) ≤ ν (M • x) := by
        refine hmono _ _ fun i ↦ ?_
        have hdiM : |d i| ≤ M := Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg hM_nonneg]
        exact mul_le_mul_of_nonneg_right hdiM (abs_nonneg _)
      rw [map_smul_eq_mul, Real.norm_of_nonneg hM_nonneg] at hle
      exact hle
    · let ei : n → ℝ := Pi.single i₀ 1
      have hei_ne : ei ≠ 0 := fun h0 ↦ by
        have h1 := congrFun h0 i₀
        simp [ei] at h1
      have hmul_ei : Matrix.diagonal d *ᵥ ei = d i₀ • ei := by
        ext i; by_cases hii₀ : i = i₀
        · subst hii₀; simp [ei]
        · simp [ei, hii₀]
      have hstep := le_opNorm_toNormCLM_of_ne_zero ν (Matrix.diagonal d) hei_ne
      rw [hmul_ei, map_smul_eq_mul, Real.norm_eq_abs, ← hi₀,
        mul_div_cancel_right₀ _ (ν.pos_of_ne_zero hei_ne).ne'] at hstep
      exact hstep
  · intro hdiag
    rw [CoordinateNorm.isMonotonic_iff_isAbsolute]
    intro x
    let s : n → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
    have hs_abs : ∀ i, |s i| = 1 := fun i ↦ by
      dsimp [s]; split_ifs <;> norm_num
    have hsup_s : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |s i|) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hs_abs i).le) ?_
      obtain ⟨i₀⟩ := ‹Nonempty n›
      exact (hs_abs i₀).symm.le.trans (Finset.le_sup' (fun i ↦ |s i|) (Finset.mem_univ i₀))
    have hdiag_s : ‖toNormCLM ν (Matrix.diagonal s)‖ = 1 := by
      rw [hdiag s, hsup_s]
    have h1 : Matrix.diagonal s *ᵥ x = fun i ↦ |x i| := by
      ext i; simp only [Matrix.mulVec_diagonal, s]
      split_ifs with hx
      · rw [one_mul, abs_of_nonneg hx]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hx)]
    have h2 : Matrix.diagonal s *ᵥ (fun i ↦ |x i|) = x := by
      ext i; simp only [Matrix.mulVec_diagonal, s]
      split_ifs with hx
      · rw [one_mul, abs_of_nonneg hx]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hx), neg_neg]
    have hle1 := (toNormCLM ν (Matrix.diagonal s)).le_opNorm (toCoordinateNorm ν x)
    change ν (Matrix.diagonal s *ᵥ x) ≤ ‖toNormCLM ν (Matrix.diagonal s)‖ * ν x at hle1
    rw [h1, hdiag_s, one_mul] at hle1
    have hle2 := (toNormCLM ν (Matrix.diagonal s)).le_opNorm (toCoordinateNorm ν (fun i ↦ |x i|))
    change ν (Matrix.diagonal s *ᵥ fun i ↦ |x i|) ≤
      ‖toNormCLM ν (Matrix.diagonal s)‖ * ν (fun i ↦ |x i|) at hle2
    rw [h2, hdiag_s, one_mul] at hle2
    exact le_antisymm hle2 hle1

end FintypeOrthantMatrix
end CoordinateNormDef
end Matrix
