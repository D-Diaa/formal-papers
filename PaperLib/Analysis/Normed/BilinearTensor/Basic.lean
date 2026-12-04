module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite Rank-One Bilinear Decompositions, Growth Factors, and Riesz Helpers

This module establishes the foundational framework for finite rank-one decompositions of bounded
real bilinear operators `B : U →L[ℝ] V →L[ℝ] W` between seminormed or normed real spaces.
A rank-one bilinear operator `rankOneBilin φ ψ w` maps `(u, v)` to `(φ u * ψ v) • w`, and a
`BilinearDecomp U V W` bundles a finite family of `rank` triples `(φᵢ, ψᵢ, wᵢ)` together with its
evaluated bilinear operator `D.eval` and its growth factor
`D.growthFactor = ∑ i, ‖φᵢ‖ * ‖ψᵢ‖ * ‖wᵢ‖`.

In addition, this module supplies canonical Riesz dual and bilinear-operator helpers directly on
Mathlib's `EuclideanSpace ℝ (Fin n)` and on `Matrix m n 𝕜` equipped with the scoped Frobenius
inner product (`open scoped Matrix.Norms.Frobenius` from `TauCeti.Analysis.Matrix.Frobenius`),
avoiding bespoke wrapper types.

## Main definitions

* `PaperLib.BilinearTensor.rankOneBilin`: the continuous rank-one bilinear map
  `(u, v) ↦ (φ u * ψ v) • w`.
* `PaperLib.BilinearTensor.BilinearDecomp`: finite rank-one bilinear decomposition structure with
  evaluation `eval`, predicate `IsDecompOf`, `growthFactor`, and operations `zero`, `single`,
  `add`, `smul`, `padZero`, and `mapIsometry`.
* `PaperLib.BilinearTensor.congrBilinIsometry`: transport of a bounded bilinear map along linear
  isometric equivalences.
* `PaperLib.BilinearTensor.euclideanLinearFunctional`,
  `PaperLib.BilinearTensor.euclideanDualEquiv`, `PaperLib.BilinearTensor.euclideanVec2`: Riesz
  dual and 2-vector helpers on `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.Matrix.frobeniusTraceFunctional`, `PaperLib.Matrix.frobeniusInnerFunctional`,
  `PaperLib.Matrix.frobeniusMulCLM`: Frobenius Riesz trace functionals and continuous matrix
  multiplication directly on `Matrix m n 𝕜`.

## Main results

* `PaperLib.BilinearTensor.norm_rankOneBilin`, `PaperLib.BilinearTensor.continuous_rankOneBilin`:
  exact operator norm and joint continuity of rank-one bilinear operators.
* `PaperLib.BilinearTensor.BilinearDecomp.norm_eval_le_growthFactor`,
  `PaperLib.BilinearTensor.norm_congrBilinIsometry`: operator-norm domination and isometric
  invariance.
* `PaperLib.BilinearTensor.exists_isDecompOf`: every continuous bilinear map on
  finite-dimensional real normed spaces admits a finite rank-one decomposition.
* `PaperLib.Matrix.norm_frobeniusTraceFunctional`,
  `PaperLib.Matrix.exists_eq_frobeniusTraceFunctional`,
  `PaperLib.Matrix.norm_frobeniusInnerFunctional`,
  `PaperLib.Matrix.exists_eq_frobeniusInnerFunctional`, `PaperLib.Matrix.norm_frobeniusMulCLM_le`:
  Frobenius Riesz representation and submultiplicativity operator-norm bound.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002,
  DOI `10.1007/978-1-4471-3903-4`.
* A. Defant and K. Floret, *Tensor Norms and Operator Ideals*, North-Holland, 1993,
  DOI `10.1016/s0304-0208(08)x7019-7`.
* J. M. Landsberg, *Tensors: Geometry and Applications*, AMS GSM 128, 2011,
  DOI `10.1090/gsm/128`.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace PaperLib.BilinearTensor

section RankOne

variable {U V W : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- The continuous rank-one bilinear operator sending `(u, v)` to `(φ u * ψ v) • w`. -/
noncomputable def rankOneBilin (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    U →L[ℝ] V →L[ℝ] W :=
  φ.smulRight (ψ.smulRight w)

theorem rankOneBilin_def (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin φ ψ w = φ.smulRight (ψ.smulRight w) :=
  by rfl

@[simp]
theorem rankOneBilin_apply (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) (u : U) (v : V) :
    rankOneBilin φ ψ w u v = (φ u * ψ v) • w := by
  simp [rankOneBilin, smul_smul]

@[simp]
theorem rankOneBilin_zero_left (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin (0 : StrongDual ℝ U) ψ w = 0 := by
  ext u v
  simp

@[simp]
theorem rankOneBilin_zero_mid (φ : StrongDual ℝ U) (w : W) :
    rankOneBilin φ (0 : StrongDual ℝ V) w = 0 := by
  ext u v
  simp

@[simp]
theorem rankOneBilin_zero_right (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) :
    rankOneBilin φ ψ (0 : W) = 0 := by
  ext u v
  simp

@[simp]
theorem rankOneBilin_smul_left (c : ℝ) (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin (c • φ) ψ w = c • rankOneBilin φ ψ w := by
  ext u v
  simp [mul_assoc, smul_smul]

@[simp]
theorem rankOneBilin_smul_mid (c : ℝ) (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin φ (c • ψ) w = c • rankOneBilin φ ψ w := by
  ext u v
  simp only [rankOneBilin_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
  ring_nf

@[simp]
theorem rankOneBilin_smul_right (c : ℝ) (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin φ ψ (c • w) = c • rankOneBilin φ ψ w := by
  ext u v
  simp only [rankOneBilin_apply, FunLike.coe_smul, Pi.smul_apply, smul_smul]
  ring_nf

@[simp]
theorem rankOneBilin_neg_left (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin (-φ) ψ w = -rankOneBilin φ ψ w := by
  ext u v
  simp

@[simp]
theorem rankOneBilin_neg_mid (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin φ (-ψ) w = -rankOneBilin φ ψ w := by
  ext u v
  simp

@[simp]
theorem rankOneBilin_neg_right (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    rankOneBilin φ ψ (-w) = -rankOneBilin φ ψ w := by
  ext u v
  simp

/-- Pointwise norm of a rank-one bilinear operator. -/
theorem norm_rankOneBilin_apply (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W)
    (u : U) (v : V) :
    ‖rankOneBilin φ ψ w u v‖ = |φ u| * |ψ v| * ‖w‖ := by
  simp [norm_smul]

/-- Pointwise operator-norm bound for a rank-one bilinear operator. -/
theorem norm_rankOneBilin_apply_le (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W)
    (u : U) (v : V) :
    ‖rankOneBilin φ ψ w u v‖ ≤ ‖φ‖ * ‖ψ‖ * ‖w‖ * ‖u‖ * ‖v‖ := by
  rw [norm_rankOneBilin_apply]
  have hφ : |φ u| ≤ ‖φ‖ * ‖u‖ := φ.le_opNorm u
  have hψ : |ψ v| ≤ ‖ψ‖ * ‖v‖ := ψ.le_opNorm v
  have hmul : |φ u| * |ψ v| ≤ (‖φ‖ * ‖u‖) * (‖ψ‖ * ‖v‖) :=
    mul_le_mul hφ hψ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    |φ u| * |ψ v| * ‖w‖ ≤ (‖φ‖ * ‖u‖) * (‖ψ‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right hmul (norm_nonneg w)
    _ = ‖φ‖ * ‖ψ‖ * ‖w‖ * ‖u‖ * ‖v‖ := by ring

/-- Exact operator norm of a rank-one bilinear map: `‖rankOneBilin φ ψ w‖ = ‖φ‖ * ‖ψ‖ * ‖w‖`. -/
@[simp]
theorem norm_rankOneBilin (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    ‖rankOneBilin φ ψ w‖ = ‖φ‖ * ‖ψ‖ * ‖w‖ := by
  rw [rankOneBilin_def, ContinuousLinearMap.norm_smulRight_apply,
    ContinuousLinearMap.norm_smulRight_apply, mul_assoc]

/-- The map `(φ, ψ, w) ↦ rankOneBilin φ ψ w` is jointly continuous. -/
theorem continuous_rankOneBilin :
    Continuous (fun p : StrongDual ℝ U × StrongDual ℝ V × W ↦ rankOneBilin p.1 p.2.1 p.2.2) := by
  have h₂ : Continuous (fun q : StrongDual ℝ V × W ↦ q.1.smulRight q.2) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := V) (F := W)).continuous
  have h₁ : Continuous (fun r : StrongDual ℝ U × (V →L[ℝ] W) ↦ r.1.smulRight r.2) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := U) (F := V →L[ℝ] W)).continuous
  exact h₁.comp (continuous_fst.prodMk (h₂.comp continuous_snd))

end RankOne

/-- A finite rank-one bilinear decomposition `∑ i : Fin rank, rankOneBilin (φ i) (ψ i) (w i)`
between real seminormed spaces. -/
@[ext]
structure BilinearDecomp (U V W : Type*)
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- The number of rank-one summands. -/
  rank : ℕ
  /-- The first-slot continuous linear functionals. -/
  φ : Fin rank → StrongDual ℝ U
  /-- The second-slot continuous linear functionals. -/
  ψ : Fin rank → StrongDual ℝ V
  /-- The output vectors in `W`. -/
  w : Fin rank → W

section Decomp

variable {U V W U' V' W' : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]
  [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
  [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
  [SeminormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The bounded bilinear operator represented by a finite rank-one decomposition `D`. -/
noncomputable def BilinearDecomp.eval (D : BilinearDecomp U V W) : U →L[ℝ] V →L[ℝ] W :=
  ∑ i : Fin D.rank, rankOneBilin (D.φ i) (D.ψ i) (D.w i)

theorem BilinearDecomp.eval_def (D : BilinearDecomp U V W) :
    D.eval = ∑ i : Fin D.rank, rankOneBilin (D.φ i) (D.ψ i) (D.w i) :=
  by rfl

@[simp]
theorem BilinearDecomp.eval_apply (D : BilinearDecomp U V W) (u : U) (v : V) :
    D.eval u v = ∑ i : Fin D.rank, (D.φ i u * D.ψ i v) • D.w i := by
  simp [BilinearDecomp.eval]

/-- Predicate asserting that `D` is a finite rank-one decomposition of the bilinear operator `B`. -/
def BilinearDecomp.IsDecompOf (D : BilinearDecomp U V W) (B : U →L[ℝ] V →L[ℝ] W) : Prop :=
  D.eval = B

@[simp]
theorem BilinearDecomp.isDecompOf_iff (D : BilinearDecomp U V W) (B : U →L[ℝ] V →L[ℝ] W) :
    D.IsDecompOf B ↔ D.eval = B :=
  by rfl

/-- The growth factor `∑ i, ‖φᵢ‖ * ‖ψᵢ‖ * ‖wᵢ‖` (also called the projective or nuclear cost) of a
finite rank-one bilinear decomposition `D`. -/
noncomputable def BilinearDecomp.growthFactor (D : BilinearDecomp U V W) : ℝ :=
  ∑ i : Fin D.rank, ‖D.φ i‖ * ‖D.ψ i‖ * ‖D.w i‖

theorem BilinearDecomp.growthFactor_def (D : BilinearDecomp U V W) :
    D.growthFactor = ∑ i : Fin D.rank, ‖D.φ i‖ * ‖D.ψ i‖ * ‖D.w i‖ :=
  by rfl

/-- The growth factor of any bilinear decomposition is nonnegative. -/
theorem BilinearDecomp.growthFactor_nonneg (D : BilinearDecomp U V W) : 0 ≤ D.growthFactor :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Pointwise norm estimate for the evaluation of a bilinear decomposition by its growth factor. -/
theorem BilinearDecomp.norm_eval_apply_le (D : BilinearDecomp U V W) (u : U) (v : V) :
    ‖D.eval u v‖ ≤ D.growthFactor * ‖u‖ * ‖v‖ := by
  rw [BilinearDecomp.eval_apply, BilinearDecomp.growthFactor_def, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa only [rankOneBilin_apply] using norm_rankOneBilin_apply_le (D.φ i) (D.ψ i) (D.w i) u v

/-- The operator norm of `D.eval` is bounded above by the growth factor of `D`. -/
theorem BilinearDecomp.norm_eval_le_growthFactor (D : BilinearDecomp U V W) :
    ‖D.eval‖ ≤ D.growthFactor := by
  rw [BilinearDecomp.eval_def, BilinearDecomp.growthFactor_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_rankOneBilin]

/-- The empty (rank-`0`) decomposition representing the zero bilinear operator. -/
def BilinearDecomp.zero : BilinearDecomp U V W where
  rank := 0
  φ := Fin.elim0
  ψ := Fin.elim0
  w := Fin.elim0

@[simp]
theorem BilinearDecomp.rank_zero : (BilinearDecomp.zero (U := U) (V := V) (W := W)).rank = 0 :=
  by rfl

@[simp]
theorem BilinearDecomp.eval_zero :
    (BilinearDecomp.zero (U := U) (V := V) (W := W)).eval = 0 := by
  dsimp only [BilinearDecomp.eval, BilinearDecomp.zero]
  simp

@[simp]
theorem BilinearDecomp.growthFactor_zero :
    (BilinearDecomp.zero (U := U) (V := V) (W := W)).growthFactor = 0 := by
  dsimp only [BilinearDecomp.growthFactor, BilinearDecomp.zero]
  simp

/-- A rank-`1` decomposition with a single term `(φ, ψ, w)`. -/
def BilinearDecomp.single (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    BilinearDecomp U V W where
  rank := 1
  φ := fun _ ↦ φ
  ψ := fun _ ↦ ψ
  w := fun _ ↦ w

@[simp]
theorem BilinearDecomp.rank_single (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    (BilinearDecomp.single φ ψ w).rank = 1 :=
  by rfl

@[simp]
theorem BilinearDecomp.eval_single (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    (BilinearDecomp.single φ ψ w).eval = rankOneBilin φ ψ w := by
  dsimp only [BilinearDecomp.eval, BilinearDecomp.single]
  simp

@[simp]
theorem BilinearDecomp.growthFactor_single (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    (BilinearDecomp.single φ ψ w).growthFactor = ‖φ‖ * ‖ψ‖ * ‖w‖ := by
  dsimp only [BilinearDecomp.growthFactor, BilinearDecomp.single]
  simp

/-- Concatenation of two finite rank-one bilinear decompositions. -/
def BilinearDecomp.add (D₁ D₂ : BilinearDecomp U V W) : BilinearDecomp U V W where
  rank := D₁.rank + D₂.rank
  φ := Fin.addCases D₁.φ D₂.φ
  ψ := Fin.addCases D₁.ψ D₂.ψ
  w := Fin.addCases D₁.w D₂.w

@[simp]
theorem BilinearDecomp.rank_add (D₁ D₂ : BilinearDecomp U V W) :
    (D₁.add D₂).rank = D₁.rank + D₂.rank :=
  by rfl

@[simp]
theorem BilinearDecomp.eval_add (D₁ D₂ : BilinearDecomp U V W) :
    (D₁.add D₂).eval = D₁.eval + D₂.eval := by
  dsimp only [BilinearDecomp.eval, BilinearDecomp.add]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

@[simp]
theorem BilinearDecomp.growthFactor_add (D₁ D₂ : BilinearDecomp U V W) :
    (D₁.add D₂).growthFactor = D₁.growthFactor + D₂.growthFactor := by
  dsimp only [BilinearDecomp.growthFactor, BilinearDecomp.add]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

/-- Scalar multiplication of a decomposition, scaling each output vector `wᵢ` by `c`. -/
def BilinearDecomp.smul (c : ℝ) (D : BilinearDecomp U V W) : BilinearDecomp U V W where
  rank := D.rank
  φ := D.φ
  ψ := D.ψ
  w := fun i ↦ c • D.w i

@[simp]
theorem BilinearDecomp.rank_smul (c : ℝ) (D : BilinearDecomp U V W) :
    (D.smul c).rank = D.rank :=
  by rfl

@[simp]
theorem BilinearDecomp.eval_smul (c : ℝ) (D : BilinearDecomp U V W) :
    (D.smul c).eval = c • D.eval := by
  dsimp only [BilinearDecomp.eval, BilinearDecomp.smul]
  simp only [rankOneBilin_smul_right, Finset.smul_sum]

@[simp]
theorem BilinearDecomp.growthFactor_smul (c : ℝ) (D : BilinearDecomp U V W) :
    (D.smul c).growthFactor = |c| * D.growthFactor := by
  dsimp only [BilinearDecomp.growthFactor, BilinearDecomp.smul]
  simp only [norm_smul, Real.norm_eq_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Pad a decomposition by `k` zero rank-one summands, increasing its `rank` by `k` while leaving
both `eval` and `growthFactor` unchanged. -/
def BilinearDecomp.padZero (D : BilinearDecomp U V W) (k : ℕ) : BilinearDecomp U V W where
  rank := D.rank + k
  φ := Fin.addCases D.φ (fun _ ↦ 0)
  ψ := Fin.addCases D.ψ (fun _ ↦ 0)
  w := Fin.addCases D.w (fun _ ↦ 0)

@[simp]
theorem BilinearDecomp.rank_padZero (D : BilinearDecomp U V W) (k : ℕ) :
    (D.padZero k).rank = D.rank + k :=
  by rfl

@[simp]
theorem BilinearDecomp.eval_padZero (D : BilinearDecomp U V W) (k : ℕ) :
    (D.padZero k).eval = D.eval := by
  dsimp only [BilinearDecomp.eval, BilinearDecomp.padZero]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, rankOneBilin_zero_left,
    Finset.sum_const_zero, add_zero]

@[simp]
theorem BilinearDecomp.growthFactor_padZero (D : BilinearDecomp U V W) (k : ℕ) :
    (D.padZero k).growthFactor = D.growthFactor := by
  dsimp only [BilinearDecomp.growthFactor, BilinearDecomp.padZero]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, norm_zero, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Transport a bounded bilinear operator `B : U →L[ℝ] V →L[ℝ] W` along linear isometric
equivalences `eU : U ≃ₗᵢ[ℝ] U'`, `eV : V ≃ₗᵢ[ℝ] V'`, and `eW : W ≃ₗᵢ[ℝ] W'`. -/
noncomputable def congrBilinIsometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) : U' →L[ℝ] V' →L[ℝ] W' :=
  ((ContinuousLinearMap.compL ℝ V' W W' eW.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ V' V W).flip eV.symm.toLinearIsometry.toContinuousLinearMap)).comp
    (B.comp eU.symm.toLinearIsometry.toContinuousLinearMap)

@[simp]
theorem congrBilinIsometry_apply
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) (u' : U') (v' : V') :
    congrBilinIsometry eU eV eW B u' v' = eW (B (eU.symm u') (eV.symm v')) :=
  by rfl

@[simp]
theorem congrBilinIsometry_zero
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W') :
    congrBilinIsometry eU eV eW (0 : U →L[ℝ] V →L[ℝ] W) = 0 := by
  ext u' v'
  simp

@[simp]
theorem congrBilinIsometry_add
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B₁ B₂ : U →L[ℝ] V →L[ℝ] W) :
    congrBilinIsometry eU eV eW (B₁ + B₂) =
      congrBilinIsometry eU eV eW B₁ + congrBilinIsometry eU eV eW B₂ := by
  ext u' v'
  simp

@[simp]
theorem congrBilinIsometry_sub
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B₁ B₂ : U →L[ℝ] V →L[ℝ] W) :
    congrBilinIsometry eU eV eW (B₁ - B₂) =
      congrBilinIsometry eU eV eW B₁ - congrBilinIsometry eU eV eW B₂ := by
  ext u' v'
  simp

@[simp]
theorem congrBilinIsometry_smul
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (c : ℝ) (B : U →L[ℝ] V →L[ℝ] W) :
    congrBilinIsometry eU eV eW (c • B) = c • congrBilinIsometry eU eV eW B := by
  ext u' v'
  simp

@[simp]
theorem congrBilinIsometry_symm_self
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) :
    congrBilinIsometry eU.symm eV.symm eW.symm (congrBilinIsometry eU eV eW B) = B := by
  ext u v
  simp

@[simp]
theorem congrBilinIsometry_self_symm
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B' : U' →L[ℝ] V' →L[ℝ] W') :
    congrBilinIsometry eU eV eW (congrBilinIsometry eU.symm eV.symm eW.symm B') = B' := by
  ext u' v'
  simp

private lemma norm_congrBilinIsometry_le
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) :
    ‖congrBilinIsometry eU eV eW B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u' ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg u'))
    fun v' ↦ ?_
  rw [congrBilinIsometry_apply, eW.norm_map]
  calc
    ‖B (eU.symm u') (eV.symm v')‖ ≤ ‖B (eU.symm u')‖ * ‖eV.symm v'‖ :=
      (B (eU.symm u')).le_opNorm _
    _ ≤ (‖B‖ * ‖eU.symm u'‖) * ‖eV.symm v'‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ * ‖u'‖ * ‖v'‖ := by rw [eU.symm.norm_map, eV.symm.norm_map]

/-- Transporting a bounded bilinear map along linear isometric equivalences preserves its operator
norm. -/
@[simp]
theorem norm_congrBilinIsometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) :
    ‖congrBilinIsometry eU eV eW B‖ = ‖B‖ := by
  refine le_antisymm (norm_congrBilinIsometry_le eU eV eW B) ?_
  simpa only [congrBilinIsometry_symm_self] using
    norm_congrBilinIsometry_le eU.symm eV.symm eW.symm (congrBilinIsometry eU eV eW B)

/-- Transport a finite rank-one bilinear decomposition along linear isometric equivalences. -/
noncomputable def BilinearDecomp.mapIsometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (D : BilinearDecomp U V W) : BilinearDecomp U' V' W' where
  rank := D.rank
  φ := fun i ↦ (D.φ i).comp eU.symm.toLinearIsometry.toContinuousLinearMap
  ψ := fun i ↦ (D.ψ i).comp eV.symm.toLinearIsometry.toContinuousLinearMap
  w := fun i ↦ eW (D.w i)

@[simp]
theorem BilinearDecomp.rank_mapIsometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (D : BilinearDecomp U V W) :
    (D.mapIsometry eU eV eW).rank = D.rank :=
  by rfl

@[simp]
theorem BilinearDecomp.eval_mapIsometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (D : BilinearDecomp U V W) :
    (D.mapIsometry eU eV eW).eval = congrBilinIsometry eU eV eW D.eval := by
  ext u' v'
  simp [BilinearDecomp.mapIsometry, map_sum, map_smul]

private lemma norm_comp_isometryEquiv_symm {E E' : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃ₗᵢ[ℝ] E') (φ : StrongDual ℝ E) :
    ‖φ.comp e.symm.toLinearIsometry.toContinuousLinearMap‖ = ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x' ↦ ?_
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, e.symm.norm_map] using φ.le_opNorm (e.symm x')
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h := (φ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e x)
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
      e.norm_map] using h

@[simp]
theorem BilinearDecomp.growthFactor_mapIsometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (D : BilinearDecomp U V W) :
    (D.mapIsometry eU eV eW).growthFactor = D.growthFactor := by
  dsimp only [BilinearDecomp.growthFactor, BilinearDecomp.mapIsometry]
  simp only [norm_comp_isometryEquiv_symm, eW.norm_map]

end Decomp

section FiniteDimensionalExistence

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every continuous bilinear map from finite-dimensional real normed spaces `U`, `V` into a real
normed space `W` admits a finite rank-one decomposition of rank `finrank ℝ U * finrank ℝ V`. -/
theorem exists_isDecompOf_rank_eq_mul_finrank (B : U →L[ℝ] V →L[ℝ] W) :
    ∃ D : BilinearDecomp U V W,
      D.IsDecompOf B ∧ D.rank = Module.finrank ℝ U * Module.finrank ℝ V := by
  let bU := Module.finBasis ℝ U
  let bV := Module.finBasis ℝ V
  let φ : Fin (Module.finrank ℝ U) → StrongDual ℝ U :=
    fun i ↦ LinearMap.toContinuousLinearMap (bU.coord i)
  let ψ : Fin (Module.finrank ℝ V) → StrongDual ℝ V :=
    fun j ↦ LinearMap.toContinuousLinearMap (bV.coord j)
  let e := finProdFinEquiv (m := Module.finrank ℝ U) (n := Module.finrank ℝ V)
  let D : BilinearDecomp U V W :=
    { rank := Module.finrank ℝ U * Module.finrank ℝ V
      φ := fun k ↦ φ (e.symm k).1
      ψ := fun k ↦ ψ (e.symm k).2
      w := fun k ↦ B (bU (e.symm k).1) (bV (e.symm k).2) }
  refine ⟨D, ?_, rfl⟩
  rw [BilinearDecomp.isDecompOf_iff]
  ext u v
  rw [BilinearDecomp.eval_apply]
  have hsum :
      ∑ k : Fin (Module.finrank ℝ U * Module.finrank ℝ V),
          (D.φ k u * D.ψ k v) • D.w k =
        ∑ p : Fin (Module.finrank ℝ U) × Fin (Module.finrank ℝ V),
          (bU.repr u p.1 * bV.repr v p.2) • B (bU p.1) (bV p.2) := by
    refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
    simp [D, φ, ψ]
  rw [hsum, Fintype.sum_prod_type]
  have hu : u = ∑ i : Fin (Module.finrank ℝ U), bU.repr u i • bU i := (bU.sum_repr u).symm
  have hv : v = ∑ j : Fin (Module.finrank ℝ V), bV.repr v j • bV j := (bV.sum_repr v).symm
  conv_rhs => rw [hu, hv]
  rw [Finset.sum_comm]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul, mul_comm]

/-- Every continuous bilinear map from finite-dimensional real normed spaces admits a finite
rank-one decomposition. -/
theorem exists_isDecompOf (B : U →L[ℝ] V →L[ℝ] W) :
    ∃ D : BilinearDecomp U V W, D.IsDecompOf B :=
  let ⟨D, hD, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B
  ⟨D, hD⟩

end FiniteDimensionalExistence

section EuclideanHelpers

/-- The Riesz dual functional `x ↦ ⟪a, x⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanLinearFunctional {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a

theorem euclideanLinearFunctional_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    euclideanLinearFunctional a = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a :=
  by rfl

@[simp]
theorem euclideanLinearFunctional_apply {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    euclideanLinearFunctional a x = ⟪a, x⟫_ℝ :=
  by rfl

/-- Evaluation of `euclideanLinearFunctional a` as a coordinate sum. -/
theorem euclideanLinearFunctional_apply_eq_sum {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    euclideanLinearFunctional a x = ∑ i : Fin n, a.ofLp i * x.ofLp i := by
  simp only [euclideanLinearFunctional_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Evaluation of `euclideanLinearFunctional a` as a dot product. -/
theorem euclideanLinearFunctional_apply_eq_dotProduct {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    euclideanLinearFunctional a x = a.ofLp ⬝ᵥ x.ofLp := by
  rw [euclideanLinearFunctional_apply_eq_sum, dotProduct]

/-- The dual operator norm of `euclideanLinearFunctional a` equals `‖a‖`. -/
@[simp]
theorem norm_euclideanLinearFunctional {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanLinearFunctional a‖ = ‖a‖ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map a

/-- The Riesz linear isometric equivalence `EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] StrongDual ℝ ...`. -/
noncomputable def euclideanDualEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))

@[simp]
theorem euclideanDualEquiv_apply {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    euclideanDualEquiv n a = euclideanLinearFunctional a :=
  by rfl

/-- Every continuous linear functional on `EuclideanSpace ℝ (Fin n)` is represented by a vector. -/
theorem exists_eq_euclideanLinearFunctional {n : ℕ}
    (φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ a : EuclideanSpace ℝ (Fin n), φ = euclideanLinearFunctional a :=
  ⟨(euclideanDualEquiv n).symm φ, by simp [euclideanDualEquiv, euclideanLinearFunctional]⟩

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
def euclideanVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

theorem euclideanVec2_def (a b : ℝ) : euclideanVec2 a b = WithLp.toLp 2 ![a, b] :=
  by rfl

@[simp]
theorem euclideanVec2_zero (a b : ℝ) : (euclideanVec2 a b).ofLp 0 = a :=
  by rfl

@[simp]
theorem euclideanVec2_one (a b : ℝ) : (euclideanVec2 a b).ofLp 1 = b :=
  by rfl

/-- Coordinate reconstruction of a vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanVec2_eta (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanVec2 (x.ofLp 0) (x.ofLp 1) = x := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm of `euclideanVec2 a b`. -/
theorem norm_sq_euclideanVec2 (a b : ℝ) : ‖euclideanVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, euclideanVec2]

/-- Euclidean norm of `euclideanVec2 a b`. -/
theorem norm_euclideanVec2 (a b : ℝ) : ‖euclideanVec2 a b‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (euclideanVec2 a b)), norm_sq_euclideanVec2]

/-- Inner product of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_euclideanVec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪euclideanVec2 a₁ b₁, euclideanVec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    euclideanVec2_zero, euclideanVec2_one]
  ring

theorem euclideanLinearFunctional_euclideanVec2 (a b c d : ℝ) :
    euclideanLinearFunctional (euclideanVec2 a b) (euclideanVec2 c d) = a * c + b * d := by
  rw [euclideanLinearFunctional_apply, inner_euclideanVec2]

end EuclideanHelpers

section Witnesses

/-- Positive witness on the nontrivial space `EuclideanSpace ℝ (Fin 2)`: a nonzero rank-one
bilinear operator admits a decomposition. -/
private theorem exists_isDecompOf_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))
      (D : BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      B ≠ 0 ∧ D.IsDecompOf B := by
  let e₀ := euclideanVec2 1 0
  let φ := euclideanLinearFunctional e₀
  refine ⟨rankOneBilin φ φ e₀, BilinearDecomp.single φ φ e₀, ?_, by simp⟩
  intro h
  have h0 : (rankOneBilin φ φ e₀) e₀ e₀ = 0 := by simp [h]
  have h1 : ((rankOneBilin φ φ e₀) e₀ e₀).ofLp 0 = 1 := by
    simp [e₀, φ, norm_sq_euclideanVec2]
  rw [h0] at h1
  norm_num at h1

/-- Negative witness on the nontrivial space `EuclideanSpace ℝ (Fin 2)`: the empty decomposition
does not represent a nonzero rank-one bilinear operator. -/
private theorem exists_not_isDecompOf_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))
      (D : BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      ¬ D.IsDecompOf B := by
  let e₀ := euclideanVec2 1 0
  let φ := euclideanLinearFunctional e₀
  refine ⟨rankOneBilin φ φ e₀, BilinearDecomp.zero, ?_⟩
  intro h
  rw [BilinearDecomp.isDecompOf_iff, BilinearDecomp.eval_zero] at h
  have h1 : ((rankOneBilin φ φ e₀) e₀ e₀).ofLp 0 = 1 := by
    simp [e₀, φ, norm_sq_euclideanVec2]
  rw [← h] at h1
  norm_num at h1

end Witnesses

end PaperLib.BilinearTensor

namespace PaperLib.Matrix

open _root_.Matrix

namespace Norms.Frobenius

open scoped _root_.Matrix.Norms.Frobenius

/-- Scoped operator-norm `NormedAddCommGroup` on continuous linear maps out of a Frobenius matrix
space `Matrix m n 𝕜`, bridging `instTopologicalSpaceMatrix` with
`Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable scoped instance instFrobeniusCLMNormedAddCommGroup {𝕜 m n F : Type*}
    [NontriviallyNormedField 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    NormedAddCommGroup (Matrix m n 𝕜 →L[𝕜] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Matrix m n 𝕜) (F := F)

/-- Scoped operator-norm `NormedSpace` on continuous linear maps out of a Frobenius matrix space. -/
noncomputable scoped instance instFrobeniusCLMNormedSpace {𝕜 m n F : Type*}
    [NontriviallyNormedField 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    NormedSpace 𝕜 (Matrix m n 𝕜 →L[𝕜] F) :=
  ContinuousLinearMap.toNormedSpace (E := Matrix m n 𝕜) (F := F)

/-- Scoped operator-norm `NormedAddCommGroup` on continuous linear maps between Frobenius matrix
spaces `Matrix m n 𝕜 →L[𝕜] Matrix p q 𝕜`. -/
noncomputable scoped instance instFrobeniusMatrixCLMNormedAddCommGroup {𝕜 m n p q : Type*}
    [NontriviallyNormedField 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q] :
    NormedAddCommGroup (Matrix m n 𝕜 →L[𝕜] Matrix p q 𝕜) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Matrix m n 𝕜) (F := Matrix p q 𝕜)

/-- Scoped operator-norm `NormedSpace` on continuous linear maps between Frobenius matrix spaces. -/
noncomputable scoped instance instFrobeniusMatrixCLMNormedSpace {𝕜 m n p q : Type*}
    [NontriviallyNormedField 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q] :
    NormedSpace 𝕜 (Matrix m n 𝕜 →L[𝕜] Matrix p q 𝕜) :=
  ContinuousLinearMap.toNormedSpace (E := Matrix m n 𝕜) (F := Matrix p q 𝕜)

/-- Scoped operator-norm `NormedAddCommGroup` on continuous bilinear maps between Frobenius matrix
spaces `Matrix m n 𝕜 →L[𝕜] Matrix p q 𝕜 →L[𝕜] Matrix r s 𝕜`. -/
noncomputable scoped instance instFrobeniusBilinCLMNormedAddCommGroup
    {𝕜 m n p q r s : Type*}
    [NontriviallyNormedField 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [Fintype r] [Fintype s] :
    NormedAddCommGroup (Matrix m n 𝕜 →L[𝕜] Matrix p q 𝕜 →L[𝕜] Matrix r s 𝕜) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (E := Matrix m n 𝕜) (F := Matrix p q 𝕜 →L[𝕜] Matrix r s 𝕜)

end Norms.Frobenius

open scoped _root_.Matrix.Norms.Frobenius PaperLib.Matrix.Norms.Frobenius

section FrobeniusDual

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The real Frobenius Riesz trace functional `X ↦ (Aᵀ * X).trace = ∑ i, ∑ j, A i j * X i j`
on `Matrix m n ℝ`, matching the canonical `Matrix.module` structure under the scoped Frobenius
norm. -/
noncomputable def frobeniusTraceFunctional (A : Matrix m n ℝ) : StrongDual ℝ (Matrix m n ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (Aᵀ * X).trace
      map_add' := fun X Y ↦ by simp [_root_.Matrix.mul_add, _root_.Matrix.trace_add]
      map_smul' := fun c X ↦ by simp [_root_.Matrix.mul_smul, _root_.Matrix.trace_smul] }
    ‖A‖
    (fun X ↦ by
      have h : (Aᵀ * X).trace = ⟪A, X⟫_ℝ := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          (_root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul A X).symm
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, h] using norm_inner_le_norm (𝕜 := ℝ) A X)

@[simp]
theorem frobeniusTraceFunctional_apply (A X : Matrix m n ℝ) :
    frobeniusTraceFunctional A X = (Aᵀ * X).trace :=
  by rfl

/-- Coordinate-sum formula for `PaperLib.Matrix.frobeniusTraceFunctional`. -/
theorem frobeniusTraceFunctional_apply_eq_sum (A X : Matrix m n ℝ) :
    frobeniusTraceFunctional A X = ∑ i : m, ∑ j : n, A i j * X i j := by
  rw [frobeniusTraceFunctional_apply, ← _root_.Matrix.frobenius_real_inner_eq_sum_mul]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (_root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul A X).symm

/-- Inner-product formula for `PaperLib.Matrix.frobeniusTraceFunctional`. -/
theorem frobeniusTraceFunctional_apply_eq_inner (A X : Matrix m n ℝ) :
    frobeniusTraceFunctional A X = ⟪A, X⟫_ℝ := by
  rw [frobeniusTraceFunctional_apply_eq_sum, _root_.Matrix.frobenius_real_inner_eq_sum_mul]

/-- The operator norm of `PaperLib.Matrix.frobeniusTraceFunctional A` equals the Frobenius norm
`‖A‖`. -/
@[simp]
theorem norm_frobeniusTraceFunctional (A : Matrix m n ℝ) :
    ‖frobeniusTraceFunctional A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun X ↦ ?_
    change ‖(Aᵀ * X).trace‖ ≤ ‖A‖ * ‖X‖
    have h : (Aᵀ * X).trace = ⟪A, X⟫_ℝ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (_root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul A X).symm
    rw [h]
    exact norm_inner_le_norm (𝕜 := ℝ) A X
  · by_cases hA : A = 0
    · simp [hA]
    · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
      have hle : ‖A‖ * ‖A‖ ≤ ‖frobeniusTraceFunctional A‖ * ‖A‖ := by
        calc
          ‖A‖ * ‖A‖ = ‖⟪A, A⟫_ℝ‖ := by
            rw [real_inner_self_eq_norm_mul_norm, Real.norm_of_nonneg (mul_self_nonneg _)]
          _ = ‖frobeniusTraceFunctional A A‖ := by rw [frobeniusTraceFunctional_apply_eq_inner]
          _ ≤ ‖frobeniusTraceFunctional A‖ * ‖A‖ := (frobeniusTraceFunctional A).le_opNorm A
      exact le_of_mul_le_mul_right hle hpos

/-- Every continuous linear functional on `Matrix m n ℝ` (equipped with the Frobenius norm) is a
Frobenius trace functional `frobeniusTraceFunctional A`. -/
theorem exists_eq_frobeniusTraceFunctional (φ : StrongDual ℝ (Matrix m n ℝ)) :
    ∃ A : Matrix m n ℝ, φ = frobeniusTraceFunctional A := by
  classical
  refine ⟨_root_.Matrix.of fun i j ↦ φ (_root_.Matrix.single i j (1 : ℝ)), ?_⟩
  ext X
  rw [frobeniusTraceFunctional_apply_eq_sum]
  conv_lhs => rw [_root_.Matrix.matrix_eq_sum_single X]
  simp only [map_sum, _root_.Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle : _root_.Matrix.single i j (X i j) = X i j • _root_.Matrix.single i j (1 : ℝ) := by
    simp [_root_.Matrix.smul_single]
  rw [hsingle, map_smul, smul_eq_mul, mul_comm]

/-- The `RCLike` Frobenius Riesz functional `X ↦ (Aᴴ * X).trace = ∑ i, ∑ j, conj (A i j) * X i j`
on `Matrix m n 𝕜`. -/
noncomputable def frobeniusInnerFunctional {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) :
    StrongDual 𝕜 (Matrix m n 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (Aᴴ * X).trace
      map_add' := fun X Y ↦ by simp [_root_.Matrix.mul_add, _root_.Matrix.trace_add]
      map_smul' := fun c X ↦ by simp [_root_.Matrix.mul_smul, _root_.Matrix.trace_smul] }
    ‖A‖
    (fun X ↦ by
      have h : (Aᴴ * X).trace = ⟪A, X⟫_𝕜 :=
        (_root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul A X).symm
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, h] using norm_inner_le_norm (𝕜 := 𝕜) A X)

@[simp]
theorem frobeniusInnerFunctional_apply {𝕜 : Type*} [RCLike 𝕜] (A X : Matrix m n 𝕜) :
    frobeniusInnerFunctional A X = (Aᴴ * X).trace :=
  by rfl

/-- Coordinate-sum formula for `PaperLib.Matrix.frobeniusInnerFunctional`. -/
theorem frobeniusInnerFunctional_apply_eq_sum {𝕜 : Type*} [RCLike 𝕜] (A X : Matrix m n 𝕜) :
    frobeniusInnerFunctional A X = ∑ i : m, ∑ j : n, conj (A i j) * X i j := by
  rw [frobeniusInnerFunctional_apply, ← _root_.Matrix.frobenius_inner_eq_sum_conj_mul,
    _root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- Inner-product formula for `PaperLib.Matrix.frobeniusInnerFunctional`. -/
theorem frobeniusInnerFunctional_apply_eq_inner {𝕜 : Type*} [RCLike 𝕜] (A X : Matrix m n 𝕜) :
    frobeniusInnerFunctional A X = ⟪A, X⟫_𝕜 := by
  rw [frobeniusInnerFunctional_apply, _root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- The operator norm of `PaperLib.Matrix.frobeniusInnerFunctional A` equals the Frobenius norm
`‖A‖`. -/
@[simp]
theorem norm_frobeniusInnerFunctional {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) :
    ‖frobeniusInnerFunctional A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun X ↦ ?_
    change ‖(Aᴴ * X).trace‖ ≤ ‖A‖ * ‖X‖
    rw [← _root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    exact norm_inner_le_norm (𝕜 := 𝕜) A X
  · by_cases hA : A = 0
    · simp [hA]
    · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
      have hle : ‖A‖ * ‖A‖ ≤ ‖frobeniusInnerFunctional A‖ * ‖A‖ := by
        calc
          ‖A‖ * ‖A‖ = ‖⟪A, A⟫_𝕜‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
          _ = ‖frobeniusInnerFunctional A A‖ := by rw [frobeniusInnerFunctional_apply_eq_inner]
          _ ≤ ‖frobeniusInnerFunctional A‖ * ‖A‖ := (frobeniusInnerFunctional A).le_opNorm A
      exact le_of_mul_le_mul_right hle hpos

/-- Every continuous `𝕜`-linear functional on `Matrix m n 𝕜` (equipped with the Frobenius norm) is
a Frobenius inner-product functional `frobeniusInnerFunctional A`. -/
theorem exists_eq_frobeniusInnerFunctional {𝕜 : Type*} [RCLike 𝕜]
    (φ : StrongDual 𝕜 (Matrix m n 𝕜)) :
    ∃ A : Matrix m n 𝕜, φ = frobeniusInnerFunctional A := by
  classical
  refine ⟨_root_.Matrix.of fun i j ↦ conj (φ (_root_.Matrix.single i j (1 : 𝕜))), ?_⟩
  ext X
  rw [frobeniusInnerFunctional_apply_eq_sum]
  conv_lhs => rw [_root_.Matrix.matrix_eq_sum_single X]
  simp only [map_sum, _root_.Matrix.of_apply, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle : _root_.Matrix.single i j (X i j) = X i j • _root_.Matrix.single i j (1 : 𝕜) := by
    simp [_root_.Matrix.smul_single]
  rw [hsingle, map_smul, smul_eq_mul, mul_comm]

end FrobeniusDual

section FrobeniusMul

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

/-- Matrix multiplication as a continuous bilinear operator
`Matrix m n 𝕜 →L[𝕜] Matrix n p 𝕜 →L[𝕜] Matrix m p 𝕜` under the scoped Frobenius norm. -/
noncomputable def frobeniusMulCLM :
    Matrix m n 𝕜 →L[𝕜] Matrix n p 𝕜 →L[𝕜] Matrix m p 𝕜 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) ↦ A * B)
      (fun A₁ A₂ B ↦ _root_.Matrix.add_mul A₁ A₂ B)
      (fun c A B ↦ _root_.Matrix.smul_mul c A B)
      (fun A B₁ B₂ ↦ _root_.Matrix.mul_add A B₁ B₂)
      (fun c A B ↦ _root_.Matrix.mul_smul A c B))
    1
    (fun A B ↦ by
      simpa only [LinearMap.mk₂_apply, one_mul] using _root_.Matrix.frobenius_norm_mul A B)

@[simp]
theorem frobeniusMulCLM_apply (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    (frobeniusMulCLM (𝕜 := 𝕜) (m := m) (n := n) (p := p)) A B = A * B :=
  by rfl

/-- The Frobenius bilinear operator norm of matrix multiplication is at most `1`. -/
theorem norm_frobeniusMulCLM_le :
    ‖(frobeniusMulCLM (𝕜 := 𝕜) (m := m) (n := n) (p := p))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B ↦ ?_
  change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
  simpa only [one_mul] using _root_.Matrix.frobenius_norm_mul A B

end FrobeniusMul

end PaperLib.Matrix
