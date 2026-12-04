module

public import PaperLib.LinearAlgebra.TensorAlgebra.NilpotentExp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Frobenius Inner Product Space, Norm Bounds, Smoothness, and Closedness

This module equips `TruncatedTensor ℝ ι k` over a finite alphabet `ι` with its canonical
Frobenius inner product and Hilbert space structure, establishes sharp generator norm identities and
algebraic product bounds, bundles truncated multiplication as a continuous bilinear operator, and
proves smoothness and closedness properties for polynomial exponentials, logarithms, and Ree's
shuffle-relation locus:

1. **Diamond-free Frobenius inner product space (`frobCore`, `instNormedAddCommGroup`,
   `instInnerProductSpace`)**: equips `TruncatedTensor ℝ ι k` (`[Fintype ι]`) with the coordinate
   $L^2$ inner product `⟪X, Y⟫_ℝ = ∑ w : WordIndex ι k, Y.coeff w.1 w.2 * X.coeff w.1 w.2`,
   inheriting `CompleteSpace` cleanly via `FiniteDimensional.complete`, coordinatewise norm bounds,
   `‖(1 : TruncatedTensor ℝ ι k)‖ = 1`, the linear isometry equivalence `coeffLinearIsometryEquiv`
   onto `EuclideanSpace ℝ (WordIndex ι k)`, and the continuous level-1 vector inclusion
   `inclEuclideanCLM` (an isometry when `1 ≤ k`).
2. **Level-1 generator norm identities and product bounds**: proves the exact norm-square identity
   `norm_sq_mul_inclLinearMap` for `X * inclLinearMap ℝ ι k v`, the operator bounds
   `norm_mul_inclEuclideanCLM_le` and `norm_mul_inclSingle_le`, the Cauchy–Schwarz product bound
   `norm_mul_le`, the continuous bilinear multiplication operator `mulCLM` (with `leftMulCLM` and
   `rightMulCLM`), `contDiff_mul : ContDiff ℝ ⊤ ...`, and `ContinuousMul (TruncatedTensor ℝ ι k)`.
3. **Polynomial exp/log extensions, continuity, and closedness**: defines the global polynomial maps
   `expPoly` and `logPoly` agreeing with `IsNilpotent.exp` on `augIdeal ℝ ι k` and
   `IsNilpotent.log` on `{ S | S.levelZero = 1 }`, proves smoothness (`contDiff_expPoly`,
   `contDiff_logPoly`) and `ContinuousOn` for `IsNilpotent.exp` and `IsNilpotent.log`, and
   establishes closedness of `augIdeal`, `{ S | S.levelZero = 1 }`, Ree's shuffle-relation locus
   `{ S | S.HasShuffleRelations }`, and `IsNilpotent.exp '' (L : Set _)` for any subspace
   `L ≤ (augIdeal ℝ ι k).restrictScalars ℝ`.

## Main declarations

- `TruncatedTensor.frobCore`, `TruncatedTensor.instNormedAddCommGroup`,
  `TruncatedTensor.instInnerProductSpace`, `TruncatedTensor.completeSpace`,
  `TruncatedTensor.inner_eq_sum`, `TruncatedTensor.norm_sq_eq_sum`,
  `TruncatedTensor.norm_eq_sqrt_sum`, `TruncatedTensor.abs_coeff_le_norm`,
  `TruncatedTensor.coeff_sq_le_norm_sq`, `TruncatedTensor.norm_one_eq_one`,
  `TruncatedTensor.coeffLinearIsometryEquiv`, `TruncatedTensor.inclEuclideanCLM`,
  `TruncatedTensor.norm_inclEuclideanCLM_eq`, `TruncatedTensor.opNorm_inclEuclideanCLM_le`,
  `TruncatedTensor.isometry_inclEuclideanCLM`.
- `TruncatedTensor.norm_sq_mul_inclLinearMap`, `TruncatedTensor.norm_mul_inclEuclideanCLM_le`,
  `TruncatedTensor.norm_mul_inclSingle_le`, `TruncatedTensor.norm_mul_le`,
  `TruncatedTensor.mulCLM`, `TruncatedTensor.leftMulCLM`, `TruncatedTensor.rightMulCLM`,
  `TruncatedTensor.contDiff_mul`, `TruncatedTensor.instContinuousMul`,
  `TruncatedTensor.continuous_mul`.
- `TruncatedTensor.expPoly`, `TruncatedTensor.logPoly`,
  `TruncatedTensor.expPoly_eq_exp_of_mem_augIdeal`,
  `TruncatedTensor.logPoly_eq_log_of_levelZero_eq_one`,
  `TruncatedTensor.contDiff_expPoly`, `TruncatedTensor.contDiff_logPoly`,
  `TruncatedTensor.continuousOn_exp_augIdeal`,
  `TruncatedTensor.continuousOn_log_levelZero_eq_one`, `TruncatedTensor.isClosed_augIdeal`,
  `TruncatedTensor.isClosed_levelZero_eq_one`, `TruncatedTensor.isClosed_hasShuffleRelations`,
  `TruncatedTensor.mem_exp_image_iff_of_le_augIdeal`,
  `TruncatedTensor.isClosed_exp_image_of_le_augIdeal`,
  `TruncatedTensor.isClosed_exp_augIdeal`.
-/

@[expose] public section

namespace TruncatedTensor

open scoped InnerProductSpace

/-! ### 1. Frobenius inner product space and Hilbert space geometry -/

section FrobeniusInstances

/-- Frobenius inner product space core on `TruncatedTensor ℝ ι k` over a finite alphabet `ι`. -/
@[instance_reducible] noncomputable def frobCore (ι : Type*) [Fintype ι] (k : ℕ) :
    InnerProductSpace.Core ℝ (TruncatedTensor ℝ ι k) where
  inner X Y := ∑ w : WordIndex ι k, Y.coeff w.1 w.2 * X.coeff w.1 w.2
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  add_left X Y Z := by
    simp only [coeff_add, mul_add, Finset.sum_add_distrib]
  smul_left X Y r := by
    simp only [starRingEnd_apply, star_trivial, coeff_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  re_inner_nonneg X := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  definite X hX := by
    have hsq : ∑ w : WordIndex ι k, X.coeff w.1 w.2 ^ 2 = 0 := by
      simpa [sq] using hX
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsq
    ext j u
    exact sq_eq_zero_iff.mp (hsq (⟨j, u⟩ : WordIndex ι k) (Finset.mem_univ _))

/-- Normed additive commutative group structure on `TruncatedTensor ℝ ι k` induced by `frobCore`. -/
noncomputable instance instNormedAddCommGroup (ι : Type*) [Fintype ι] (k : ℕ) :
    NormedAddCommGroup (TruncatedTensor ℝ ι k) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TruncatedTensor ℝ ι k) _ _ _ (frobCore ι k)

/-- Real inner product space structure on `TruncatedTensor ℝ ι k` induced by `frobCore`. -/
noncomputable instance instInnerProductSpace (ι : Type*) [Fintype ι] (k : ℕ) :
    InnerProductSpace ℝ (TruncatedTensor ℝ ι k) :=
  @InnerProductSpace.ofCore ℝ (TruncatedTensor ℝ ι k) _ _ _ (frobCore ι k).toCore

/-- `TruncatedTensor ℝ ι k` is complete (a finite-dimensional Hilbert space) via
`FiniteDimensional.complete`. -/
lemma completeSpace (ι : Type*) [Fintype ι] (k : ℕ) :
    CompleteSpace (TruncatedTensor ℝ ι k) :=
  inferInstance

end FrobeniusInstances

section InnerAndNorm

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Frobenius inner product formula on `TruncatedTensor ℝ ι k`. -/
theorem inner_eq_sum (X Y : TruncatedTensor ℝ ι k) :
    ⟪X, Y⟫_ℝ = ∑ w : WordIndex ι k, Y.coeff w.1 w.2 * X.coeff w.1 w.2 :=
  rfl

/-- Squared Frobenius norm as the sum of squared word coordinates. -/
theorem norm_sq_eq_sum (X : TruncatedTensor ℝ ι k) :
    ‖X‖ ^ 2 = ∑ w : WordIndex ι k, X.coeff w.1 w.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp_rw [sq]

/-- Squared Frobenius norm grouped by truncation level `j : Fin (k + 1)`. -/
theorem norm_sq_eq_sum_levels (X : TruncatedTensor ℝ ι k) :
    ‖X‖ ^ 2 = ∑ j : Fin (k + 1), ∑ u : Fin j.val → ι, X.coeff j u ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_sigma]

/-- Frobenius norm as the square root of the sum of squared word coordinates. -/
theorem norm_eq_sqrt_sum (X : TruncatedTensor ℝ ι k) :
    ‖X‖ = Real.sqrt (∑ w : WordIndex ι k, X.coeff w.1 w.2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg X), norm_sq_eq_sum]

/-- Every squared word coordinate `X.coeff j u ^ 2` is bounded by `‖X‖ ^ 2`. -/
theorem coeff_sq_le_norm_sq (X : TruncatedTensor ℝ ι k) (j : Fin (k + 1)) (u : Fin j.val → ι) :
    X.coeff j u ^ 2 ≤ ‖X‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  exact Finset.single_le_sum (f := fun w : WordIndex ι k ↦ X.coeff w.1 w.2 ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨j, u⟩ : WordIndex ι k))

/-- Every word coordinate `|X.coeff j u|` is bounded by the Frobenius norm `‖X‖`. -/
theorem abs_coeff_le_norm (X : TruncatedTensor ℝ ι k) (j : Fin (k + 1)) (u : Fin j.val → ι) :
    |X.coeff j u| ≤ ‖X‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg X)]
  exact Real.sqrt_le_sqrt (coeff_sq_le_norm_sq X j u)

/-- The multiplicative identity `1 : TruncatedTensor ℝ ι k` has Frobenius norm `1`. -/
@[simp]
theorem norm_one_eq_one : ‖(1 : TruncatedTensor ℝ ι k)‖ = 1 := by
  have hsq : ‖(1 : TruncatedTensor ℝ ι k)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_levels, Fin.sum_univ_succ]
    have h0 : ∑ u : Fin (0 : Fin (k + 1)).val → ι,
        ((1 : TruncatedTensor ℝ ι k).coeff 0 u) ^ 2 = 1 := by
      have hconst : ∀ u : Fin (0 : Fin (k + 1)).val → ι,
          ((1 : TruncatedTensor ℝ ι k).coeff 0 u) ^ 2 = 1 := fun u ↦ by
        rw [coeff_one]
        simp
      rw [Finset.sum_congr rfl fun u _ ↦ hconst u, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fin.val_zero, pow_zero,
        Nat.cast_one]
    have hpos : ∑ m : Fin k, ∑ u : Fin m.succ.val → ι,
        ((1 : TruncatedTensor ℝ ι k).coeff m.succ u) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      simp
    rw [h0, hpos, add_zero]
  nlinarith [norm_nonneg (1 : TruncatedTensor ℝ ι k)]

end InnerAndNorm

section IsometryAndIncl

/-- Canonical linear isometry equivalence between `TruncatedTensor ℝ ι k` and
`EuclideanSpace ℝ (WordIndex ι k)`. -/
noncomputable def coeffLinearIsometryEquiv (ι : Type*) [Fintype ι] (k : ℕ) :
    TruncatedTensor ℝ ι k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (WordIndex ι k) where
  toLinearEquiv :=
    (coeffLinearEquiv ℝ ι k).trans (WithLp.linearEquiv 2 ℝ (WordIndex ι k → ℝ)).symm
  norm_map' X := by
    rw [EuclideanSpace.norm_eq, norm_eq_sqrt_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]

/-- Definitional unfolding of `TruncatedTensor.coeffLinearIsometryEquiv ι k`. -/
lemma coeffLinearIsometryEquiv_def (ι : Type*) [Fintype ι] (k : ℕ) :
    coeffLinearIsometryEquiv ι k =
      { toLinearEquiv :=
          (coeffLinearEquiv ℝ ι k).trans (WithLp.linearEquiv 2 ℝ (WordIndex ι k → ℝ)).symm
        norm_map' := (coeffLinearIsometryEquiv ι k).norm_map' } := rfl

section CoeffEquivAPI

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Evaluating `TruncatedTensor.coeffLinearIsometryEquiv ι k X` at `w` gives `X.coeff w.1 w.2`. -/
@[simp, grind =]
lemma coeffLinearIsometryEquiv_apply (X : TruncatedTensor ℝ ι k) (w : WordIndex ι k) :
    coeffLinearIsometryEquiv ι k X w = X.coeff w.1 w.2 := rfl

/-- Applying `(TruncatedTensor.coeffLinearIsometryEquiv ι k).symm` to `f` yields
`⟨fun j u ↦ f ⟨j, u⟩⟩`. -/
@[simp, grind =]
lemma coeffLinearIsometryEquiv_symm_apply (f : EuclideanSpace ℝ (WordIndex ι k)) :
    (coeffLinearIsometryEquiv ι k).symm f = ⟨fun j u ↦ f ⟨j, u⟩⟩ := rfl

/-- Squared Frobenius norm of `inclLinearMap ℝ ι k v` when `1 ≤ k`. -/
theorem norm_sq_inclLinearMap {k : ℕ} (hk : 1 ≤ k) (v : ι → ℝ) :
    ‖inclLinearMap ℝ ι k v‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
  rw [norm_sq_eq_sum_levels]
  let j₁ : Fin (k + 1) := ⟨1, Nat.lt_succ_of_le hk⟩
  rw [Fintype.sum_eq_single j₁]
  · simp only [j₁, coeff_inclLinearMap, ↓reduceDIte]
    let e₁ : (Fin 1 → ι) ≃ ι :=
      { toFun := fun u ↦ u 0
        invFun := fun i _ ↦ i
        left_inv := fun u ↦ funext fun r ↦ congrArg u (Subsingleton.elim 0 r)
        right_inv := fun _ ↦ rfl }
    exact e₁.sum_comp (fun i ↦ v i ^ 2)
  · intro j hj
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hj1 : j.val ≠ 1 := fun hval ↦ hj (Fin.ext hval)
    simp [coeff_inclLinearMap, hj1]

/-- For `1 ≤ k`, `inclLinearMap ℝ ι k (⇑v)` preserves the Euclidean norm of
`v : EuclideanSpace ℝ ι`. -/
theorem norm_inclLinearMap_eq {k : ℕ} (hk : 1 ≤ k) (v : EuclideanSpace ℝ ι) :
    ‖inclLinearMap ℝ ι k (⇑v)‖ = ‖v‖ := by
  have hsq : ‖inclLinearMap ℝ ι k (⇑v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_inclLinearMap hk (⇑v), EuclideanSpace.real_norm_sq_eq]
  nlinarith [norm_nonneg (inclLinearMap ℝ ι k (⇑v)), norm_nonneg v]

/-- For all `k : ℕ`, `‖inclLinearMap ℝ ι k (⇑v)‖ ≤ ‖v‖` for `v : EuclideanSpace ℝ ι`. -/
theorem norm_inclLinearMap_le (v : EuclideanSpace ℝ ι) :
    ‖inclLinearMap ℝ ι k (⇑v)‖ ≤ ‖v‖ := by
  by_cases hk : 1 ≤ k
  · exact (norm_inclLinearMap_eq hk v).le
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [norm_nonneg]

end CoeffEquivAPI

/-- Continuous linear map lifting the level-`1` coordinate inclusion `inclLinearMap ℝ ι k` to
`EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι k`. -/
noncomputable def inclEuclideanCLM (ι : Type*) [Fintype ι] (k : ℕ) :
    EuclideanSpace ℝ ι →L[ℝ] TruncatedTensor ℝ ι k :=
  ((inclLinearMap ℝ ι k).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap).mkContinuous
    1 (fun v ↦ by simpa using norm_inclLinearMap_le v)

/-- Definitional unfolding of `TruncatedTensor.inclEuclideanCLM ι k`. -/
lemma inclEuclideanCLM_def (ι : Type*) [Fintype ι] (k : ℕ) :
    inclEuclideanCLM ι k =
      ((inclLinearMap ℝ ι k).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap).mkContinuous
        1 (fun v ↦ by simpa using norm_inclLinearMap_le v) := rfl

section InclCLMAPI

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Evaluating `TruncatedTensor.inclEuclideanCLM ι k` at `v` yields `inclLinearMap ℝ ι k (⇑v)`. -/
@[simp, grind =]
lemma inclEuclideanCLM_apply (v : EuclideanSpace ℝ ι) :
    inclEuclideanCLM ι k v = inclLinearMap ℝ ι k (⇑v) := rfl

/-- When `1 ≤ k`, `TruncatedTensor.inclEuclideanCLM ι k` preserves Euclidean norms. -/
theorem norm_inclEuclideanCLM_eq {k : ℕ} (hk : 1 ≤ k) (v : EuclideanSpace ℝ ι) :
    ‖inclEuclideanCLM ι k v‖ = ‖v‖ := by
  rw [inclEuclideanCLM_apply, norm_inclLinearMap_eq hk v]

/-- Operator norm bound `‖inclEuclideanCLM ι k‖ ≤ 1`. -/
theorem opNorm_inclEuclideanCLM_le : ‖inclEuclideanCLM ι k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- When `1 ≤ k`, `TruncatedTensor.inclEuclideanCLM ι k` is an isometry. -/
theorem isometry_inclEuclideanCLM {k : ℕ} (hk : 1 ≤ k) :
    Isometry (inclEuclideanCLM ι k) :=
  AddMonoidHomClass.isometry_of_norm (inclEuclideanCLM ι k) (norm_inclEuclideanCLM_eq hk)

end InclCLMAPI

end IsometryAndIncl

/-! ### 2. Level-1 generator norm identities, product bounds, and continuous multiplication -/

section InclCoeffHelpers

private lemma coeff_mul_inclLinearMap_zero {ι : Type*} {k : ℕ}
    (X : TruncatedTensor ℝ ι k) (v : ι → ℝ) (w : Fin (0 : Fin (k + 1)).val → ι) :
    (X * inclLinearMap ℝ ι k v).coeff 0 w = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have ha0 : a.val = 0 := Nat.lt_one_iff.mp a.isLt
  rw [coeff_inclLinearMap]
  split_ifs with h
  · simp only [Fin.val_zero, ha0, Nat.sub_self] at h
    exact absurd h one_ne_zero.symm
  · simp

private lemma coeff_mul_inclLinearMap_succ {ι : Type*} {k : ℕ}
    (X : TruncatedTensor ℝ ι k) (v : ι → ℝ) (m : Fin k) (w : Fin m.succ.val → ι) :
    (X * inclLinearMap ℝ ι k v).coeff m.succ w =
      X.coeff m.castSucc (Fin.init w) * v (w (Fin.last m.val)) := by
  rw [coeff_mul]
  let a₀ : Fin (m.succ.val + 1) := ⟨m.val, by simp [Fin.val_succ]⟩
  rw [Fintype.sum_eq_single a₀]
  · have hsub : m.succ.val - a₀.val = 1 := by simp [a₀, Fin.val_succ]
    rw [coeff_inclLinearMap, dite_eq_left hsub]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact X.coeff_congr (by simp [a₀]) fun _ _ _ ↦ rfl
    · exact congrArg v (congrArg w (Fin.ext (by simp [a₀])))
  · intro b hb
    have hne : m.succ.val - b.val ≠ 1 := by
      have hb_ne : b.val ≠ m.val := fun hval ↦ hb (Fin.ext hval)
      have hb_le : b.val ≤ m.succ.val := Nat.le_of_lt_succ b.isLt
      simp only [Fin.val_succ] at hb_le ⊢
      omega
    rw [coeff_inclLinearMap, dite_eq_right hne, mul_zero]

end InclCoeffHelpers

section NormBounds

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Sharp Frobenius norm-square identity for right multiplication by a level-1 generator:
`‖X * inclLinearMap ℝ ι k v‖ ^ 2 = (∑ m : Fin k, ∑ u, X.coeff m.castSucc u ^ 2) * ∑ i, v i ^ 2`. -/
theorem norm_sq_mul_inclLinearMap (X : TruncatedTensor ℝ ι k) (v : ι → ℝ) :
    ‖X * inclLinearMap ℝ ι k v‖ ^ 2 =
      (∑ m : Fin k, ∑ u : Fin m.val → ι, X.coeff m.castSucc u ^ 2) * ∑ i : ι, v i ^ 2 := by
  rw [norm_sq_eq_sum_levels, Fin.sum_univ_succ]
  have h0 : ∑ u : Fin (0 : Fin (k + 1)).val → ι,
      ((X * inclLinearMap ℝ ι k v).coeff 0 u) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [coeff_mul_inclLinearMap_zero, sq, mul_zero]
  rw [h0, zero_add]
  have hterm : ∀ m : Fin k,
      (∑ w : Fin m.succ.val → ι, ((X * inclLinearMap ℝ ι k v).coeff m.succ w) ^ 2) =
        (∑ u : Fin m.val → ι, X.coeff m.castSucc u ^ 2) * ∑ i : ι, v i ^ 2 := by
    intro m
    let e : (Fin m.val → ι) × ι ≃ (Fin m.succ.val → ι) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last m.val))
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsum : ∀ u : Fin m.val → ι,
        (∑ i : ι, ((X * inclLinearMap ℝ ι k v).coeff m.succ (e (u, i))) ^ 2) =
          X.coeff m.castSucc u ^ 2 * ∑ i : ι, v i ^ 2 := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [e, Equiv.coe_fn_mk, coeff_mul_inclLinearMap_succ, Fin.init_snoc, Fin.snoc_last,
        mul_pow]
    simp_rw [hsum, ← Finset.sum_mul]
  simp_rw [hterm, ← Finset.sum_mul]

/-- Right multiplication by `inclLinearMap ℝ ι k (⇑v)` satisfies
`‖X * inclLinearMap ℝ ι k (⇑v)‖ ≤ ‖X‖ * ‖v‖`. -/
theorem norm_mul_inclEuclideanCLM_le (X : TruncatedTensor ℝ ι k) (v : EuclideanSpace ℝ ι) :
    ‖X * inclLinearMap ℝ ι k (⇑v)‖ ≤ ‖X‖ * ‖v‖ := by
  have hle : ∑ m : Fin k, ∑ u : Fin m.val → ι, X.coeff m.castSucc u ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_eq_sum_levels, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : ‖X * inclLinearMap ℝ ι k (⇑v)‖ ^ 2 ≤ (‖X‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_mul_inclLinearMap, ← EuclideanSpace.real_norm_sq_eq v, mul_pow]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg X) (norm_nonneg v))).mp hsq

/-- Right multiplication by the coordinate basis generator `inclLinearMap ℝ ι k (Pi.single i 1)`
does not increase the Frobenius norm. -/
theorem norm_mul_inclSingle_le [DecidableEq ι] (X : TruncatedTensor ℝ ι k) (i : ι) :
    ‖X * inclLinearMap ℝ ι k (Pi.single i (1 : ℝ))‖ ≤ ‖X‖ := by
  have hle : ∑ m : Fin k, ∑ u : Fin m.val → ι, X.coeff m.castSucc u ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_eq_sum_levels, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsingle : ∑ r : ι, ((Pi.single i (1 : ℝ) : ι → ℝ) r) ^ 2 = 1 := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro r hr
      simp [Pi.single_eq_of_ne hr]
  have hsq : ‖X * inclLinearMap ℝ ι k (Pi.single i (1 : ℝ))‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_mul_inclLinearMap, hsingle, mul_one]
    exact hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg X)).mp hsq

/-- Cauchy–Schwarz Frobenius norm bound for truncated tensor multiplication:
`‖X * Y‖ ≤ Real.sqrt (k + 1 : ℝ) * ‖X‖ * ‖Y‖`. -/
theorem norm_mul_le (X Y : TruncatedTensor ℝ ι k) :
    ‖X * Y‖ ≤ Real.sqrt (k + 1 : ℝ) * ‖X‖ * ‖Y‖ := by
  let A : Fin (k + 1) → ℝ := fun a ↦ ∑ u : Fin a.val → ι, X.coeff a u ^ 2
  let B : Fin (k + 1) → ℝ := fun b ↦ ∑ v : Fin b.val → ι, Y.coeff b v ^ 2
  have hlevel : ∀ j : Fin (k + 1),
      ∑ w : Fin j.val → ι, ((X * Y).coeff j w) ^ 2 ≤
        (k + 1 : ℝ) * ∑ a : Fin (j.val + 1),
          A ⟨a.val, by omega⟩ * B ⟨j.val - a.val, by omega⟩ := by
    intro j
    have hpt : ∀ w : Fin j.val → ι,
        ((X * Y).coeff j w) ^ 2 ≤
          (k + 1 : ℝ) * ∑ a : Fin (j.val + 1),
            X.coeff ⟨a.val, by omega⟩ (Fin.take a.val (by omega) w) ^ 2 *
              Y.coeff ⟨j.val - a.val, by omega⟩ (Fin.subword a.val (j.val - a.val) (by omega) w) ^
                2 := by
      intro w
      rw [coeff_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin (j.val + 1) ↦ (1 : ℝ))
        (fun a : Fin (j.val + 1) ↦
          X.coeff ⟨a.val, by omega⟩ (Fin.take a.val (by omega) w) *
            Y.coeff ⟨j.val - a.val, by omega⟩ (Fin.subword a.val (j.val - a.val) (by omega) w))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_pow] at hcs
      have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by
        exact_mod_cast j.isLt
      exact hcs.trans (mul_le_mul_of_nonneg_right hj_le
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    calc
      ∑ w : Fin j.val → ι, ((X * Y).coeff j w) ^ 2
          ≤ ∑ w : Fin j.val → ι, (k + 1 : ℝ) * ∑ a : Fin (j.val + 1),
              X.coeff ⟨a.val, by omega⟩ (Fin.take a.val (by omega) w) ^ 2 *
                Y.coeff ⟨j.val - a.val, by omega⟩
                  (Fin.subword a.val (j.val - a.val) (by omega) w) ^ 2 :=
            Finset.sum_le_sum fun w _ ↦ hpt w
      _ = (k + 1 : ℝ) * ∑ a : Fin (j.val + 1), ∑ w : Fin j.val → ι,
            X.coeff ⟨a.val, by omega⟩ (Fin.take a.val (by omega) w) ^ 2 *
              Y.coeff ⟨j.val - a.val, by omega⟩
                (Fin.subword a.val (j.val - a.val) (by omega) w) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (k + 1 : ℝ) * ∑ a : Fin (j.val + 1),
            A ⟨a.val, by omega⟩ * B ⟨j.val - a.val, by omega⟩ := by
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have ha_le : a.val ≤ j.val := Nat.le_of_lt_succ a.isLt
            let e : (Fin j.val → ι) ≃ (Fin a.val → ι) × (Fin (j.val - a.val) → ι) :=
              Fin.splitWordEquiv a.val (j.val - a.val) (by omega)
            rw [← e.symm.sum_comp, Fintype.sum_prod_type]
            have hsimp : ∀ p : (Fin a.val → ι) × (Fin (j.val - a.val) → ι),
                X.coeff ⟨a.val, by omega⟩ (Fin.take a.val (by omega) (e.symm p)) ^ 2 *
                  Y.coeff ⟨j.val - a.val, by omega⟩
                    (Fin.subword a.val (j.val - a.val) (by omega) (e.symm p)) ^ 2 =
                  X.coeff ⟨a.val, by omega⟩ p.1 ^ 2 *
                    Y.coeff ⟨j.val - a.val, by omega⟩ p.2 ^ 2 := by
              intro p
              have h1 : Fin.take a.val ha_le (e.symm p) = p.1 :=
                congrArg Prod.fst (e.apply_symm_apply p)
              have h2 : Fin.subword a.val (j.val - a.val) (by omega) (e.symm p) = p.2 :=
                congrArg Prod.snd (e.apply_symm_apply p)
              rw [h1, h2]
            simp_rw [hsimp, ← Finset.mul_sum, ← Finset.sum_mul]
            rfl
  let φ : (Σ j : Fin (k + 1), Fin (j.val + 1)) → Fin (k + 1) × Fin (k + 1) :=
    fun p ↦ (⟨p.2.val, by omega⟩, ⟨p.1.val - p.2.val, by omega⟩)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ h
    have h1 : a₁.val = a₂.val := congrArg (fun q ↦ q.1.val) h
    have h2 : j₁.val - a₁.val = j₂.val - a₂.val := congrArg (fun q ↦ q.2.val) h
    have ha₁ : a₁.val ≤ j₁.val := Nat.le_of_lt_succ a₁.isLt
    have ha₂ : a₂.val ≤ j₂.val := Nat.le_of_lt_succ a₂.isLt
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h1))
  have hsum_le :
      (∑ j : Fin (k + 1), ∑ a : Fin (j.val + 1),
          A ⟨a.val, by omega⟩ * B ⟨j.val - a.val, by omega⟩) ≤
        (∑ a : Fin (k + 1), A a) * (∑ b : Fin (k + 1), B b) := by
    calc
      ∑ j : Fin (k + 1), ∑ a : Fin (j.val + 1),
          A ⟨a.val, by omega⟩ * B ⟨j.val - a.val, by omega⟩
          = ∑ p : (Σ j : Fin (k + 1), Fin (j.val + 1)), A (φ p).1 * B (φ p).2 :=
            (Fintype.sum_sigma (fun p ↦ A (φ p).1 * B (φ p).2)).symm
      _ = ∑ q ∈ Finset.univ.image φ, A q.1 * B q.2 := by
            rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hφ_inj h)]
      _ ≤ ∑ q : Fin (k + 1) × Fin (k + 1), A q.1 * B q.2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦ ?_
            exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (∑ a : Fin (k + 1), A a) * (∑ b : Fin (k + 1), B b) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsq : ‖X * Y‖ ^ 2 ≤ (Real.sqrt (k + 1 : ℝ) * ‖X‖ * ‖Y‖) ^ 2 := by
    calc
      ‖X * Y‖ ^ 2 = ∑ j : Fin (k + 1), ∑ w : Fin j.val → ι, ((X * Y).coeff j w) ^ 2 :=
            norm_sq_eq_sum_levels (X * Y)
      _ ≤ ∑ j : Fin (k + 1), (k + 1 : ℝ) * ∑ a : Fin (j.val + 1),
            A ⟨a.val, by omega⟩ * B ⟨j.val - a.val, by omega⟩ :=
            Finset.sum_le_sum fun j _ ↦ hlevel j
      _ = (k + 1 : ℝ) * ∑ j : Fin (k + 1), ∑ a : Fin (j.val + 1),
            A ⟨a.val, by omega⟩ * B ⟨j.val - a.val, by omega⟩ := (Finset.mul_sum _ _ _).symm
      _ ≤ (k + 1 : ℝ) * ((∑ a : Fin (k + 1), A a) * (∑ b : Fin (k + 1), B b)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (k + 1 : ℝ) * (‖X‖ ^ 2 * ‖Y‖ ^ 2) := by
            rw [← norm_sq_eq_sum_levels X, ← norm_sq_eq_sum_levels Y]
      _ = (Real.sqrt (k + 1 : ℝ) * ‖X‖ * ‖Y‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end NormBounds

section MulCLMAndSmoothness

/-- Truncated tensor multiplication bundled as a continuous bilinear operator
`TruncatedTensor ℝ ι k →L[ℝ] TruncatedTensor ℝ ι k →L[ℝ] TruncatedTensor ℝ ι k`. -/
noncomputable def mulCLM (ι : Type*) [Fintype ι] (k : ℕ) :
    TruncatedTensor ℝ ι k →L[ℝ] TruncatedTensor ℝ ι k →L[ℝ] TruncatedTensor ℝ ι k :=
  LinearMap.mkContinuous₂
    (LinearMap.mul ℝ (TruncatedTensor ℝ ι k))
    (Real.sqrt (k + 1 : ℝ))
    norm_mul_le

/-- Definitional unfolding of `TruncatedTensor.mulCLM ι k`. -/
lemma mulCLM_def (ι : Type*) [Fintype ι] (k : ℕ) :
    mulCLM ι k =
      LinearMap.mkContinuous₂
        (LinearMap.mul ℝ (TruncatedTensor ℝ ι k))
        (Real.sqrt (k + 1 : ℝ))
        norm_mul_le := rfl

section MulCLMAPI

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Evaluating `TruncatedTensor.mulCLM ι k X Y` gives `X * Y`. -/
@[simp, grind =]
lemma mulCLM_apply (X Y : TruncatedTensor ℝ ι k) :
    mulCLM ι k X Y = X * Y := rfl

/-- Operator norm bound `‖mulCLM ι k‖ ≤ Real.sqrt (k + 1 : ℝ)`. -/
theorem opNorm_mulCLM_le : ‖mulCLM ι k‖ ≤ Real.sqrt (k + 1 : ℝ) :=
  LinearMap.mkContinuous₂_norm_le _ (Real.sqrt_nonneg _) norm_mul_le

/-- Left multiplication by `X` bundled as a continuous linear operator on
`TruncatedTensor ℝ ι k`. -/
noncomputable def leftMulCLM (X : TruncatedTensor ℝ ι k) :
    TruncatedTensor ℝ ι k →L[ℝ] TruncatedTensor ℝ ι k :=
  mulCLM ι k X

/-- Definitional unfolding of `TruncatedTensor.leftMulCLM X`. -/
lemma leftMulCLM_def (X : TruncatedTensor ℝ ι k) :
    leftMulCLM X = mulCLM ι k X := rfl

/-- Applying `TruncatedTensor.leftMulCLM X` to `Y` gives `X * Y`. -/
@[simp, grind =]
lemma leftMulCLM_apply (X Y : TruncatedTensor ℝ ι k) :
    leftMulCLM X Y = X * Y := rfl

/-- Right multiplication by `Y` bundled as a continuous linear operator on
`TruncatedTensor ℝ ι k`. -/
noncomputable def rightMulCLM (Y : TruncatedTensor ℝ ι k) :
    TruncatedTensor ℝ ι k →L[ℝ] TruncatedTensor ℝ ι k :=
  (mulCLM ι k).flip Y

/-- Definitional unfolding of `TruncatedTensor.rightMulCLM Y`. -/
lemma rightMulCLM_def (Y : TruncatedTensor ℝ ι k) :
    rightMulCLM Y = (mulCLM ι k).flip Y := rfl

/-- Applying `TruncatedTensor.rightMulCLM Y` to `X` gives `X * Y`. -/
@[simp, grind =]
lemma rightMulCLM_apply (X Y : TruncatedTensor ℝ ι k) :
    rightMulCLM Y X = X * Y := rfl

/-- Truncated tensor multiplication `(X, Y) ↦ X * Y` is real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_mul :
    ContDiff ℝ ⊤ (fun p : TruncatedTensor ℝ ι k × TruncatedTensor ℝ ι k ↦ p.1 * p.2) :=
  (mulCLM ι k).isBoundedBilinearMap.contDiff

/-- Continuity of multiplication on `TruncatedTensor ℝ ι k`. -/
instance instContinuousMul : ContinuousMul (TruncatedTensor ℝ ι k) :=
  ⟨contDiff_mul.continuous⟩

/-- Truncated tensor multiplication `(X, Y) ↦ X * Y` is jointly continuous. -/
theorem continuous_mul :
    Continuous (fun p : TruncatedTensor ℝ ι k × TruncatedTensor ℝ ι k ↦ p.1 * p.2) :=
  contDiff_mul.continuous

end MulCLMAPI

end MulCLMAndSmoothness

/-! ### 3. Polynomial exp/log maps, continuity, and closedness -/

section ExpLogPoly

variable {ι : Type*} {k : ℕ}

/-- Global polynomial exponential extension on `TruncatedTensor ℝ ι k`, defined as the finite
degree-`k` truncation `∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ • X ^ j`. -/
noncomputable def expPoly (X : TruncatedTensor ℝ ι k) : TruncatedTensor ℝ ι k :=
  ∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ • X ^ j

/-- Definitional unfolding of `TruncatedTensor.expPoly X`. -/
lemma expPoly_def (X : TruncatedTensor ℝ ι k) :
    expPoly X = ∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ)⁻¹ • X ^ j := rfl

/-- `TruncatedTensor.expPoly 0 = 1`. -/
@[simp]
theorem expPoly_zero : expPoly (0 : TruncatedTensor ℝ ι k) = 1 := by
  rw [expPoly_def, Finset.sum_range_succ']
  simp

private lemma qsmul_eq_real_smul (q : ℚ) (X : TruncatedTensor ℝ ι k) :
    q • X = (q : ℝ) • X := by
  ext j w
  simp [Rat.smul_def]

/-- On the augmentation ideal `augIdeal ℝ ι k`, `TruncatedTensor.expPoly` agrees with
`IsNilpotent.exp`. -/
theorem expPoly_eq_exp_of_mem_augIdeal {X : TruncatedTensor ℝ ι k} (hX : X ∈ augIdeal ℝ ι k) :
    expPoly X = IsNilpotent.exp X := by
  rw [expPoly_def, exp_eq_sum_range hX]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [qsmul_eq_real_smul]
  simp

/-- Global polynomial logarithm extension on `TruncatedTensor ℝ ι k`, defined as the finite
degree-`k` truncation `∑ j ∈ Finset.Ico 1 (k + 1), ((-1 : ℝ) ^ (j + 1) / j) • (S - 1) ^ j`. -/
noncomputable def logPoly (S : TruncatedTensor ℝ ι k) : TruncatedTensor ℝ ι k :=
  ∑ j ∈ Finset.Ico 1 (k + 1), ((-1 : ℝ) ^ (j + 1) / j) • (S - 1) ^ j

/-- Definitional unfolding of `TruncatedTensor.logPoly S`. -/
lemma logPoly_def (S : TruncatedTensor ℝ ι k) :
    logPoly S = ∑ j ∈ Finset.Ico 1 (k + 1), ((-1 : ℝ) ^ (j + 1) / j) • (S - 1) ^ j := rfl

/-- `TruncatedTensor.logPoly 1 = 0`. -/
@[simp]
theorem logPoly_one : logPoly (1 : TruncatedTensor ℝ ι k) = 0 := by
  rw [logPoly_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  simp [sub_self, zero_pow hj1]

/-- Whenever `S.levelZero = 1`, `TruncatedTensor.logPoly S` agrees with `IsNilpotent.log S`. -/
theorem logPoly_eq_log_of_levelZero_eq_one {S : TruncatedTensor ℝ ι k} (hS : S.levelZero = 1) :
    logPoly S = IsNilpotent.log S := by
  rw [logPoly_def, log_eq_sum_range hS, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos k)]
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [qsmul_eq_real_smul]
  simp

/-- Characterization of `IsNilpotent.exp '' (L : Set (TruncatedTensor ℝ ι k))` for any real
subspace `L ≤ (augIdeal ℝ ι k).restrictScalars ℝ`. -/
theorem mem_exp_image_iff_of_le_augIdeal {L : Submodule ℝ (TruncatedTensor ℝ ι k)}
    (hL : L ≤ (augIdeal ℝ ι k).restrictScalars ℝ) {S : TruncatedTensor ℝ ι k} :
    S ∈ IsNilpotent.exp '' (L : Set (TruncatedTensor ℝ ι k)) ↔
      S.levelZero = 1 ∧ IsNilpotent.log S ∈ L := by
  constructor
  · rintro ⟨X, hXL, rfl⟩
    have hX_aug : X ∈ augIdeal ℝ ι k := hL hXL
    exact ⟨levelZero_exp hX_aug, by rwa [log_exp_of_mem_augIdeal hX_aug]⟩
  · rintro ⟨hS0, hlog⟩
    exact ⟨IsNilpotent.log S, hlog, exp_log_of_levelZero_eq_one hS0⟩

end ExpLogPoly

section SmoothnessAndClosedness

variable {ι : Type*} [Fintype ι] {k : ℕ}

private lemma contDiff_pow (m : ℕ) :
    ContDiff ℝ ⊤ (fun X : TruncatedTensor ℝ ι k ↦ X ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact contDiff_const
  | succ m ih =>
    simp_rw [pow_succ]
    exact contDiff_mul.comp (ih.prodMk contDiff_id)

/-- The polynomial exponential `TruncatedTensor.expPoly` is `ContDiff ℝ ⊤` on
`TruncatedTensor ℝ ι k`. -/
theorem contDiff_expPoly : ContDiff ℝ ⊤ (expPoly (ι := ι) (k := k)) := by
  change ContDiff ℝ ⊤ (fun X : TruncatedTensor ℝ ι k ↦ expPoly X)
  simp only [expPoly_def]
  exact ContDiff.sum fun j _ ↦ (contDiff_pow j).const_smul ((j.factorial : ℝ)⁻¹)

/-- The polynomial logarithm `TruncatedTensor.logPoly` is `ContDiff ℝ ⊤` on
`TruncatedTensor ℝ ι k`. -/
theorem contDiff_logPoly : ContDiff ℝ ⊤ (logPoly (ι := ι) (k := k)) := by
  change ContDiff ℝ ⊤ (fun S : TruncatedTensor ℝ ι k ↦ logPoly S)
  simp only [logPoly_def]
  exact ContDiff.sum fun j _ ↦
    ((contDiff_pow j).comp (contDiff_id.sub contDiff_const)).const_smul
      ((-1 : ℝ) ^ (j + 1) / j)

/-- The polynomial exponential `TruncatedTensor.expPoly` is globally continuous. -/
theorem continuous_expPoly : Continuous (expPoly (ι := ι) (k := k)) :=
  contDiff_expPoly.continuous

/-- The polynomial logarithm `TruncatedTensor.logPoly` is globally continuous. -/
theorem continuous_logPoly : Continuous (logPoly (ι := ι) (k := k)) :=
  contDiff_logPoly.continuous

/-- `IsNilpotent.exp` is continuous on the augmentation ideal `augIdeal ℝ ι k`. -/
theorem continuousOn_exp_augIdeal :
    ContinuousOn IsNilpotent.exp (augIdeal ℝ ι k : Set (TruncatedTensor ℝ ι k)) :=
  continuous_expPoly.continuousOn.congr fun _ hX ↦ (expPoly_eq_exp_of_mem_augIdeal hX).symm

/-- `IsNilpotent.log` is continuous on `{ S : TruncatedTensor ℝ ι k | S.levelZero = 1 }`. -/
theorem continuousOn_log_levelZero_eq_one :
    ContinuousOn IsNilpotent.log { S : TruncatedTensor ℝ ι k | S.levelZero = 1 } :=
  continuous_logPoly.continuousOn.congr fun _ hS ↦
    (logPoly_eq_log_of_levelZero_eq_one hS).symm

/-- Each word coordinate `X ↦ X.coeff j w` is continuous on `TruncatedTensor ℝ ι k`. -/
theorem continuous_coeff (j : Fin (k + 1)) (w : Fin j.val → ι) :
    Continuous (fun X : TruncatedTensor ℝ ι k ↦ X.coeff j w) := by
  have hlip : LipschitzWith 1 (fun X : TruncatedTensor ℝ ι k ↦ X.coeff j w) :=
    LipschitzWith.of_dist_le_mul fun X Y ↦ by
      simpa [Real.dist_eq, dist_eq_norm, one_mul, coeff_sub] using abs_coeff_le_norm (X - Y) j w
  exact hlip.continuous

/-- The scalar augmentation map `X ↦ X.levelZero` is continuous on `TruncatedTensor ℝ ι k`. -/
theorem continuous_levelZero :
    Continuous (fun X : TruncatedTensor ℝ ι k ↦ X.levelZero) := by
  simpa only [levelZero_def] using continuous_coeff ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0

/-- Truncated word evaluation `X ↦ X.evalWord w` is continuous for every word `w : List ι`. -/
theorem continuous_evalWord (w : List ι) :
    Continuous (fun X : TruncatedTensor ℝ ι k ↦ X.evalWord w) := by
  by_cases hw : w.length ≤ k
  · have heq : (fun X : TruncatedTensor ℝ ι k ↦ X.evalWord w) =
        fun X ↦ X.coeff ⟨w.length, Nat.lt_succ_of_le hw⟩ (fun r ↦ w[r.val]) :=
      funext fun X ↦ evalWord_of_length_le X hw
    rw [heq]
    exact continuous_coeff ⟨w.length, Nat.lt_succ_of_le hw⟩ (fun r ↦ w[r.val])
  · have heq : (fun X : TruncatedTensor ℝ ι k ↦ X.evalWord w) = fun _ ↦ 0 :=
      funext fun X ↦ evalWord_of_lt_length X (Nat.lt_of_not_ge hw)
    rw [heq]
    exact continuous_const

/-- The augmentation ideal `augIdeal ℝ ι k` is closed in `TruncatedTensor ℝ ι k`. -/
theorem isClosed_augIdeal :
    IsClosed (augIdeal ℝ ι k : Set (TruncatedTensor ℝ ι k)) := by
  have hset : (augIdeal ℝ ι k : Set (TruncatedTensor ℝ ι k)) =
      (fun X : TruncatedTensor ℝ ι k ↦ X.levelZero) ⁻¹' {0} := by
    ext X
    simp
  rw [hset]
  exact isClosed_singleton.preimage continuous_levelZero

/-- The unit-augmentation hyperplane `{ S : TruncatedTensor ℝ ι k | S.levelZero = 1 }` is
closed. -/
theorem isClosed_levelZero_eq_one :
    IsClosed { S : TruncatedTensor ℝ ι k | S.levelZero = 1 } :=
  isClosed_singleton.preimage continuous_levelZero

private lemma continuous_list_evalWord_sum (l : List (List ι)) :
    Continuous (fun S : TruncatedTensor ℝ ι k ↦ (l.map S.evalWord).sum) := by
  induction l with
  | nil =>
    simpa using continuous_const
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons] using (continuous_evalWord w).fun_add ih

/-- Ree's shuffle-relation locus `{ S : TruncatedTensor ℝ ι k | S.HasShuffleRelations }` is closed
in `TruncatedTensor ℝ ι k`. -/
theorem isClosed_hasShuffleRelations :
    IsClosed { S : TruncatedTensor ℝ ι k | S.HasShuffleRelations } := by
  have hset : { S : TruncatedTensor ℝ ι k | S.HasShuffleRelations } =
      { S | S.evalWord [] = 1 } ∩
        ⋂ (u : List ι) (v : List ι) (_ : u.length + v.length ≤ k),
          { S | S.evalWord u * S.evalWord v = List.shufSum S.evalWord u v } := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      hasShuffleRelations_iff_evalWord]
  rw [hset]
  refine IsClosed.inter (isClosed_eq (continuous_evalWord []) continuous_const) ?_
  refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
  have hlhs : Continuous (fun S : TruncatedTensor ℝ ι k ↦ S.evalWord u * S.evalWord v) :=
    (continuous_evalWord u).mul (continuous_evalWord v)
  have hrhs : Continuous (fun S : TruncatedTensor ℝ ι k ↦ List.shufSum S.evalWord u v) := by
    simpa only [List.shufSum_def] using continuous_list_evalWord_sum (List.shuffleWords u v)
  exact isClosed_eq hlhs hrhs

/-- For any real subspace `L ≤ (augIdeal ℝ ι k).restrictScalars ℝ`, its exponential image
`IsNilpotent.exp '' (L : Set (TruncatedTensor ℝ ι k))` is closed in `TruncatedTensor ℝ ι k`. -/
theorem isClosed_exp_image_of_le_augIdeal {L : Submodule ℝ (TruncatedTensor ℝ ι k)}
    (hL : L ≤ (augIdeal ℝ ι k).restrictScalars ℝ) :
    IsClosed (IsNilpotent.exp '' (L : Set (TruncatedTensor ℝ ι k))) := by
  have hset : IsNilpotent.exp '' (L : Set (TruncatedTensor ℝ ι k)) =
      { S : TruncatedTensor ℝ ι k | S.levelZero = 1 } ∩
        (logPoly ⁻¹' (L : Set (TruncatedTensor ℝ ι k))) := by
    ext S
    rw [mem_exp_image_iff_of_le_augIdeal hL]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨hS0, hlog⟩ ↦ ⟨hS0, by rwa [logPoly_eq_log_of_levelZero_eq_one hS0]⟩,
      fun ⟨hS0, hlog⟩ ↦ ⟨hS0, by rwa [← logPoly_eq_log_of_levelZero_eq_one hS0]⟩⟩
  rw [hset]
  exact isClosed_levelZero_eq_one.inter
    (L.isClosed_of_finiteDimensional.preimage continuous_logPoly)

/-- The exponential image `IsNilpotent.exp '' (augIdeal ℝ ι k : Set (TruncatedTensor ℝ ι k))` is
closed in `TruncatedTensor ℝ ι k`. -/
theorem isClosed_exp_augIdeal :
    IsClosed (IsNilpotent.exp '' (augIdeal ℝ ι k : Set (TruncatedTensor ℝ ι k))) :=
  isClosed_exp_image_of_le_augIdeal (L := (augIdeal ℝ ι k).restrictScalars ℝ) le_rfl

end SmoothnessAndClosedness

end TruncatedTensor
