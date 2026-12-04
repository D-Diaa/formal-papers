module

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Finite-Dimensional Kernel Ridge Regression Objectives

This module develops finite-dimensional Kernel Ridge Regression (KRR) objectives and their
variational optimality theory, bridging the abstract vector-valued reproducing kernel Hilbert space
theory of `PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge` and
`PaperLib.Analysis.PositiveDefinite.Aronszajn` with finite real Gram-matrix and
inducing-points formulations:

1. **Half-scaled RKHS objective (`PaperLib.RKHS.halfKrrObjective`)**: connects the unnormalized
   objective $\frac{1}{2} \sum_{i=1}^n \|f(x_i) - y_i\|^2 + \frac{\lambda}{2} \|f\|^2$ to the
   mean-scaled objective `RKHS.krrObjective`, the generalized regularizer objective
   `RKHS.regObjective`, the unique minimizer `RKHS.krrEstimator`, and the finite-sample span
   `RKHS.sampleSubspace`.
2. **Primal matrix objective (`PaperLib.Matrix.primalKrrObjective`)**: proves the exact evaluation
   identity relating `PaperLib.RKHS.halfKrrObjective` on finite kernel expansions
   $\sum_j K(x_j, \cdot) w_j$ to the quadratic matrix objective
   $\frac{1}{2} \|K w - y\|_2^2 + \frac{\lambda}{2} w^{\mathsf{T}} K w$, establishes quadratic
   excess decompositions, characterizes global minimizers for positive semidefinite $K$ via the
   normal equations $K ((K + \lambda I) w - y) = 0$ and for positive definite $K$ via the linear
   system $(K + \lambda I) w = y$, and links solutions of $(K + \lambda I) w^\star = y$ to
   `RKHS.krrEstimator`.
3. **Inducing-points matrix objective (`PaperLib.Matrix.inducingKrrObjective`)**: develops the
   Nyström / inducing-points objective
   $\frac{1}{2} \|K_{nm} w - y\|_2^2 + \frac{\lambda}{2} w^{\mathsf{T}} K_{mm} w$, proving the
   exact quadratic excess identity and characterizing global minimizers for positive semidefinite
   $K_{mm}$ via the normal equations $(K_{nm}^{\mathsf{T}} K_{nm} + \lambda K_{mm}) w =
   K_{nm}^{\mathsf{T}} y$.
4. **Two-point non-vacuity and sharpness witnesses**: exhibits an explicit strictly positive
   definite $2 \times 2$ witness linking matrix minimization to `RKHS.OfKernel`, and a singular
   positive semidefinite $2 \times 2$ witness showing that $(K + \lambda I) w = y$ is strictly
   stronger than global optimality when $K$ is merely positive semidefinite.

## Main declarations

* `PaperLib.RKHS.halfKrrObjective`, `PaperLib.RKHS.halfKrrObjective_def`,
  `PaperLib.RKHS.halfKrrObjective_zero`, `PaperLib.RKHS.halfKrrObjective_eq_mul_krrObjective`,
  `PaperLib.RKHS.halfKrrObjective_eq_regObjective`,
  `PaperLib.RKHS.isMinOn_halfKrrObjective_iff_eq_krrEstimator`,
  `PaperLib.RKHS.mem_sampleSubspace_of_isMinOn_halfKrrObjective`.
* `PaperLib.Matrix.primalKrrObjective`, `PaperLib.Matrix.primalKrrObjective_def`,
  `PaperLib.Matrix.primalKrrObjective_zero`, `PaperLib.Matrix.primalKrrObjective_nonneg`,
  `PaperLib.Matrix.halfKrrObjective_sum_kerFun_eq_primalKrrObjective`,
  `PaperLib.Matrix.primalKrrObjective_eq_add_of_linsys`,
  `PaperLib.Matrix.isMinOn_primalKrrObjective_of_linsys`,
  `PaperLib.Matrix.isMinOn_primalKrrObjective_iff_normalEq`,
  `PaperLib.Matrix.isMinOn_primalKrrObjective_iff_linsys_of_posDef`,
  `PaperLib.Matrix.primalKrrObjective_representer_krrEstimator`.
* `PaperLib.Matrix.inducingKrrObjective`, `PaperLib.Matrix.inducingKrrObjective_def`,
  `PaperLib.Matrix.inducingKrrObjective_zero`, `PaperLib.Matrix.inducingKrrObjective_nonneg`,
  `PaperLib.Matrix.inducingKrrObjective_eq_add_of_normalEq`,
  `PaperLib.Matrix.isMinOn_inducingKrrObjective_iff_normalEq`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

/-! ### Half-scaled RKHS KRR objective -/

section
open RKHS

namespace PaperLib.RKHS

section HalfKrrObjective

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X V]

/-- Half-scaled empirical Kernel Ridge Regression objective on a real vector-valued RKHS `H`:
`(1 / 2) * ∑ i, ‖f (x i) - y i‖ ^ 2 + (lam / 2) * ‖f‖ ^ 2`. -/
def halfKrrObjective {n : ℕ} (x : Fin n → X) (y : Fin n → V) (lam : ℝ) (f : H) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ‖f (x i) - y i‖ ^ 2 + (lam / 2) * ‖f‖ ^ 2

/-- Unfolding formula for `PaperLib.RKHS.halfKrrObjective`. -/
theorem halfKrrObjective_def {n : ℕ} (x : Fin n → X) (y : Fin n → V) (lam : ℝ) (f : H) :
    halfKrrObjective H x y lam f =
      (1 / 2 : ℝ) * ∑ i : Fin n, ‖f (x i) - y i‖ ^ 2 + (lam / 2) * ‖f‖ ^ 2 := by
  rfl

/-- Evaluation of `PaperLib.RKHS.halfKrrObjective` at the zero function `0 : H`. -/
@[simp, grind =]
theorem halfKrrObjective_zero {n : ℕ} (x : Fin n → X) (y : Fin n → V) (lam : ℝ) :
    halfKrrObjective H x y lam 0 = (1 / 2 : ℝ) * ∑ i : Fin n, ‖y i‖ ^ 2 := by
  simp [halfKrrObjective_def]

/-- For `0 < n`, `halfKrrObjective H x y lam f` equals
`((n : ℝ) / 2) * krrObjective H x y (lam / n) f`. -/
theorem halfKrrObjective_eq_mul_krrObjective {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (y : Fin n → V) (lam : ℝ) (f : H) :
    halfKrrObjective H x y lam f = ((n : ℝ) / 2) * krrObjective H x y (lam / n) f := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [halfKrrObjective_def, krrObjective_def]
  field_simp [hn_ne]

end HalfKrrObjective

section HalfKrrScalarAndMin

/-- For a scalar real RKHS (`V = ℝ`), `halfKrrObjective` coincides with `RKHS.regObjective`
for the half-squared empirical loss and quadratic norm penalty `(lam / 2) * r ^ 2`. -/
theorem halfKrrObjective_eq_regObjective {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (lam : ℝ) (f : H) :
    halfKrrObjective H x y lam f =
      regObjective (fun v : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (v i - y i) ^ 2)
        (fun r : ℝ ↦ (lam / 2) * r ^ 2) x f := by
  rw [halfKrrObjective_def, regObjective_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- For `0 < n` and `0 < lam` on a complete RKHS `H`, a function `f : H` globally minimizes
`halfKrrObjective H x y lam` if and only if it equals `krrEstimator H x y (lam / n)`. -/
theorem isMinOn_halfKrrObjective_iff_eq_krrEstimator {X V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → V) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    IsMinOn (halfKrrObjective H x y lam) Set.univ f ↔
      f = krrEstimator H x y (div_pos hlam (Nat.cast_pos.mpr hn)) := by
  have hpos : (0 : ℝ) < (n : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hn) zero_lt_two
  have hmin_iff :
      IsMinOn (halfKrrObjective H x y lam) Set.univ f ↔
        IsMinOn (krrObjective H x y (lam / n)) Set.univ f := by
    constructor
    · intro h g hg
      have hfg : halfKrrObjective H x y lam f ≤ halfKrrObjective H x y lam g := h hg
      rw [halfKrrObjective_eq_mul_krrObjective H hn,
        halfKrrObjective_eq_mul_krrObjective H hn] at hfg
      exact le_of_mul_le_mul_left hfg hpos
    · intro h g hg
      change halfKrrObjective H x y lam f ≤ halfKrrObjective H x y lam g
      rw [halfKrrObjective_eq_mul_krrObjective H hn,
        halfKrrObjective_eq_mul_krrObjective H hn]
      exact mul_le_mul_of_nonneg_left (h hg) hpos.le
  rw [hmin_iff]
  refine ⟨fun hmin ↦ eq_krrEstimator_of_isMinOn H x y _ hmin, fun hf ↦ ?_⟩
  subst hf
  intro g _
  exact (isLeast_krrObjective H x y _).2 ⟨g, rfl⟩

/-- Every global minimizer of `halfKrrObjective H x y lam` on a scalar real RKHS with `0 < lam`
belongs to the finite-sample kernel span `sampleSubspace H x`. -/
theorem mem_sampleSubspace_of_isMinOn_halfKrrObjective {X : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {n : ℕ} {x : Fin n → X} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {f : H}
    (hmin : IsMinOn (halfKrrObjective H x y lam) Set.univ f) :
    f ∈ sampleSubspace H x := by
  have hmin' : IsMinOn
      (regObjective (fun v : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (v i - y i) ^ 2)
        (fun r : ℝ ↦ (lam / 2) * r ^ 2) x) Set.univ f := by
    intro g hg
    have hg' : halfKrrObjective H x y lam f ≤ halfKrrObjective H x y lam g := hmin hg
    rwa [halfKrrObjective_eq_regObjective, halfKrrObjective_eq_regObjective] at hg'
  have hstrict : StrictMonoOn (fun r : ℝ ↦ (lam / 2) * r ^ 2) (Set.Ici 0) := by
    intro a ha b hb hab
    have hsq : a ^ 2 < b ^ 2 := by
      have ha0 : 0 ≤ a := ha
      nlinarith
    exact mul_lt_mul_of_pos_left hsq (half_pos hlam)
  exact mem_sampleSubspace_of_isMinOn_regObjective hstrict hmin'

end HalfKrrScalarAndMin

end PaperLib.RKHS
end

/-! ### Primal and inducing-points matrix KRR objectives -/

open Matrix

namespace PaperLib.Matrix

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (A *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (Aᵀ *ᵥ u) := by
  calc (A *ᵥ v) ⬝ᵥ u = u ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _
    _ = (u ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec u A v
    _ = (Aᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (Aᵀ *ᵥ u) := dotProduct_comm _ _

section PrimalKrr

variable {n : Type*} [Fintype n]

/-- Primal finite-dimensional Kernel Ridge Regression objective for kernel matrix `K`, response
vector `y`, regularization `lam`, and coefficient vector `w`:
`(1 / 2) * ∑ i, ((K *ᵥ w) i - y i) ^ 2 + (lam / 2) * (w ⬝ᵥ (K *ᵥ w))`. -/
def primalKrrObjective (K : Matrix n n ℝ) (y : n → ℝ) (lam : ℝ) (w : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : n, ((K *ᵥ w) i - y i) ^ 2 + (lam / 2) * (w ⬝ᵥ (K *ᵥ w))

/-- Unfolding formula for `PaperLib.Matrix.primalKrrObjective`. -/
theorem primalKrrObjective_def (K : Matrix n n ℝ) (y : n → ℝ) (lam : ℝ) (w : n → ℝ) :
    primalKrrObjective K y lam w =
      (1 / 2 : ℝ) * ∑ i : n, ((K *ᵥ w) i - y i) ^ 2 + (lam / 2) * (w ⬝ᵥ (K *ᵥ w)) := by
  rfl

/-- Evaluation of `PaperLib.Matrix.primalKrrObjective` at `w = 0`. -/
@[simp, grind =]
theorem primalKrrObjective_zero (K : Matrix n n ℝ) (y : n → ℝ) (lam : ℝ) :
    primalKrrObjective K y lam 0 = (1 / 2 : ℝ) * ∑ i : n, y i ^ 2 := by
  simp [primalKrrObjective_def]

/-- For a positive semidefinite matrix `K` and `0 ≤ lam`, `primalKrrObjective K y lam w` is
nonnegative. -/
theorem primalKrrObjective_nonneg {K : Matrix n n ℝ} (hK : K.PosSemidef) (y : n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (w : n → ℝ) :
    0 ≤ primalKrrObjective K y lam w := by
  rw [primalKrrObjective_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : n, ((K *ᵥ w) i - y i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq : 0 ≤ w ⬝ᵥ (K *ᵥ w) := by simpa using hK.dotProduct_mulVec_nonneg w
  exact add_nonneg h1 (mul_nonneg (div_nonneg hlam zero_le_two) hq)

private lemma sum_kerFun_apply_scalar {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ} (hk : RKHS.IsScalarIdKernel H k)
    {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ) (z : X) :
    (∑ j : Fin m, RKHS.kerFun H (x j) (w j)) z = ∑ j : Fin m, k z (x j) * w j := by
  rw [← RKHS.eval_apply (H := H) z, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hker := (RKHS.isScalarIdKernel_iff H k).mp hk z (x j)
  rw [RKHS.eval_apply, RKHS.kerFun_apply, hker, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]

/-- Evaluating `PaperLib.RKHS.halfKrrObjective` on a finite kernel expansion
`∑ j, kerFun H (x j) (w j)` in a scalar separable RKHS coincides with
`PaperLib.Matrix.primalKrrObjective` for the Gram matrix `K i j = k (x i) (x j)`. -/
theorem halfKrrObjective_sum_kerFun_eq_primalKrrObjective {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : RKHS.IsScalarIdKernel H k) {m : ℕ} (x : Fin m → X) (y w : Fin m → ℝ) (lam : ℝ) :
    PaperLib.RKHS.halfKrrObjective H x y lam (∑ j : Fin m, RKHS.kerFun H (x j) (w j)) =
      primalKrrObjective (Matrix.of fun i j ↦ k (x i) (x j)) y lam w := by
  let K : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ k (x i) (x j)
  let f : H := ∑ j : Fin m, RKHS.kerFun H (x j) (w j)
  have hf_eval (i : Fin m) : f (x i) = (K *ᵥ w) i := by
    rw [sum_kerFun_apply_scalar hk]
    simp [K, Matrix.mulVec, dotProduct]
  have hnorm_sq : ‖f‖ ^ 2 = w ⬝ᵥ (K *ᵥ w) := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ i : Fin m, RKHS.kerFun H (x i) (w i), f⟫_ℝ = w ⬝ᵥ (K *ᵥ w)
    rw [sum_inner]
    simp_rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, hf_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change PaperLib.RKHS.halfKrrObjective H x y lam f = primalKrrObjective K y lam w
  rw [PaperLib.RKHS.halfKrrObjective_def, primalKrrObjective_def, hnorm_sq]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf_eval i, Real.norm_eq_abs, sq_abs]

section PrimalOptimality

variable [DecidableEq n]

private lemma primalKrrObjective_add_perturbation {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (y : n → ℝ) (lam : ℝ) (w₀ δ : n → ℝ) :
    primalKrrObjective K y lam (w₀ + δ) =
      primalKrrObjective K y lam w₀ +
        ((1 / 2 : ℝ) * ∑ i : n, (K *ᵥ δ) i ^ 2 + (lam / 2) * (δ ⬝ᵥ (K *ᵥ δ))) +
        δ ⬝ᵥ (K *ᵥ ((K + lam • 1) *ᵥ w₀ - y)) := by
  have hKT : Kᵀ = K := isHermitian_iff_isSymm.mp hK
  have hterm (i : n) :
      ((K *ᵥ (w₀ + δ)) i - y i) ^ 2 =
        ((K *ᵥ w₀) i - y i) ^ 2 + (K *ᵥ δ) i ^ 2 +
          2 * ((K *ᵥ δ) i * ((K *ᵥ w₀) i - y i)) := by
    rw [Matrix.mulVec_add, Pi.add_apply]
    ring
  have hquad_cross :
      w₀ ⬝ᵥ (K *ᵥ δ) = δ ⬝ᵥ (K *ᵥ w₀) := by
    rw [dotProduct_comm w₀ (K *ᵥ δ), dotProduct_mulVec_left K w₀ δ, hKT]
  have hquad_exp :
      (w₀ + δ) ⬝ᵥ (K *ᵥ (w₀ + δ)) =
        w₀ ⬝ᵥ (K *ᵥ w₀) + δ ⬝ᵥ (K *ᵥ δ) + 2 * (δ ⬝ᵥ (K *ᵥ w₀)) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hquad_cross]
    ring
  have hcross1 :
      (∑ i : n, (K *ᵥ δ) i * ((K *ᵥ w₀) i - y i)) = δ ⬝ᵥ (K *ᵥ (K *ᵥ w₀ - y)) := by
    have h1 : (∑ i : n, (K *ᵥ δ) i * ((K *ᵥ w₀) i - y i)) = (K *ᵥ δ) ⬝ᵥ (K *ᵥ w₀ - y) := by
      simp only [dotProduct, Pi.sub_apply]
    rw [h1, dotProduct_mulVec_left K (K *ᵥ w₀ - y) δ, hKT]
  have hcross2 :
      lam * (δ ⬝ᵥ (K *ᵥ w₀)) = δ ⬝ᵥ (K *ᵥ (lam • w₀)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hlin :
      δ ⬝ᵥ (K *ᵥ (K *ᵥ w₀ - y)) + δ ⬝ᵥ (K *ᵥ (lam • w₀)) =
        δ ⬝ᵥ (K *ᵥ ((K + lam • 1) *ᵥ w₀ - y)) := by
    rw [← dotProduct_add, ← Matrix.mulVec_add, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    congr 2
    abel
  simp_rw [primalKrrObjective_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hquad_exp]
  have hsum_cross :
      (1 / 2 : ℝ) * ∑ i : n, 2 * ((K *ᵥ δ) i * ((K *ᵥ w₀) i - y i)) =
        δ ⬝ᵥ (K *ᵥ (K *ᵥ w₀ - y)) := by
    rw [← Finset.mul_sum, ← mul_assoc]
    norm_num [hcross1]
  have hmul_cross :
      (lam / 2) * (2 * (δ ⬝ᵥ (K *ᵥ w₀))) = δ ⬝ᵥ (K *ᵥ (lam • w₀)) := by
    rw [← hcross2]
    ring
  linarith [hsum_cross, hmul_cross, hlin]

/-- Exact quadratic excess identity for `PaperLib.Matrix.primalKrrObjective` around any solution
`wStar` of `(K + lam • 1) *ᵥ wStar = y` when `K` is Hermitian. -/
theorem primalKrrObjective_eq_add_of_linsys {K : Matrix n n ℝ} (hK : K.IsHermitian)
    {y : n → ℝ} {lam : ℝ} {wStar : n → ℝ} (hw : (K + lam • 1) *ᵥ wStar = y) (w : n → ℝ) :
    primalKrrObjective K y lam w =
      primalKrrObjective K y lam wStar +
        ((1 / 2 : ℝ) * ∑ i : n, (K *ᵥ (w - wStar)) i ^ 2 +
          (lam / 2) * ((w - wStar) ⬝ᵥ (K *ᵥ (w - wStar)))) := by
  have heq : w = wStar + (w - wStar) := (add_sub_cancel wStar w).symm
  conv_lhs => rw [heq]
  rw [primalKrrObjective_add_perturbation hK, hw, sub_self, Matrix.mulVec_zero, dotProduct_zero,
    add_zero]

/-- Any solution `wStar` of `(K + lam • 1) *ᵥ wStar = y` globally minimizes `primalKrrObjective`
whenever `K` is positive semidefinite and `0 ≤ lam`. -/
theorem isMinOn_primalKrrObjective_of_linsys {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {y : n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {wStar : n → ℝ} (hw : (K + lam • 1) *ᵥ wStar = y) :
    IsMinOn (primalKrrObjective K y lam) Set.univ wStar := by
  intro w _
  change primalKrrObjective K y lam wStar ≤ primalKrrObjective K y lam w
  rw [primalKrrObjective_eq_add_of_linsys hK.isHermitian hw w]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : n, (K *ᵥ (w - wStar)) i ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq : 0 ≤ (w - wStar) ⬝ᵥ (K *ᵥ (w - wStar)) := by
    simpa using hK.dotProduct_mulVec_nonneg (w - wStar)
  exact le_add_of_nonneg_right (add_nonneg h1 (mul_nonneg (div_nonneg hlam zero_le_two) hq))

/-- Normal-equation characterization of global minimizers of `primalKrrObjective` for a positive
semidefinite matrix `K` and `0 ≤ lam`: `w` minimizes `primalKrrObjective K y lam` on `Set.univ`
if and only if `K *ᵥ ((K + lam • 1) *ᵥ w - y) = 0`. -/
theorem isMinOn_primalKrrObjective_iff_normalEq {K : Matrix n n ℝ} (hK : K.PosSemidef)
    (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : n → ℝ) :
    IsMinOn (primalKrrObjective K y lam) Set.univ w ↔ K *ᵥ ((K + lam • 1) *ᵥ w - y) = 0 := by
  refine ⟨fun hmin ↦ ?_, fun hnorm w' _ ↦ ?_⟩
  · set g : n → ℝ := K *ᵥ ((K + lam • 1) *ᵥ w - y)
    by_contra hg_ne
    have hg_pos : 0 < ∑ i : n, g i ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (g i)) ?_
      have hex : ∃ i : n, g i ≠ 0 := by
        by_contra h
        push Not at h
        exact hg_ne (funext h)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    set Q : ℝ := (1 / 2 : ℝ) * ∑ i : n, (K *ᵥ g) i ^ 2 + (lam / 2) * (g ⬝ᵥ (K *ᵥ g))
    have hQ_nonneg : 0 ≤ Q := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : n, (K *ᵥ g) i ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hq : 0 ≤ g ⬝ᵥ (K *ᵥ g) := by simpa using hK.dotProduct_mulVec_nonneg g
      exact add_nonneg h1 (mul_nonneg (div_nonneg hlam zero_le_two) hq)
    have hQ1_pos : 0 < 2 * (Q + 1) := by linarith
    set t : ℝ := (∑ i : n, g i ^ 2) / (2 * (Q + 1))
    have hstep : primalKrrObjective K y lam w ≤ primalKrrObjective K y lam (w + (-t) • g) :=
      hmin (Set.mem_univ _)
    rw [primalKrrObjective_add_perturbation hK.isHermitian] at hstep
    have hquad :
        (1 / 2 : ℝ) * ∑ i : n, (K *ᵥ ((-t) • g)) i ^ 2 +
            (lam / 2) * (((-t) • g) ⬝ᵥ (K *ᵥ ((-t) • g))) =
          t ^ 2 * Q := by
      have hsq : ∀ i : n, (K *ᵥ ((-t) • g)) i ^ 2 = t ^ 2 * (K *ᵥ g) i ^ 2 := fun i ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hdot : ((-t) • g) ⬝ᵥ (K *ᵥ ((-t) • g)) = t ^ 2 * (g ⬝ᵥ (K *ᵥ g)) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      simp_rw [hsq, ← Finset.mul_sum, hdot]
      dsimp [Q]
      ring
    have hcross : ((-t) • g) ⬝ᵥ g = -t * ∑ i : n, g i ^ 2 := by
      rw [smul_dotProduct, smul_eq_mul]
      simp [dotProduct, sq]
    rw [hquad, hcross] at hstep
    have hcalc :
        t ^ 2 * Q + -t * ∑ i : n, g i ^ 2 =
          -((∑ i : n, g i ^ 2) ^ 2 * (Q + 2)) / (2 * (Q + 1)) ^ 2 := by
      dsimp [t]
      field_simp [hQ1_pos.ne']
      ring
    have hneg : -((∑ i : n, g i ^ 2) ^ 2 * (Q + 2)) / (2 * (Q + 1)) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [sq_pos_of_pos hg_pos]
      · positivity
    linarith [hstep, hcalc, hneg]
  · change primalKrrObjective K y lam w ≤ primalKrrObjective K y lam w'
    have heq : w' = w + (w' - w) := (add_sub_cancel w w').symm
    conv_rhs => rw [heq]
    rw [primalKrrObjective_add_perturbation hK.isHermitian, hnorm, dotProduct_zero, add_zero]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : n, (K *ᵥ (w' - w)) i ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hq : 0 ≤ (w' - w) ⬝ᵥ (K *ᵥ (w' - w)) := by
      simpa using hK.dotProduct_mulVec_nonneg (w' - w)
    exact le_add_of_nonneg_right (add_nonneg h1 (mul_nonneg (div_nonneg hlam zero_le_two) hq))

/-- When `K` is strictly positive definite and `0 ≤ lam`, `w` globally minimizes
`primalKrrObjective K y lam` if and only if `(K + lam • 1) *ᵥ w = y`. -/
theorem isMinOn_primalKrrObjective_iff_linsys_of_posDef {K : Matrix n n ℝ} (hK : K.PosDef)
    (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : n → ℝ) :
    IsMinOn (primalKrrObjective K y lam) Set.univ w ↔ (K + lam • 1) *ᵥ w = y := by
  rw [isMinOn_primalKrrObjective_iff_normalEq hK.posSemidef y hlam w]
  constructor
  · intro h
    have h0 : K *ᵥ ((K + lam • 1) *ᵥ w - y) = K *ᵥ 0 := by simpa [Matrix.mulVec_zero] using h
    exact sub_eq_zero.mp (hK.mulVec_injective h0)
  · intro hw
    rw [hw, sub_self, Matrix.mulVec_zero]

end PrimalOptimality

/-- If `wStar` solves `(K + lam • 1) *ᵥ wStar = y` for the scalar Gram matrix
`K i j = k (x i) (x j)` with `0 < m` and `0 < lam`, then the kernel expansion
`∑ j, kerFun H (x j) (wStar j)` equals `RKHS.krrEstimator H x y (lam / m)`. -/
theorem primalKrrObjective_representer_krrEstimator {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : RKHS.IsScalarIdKernel H k) {m : ℕ} (hm : 0 < m) (x : Fin m → X) (y : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {wStar : Fin m → ℝ}
    (hw : (Matrix.of (fun i j ↦ k (x i) (x j)) + lam • 1) *ᵥ wStar = y) :
    ∑ j : Fin m, RKHS.kerFun H (x j) (wStar j) =
      RKHS.krrEstimator H x y (div_pos hlam (Nat.cast_pos.mpr hm)) := by
  refine RKHS.eq_krrEstimator_of_normal_eq H x y (div_pos hlam (Nat.cast_pos.mpr hm)) ?_
  let f : H := ∑ j : Fin m, RKHS.kerFun H (x j) (wStar j)
  have hf_eval (i : Fin m) : f (x i) = ∑ j : Fin m, k (x i) (x j) * wStar j := by
    simpa using sum_kerFun_apply_scalar hk x wStar (x i)
  have hrow (i : Fin m) : f (x i) + lam * wStar i = y i := by
    have hi := congrFun hw i
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, Matrix.one_mulVec,
      smul_eq_mul] at hi
    simpa [Matrix.mulVec, dotProduct, hf_eval i] using hi
  rw [RKHS.empiricalCovOp_apply, RKHS.empiricalRHS_def]
  change (m : ℝ)⁻¹ • ∑ i : Fin m, RKHS.kerFun H (x i) (f (x i)) +
      (lam / (m : ℝ)) • ∑ j : Fin m, RKHS.kerFun H (x j) (wStar j) =
    (m : ℝ)⁻¹ • ∑ i : Fin m, RKHS.kerFun H (x i) (y i)
  have hlam_smul :
      (lam / (m : ℝ)) • ∑ j : Fin m, RKHS.kerFun H (x j) (wStar j) =
        (m : ℝ)⁻¹ • ∑ i : Fin m, RKHS.kerFun H (x i) (lam * wStar i) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  rw [hlam_smul, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_add, hrow i]

section InducingKrr

variable {m : Type*} [Fintype m]

/-- Inducing-points (Nyström) finite-dimensional KRR objective:
`(1 / 2) * ∑ i, ((Knm *ᵥ w) i - y i) ^ 2 + (lam / 2) * (w ⬝ᵥ (Kmm *ᵥ w))`. -/
def inducingKrrObjective (Knm : Matrix n m ℝ) (Kmm : Matrix m m ℝ) (y : n → ℝ) (lam : ℝ)
    (w : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : n, ((Knm *ᵥ w) i - y i) ^ 2 + (lam / 2) * (w ⬝ᵥ (Kmm *ᵥ w))

/-- Unfolding formula for `PaperLib.Matrix.inducingKrrObjective`. -/
theorem inducingKrrObjective_def (Knm : Matrix n m ℝ) (Kmm : Matrix m m ℝ) (y : n → ℝ)
    (lam : ℝ) (w : m → ℝ) :
    inducingKrrObjective Knm Kmm y lam w =
      (1 / 2 : ℝ) * ∑ i : n, ((Knm *ᵥ w) i - y i) ^ 2 + (lam / 2) * (w ⬝ᵥ (Kmm *ᵥ w)) := by
  rfl

/-- Evaluation of `PaperLib.Matrix.inducingKrrObjective` at `w = 0`. -/
@[simp, grind =]
theorem inducingKrrObjective_zero (Knm : Matrix n m ℝ) (Kmm : Matrix m m ℝ) (y : n → ℝ)
    (lam : ℝ) :
    inducingKrrObjective Knm Kmm y lam 0 = (1 / 2 : ℝ) * ∑ i : n, y i ^ 2 := by
  simp [inducingKrrObjective_def]

/-- For a positive semidefinite inducing-point Gram matrix `Kmm` and `0 ≤ lam`,
`inducingKrrObjective Knm Kmm y lam w` is nonnegative. -/
theorem inducingKrrObjective_nonneg (Knm : Matrix n m ℝ) {Kmm : Matrix m m ℝ}
    (hKmm : Kmm.PosSemidef) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : m → ℝ) :
    0 ≤ inducingKrrObjective Knm Kmm y lam w := by
  rw [inducingKrrObjective_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : n, ((Knm *ᵥ w) i - y i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hq : 0 ≤ w ⬝ᵥ (Kmm *ᵥ w) := by simpa using hKmm.dotProduct_mulVec_nonneg w
  exact add_nonneg h1 (mul_nonneg (div_nonneg hlam zero_le_two) hq)

private lemma inducingKrrObjective_add_perturbation (Knm : Matrix n m ℝ) {Kmm : Matrix m m ℝ}
    (hKmm : Kmm.IsHermitian) (y : n → ℝ) (lam : ℝ) (w₀ δ : m → ℝ) :
    inducingKrrObjective Knm Kmm y lam (w₀ + δ) =
      inducingKrrObjective Knm Kmm y lam w₀ +
        (1 / 2 : ℝ) * (δ ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ δ)) +
        δ ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ w₀ - Knmᵀ *ᵥ y) := by
  have hKmmT : Kmmᵀ = Kmm := isHermitian_iff_isSymm.mp hKmm
  have hterm (i : n) :
      ((Knm *ᵥ (w₀ + δ)) i - y i) ^ 2 =
        ((Knm *ᵥ w₀) i - y i) ^ 2 + (Knm *ᵥ δ) i ^ 2 +
          2 * ((Knm *ᵥ δ) i * ((Knm *ᵥ w₀) i - y i)) := by
    rw [Matrix.mulVec_add, Pi.add_apply]
    ring
  have hquad1 : (∑ i : n, (Knm *ᵥ δ) i ^ 2) = δ ⬝ᵥ ((Knmᵀ * Knm) *ᵥ δ) := by
    have hdot : (∑ i : n, (Knm *ᵥ δ) i ^ 2) = (Knm *ᵥ δ) ⬝ᵥ (Knm *ᵥ δ) := by
      simp [dotProduct, sq]
    rw [hdot, dotProduct_mulVec_left Knm (Knm *ᵥ δ) δ, Matrix.mulVec_mulVec]
  have hquad_cross : w₀ ⬝ᵥ (Kmm *ᵥ δ) = δ ⬝ᵥ (Kmm *ᵥ w₀) := by
    rw [dotProduct_comm w₀ (Kmm *ᵥ δ), dotProduct_mulVec_left Kmm w₀ δ, hKmmT]
  have hquad2 :
      (w₀ + δ) ⬝ᵥ (Kmm *ᵥ (w₀ + δ)) =
        w₀ ⬝ᵥ (Kmm *ᵥ w₀) + δ ⬝ᵥ (Kmm *ᵥ δ) + 2 * (δ ⬝ᵥ (Kmm *ᵥ w₀)) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hquad_cross]
    ring
  have hquad_comb :
      (1 / 2 : ℝ) * (δ ⬝ᵥ ((Knmᵀ * Knm) *ᵥ δ)) + (lam / 2) * (δ ⬝ᵥ (Kmm *ᵥ δ)) =
        (1 / 2 : ℝ) * (δ ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ δ)) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hcross1 :
      (∑ i : n, (Knm *ᵥ δ) i * ((Knm *ᵥ w₀) i - y i)) =
        δ ⬝ᵥ ((Knmᵀ * Knm) *ᵥ w₀ - Knmᵀ *ᵥ y) := by
    have h1 :
        (∑ i : n, (Knm *ᵥ δ) i * ((Knm *ᵥ w₀) i - y i)) = (Knm *ᵥ δ) ⬝ᵥ (Knm *ᵥ w₀ - y) := by
      simp only [dotProduct, Pi.sub_apply]
    rw [h1, dotProduct_mulVec_left Knm (Knm *ᵥ w₀ - y) δ, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
  have hcross2 :
      lam * (δ ⬝ᵥ (Kmm *ᵥ w₀)) = δ ⬝ᵥ ((lam • Kmm) *ᵥ w₀) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcross_comb :
      δ ⬝ᵥ ((Knmᵀ * Knm) *ᵥ w₀ - Knmᵀ *ᵥ y) + δ ⬝ᵥ ((lam • Kmm) *ᵥ w₀) =
        δ ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ w₀ - Knmᵀ *ᵥ y) := by
    rw [← dotProduct_add]
    congr 1
    rw [Matrix.add_mulVec]
    abel
  simp_rw [inducingKrrObjective_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hquad1, hquad2]
  have hsum_cross :
      (1 / 2 : ℝ) * ∑ i : n, 2 * ((Knm *ᵥ δ) i * ((Knm *ᵥ w₀) i - y i)) =
        δ ⬝ᵥ ((Knmᵀ * Knm) *ᵥ w₀ - Knmᵀ *ᵥ y) := by
    rw [← Finset.mul_sum, ← mul_assoc]
    norm_num [hcross1]
  have hmul_cross :
      (lam / 2) * (2 * (δ ⬝ᵥ (Kmm *ᵥ w₀))) = δ ⬝ᵥ ((lam • Kmm) *ᵥ w₀) := by
    rw [← hcross2]
    ring
  linarith [hquad_comb, hsum_cross, hmul_cross, hcross_comb]

/-- Exact quadratic excess identity for `PaperLib.Matrix.inducingKrrObjective` around any solution
`wStar` of the normal equations `(Knmᵀ * Knm + lam • Kmm) *ᵥ wStar = Knmᵀ *ᵥ y` when `Kmm` is
Hermitian. -/
theorem inducingKrrObjective_eq_add_of_normalEq (Knm : Matrix n m ℝ) {Kmm : Matrix m m ℝ}
    (hKmm : Kmm.IsHermitian) (y : n → ℝ) (lam : ℝ) {wStar : m → ℝ}
    (hw : (Knmᵀ * Knm + lam • Kmm) *ᵥ wStar = Knmᵀ *ᵥ y) (w : m → ℝ) :
    inducingKrrObjective Knm Kmm y lam w =
      inducingKrrObjective Knm Kmm y lam wStar +
        (1 / 2 : ℝ) * ((w - wStar) ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ (w - wStar))) := by
  have heq : w = wStar + (w - wStar) := (add_sub_cancel wStar w).symm
  conv_lhs => rw [heq]
  rw [inducingKrrObjective_add_perturbation Knm hKmm, hw, sub_self, dotProduct_zero, add_zero]

/-- Normal-equation characterization of global minimizers of `inducingKrrObjective` when `Kmm` is
positive semidefinite and `0 ≤ lam`: `w` minimizes `inducingKrrObjective Knm Kmm y lam` on
`Set.univ` if and only if `(Knmᵀ * Knm + lam • Kmm) *ᵥ w = Knmᵀ *ᵥ y`. -/
theorem isMinOn_inducingKrrObjective_iff_normalEq (Knm : Matrix n m ℝ) {Kmm : Matrix m m ℝ}
    (hKmm : Kmm.PosSemidef) (y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (w : m → ℝ) :
    IsMinOn (inducingKrrObjective Knm Kmm y lam) Set.univ w ↔
      (Knmᵀ * Knm + lam • Kmm) *ᵥ w = Knmᵀ *ᵥ y := by
  have hA_psd : (Knmᵀ * Knm + lam • Kmm).PosSemidef := by
    have h1 : (Knmᵀ * Knm).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self Knm
    exact h1.add (hKmm.smul hlam)
  refine ⟨fun hmin ↦ ?_, fun hnorm w' _ ↦ ?_⟩
  · set g : m → ℝ := (Knmᵀ * Knm + lam • Kmm) *ᵥ w - Knmᵀ *ᵥ y
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hg_pos : 0 < ∑ j : m, g j ^ 2 := by
      refine Finset.sum_pos' (fun j _ ↦ sq_nonneg (g j)) ?_
      have hex : ∃ j : m, g j ≠ 0 := by
        by_contra h
        push Not at h
        exact hg_ne (funext h)
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    set Q : ℝ := (1 / 2 : ℝ) * (g ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ g))
    have hQ_nonneg : 0 ≤ Q := by
      have hq : 0 ≤ g ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ g) := by
        simpa using hA_psd.dotProduct_mulVec_nonneg g
      exact mul_nonneg (by norm_num) hq
    have hQ1_pos : 0 < 2 * (Q + 1) := by linarith
    set t : ℝ := (∑ j : m, g j ^ 2) / (2 * (Q + 1))
    have hstep :
        inducingKrrObjective Knm Kmm y lam w ≤
          inducingKrrObjective Knm Kmm y lam (w + (-t) • g) :=
      hmin (Set.mem_univ _)
    rw [inducingKrrObjective_add_perturbation Knm hKmm.isHermitian] at hstep
    have hquad :
        (1 / 2 : ℝ) * (((-t) • g) ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ ((-t) • g))) =
          t ^ 2 * Q := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp [Q]
      ring
    have hcross : ((-t) • g) ⬝ᵥ g = -t * ∑ j : m, g j ^ 2 := by
      rw [smul_dotProduct, smul_eq_mul]
      simp [dotProduct, sq]
    rw [hquad, hcross] at hstep
    have hcalc :
        t ^ 2 * Q + -t * ∑ j : m, g j ^ 2 =
          -((∑ j : m, g j ^ 2) ^ 2 * (Q + 2)) / (2 * (Q + 1)) ^ 2 := by
      dsimp [t]
      field_simp [hQ1_pos.ne']
      ring
    have hneg : -((∑ j : m, g j ^ 2) ^ 2 * (Q + 2)) / (2 * (Q + 1)) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [sq_pos_of_pos hg_pos]
      · positivity
    linarith [hstep, hcalc, hneg]
  · change inducingKrrObjective Knm Kmm y lam w ≤ inducingKrrObjective Knm Kmm y lam w'
    rw [inducingKrrObjective_eq_add_of_normalEq Knm hKmm.isHermitian y lam hnorm w']
    have hq : 0 ≤ (w' - w) ⬝ᵥ ((Knmᵀ * Knm + lam • Kmm) *ᵥ (w' - w)) := by
      simpa using hA_psd.dotProduct_mulVec_nonneg (w' - w)
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hq)

end InducingKrr

end PrimalKrr

/-! ### Concrete two-point non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: for the strictly positive definite kernel matrix
`K = Matrix.of fun i j ↦ if i = j then 2 else 1`, target `y = ![1, 0]`, and `lam = 1`, the linear
system solution `wStar = (K + 1)⁻¹ *ᵥ y = ![3 / 8, -1 / 8]` is the unique global minimizer of
`primalKrrObjective K y 1`, strictly improves on `0`, and matches `PaperLib.RKHS.halfKrrObjective`
and `RKHS.krrEstimator` on the canonical Kolmogorov RKHS `RKHS.OfKernel`. -/
private theorem primalKrr_posDef_finTwo_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let y : Fin 2 → ℝ := ![1, 0]
    let wStar : Fin 2 → ℝ := (K + (1 : ℝ) • 1)⁻¹ *ᵥ y
    K.PosDef ∧
      wStar = ![3 / 8, -1 / 8] ∧
      (∀ w : Fin 2 → ℝ, IsMinOn (primalKrrObjective K y 1) Set.univ w ↔ w = wStar) ∧
      primalKrrObjective K y 1 wStar < primalKrrObjective K y 1 0 ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (_ : RKHS ℝ H (Fin 2) ℝ),
        RKHS.IsScalarIdKernel H (fun i j ↦ K i j) ∧
          (∀ w : Fin 2 → ℝ,
            PaperLib.RKHS.halfKrrObjective H id y 1 (∑ j : Fin 2, RKHS.kerFun H j (w j)) =
              primalKrrObjective K y 1 w) ∧
          ∑ j : Fin 2, RKHS.kerFun H j (wStar j) =
            RKHS.krrEstimator H id y (by norm_num : (0 : ℝ) < 1 / 2) := by
  intro K y wStar
  have hK_sym : K.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hK_pd : K.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hK_sym fun v hv ↦ ?_
    have hv_nz : v 0 ^ 2 + v 1 ^ 2 > 0 := by
      have hex : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        fin_cases i <;> simp [h]
      rcases hex with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
    have hquad : star v ⬝ᵥ (K *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    linarith [sq_nonneg (v 0 + v 1)]
  have hA_pd : (K + (1 : ℝ) • 1).PosDef := by
    simpa [one_smul] using hK_pd.add Matrix.PosDef.one
  have hA_unit : IsUnit (K + (1 : ℝ) • 1) := hA_pd.isUnit
  have hsol_cand : (K + (1 : ℝ) • 1) *ᵥ ![3 / 8, -1 / 8] = y := by
    ext i
    fin_cases i <;> simp [K, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hw_eq : wStar = ![3 / 8, -1 / 8] := by
    dsimp [wStar]
    apply Matrix.mulVec_injective_of_isUnit hA_unit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne'),
      Matrix.one_mulVec, hsol_cand]
  have hsol : (K + (1 : ℝ) • 1) *ᵥ wStar = y := by
    rw [hw_eq, hsol_cand]
  have huniq : ∀ w : Fin 2 → ℝ, IsMinOn (primalKrrObjective K y 1) Set.univ w ↔ w = wStar := by
    intro w
    rw [isMinOn_primalKrrObjective_iff_linsys_of_posDef hK_pd y zero_le_one w]
    refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, hsol]⟩
    exact Matrix.mulVec_injective_of_isUnit hA_unit (hw.trans hsol.symm)
  have hlt : primalKrrObjective K y 1 wStar < primalKrrObjective K y 1 0 := by
    rw [primalKrrObjective_zero, primalKrrObjective_def, hw_eq]
    simp [K, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  let k : Fin 2 → Fin 2 → ℝ := fun i j ↦ K i j
  let KOp : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) := TauCeti.positiveDefiniteKernelOperator k
  have hk_psd : Matrix.PosSemidef k := hK_pd.posSemidef
  have hKOp : KOp.PosSemidef := TauCeti.posSemidef_positiveDefiniteKernelOperator hk_psd
  let : Fact KOp.PosSemidef := ⟨hKOp⟩
  let H := RKHS.OfKernel KOp
  have hk : RKHS.IsScalarIdKernel H k := by
    rw [RKHS.isScalarIdKernel_iff]
    intro i j
    rw [RKHS.OfKernel.kernel_ofKernel]
    ext
    dsimp [KOp]
    rw [TauCeti.positiveDefiniteKernelOperator_apply, mul_one, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  have hK_of : Matrix.of (fun i j ↦ k i j) = K := by
    ext i j
    rfl
  refine ⟨hK_pd, hw_eq, huniq, hlt, H, inferInstance, inferInstance, inferInstance, inferInstance,
    hk, fun w ↦ ?_, ?_⟩
  · have h_eq := halfKrrObjective_sum_kerFun_eq_primalKrrObjective hk id y w 1
    change PaperLib.RKHS.halfKrrObjective H id y 1 (∑ j : Fin 2, RKHS.kerFun H j (w j)) =
      primalKrrObjective (Matrix.of fun i j ↦ k i j) y 1 w at h_eq
    rwa [hK_of] at h_eq
  · have hsol' : (Matrix.of (fun i j ↦ k (id i) (id j)) + (1 : ℝ) • 1) *ᵥ wStar = y := by
      change (Matrix.of (fun i j ↦ k i j) + (1 : ℝ) • 1) *ᵥ wStar = y
      rwa [hK_of]
    exact primalKrrObjective_representer_krrEstimator hk (by decide : 0 < 2) id y zero_lt_one hsol'

/-- Sharpness witness on `Fin 2`: for the singular positive semidefinite matrix
`K = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0`, target `y = ![1, 1]`, and `lam = 1`,
both `wStar = (K + 1)⁻¹ *ᵥ y` and `w' = wStar + ![0, 1]` minimize `primalKrrObjective K y 1`,
while `(K + 1) *ᵥ w' ≠ y`. Thus `(K + lam • 1) *ᵥ w = y` is strictly stronger than global
optimality when `K` is merely positive semidefinite rather than positive definite. -/
private theorem primalKrr_posSemidef_sharpness_finTwo_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let y : Fin 2 → ℝ := ![1, 1]
    let wStar : Fin 2 → ℝ := (K + (1 : ℝ) • 1)⁻¹ *ᵥ y
    let w' : Fin 2 → ℝ := wStar + ![0, 1]
    K.PosSemidef ∧
      ¬ K.PosDef ∧
      (K + (1 : ℝ) • 1) *ᵥ wStar = y ∧
      IsMinOn (primalKrrObjective K y 1) Set.univ wStar ∧
      IsMinOn (primalKrrObjective K y 1) Set.univ w' ∧
      w' ≠ wStar ∧
      (K + (1 : ℝ) • 1) *ᵥ w' ≠ y := by
  intro K y wStar w'
  have hK_eq : K = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.diagonal]
  have hK_psd : K.PosSemidef := by
    rw [hK_eq]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hK_not_pd : ¬ K.PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (by
      intro h0
      have h1 := congrFun h0 1
      simp at h1)
    simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpos
  have hA_pd : (K + (1 : ℝ) • 1).PosDef := by
    simpa [one_smul] using Matrix.PosDef.posSemidef_add hK_psd Matrix.PosDef.one
  have hA_unit : IsUnit (K + (1 : ℝ) • 1) := hA_pd.isUnit
  have hsol : (K + (1 : ℝ) • 1) *ᵥ wStar = y := by
    dsimp [wStar]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne'),
      Matrix.one_mulVec]
  have hmin_star : IsMinOn (primalKrrObjective K y 1) Set.univ wStar :=
    isMinOn_primalKrrObjective_of_linsys hK_psd zero_le_one hsol
  have hKw' : K *ᵥ ((K + (1 : ℝ) • 1) *ᵥ w' - y) = 0 := by
    have hsub : (K + (1 : ℝ) • 1) *ᵥ w' - y = (K + (1 : ℝ) • 1) *ᵥ ![0, 1] := by
      dsimp [w']
      rw [Matrix.mulVec_add, hsol]
      abel
    have hA01 : (K + (1 : ℝ) • 1) *ᵥ ![0, 1] = ![0, 1] := by
      ext i
      fin_cases i <;> simp [K, Matrix.mulVec, dotProduct]
    rw [hsub, hA01]
    ext i
    fin_cases i <;> simp [K, Matrix.mulVec, dotProduct]
  have hmin_w' : IsMinOn (primalKrrObjective K y 1) Set.univ w' :=
    (isMinOn_primalKrrObjective_iff_normalEq hK_psd y zero_le_one w').mpr hKw'
  have hne : w' ≠ wStar := by
    intro heq
    have h01 : (![0, 1] : Fin 2 → ℝ) = 0 := by
      have hsub : w' - wStar = ![0, 1] := by
        dsimp [w']
        abel
      rw [heq, sub_self] at hsub
      exact hsub.symm
    have h1 := congrFun h01 1
    simp at h1
  have hnot_linsys : (K + (1 : ℝ) • 1) *ᵥ w' ≠ y := by
    intro hlin
    have heq := Matrix.mulVec_injective_of_isUnit hA_unit (hlin.trans hsol.symm)
    exact hne heq
  exact ⟨hK_psd, hK_not_pd, hsol, hmin_star, hmin_w', hne, hnot_linsys⟩

end Witnesses

end PaperLib.Matrix
