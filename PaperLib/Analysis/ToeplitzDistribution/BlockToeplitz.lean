/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ToeplitzDistribution.AsymptoticEquiv
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Multilevel Block-Toeplitz Matrices, Operator-Norm Bounds, and Bloch Vectors

This module develops $d$-level block-Toeplitz matrices associated with a continuous $N \times N$
matrix-valued symbol $\Phi : \mathbb{T}^d \to M_N(\mathbb{C})$ on finite lattice subsets
$I \subset \mathbb{Z}^d$, their Parseval operator-norm bound, uniform approximation by matrix
Fourier monomial symbols on $\mathbb{T}^d$, and normalized Bloch wave packets. Følner families on
$\mathbb{Z}^d$, asymptotic Bloch action, and the multivariate Szegő / Tilli–Tyrtyshnikov
eigenvalue distribution theorem live in
`PaperLib.Analysis.ToeplitzDistribution.BlockSzego`.

## Main declarations

* `Matrix.blockToeplitzMatrix`: the finite $d$-level block-Toeplitz matrix $T_I(\Phi)$ indexed by
  `I × Fin N` with `((m, i), (n, j))` entry `mFourierCoeff (fun α ↦ Φ α i j) (m - n)`.
* `Matrix.trace_blockToeplitzMatrix`: exact trace identity
  `(blockToeplitzMatrix Φ I).trace = I.card * ∫ α, (Φ α).trace`.
* `Matrix.isHermitian_blockToeplitzMatrix`: $T_I(\Phi)$ is Hermitian whenever $\Phi(\alpha)$ is
  Hermitian for all $\alpha \in \mathbb{T}^d$.
* `Matrix.l2_opNorm_blockToeplitzMatrix_le`: uniform Euclidean operator-norm bound
  `‖T_I(Φ)‖_op ≤ K` whenever `‖Φ α‖_op ≤ K` for all $\alpha \in \mathbb{T}^d$, proved via
  Parseval's identity on `UnitAddTorus (Fin d)`.
* `Matrix.fourierMonomialSymbol`,
  `Matrix.exists_mem_span_fourierMonomialSymbol_norm_sub_le`: matrix Fourier monomial symbols
  `α ↦ mFourier h α • A`, exact single-shift Toeplitz entries, and uniform operator-norm density
  of matrix trigonometric polynomials on `UnitAddTorus (Fin d)`.
* `Matrix.blochVector`, `Matrix.norm_blochVector`, `Matrix.inner_blochVector`: normalized Bloch
  vectors on `I × Fin N` and their isometric Euclidean norm and inner-product identities.
-/

public section

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
  Pointwise Topology

namespace Matrix

/-! ### 1. Multilevel Block-Toeplitz Matrices and Operator-Norm Bound -/

section BlockToeplitzDef

variable {d N : ℕ}

/-- The $d$-level block-Toeplitz matrix `T_I(Φ)` indexed by `I × Fin N` associated with a
continuous matrix symbol `Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)` on a finite
lattice subset `I : Finset (Fin d → ℤ)`. Its `((m, i), (n, j))` entry is the `(m - n)`-th
Fourier coefficient of `α ↦ Φ α i j`. -/
def blockToeplitzMatrix (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    (I : Finset (Fin d → ℤ)) : Matrix (I × Fin N) (I × Fin N) ℂ :=
  Matrix.of fun p q ↦
    mFourierCoeff (fun α ↦ Φ α p.2 q.2) (p.1.1 - q.1.1)

/-- Definitional unfolding of `Matrix.blockToeplitzMatrix`. -/
theorem blockToeplitzMatrix_def (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    (I : Finset (Fin d → ℤ)) :
    blockToeplitzMatrix Φ I =
      Matrix.of fun p q ↦ mFourierCoeff (fun α ↦ Φ α p.2 q.2) (p.1.1 - q.1.1) := by
  rfl

@[simp]
theorem blockToeplitzMatrix_apply (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    (I : Finset (Fin d → ℤ)) (p q : I × Fin N) :
    blockToeplitzMatrix Φ I p q =
      mFourierCoeff (fun α ↦ Φ α p.2 q.2) (p.1.1 - q.1.1) := by
  rfl

private lemma volume_haarAddCircle_pi_eq :
    Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    symm
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  change Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
  rw [h1]

private lemma mFourierCoeff_eq_integral_mul (f : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    mFourierCoeff f k = ∫ α : UnitAddTorus (Fin d), mFourier (-k) α * f α := by
  simp only [mFourierCoeff, smul_eq_mul]
  change (∫ t, mFourier (-k) t * f t
      ∂Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
    ∫ α : UnitAddTorus (Fin d), mFourier (-k) α * f α
  rw [volume_haarAddCircle_pi_eq]

private lemma mFourier_neg_sub_eq (m n : Fin d → ℤ) (α : UnitAddTorus (Fin d)) :
    mFourier (-(m - n)) α = conj (mFourier m α) * mFourier n α := by
  rw [neg_sub, sub_eq_add_neg, mFourier_add, mFourier_neg, mul_comm]

private lemma norm_mFourier_apply (k : Fin d → ℤ) (α : UnitAddTorus (Fin d)) :
    ‖mFourier k α‖ = 1 := by
  have hmul : conj (mFourier k α) * mFourier k α = 1 := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero, ContinuousMap.one_apply]
  have hsq : ‖mFourier k α‖ ^ 2 = 1 := by
    have hre := congr_arg Complex.re hmul
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K] at hre
    norm_cast at hre
  nlinarith [norm_nonneg (mFourier k α)]

private lemma integral_mFourier_eq (k : Fin d → ℤ) :
    (∫ α : UnitAddTorus (Fin d), mFourier k α) = if k = 0 then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d)) 0 k
  simp only [mFourierLp, ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply,
    map_one, mul_one] at horth
  change (∫ x, mFourier k x
      ∂Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
    if 0 = k then 1 else 0 at horth
  rw [volume_haarAddCircle_pi_eq] at horth
  rw [horth]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

private lemma continuous_finset_sum_aux {X κ E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset κ) {f : κ → X → E} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_torus {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset κ) (f : κ → UnitAddTorus (Fin d) → E) (hf : ∀ a ∈ s, Continuous (f a)) :
    (∫ α : UnitAddTorus (Fin d), ∑ a ∈ s, f a α) =
      ∑ a ∈ s, ∫ α : UnitAddTorus (Fin d), f a α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hcont_s : Continuous fun α ↦ ∑ b ∈ s, f b α :=
      continuous_finset_sum_aux s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [integral_add
      ((hf a (Finset.mem_insert_self a s)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hcont_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

@[simp]
theorem blockToeplitzMatrix_zero (I : Finset (Fin d → ℤ)) :
    blockToeplitzMatrix (0 : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) I = 0 := by
  ext p q
  simp [blockToeplitzMatrix_apply, mFourierCoeff_eq_integral_mul]

@[simp]
theorem blockToeplitzMatrix_add
    (Φ Ψ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) (I : Finset (Fin d → ℤ)) :
    blockToeplitzMatrix (Φ + Ψ) I = blockToeplitzMatrix Φ I + blockToeplitzMatrix Ψ I := by
  ext p q
  simp only [blockToeplitzMatrix_apply, mFourierCoeff_eq_integral_mul,
    ContinuousMap.add_apply, Matrix.add_apply, mul_add]
  have hΦ : Integrable (fun α ↦ mFourier (-(p.1.1 - q.1.1)) α * Φ α p.2 q.2) :=
    ((mFourier (-(p.1.1 - q.1.1))).continuous.mul
      ((ContinuousMap.continuous Φ).matrix_elem p.2 q.2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΨ : Integrable (fun α ↦ mFourier (-(p.1.1 - q.1.1)) α * Ψ α p.2 q.2) :=
    ((mFourier (-(p.1.1 - q.1.1))).continuous.mul
      ((ContinuousMap.continuous Ψ).matrix_elem p.2 q.2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_add hΦ hΨ

@[simp]
theorem blockToeplitzMatrix_smul (c : ℂ)
    (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) (I : Finset (Fin d → ℤ)) :
    blockToeplitzMatrix (c • Φ) I = c • blockToeplitzMatrix Φ I := by
  ext p q
  simp only [blockToeplitzMatrix_apply, smul_eq_mul, mFourierCoeff_eq_integral_mul,
    ContinuousMap.smul_apply, Matrix.smul_apply]
  have hmul : (fun α ↦ mFourier (-(p.1.1 - q.1.1)) α * (c * Φ α p.2 q.2)) =
      (fun α ↦ c * (mFourier (-(p.1.1 - q.1.1)) α * Φ α p.2 q.2)) := by
    ext α; ring
  rw [hmul, integral_const_mul]

@[simp]
theorem blockToeplitzMatrix_one (I : Finset (Fin d → ℤ)) :
    blockToeplitzMatrix (1 : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) I = 1 := by
  ext ⟨m, i⟩ ⟨n, j⟩
  rw [blockToeplitzMatrix_apply, mFourierCoeff_eq_integral_mul]
  simp only [ContinuousMap.one_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, and_true, integral_mFourier_eq, neg_eq_zero, sub_eq_zero]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hval : m.1 ≠ n.1 := fun h ↦ hmn (Subtype.ext h)
      simp [hmn, hval]
  · simp [hij]

/-- The trace of `blockToeplitzMatrix Φ I` equals `I.card` times the torus average of
`(Φ α).trace`. -/
theorem trace_blockToeplitzMatrix
    (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) (I : Finset (Fin d → ℤ)) :
    (blockToeplitzMatrix Φ I).trace =
      (I.card : ℂ) * ∫ α : UnitAddTorus (Fin d), (Φ α).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hdiag (m : I) : (∑ i : Fin N, diag (blockToeplitzMatrix Φ I) (m, i)) =
      ∫ α : UnitAddTorus (Fin d), (Φ α).trace := by
    simp only [diag_apply, blockToeplitzMatrix_apply, sub_self, mFourierCoeff_eq_integral_mul,
      neg_zero, mFourier_zero, ContinuousMap.one_apply, one_mul, Matrix.trace]
    symm
    exact integral_finset_sum_torus Finset.univ (fun i α ↦ Φ α i i)
      fun i _ ↦ (ContinuousMap.continuous Φ).matrix_elem i i
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- The block-Toeplitz operator of a continuous Hermitian-valued symbol is Hermitian. -/
theorem isHermitian_blockToeplitzMatrix
    {Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
    (hΦ : ∀ α, (Φ α).IsHermitian) (I : Finset (Fin d → ℤ)) :
    (blockToeplitzMatrix Φ I).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, blockToeplitzMatrix_apply, blockToeplitzMatrix_apply]
  simp only [mFourierCoeff_eq_integral_mul, RCLike.star_def]
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only
  have hneg : conj (mFourier (-(q.1.1 - p.1.1)) α) = mFourier (-(p.1.1 - q.1.1)) α := by
    rw [← mFourier_neg, neg_neg, neg_sub]
  have hherm : conj (Φ α q.2 p.2) = Φ α p.2 q.2 := by
    have h := congr_fun (congr_fun (hΦ α) p.2) q.2
    simpa [conjTranspose_apply, RCLike.star_def] using h
  rw [map_mul, hneg, hherm]

private lemma blockToeplitzMatrix_inner_eq
    (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ))
    (I : Finset (Fin d → ℤ)) (u v : EuclideanSpace ℂ (I × Fin N)) :
    ⟪u, (blockToeplitzMatrix Φ I).toEuclideanLin v⟫_ℂ =
      ∫ α : UnitAddTorus (Fin d),
        ⟪(EuclideanSpace.equiv (Fin N) ℂ).symm
            (fun i ↦ ∑ m : I, mFourier m.1 α * u.ofLp (m, i)),
          (Φ α).toEuclideanLin ((EuclideanSpace.equiv (Fin N) ℂ).symm
            (fun j ↦ ∑ n : I, mFourier n.1 α * v.ofLp (n, j)))⟫_ℂ := by
  let U : UnitAddTorus (Fin d) → EuclideanSpace ℂ (Fin N) := fun α ↦
    (EuclideanSpace.equiv (Fin N) ℂ).symm (fun i ↦ ∑ m : I, mFourier m.1 α * u.ofLp (m, i))
  let V : UnitAddTorus (Fin d) → EuclideanSpace ℂ (Fin N) := fun α ↦
    (EuclideanSpace.equiv (Fin N) ℂ).symm (fun j ↦ ∑ n : I, mFourier n.1 α * v.ofLp (n, j))
  have hU_apply (α : UnitAddTorus (Fin d)) (i : Fin N) :
      (U α).ofLp i = ∑ m : I, mFourier m.1 α * u.ofLp (m, i) := rfl
  have hV_apply (α : UnitAddTorus (Fin d)) (j : Fin N) :
      (V α).ofLp j = ∑ n : I, mFourier n.1 α * v.ofLp (n, j) := rfl
  change ⟪u, (blockToeplitzMatrix Φ I).toEuclideanLin v⟫_ℂ =
    ∫ α : UnitAddTorus (Fin d), ⟪U α, (Φ α).toEuclideanLin (V α)⟫_ℂ
  have hpt : ∀ α : UnitAddTorus (Fin d),
      ⟪U α, (Φ α).toEuclideanLin (V α)⟫_ℂ =
      ∑ p : I × Fin N, ∑ q : I × Fin N,
        conj (u.ofLp p) * (mFourier (-(p.1.1 - q.1.1)) α * Φ α p.2 q.2) * v.ofLp q := by
    intro α
    let M : Matrix (Fin N) (Fin N) ℂ := Φ α
    change ⟪U α, M.toEuclideanLin (V α)⟫_ℂ =
      ∑ p : I × Fin N, ∑ q : I × Fin N,
        conj (u.ofLp p) * (mFourier (-(p.1.1 - q.1.1)) α * M p.2 q.2) * v.ofLp q
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct,
      hU_apply, hV_apply]
    have hmul : ∀ (i : Fin N),
        (∑ j : Fin N, M i j * ∑ n : I, mFourier n.1 α * v.ofLp (n, j)) *
          (∑ m : I, conj (mFourier m.1 α * u.ofLp (m, i))) =
        ∑ m : I, ∑ j : Fin N, ∑ n : I,
          conj (u.ofLp (m, i)) * (mFourier (-(m.1 - n.1)) α * M i j) * v.ofLp (n, j) := by
      intro i
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, mFourier_neg_sub_eq]
      ring
    simp_rw [map_sum, hmul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  simp_rw [hpt]
  have hcont (p q : I × Fin N) : Continuous fun α : UnitAddTorus (Fin d) ↦
      conj (u.ofLp p) * (mFourier (-(p.1.1 - q.1.1)) α * Φ α p.2 q.2) * v.ofLp q := by
    fun_prop
  rw [integral_finset_sum_torus Finset.univ _ fun p _ ↦
    continuous_finset_sum_aux Finset.univ fun q _ ↦ hcont p q]
  simp_rw [integral_finset_sum_torus Finset.univ _ fun q _ ↦ hcont _ q]
  have hlhs : ⟪u, (blockToeplitzMatrix Φ I).toEuclideanLin v⟫_ℂ =
      ∑ p : I × Fin N, ∑ q : I × Fin N,
        conj (u.ofLp p) * (blockToeplitzMatrix Φ I p q * v.ofLp q) := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (blockToeplitzMatrix Φ I p q * v.ofLp q) * conj (u.ofLp p) =
      conj (u.ofLp p) * (blockToeplitzMatrix Φ I p q * v.ofLp q)
    ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : (fun α : UnitAddTorus (Fin d) ↦
      conj (u.ofLp p) * (mFourier (-(p.1.1 - q.1.1)) α * Φ α p.2 q.2) * v.ofLp q) =
      fun α ↦ (conj (u.ofLp p) * v.ofLp q) *
        (mFourier (-(p.1.1 - q.1.1)) α * Φ α p.2 q.2) := by
    ext α; ring
  rw [h1, integral_const_mul, blockToeplitzMatrix_apply, mFourierCoeff_eq_integral_mul]
  ring

private lemma integral_norm_sq_trigPoly_eq {I : Finset (Fin d → ℤ)} (c : I → ℂ) :
    ∫ α : UnitAddTorus (Fin d), ‖∑ m : I, mFourier m.1 α * c m‖ ^ 2 = ∑ m : I, ‖c m‖ ^ 2 := by
  have hpt : ∀ α : UnitAddTorus (Fin d),
      ((‖∑ m : I, mFourier m.1 α * c m‖ ^ 2 : ℝ) : ℂ) =
        ∑ m : I, ∑ n : I, conj (c m) * c n * mFourier (-(m.1 - n.1)) α := by
    intro α
    have hnorm : ((‖∑ m : I, mFourier m.1 α * c m‖ ^ 2 : ℝ) : ℂ) =
        conj (∑ m : I, mFourier m.1 α * c m) * (∑ n : I, mFourier n.1 α * c n) := by
      rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hnorm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, mFourier_neg_sub_eq]
    ring
  apply Complex.ofReal_inj.mp
  have hlhs : (((∫ α : UnitAddTorus (Fin d),
      ‖∑ m : I, mFourier m.1 α * c m‖ ^ 2) : ℝ) : ℂ) =
      ∫ α : UnitAddTorus (Fin d), ((‖∑ m : I, mFourier m.1 α * c m‖ ^ 2 : ℝ) : ℂ) :=
    (integral_ofReal (f := fun α : UnitAddTorus (Fin d) ↦
      ‖∑ m : I, mFourier m.1 α * c m‖ ^ 2)).symm
  rw [hlhs]
  simp_rw [hpt]
  rw [integral_finset_sum_torus Finset.univ _ fun m _ ↦
    continuous_finset_sum_aux Finset.univ fun n _ ↦ by fun_prop]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finset_sum_torus Finset.univ _ fun n _ ↦ by fun_prop]
  simp_rw [integral_const_mul, integral_mFourier_eq, neg_eq_zero, sub_eq_zero]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte, mul_one, ← RCLike.inner_apply', inner_self_eq_norm_sq_to_K]
    rfl
  · intro n _ hnm
    have hval : m.1 ≠ n.1 := fun h ↦ hnm (Subtype.ext h).symm
    simp [hval]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma integral_norm_sq_torusVec_eq (I : Finset (Fin d → ℤ))
    (u : EuclideanSpace ℂ (I × Fin N)) :
    (∫ α : UnitAddTorus (Fin d),
      ‖(EuclideanSpace.equiv (Fin N) ℂ).symm
          (fun i ↦ ∑ m : I, mFourier m.1 α * u.ofLp (m, i))‖ ^ 2) = ‖u‖ ^ 2 := by
  have hsq : ∀ α : UnitAddTorus (Fin d),
      ‖(EuclideanSpace.equiv (Fin N) ℂ).symm
          (fun i ↦ ∑ m : I, mFourier m.1 α * u.ofLp (m, i))‖ ^ 2 =
        ∑ i : Fin N, ‖∑ m : I, mFourier m.1 α * u.ofLp (m, i)‖ ^ 2 := by
    intro α
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  simp_rw [hsq]
  rw [integral_finset_sum_torus Finset.univ
    (fun i α ↦ ‖∑ m : I, mFourier m.1 α * u.ofLp (m, i)‖ ^ 2) fun i _ ↦
    ((continuous_finset_sum_aux Finset.univ fun m _ ↦
      (mFourier m.1).continuous.mul continuous_const).norm).pow 2]
  simp_rw [integral_norm_sq_trigPoly_eq]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]

/-- Uniform Euclidean operator-norm bound: if `0 ≤ K` and `‖Φ α‖ ≤ K` for all `α ∈ 𝕋^d`, then
`‖blockToeplitzMatrix Φ I‖ ≤ K` for every finite lattice subset `I ⊂ ℤ^d`. -/
theorem l2_opNorm_blockToeplitzMatrix_le
    {Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)}
    (I : Finset (Fin d → ℤ)) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ α, ‖Φ α‖ ≤ K) :
    ‖blockToeplitzMatrix Φ I‖ ≤ K := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := I × Fin N) (𝕜 := ℂ)]
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  let u : EuclideanSpace ℂ (I × Fin N) := (blockToeplitzMatrix Φ I).toEuclideanLin v
  change ‖u‖ ≤ K * ‖v‖
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; positivity
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
  by_cases hv0 : ‖v‖ = 0
  · have hv : v = 0 := norm_eq_zero.mp hv0
    have : u = 0 := by simp [u, hv]
    simp [this] at hu_pos
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  let U : UnitAddTorus (Fin d) → EuclideanSpace ℂ (Fin N) := fun α ↦
    (EuclideanSpace.equiv (Fin N) ℂ).symm (fun i ↦ ∑ m : I, mFourier m.1 α * u.ofLp (m, i))
  let V : UnitAddTorus (Fin d) → EuclideanSpace ℂ (Fin N) := fun α ↦
    (EuclideanSpace.equiv (Fin N) ℂ).symm (fun j ↦ ∑ n : I, mFourier n.1 α * v.ofLp (n, j))
  have hU_cont : Continuous U :=
    (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_finset_sum_aux Finset.univ fun (m : I) _ ↦
        (mFourier m.1).continuous.mul continuous_const)
  have hV_cont : Continuous V :=
    (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.comp
      (continuous_pi fun j ↦ continuous_finset_sum_aux Finset.univ fun (n : I) _ ↦
        (mFourier n.1).continuous.mul continuous_const)
  have hintUV : Integrable (fun α ↦ ‖U α‖ * ‖V α‖) :=
    (hU_cont.norm.mul hV_cont.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintU2 : Integrable (fun α ↦ ‖U α‖ ^ 2) :=
    (hU_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintV2 : Integrable (fun α ↦ ‖V α‖ ^ 2) :=
    (hV_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs : ∫ α : UnitAddTorus (Fin d), ‖U α‖ * ‖V α‖ ≤ ‖u‖ * ‖v‖ := by
    have hpt_amgm : ∀ α, 2 * ‖u‖ * ‖v‖ * (‖U α‖ * ‖V α‖) ≤
        ‖v‖ ^ 2 * ‖U α‖ ^ 2 + ‖u‖ ^ 2 * ‖V α‖ ^ 2 := fun α ↦ by
      nlinarith [sq_nonneg (‖v‖ * ‖U α‖ - ‖u‖ * ‖V α‖)]
    have hint_le : (∫ α, 2 * ‖u‖ * ‖v‖ * (‖U α‖ * ‖V α‖)) ≤
        ∫ α, (‖v‖ ^ 2 * ‖U α‖ ^ 2 + ‖u‖ ^ 2 * ‖V α‖ ^ 2) :=
      integral_mono (hintUV.const_mul (2 * ‖u‖ * ‖v‖))
        ((hintU2.const_mul (‖v‖ ^ 2)).add (hintV2.const_mul (‖u‖ ^ 2))) hpt_amgm
    rw [integral_const_mul, integral_add (hintU2.const_mul _) (hintV2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_norm_sq_torusVec_eq I u, integral_norm_sq_torusVec_eq I v] at hint_le
    nlinarith [mul_pos hu_pos hv_pos]
  have hu_sq : ‖u‖ ^ 2 ≤ K * (‖u‖ * ‖v‖) := by
    have hinner : ‖u‖ ^ 2 = ‖⟪u, u⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [hinner]
    calc ‖⟪u, (blockToeplitzMatrix Φ I).toEuclideanLin v⟫_ℂ‖
        = ‖∫ α : UnitAddTorus (Fin d), ⟪U α, (Φ α).toEuclideanLin (V α)⟫_ℂ‖ := by
          rw [blockToeplitzMatrix_inner_eq]
      _ ≤ ∫ α : UnitAddTorus (Fin d), ‖⟪U α, (Φ α).toEuclideanLin (V α)⟫_ℂ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ α : UnitAddTorus (Fin d), K * (‖U α‖ * ‖V α‖) := by
          refine integral_mono ?_ (hintUV.const_mul K) fun α ↦ ?_
          · have h2_eq : (fun α : UnitAddTorus (Fin d) ↦ (Φ α).toEuclideanLin (V α)) =
                fun α ↦ (EuclideanSpace.equiv (Fin N) ℂ).symm
                  (fun i ↦ ∑ j : Fin N, Φ α i j * (V α).ofLp j) := rfl
            have h2 : Continuous fun α : UnitAddTorus (Fin d) ↦ (Φ α).toEuclideanLin (V α) := by
              rw [h2_eq]
              refine (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.comp
                (continuous_pi fun i ↦ continuous_finset_sum_aux Finset.univ fun (j : Fin N) _ ↦
                  ((ContinuousMap.continuous Φ).matrix_elem i j).mul ?_)
              exact continuous_finset_sum_aux Finset.univ fun (n : I) _ ↦
                (mFourier n.1).continuous.mul continuous_const
            exact (hU_cont.inner h2).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · calc ‖⟪U α, (Φ α).toEuclideanLin (V α)⟫_ℂ‖
                ≤ ‖U α‖ * ‖(Φ α).toEuclideanLin (V α)‖ := norm_inner_le_norm _ _
              _ ≤ ‖U α‖ * (‖Φ α‖ * ‖V α‖) := by
                  gcongr
                  exact (Φ α).l2_opNorm_mulVec (V α)
              _ ≤ ‖U α‖ * (K * ‖V α‖) := by
                  gcongr
                  exact hK α
              _ = K * (‖U α‖ * ‖V α‖) := by ring
      _ = K * ∫ α : UnitAddTorus (Fin d), ‖U α‖ * ‖V α‖ := integral_const_mul _ _
      _ ≤ K * (‖u‖ * ‖v‖) := by gcongr
  nlinarith [hu_pos]

end BlockToeplitzDef

/-! ### 2. Matrix Trigonometric Polynomial Symbols on `𝕋^d` -/

section FourierMonomialSymbols

variable {d N : ℕ}

/-- The matrix-valued Fourier monomial symbol `α ↦ mFourier h α • A` on `UnitAddTorus (Fin d)`
for frequency `h : Fin d → ℤ` and coefficient matrix `A : Matrix (Fin N) (Fin N) ℂ`. -/
def fourierMonomialSymbol (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ) :
    C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ) where
  toFun α := mFourier h α • A
  continuous_toFun := (mFourier h).continuous.smul continuous_const

/-- Definitional unfolding of `Matrix.fourierMonomialSymbol`. -/
theorem fourierMonomialSymbol_def (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ) :
    fourierMonomialSymbol h A = ⟨fun α ↦ mFourier h α • A,
      (mFourier h).continuous.smul continuous_const⟩ := by
  rfl

@[simp]
theorem fourierMonomialSymbol_apply (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ)
    (α : UnitAddTorus (Fin d)) :
    fourierMonomialSymbol h A α = mFourier h α • A := by
  rfl

/-- Product rule for matrix Fourier monomial symbols. -/
theorem fourierMonomialSymbol_mul (h₁ h₂ : Fin d → ℤ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    fourierMonomialSymbol h₁ A * fourierMonomialSymbol h₂ B =
      fourierMonomialSymbol (h₁ + h₂) (A * B) := by
  ext α i j
  simp only [ContinuousMap.mul_apply, fourierMonomialSymbol_apply, mFourier_add,
    Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Entry formula for the block-Toeplitz matrix of a Fourier monomial symbol. -/
theorem blockToeplitzMatrix_fourierMonomialSymbol_apply (h : Fin d → ℤ)
    (A : Matrix (Fin N) (Fin N) ℂ) (I : Finset (Fin d → ℤ)) (p q : I × Fin N) :
    blockToeplitzMatrix (fourierMonomialSymbol h A) I p q =
      if p.1.1 - q.1.1 = h then A p.2 q.2 else 0 := by
  rw [blockToeplitzMatrix_apply, mFourierCoeff_eq_integral_mul]
  let a : ℂ := A p.2 q.2
  have hrew : (fun α : UnitAddTorus (Fin d) ↦
      mFourier (-(p.1.1 - q.1.1)) α * (fourierMonomialSymbol h A α p.2 q.2)) =
      fun α ↦ a * mFourier (h - (p.1.1 - q.1.1)) α := by
    ext α
    have happ : fourierMonomialSymbol h A α p.2 q.2 = mFourier h α * a := by
      simp [fourierMonomialSymbol_apply, a]
    have hm : mFourier (h - (p.1.1 - q.1.1)) α =
        mFourier h α * mFourier (-(p.1.1 - q.1.1)) α := by
      rw [sub_eq_add_neg, mFourier_add]
    rw [happ, hm]
    ring
  rw [hrew, integral_const_mul, integral_mFourier_eq]
  by_cases heq : p.1.1 - q.1.1 = h
  · simp [heq, a]
  · have h0 : h - (p.1.1 - q.1.1) ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    simp [heq, h0]

private lemma l2_opNorm_le_card_mul_entry_bound (M : Matrix (Fin N) (Fin N) ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hM : ∀ i j : Fin N, ‖M i j‖ ≤ δ) :
    ‖M‖ ≤ (N : ℝ) * δ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin N) (𝕜 := ℂ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hrow (i : Fin N) : ‖(M.toEuclideanLin v).ofLp i‖ ^ 2 ≤ (N : ℝ) * δ ^ 2 * ‖v‖ ^ 2 := by
    have happ : (M.toEuclideanLin v).ofLp i = ∑ j : Fin N, M i j * v.ofLp j := rfl
    rw [happ]
    calc ‖∑ j : Fin N, M i j * v.ofLp j‖ ^ 2
        ≤ (∑ j : Fin N, ‖M i j * v.ofLp j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (N : ℝ) * ∑ j : Fin N, ‖M i j * v.ofLp j‖ ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
            (f := fun j ↦ ‖M i j * v.ofLp j‖)
      _ ≤ (N : ℝ) * ∑ j : Fin N, (δ ^ 2 * ‖v.ofLp j‖ ^ 2) := by
          gcongr with j _
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2) (sq_nonneg _)
      _ = (N : ℝ) * δ ^ 2 * ‖v‖ ^ 2 := by
          rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
          ring
  calc ∑ i : Fin N, ‖(M.toEuclideanLin v).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin N, ((N : ℝ) * δ ^ 2 * ‖v‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((N : ℝ) * δ * ‖v‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Every continuous matrix symbol `Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)` can be
approximated uniformly in operator norm within `ε > 0` by a finite `ℂ`-linear combination of
`Matrix.fourierMonomialSymbol` elements. -/
theorem exists_mem_span_fourierMonomialSymbol_norm_sub_le
    (Φ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ ∈ Submodule.span ℂ
        {Ψ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ) |
          ∃ (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ), Ψ = fourierMonomialSymbol h A},
      ∀ α : UnitAddTorus (Fin d), ‖Φ α - Ψ α‖ ≤ ε := by
  let S : Set C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ) :=
    {Ψ | ∃ (h : Fin d → ℤ) (A : Matrix (Fin N) (Fin N) ℂ), Ψ = fourierMonomialSymbol h A}
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, Submodule.zero_mem _, fun α ↦ ?_⟩
    have h0 : Φ α - (0 : C(UnitAddTorus (Fin d), Matrix (Fin 0) (Fin 0) ℂ)) α = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact hε.le
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    let δ : ℝ := ε / N
    have hδ_pos : 0 < δ := div_pos hε hN_pos
    let liftEntry (i j : Fin N) : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ]
        C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ) :=
      { toFun := fun φ ↦ ⟨fun α ↦ φ α • Matrix.single i j (1 : ℂ),
          φ.continuous.smul continuous_const⟩
        map_add' := fun φ₁ φ₂ ↦ by ext α r s; simp [add_smul]
        map_smul' := fun c φ ↦ by
          ext α r s
          simp [Matrix.single_apply] }
    have hlift_span (i j : Fin N) {φ : C(UnitAddTorus (Fin d), ℂ)}
        (hφ : φ ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin d)))) :
        liftEntry i j φ ∈ Submodule.span ℂ S := by
      refine Submodule.span_induction (fun ψ hψ ↦ ?_) (by simp)
        (fun ψ₁ ψ₂ _ _ h₁ h₂ ↦ by simpa only [map_add] using Submodule.add_mem _ h₁ h₂)
        (fun c ψ _ h₁ ↦ by simpa only [map_smul] using Submodule.smul_mem _ c h₁) hφ
      rcases hψ with ⟨h, rfl⟩
      exact Submodule.subset_span ⟨h, Matrix.single i j 1, rfl⟩
    have hex_entry (i j : Fin N) :
        ∃ ψ ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin d))),
          ∀ α : UnitAddTorus (Fin d), ‖Φ α i j - ψ α‖ ≤ δ := by
      let φ : C(UnitAddTorus (Fin d), ℂ) :=
        ⟨fun α ↦ Φ α i j, (ContinuousMap.continuous Φ).matrix_elem i j⟩
      have hmem : φ ∈
          ((Submodule.span ℂ (Set.range (mFourier (d := Fin d)))).topologicalClosure :
            Set C(UnitAddTorus (Fin d), ℂ)) := by
        rw [span_mFourier_closure_eq_top]
        trivial
      rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
      obtain ⟨ψ, hψ_mem, hdist⟩ := hmem δ hδ_pos
      refine ⟨ψ, hψ_mem, fun α ↦ ?_⟩
      have hle : ‖(φ - ψ) α‖ ≤ ‖φ - ψ‖ := ContinuousMap.norm_coe_le_norm (φ - ψ) α
      rw [dist_eq_norm] at hdist
      exact hle.trans hdist.le
    choose ψ hψ_mem hψ_bd using hex_entry
    let Ψ : C(UnitAddTorus (Fin d), Matrix (Fin N) (Fin N) ℂ) :=
      ∑ i : Fin N, ∑ j : Fin N, liftEntry i j (ψ i j)
    have hΨ_mem : Ψ ∈ Submodule.span ℂ S :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ hlift_span i j (hψ_mem i j)
    refine ⟨Ψ, hΨ_mem, fun α ↦ ?_⟩
    have hentry (i j : Fin N) : (Φ α - Ψ α) i j = Φ α i j - ψ i j α := by
      have hΨ_ij : Ψ α i j = ψ i j α := by
        simp only [Ψ, ContinuousMap.coe_sum, Finset.sum_apply, Matrix.sum_apply, liftEntry,
          LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Matrix.smul_apply,
          Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro hj; exact (hj (Finset.mem_univ _)).elim
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          simp [hi']
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      rw [Matrix.sub_apply, hΨ_ij]
    have hbd := l2_opNorm_le_card_mul_entry_bound (Φ α - Ψ α) hδ_pos.le fun i j ↦ by
      have heq := hentry i j
      simpa only [heq] using hψ_bd i j α
    calc ‖Φ α - Ψ α‖ ≤ (N : ℝ) * δ := hbd
      _ = ε := mul_div_cancel₀ ε hN_pos.ne'

end FourierMonomialSymbols

/-! ### 3. Normalized Bloch Wave Packets -/

section BlochVectors

variable {d N : ℕ}

/-- The normalized **Bloch vector** on `I × Fin N` associated with torus wavevector
`α : UnitAddTorus (Fin d)` and fiber vector `u : EuclideanSpace ℂ (Fin N)`, with `(m, j)` entry
`(card I)⁻¹/² * mFourier (-m) α * u_j`. -/
def blochVector (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (I × Fin N) :=
  (EuclideanSpace.equiv (I × Fin N) ℂ).symm fun p ↦
    ((Real.sqrt I.card : ℂ)⁻¹) * mFourier (-p.1.1) α * u.ofLp p.2

/-- Definitional unfolding of `Matrix.blochVector`. -/
theorem blochVector_def (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) :
    blochVector I α u =
      (EuclideanSpace.equiv (I × Fin N) ℂ).symm fun p ↦
        ((Real.sqrt I.card : ℂ)⁻¹) * mFourier (-p.1.1) α * u.ofLp p.2 := by
  rfl

@[simp]
theorem blochVector_ofLp_apply (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) (p : I × Fin N) :
    (blochVector I α u).ofLp p =
      ((Real.sqrt I.card : ℂ)⁻¹) * mFourier (-p.1.1) α * u.ofLp p.2 := by
  rfl

@[simp]
theorem blochVector_add (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u v : EuclideanSpace ℂ (Fin N)) :
    blochVector I α (u + v) = blochVector I α u + blochVector I α v := by
  apply WithLp.ofLp_injective 2
  ext p
  simp [blochVector_ofLp_apply, mul_add]

@[simp]
theorem blochVector_smul (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (c : ℂ) (u : EuclideanSpace ℂ (Fin N)) :
    blochVector I α (c • u) = c • blochVector I α u := by
  apply WithLp.ofLp_injective 2
  ext p
  simp only [blochVector_ofLp_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- When `I` is nonempty, `blochVector I α` preserves the Euclidean norm:
`‖blochVector I α u‖ = ‖u‖`. -/
@[simp]
theorem norm_blochVector {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) :
    ‖blochVector I α u‖ = ‖u‖ := by
  have hc_pos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hterm (m : I) :
      ∑ j : Fin N, ‖(blochVector I α u).ofLp (m, j)‖ ^ 2 = (I.card : ℝ)⁻¹ * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blochVector_ofLp_apply, norm_mul, norm_mul, norm_mFourier_apply, mul_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hc_pos.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

/-- On any (possibly empty) lattice subset `I`, `‖blochVector I α u‖ ≤ ‖u‖`. -/
theorem norm_blochVector_le (I : Finset (Fin d → ℤ)) (α : UnitAddTorus (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) :
    ‖blochVector I α u‖ ≤ ‖u‖ := by
  by_cases hI : I.Nonempty
  · exact (norm_blochVector hI α u).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    have h0 : blochVector (∅ : Finset (Fin d → ℤ)) α u = 0 := by
      apply WithLp.ofLp_injective 2
      ext ⟨m, _⟩
      exact (Finset.notMem_empty m.1 m.2).elim
    rw [h0, norm_zero]
    exact norm_nonneg u

/-- When `I` is nonempty, `blochVector I α` is an inner-product isometry at fixed `α`. -/
theorem inner_blochVector {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) (α : UnitAddTorus (Fin d))
    (u v : EuclideanSpace ℂ (Fin N)) :
    ⟪blochVector I α u, blochVector I α v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hc_pos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  simp only [PiLp.inner_apply, RCLike.inner_apply, blochVector_ofLp_apply]
  rw [Fintype.sum_prod_type]
  have hterm (m : I) :
      ∑ j : Fin N,
        ((Real.sqrt I.card : ℂ)⁻¹ * mFourier (-m.1) α * v.ofLp j) *
          conj ((Real.sqrt I.card : ℂ)⁻¹ * mFourier (-m.1) α * u.ofLp j) =
      (I.card : ℂ)⁻¹ * ∑ j : Fin N, v.ofLp j * conj (u.ofLp j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hunit : conj (mFourier (-m.1) α) * mFourier (-m.1) α = 1 := by
      rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero, ContinuousMap.one_apply]
    have hsq : (Real.sqrt I.card : ℂ)⁻¹ * conj ((Real.sqrt I.card : ℂ)⁻¹) = (I.card : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, ← sq,
        Real.sq_sqrt hc_pos.le, Complex.ofReal_natCast]
    simp only [map_mul]
    calc ((Real.sqrt I.card : ℂ)⁻¹ * mFourier (-m.1) α * v.ofLp j) *
          (conj ((Real.sqrt I.card : ℂ)⁻¹) * conj (mFourier (-m.1) α) * conj (u.ofLp j))
        = ((Real.sqrt I.card : ℂ)⁻¹ * conj ((Real.sqrt I.card : ℂ)⁻¹)) *
            (conj (mFourier (-m.1) α) * mFourier (-m.1) α) * (v.ofLp j * conj (u.ofLp j)) := by
          ring
      _ = (I.card : ℂ)⁻¹ * (v.ofLp j * conj (u.ofLp j)) := by rw [hsq, hunit, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
  have hc_ne : (I.card : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  rw [mul_inv_cancel₀ hc_ne, one_mul]

end BlochVectors

end Matrix

end
