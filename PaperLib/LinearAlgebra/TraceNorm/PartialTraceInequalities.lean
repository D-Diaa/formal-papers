module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.DiamondNorm
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Hilbert–Schmidt Norms, Schatten Equivalences, and Partial-Trace Inequalities

Theory of the Hilbert–Schmidt (Frobenius) inner product and norm on rectangular matrices
`Matrix m n 𝕜` over `[RCLike 𝕜]`, Schatten `p`-norm equivalences between the `ℓ²` operator norm,
Hilbert–Schmidt norm, and trace (nuclear) norm, partial-trace duality and commutator identities,
commutator and Kronecker trace-norm bounds, and trace-norm contractivity of partial traces.

## Main declarations

* `Matrix.hsInnerProd`, `Matrix.hsNorm`: Hilbert–Schmidt inner product and norm with `@[simp]`
  entrywise expansions, sesquilinearity, unitary/adjoint invariance, and Cauchy–Schwarz bounds.
* `Matrix.l2OpNorm_le_hsNorm`, `Matrix.hsNorm_le_traceNorm`,
  `Matrix.traceNorm_le_sqrt_card_mul_hsNorm`, `Matrix.traceNorm_le_sqrt_card_mul_hsNorm_right`,
  `Matrix.traceNorm_le_card_mul_l2OpNorm`, `Matrix.norm_trace_mul_le_l2OpNorm_mul_traceNorm`,
  `Matrix.norm_hsInnerProd_le_l2OpNorm_mul_traceNorm`: Schatten norm equivalences and Hölder bounds.
* `Matrix.trace_mul_partialTraceRight`, `Matrix.trace_mul_partialTraceLeft`,
  `Matrix.partialTraceRight_kronecker_mul_kronecker`, `Matrix.partialTraceRight_mul_kronecker`,
  `Matrix.partialTraceRight_commutator_kronecker`: partial-trace duality and commutator identities.
* `Matrix.traceNorm_commutator_le`, `Matrix.traceNorm_pureVecOuter`,
  `Matrix.traceNorm_pureStateDensity`, `Matrix.traceNorm_kronecker`,
  `Matrix.l2OpNorm_partialTraceRight_one_kronecker_mul_le`,
  `Matrix.traceNorm_partialTraceRight_le`, `Matrix.traceNorm_partialTraceLeft_le`: commutator,
  rank-one, Kronecker, and partial-trace norm bounds.
* `Matrix.l2OpNorm_eq_hsNorm_pureVecDensity_fin_two`,
  `Matrix.l2OpNorm_lt_hsNorm_lt_traceNorm_one_fin_two`,
  `Matrix.traceNorm_partialTraceRight_lt_fin_two`: concrete `2 × 2` separation witnesses.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Hilbert–Schmidt inner product and norm -/

section HilbertSchmidt

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- The **Hilbert–Schmidt** (or **Frobenius**) inner product `⟪A, B⟫_HS = Tr (Aᴴ * B)` on
rectangular matrices `Matrix m n 𝕜`. -/
@[expose] def hsInnerProd (A B : Matrix m n 𝕜) : 𝕜 :=
  (Aᴴ * B).trace

/-- Definitional trace formula for `Matrix.hsInnerProd`. -/
theorem hsInnerProd_def (A B : Matrix m n 𝕜) : hsInnerProd A B = (Aᴴ * B).trace := rfl

/-- Entrywise double-sum formula for `Matrix.hsInnerProd`. -/
@[simp, grind =]
theorem hsInnerProd_apply (A B : Matrix m n 𝕜) :
    hsInnerProd A B = ∑ i : m, ∑ j : n, star (A i j) * B i j := by
  rw [hsInnerProd_def, trace]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

/-- Conjugate symmetry of the Hilbert–Schmidt inner product. -/
theorem hsInnerProd_conj_symm (A B : Matrix m n 𝕜) :
    star (hsInnerProd B A) = hsInnerProd A B := by
  rw [hsInnerProd_def, hsInnerProd_def, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- Nonnegativity of `RCLike.re (hsInnerProd A A)`. -/
theorem hsInnerProd_self_nonneg (A : Matrix m n 𝕜) : 0 ≤ RCLike.re (hsInnerProd A A) := by
  rw [hsInnerProd_apply, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact sq_nonneg _

/-- Left additivity of `Matrix.hsInnerProd`. -/
theorem hsInnerProd_add_left (A₁ A₂ B : Matrix m n 𝕜) :
    hsInnerProd (A₁ + A₂) B = hsInnerProd A₁ B + hsInnerProd A₂ B := by
  rw [hsInnerProd_def, hsInnerProd_def, hsInnerProd_def, conjTranspose_add, Matrix.add_mul,
    trace_add]

/-- Right additivity of `Matrix.hsInnerProd`. -/
theorem hsInnerProd_add_right (A B₁ B₂ : Matrix m n 𝕜) :
    hsInnerProd A (B₁ + B₂) = hsInnerProd A B₁ + hsInnerProd A B₂ := by
  rw [hsInnerProd_def, hsInnerProd_def, hsInnerProd_def, Matrix.mul_add, trace_add]

/-- Conjugate-linear left homogeneity of `Matrix.hsInnerProd`. -/
theorem hsInnerProd_smul_left (c : 𝕜) (A B : Matrix m n 𝕜) :
    hsInnerProd (c • A) B = star c * hsInnerProd A B := by
  rw [hsInnerProd_def, hsInnerProd_def, conjTranspose_smul, smul_mul, trace_smul, smul_eq_mul]

/-- Linear right homogeneity of `Matrix.hsInnerProd`. -/
theorem hsInnerProd_smul_right (c : 𝕜) (A B : Matrix m n 𝕜) :
    hsInnerProd A (c • B) = c * hsInnerProd A B := by
  rw [hsInnerProd_def, hsInnerProd_def, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- For a Hermitian matrix `A`, `hsInnerProd A B = (A * B).trace`. -/
theorem hsInnerProd_eq_trace_mul_of_isHermitian {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (B : Matrix m m 𝕜) : hsInnerProd A B = (A * B).trace := by
  rw [hsInnerProd_def, hA.eq]

/-- The **Hilbert–Schmidt** (or **Frobenius**) norm `‖A‖_HS = √(Re Tr (Aᴴ * A))` on rectangular
matrices `Matrix m n 𝕜`. -/
@[expose] def hsNorm (A : Matrix m n 𝕜) : ℝ :=
  √(RCLike.re (Aᴴ * A).trace)

/-- Definitional trace formula for `Matrix.hsNorm`. -/
theorem hsNorm_def (A : Matrix m n 𝕜) : hsNorm A = √(RCLike.re (Aᴴ * A).trace) := rfl

/-- Entrywise Euclidean sum-of-squares formula for `Matrix.hsNorm`. -/
@[grind =]
theorem hsNorm_apply (A : Matrix m n 𝕜) :
    hsNorm A = √(∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := by
  rw [hsNorm_def, ← hsInnerProd_def, hsInnerProd_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Nonnegativity of `Matrix.hsNorm`. -/
theorem hsNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.hsNorm := Real.sqrt_nonneg _

/-- Squared Hilbert–Schmidt norm in terms of `RCLike.re (Aᴴ * A).trace`. -/
theorem hsNorm_sq (A : Matrix m n 𝕜) : A.hsNorm ^ 2 = RCLike.re (Aᴴ * A).trace :=
  Real.sq_sqrt (hsInnerProd_self_nonneg A)

private theorem hsNorm_sq_eq_sum (A : Matrix m n 𝕜) :
    A.hsNorm ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [hsNorm_apply, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The zero matrix has Hilbert–Schmidt norm `0`. -/
@[simp, grind =]
theorem hsNorm_zero : (0 : Matrix m n 𝕜).hsNorm = 0 := by simp [hsNorm_apply]

/-- A matrix has Hilbert–Schmidt norm `0` if and only if it is the zero matrix. -/
@[simp, grind =]
theorem hsNorm_eq_zero_iff {A : Matrix m n 𝕜} : A.hsNorm = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hsNorm_zero⟩
  have hsq : ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 = 0 := by rw [← hsNorm_sq_eq_sum, h, sq, mul_zero]
  ext i j
  have hi : ∑ j' : n, ‖A i j'‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i)
  have hij : ‖A i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)

/-- Conjugate transposition preserves the Hilbert–Schmidt norm. -/
@[simp, grind =]
theorem hsNorm_conjTranspose (A : Matrix m n 𝕜) : Aᴴ.hsNorm = A.hsNorm := by
  simp only [hsNorm_apply, conjTranspose_apply, norm_star]
  rw [Finset.sum_comm]

private def toProdEuclidean (A : Matrix m n 𝕜) : EuclideanSpace 𝕜 (m × n) :=
  WithLp.toLp 2 fun p : m × n ↦ A p.1 p.2

private theorem norm_toProdEuclidean (A : Matrix m n 𝕜) : ‖toProdEuclidean A‖ = A.hsNorm := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, hsNorm_apply]; rfl

private theorem inner_toProdEuclidean (A B : Matrix m n 𝕜) :
    inner 𝕜 (toProdEuclidean A) (toProdEuclidean B) = hsInnerProd A B := by
  simp only [toProdEuclidean, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    hsInnerProd_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Absolute homogeneity of the Hilbert–Schmidt norm: `(c • A).hsNorm = ‖c‖ * A.hsNorm`. -/
@[simp, grind =]
theorem hsNorm_smul (c : 𝕜) (A : Matrix m n 𝕜) : (c • A).hsNorm = ‖c‖ * A.hsNorm := by
  have hsmul : toProdEuclidean (c • A) = c • toProdEuclidean A := rfl
  rw [← norm_toProdEuclidean, hsmul, ← norm_toProdEuclidean A]
  exact norm_smul c (toProdEuclidean A)

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
theorem hsNorm_add_le (A B : Matrix m n 𝕜) : (A + B).hsNorm ≤ A.hsNorm + B.hsNorm := by
  have hadd : toProdEuclidean (A + B) = toProdEuclidean A + toProdEuclidean B := rfl
  rw [← norm_toProdEuclidean, hadd, ← norm_toProdEuclidean A, ← norm_toProdEuclidean B]
  exact norm_add_le (toProdEuclidean A) (toProdEuclidean B)

/-- **Cauchy–Schwarz inequality** for `Matrix.hsInnerProd` (norm form). -/
theorem norm_hsInnerProd_le_hsNorm_mul_hsNorm (A B : Matrix m n 𝕜) :
    ‖hsInnerProd A B‖ ≤ A.hsNorm * B.hsNorm := by
  rw [← inner_toProdEuclidean, ← norm_toProdEuclidean A, ← norm_toProdEuclidean B]
  exact norm_inner_le_norm (toProdEuclidean A) (toProdEuclidean B)

/-- **Cauchy–Schwarz inequality** for `Matrix.hsInnerProd` (real-part form). -/
theorem abs_re_hsInnerProd_le_hsNorm_mul_hsNorm (A B : Matrix m n 𝕜) :
    |RCLike.re (hsInnerProd A B)| ≤ A.hsNorm * B.hsNorm :=
  (RCLike.abs_re_le_norm _).trans (norm_hsInnerProd_le_hsNorm_mul_hsNorm A B)

end HilbertSchmidt

/-! ### 2. Schatten norm equivalences and operator-trace Hölder inequalities -/

section SchattenEquivalences

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- The `ℓ²` operator norm of any rectangular matrix is bounded above by its Hilbert–Schmidt norm:
`‖A‖ ≤ A.hsNorm`. -/
theorem l2OpNorm_le_hsNorm [DecidableEq n] (A : Matrix m n 𝕜) : ‖A‖ ≤ A.hsNorm := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (hsNorm_nonneg A) fun x ↦ ?_
  change ‖toEuclideanLin A x‖ ≤ A.hsNorm * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hsNorm_nonneg A) (norm_nonneg x)),
    EuclideanSpace.norm_sq_eq]
  calc ∑ i : m, ‖(toEuclideanLin A x) i‖ ^ 2
      = ∑ i : m, ‖∑ j : n, A i j * x j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [toLpLin_apply, mulVec, dotProduct]
    _ ≤ ∑ i : m, (∑ j : n, ‖A i j‖ * ‖x j‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa only [norm_mul] using norm_sum_le Finset.univ fun j ↦ A i j * x j
    _ ≤ ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖)
    _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    _ = (A.hsNorm * ‖x‖) ^ 2 := by rw [mul_pow, hsNorm_sq_eq_sum]

private theorem inner_toEuclideanLin_self [DecidableEq n] (A : Matrix m n 𝕜)
    (x y : EuclideanSpace 𝕜 n) :
    inner 𝕜 (toEuclideanLin A x) (toEuclideanLin A y) =
      inner 𝕜 x (toEuclideanLin (Aᴴ * A) y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply,
    RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem hsNorm_sq_eq_sum_sq_singularValues [DecidableEq n] (A : Matrix m n 𝕜) :
    A.hsNorm ^ 2 = ∑ i : Fin (Fintype.card n), (toEuclideanLin A).singularValues i ^ 2 := by
  let T := toEuclideanLin A
  have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let e : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) ≃ Fin (Fintype.card n) :=
    (Fin.castOrderIso hcard).toEquiv
  have hadj : LinearMap.adjoint T ∘ₗ T = toEuclideanLin (Aᴴ * A) := by
    refine LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_toEuclideanLin_self]
  have htr : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (toEuclideanLin (Aᴴ * A)) =
      (Aᴴ * A).trace := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun n 𝕜), trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_inner, toLpLin_apply, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single]
    simp [mulVec, dotProduct, Pi.single_apply]
  have hsumK :
      ((∑ i : Fin (Fintype.card n), T.singularValues i ^ 2 : ℝ) : 𝕜) = (Aᴴ * A).trace := by
    rw [← htr, ← hadj, LinearMap.trace_eq_sum_inner _ T.rightSingularBasis, RCLike.ofReal_sum,
      ← Equiv.sum_comp e
        (fun i : Fin (Fintype.card n) ↦ ((T.singularValues i ^ 2 : ℝ) : 𝕜))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((T.singularValues i ^ 2 : ℝ) : 𝕜) =
      inner 𝕜 (T.rightSingularBasis i) ((LinearMap.adjoint T ∘ₗ T) (T.rightSingularBasis i))
    rw [← T.norm_apply_rightSingularBasis i, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  have hre := congrArg RCLike.re hsumK
  rw [RCLike.ofReal_re, ← hsNorm_sq] at hre
  exact hre.symm

/-- The Hilbert–Schmidt norm of any rectangular matrix is bounded above by its trace norm:
`A.hsNorm ≤ A.traceNorm`. -/
theorem hsNorm_le_traceNorm (A : Matrix m n 𝕜) : A.hsNorm ≤ A.traceNorm := by
  classical
  rw [← Real.sqrt_sq A.hsNorm_nonneg, ← Real.sqrt_sq A.traceNorm_nonneg,
    hsNorm_sq_eq_sum_sq_singularValues, traceNorm_eq_sum_singularValues]
  exact Real.sqrt_le_sqrt
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ (toEuclideanLin A).singularValues_nonneg i)

/-- Right-dimension Cauchy–Schwarz bound: `A.traceNorm ≤ √(Fintype.card n) * A.hsNorm`. -/
theorem traceNorm_le_sqrt_card_mul_hsNorm_right (A : Matrix m n 𝕜) :
    A.traceNorm ≤ √(Fintype.card n) * A.hsNorm := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (Fintype.card n) ↦ (1 : ℝ))
    (fun i ↦ (toEuclideanLin A).singularValues i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← traceNorm_eq_sum_singularValues,
    ← hsNorm_sq_eq_sum_sq_singularValues] at hcs
  rw [← sq_le_sq₀ A.traceNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) A.hsNorm_nonneg),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hcs

/-- Left-dimension Cauchy–Schwarz bound: `A.traceNorm ≤ √(Fintype.card m) * A.hsNorm`. -/
theorem traceNorm_le_sqrt_card_mul_hsNorm (A : Matrix m n 𝕜) :
    A.traceNorm ≤ √(Fintype.card m) * A.hsNorm := by
  rw [← traceNorm_conjTranspose A, ← hsNorm_conjTranspose A]
  exact traceNorm_le_sqrt_card_mul_hsNorm_right Aᴴ

private theorem singularValues_toEuclideanLin_le_l2OpNorm [DecidableEq n] (A : Matrix m n 𝕜)
    (i : Fin (Fintype.card n)) : (toEuclideanLin A).singularValues i ≤ ‖A‖ := by
  let T := toEuclideanLin A
  have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let i' : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcard.symm⟩
  calc T.singularValues i
      = ‖T (T.rightSingularBasis i')‖ := (T.norm_apply_rightSingularBasis i').symm
    _ ≤ ‖A‖ * ‖T.rightSingularBasis i'‖ := A.l2_opNorm_mulVec (T.rightSingularBasis i')
    _ = ‖A‖ := by rw [T.rightSingularBasis.orthonormal.1 i', mul_one]

/-- Dimension-times-operator-norm upper bound on the trace norm:
`A.traceNorm ≤ (Fintype.card m : ℝ) * ‖A‖`. -/
theorem traceNorm_le_card_mul_l2OpNorm [DecidableEq m] (A : Matrix m m 𝕜) :
    A.traceNorm ≤ (Fintype.card m : ℝ) * ‖A‖ := by
  rw [traceNorm_eq_sum_singularValues]
  calc ∑ i : Fin (Fintype.card m), (toEuclideanLin A).singularValues i
      ≤ ∑ _i : Fin (Fintype.card m), ‖A‖ :=
        Finset.sum_le_sum fun i _ ↦ singularValues_toEuclideanLin_le_l2OpNorm A i
    _ = (Fintype.card m : ℝ) * ‖A‖ := by simp

/-- Trace Hölder inequality: `‖(A * B).trace‖ ≤ ‖A‖ * B.traceNorm`. -/
theorem norm_trace_mul_le_l2OpNorm_mul_traceNorm [DecidableEq m] (A B : Matrix m m ℂ) :
    ‖(A * B).trace‖ ≤ ‖A‖ * B.traceNorm :=
  (norm_trace_le_traceNorm (A * B)).trans (traceNorm_mul_le_l2OpNorm_mul_traceNorm A B)

/-- Hilbert–Schmidt Hölder inequality: `‖hsInnerProd A B‖ ≤ ‖A‖ * B.traceNorm`. -/
theorem norm_hsInnerProd_le_l2OpNorm_mul_traceNorm [DecidableEq m] (A B : Matrix m m ℂ) :
    ‖hsInnerProd A B‖ ≤ ‖A‖ * B.traceNorm := by
  rw [hsInnerProd_def, ← l2_opNorm_conjTranspose A]
  exact norm_trace_mul_le_l2OpNorm_mul_traceNorm Aᴴ B

end SchattenEquivalences

/-! ### 3. Partial-trace duality and commutator identities -/

section PartialTraceIdentities

variable {R m n : Type*} [Fintype m] [Fintype n]

/-- **Partial-trace duality** (right partial trace):
`Tr (X * Tr₂ Y) = Tr ((X ⊗ₖ 1) * Y)`. -/
theorem trace_mul_partialTraceRight [Semiring R] [DecidableEq n] (X : Matrix m m R)
    (Y : Matrix (m × n) (m × n) R) :
    (X * Y.partialTraceRight).trace = ((X ⊗ₖ (1 : Matrix n n R)) * Y).trace := by
  rw [← partialTraceRight_kronecker_one_mul, trace_partialTraceRight]

/-- **Partial-trace duality** (left partial trace):
`Tr (X * Tr₁ Y) = Tr ((1 ⊗ₖ X) * Y)`. -/
theorem trace_mul_partialTraceLeft [Semiring R] [DecidableEq m] (X : Matrix n n R)
    (Y : Matrix (m × n) (m × n) R) :
    (X * Y.partialTraceLeft).trace = (((1 : Matrix m m R) ⊗ₖ X) * Y).trace := by
  rw [← partialTraceLeft_one_kronecker_mul, trace_partialTraceLeft]

/-- Left-multiplication extraction across the right partial trace:
`Tr₂ ((ρ ⊗ₖ σ) * A) = ρ * Tr₂ ((1 ⊗ₖ σ) * A)`. -/
theorem partialTraceRight_kronecker_mul_kronecker [CommSemiring R] [DecidableEq m]
    (ρ : Matrix m m R) (σ : Matrix n n R) (A : Matrix (m × n) (m × n) R) :
    partialTraceRight ((ρ ⊗ₖ σ) * A) =
      ρ * partialTraceRight (((1 : Matrix m m R) ⊗ₖ σ) * A) := by
  classical
  have hkron : ρ ⊗ₖ σ = (ρ ⊗ₖ (1 : Matrix n n R)) * ((1 : Matrix m m R) ⊗ₖ σ) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [hkron, Matrix.mul_assoc, partialTraceRight_kronecker_one_mul]

/-- Right-multiplication extraction across the right partial trace:
`Tr₂ (A * (ρ ⊗ₖ σ)) = Tr₂ (A * (1 ⊗ₖ σ)) * ρ`. -/
theorem partialTraceRight_mul_kronecker [CommSemiring R] [DecidableEq m]
    (A : Matrix (m × n) (m × n) R) (ρ : Matrix m m R) (σ : Matrix n n R) :
    partialTraceRight (A * (ρ ⊗ₖ σ)) =
      partialTraceRight (A * ((1 : Matrix m m R) ⊗ₖ σ)) * ρ := by
  classical
  have hkron : ρ ⊗ₖ σ = ((1 : Matrix m m R) ⊗ₖ σ) * (ρ ⊗ₖ (1 : Matrix n n R)) := by
    rw [← mul_kronecker_mul, one_mul, mul_one]
  rw [hkron, ← Matrix.mul_assoc, partialTraceRight_mul_kronecker_one]

/-- Commutator factorization under the right partial trace:
`Tr₂ [A, ρ ⊗ₖ σ] = Tr₂ (A * (1 ⊗ₖ σ)) * ρ - ρ * Tr₂ ((1 ⊗ₖ σ) * A)`. -/
theorem partialTraceRight_commutator_kronecker [CommRing R] [DecidableEq m]
    (A : Matrix (m × n) (m × n) R) (ρ : Matrix m m R) (σ : Matrix n n R) :
    partialTraceRight (A * (ρ ⊗ₖ σ) - (ρ ⊗ₖ σ) * A) =
      partialTraceRight (A * ((1 : Matrix m m R) ⊗ₖ σ)) * ρ -
        ρ * partialTraceRight (((1 : Matrix m m R) ⊗ₖ σ) * A) := by
  rw [sub_eq_add_neg, partialTraceRight_add, ← neg_one_smul R ((ρ ⊗ₖ σ) * A),
    partialTraceRight_smul, neg_one_smul, ← sub_eq_add_neg, partialTraceRight_mul_kronecker,
    partialTraceRight_kronecker_mul_kronecker]

end PartialTraceIdentities

/-! ### 4. Commutator, rank-one, Kronecker, and partial-trace norm bounds -/

section TraceNormBounds

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n]

private theorem kronecker_mem_unitaryGroup [DecidableEq m] [DecidableEq n] [RCLike 𝕜]
    {U : Matrix m m 𝕜} {V : Matrix n n 𝕜} (hU : U ∈ unitaryGroup m 𝕜)
    (hV : V ∈ unitaryGroup n 𝕜) : U ⊗ₖ V ∈ unitaryGroup (m × n) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU,
    Unitary.mul_star_self_of_mem hV, one_kronecker_one]

private theorem l2OpNorm_le_one_of_unitary [DecidableEq m] [RCLike 𝕜]
    {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private theorem l2OpNorm_submatrix_equiv_le {γ δ 𝕜 : Type*} [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [RCLike 𝕜] (f : γ ≃ δ) (M : Matrix δ δ 𝕜) :
    ‖M.submatrix f f‖ ≤ ‖M‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  change ‖toEuclideanLin (M.submatrix f f) x‖ ≤ ‖M‖ * ‖x‖
  let y : EuclideanSpace 𝕜 δ := WithLp.toLp 2 fun j ↦ x (f.symm j)
  have hy : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp f.symm fun j ↦ ‖x j‖ ^ 2
  have hvec : ‖toEuclideanLin (M.submatrix f f) x‖ = ‖toEuclideanLin M y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have hentry (i : γ) :
        (toEuclideanLin (M.submatrix f f) x) i = (toEuclideanLin M y) (f i) := by
      simp only [toLpLin_apply, submatrix_apply, mulVec, dotProduct, y, WithLp.ofLp_toLp]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (Equiv.sum_comp f fun j' ↦ M (f i) j' * x (f.symm j'))
      rw [Equiv.symm_apply_apply]
    simp_rw [hentry]
    exact Equiv.sum_comp f fun i ↦ ‖(toEuclideanLin M y) i‖ ^ 2
  rw [hvec, ← hy]
  exact M.l2_opNorm_mulVec y

private theorem l2OpNorm_submatrix_equiv {α β 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [RCLike 𝕜] (e : α ≃ β) (A : Matrix β β 𝕜) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  refine le_antisymm (l2OpNorm_submatrix_equiv_le e A) ?_
  have hle2 := l2OpNorm_submatrix_equiv_le e.symm (A.submatrix e e)
  have hback : (A.submatrix e e).submatrix e.symm e.symm = A := by ext i j; simp
  rwa [hback] at hle2

/-- **Commutator trace-norm bound**: `‖[B, ρ]‖₁ ≤ 2 ‖B‖_op ‖ρ‖₁`. -/
theorem traceNorm_commutator_le [DecidableEq m] (B ρ : Matrix m m ℂ) :
    (B * ρ - ρ * B).traceNorm ≤ 2 * ‖B‖ * ρ.traceNorm := by
  calc (B * ρ - ρ * B).traceNorm
      = (B * ρ + -(ρ * B)).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ (B * ρ).traceNorm + (-(ρ * B)).traceNorm := traceNorm_add_le _ _
    _ = (B * ρ).traceNorm + (ρ * B).traceNorm := by rw [traceNorm_neg]
    _ ≤ ‖B‖ * ρ.traceNorm + ρ.traceNorm * ‖B‖ :=
        add_le_add (traceNorm_mul_le_l2OpNorm_mul_traceNorm B ρ)
          (traceNorm_mul_le_traceNorm_mul_l2OpNorm ρ B)
    _ = 2 * ‖B‖ * ρ.traceNorm := by ring

/-- **Rank-one outer-product trace norm**:
`‖u vᴴ‖₁ = √(∑ i, ‖u i‖²) * √(∑ j, ‖v j‖²)`. -/
theorem traceNorm_pureVecOuter [RCLike 𝕜] (u : m → 𝕜) (v : n → 𝕜) :
    (Matrix.of fun i j ↦ u i * star (v j)).traceNorm =
      √(∑ i : m, ‖u i‖ ^ 2) * √(∑ j : n, ‖v j‖ ^ 2) := by
  classical
  let M : Matrix m n 𝕜 := Matrix.of fun i j ↦ u i * star (v j)
  have hhs : M.hsNorm = √(∑ i : m, ‖u i‖ ^ 2) * √(∑ j : n, ‖v j‖ ^ 2) := by
    rw [hsNorm_apply, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [M, mul_pow]
  rw [← hhs]
  refine le_antisymm ?_ (hsNorm_le_traceNorm M)
  have hrange : LinearMap.range (toEuclideanLin M) ≤
      Submodule.span 𝕜 ({WithLp.toLp 2 u} : Set (EuclideanSpace 𝕜 m)) := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ j : n, star (v j) * x j, ?_⟩
    ext i
    simp only [M, toLpLin_apply, mulVec, dotProduct, of_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrk : Module.finrank 𝕜 (LinearMap.range (toEuclideanLin M)) ≤ 1 :=
    (Submodule.finrank_mono hrange).trans (finrank_span_le_card _)
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn | hn
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
    simp [M, Subsingleton.elim M 0]
  · have htr : M.traceNorm = (toEuclideanLin M).singularValues 0 := by
      rw [traceNorm_eq_sum_singularValues]
      refine Finset.sum_eq_single (⟨0, hn⟩ : Fin (Fintype.card n)) (fun k _ hk ↦ ?_)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
      have hkpos : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
      exact (toEuclideanLin M).singularValues_eq_zero_iff_le_finrank_range.mpr (hrk.trans hkpos)
    exact htr ▸ (singularValues_toEuclideanLin_le_l2OpNorm M ⟨0, hn⟩).trans (l2OpNorm_le_hsNorm M)

/-- **Rank-one pure-state density trace norm**: `‖|ψ⟩⟨ψ|‖₁ = ‖ψ‖²`. -/
theorem traceNorm_pureStateDensity [RCLike 𝕜] (ψ : EuclideanSpace 𝕜 m) :
    (pureStateDensity ψ).traceNorm = ‖ψ‖ ^ 2 := by
  rw [(pureStateDensity_posSemidef ψ).traceNorm_eq_re_trace, trace_pureStateDensity,
    RCLike.ofReal_re]

/-- **Multiplicativity of the trace norm under Kronecker products**:
`‖X ⊗ₖ Y‖₁ = ‖X‖₁ * ‖Y‖₁`. -/
theorem traceNorm_kronecker [RCLike 𝕜] (X : Matrix m m 𝕜) (Y : Matrix n n 𝕜) :
    (X ⊗ₖ Y).traceNorm = X.traceNorm * Y.traceNorm := by
  let e₁ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let e₂ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hsub : (X ⊗ₖ Y).submatrix (Equiv.prodCongr e₁.symm e₂.symm)
      (Equiv.prodCongr e₁.symm e₂.symm) =
      (X.submatrix e₁.symm e₁.symm) ⊗ₖ (Y.submatrix e₂.symm e₂.symm) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl
  rw [← traceNorm_submatrix_equiv (Equiv.prodCongr e₁.symm e₂.symm)
    (Equiv.prodCongr e₁.symm e₂.symm) (X ⊗ₖ Y), hsub,
    ← traceNorm_submatrix_equiv e₁.symm e₁.symm X, ← traceNorm_submatrix_equiv e₂.symm e₂.symm Y]
  obtain ⟨U₁, V₁, hX₀⟩ := exists_unitary_mul_diagonal_mul_unitary (X.submatrix e₁.symm e₁.symm)
  obtain ⟨U₂, V₂, hY₀⟩ := exists_unitary_mul_diagonal_mul_unitary (Y.submatrix e₂.symm e₂.symm)
  let D₁ := diagonal fun i : Fin (Fintype.card m) ↦
    ((toEuclideanLin (X.submatrix e₁.symm e₁.symm)).singularValues i : 𝕜)
  let D₂ := diagonal fun j : Fin (Fintype.card n) ↦
    ((toEuclideanLin (Y.submatrix e₂.symm e₂.symm)).singularValues j : 𝕜)
  let U : unitaryGroup (Fin (Fintype.card m) × Fin (Fintype.card n)) 𝕜 :=
    ⟨_, kronecker_mem_unitaryGroup U₁.2 U₂.2⟩
  let V : unitaryGroup (Fin (Fintype.card m) × Fin (Fintype.card n)) 𝕜 :=
    ⟨_, kronecker_mem_unitaryGroup V₁.2 V₂.2⟩
  have hXY : (X.submatrix e₁.symm e₁.symm) ⊗ₖ (Y.submatrix e₂.symm e₂.symm) =
      (U : Matrix _ _ 𝕜) * (D₁ ⊗ₖ D₂) * (V : Matrix _ _ 𝕜) := by
    conv_lhs => rw [hX₀, hY₀]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  rw [hXY, traceNorm_mul_unitary, traceNorm_unitary_mul, diagonal_kronecker_diagonal,
    traceNorm_diagonal, Fintype.sum_prod_type]
  simp_rw [norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg ((toEuclideanLin (X.submatrix e₁.symm e₁.symm)).singularValues_nonneg _),
    abs_of_nonneg ((toEuclideanLin (Y.submatrix e₂.symm e₂.symm)).singularValues_nonneg _),
    ← Finset.sum_mul_sum, ← traceNorm_eq_sum_singularValues_fin]

omit [Fintype m] [Fintype n] in
private theorem partialTraceRight_sum {R α β : Type*} [AddCommMonoid R] [Fintype β]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix (α × β) (α × β) R) :
    partialTraceRight (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceRight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, partialTraceRight_add, ih]

private theorem kronecker_sum_right {R α β γ : Type*} [Semiring R] (A : Matrix α β R)
    {ι : Type*} (s : Finset ι) (B : ι → Matrix γ γ R) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kronecker_add, ih]

private theorem one_kronecker_mul {R α β : Type*} [CommSemiring R] [Fintype α] [DecidableEq α]
    [Fintype β] (A B : Matrix β β R) :
    (1 : Matrix α α R) ⊗ₖ (A * B) = ((1 : Matrix α α R) ⊗ₖ A) * ((1 : Matrix α α R) ⊗ₖ B) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

private theorem row_norm_sq_eq_one_of_unitary {N : ℕ} (V : unitaryGroup (Fin N) ℂ) (k : Fin N) :
    ∑ r : Fin N, ‖(V : Matrix (Fin N) (Fin N) ℂ) k r‖ ^ 2 = 1 := by
  have hii : ((V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) k k = 1 := by
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.2, one_apply_eq]
  have hre := congrArg RCLike.re hii
  rw [RCLike.one_re, Matrix.mul_apply, map_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private theorem l2OpNorm_partialTraceRight_one_kronecker_mul_le_fin [DecidableEq m]
    {N : ℕ} (A : Matrix (m × Fin N) (m × Fin N) ℂ) (δ : Matrix (Fin N) (Fin N) ℂ) :
    ‖partialTraceRight (A * ((1 : Matrix m m ℂ) ⊗ₖ δ))‖ ≤ ‖A‖ * δ.traceNorm := by
  obtain ⟨U, V, hδ⟩ := exists_unitary_mul_diagonal_mul_unitary δ
  let σ : Fin N → ℝ := fun k ↦ (toEuclideanLin δ).singularValues k
  have hdiag : diagonal (fun k : Fin N ↦ (σ k : ℂ)) =
      ∑ k : Fin N, (σ k : ℂ) • single k k (1 : ℂ) := by
    ext i j
    simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp
    · simp only [hij, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hik : k = i <;> by_cases hjk : k = j <;> simp_all
  let A₁ : Matrix (m × Fin N) (m × Fin N) ℂ :=
    A * ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix (Fin N) (Fin N) ℂ))
  let M_k : Fin N → Matrix m m ℂ := fun k ↦
    partialTraceRight (A₁ * ((1 : Matrix m m ℂ) ⊗ₖ single k k 1) *
      ((1 : Matrix m m ℂ) ⊗ₖ (V : Matrix (Fin N) (Fin N) ℂ)))
  have hM_eq : partialTraceRight (A * ((1 : Matrix m m ℂ) ⊗ₖ δ)) =
      ∑ k : Fin N, (σ k : ℂ) • M_k k := by
    have hδ' : δ = (U : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun k ↦ (σ k : ℂ)) *
        (V : Matrix (Fin N) (Fin N) ℂ) := hδ
    rw [hδ', hdiag]
    simp only [kronecker_sum_right, kronecker_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_sum, partialTraceRight_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hkron3 : (1 : Matrix m m ℂ) ⊗ₖ
        ((U : Matrix (Fin N) (Fin N) ℂ) * single k k 1 * (V : Matrix (Fin N) (Fin N) ℂ)) =
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix (Fin N) (Fin N) ℂ)) *
          ((1 : Matrix m m ℂ) ⊗ₖ single k k 1) *
          ((1 : Matrix m m ℂ) ⊗ₖ (V : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rw [hkron3]
    simp only [M_k, A₁, Matrix.mul_assoc]
  have hA1_norm : ‖A₁‖ ≤ ‖A‖ := by
    have hU1 : ‖(1 : Matrix m m ℂ) ⊗ₖ (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 :=
      l2OpNorm_le_one_of_unitary (kronecker_mem_unitaryGroup (1 : unitaryGroup m ℂ).2 U.2)
    exact (l2_opNorm_mul A _).trans
      ((mul_le_mul_of_nonneg_left hU1 (norm_nonneg A)).trans_eq (mul_one _))
  have hMk_entry (k : Fin N) (i j : m) :
      M_k k i j = ∑ r : Fin N, A₁ (i, r) (j, k) * (V : Matrix (Fin N) (Fin N) ℂ) k r := by
    dsimp only [M_k]; rw [Matrix.mul_assoc, ← one_kronecker_mul]
    simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine (Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_)
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))).trans ?_
    · rw [ite_eq_right (fun h ↦ False.elim (ha h)), zero_mul, mul_zero]
    refine (Finset.sum_eq_single k (fun b _ hb ↦ ?_)
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
    · have hzero : ∑ x : Fin N, single k k (1 : ℂ) b x *
          (V : Matrix (Fin N) (Fin N) ℂ) x r = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [single_apply, ite_eq_right (fun h : k = b ∧ k = x ↦ False.elim (hb h.1.symm)),
            zero_mul]
      rw [hzero, mul_zero, mul_zero]
    · have hone : ∑ x : Fin N, single k k (1 : ℂ) k x *
          (V : Matrix (Fin N) (Fin N) ℂ) x r = (V : Matrix (Fin N) (Fin N) ℂ) k r := by
        refine (Finset.sum_eq_single k (fun x _ hx ↦ ?_)
          (fun hk ↦ False.elim (hk (Finset.mem_univ k)))).trans ?_
        · rw [single_apply, ite_eq_right (fun h : k = k ∧ k = x ↦ False.elim (hx h.2.symm)),
            zero_mul]
        · rw [single_apply, ite_eq_left (⟨rfl, rfl⟩ : k = k ∧ k = k), one_mul]
      have hterm : ((if j = j then (1 : ℂ) else 0) *
          ∑ x : Fin N, single k k (1 : ℂ) k x * (V : Matrix (Fin N) (Fin N) ℂ) x r) =
          (V : Matrix (Fin N) (Fin N) ℂ) k r := by
        rw [ite_eq_left (rfl : j = j), one_mul, hone]
      exact congrArg (A₁ (i, r) (j, k) * ·) hterm
  have hMk_norm (k : Fin N) : ‖M_k k‖ ≤ ‖A₁‖ := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A₁) fun x ↦ ?_
    let w : EuclideanSpace ℂ (m × Fin N) :=
      WithLp.toLp 2 fun p : m × Fin N ↦ if p.2 = k then x p.1 else 0
    have hw_norm : ‖w‖ = ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg w) (norm_nonneg x), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦
        Finset.sum_eq_single k (fun b _ hb ↦ by simp [w, hb])
          (fun hk ↦ False.elim (hk (Finset.mem_univ k))) |>.trans (by simp [w])
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A₁) (norm_nonneg x))]
    have hvec : ‖toEuclideanCLM (𝕜 := ℂ) (M_k k) x‖ ^ 2 ≤ ‖(toEuclideanLin A₁) w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have happ : (toEuclideanCLM (𝕜 := ℂ) (M_k k) x) i =
          ∑ r : Fin N, (V : Matrix (Fin N) (Fin N) ℂ) k r * (toEuclideanLin A₁ w) (i, r) := by
        simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, hMk_entry, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb])
          (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
        simp only [↓reduceIte]
        ring
      rw [happ]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r : Fin N ↦ ‖(V : Matrix (Fin N) (Fin N) ℂ) k r‖)
        (fun r : Fin N ↦ ‖(toEuclideanLin A₁ w) (i, r)‖)
      rw [row_norm_sq_eq_one_of_unitary V k, one_mul] at hcs
      have htri : ‖∑ r : Fin N, (V : Matrix (Fin N) (Fin N) ℂ) k r *
              (toEuclideanLin A₁ w) (i, r)‖ ≤
          ∑ r : Fin N, ‖(V : Matrix (Fin N) (Fin N) ℂ) k r‖ *
              ‖(toEuclideanLin A₁ w) (i, r)‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ
          fun r : Fin N ↦ (V : Matrix (Fin N) (Fin N) ℂ) k r * (toEuclideanLin A₁ w) (i, r)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    calc ‖toEuclideanCLM (𝕜 := ℂ) (M_k k) x‖ ^ 2
        ≤ ‖(toEuclideanLin A₁) w‖ ^ 2 := hvec
      _ ≤ (‖A₁‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A₁.l2_opNorm_mulVec w) 2
      _ = (‖A₁‖ * ‖x‖) ^ 2 := by rw [hw_norm]
  rw [hM_eq]
  calc ‖∑ k : Fin N, (σ k : ℂ) • M_k k‖
      ≤ ∑ k : Fin N, ‖(σ k : ℂ) • M_k k‖ := norm_sum_le _ _
    _ = ∑ k : Fin N, σ k * ‖M_k k‖ := Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ((toEuclideanLin δ).singularValues_nonneg k)]
    _ ≤ ∑ k : Fin N, σ k * ‖A‖ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ((hMk_norm k).trans hA1_norm)
          ((toEuclideanLin δ).singularValues_nonneg k)
    _ = (∑ k : Fin N, σ k) * ‖A‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖A‖ * δ.traceNorm := by rw [← traceNorm_eq_sum_singularValues_fin, mul_comm]

/-- **Partial-trace operator-norm bound**:
`‖Tr₂ (A * (1 ⊗ₖ δ))‖_op ≤ ‖A‖_op * ‖δ‖₁`. -/
theorem l2OpNorm_partialTraceRight_one_kronecker_mul_le [DecidableEq m] [DecidableEq n]
    (A : Matrix (m × n) (m × n) ℂ) (δ : Matrix n n ℂ) :
    ‖partialTraceRight (A * ((1 : Matrix m m ℂ) ⊗ₖ δ))‖ ≤ ‖A‖ * δ.traceNorm := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let p : (m × Fin (Fintype.card n)) ≃ (m × n) := Equiv.prodCongr (Equiv.refl m) e.symm
  let A₀ := A.submatrix p p
  let δ₀ := δ.submatrix e.symm e.symm
  have hkron_sub : ((1 : Matrix m m ℂ) ⊗ₖ δ₀) = ((1 : Matrix m m ℂ) ⊗ₖ δ).submatrix p p := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [δ₀, p, kroneckerMap_apply, Matrix.one_apply]
  have hmul_sub : A₀ * ((1 : Matrix m m ℂ) ⊗ₖ δ₀) =
      (A * ((1 : Matrix m m ℂ) ⊗ₖ δ)).submatrix p p := by rw [hkron_sub, submatrix_mul_equiv]
  have hpt : partialTraceRight (A₀ * ((1 : Matrix m m ℂ) ⊗ₖ δ₀)) =
      partialTraceRight (A * ((1 : Matrix m m ℂ) ⊗ₖ δ)) := by
    rw [hmul_sub]; ext i j
    simp only [partialTraceRight_apply, submatrix_apply, p, Equiv.prodCongr_apply, Equiv.coe_refl]
    exact Equiv.sum_comp e.symm fun k ↦ (A * ((1 : Matrix m m ℂ) ⊗ₖ δ)) (i, k) (j, k)
  rw [← hpt, ← l2OpNorm_submatrix_equiv p A, ← traceNorm_submatrix_equiv e.symm e.symm δ]
  exact l2OpNorm_partialTraceRight_one_kronecker_mul_le_fin A₀ δ₀

/-- **Trace-norm contractivity of the right partial trace**:
`‖Tr₂ Y‖₁ ≤ ‖Y‖₁`. -/
theorem traceNorm_partialTraceRight_le (Y : Matrix (m × n) (m × n) ℂ) :
    Y.partialTraceRight.traceNorm ≤ Y.traceNorm := by
  classical
  obtain ⟨P, hP, hPZ⟩ := exists_unitary_mul_posSemidef Y.partialTraceRight
  have hP1 : ‖P ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ 1 :=
    l2OpNorm_le_one_of_unitary (kronecker_mem_unitaryGroup hP (1 : unitaryGroup n ℂ).2)
  calc Y.partialTraceRight.traceNorm
      = (P * Y.partialTraceRight).traceNorm := (traceNorm_unitary_mul ⟨P, hP⟩ _).symm
    _ = ((P * Y.partialTraceRight).trace).re := hPZ.traceNorm_eq_re_trace
    _ ≤ ‖(P * Y.partialTraceRight).trace‖ := Complex.re_le_norm _
    _ = ‖((P ⊗ₖ (1 : Matrix n n ℂ)) * Y).trace‖ := by rw [trace_mul_partialTraceRight]
    _ ≤ ‖P ⊗ₖ (1 : Matrix n n ℂ)‖ * Y.traceNorm := norm_trace_mul_le_l2OpNorm_mul_traceNorm _ _
    _ ≤ 1 * Y.traceNorm := mul_le_mul_of_nonneg_right hP1 Y.traceNorm_nonneg
    _ = Y.traceNorm := one_mul _

/-- **Trace-norm contractivity of the left partial trace**:
`‖Tr₁ Y‖₁ ≤ ‖Y‖₁`. -/
theorem traceNorm_partialTraceLeft_le (Y : Matrix (m × n) (m × n) ℂ) :
    Y.partialTraceLeft.traceNorm ≤ Y.traceNorm := by
  classical
  obtain ⟨P, hP, hPZ⟩ := exists_unitary_mul_posSemidef Y.partialTraceLeft
  have h1P : ‖(1 : Matrix m m ℂ) ⊗ₖ P‖ ≤ 1 :=
    l2OpNorm_le_one_of_unitary (kronecker_mem_unitaryGroup (1 : unitaryGroup m ℂ).2 hP)
  calc Y.partialTraceLeft.traceNorm
      = (P * Y.partialTraceLeft).traceNorm := (traceNorm_unitary_mul ⟨P, hP⟩ _).symm
    _ = ((P * Y.partialTraceLeft).trace).re := hPZ.traceNorm_eq_re_trace
    _ ≤ ‖(P * Y.partialTraceLeft).trace‖ := Complex.re_le_norm _
    _ = ‖(((1 : Matrix m m ℂ) ⊗ₖ P) * Y).trace‖ := by rw [trace_mul_partialTraceLeft]
    _ ≤ ‖(1 : Matrix m m ℂ) ⊗ₖ P‖ * Y.traceNorm := norm_trace_mul_le_l2OpNorm_mul_traceNorm _ _
    _ ≤ 1 * Y.traceNorm := mul_le_mul_of_nonneg_right h1P Y.traceNorm_nonneg
    _ = Y.traceNorm := one_mul _

end TraceNormBounds

/-! ### 5. Concrete `2 × 2` benchmarks and strict-inequality separation witnesses -/

section Witnesses

/-- Equality witness on a rank-one projector `P = |e₀⟩⟨e₀|` in `Matrix (Fin 2) (Fin 2) ℂ`:
`‖P‖ = P.hsNorm = P.traceNorm = 1`. -/
theorem l2OpNorm_eq_hsNorm_pureVecDensity_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℂ := pureVecDensity ![(1 : ℂ), 0]
    P.IsHermitian ∧ P * P = P ∧
      ‖P‖ = P.hsNorm ∧ P.hsNorm = P.traceNorm ∧ P.hsNorm = 1 := by
  intro P
  have hhs : P.hsNorm = 1 := by simp [P, hsNorm_apply, Fin.sum_univ_two]
  have htr : P.traceNorm = 1 := by
    have htr' := traceNorm_pureVecOuter ![(1 : ℂ), 0] ![(1 : ℂ), 0]
    have hPeq : P = Matrix.of fun i j : Fin 2 ↦ ![(1 : ℂ), 0] i * star (![(1 : ℂ), 0] j) :=
      rfl
    rw [hPeq, htr']; simp [Fin.sum_univ_two]
  have hop : ‖P‖ = 1 := by
    refine le_antisymm ((l2OpNorm_le_hsNorm P).trans_eq hhs) ?_
    simpa [P] using norm_apply_le_l2_opNorm P 0 0
  exact ⟨pureVecDensity_isHermitian _,
    pureVecDensity_mul_self_of_norm_eq_one (by simp [Fin.sum_univ_two]),
    hop.trans hhs.symm, hhs.trans htr.symm, hhs⟩

/-- Strict Schatten norm separation witness on the `2 × 2` identity matrix:
`‖I₂‖ < I₂.hsNorm < I₂.traceNorm` for `I₂ = (1 : Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem l2OpNorm_lt_hsNorm_lt_traceNorm_one_fin_two :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ < (1 : Matrix (Fin 2) (Fin 2) ℂ).hsNorm ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ).hsNorm < (1 : Matrix (Fin 2) (Fin 2) ℂ).traceNorm := by
  have hop : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_const (ι := Fin 2) (1 : ℂ)).trans norm_one
  have hhs : (1 : Matrix (Fin 2) (Fin 2) ℂ).hsNorm = √2 := by
    rw [hsNorm_def, conjTranspose_one, Matrix.mul_one, trace_one]
    norm_num
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℂ).traceNorm = 2 := by
    rw [traceNorm_one, Fintype.card_fin]; norm_num
  rw [hop, hhs, htr]
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Strict partial-trace contraction witness on `Fin 2 × Fin 2`: for the rank-one off-diagonal
matrix `Y = |e_{(0,0)}⟩⟨e_{(0,1)}|`, `Y.partialTraceRight.traceNorm = 0 < 1 = Y.traceNorm`. -/
theorem traceNorm_partialTraceRight_lt_fin_two :
    let u : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else 0
    let v : Fin 2 × Fin 2 → ℂ := fun q ↦ if q = (0, 1) then 1 else 0
    let Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun p q ↦ u p * star (v q)
    Y.partialTraceRight.traceNorm < Y.traceNorm := by
  intro u v Y
  have hpt : Y.partialTraceRight = 0 := by ext i j; simp [Y, u, v, partialTraceRight_apply]
  have htr : Y.traceNorm = 1 := by
    rw [traceNorm_pureVecOuter u v]
    simp [u, v, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hpt, traceNorm_zero, htr]; norm_num

end Witnesses

end Matrix
