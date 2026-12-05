module

public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import PaperLib.Statistics.Asymptotic.FrechetAntimean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Veronese–Whitney Embedding and Spectral Projections on Complex Projective Space

This module develops the real Hilbert space of complex Hermitian matrices, Kent's real
orthonormal family, the Veronese–Whitney rank-one orthogonal projector embedding of complex
projective space `TauCeti.ComplexProjectiveSpace q`, and the Rayleigh–Ritz spectral
characterization of Veronese–Whitney Fréchet means, antimeans, and α-nonfocal Hermitian
matrices (those with a simple smallest eigenvalue).

## Main declarations

- **Real Hilbert space of Hermitian matrices**:
  `ProbabilityTheory.HermitianMatrix`, `ProbabilityTheory.HermitianMatrix.unitaryConj`,
  `ProbabilityTheory.HermitianMatrix.norm_unitaryConj`, `ProbabilityTheory.kentBasisDiag`,
  `ProbabilityTheory.kentBasisSym`, `ProbabilityTheory.kentBasisSkew`,
  `ProbabilityTheory.inner_unitaryConj_kentBasisDiag`,
  `ProbabilityTheory.inner_unitaryConj_kentBasisSym`,
  `ProbabilityTheory.inner_unitaryConj_kentBasisSkew`.
- **Veronese–Whitney embedding**:
  `ProbabilityTheory.veroneseWhitneyEmbed`, `ProbabilityTheory.veroneseWhitneyEmbed_mk`,
  `ProbabilityTheory.veroneseWhitneyEmbed_mul_self`,
  `ProbabilityTheory.trace_veroneseWhitneyEmbed`, `ProbabilityTheory.norm_veroneseWhitneyEmbed`,
  `ProbabilityTheory.norm_veroneseWhitneyEmbed_sub_sq`,
  `ProbabilityTheory.veroneseWhitneyEmbed_injective`,
  `ProbabilityTheory.continuous_veroneseWhitneyEmbed`,
  `ProbabilityTheory.isClosedEmbedding_veroneseWhitneyEmbed`,
  `ProbabilityTheory.veroneseWhitneyEmbed_unitary_equivariant`,
  `ProbabilityTheory.veroneseWhitneyEmbed_specialUnitary_equivariant`.
- **Rayleigh–Ritz spectral characterization**:
  `ProbabilityTheory.norm_sub_veroneseWhitneyEmbed_mk_sq`,
  `ProbabilityTheory.minEigenvalue_le_re_dotProduct_mulVec`,
  `ProbabilityTheory.re_dotProduct_mulVec_le_maxEigenvalue`,
  `ProbabilityTheory.mem_farthestProjSet_veroneseWhitneyEmbed_iff`,
  `ProbabilityTheory.isAlphaNonfocal_veroneseWhitneyEmbed_iff`,
  `ProbabilityTheory.farthestProj_veroneseWhitneyEmbed_eq_mk_of_mem_minEigenspace`,
  `ProbabilityTheory.mem_nearestProjSet_veroneseWhitneyEmbed_iff`,
  `ProbabilityTheory.isNonfocal_veroneseWhitneyEmbed_iff`,
  `ProbabilityTheory.nearestProj_veroneseWhitneyEmbed_eq_mk`.
-/

@[expose] public section

open Matrix Metric Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Real Hilbert Space of Complex Hermitian Matrices and Kent's Orthonormal Basis -/

section HermitianSpace

/-- The real vector space of `(q + 1) × (q + 1)` complex Hermitian matrices. -/
@[ext]
structure HermitianMatrix (q : ℕ) where
  /-- The underlying `(q + 1) × (q + 1)` complex matrix. -/
  val : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ
  /-- The Hermiticity condition `valᴴ = val`. -/
  isHermitian : val.IsHermitian

namespace HermitianMatrix

variable {q : ℕ}

/-- Auxiliary additive commutative group structure on `HermitianMatrix q`. -/
@[instance_reducible]
def addCommGroupAux (q : ℕ) : AddCommGroup (HermitianMatrix q) where
  zero := ⟨0, Matrix.isHermitian_zero⟩
  add A B := ⟨A.val + B.val, A.isHermitian.add B.isHermitian⟩
  neg A := ⟨-A.val, A.isHermitian.neg⟩
  sub A B := ⟨A.val - B.val, A.isHermitian.sub B.isHermitian⟩
  nsmul n A := ⟨n • A.val, by rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, A.isHermitian.eq]⟩
  zsmul n A := ⟨n • A.val, by rw [Matrix.IsHermitian, Matrix.conjTranspose_zsmul, A.isHermitian.eq]⟩
  add_assoc A B C := HermitianMatrix.ext (add_assoc _ _ _)
  zero_add A := HermitianMatrix.ext (zero_add _)
  add_zero A := HermitianMatrix.ext (add_zero _)
  neg_add_cancel A := HermitianMatrix.ext (neg_add_cancel _)
  add_comm A B := HermitianMatrix.ext (add_comm _ _)
  sub_eq_add_neg A B := HermitianMatrix.ext (sub_eq_add_neg _ _)
  nsmul_zero A := HermitianMatrix.ext (zero_nsmul _)
  nsmul_succ n A := HermitianMatrix.ext (succ_nsmul _ _)
  zsmul_zero' A := HermitianMatrix.ext (zero_zsmul _)
  zsmul_succ' n A := HermitianMatrix.ext (SubNegMonoid.zsmul_succ' n A.val)
  zsmul_neg' n A := HermitianMatrix.ext (SubNegMonoid.zsmul_neg' n A.val)

/-- Auxiliary real scalar multiplication on `HermitianMatrix q`. -/
@[instance_reducible]
def smulRealAux (q : ℕ) : SMul ℝ (HermitianMatrix q) :=
  ⟨fun r A ↦ ⟨(r : ℂ) • A.val, A.isHermitian.smul (by simp [IsSelfAdjoint])⟩⟩

/-- Auxiliary real module structure on `HermitianMatrix q`. -/
@[instance_reducible]
def moduleRealAux (q : ℕ) :
    @Module ℝ (HermitianMatrix q) _ (addCommGroupAux q).toAddCommMonoid :=
  let _ : AddCommGroup (HermitianMatrix q) := addCommGroupAux q
  let _ : SMul ℝ (HermitianMatrix q) := smulRealAux q
  { smul := (smulRealAux q).smul
    one_smul := fun A ↦ HermitianMatrix.ext (by
      change ((1 : ℝ) : ℂ) • A.val = A.val; simp)
    mul_smul := fun r s A ↦ HermitianMatrix.ext (by
      change (((r * s : ℝ) : ℂ)) • A.val = ((r : ℂ) • ((s : ℂ) • A.val))
      simp [mul_smul])
    smul_zero := fun r ↦ HermitianMatrix.ext (by
      change ((r : ℂ) • (0 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ)) = 0; simp)
    smul_add := fun r A B ↦ HermitianMatrix.ext (by
      change ((r : ℂ) • (A.val + B.val)) = (r : ℂ) • A.val + (r : ℂ) • B.val
      simp [smul_add])
    add_smul := fun r s A ↦ HermitianMatrix.ext (by
      change (((r + s : ℝ) : ℂ)) • A.val = (r : ℂ) • A.val + (s : ℂ) • A.val
      simp [add_smul])
    zero_smul := fun A ↦ HermitianMatrix.ext (by
      change ((0 : ℝ) : ℂ) • A.val = 0; simp) }

/-- Auxiliary real inner-product core on `HermitianMatrix q` via `Re tr(A B)`. -/
@[instance_reducible]
noncomputable def innerCore (q : ℕ) :
    @InnerProductSpace.Core ℝ (HermitianMatrix q) _ (addCommGroupAux q) (moduleRealAux q) :=
  let _ : AddCommGroup (HermitianMatrix q) := addCommGroupAux q
  let _ : Module ℝ (HermitianMatrix q) := moduleRealAux q
  { inner := fun A B ↦ RCLike.re (A.val * B.val).trace
    conj_inner_symm := fun A B ↦ by
      simp only [starRingEnd_apply, star_trivial]
      have htr : (A.val * B.val).trace = star (B.val * A.val).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.isHermitian.eq,
          B.isHermitian.eq]
      rw [htr]; simp [RCLike.star_def]
    re_inner_nonneg := fun A ↦ by
      have hmul : A.val * A.val = A.valᴴ * A.val := by rw [A.isHermitian.eq]
      rw [hmul]; exact Matrix.re_trace_conjTranspose_mul_self_nonneg A.val
    definite := fun A h ↦ by
      have hmul : A.val * A.val = A.valᴴ * A.val := by rw [A.isHermitian.eq]
      rw [hmul, Matrix.re_trace_conjTranspose_mul_self_eq_zero_iff] at h
      exact HermitianMatrix.ext h
    add_left := fun A B C ↦ by
      change RCLike.re ((A.val + B.val) * C.val).trace =
        RCLike.re (A.val * C.val).trace + RCLike.re (B.val * C.val).trace
      simp [Matrix.add_mul, Matrix.trace_add, map_add]
    smul_left := fun A B r ↦ by
      change RCLike.re (((r : ℂ) • A.val) * B.val).trace =
        starRingEnd ℝ r * RCLike.re (A.val * B.val).trace
      simp [Algebra.smul_mul_assoc, Matrix.trace_smul] }

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HermitianMatrix q) :=
  let _ := addCommGroupAux q; let _ := moduleRealAux q; (innerCore q).toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (HermitianMatrix q) :=
  let _ := addCommGroupAux q; let _ := moduleRealAux q
  InnerProductSpace.ofCore (innerCore q).toCore

@[simp, grind =] theorem zero_val : (0 : HermitianMatrix q).val = 0 := rfl

@[simp, grind =] theorem add_val (A B : HermitianMatrix q) : (A + B).val = A.val + B.val := rfl

@[simp, grind =] theorem neg_val (A : HermitianMatrix q) : (-A).val = -A.val := rfl

@[simp, grind =] theorem sub_val (A B : HermitianMatrix q) : (A - B).val = A.val - B.val := rfl

@[simp, grind =] theorem nsmul_val (n : ℕ) (A : HermitianMatrix q) : (n • A).val = n • A.val := rfl

@[simp, grind =] theorem zsmul_val (n : ℤ) (A : HermitianMatrix q) : (n • A).val = n • A.val := rfl

@[simp, grind =]
theorem smul_val (r : ℝ) (A : HermitianMatrix q) : (r • A).val = (r : ℂ) • A.val := rfl

/-- The real Hilbert space inner product on `HermitianMatrix q` is `re Tr(A B)`. -/
@[simp, grind =]
theorem inner_eq_re_trace_mul (A B : HermitianMatrix q) :
    ⟪A, B⟫_ℝ = RCLike.re (A.val * B.val).trace := rfl

/-- The squared Frobenius norm on `HermitianMatrix q` equals `re Tr(A²)`. -/
theorem norm_sq_eq_re_trace_mul_self (A : HermitianMatrix q) :
    ‖A‖ ^ 2 = RCLike.re (A.val * A.val).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_re_trace_mul]

/-- The squared norm on `HermitianMatrix q` equals the sum of squared entry norms. -/
theorem norm_sq_eq_sum_norm_sq (A : HermitianMatrix q) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A.val i j‖ ^ 2 := by
  rw [norm_sq_eq_re_trace_mul_self]
  have hmul : A.val * A.val = A.valᴴ * A.val := by rw [A.isHermitian.eq]
  rw [hmul, Matrix.re_trace_conjTranspose_mul_self_eq_sum]

/-- The injective `ℝ`-linear embedding of `HermitianMatrix q` into square complex matrices. -/
def toMatrixLinearMap (q : ℕ) :
    HermitianMatrix q →ₗ[ℝ] Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ where
  toFun A := A.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toMatrixLinearMap_apply (A : HermitianMatrix q) : toMatrixLinearMap q A = A.val := rfl

theorem toMatrixLinearMap_injective (q : ℕ) : Function.Injective (toMatrixLinearMap q) :=
  fun _ _ h ↦ HermitianMatrix.ext h

instance instFiniteDimensional : FiniteDimensional ℝ (HermitianMatrix q) :=
  FiniteDimensional.of_injective (toMatrixLinearMap q) (toMatrixLinearMap_injective q)

noncomputable instance instCompleteSpace : CompleteSpace (HermitianMatrix q) :=
  FiniteDimensional.completeSpace ℝ (HermitianMatrix q)

noncomputable instance instSecondCountableTopology :
    SecondCountableTopology (HermitianMatrix q) := by
  have : ProperSpace (HermitianMatrix q) := FiniteDimensional.proper ℝ (HermitianMatrix q)
  infer_instance

noncomputable instance instMeasurableSpace : MeasurableSpace (HermitianMatrix q) :=
  borel (HermitianMatrix q)

instance instBorelSpace : BorelSpace (HermitianMatrix q) := ⟨rfl⟩

/-- The `ℝ`-linear isometric embedding of `HermitianMatrix q` into complex matrices equipped with
the Frobenius norm. -/
noncomputable def toMatrixLinearIsometry (q : ℕ) :
    let _ : SeminormedAddCommGroup (Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :=
      Matrix.frobeniusSeminormedAddCommGroup
    HermitianMatrix q →ₗᵢ[ℝ] Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  let _ : SeminormedAddCommGroup (Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  { toLinearMap := toMatrixLinearMap q
    norm_map' A := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sq_eq_sum_norm_sq, Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp [Complex.normSq_eq_norm_sq] }

/-- Unitary conjugation `A ↦ U A Uᴴ` on complex Hermitian matrices. -/
def unitaryConj (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (A : HermitianMatrix q) :
    HermitianMatrix q where
  val := U.val * A.val * U.valᴴ
  isHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, A.isHermitian.eq, Matrix.mul_assoc]

@[simp, grind =]
theorem unitaryConj_val (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (A : HermitianMatrix q) :
    (unitaryConj U A).val = U.val * A.val * U.valᴴ := rfl

@[simp]
theorem unitaryConj_one (A : HermitianMatrix q) : unitaryConj 1 A = A := by ext; simp

theorem unitaryConj_mul (U V : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (A : HermitianMatrix q) :
    unitaryConj (U * V) A = unitaryConj U (unitaryConj V A) := by
  ext; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem unitaryConj_add (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (A B : HermitianMatrix q) :
    unitaryConj U (A + B) = unitaryConj U A + unitaryConj U B := by
  ext; simp [Matrix.mul_add, Matrix.add_mul]

theorem unitaryConj_smul (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (r : ℝ) (A : HermitianMatrix q) :
    unitaryConj U (r • A) = r • unitaryConj U A :=
  HermitianMatrix.ext (by simp [unitaryConj, smul_val])

/-- Unitary conjugation preserves the real Hilbert space inner product on `HermitianMatrix q`. -/
theorem inner_unitaryConj (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (A B : HermitianMatrix q) :
    ⟪unitaryConj U A, unitaryConj U B⟫_ℝ = ⟪A, B⟫_ℝ := by
  have hU : U.valᴴ * U.val = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  simp only [inner_eq_re_trace_mul, unitaryConj_val]
  have hmul : (U.val * A.val * U.valᴴ) * (U.val * B.val * U.valᴴ) =
      U.val * (A.val * B.val) * U.valᴴ := by
    calc (U.val * A.val * U.valᴴ) * (U.val * B.val * U.valᴴ)
        = U.val * A.val * (U.valᴴ * U.val) * B.val * U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * A.val * B.val * U.valᴴ := by rw [hU, Matrix.mul_one]
      _ = U.val * (A.val * B.val) * U.valᴴ := by simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Unitary conjugation is an isometry on `HermitianMatrix q`. -/
@[simp]
theorem norm_unitaryConj (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (A : HermitianMatrix q) :
    ‖unitaryConj U A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_unitaryConj]

/-- Unitary conjugation as a linear isometry equivalence of `HermitianMatrix q`. -/
noncomputable def unitaryConjLinearIsometryEquiv (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) :
    HermitianMatrix q ≃ₗᵢ[ℝ] HermitianMatrix q where
  toFun := unitaryConj U; invFun := unitaryConj U⁻¹
  left_inv A := by rw [← unitaryConj_mul, inv_mul_cancel, unitaryConj_one]
  right_inv A := by rw [← unitaryConj_mul, mul_inv_cancel, unitaryConj_one]
  map_add' := unitaryConj_add U; map_smul' := unitaryConj_smul U; norm_map' := norm_unitaryConj U

end HermitianMatrix

end HermitianSpace

section KentBasis

/-- Diagonal element `e_a e_a^*` of Kent's real orthonormal basis of `HermitianMatrix q`. -/
def kentBasisDiag (q : ℕ) (a : Fin (q + 1)) : HermitianMatrix q where
  val := Matrix.single a a 1
  isHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

@[simp, grind =]
theorem kentBasisDiag_val (q : ℕ) (a : Fin (q + 1)) :
    (kentBasisDiag q a).val = Matrix.single a a 1 := rfl

/-- Symmetric off-diagonal element `(1 / √2) (e_a e_b^* + e_b e_a^*)` of Kent's real orthonormal
basis of `HermitianMatrix q`. -/
noncomputable def kentBasisSym (q : ℕ) (a b : Fin (q + 1)) : HermitianMatrix q where
  val := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.single a b 1 + Matrix.single b a 1)
  isHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      map_add, apply_ite (starRingEnd ℂ), map_one, map_zero]
    simp only [and_comm, add_comm]

@[simp, grind =]
theorem kentBasisSym_val (q : ℕ) (a b : Fin (q + 1)) :
    (kentBasisSym q a b).val =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.single a b 1 + Matrix.single b a 1) := rfl

/-- Skew-symmetric imaginary off-diagonal element `(i / √2) (e_a e_b^* - e_b e_a^*)` of Kent's
real orthonormal basis of `HermitianMatrix q`. -/
noncomputable def kentBasisSkew (q : ℕ) (a b : Fin (q + 1)) : HermitianMatrix q where
  val := (Complex.I / (Real.sqrt 2 : ℂ)) • (Matrix.single a b 1 - Matrix.single b a 1)
  isHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, smul_eq_mul, star_mul', star_div₀, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_sub, apply_ite (starRingEnd ℂ), map_one, map_zero]
    simp only [and_comm]
    ring

@[simp, grind =]
theorem kentBasisSkew_val (q : ℕ) (a b : Fin (q + 1)) :
    (kentBasisSkew q a b).val =
      (Complex.I / (Real.sqrt 2 : ℂ)) • (Matrix.single a b 1 - Matrix.single b a 1) := rfl

private lemma trace_mul_single {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (a b : m) : (M * Matrix.single a b 1).trace = M b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
    mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Orthonormality of the diagonal elements of Kent's basis. -/
theorem inner_kentBasisDiag (q : ℕ) (a a' : Fin (q + 1)) :
    ⟪kentBasisDiag q a, kentBasisDiag q a'⟫_ℝ = if a = a' then 1 else 0 := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, kentBasisDiag_val, kentBasisDiag_val,
    trace_mul_single]
  by_cases h : a = a' <;> simp [h]

/-- Norm of each diagonal element of Kent's basis. -/
@[simp]
theorem norm_kentBasisDiag (q : ℕ) (a : Fin (q + 1)) : ‖kentBasisDiag q a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_kentBasisDiag]; simp

/-- Orthonormality of the symmetric off-diagonal elements of Kent's basis for `a < b` and
`a' < b'`. -/
theorem inner_kentBasisSym (q : ℕ) {a b a' b' : Fin (q + 1)} (hab : a < b) (hab' : a' < b') :
    ⟪kentBasisSym q a b, kentBasisSym q a' b'⟫_ℝ = if a = a' ∧ b = b' then 1 else 0 := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, kentBasisSym_val, kentBasisSym_val]
  have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have htr : (((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (Matrix.single a' b' (1 : ℂ) + Matrix.single b' a' (1 : ℂ)))).trace =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
        ((Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) b' a' +
          (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) a' b') := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add,
      Matrix.trace_add, trace_mul_single, smul_eq_mul]; ring
  rw [htr, ← Complex.ofReal_mul, hsq2, RCLike.re_to_complex, Complex.re_ofReal_mul]
  simp only [Matrix.add_apply, Matrix.single_apply, Complex.add_re, apply_ite Complex.re,
    Complex.one_re, Complex.zero_re]
  by_cases haa' : a = a'
  · subst haa'
    by_cases hbb' : b = b'
    · subst hbb'; simp [hab.ne]; norm_num
    · simp [hbb', hab.ne']
  · have h1 : ¬ (a = b' ∧ b = a') := fun h ↦ lt_asymm hab (h.1 ▸ h.2 ▸ hab')
    have h2 : ¬ (b = a' ∧ a = b') := fun h ↦ lt_asymm hab (h.1 ▸ h.2 ▸ hab')
    simp [haa', h1, h2]

/-- Norm of each symmetric off-diagonal element `kentBasisSym q a b` for `a < b`. -/
@[simp]
theorem norm_kentBasisSym (q : ℕ) {a b : Fin (q + 1)} (hab : a < b) :
    ‖kentBasisSym q a b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_kentBasisSym q hab hab]; simp

/-- Orthonormality of the skew-symmetric off-diagonal elements of Kent's basis for `a < b` and
`a' < b'`. -/
theorem inner_kentBasisSkew (q : ℕ) {a b a' b' : Fin (q + 1)} (hab : a < b) (hab' : a' < b') :
    ⟪kentBasisSkew q a b, kentBasisSkew q a' b'⟫_ℝ = if a = a' ∧ b = b' then 1 else 0 := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, kentBasisSkew_val, kentBasisSkew_val]
  have hsq2 : (Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [div_mul_div_comm, Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have htr : ((Complex.I / (Real.sqrt 2 : ℂ)) •
      (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) *
      ((Complex.I / (Real.sqrt 2 : ℂ)) •
        (Matrix.single a' b' (1 : ℂ) - Matrix.single b' a' (1 : ℂ)))).trace =
      ((Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ))) *
        ((Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) b' a' -
          (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) a' b') := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
      Matrix.trace_sub, trace_mul_single, smul_eq_mul]; ring
  rw [htr, hsq2, RCLike.re_to_complex]
  simp only [Matrix.sub_apply, Matrix.single_apply, Complex.mul_re, Complex.neg_re,
    Complex.div_ofNat_re, Complex.sub_re, Complex.sub_im, apply_ite Complex.re,
    apply_ite Complex.im, Complex.one_re, Complex.zero_re, Complex.one_im, Complex.zero_im]
  by_cases haa' : a = a'
  · subst haa'
    by_cases hbb' : b = b'
    · subst hbb'; simp [hab.ne]; norm_num
    · simp [hbb', hab.ne']
  · have h1 : ¬ (a = b' ∧ b = a') := fun h ↦ lt_asymm hab (h.1 ▸ h.2 ▸ hab')
    have h2 : ¬ (b = a' ∧ a = b') := fun h ↦ lt_asymm hab (h.1 ▸ h.2 ▸ hab')
    simp [haa', h1, h2]

/-- Norm of each skew-symmetric off-diagonal element `kentBasisSkew q a b` for `a < b`. -/
@[simp]
theorem norm_kentBasisSkew (q : ℕ) {a b : Fin (q + 1)} (hab : a < b) :
    ‖kentBasisSkew q a b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_kentBasisSkew q hab hab]; simp

/-- Diagonal and symmetric off-diagonal Kent basis elements are orthogonal when `a < b`. -/
theorem inner_kentBasisDiag_kentBasisSym (q : ℕ) (c : Fin (q + 1)) {a b : Fin (q + 1)}
    (hab : a < b) : ⟪kentBasisDiag q c, kentBasisSym q a b⟫_ℝ = 0 := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, kentBasisDiag_val, kentBasisSym_val, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul]
  have h1 : ¬ (c = b ∧ c = a) := fun h ↦ hab.ne (h.2.symm.trans h.1)
  have h2 : ¬ (c = a ∧ c = b) := fun h ↦ hab.ne (h.1.symm.trans h.2)
  simp [Matrix.mul_add, Matrix.trace_add, trace_mul_single, h1, h2]

/-- Diagonal and skew-symmetric off-diagonal Kent basis elements are orthogonal when `a < b`. -/
theorem inner_kentBasisDiag_kentBasisSkew (q : ℕ) (c : Fin (q + 1)) {a b : Fin (q + 1)}
    (hab : a < b) : ⟪kentBasisDiag q c, kentBasisSkew q a b⟫_ℝ = 0 := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, kentBasisDiag_val, kentBasisSkew_val, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, trace_mul_single, trace_mul_single]
  by_cases hcb : c = b <;> simp [hcb, hab.ne']

/-- Symmetric and skew-symmetric off-diagonal Kent basis elements are orthogonal. -/
theorem inner_kentBasisSym_kentBasisSkew (q : ℕ) (a b a' b' : Fin (q + 1)) :
    ⟪kentBasisSym q a b, kentBasisSkew q a' b'⟫_ℝ = 0 := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, kentBasisSym_val, kentBasisSkew_val]
  have htr : (((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) *
      ((Complex.I / (Real.sqrt 2 : ℂ)) •
        (Matrix.single a' b' (1 : ℂ) - Matrix.single b' a' (1 : ℂ)))).trace =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ))) *
        ((Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) b' a' -
          (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) a' b') := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
      Matrix.trace_sub, trace_mul_single, smul_eq_mul]; ring
  rw [htr, RCLike.re_to_complex, Complex.mul_re]
  have hreal : ((Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) b' a' -
      (Matrix.single a b (1 : ℂ) + Matrix.single b a (1 : ℂ)) a' b').im = 0 := by
    simp only [Matrix.add_apply, Matrix.single_apply, Complex.sub_im, Complex.add_im,
      apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self, add_zero, sub_self]
  have hcoeff : (((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ))).re = 0 := by
    simp [Complex.mul_re, div_eq_mul_inv]
  rw [hreal, hcoeff]; ring

private lemma trace_mul_unitaryConj_single {q : ℕ}
    (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (H : HermitianMatrix q) (a b : Fin (q + 1)) :
    (H.val * (U.val * Matrix.single a b 1 * U.valᴴ)).trace =
      star (U.val.col b) ⬝ᵥ H.val *ᵥ U.val.col a := by
  have hcyc : (H.val * (U.val * Matrix.single a b 1 * U.valᴴ)).trace =
      ((U.valᴴ * H.val * U.val) * Matrix.single a b 1).trace := by
    calc (H.val * (U.val * Matrix.single a b 1 * U.valᴴ)).trace
        = ((H.val * U.val * Matrix.single a b 1) * U.valᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U.valᴴ * (H.val * U.val * Matrix.single a b 1)).trace := Matrix.trace_mul_comm _ _
      _ = ((U.valᴴ * H.val * U.val) * Matrix.single a b 1).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_single]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Inner product of a Hermitian matrix `H` with `unitaryConj U (kentBasisDiag q a)`. -/
theorem inner_unitaryConj_kentBasisDiag {q : ℕ}
    (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (H : HermitianMatrix q) (a : Fin (q + 1)) :
    ⟪H, HermitianMatrix.unitaryConj U (kentBasisDiag q a)⟫_ℝ =
      RCLike.re (star (U.val.col a) ⬝ᵥ H.val *ᵥ U.val.col a) := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, HermitianMatrix.unitaryConj_val, kentBasisDiag_val,
    trace_mul_unitaryConj_single]

private lemma star_dotProduct_mulVec_conj {q : ℕ} (H : HermitianMatrix q)
    (x y : Fin (q + 1) → ℂ) :
    star (star y ⬝ᵥ H.val *ᵥ x) = star x ⬝ᵥ H.val *ᵥ y := by
  have hH : ∀ i j, star (H.val i j) = H.val j i := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun H.isHermitian.eq j) i
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, hH, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Inner product of a Hermitian matrix `H` with `unitaryConj U (kentBasisSym q 0 a)`. -/
theorem inner_unitaryConj_kentBasisSym_zero {q : ℕ}
    (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (H : HermitianMatrix q) (a : Fin (q + 1)) :
    ⟪H, HermitianMatrix.unitaryConj U (kentBasisSym q 0 a)⟫_ℝ =
      Real.sqrt 2 * RCLike.re (star (U.val.col a) ⬝ᵥ H.val *ᵥ U.val.col 0) := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, HermitianMatrix.unitaryConj_val, kentBasisSym_val]
  have htr : (H.val * (U.val * (((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (Matrix.single 0 a 1 + Matrix.single a 0 1)) * U.valᴴ)).trace =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((H.val * (U.val * Matrix.single 0 a 1 * U.valᴴ)).trace +
          (H.val * (U.val * Matrix.single a 0 1 * U.valᴴ)).trace) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  rw [htr, trace_mul_unitaryConj_single, trace_mul_unitaryConj_single,
    ← star_dotProduct_mulVec_conj H (U.val.col 0) (U.val.col a)]
  set z : ℂ := star (U.val.col a) ⬝ᵥ H.val *ᵥ U.val.col 0
  have hre : z + star z = ((2 * z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp ; ring
  rw [hre]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne2]; rw [Real.sq_sqrt (by norm_num)]

/-- Inner product of a Hermitian matrix `H` with `unitaryConj U (kentBasisSkew q 0 a)`. -/
theorem inner_unitaryConj_kentBasisSkew_zero {q : ℕ}
    (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (H : HermitianMatrix q) (a : Fin (q + 1)) :
    ⟪H, HermitianMatrix.unitaryConj U (kentBasisSkew q 0 a)⟫_ℝ =
      -Real.sqrt 2 * RCLike.im (star (U.val.col a) ⬝ᵥ H.val *ᵥ U.val.col 0) := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, HermitianMatrix.unitaryConj_val, kentBasisSkew_val]
  have htr : (H.val * (U.val * ((Complex.I / (Real.sqrt 2 : ℂ)) •
      (Matrix.single 0 a 1 - Matrix.single a 0 1)) * U.valᴴ)).trace =
      (Complex.I / (Real.sqrt 2 : ℂ)) *
        ((H.val * (U.val * Matrix.single 0 a 1 * U.valᴴ)).trace -
          (H.val * (U.val * Matrix.single a 0 1 * U.valᴴ)).trace) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  rw [htr, trace_mul_unitaryConj_single, trace_mul_unitaryConj_single,
    ← star_dotProduct_mulVec_conj H (U.val.col 0) (U.val.col a)]
  set z : ℂ := star (U.val.col a) ⬝ᵥ H.val *ᵥ U.val.col 0
  have hsub : z - star z = (2 * z.im : ℝ) * Complex.I := by apply Complex.ext <;> simp; ring
  rw [hsub]
  have hprod : (Complex.I / (Real.sqrt 2 : ℂ)) * (((2 * z.im : ℝ) : ℂ) * Complex.I) =
      ((-(2 * z.im / Real.sqrt 2) : ℝ) : ℂ) := by
    calc (Complex.I / (Real.sqrt 2 : ℂ)) * (((2 * z.im : ℝ) : ℂ) * Complex.I)
        = (Complex.I * Complex.I) * ((2 * z.im : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) := by ring
      _ = (-1) * ((2 * z.im : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) := by rw [Complex.I_mul_I]
      _ = ((-(2 * z.im / Real.sqrt 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hprod]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re]
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne2]; rw [Real.sq_sqrt (by norm_num)]; ring

end KentBasis

/-! ### Veronese–Whitney Embedding on Complex Projective Space -/

section VeroneseWhitneyEmbedding

/-- The **Veronese–Whitney embedding** mapping a complex line `[z] ∈ ℂP^q` to its rank-one
orthogonal projector `z zᴴ` in the real Hilbert space of `(q + 1) × (q + 1)` Hermitian matrices. -/
noncomputable def veroneseWhitneyEmbed (q : ℕ) :
    TauCeti.ComplexProjectiveSpace q → HermitianMatrix q :=
  TauCeti.ComplexProjectiveSpace.lift q
    (fun z ↦ ⟨Matrix.vecMulVec z.1.ofLp (star z.1.ofLp), by
      rw [Matrix.IsHermitian]; ext i j
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]⟩)
    (fun c z ↦ by
      ext i j
      have hc : (c : ℂ) * star (c : ℂ) = 1 := by
        rw [Complex.star_def, RCLike.mul_conj, mem_sphere_zero_iff_norm.mp c.2]; norm_num
      have hcz : (c • z).1 = (c : ℂ) • z.1 := rfl
      simp only [Matrix.vecMulVec_apply, hcz, PiLp.smul_apply, Pi.star_apply, smul_eq_mul,
        star_mul']
      calc (c : ℂ) * z.1.ofLp i * (star (c : ℂ) * star (z.1.ofLp j))
          = ((c : ℂ) * star (c : ℂ)) * (z.1.ofLp i * star (z.1.ofLp j)) := by ring
        _ = z.1.ofLp i * star (z.1.ofLp j) := by rw [hc, one_mul])

/-- Matrix value of `veroneseWhitneyEmbed` on a unit-vector representative `[z]`. -/
@[simp]
theorem veroneseWhitneyEmbed_mk (q : ℕ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    (veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z)).val =
      Matrix.vecMulVec z.1.ofLp (star z.1.ofLp) :=
  congrArg HermitianMatrix.val (TauCeti.ComplexProjectiveSpace.lift_mk q _ _ z)

private lemma star_dotProduct_self_of_mem_sphere {q : ℕ}
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    star z.1.ofLp ⬝ᵥ z.1.ofLp = 1 := by
  have h1 : ⟪z.1, z.1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp z.2]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  exact h1

/-- Every Veronese–Whitney image is an idempotent projector: `P² = P`. -/
@[simp]
theorem veroneseWhitneyEmbed_mul_self (q : ℕ) (p : TauCeti.ComplexProjectiveSpace q) :
    (veroneseWhitneyEmbed q p).val * (veroneseWhitneyEmbed q p).val =
      (veroneseWhitneyEmbed q p).val := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h z =>
    rw [veroneseWhitneyEmbed_mk]; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc ∑ k, z.1.ofLp i * star (z.1.ofLp k) * (z.1.ofLp k * star (z.1.ofLp j))
        = z.1.ofLp i * (∑ k, star (z.1.ofLp k) * z.1.ofLp k) * star (z.1.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ = z.1.ofLp i * star (z.1.ofLp j) := by
          have hs := star_dotProduct_self_of_mem_sphere z
          simp only [dotProduct, Pi.star_apply] at hs; rw [hs, mul_one]

/-- Every Veronese–Whitney projector has trace `1`. -/
@[simp]
theorem trace_veroneseWhitneyEmbed (q : ℕ) (p : TauCeti.ComplexProjectiveSpace q) :
    (veroneseWhitneyEmbed q p).val.trace = 1 := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h z =>
    rw [veroneseWhitneyEmbed_mk]
    have hs := star_dotProduct_self_of_mem_sphere z
    simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct, mul_comm] using hs

/-- Every Veronese–Whitney projector has Frobenius norm `1`. -/
@[simp]
theorem norm_veroneseWhitneyEmbed (q : ℕ) (p : TauCeti.ComplexProjectiveSpace q) :
    ‖veroneseWhitneyEmbed q p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [HermitianMatrix.norm_sq_eq_re_trace_mul_self, veroneseWhitneyEmbed_mul_self,
    trace_veroneseWhitneyEmbed]; simp

private lemma trace_veroneseWhitneyEmbed_mk_mul (q : ℕ)
    (z w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    ((veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z)).val *
      (veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q w)).val).trace =
      ((‖⟪z.1, w.1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [veroneseWhitneyEmbed_mk, veroneseWhitneyEmbed_mk]
  have htr : (Matrix.vecMulVec z.1.ofLp (star z.1.ofLp) *
      Matrix.vecMulVec w.1.ofLp (star w.1.ofLp)).trace =
      ⟪z.1, w.1⟫_ℂ * star ⟪z.1, w.1⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [htr, Complex.star_def, RCLike.mul_conj]; norm_cast

/-- **Chordal distance formula**: the squared Frobenius distance between the Veronese–Whitney
images of `[z]` and `[w]` equals `2 (1 - |⟪z, w⟫|²)`. -/
theorem norm_veroneseWhitneyEmbed_sub_sq (q : ℕ)
    (z w : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    ‖veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z) -
      veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q w)‖ ^ 2 =
      2 * (1 - ‖⟪z.1, w.1⟫_ℂ‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_veroneseWhitneyEmbed, norm_veroneseWhitneyEmbed,
    HermitianMatrix.inner_eq_re_trace_mul, trace_veroneseWhitneyEmbed_mk_mul]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]; ring

/-- The Veronese–Whitney embedding `ℂP^q → HermitianMatrix q` is injective. -/
theorem veroneseWhitneyEmbed_injective (q : ℕ) :
    Function.Injective (veroneseWhitneyEmbed q) := by
  intro p₁ p₂ hp
  induction p₁ using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h z =>
    induction p₂ using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h w =>
      have h0 : ‖veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z) -
          veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q w)‖ ^ 2 = 0 := by
        simp [hp]
      rw [norm_veroneseWhitneyEmbed_sub_sq] at h0
      have hinner : ‖⟪z.1, w.1⟫_ℂ‖ = 1 := by nlinarith [norm_nonneg ⟪z.1, w.1⟫_ℂ]
      have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hz_ne : z.1 ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
      have hw_ne : w.1 ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
      obtain ⟨r, _, hr⟩ :=
        (norm_inner_eq_norm_iff hz_ne hw_ne).mp (by rw [hinner, hz, hw, mul_one])
      have hr_norm : ‖r‖ = 1 := by
        have h := congrArg norm hr
        rw [norm_smul, hz, mul_one] at h; exact h.symm.trans hw
      exact eq_comm.mp ((TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff q w z).mpr
        ⟨⟨r, mem_sphere_zero_iff_norm.mpr hr_norm⟩, Subtype.ext hr.symm⟩)

/-- The Veronese–Whitney embedding `ℂP^q → HermitianMatrix q` is continuous. -/
@[fun_prop]
theorem continuous_veroneseWhitneyEmbed (q : ℕ) :
    Continuous (veroneseWhitneyEmbed q) := by
  rw [(TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk q).isQuotientMap.continuous_iff]
  rw [continuous_iff_continuousAt]; intro z₀
  rw [Metric.continuousAt_iff]; intro ε hε
  have hcont : Continuous fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1 ↦
      2 * (1 - ‖⟪z.1, z₀.1⟫_ℂ‖ ^ 2) := by
    have hi : Continuous fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1 ↦
        ⟪z.1, z₀.1⟫_ℂ :=
      Continuous.inner continuous_subtype_val continuous_const
    exact continuous_const.mul (continuous_const.sub (hi.norm.pow 2))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun {z} hz ↦ ?_⟩
  have hlt := hball hz
  have h0 : 2 * (1 - ‖⟪z₀.1, z₀.1⟫_ℂ‖ ^ 2) = 0 := by
    rw [inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp z₀.2]; norm_num
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (by
    rw [← norm_veroneseWhitneyEmbed_sub_sq]; exact sq_nonneg _),
    ← norm_veroneseWhitneyEmbed_sub_sq] at hlt
  dsimp only [Function.comp_def]; rw [dist_eq_norm]
  nlinarith [norm_nonneg (veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z) -
    veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₀))]

/-- The Veronese–Whitney embedding is a closed topological embedding of `ℂP^q` into
`HermitianMatrix q`. -/
theorem isClosedEmbedding_veroneseWhitneyEmbed (q : ℕ) :
    Topology.IsClosedEmbedding (veroneseWhitneyEmbed q) :=
  (continuous_veroneseWhitneyEmbed q).isClosedEmbedding (veroneseWhitneyEmbed_injective q)

/-- Unitary equivariance of the Veronese–Whitney embedding: `ι(U • p) = U ι(p) Uᴴ`. -/
theorem veroneseWhitneyEmbed_unitary_equivariant {q : ℕ}
    (U : Matrix.unitaryGroup (Fin (q + 1)) ℂ) (p : TauCeti.ComplexProjectiveSpace q) :
    veroneseWhitneyEmbed q (U • p) =
      HermitianMatrix.unitaryConj U (veroneseWhitneyEmbed q p) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h z =>
    rw [TauCeti.ComplexProjectiveSpace.smul_mk]; ext i j
    rw [veroneseWhitneyEmbed_mk, HermitianMatrix.unitaryConj_val, veroneseWhitneyEmbed_mk]
    have hmulVec : (Matrix.UnitaryGroup.toLinearIsometryEquiv U • z).1.ofLp =
        U.val *ᵥ z.1.ofLp := by
      ext k; simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    simp only [hmulVec, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring

/-- Special unitary equivariance of the Veronese–Whitney embedding. -/
theorem veroneseWhitneyEmbed_specialUnitary_equivariant {q : ℕ}
    (U : Matrix.specialUnitaryGroup (Fin (q + 1)) ℂ) (p : TauCeti.ComplexProjectiveSpace q) :
    veroneseWhitneyEmbed q
      ((Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U) • p) =
      HermitianMatrix.unitaryConj
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U)
        (veroneseWhitneyEmbed q p) :=
  veroneseWhitneyEmbed_unitary_equivariant _ p

end VeroneseWhitneyEmbedding

/-! ### Rayleigh–Ritz Spectral Characterization of Veronese–Whitney Projections -/

section RayleighRitz

/-- **Frobenius Rayleigh–Ritz identity**: for any Hermitian matrix `A` and unit vector `z`,
`‖A - ι([z])‖² = ‖A‖² + 1 - 2 re(zᴴ A z)`. -/
theorem norm_sub_veroneseWhitneyEmbed_mk_sq {q : ℕ} (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    ‖A - veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z)‖ ^ 2 =
      ‖A‖ ^ 2 + 1 - 2 * RCLike.re (star z.1.ofLp ⬝ᵥ A.val *ᵥ z.1.ofLp) := by
  rw [norm_sub_sq_real, norm_veroneseWhitneyEmbed]
  have hinner : ⟪A, veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z)⟫_ℝ =
      RCLike.re (star z.1.ofLp ⬝ᵥ A.val *ᵥ z.1.ofLp) := by
    rw [HermitianMatrix.inner_eq_re_trace_mul, veroneseWhitneyEmbed_mk]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hinner]; ring

private def singleColMatrix {q : ℕ} (x : Fin (q + 1) → ℂ) : Matrix (Fin (q + 1)) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ x i

private lemma trace_conjTranspose_singleCol_mul_singleCol {q : ℕ} (x : Fin (q + 1) → ℂ) :
    ((singleColMatrix x)ᴴ * singleColMatrix x).trace = star x ⬝ᵥ x := by
  simp [singleColMatrix, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct]

private lemma trace_conjTranspose_singleCol_mul_mul_singleCol {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (x : Fin (q + 1) → ℂ) :
    ((singleColMatrix x)ᴴ * M * singleColMatrix x).trace = star x ⬝ᵥ M *ᵥ x := by
  simp only [singleColMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

/-- Rayleigh quotient lower bound for a unit vector: `λ_min(A) ≤ re(zᴴ A z)`. -/
theorem minEigenvalue_le_re_dotProduct_mulVec {q : ℕ} (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    A.isHermitian.minEigenvalue ≤ RCLike.re (star z.1.ofLp ⬝ᵥ A.val *ᵥ z.1.ofLp) := by
  have h := A.isHermitian.minEigenvalue_mul_re_trace_le_re_trace_conjTranspose_mul
    (singleColMatrix z.1.ofLp)
  rw [trace_conjTranspose_singleCol_mul_singleCol, star_dotProduct_self_of_mem_sphere,
    trace_conjTranspose_singleCol_mul_mul_singleCol] at h
  simpa using h

/-- Equality in the Rayleigh quotient lower bound characterizes minimal unit eigenvectors. -/
theorem re_dotProduct_mulVec_eq_minEigenvalue_iff {q : ℕ} (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    RCLike.re (star z.1.ofLp ⬝ᵥ A.val *ᵥ z.1.ofLp) = A.isHermitian.minEigenvalue ↔
      z.1.ofLp ∈ A.isHermitian.minEigenspace := by
  have h := A.isHermitian.re_trace_conjTranspose_mul_eq_minEigenvalue_mul_iff
    (singleColMatrix z.1.ofLp)
  rw [trace_conjTranspose_singleCol_mul_singleCol, star_dotProduct_self_of_mem_sphere,
    trace_conjTranspose_singleCol_mul_mul_singleCol] at h
  simp only [RCLike.one_re, mul_one] at h
  rw [h, A.isHermitian.mem_minEigenspace_iff]
  constructor
  · intro hmat; ext i
    simpa [singleColMatrix, Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun hmat i) 0
  · intro hvec; ext i j; fin_cases j
    simpa [singleColMatrix, Matrix.mul_apply, mulVec, dotProduct] using congrFun hvec i

private lemma neg_isHermitian_minEigenvalue {q : ℕ} (A : HermitianMatrix q) :
    (-A).isHermitian.minEigenvalue = -A.isHermitian.maxEigenvalue := by
  have h1 : IsLeast (spectrum ℝ (-A.val)) (-A).isHermitian.minEigenvalue :=
    (-A).isHermitian.isLeast_spectrum_real_minEigenvalue
  have h2 := A.isHermitian.isGreatest_spectrum_real_maxEigenvalue
  have hspec : ∀ r : ℝ, r ∈ spectrum ℝ (-A.val) ↔ -r ∈ spectrum ℝ A.val := fun r ↦ by
    rw [spectrum.mem_iff, spectrum.mem_iff]
    have heq : algebraMap ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) (-r) - A.val =
        -(algebraMap ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) r - (-A.val)) := by
      simp [map_neg]; abel
    rw [heq]
    exact ⟨fun hnu hu ↦ hnu (by simpa using hu.neg), fun hnu hu ↦ hnu (by simpa using hu.neg)⟩
  apply le_antisymm
  · exact h1.2 ((hspec _).mpr (by simpa using h2.1))
  · have hmem : -(-A).isHermitian.minEigenvalue ∈ spectrum ℝ A.val := (hspec _).mp h1.1
    linarith [h2.2 hmem]

/-- Rayleigh quotient upper bound for a unit vector: `re(zᴴ A z) ≤ λ_max(A)`. -/
theorem re_dotProduct_mulVec_le_maxEigenvalue {q : ℕ} (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    RCLike.re (star z.1.ofLp ⬝ᵥ A.val *ᵥ z.1.ofLp) ≤ A.isHermitian.maxEigenvalue := by
  have h := minEigenvalue_le_re_dotProduct_mulVec (-A) z
  rw [neg_isHermitian_minEigenvalue] at h
  simp only [HermitianMatrix.neg_val, Matrix.neg_mulVec, dotProduct_neg, map_neg] at h
  linarith

/-- Equality in the Rayleigh quotient upper bound characterizes maximal unit eigenvectors. -/
theorem re_dotProduct_mulVec_eq_maxEigenvalue_iff {q : ℕ} (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    RCLike.re (star z.1.ofLp ⬝ᵥ A.val *ᵥ z.1.ofLp) = A.isHermitian.maxEigenvalue ↔
      A.val *ᵥ z.1.ofLp = (A.isHermitian.maxEigenvalue : ℂ) • z.1.ofLp := by
  have h := re_dotProduct_mulVec_eq_minEigenvalue_iff (-A) z
  rw [(-A).isHermitian.mem_minEigenspace_iff, neg_isHermitian_minEigenvalue] at h
  simp only [HermitianMatrix.neg_val, Matrix.neg_mulVec, dotProduct_neg, map_neg,
    neg_smul, neg_inj] at h
  exact h

private noncomputable def normalizeToSphere {q : ℕ} (v : Fin (q + 1) → ℂ) (hv : v ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1 :=
  let vLp : EuclideanSpace ℂ (Fin (q + 1)) := WithLp.toLp 2 v
  have hvLp : vLp ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  ⟨(‖vLp‖⁻¹ : ℝ) • vLp, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvLp)]⟩

private lemma normalizeToSphere_ofLp {q : ℕ} (v : Fin (q + 1) → ℂ) (hv : v ≠ 0) :
    (normalizeToSphere v hv).1.ofLp = (‖WithLp.toLp 2 v‖⁻¹ : ℝ) • v := rfl

private lemma exists_unit_mem_minEigenspace {q : ℕ} (A : HermitianMatrix q) :
    ∃ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1,
      z.1.ofLp ∈ A.isHermitian.minEigenspace := by
  have hpos : 0 < Module.finrank ℂ A.isHermitian.minEigenspace :=
    A.isHermitian.finrank_minEigenspace_pos
  have hne_bot : A.isHermitian.minEigenspace ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨normalizeToSphere v hv_ne, ?_⟩
  rw [normalizeToSphere_ofLp, ← Complex.coe_smul]
  exact A.isHermitian.minEigenspace.smul_mem _ hv_mem

/-- Membership in `farthestProjSet (Set.range (veroneseWhitneyEmbed q)) A` characterizes unit
minimal eigenvectors of `A`. -/
theorem mem_farthestProjSet_veroneseWhitneyEmbed_iff {q : ℕ} (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z) ∈
      farthestProjSet (Set.range (veroneseWhitneyEmbed q)) A ↔
      z.1.ofLp ∈ A.isHermitian.minEigenspace := by
  rw [mem_farthestProjSet_iff]
  refine ⟨fun ⟨_, hmax⟩ ↦ ?_, fun hz ↦ ⟨⟨_, rfl⟩, fun y hy ↦ ?_⟩⟩
  · obtain ⟨w₀, hw₀⟩ := exists_unit_mem_minEigenspace A
    have hle := hmax (veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q w₀)) ⟨_, rfl⟩
    have hsq : ‖A - veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q w₀)‖ ^ 2 ≤
        ‖A - veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z)‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [norm_sub_veroneseWhitneyEmbed_mk_sq, norm_sub_veroneseWhitneyEmbed_mk_sq,
      (re_dotProduct_mulVec_eq_minEigenvalue_iff A w₀).mpr hw₀] at hsq
    have hge := minEigenvalue_le_re_dotProduct_mulVec A z
    exact (re_dotProduct_mulVec_eq_minEigenvalue_iff A z).mp (by linarith)
  · rcases hy with ⟨p, rfl⟩
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h w =>
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_veroneseWhitneyEmbed_mk_sq, norm_sub_veroneseWhitneyEmbed_mk_sq,
        (re_dotProduct_mulVec_eq_minEigenvalue_iff A z).mpr hz]
      linarith [minEigenvalue_le_re_dotProduct_mulVec A w]

/-- A Hermitian matrix `A` is $\alpha$-nonfocal with respect to the Veronese–Whitney embedding
if and only if its minimal eigenspace is one-dimensional. -/
theorem isAlphaNonfocal_veroneseWhitneyEmbed_iff {q : ℕ} (A : HermitianMatrix q) :
    IsAlphaNonfocal (veroneseWhitneyEmbed q) A ↔
      Module.finrank ℂ A.isHermitian.minEigenspace = 1 := by
  rw [isAlphaNonfocal_iff]
  constructor
  · rintro ⟨y₀, _, huniq⟩
    have hpos : 0 < Module.finrank ℂ A.isHermitian.minEigenspace :=
      A.isHermitian.finrank_minEigenspace_pos
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank ℂ A.isHermitian.minEigenspace := by omega
    let b := Module.finBasis ℂ A.isHermitian.minEigenspace
    let e : Fin 2 ↪ Fin (Module.finrank ℂ A.isHermitian.minEigenspace) := Fin.castLEEmb hge2
    let v₁ : Fin (q + 1) → ℂ := (b (e 0)).1
    let v₂ : Fin (q + 1) → ℂ := (b (e 1)).1
    have hv₁_ne : v₁ ≠ 0 := fun h ↦ b.ne_zero (e 0) (Subtype.ext h)
    have hlin : LinearIndependent ℂ ![v₁, v₂] := by
      have hli := (b.linearIndependent.comp e e.injective).map'
        A.isHermitian.minEigenspace.subtype (Submodule.ker_subtype _)
      have hmap : A.isHermitian.minEigenspace.subtype ∘ (b ∘ e) = ![v₁, v₂] := by
        ext i j; fin_cases i <;> rfl
      rwa [← hmap]
    let c : ℂ := (star v₁ ⬝ᵥ v₂) / (star v₁ ⬝ᵥ v₁)
    let w₂ : Fin (q + 1) → ℂ := v₂ - c • v₁
    have hw₂_mem : w₂ ∈ A.isHermitian.minEigenspace :=
      A.isHermitian.minEigenspace.sub_mem (b (e 1)).2
        (A.isHermitian.minEigenspace.smul_mem c (b (e 0)).2)
    have hw₂_ne : w₂ ≠ 0 := by
      intro hw0
      have heq : v₂ = c • v₁ := sub_eq_zero.mp hw0
      have hdep := Fintype.linearIndependent_iff.mp hlin ![c, -1] (by simp [Fin.sum_univ_two, heq])
      simpa using hdep 1
    let z₁ := normalizeToSphere v₁ hv₁_ne; let z₂ := normalizeToSphere w₂ hw₂_ne
    have hz₁_mem : veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₁) ∈
        farthestProjSet (Set.range (veroneseWhitneyEmbed q)) A :=
      (mem_farthestProjSet_veroneseWhitneyEmbed_iff A z₁).mpr
        (by rw [normalizeToSphere_ofLp, ← Complex.coe_smul]
            exact A.isHermitian.minEigenspace.smul_mem _ (b (e 0)).2)
    have hz₂_mem : veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₂) ∈
        farthestProjSet (Set.range (veroneseWhitneyEmbed q)) A :=
      (mem_farthestProjSet_veroneseWhitneyEmbed_iff A z₂).mpr
        (by rw [normalizeToSphere_ofLp, ← Complex.coe_smul]
            exact A.isHermitian.minEigenspace.smul_mem _ hw₂_mem)
    have heq_proj : veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₁) =
        veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₂) :=
      (huniq _ hz₁_mem).trans (huniq _ hz₂_mem).symm
    have hortho : ⟪z₁.1, z₂.1⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, normalizeToSphere_ofLp,
        normalizeToSphere_ofLp]
      have hv₁_dot : star v₁ ⬝ᵥ v₁ ≠ 0 := by
        intro h0
        have h : ⟪WithLp.toLp 2 v₁, WithLp.toLp 2 v₁⟫_ℂ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          exact h0
        exact hv₁_ne (congrArg WithLp.ofLp (inner_self_eq_zero.mp h))
      have hdot : star v₁ ⬝ᵥ w₂ = 0 := by
        simp only [w₂, c, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [div_mul_cancel₀ _ hv₁_dot, sub_self]
      simp [dotProduct_smul, smul_dotProduct, hdot]
    have hdist0 : ‖veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₁) -
        veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₂)‖ ^ 2 = 0 := by
      rw [heq_proj, sub_self, norm_zero]; norm_num
    rw [norm_veroneseWhitneyEmbed_sub_sq, hortho] at hdist0; norm_num at hdist0
  · intro hdim
    obtain ⟨z₀, hz₀⟩ := exists_unit_mem_minEigenspace A
    refine ⟨veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z₀),
      (mem_farthestProjSet_veroneseWhitneyEmbed_iff A z₀).mpr hz₀, fun y hy ↦ ?_⟩
    rcases hy.1 with ⟨p, rfl⟩
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h w =>
      have hw : w.1.ofLp ∈ A.isHermitian.minEigenspace :=
        (mem_farthestProjSet_veroneseWhitneyEmbed_iff A w).mp hy
      have hz₀_ne : (⟨z₀.1.ofLp, hz₀⟩ : A.isHermitian.minEigenspace) ≠ 0 := by
        intro h0
        have hnorm := mem_sphere_zero_iff_norm.mp z₀.2
        have hz0' : z₀.1 = 0 := congrArg (WithLp.toLp 2) (congrArg Subtype.val h0)
        simp [hz0'] at hnorm
      have hspan : Submodule.span ℂ {(⟨z₀.1.ofLp, hz₀⟩ : A.isHermitian.minEigenspace)} = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hz₀_ne).trans hdim.symm)
      have hmem_span : (⟨w.1.ofLp, hw⟩ : A.isHermitian.minEigenspace) ∈
          Submodule.span ℂ {(⟨z₀.1.ofLp, hz₀⟩ : A.isHermitian.minEigenspace)} := by
        rw [hspan]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
      have hcw : c • z₀.1 = w.1 := congrArg (WithLp.toLp 2) (congrArg Subtype.val hc)
      have hcnorm : ‖c‖ = 1 := by
        have h := congrArg norm hcw
        rw [norm_smul, mem_sphere_zero_iff_norm.mp z₀.2, mul_one] at h
        exact h.trans (mem_sphere_zero_iff_norm.mp w.2)
      congr 1
      exact (TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff q w z₀).mpr
        ⟨⟨c, mem_sphere_zero_iff_norm.mpr hcnorm⟩, Subtype.ext hcw⟩

/-- When `A` has a one-dimensional minimal eigenspace, `farthestProj` selects the Veronese–Whitney
projector of any unit minimal eigenvector `z`. -/
theorem farthestProj_veroneseWhitneyEmbed_eq_mk_of_mem_minEigenspace {q : ℕ}
    (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1)
    (hz : z.1.ofLp ∈ A.isHermitian.minEigenspace)
    (hdim : Module.finrank ℂ A.isHermitian.minEigenspace = 1) :
    farthestProj (Set.range (veroneseWhitneyEmbed q)) A =
      veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z) := by
  obtain ⟨_, _, huniq⟩ := (isAlphaNonfocal_veroneseWhitneyEmbed_iff A).mpr hdim
  have hz_mem := (mem_farthestProjSet_veroneseWhitneyEmbed_iff A z).mpr hz
  exact (huniq _ (farthestProj_spec ⟨_, hz_mem⟩)).trans (huniq _ hz_mem).symm

private lemma nearestProjSet_veroneseWhitneyEmbed_eq_farthestProjSet_neg {q : ℕ}
    (A : HermitianMatrix q) :
    nearestProjSet (Set.range (veroneseWhitneyEmbed q)) A =
      farthestProjSet (Set.range (veroneseWhitneyEmbed q)) (-A) := by
  ext y
  simp only [mem_nearestProjSet_iff, mem_farthestProjSet_iff]
  refine ⟨fun ⟨hy, hmin⟩ ↦ ⟨hy, fun w hw ↦ ?_⟩, fun ⟨hy, hmax⟩ ↦ ⟨hy, fun w hw ↦ ?_⟩⟩
  · rcases hy with ⟨p, rfl⟩; rcases hw with ⟨p', rfl⟩
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h z =>
      induction p' using TauCeti.ComplexProjectiveSpace.inductionOn with
      | h u =>
        have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (hmin _ ⟨TauCeti.ComplexProjectiveSpace.mk q u, rfl⟩)
        rw [norm_sub_veroneseWhitneyEmbed_mk_sq, norm_sub_veroneseWhitneyEmbed_mk_sq] at hsq
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [norm_sub_veroneseWhitneyEmbed_mk_sq, norm_sub_veroneseWhitneyEmbed_mk_sq]
        simp only [HermitianMatrix.neg_val, Matrix.neg_mulVec, dotProduct_neg, map_neg]; linarith
  · rcases hy with ⟨p, rfl⟩; rcases hw with ⟨p', rfl⟩
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h z =>
      induction p' using TauCeti.ComplexProjectiveSpace.inductionOn with
      | h u =>
        have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (hmax _ ⟨TauCeti.ComplexProjectiveSpace.mk q u, rfl⟩)
        rw [norm_sub_veroneseWhitneyEmbed_mk_sq, norm_sub_veroneseWhitneyEmbed_mk_sq] at hsq
        simp only [HermitianMatrix.neg_val, Matrix.neg_mulVec, dotProduct_neg, map_neg] at hsq
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [norm_sub_veroneseWhitneyEmbed_mk_sq, norm_sub_veroneseWhitneyEmbed_mk_sq]; linarith

/-- Membership in `nearestProjSet (Set.range (veroneseWhitneyEmbed q)) A` characterizes unit
maximal eigenvectors of `A`. -/
theorem mem_nearestProjSet_veroneseWhitneyEmbed_iff {q : ℕ} (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1) :
    veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z) ∈
      nearestProjSet (Set.range (veroneseWhitneyEmbed q)) A ↔
      A.val *ᵥ z.1.ofLp = (A.isHermitian.maxEigenvalue : ℂ) • z.1.ofLp := by
  rw [nearestProjSet_veroneseWhitneyEmbed_eq_farthestProjSet_neg,
    mem_farthestProjSet_veroneseWhitneyEmbed_iff, ← re_dotProduct_mulVec_eq_minEigenvalue_iff,
    neg_isHermitian_minEigenvalue, ← re_dotProduct_mulVec_eq_maxEigenvalue_iff]
  simp only [HermitianMatrix.neg_val, Matrix.neg_mulVec, dotProduct_neg, map_neg, neg_inj]

/-- A Hermitian matrix `A` is nonfocal with respect to the Veronese–Whitney embedding if and
only if `-A` has a one-dimensional minimal eigenspace (equivalently, `λ_max(A)` is simple). -/
theorem isNonfocal_veroneseWhitneyEmbed_iff {q : ℕ} (A : HermitianMatrix q) :
    IsNonfocal (veroneseWhitneyEmbed q) A ↔
      Module.finrank ℂ ((-A).isHermitian.minEigenspace) = 1 := by
  rw [isNonfocal_iff, nearestProjSet_veroneseWhitneyEmbed_eq_farthestProjSet_neg,
    ← isAlphaNonfocal_iff, isAlphaNonfocal_veroneseWhitneyEmbed_iff]

/-- When `-A` has a one-dimensional minimal eigenspace, `nearestProj` selects the Veronese–Whitney
projector of any unit maximal eigenvector `z` of `A`. -/
theorem nearestProj_veroneseWhitneyEmbed_eq_mk {q : ℕ}
    (A : HermitianMatrix q)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin (q + 1))) 1)
    (hz : A.val *ᵥ z.1.ofLp = (A.isHermitian.maxEigenvalue : ℂ) • z.1.ofLp)
    (hdim : Module.finrank ℂ ((-A).isHermitian.minEigenspace) = 1) :
    nearestProj (Set.range (veroneseWhitneyEmbed q)) A =
      veroneseWhitneyEmbed q (TauCeti.ComplexProjectiveSpace.mk q z) := by
  obtain ⟨_, _, huniq⟩ := (isNonfocal_veroneseWhitneyEmbed_iff A).mpr hdim
  have hz_mem := (mem_nearestProjSet_veroneseWhitneyEmbed_iff A z).mpr hz
  exact (huniq _ (nearestProj_spec ⟨_, hz_mem⟩)).trans (huniq _ hz_mem).symm

end RayleighRitz


end ProbabilityTheory
