module

public import PaperLib.LinearAlgebra.Matrix.SkewTracePairing
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.BiInvariant
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Topology.Algebra.OrthogonalGroup

import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdjointInvariant
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smooth Lie Group Structure, Orthonormal Basis, and Bi-Invariant Geometry on $SO(N)$

Native smooth real Lie group structure, Lie algebra identification, skew-symmetrization calculus,
standard orthonormal basis of $\mathfrak{so}(N)$, connectedness, bi-invariant Frobenius Riemannian
geometry, and normalized Haar volume bridge on `Matrix.specialOrthogonalGroup (Fin N) ℝ`:

1. **Skew-symmetrization**: `Matrix.skewProj A := (2 : R)⁻¹ • (A - Aᵀ)` with `_def`, `@[simp]`
   API, and `trace_transpose_skewProj_mul_skewProj`.
2. **Standard orthonormal basis of $\mathfrak{so}(N)$**: `stdSoBasisMatrix N p`, Frobenius trace
   orthonormality (`trace_transpose_stdSoBasisMatrix_mul`), basis expansion
   (`skewProj_eq_sum_stdSoBasisMatrix`), Parseval identity (`sum_trace_mul_stdSoBasisMatrix_eq`),
   `sum_stdSoBasisMatrix_mul_transpose`, and `finrank_so N = N * (N - 1) / 2`.
3. **Native smooth real Lie group structure**: keeping the canonical `Pi` subspace topology on
   `Matrix.specialOrthogonalGroup (Fin N) ℝ` without any global `linftyOp` diamond, charts on
   `Model N := Fin (N * (N - 1) / 2) → ℝ` are pulled back via
   `TauCeti.GLSpecialUnitary (Fin N) ℝ ≃ₜ* SO(N)` from Cartan's closed-subgroup theorem under
   `Matrix.Norms.Frobenius`, giving `instChartedSpace`, `instIsManifold`, `instLieGroup`,
   `isSmoothEmbedding_subtypeVal`, `tangentSpaceEquivSo`, and
   `mfderiv_subtypeVal_mulInvariantVectorField`.
4. **Connectedness, bi-invariant geometry, Haar bridge, and witnesses**: `pathConnectedSpace`,
   `connectedSpace`, `frobeniusForm N`, `biInvariantMetric N`, `completeSpace_biInvariantMetric`,
   `stdSoVectorField`, `stdSoOrthonormalBasis`, `normalized_riemannianVolume_eq_haarProbMeasure`,
   `so2Rotation_witness`, and `stdSoLieMatrix_fin_three_commutator`.

## Main declarations

* `Matrix.skewProj`, `Matrix.skewProj_def`, `Matrix.trace_transpose_skewProj_mul_skewProj`.
* `Matrix.SpecialOrthogonalGroup.stdSoBasisMatrix`,
  `Matrix.SpecialOrthogonalGroup.trace_transpose_stdSoBasisMatrix_mul`,
  `Matrix.SpecialOrthogonalGroup.skewProj_eq_sum_stdSoBasisMatrix`,
  `Matrix.SpecialOrthogonalGroup.sum_trace_mul_stdSoBasisMatrix_eq`,
  `Matrix.SpecialOrthogonalGroup.sum_stdSoBasisMatrix_mul_transpose`,
  `Matrix.SpecialOrthogonalGroup.finrank_so`, `Matrix.SpecialOrthogonalGroup.finrank_model`.
* `Matrix.SpecialOrthogonalGroup.Model`, `Matrix.SpecialOrthogonalGroup.model`,
  `Matrix.SpecialOrthogonalGroup.instChartedSpace`, `Matrix.SpecialOrthogonalGroup.instIsManifold`,
  `Matrix.SpecialOrthogonalGroup.instLieGroup`,
  `Matrix.SpecialOrthogonalGroup.isSmoothEmbedding_subtypeVal`,
  `Matrix.SpecialOrthogonalGroup.tangentSpaceEquivSo`,
  `Matrix.SpecialOrthogonalGroup.mfderiv_subtypeVal_mulInvariantVectorField`,
  `Matrix.SpecialOrthogonalGroup.frobeniusForm`, `Matrix.SpecialOrthogonalGroup.biInvariantMetric`,
  `Matrix.SpecialOrthogonalGroup.completeSpace_biInvariantMetric`,
  `Matrix.SpecialOrthogonalGroup.stdSoVectorField`,
  `Matrix.SpecialOrthogonalGroup.stdSoOrthonormalBasis`,
  `Matrix.SpecialOrthogonalGroup.normalized_riemannianVolume_eq_haarProbMeasure`,
  `Matrix.SpecialOrthogonalGroup.so2Rotation_witness`,
  `Matrix.SpecialOrthogonalGroup.stdSoLieMatrix_fin_three_commutator`.
-/

open Bundle Manifold
open scoped ContDiff Manifold Matrix Topology

noncomputable section

@[expose] public section

/-! ### 1. Skew-Symmetrization `Matrix.skewProj` and Trace Calculus -/

namespace Matrix
section SkewProjDivRing
variable {n R : Type*} [DivisionRing R]

/-- Skew-symmetrization `Matrix.skewProj A := (2 : R)⁻¹ • (A - Aᵀ)` of a square matrix. -/
def skewProj (A : Matrix n n R) : Matrix n n R := (2 : R)⁻¹ • (A - Aᵀ)
/-- Definitional expansion of `Matrix.skewProj`. -/
theorem skewProj_def (A : Matrix n n R) : skewProj A = (2 : R)⁻¹ • (A - Aᵀ) := rfl
/-- Entrywise formula for `Matrix.skewProj`. -/
@[simp, grind =] theorem skewProj_apply (A : Matrix n n R) (i j : n) :
    skewProj A i j = (2 : R)⁻¹ * (A i j - A j i) := rfl
/-- `Matrix.skewProj A` is skew-symmetric. -/
@[simp] theorem transpose_skewProj (A : Matrix n n R) : (skewProj A)ᵀ = -skewProj A := by
  ext i j; simp [← mul_neg, neg_sub]
/-- Transposing the argument negates `Matrix.skewProj`. -/
@[simp] theorem skewProj_transpose (A : Matrix n n R) : skewProj Aᵀ = -skewProj A := by
  ext i j; simp [← mul_neg, neg_sub]
/-- `Matrix.skewProj 0 = 0`. -/
@[simp] theorem skewProj_zero : skewProj (0 : Matrix n n R) = 0 := by ext i j; simp
/-- `Matrix.skewProj (-A) = -Matrix.skewProj A`. -/
@[simp] theorem skewProj_neg (A : Matrix n n R) : skewProj (-A) = -skewProj A := by
  ext i j; simp only [Matrix.neg_apply, skewProj_apply]
  rw [← mul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
/-- `Matrix.skewProj` distributes over addition. -/
@[simp] theorem skewProj_add (A B : Matrix n n R) : skewProj (A + B) = skewProj A + skewProj B := by
  ext i j; simp only [Matrix.add_apply, skewProj_apply]; rw [← mul_add]; congr 1; abel
/-- `Matrix.skewProj` distributes over subtraction. -/
@[simp] theorem skewProj_sub (A B : Matrix n n R) : skewProj (A - B) = skewProj A - skewProj B := by
  ext i j; simp only [Matrix.sub_apply, skewProj_apply]; rw [← mul_sub]; congr 1; abel
end SkewProjDivRing

section SkewProjField
variable {n R : Type*} [Field R]

/-- `Matrix.skewProj` commutes with scalar multiplication. -/
@[simp] theorem skewProj_smul (c : R) (A : Matrix n n R) : skewProj (c • A) = c • skewProj A := by
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, skewProj_apply]; ring
/-- `Matrix.skewProj A` belongs to `LieAlgebra.Orthogonal.so n R`. -/
theorem skewProj_mem_so [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    skewProj A ∈ LieAlgebra.Orthogonal.so n R :=
  (LieAlgebra.Orthogonal.mem_so n R _).mpr (transpose_skewProj A)
/-- `Matrix.skewProj` fixes skew-symmetric matrices when `2 ≠ 0`. -/
theorem skewProj_eq_self_of_transpose_eq_neg [NeZero (2 : R)] {A : Matrix n n R}
    (hA : Aᵀ = -A) : skewProj A = A := by
  ext i j
  have hji : A j i = -A i j := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2; rw [skewProj_apply, hji]; field_simp; ring
/-- `Matrix.skewProj` is idempotent when `2 ≠ 0`. -/
@[simp] theorem skewProj_skewProj [NeZero (2 : R)] (A : Matrix n n R) :
    skewProj (skewProj A) = skewProj A :=
  skewProj_eq_self_of_transpose_eq_neg (transpose_skewProj A)
/-- Fixed-point characterization of `Matrix.skewProj` when `2 ≠ 0`. -/
theorem skewProj_eq_self_iff [NeZero (2 : R)] {A : Matrix n n R} :
    skewProj A = A ↔ Aᵀ = -A :=
  ⟨fun h ↦ h ▸ transpose_skewProj A, skewProj_eq_self_of_transpose_eq_neg⟩
/-- Pairing a skew-symmetric matrix with `Matrix.skewProj B` ignores the symmetric part of `B`. -/
theorem trace_mul_skewProj [Fintype n] [NeZero (2 : R)] {X : Matrix n n R}
    (hX : Xᵀ = -X) (B : Matrix n n R) : (X * skewProj B).trace = (X * B).trace := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have htr : (X * Bᵀ).trace = -(X * B).trace := by
    calc (X * Bᵀ).trace = ((X * Bᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (B * Xᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = -(X * B).trace := by rw [hX, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  rw [skewProj_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sub, Matrix.trace_sub, htr]
  field_simp; ring
/-- Frobenius trace pairing identity for `Matrix.skewProj`:
`(skewProj Aᵀ * skewProj B).trace = 2⁻¹ * (Aᵀ * B).trace - 2⁻¹ * (Aᵀ * Bᵀ).trace`. -/
theorem trace_transpose_skewProj_mul_skewProj [Fintype n] [NeZero (2 : R)]
    (A B : Matrix n n R) :
    (skewProj Aᵀ * skewProj B).trace =
      (2 : R)⁻¹ * (Aᵀ * B).trace - (2 : R)⁻¹ * (Aᵀ * Bᵀ).trace := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h1 : (A * Bᵀ).trace = (Aᵀ * B).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have h3 : (A * B).trace = (Aᵀ * Bᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm]
  rw [skewProj_def, skewProj_def, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, h1, h3]
  field_simp; ring
end SkewProjField
end Matrix

/-! ### 2. Standard Orthonormal Basis of $\mathfrak{so}(N)$ -/

namespace Matrix.SpecialOrthogonalGroup
section StandardSoBasis

/-- The standard Frobenius-orthonormal basis matrix
`E_p = (√2 / 2) • (e_{p₁ p₂} - e_{p₂ p₁})` of $\mathfrak{so}(N)$ indexed by upper-triangular
pairs `p : {p : Fin N × Fin N // p.1 < p.2}`. -/
def stdSoBasisMatrix (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    Matrix (Fin N) (Fin N) ℝ :=
  (Real.sqrt 2 / 2) • Matrix.altBasisMatrix p.1.1 p.1.2
/-- Definitional expansion of `stdSoBasisMatrix`. -/
theorem stdSoBasisMatrix_def (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    stdSoBasisMatrix N p = (Real.sqrt 2 / 2) • Matrix.altBasisMatrix p.1.1 p.1.2 := rfl
/-- Entrywise formula for `stdSoBasisMatrix`. -/
@[simp, grind =] theorem stdSoBasisMatrix_apply (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2})
    (a b : Fin N) :
    stdSoBasisMatrix N p a b = (Real.sqrt 2 / 2) *
      ((if p.1.1 = a ∧ p.1.2 = b then 1 else 0) -
        (if p.1.2 = a ∧ p.1.1 = b then 1 else 0)) := by
  rw [stdSoBasisMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.altBasisMatrix_apply]
/-- `stdSoBasisMatrix N p` is skew-symmetric. -/
@[simp] theorem transpose_stdSoBasisMatrix (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    (stdSoBasisMatrix N p)ᵀ = -stdSoBasisMatrix N p := by
  rw [stdSoBasisMatrix_def, Matrix.transpose_smul, Matrix.transpose_altBasisMatrix, smul_neg]
/-- `stdSoBasisMatrix N p` lies in `LieAlgebra.Orthogonal.so (Fin N) ℝ`. -/
theorem stdSoBasisMatrix_mem_so (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    stdSoBasisMatrix N p ∈ LieAlgebra.Orthogonal.so (Fin N) ℝ :=
  (LieAlgebra.Orthogonal.mem_so (Fin N) ℝ _).mpr (transpose_stdSoBasisMatrix N p)
/-- `stdSoBasisMatrix N p` packaged in `LieAlgebra.Orthogonal.so (Fin N) ℝ`. -/
def stdSoLieMatrix (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    LieAlgebra.Orthogonal.so (Fin N) ℝ :=
  ⟨stdSoBasisMatrix N p, stdSoBasisMatrix_mem_so N p⟩
/-- Coercion of `stdSoLieMatrix N p` to matrices is `stdSoBasisMatrix N p`. -/
@[simp, grind =] theorem coe_stdSoLieMatrix (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    (stdSoLieMatrix N p : Matrix (Fin N) (Fin N) ℝ) = stdSoBasisMatrix N p := rfl
private lemma sqrt_two_div_two_mul_self :
    (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (2 : ℝ)⁻¹ := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
    _ = 2 / 4 := by rw [hsq]
    _ = (2 : ℝ)⁻¹ := by norm_num

/-- **Frobenius trace orthonormality** of `stdSoBasisMatrix`:
`((stdSoBasisMatrix N p)ᵀ * stdSoBasisMatrix N q).trace = if p = q then 1 else 0`. -/
@[grind =] theorem trace_transpose_stdSoBasisMatrix_mul (N : ℕ)
    (p q : {p : Fin N × Fin N // p.1 < p.2}) :
    ((stdSoBasisMatrix N p)ᵀ * stdSoBasisMatrix N q).trace = if p = q then 1 else 0 := by
  rw [transpose_stdSoBasisMatrix, Matrix.neg_mul, Matrix.trace_neg, stdSoBasisMatrix_def,
    stdSoBasisMatrix_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Matrix.trace_altBasisMatrix_mul_of_transpose_eq_neg
      (Matrix.transpose_altBasisMatrix q.1.1 q.1.2)]
  have hskew : (Matrix.altBasisMatrix q.1.1 q.1.2 : Matrix (Fin N) (Fin N) ℝ) p.1.2 p.1.1 =
      -(Matrix.altBasisMatrix q.1.1 q.1.2 : Matrix (Fin N) (Fin N) ℝ) p.1.1 p.1.2 := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun (Matrix.transpose_altBasisMatrix (R := ℝ) q.1.1 q.1.2) p.1.1) p.1.2
  rw [hskew, Matrix.altBasisMatrix_apply]
  have hno : ¬(q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := by
    rintro ⟨h1, h2⟩; have := p.2; have := q.2; omega
  simp only [hno, ↓reduceIte, sub_zero, mul_neg, neg_neg]
  by_cases hpq : p = q
  · subst hpq
    simp only [and_self, ↓reduceIte, mul_one, isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, IsUnit.div_mul_cancel]
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  · have hne : ¬(q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ ↦
      hpq (Subtype.ext (Prod.ext h1.symm h2.symm))
    simp [hpq, hne]

/-- Trace pairing `(Aᵀ * stdSoBasisMatrix N p).trace` extracts `(√2 / 2) * (A p₁ p₂ - A p₂ p₁)`. -/
theorem trace_transpose_mul_stdSoBasisMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    (Aᵀ * stdSoBasisMatrix N p).trace =
      (Real.sqrt 2 / 2) * (A p.1.1 p.1.2 - A p.1.2 p.1.1) := by
  rw [stdSoBasisMatrix_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.altBasisMatrix_def, Matrix.mul_sub, Matrix.trace_sub]
  have hsingle (a b : Fin N) : (Aᵀ * Matrix.single a b (1 : ℝ)).trace = A a b := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      mul_ite, mul_one, mul_zero, Matrix.transpose_apply]
    rw [Finset.sum_eq_single b (fun x _ hxb ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hxb.symm])
      (fun hb ↦ absurd (Finset.mem_univ b) hb),
      Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp
  rw [hsingle, hsingle]

/-- **Basis expansion of skew-symmetrization**: every `Matrix.skewProj A` expands in the standard
orthonormal basis `stdSoBasisMatrix N`. -/
theorem skewProj_eq_sum_stdSoBasisMatrix (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.skewProj A =
      ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        (Aᵀ * stdSoBasisMatrix N p).trace • stdSoBasisMatrix N p := by
  ext a b; rw [Matrix.skewProj_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, trace_transpose_mul_stdSoBasisMatrix,
    stdSoBasisMatrix_apply]
  have hterm (p : {p : Fin N × Fin N // p.1 < p.2}) :
      (Real.sqrt 2 / 2) * (A p.1.1 p.1.2 - A p.1.2 p.1.1) *
        ((Real.sqrt 2 / 2) * ((if p.1.1 = a ∧ p.1.2 = b then (1 : ℝ) else 0) -
          (if p.1.2 = a ∧ p.1.1 = b then 1 else 0))) =
      (2 : ℝ)⁻¹ * (A p.1.1 p.1.2 - A p.1.2 p.1.1) *
        ((if p.1.1 = a ∧ p.1.2 = b then (1 : ℝ) else 0) -
          (if p.1.2 = a ∧ p.1.1 = b then 1 else 0)) := by
    calc _ = ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) * (A p.1.1 p.1.2 - A p.1.2 p.1.1) *
          ((if p.1.1 = a ∧ p.1.2 = b then (1 : ℝ) else 0) -
            (if p.1.2 = a ∧ p.1.1 = b then 1 else 0)) := by ring
      _ = _ := by rw [sqrt_two_div_two_mul_self]
  simp_rw [hterm]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Finset.sum_eq_single ⟨(a, b), hab⟩]
    · have hno : ¬(b = a ∧ a = b) := fun ⟨h, _⟩ ↦ hab.ne h.symm; simp [hno]
    · intro p _ hp
      have h1 : ¬(p.1.1 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Subtype.ext (Prod.ext h1 h2))
      have h2 : ¬(p.1.2 = a ∧ p.1.1 = b) := by rintro ⟨h21, h22⟩; have := p.2; omega
      simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero]
    · simp
    · intro p _
      have h1 : ¬(p.1.1 = a ∧ p.1.2 = a) := fun ⟨h1, h2⟩ ↦ p.2.ne (h1.trans h2.symm)
      have h2 : ¬(p.1.2 = a ∧ p.1.1 = a) := fun ⟨h1, h2⟩ ↦ p.2.ne (h2.trans h1.symm)
      simp [h1, h2]
  · rw [Finset.sum_eq_single ⟨(b, a), hba⟩]
    · have hno : ¬(b = a ∧ a = b) := fun ⟨h, _⟩ ↦ hba.ne h; simp [hno]; ring
    · intro p _ hp
      have h1 : ¬(p.1.1 = a ∧ p.1.2 = b) := by rintro ⟨h11, h12⟩; have := p.2; omega
      have h2 : ¬(p.1.2 = a ∧ p.1.1 = b) := fun ⟨h21, h22⟩ ↦ hp (Subtype.ext (Prod.ext h22 h21))
      simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Every `X ∈ LieAlgebra.Orthogonal.so (Fin N) ℝ` expands in `stdSoBasisMatrix N`. -/
theorem eq_sum_stdSoBasisMatrix_of_mem_so (N : ℕ) {X : Matrix (Fin N) (Fin N) ℝ}
    (hX : X ∈ LieAlgebra.Orthogonal.so (Fin N) ℝ) :
    X = ∑ p : {p : Fin N × Fin N // p.1 < p.2},
      (Xᵀ * stdSoBasisMatrix N p).trace • stdSoBasisMatrix N p := by
  conv_lhs => rw [← Matrix.skewProj_eq_self_of_transpose_eq_neg
    ((LieAlgebra.Orthogonal.mem_so (Fin N) ℝ X).mp hX)]
  exact skewProj_eq_sum_stdSoBasisMatrix N X

/-- **Parseval identity in $\mathfrak{so}(N)$**: for any `A, B : Matrix (Fin N) (Fin N) ℝ`,
`∑ p, (Aᵀ * E_p).trace * (Bᵀ * E_p).trace = (Matrix.skewProj Aᵀ * Matrix.skewProj B).trace`. -/
theorem sum_trace_mul_stdSoBasisMatrix_eq (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    (∑ p : {p : Fin N × Fin N // p.1 < p.2},
        (Aᵀ * stdSoBasisMatrix N p).trace * (Bᵀ * stdSoBasisMatrix N p).trace) =
      (Matrix.skewProj Aᵀ * Matrix.skewProj B).trace := by
  rw [show Matrix.skewProj Aᵀ = (Matrix.skewProj A)ᵀ by
    rw [Matrix.skewProj_transpose, Matrix.transpose_skewProj]]
  conv_rhs =>
    rw [skewProj_eq_sum_stdSoBasisMatrix N A, skewProj_eq_sum_stdSoBasisMatrix N B,
      Matrix.transpose_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_transpose_stdSoBasisMatrix_mul]
  simp

/-- **Casimir / square-sum identity for `stdSoBasisMatrix`**:
`∑ p, E_p * E_pᵀ = ((N - 1) / 2) • (1 : Matrix (Fin N) (Fin N) ℝ)` for all `N : ℕ`. -/
theorem sum_stdSoBasisMatrix_mul_transpose (N : ℕ) :
    (∑ p : {p : Fin N × Fin N // p.1 < p.2},
        stdSoBasisMatrix N p * (stdSoBasisMatrix N p)ᵀ) =
      (((N : ℝ) - 1) / 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext a b; rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hterm (p : {p : Fin N × Fin N // p.1 < p.2}) :
      (stdSoBasisMatrix N p * (stdSoBasisMatrix N p)ᵀ) a b =
        if a = b then (if p.1.1 = a ∨ p.1.2 = a then (2 : ℝ)⁻¹ else 0) else 0 := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, stdSoBasisMatrix_apply]
    have hmul (k : Fin N) :
        (Real.sqrt 2 / 2) * ((if p.1.1 = a ∧ p.1.2 = k then (1 : ℝ) else 0) -
            (if p.1.2 = a ∧ p.1.1 = k then 1 else 0)) *
          ((Real.sqrt 2 / 2) * ((if p.1.1 = b ∧ p.1.2 = k then (1 : ℝ) else 0) -
            (if p.1.2 = b ∧ p.1.1 = k then 1 else 0))) =
        (2 : ℝ)⁻¹ * ((if p.1.1 = a ∧ p.1.2 = k then (1 : ℝ) else 0) -
            (if p.1.2 = a ∧ p.1.1 = k then 1 else 0)) *
          ((if p.1.1 = b ∧ p.1.2 = k then (1 : ℝ) else 0) -
            (if p.1.2 = b ∧ p.1.1 = k then 1 else 0)) := by
      calc _ = ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) *
            ((if p.1.1 = a ∧ p.1.2 = k then (1 : ℝ) else 0) -
              (if p.1.2 = a ∧ p.1.1 = k then 1 else 0)) *
            ((if p.1.1 = b ∧ p.1.2 = k then (1 : ℝ) else 0) -
              (if p.1.2 = b ∧ p.1.1 = k then 1 else 0)) := by ring
        _ = _ := by rw [sqrt_two_div_two_mul_self]
    simp_rw [hmul]; have hne := p.2.ne
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      by_cases h1 : p.1.1 = a
      · subst h1; rw [Finset.sum_eq_single p.1.2]
        · simp [hne.symm]
        · intro k _ hk; have hno : ¬(p.1.2 = p.1.1 ∧ p.1.1 = k) := fun ⟨h, _⟩ ↦ hne h.symm
          simp [hk.symm, hno]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · by_cases h2 : p.1.2 = a
        · subst h2; rw [Finset.sum_eq_single p.1.1]
          · simp [hne]
          · intro k _ hk; have hno : ¬(p.1.1 = p.1.2 ∧ p.1.2 = k) := fun ⟨h, _⟩ ↦ hne h
            simp [hk.symm, hno]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [h1, h2]
    · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk2 : k = p.1.2
      · subst hk2; have hno : ¬(p.1.2 = a ∧ p.1.1 = p.1.2) := fun ⟨_, h⟩ ↦ hne h
        have hno' : ¬(p.1.2 = b ∧ p.1.1 = p.1.2) := fun ⟨_, h⟩ ↦ hne h
        simp only [and_true, hno, hno', ↓reduceIte, sub_zero]
        by_cases ha : p.1.1 = a
        · simp only [ha, hab, ↓reduceIte, mul_one, mul_zero]
        · simp only [ha, ↓reduceIte, mul_zero, zero_mul]
      · by_cases hk1 : k = p.1.1
        · subst hk1; have hno : ¬(p.1.1 = a ∧ p.1.2 = p.1.1) := fun ⟨_, h⟩ ↦ hne h.symm
          have hno' : ¬(p.1.1 = b ∧ p.1.2 = p.1.1) := fun ⟨_, h⟩ ↦ hne h.symm
          simp only [hno, hno', and_true, ↓reduceIte, zero_sub]
          by_cases ha : p.1.2 = a
          · simp only [ha, hab, ↓reduceIte, mul_neg, mul_zero, neg_zero]
          · simp only [ha, ↓reduceIte, neg_zero, mul_zero, zero_mul]
        · simp [Ne.symm hk1, Ne.symm hk2]
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, mul_one]
    let e : {k : Fin N // k ≠ a} ≃
        {p : {p : Fin N × Fin N // p.1 < p.2} // p.1.1 = a ∨ p.1.2 = a} :=
      { toFun k := if h : k.1 < a then ⟨⟨(k.1, a), h⟩, Or.inr rfl⟩
          else ⟨⟨(a, k.1), lt_of_le_of_ne (not_lt.mp h) k.2.symm⟩, Or.inl rfl⟩
        invFun p := if h : p.1.1.1 = a then ⟨p.1.1.2, (h ▸ p.1.2).ne'⟩
          else ⟨p.1.1.1, fun h0 ↦ p.1.2.ne.symm ((p.2.resolve_left h).trans h0.symm)⟩
        left_inv k := by
          apply Subtype.ext; dsimp only; by_cases h1 : k.1 < a
          · simp only [h1, ↓reduceDIte, h1.ne]
          · simp only [h1, ↓reduceDIte]
        right_inv p := by
          rcases p with ⟨⟨⟨i, j⟩, hij⟩, hmem⟩
          apply Subtype.ext; apply Subtype.ext; dsimp only; by_cases h1 : i = a
          · have hnot : ¬j < a := not_lt.mpr (h1 ▸ hij).le
            subst h1; simp only [↓reduceDIte, hnot]
          · have hj : j = a := hmem.resolve_left h1
            have hlt : i < a := hj ▸ hij
            subst hj; simp only [h1, ↓reduceDIte, hlt] }
    have hcard : (Finset.univ.filter fun p : {p : Fin N × Fin N // p.1 < p.2} ↦
        p.1.1 = a ∨ p.1.2 = a).card = N - 1 := by
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard,
      Nat.cast_sub a.pos, Nat.cast_one]
    ring
  · simp [hab]

/-- Cardinality of `{p : Fin N × Fin N // p.1 < p.2}` is `N * (N - 1) / 2`. -/
@[simp] theorem card_upperPair (N : ℕ) :
    Fintype.card {p : Fin N × Fin N // p.1 < p.2} = N * (N - 1) / 2 := by
  let e : {p : Fin N × Fin N // p.1 < p.2} ≃ Σ j : Fin N, Fin j.1 :=
    { toFun p := ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
      invFun q := ⟨(⟨q.2.1, q.2.2.trans q.1.isLt⟩, q.1), q.2.2⟩
      left_inv _ := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
      right_inv _ := Sigma.ext rfl (heq_of_eq (Fin.ext rfl)) }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) N, Finset.sum_range_id]

/-- Dimension of `LieAlgebra.Orthogonal.so (Fin N) ℝ` over `ℝ` is `N * (N - 1) / 2`. -/
@[simp] theorem finrank_so (N : ℕ) :
    Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin N) ℝ) = N * (N - 1) / 2 := by
  have hlin : LinearIndependent ℝ (stdSoLieMatrix N) := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have h0 := congrArg (fun X : LieAlgebra.Orthogonal.so (Fin N) ℝ ↦
      ((stdSoBasisMatrix N p)ᵀ * (X : Matrix (Fin N) (Fin N) ℝ)).trace) hc
    have hcoe : ((∑ i : {p : Fin N × Fin N // p.1 < p.2}, c i • stdSoLieMatrix N i :
        LieAlgebra.Orthogonal.so (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
        ∑ i : {p : Fin N × Fin N // p.1 < p.2}, c i • stdSoBasisMatrix N i := by
      simp [coe_stdSoLieMatrix]
    rw [ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.trace_zero] at h0
    rw [hcoe, Matrix.mul_sum, Matrix.trace_sum] at h0
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_transpose_stdSoBasisMatrix_mul, mul_ite, mul_one, mul_zero] at h0
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h0
  have hspan : Submodule.span ℝ (Set.range (stdSoLieMatrix N)) = ⊤ := by
    rw [eq_top_iff]; intro X _
    have hX : X = ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        ((X : Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace • stdSoLieMatrix N p := by
      apply Subtype.ext
      have hcoe : ((∑ p : {p : Fin N × Fin N // p.1 < p.2},
          ((X : Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace •
            stdSoLieMatrix N p : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
            Matrix (Fin N) (Fin N) ℝ) =
          ∑ p : {p : Fin N × Fin N // p.1 < p.2},
            ((X : Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace •
              stdSoBasisMatrix N p := by simp [coe_stdSoLieMatrix]
      rw [hcoe]; exact eq_sum_stdSoBasisMatrix_of_mem_so N X.2
    rw [hX]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hlin hspan.ge), card_upperPair]

end StandardSoBasis
end Matrix.SpecialOrthogonalGroup
end

/-! ### 3. Native Smooth Real Lie Group Structure on $SO(N)$ -/

public section
namespace Matrix.SpecialOrthogonalGroup

section ModelSetup
/-- Topology underlying the Frobenius norm on `Matrix m n α` (definitionally equal to the
canonical product topology). -/
protected abbrev frobeniusTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace
private theorem frobeniusTopologicalSpace_eq (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] :
    SpecialOrthogonalGroup.frobeniusTopologicalSpace m n α =
      (inferInstance : TopologicalSpace (Matrix m n α)) := rfl
private theorem frobeniusContinuousStarAux (N : ℕ) :
    @ContinuousStar (Matrix (Fin N) (Fin N) ℝ)
      (SpecialOrthogonalGroup.frobeniusTopologicalSpace (Fin N) (Fin N) ℝ) _ :=
  (frobeniusTopologicalSpace_eq (Fin N) (Fin N) ℝ) ▸
    (inferInstance : ContinuousStar (Matrix (Fin N) (Fin N) ℝ))
/-- Canonical `Pi` subspace topology on `Matrix.specialOrthogonalGroup (Fin N) ℝ`, matching
the global `instTopologicalSpaceSubtype` syntactically even when `frobeniusTopologicalSpace` is
active locally on matrices. -/
protected abbrev soTopologicalSpacePi (N : ℕ) :
    TopologicalSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  @instTopologicalSpaceSubtype _ _ instTopologicalSpaceMatrix
/-- Finite real matrices are complete for the Frobenius uniformity. -/
protected theorem frobeniusCompleteSpace (N : ℕ) :
    @CompleteSpace (Matrix (Fin N) (Fin N) ℝ)
      (Matrix.frobeniusNormedRing (m := Fin N) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin N → Fin N → ℝ))

/-- The canonical Euclidean coordinate model space `Fin (N * (N - 1) / 2) → ℝ` of dimension
`N * (N - 1) / 2` for `Matrix.specialOrthogonalGroup (Fin N) ℝ`. -/
abbrev Model (N : ℕ) : Type := Fin (N * (N - 1) / 2) → ℝ
/-- The canonical boundaryless model with corners for `Matrix.specialOrthogonalGroup (Fin N) ℝ`. -/
abbrev model (N : ℕ) : ModelWithCorners ℝ (Model N) (Model N) := 𝓘(ℝ, Model N)
/-- Dimension of `Model N` over `ℝ` is `N * (N - 1) / 2`. -/
theorem finrank_model (N : ℕ) : Module.finrank ℝ (Model N) = N * (N - 1) / 2 :=
  Module.finrank_fin_fun ℝ
end ModelSetup

section LieGroupStructure
open scoped Matrix.Norms.Frobenius
open TauCeti.Lie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] SpecialOrthogonalGroup.frobeniusTopologicalSpace
  SpecialOrthogonalGroup.frobeniusCompleteSpace frobeniusContinuousStarAux
attribute [local instance 1100] SpecialOrthogonalGroup.soTopologicalSpacePi
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private def glSpecialUnitaryContinuousMulEquiv (N : ℕ) :
    TauCeti.GLSpecialUnitary (Fin N) ℝ ≃ₜ* Matrix.specialOrthogonalGroup (Fin N) ℝ where
  toFun g := ⟨((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ),
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.2⟩
  invFun A := ⟨Unitary.toUnits ⟨A.1, A.2.1⟩,
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr A.2⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  continuous_toFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (Unitary.continuous_toUnits.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- An atlas making `Matrix.specialOrthogonalGroup (Fin N) ℝ` a smooth Lie group with a smooth
matrix embedding into `Matrix (Fin N) (Fin N) ℝ` under the Frobenius norm. -/
structure IsLieGroupAtlas (N : ℕ)
    (c : ChartedSpace (Model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)) : Prop where
  /-- Smooth real manifold structure. -/
  isManifold : let _ := c
    IsManifold (model N) ∞ (Matrix.specialOrthogonalGroup (Fin N) ℝ)
  /-- Smooth embedding into `Matrix (Fin N) (Fin N) ℝ`. -/
  isSmoothEmbedding_subtypeVal : let _ := c
    Manifold.IsSmoothEmbedding (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
      (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (A : Matrix (Fin N) (Fin N) ℝ))
  /-- Smooth group multiplication and inversion. -/
  lieGroup : let _ := c
    LieGroup (model N) ∞ (Matrix.specialOrthogonalGroup (Fin N) ℝ)

private lemma isClosed_glSpecialUnitary_frobenius (N : ℕ) :
    IsClosed ((TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (GL (Fin N) ℝ)) :
      Set (GL (Fin N) ℝ)) := by
  rw [TauCeti.GLSpecialUnitary.coe_eq_preimage]
  exact (TauCeti.Matrix.isClosed_specialUnitaryGroup (n := Fin N) (𝕜 := ℝ)).preimage
    Units.continuous_val

private lemma unitsLieAlgebraLieEquiv_symm_mem_glSpecialUnitary_iff (N : ℕ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
          (TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (Matrix (Fin N) (Fin N) ℝ)ˣ) ↔
      A ∈ LieAlgebra.Orthogonal.so (Fin N) ℝ := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (isClosed_glSpecialUnitary_frobenius N) A]
  simp only [TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup, TauCeti.expUnit_coe]
  refine ⟨fun h ↦ (Matrix.mem_so_iff_mem_skewAdjoint A).mpr
      ((TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint A).mp
        fun t ↦ (Matrix.mem_specialUnitaryGroup_iff.mp (h t)).1),
    fun hA t ↦ ?_⟩
  have hsmul : t • A ∈ LieAlgebra.Orthogonal.so (Fin N) ℝ :=
    (LieAlgebra.Orthogonal.so (Fin N) ℝ).smul_mem t hA
  exact Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      ((Matrix.mem_so_iff_mem_skewAdjoint (t • A)).mp hsmul),
      Matrix.det_exp_eq_one_of_transpose_eq_neg (t • A)
        ((LieAlgebra.Orthogonal.mem_so (Fin N) ℝ (t • A)).mp hsmul)⟩

private def lieSubalgebraEquivSo (N : ℕ) :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
        (TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (Matrix (Fin N) (Fin N) ℝ)ˣ) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin N) ℝ :=
  LieEquiv.ofSubalgebras _ _ (unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ)) (by
    ext A; simp only [Submodule.mem_map_equiv, LieSubalgebra.mem_map_submodule]
    exact unitsLieAlgebraLieEquiv_symm_mem_glSpecialUnitary_iff N A)

private lemma mfderiv_units_val_apply (N : ℕ) (u : (Matrix (Fin N) (Fin N) ℝ)ˣ)
    (w : TangentSpace 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) u) :
    (mfderiv 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
      (Units.val : (Matrix (Fin N) (Fin N) ℝ)ˣ → Matrix (Fin N) (Fin N) ℝ) u w :
      Matrix (Fin N) (Fin N) ℝ) = (w : Matrix (Fin N) (Fin N) ℝ) := by
  let R := Matrix (Fin N) (Fin N) ℝ
  have hw : writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) u Units.val =ᶠ[𝓝 (u : R)] id := by
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨u, rfl⟩] with y hy
    obtain ⟨v, rfl⟩ := hy
    have htarget : (v : R) ∈ (chartAt R u).target := by
      change (v : R) ∈ (Units.isOpenEmbedding_val.toOpenPartialHomeomorph Units.val).target
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨v, rfl⟩
    have hv : Units.val ((chartAt R u).symm (v : R)) = (v : R) := (chartAt R u).right_inv htarget
    simpa [writtenInExtChartAt, extChartAt] using hv
  have hder : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) u Units.val)
      (ContinuousLinearMap.id ℝ R) (extChartAt 𝓘(ℝ, R) u u) := by
    have hpt : extChartAt 𝓘(ℝ, R) u u = (u : R) := by simp [extChartAt]
    rw [hpt]; exact (hasFDerivAt_id (u : R)).congr_of_eventuallyEq hw
  rw [((Units.contMDiff_val (R := R) (n := ∞)).mdifferentiable (by simp) u).mfderiv_abuse]
  change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) u Units.val)
      (Set.range (𝓘(ℝ, R))) (extChartAt 𝓘(ℝ, R) u u) w = (w : R)
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, hder.fderiv]; rfl

private theorem exists_nativeStructure (N : ℕ) :
    ∃ c : ChartedSpace (Model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ),
      IsLieGroupAtlas N c := by
  let _ : FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (Matrix (Fin N) (Fin N) ℝ)ˣ) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (n := ∞)
        (by simp) (1 : (Matrix (Fin N) (Fin N) ℝ)ˣ))
  let Lsub := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
    (TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (GL (Fin N) ℝ))).toSubmodule
  have hfin : Module.finrank ℝ Lsub = Module.finrank ℝ (Model N) := by
    have h1 : Module.finrank ℝ Lsub = Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin N) ℝ) :=
      (lieSubalgebraEquivSo N).toLinearEquiv.finrank_eq
    rw [h1, finrank_so N, finrank_model N]
  let eModel : Lsub ≃L[ℝ] Model N :=
    (LinearEquiv.ofFinrankEq Lsub (Model N) hfin).toContinuousLinearEquiv
  let _ : T2Space (GL (Fin N) ℝ) :=
    (𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)).t2Space_of_lieGroup ∞
  obtain ⟨q, Φ, _, h1Φ, hslice, hΦ, hΦsymm⟩ :=
    exists_isSliceChart_of_isClosed_subgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
      (isClosed_glSpecialUnitary_frobenius N)
  let E := eModel.prodCongr (ContinuousLinearEquiv.refl ℝ q)
  let Ψ : OpenPartialHomeomorph (GL (Fin N) ℝ) (Model N × q) :=
    Φ.transHomeomorph E.toHomeomorph
  have h1Ψ : (1 : GL (Fin N) ℝ) ∈ Ψ.source := by simpa [Ψ] using h1Φ
  have hsliceΨ : TauCeti.IsSliceChart Ψ ((Set.univ : Set (Model N)) ×ˢ ({0} : Set q))
      ((TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (GL (Fin N) ℝ)) : Set (GL (Fin N) ℝ)) := by
    refine TauCeti.isSliceChart_iff.2 fun x hx ↦ ?_
    have hxΦ : x ∈ Φ.source := by simpa [Ψ] using hx
    have h := TauCeti.isSliceChart_iff.1 hslice x hxΦ
    simpa [Ψ, E] using h
  have hΨ : ContMDiffOn 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) 𝓘(ℝ, Model N × q) ∞ Ψ Ψ.source :=
    E.toContinuousLinearMap.contMDiff.comp_contMDiffOn (by simpa [Ψ] using hΦ)
  have hΨsymm : ContMDiffOn 𝓘(ℝ, Model N × q) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
      Ψ.symm Ψ.target := by
    refine (hΦsymm.comp E.symm.toContinuousLinearMap.contMDiff.contMDiffOn fun z hz ↦ ?_)
    simpa [Ψ] using hz
  let Ksub := (TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (GL (Fin N) ℝ))
  let _ : ContinuousMul (GL (Fin N) ℝ) :=
    continuousMul_of_contMDiffMul 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
  let _ : ChartedSpace (Model N) Ksub := Ksub.chartedSpaceOfIsSliceChart Ψ hsliceΨ h1Ψ
  let _ : LieGroup (model N) ∞ Ksub := Ksub.lieGroup_chartedSpaceOfIsSliceChart Ψ hsliceΨ h1Ψ
    hΨ hΨsymm
  have hsubVal : ContMDiff (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
      (fun x : Ksub ↦ (x : GL (Fin N) ℝ)) :=
    Ksub.contMDiff_subtypeVal_chartedSpaceOfIsSliceChart Ψ hsliceΨ h1Ψ hΨsymm
  have himmK (k : Ksub) : Function.Injective
      (mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (fun x : Ksub ↦ (x : GL (Fin N) ℝ)) k) :=
    (Ksub.isDiffImmersionAt_subtypeVal_chartedSpaceOfIsSliceChart Ψ hsliceΨ h1Ψ hΨ hΨsymm
      (by simp) k).mfderiv_injective
  let e := glSpecialUnitaryContinuousMulEquiv N
  let c := e.symm.toHomeomorph.pullbackChartedSpace (H := Model N)
  let _ : ChartedSpace (Model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ) := c
  have hm : IsManifold (model N) ∞ (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    e.symm.toHomeomorph.pullback_isManifold (model N) ∞
  let φ := e.symm.toHomeomorph.pullbackDiffeomorph (model N) ∞
  let _ : IsManifold (model N) ∞ (Matrix.specialOrthogonalGroup (Fin N) ℝ) := hm
  have heq : (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (A : Matrix (Fin N) (Fin N) ℝ)) =
      fun A ↦ (((φ A : TauCeti.GLSpecialUnitary (Fin N) ℝ) : GL (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) := by
    funext A; simp only [φ, Homeomorph.coe_pullbackDiffeomorph]; rfl
  have h1 : ContMDiff (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
      (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (A : Matrix (Fin N) (Fin N) ℝ)) :=
    heq ▸ Units.contMDiff_val.comp (hsubVal.comp φ.contMDiff)
  let innerMap : Matrix.specialOrthogonalGroup (Fin N) ℝ → (Matrix (Fin N) (Fin N) ℝ)ˣ :=
    (fun k : TauCeti.GLSpecialUnitary (Fin N) ℝ ↦ (k : GL (Fin N) ℝ)) ∘ φ
  have hinj : ∀ A : Matrix.specialOrthogonalGroup (Fin N) ℝ,
      Function.Injective (mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦
          (B : Matrix (Fin N) (Fin N) ℝ)) A) := by
    intro A v₁ v₂ hv
    have hinner (v : TangentSpace (model N) A) :
        (mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
          (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦
            (B : Matrix (Fin N) (Fin N) ℝ)) A v : Matrix (Fin N) (Fin N) ℝ) =
          mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) innerMap A v := by
      have hcomp := mfderiv_comp_apply (I := model N) (I' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
        (I'' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (x := A)
        ((Units.contMDiff_val (n := ∞)).mdifferentiable (by simp) _)
        ((hsubVal.comp φ.contMDiff).mdifferentiable (by simp) A) v
      rw [← mfderiv_units_val_apply N _
        (mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) innerMap A v), ← hcomp]
      exact congrArg (fun f ↦ mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) f A v) heq
    have hv' : mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) innerMap A v₁ =
        mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) innerMap A v₂ :=
      (hinner v₁).symm.trans ((congrArg (fun x ↦ (x : Matrix (Fin N) (Fin N) ℝ)) hv).trans
        (hinner v₂))
    have hcomp_inner := mfderiv_comp (I := model N) (I' := model N)
      (I'' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) A
      (hsubVal.mdifferentiable (by simp) (φ A))
      (φ.contMDiff.mdifferentiable (by simp) A)
    have hφ_inj : Function.Injective (mfderiv (model N) (model N) φ A) := by
      let L := φ.mfderivToContinuousLinearEquiv (by simp) A
      have hL : (L : TangentSpace (model N) A →L[ℝ] TangentSpace (model N) (φ A)) =
          mfderiv (model N) (model N) φ A := φ.mfderivToContinuousLinearEquiv_coe (by simp)
      rw [← hL]; exact L.injective
    change mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        ((fun k : TauCeti.GLSpecialUnitary (Fin N) ℝ ↦ (k : GL (Fin N) ℝ)) ∘ φ) A v₁ =
        mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        ((fun k : TauCeti.GLSpecialUnitary (Fin N) ℝ ↦ (k : GL (Fin N) ℝ)) ∘ φ) A v₂ at hv'
    rw [hcomp_inner] at hv'
    exact hφ_inj (himmK (φ A) hv')
  have hemb : Topology.IsEmbedding
      (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (A : Matrix (Fin N) (Fin N) ℝ)) := by
    have h : @Topology.IsEmbedding (Matrix.specialOrthogonalGroup (Fin N) ℝ)
        (Matrix (Fin N) (Fin N) ℝ) (@instTopologicalSpaceSubtype _ _
          (SpecialOrthogonalGroup.frobeniusTopologicalSpace (Fin N) (Fin N) ℝ))
        (SpecialOrthogonalGroup.frobeniusTopologicalSpace (Fin N) (Fin N) ℝ)
        (fun A ↦ (A : Matrix (Fin N) (Fin N) ℝ)) := Topology.IsEmbedding.subtypeVal
    exact h
  exact ⟨c, ⟨hm, ⟨h1.isImmersion_of_injective_mfderiv (by simp) hinj, hemb⟩,
    e.symm.lieGroup_pullbackChartedSpace (I := model N) (n := ∞)⟩⟩

/-- Native smooth atlas on `Matrix.specialOrthogonalGroup (Fin N) ℝ` preserving its canonical
`Pi` subspace topology. -/
instance instChartedSpace (N : ℕ) :
    ChartedSpace (Model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  Classical.choose (show ∃ c : ChartedSpace (Model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ),
    IsLieGroupAtlas N c from by exact exists_nativeStructure N)
/-- The chosen native atlas satisfies `IsLieGroupAtlas`. -/
theorem isLieGroupAtlas_instChartedSpace (N : ℕ) : IsLieGroupAtlas N (instChartedSpace N) :=
  Classical.choose_spec (exists_nativeStructure N)
/-- `Matrix.specialOrthogonalGroup (Fin N) ℝ` is a smooth (`C^∞`) real manifold. -/
instance instIsManifold (N : ℕ) :
    IsManifold (model N) ∞ (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  (isLieGroupAtlas_instChartedSpace N).isManifold
/-- `Matrix.specialOrthogonalGroup (Fin N) ℝ` is a smooth real Lie group for its canonical
subspace topology. -/
instance instLieGroup (N : ℕ) :
    LieGroup (model N) ∞ (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  (isLieGroupAtlas_instChartedSpace N).lieGroup
/-- The matrix inclusion `SO(N) → Matrix (Fin N) (Fin N) ℝ` is a smooth embedding with respect to
`Matrix.Norms.Frobenius`. -/
theorem isSmoothEmbedding_subtypeVal (N : ℕ) :
    Manifold.IsSmoothEmbedding (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
      (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (A : Matrix (Fin N) (Fin N) ℝ)) :=
  (isLieGroupAtlas_instChartedSpace N).isSmoothEmbedding_subtypeVal
/-- The matrix inclusion `SO(N) → Matrix (Fin N) (Fin N) ℝ` is smooth under
`Matrix.Norms.Frobenius`. -/
theorem contMDiff_subtypeVal (N : ℕ) :
    ContMDiff (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
      (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (A : Matrix (Fin N) (Fin N) ℝ)) :=
  (isSmoothEmbedding_subtypeVal N).contMDiff
/-- The model vector space `Model N` of `SO(N)` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_model (N : ℕ) : FiniteDimensional ℝ (Model N) := inferInstance
end LieGroupStructure

section LieAlgebraBridge
open scoped Matrix.Norms.Frobenius
open TauCeti.Lie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] SpecialOrthogonalGroup.frobeniusTopologicalSpace
  SpecialOrthogonalGroup.frobeniusCompleteSpace frobeniusContinuousStarAux
attribute [local instance 1100] SpecialOrthogonalGroup.soTopologicalSpacePi
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
private def toGLMonoidHom (N : ℕ) :
    Matrix.specialOrthogonalGroup (Fin N) ℝ →* (Matrix (Fin N) (Fin N) ℝ)ˣ :=
  Unitary.toUnits.comp (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
private def toGLSmoothHom (N : ℕ) :
    ContMDiffMonoidMorphism (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ∞
      (Matrix.specialOrthogonalGroup (Fin N) ℝ) (Matrix (Fin N) (Fin N) ℝ)ˣ where
  toMonoidHom := toGLMonoidHom N
  contMDiff_toFun :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_subtypeVal N)
private lemma mfderiv_toGLSmoothHom_apply (N : ℕ) (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (v : TangentSpace (model N) A) :
    mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (toGLSmoothHom N) A v =
      mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ))
        A v := by
  have hcomp := mfderiv_comp_apply (I := model N) (I' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
    (I'' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (x := A) (g := Units.val) (f := ⇑(toGLSmoothHom N))
    ((Units.contMDiff_val (n := ∞)).mdifferentiable (by simp) _)
    ((toGLSmoothHom N).contMDiff_toFun.mdifferentiable (by simp) A) v
  have hfun : (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ)) =
      Units.val ∘ ⇑(toGLSmoothHom N) := rfl
  rw [← mfderiv_units_val_apply N _
    (mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) ⇑(toGLSmoothHom N) A v), ← hcomp]
  exact congrArg (fun f ↦ mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) f A v) hfun.symm
private def derivationToLieSubalgebraEquiv (N : ℕ) :
    LeftInvariantDerivation (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ) ≃ₗ⁅ℝ⁆
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
        (TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (Matrix (Fin N) (Fin N) ℝ)ˣ) := by
  let _ : FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (Matrix (Fin N) (Fin N) ℝ)ˣ) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (n := ∞)
        (by simp) (1 : (Matrix (Fin N) (Fin N) ℝ)ˣ))
  let φ := toGLSmoothHom N
  have hinj : Function.Injective (lieMap φ) := by
    apply ContMDiffMonoidMorphism.lieMap_injective_of_mfderiv_injective
    intro v w hvw
    apply (isSmoothEmbedding_subtypeVal N).isImmersion.mfderiv_injective (by simp) 1
    rw [← mfderiv_toGLSmoothHom_apply, ← mfderiv_toGLSmoothHom_apply]; exact hvw
  have hle : (lieMap φ).range ≤
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
        (TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (Matrix (Fin N) (Fin N) ℝ)ˣ) := by
    apply range_lieMap_le_lieSubalgebraOfSubgroup φ
    rintro _ ⟨A, rfl⟩; exact TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mpr A.2
  have heq : (lieMap φ).range =
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
        (TauCeti.GLSpecialUnitary (Fin N) ℝ : Subgroup (Matrix (Fin N) (Fin N) ℝ)ˣ) := by
    apply LieSubalgebra.toSubmodule_injective
    apply Submodule.eq_of_le_of_finrank_eq hle
    let _ : T2Space (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
      (isSmoothEmbedding_subtypeVal N).isEmbedding.t2Space
    have h1 := finrank_leftInvariantDerivation_eq_modelVectorSpace
      (ContMDiffMul.isInteriorPoint (I := model N) (G := Matrix.specialOrthogonalGroup (Fin N) ℝ)
        (n := ∞) (by simp) 1)
    have h2 : Module.finrank ℝ
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
          (TauCeti.GLSpecialUnitary (Fin N) ℝ :
            Subgroup (Matrix (Fin N) (Fin N) ℝ)ˣ)).toSubmodule =
        Module.finrank ℝ (Model N) := by
      have heq_so := (lieSubalgebraEquivSo N).toLinearEquiv.finrank_eq
      change Module.finrank ℝ
          (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
            (TauCeti.GLSpecialUnitary (Fin N) ℝ :
              Subgroup (Matrix (Fin N) (Fin N) ℝ)ˣ)).toSubmodule = _ at heq_so
      rw [heq_so, finrank_so N, finrank_model N]
    change Module.finrank ℝ (LinearMap.range (lieMap φ).toLinearMap) = _
    rw [LinearMap.finrank_range_of_inj hinj, h1, h2]
  exact ((lieMap φ).equivRangeOfInjective hinj).trans
    (LieEquiv.ofEq _ _ (congrArg SetLike.coe heq))

/-- The canonical Lie-algebra isomorphism identifying `GroupLieAlgebra (model N) SO(N)` with
`LieAlgebra.Orthogonal.so (Fin N) ℝ`. -/
def tangentSpaceEquivSo (N : ℕ) :
    GroupLieAlgebra (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin N) ℝ :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := model N)
      (G := Matrix.specialOrthogonalGroup (Fin N) ℝ)
      (ContMDiffMul.isInteriorPoint (I := model N) (n := ∞) (by simp) 1)).symm.trans
    ((derivationToLieSubalgebraEquiv N).trans (lieSubalgebraEquivSo N))

/-- In ambient matrix coordinates (under `Matrix.Norms.Frobenius`), `tangentSpaceEquivSo N X`
equals the differential at `1` of `Subtype.val` applied to `X`. -/
@[simp, grind =] theorem coe_tangentSpaceEquivSo_apply (N : ℕ)
    (X : GroupLieAlgebra (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) =
      mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (A : Matrix (Fin N) (Fin N) ℝ))
        1 X := by
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := model N)
    (G := Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (ContMDiffMul.isInteriorPoint (I := model N) (n := ∞) (by simp) 1)
  let D := eG.symm X
  have hmap := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap (toGLSmoothHom N) D
  change unitsLieAlgebraLieEquiv (R := Matrix (Fin N) (Fin N) ℝ) (lieMap (toGLSmoothHom N) D) = _
  rw [unitsLieAlgebraLieEquiv_apply, unitsLieAlgebraEquiv_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  have h1' : (toGLSmoothHom N :
      Matrix.specialOrthogonalGroup (Fin N) ℝ → (Matrix (Fin N) (Fin N) ℝ)ˣ) 1 = 1 :=
    map_one (toGLSmoothHom N)
  have hmap' : leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (n := ∞)
        (by simp) (1 : (Matrix (Fin N) (Fin N) ℝ)ˣ)) (lieMap (toGLSmoothHom N) D) =
      (mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ) (toGLSmoothHom N) 1) (eG D) := by
    simpa only [h1'] using hmap
  change @Eq (Matrix (Fin N) (Fin N) ℝ)
    (leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (n := ∞)
        (by simp) (1 : (Matrix (Fin N) (Fin N) ℝ)ˣ)) (lieMap (toGLSmoothHom N) D)) _
  rw [hmap', eG.apply_symm_apply X]
  exact mfderiv_toGLSmoothHom_apply N 1 X

/-- Differentiating `Subtype.val` (under `Matrix.Norms.Frobenius`) along
`mulInvariantVectorField X A` on `SO(N)` yields `A * (tangentSpaceEquivSo N X)`. -/
theorem mfderiv_subtypeVal_mulInvariantVectorField (N : ℕ)
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (X : GroupLieAlgebra (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ))
        A (mulInvariantVectorField X A) =
      (A : Matrix (Fin N) (Fin N) ℝ) *
        ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) := by
  let LA : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
  have hfun : (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ)) ∘
      (A * ·) = LA ∘ (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦
        (B : Matrix (Fin N) (Fin N) ℝ)) := funext fun B ↦ by simp [LA, Submonoid.coe_mul]
  have hleft := mfderiv_comp_apply_of_eq (I := model N) (I' := model N)
    (I'' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) 1
    ((contMDiff_subtypeVal N).mdifferentiable (by simp) A)
    ((contMDiff_mul_left (I := model N) (n := ∞) (a := A)).mdifferentiable (by simp) 1)
    (mul_one A) X
  have hright := mfderiv_comp_apply (I := model N) (I' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
    (I'' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (x := 1) LA.mdifferentiableAt
    ((contMDiff_subtypeVal N).mdifferentiable (by simp) 1) X
  rw [hfun, hright, OneMemClass.coe_one, LA.hasFDerivAt.hasMFDerivAt.mfderiv] at hleft
  change mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
      (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ))
      A (mfderiv (model N) (model N) (A * ·) 1 X) = _
  rw [← hleft]; exact congrArg (LA ·) (coe_tangentSpaceEquivSo_apply N X).symm

/-- Under `tangentSpaceEquivSo N`, the group adjoint action `Ad_A X` acts by matrix conjugation
`A * X * Aᵀ`. -/
@[grind =] theorem coe_tangentSpaceEquivSo_adjointContinuousLinearMap (N : ℕ)
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (X : GroupLieAlgebra (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    ((tangentSpaceEquivSo N (TauCeti.Lie.adjointContinuousLinearMap (I := model N) A X) :
        LieAlgebra.Orthogonal.so (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      (A : Matrix (Fin N) (Fin N) ℝ) *
        ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) *
        (A : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
  let conjMat : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip (A : Matrix (Fin N) (Fin N) ℝ)ᵀ
      |>.comp (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)
        (A : Matrix (Fin N) (Fin N) ℝ))
  have hfun : (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ)) ∘
      TauCeti.Lie.conjDiffeomorph (I := model N) (n := 1) A =
      conjMat ∘ (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦
        (B : Matrix (Fin N) (Fin N) ℝ)) := funext fun B ↦ by
    simp only [Function.comp_apply, TauCeti.Lie.conjDiffeomorph_apply, Submonoid.coe_mul, conjMat]
    rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]; rfl
  have hval1 : MDifferentiableAt (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
      (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ)) 1 :=
    (contMDiff_subtypeVal N).mdifferentiable (by simp) 1
  have hleft := mfderiv_comp_apply_of_eq (I := model N) (I' := model N)
    (I'' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) 1 hval1
    ((TauCeti.Lie.conjDiffeomorph (I := model N) (n := 1) A).mdifferentiable (by simp) 1)
    (by simp) X
  have hright := mfderiv_comp_apply (I := model N) (I' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ))
    (I'' := 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)) (x := 1) conjMat.mdifferentiableAt hval1 X
  rw [hfun, hright, OneMemClass.coe_one, conjMat.hasFDerivAt.hasMFDerivAt.mfderiv] at hleft
  rw [coe_tangentSpaceEquivSo_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
  change mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
      (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ))
      1 (mfderiv (model N) (model N)
        (TauCeti.Lie.conjDiffeomorph (I := model N) (n := 1) A) 1 X) = _
  rw [← hleft]; exact congrArg (conjMat ·) (coe_tangentSpaceEquivSo_apply N X).symm
end LieAlgebraBridge
end Matrix.SpecialOrthogonalGroup
end

/-! ### 4. Connectedness, Bi-Invariant Frobenius Metric, Haar Bridge, and Witnesses -/

@[expose] public section
namespace Matrix.SpecialOrthogonalGroup

section BiInvariantGeometry
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
/-- `Matrix.specialOrthogonalGroup (Fin N) ℝ` is path-connected for every `N : ℕ`. -/
theorem pathConnectedSpace (N : ℕ) :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ) := inferInstance
/-- `Matrix.specialOrthogonalGroup (Fin N) ℝ` is connected for every `N : ℕ`. -/
theorem connectedSpace (N : ℕ) :
    ConnectedSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ) := inferInstance
private lemma coe_tangentSpaceEquivSo_add (N : ℕ)
    (X Y : TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    ((tangentSpaceEquivSo N (X + Y) : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) =
      ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) +
        ((tangentSpaceEquivSo N Y : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ) :=
  congrArg (fun Z : LieAlgebra.Orthogonal.so (Fin N) ℝ ↦ (Z : Matrix (Fin N) (Fin N) ℝ))
    ((tangentSpaceEquivSo N).toLinearEquiv.map_add X Y)
private lemma coe_tangentSpaceEquivSo_smul (N : ℕ) (c : ℝ)
    (X : TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    ((tangentSpaceEquivSo N (c • X) : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) =
      c • ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) :=
  congrArg (fun Z : LieAlgebra.Orthogonal.so (Fin N) ℝ ↦ (Z : Matrix (Fin N) (Fin N) ℝ))
    ((tangentSpaceEquivSo N).toLinearEquiv.map_smul c X)

/-- The canonical $\mathrm{Ad}$-invariant Frobenius inner product on `T₁SO(N)`. -/
def frobeniusForm (N : ℕ) :
    TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ) →L[ℝ]
      TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Y ↦
            ((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ *
              (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)).trace
          map_add' := fun Y₁ Y₂ ↦ by
            rw [coe_tangentSpaceEquivSo_add, Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun c Y ↦ by
            change Matrix.trace ((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ * _) =
              c • _
            rw [coe_tangentSpaceEquivSo_smul, Matrix.mul_smul, Matrix.trace_smul] }
      map_add' := fun X₁ X₂ ↦ by
        ext Y
        change Matrix.trace (((tangentSpaceEquivSo N (X₁ + X₂) :
            LieAlgebra.Orthogonal.so (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)) =
          Matrix.trace ((tangentSpaceEquivSo N X₁ : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)) +
          Matrix.trace ((tangentSpaceEquivSo N X₂ : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ))
        rw [coe_tangentSpaceEquivSo_add, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X ↦ by
        ext Y
        change Matrix.trace (((tangentSpaceEquivSo N (c • X) :
            LieAlgebra.Orthogonal.so (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)) =
          c • Matrix.trace ((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ))
        rw [coe_tangentSpaceEquivSo_smul, Matrix.transpose_smul, Matrix.smul_mul,
          Matrix.trace_smul] }

/-- Evaluation of `frobeniusForm N` in matrix coordinates: `(Xᵀ * Y).trace`. -/
@[simp, grind =] theorem frobeniusForm_apply (N : ℕ)
    (X Y : TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    frobeniusForm N X Y =
      ((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ *
        (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)).trace := rfl

/-- Symmetry of `frobeniusForm N`. -/
theorem frobeniusForm_symm (N : ℕ)
    (X Y : TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    frobeniusForm N X Y = frobeniusForm N Y X := by
  rw [frobeniusForm_apply, frobeniusForm_apply, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]
/-- Positive-definiteness of `frobeniusForm N`. -/
theorem frobeniusForm_pos (N : ℕ)
    (X : TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ)) (hX : X ≠ 0) :
    0 < frobeniusForm N X X := by
  rw [frobeniusForm_apply, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hex : ∃ i j : Fin N,
      ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hX ((tangentSpaceEquivSo N).injective
      (Subtype.ext (Matrix.ext fun i j ↦ by simpa using hall i j)))
  obtain ⟨i₀, j₀, hij⟩ := hex
  refine lt_of_lt_of_le (mul_self_pos.mpr hij) ?_
  let M : Matrix (Fin N) (Fin N) ℝ :=
    ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
  refine le_trans (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (M k j₀))
    (Finset.mem_univ i₀)) ?_
  exact Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (M k j))
    (Finset.mem_univ j₀)
/-- **$\mathrm{Ad}(SO(N))$-invariance** of `frobeniusForm N`. -/
theorem frobeniusForm_adInvariant (N : ℕ) (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (X Y : TangentSpace (model N) (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    frobeniusForm N (TauCeti.Lie.adjointContinuousLinearMap (I := model N) A X)
        (TauCeti.Lie.adjointContinuousLinearMap (I := model N) A Y) = frobeniusForm N X Y := by
  rw [frobeniusForm_apply, frobeniusForm_apply, coe_tangentSpaceEquivSo_adjointContinuousLinearMap,
    coe_tangentSpaceEquivSo_adjointContinuousLinearMap]
  have hAA : (A : Matrix (Fin N) (Fin N) ℝ)ᵀ * (A : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      A.2.1.1
  have htr : ((A : Matrix (Fin N) (Fin N) ℝ) *
      ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) * (A : Matrix (Fin N) (Fin N) ℝ)ᵀ)ᵀ =
      (A : Matrix (Fin N) (Fin N) ℝ) *
        ((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ)ᵀ * (A : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr]
  calc ((A : Matrix (Fin N) (Fin N) ℝ) * _ * (A : Matrix (Fin N) (Fin N) ℝ)ᵀ *
        ((A : Matrix (Fin N) (Fin N) ℝ) * _ * (A : Matrix (Fin N) (Fin N) ℝ)ᵀ)).trace
      = ((A : Matrix (Fin N) (Fin N) ℝ) *
          (((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            ((A : Matrix (Fin N) (Fin N) ℝ)ᵀ * (A : Matrix (Fin N) (Fin N) ℝ))) *
          (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)) *
          (A : Matrix (Fin N) (Fin N) ℝ)ᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = ((A : Matrix (Fin N) (Fin N) ℝ) * ((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ *
          (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)) *
          (A : Matrix (Fin N) (Fin N) ℝ)ᵀ).trace := by rw [hAA, Matrix.mul_one]
    _ = ((A : Matrix (Fin N) (Fin N) ℝ)ᵀ * (A : Matrix (Fin N) (Fin N) ℝ) *
          ((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ))).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ)ᵀ *
          (tangentSpaceEquivSo N Y : Matrix (Fin N) (Fin N) ℝ)).trace := by rw [hAA, Matrix.one_mul]

/-- The canonical smooth bi-invariant Frobenius Riemannian metric on
`Matrix.specialOrthogonalGroup (Fin N) ℝ`. -/
def biInvariantMetric (N : ℕ) :
    ContMDiffRiemannianMetric (model N) ∞ (Model N)
      (fun x : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ TangentSpace (model N) x) :=
  TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp)
    (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N)

/-- Definitional expansion of `biInvariantMetric`. -/
theorem biInvariantMetric_def (N : ℕ) :
    biInvariantMetric N = TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp)
      (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N) := rfl
/-- At the identity, `biInvariantMetric N` is `frobeniusForm N`. -/
@[simp] theorem biInvariantMetric_inner_one (N : ℕ) :
    (biInvariantMetric N).inner 1 = frobeniusForm N :=
  TauCeti.leftInvariantMetric_inner_one (by simp)
    (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N)
/-- Left-invariant vector fields have constant inner product under `biInvariantMetric N`. -/
@[simp] theorem biInvariantMetric_inner_mulInvariantVectorField (N : ℕ)
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (X Y : GroupLieAlgebra (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    (biInvariantMetric N).inner A (mulInvariantVectorField X A)
        (mulInvariantVectorField Y A) = frobeniusForm N X Y :=
  TauCeti.leftInvariantMetric_inner_mulInvariantVectorField (by simp)
    (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N) A X Y
/-- Left translations preserve `biInvariantMetric N`. -/
theorem biInvariantMetric_inner_mfderiv_mul_left (N : ℕ)
    (g x : Matrix.specialOrthogonalGroup (Fin N) ℝ) (v w : TangentSpace (model N) x) :
    (biInvariantMetric N).inner (g * x) (mfderiv (model N) (model N) (g * ·) x v)
        (mfderiv (model N) (model N) (g * ·) x w) = (biInvariantMetric N).inner x v w :=
  TauCeti.leftInvariantMetric_inner_mfderiv_mul_left (by simp)
    (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N) g x v w
/-- Right translations preserve `biInvariantMetric N`. -/
theorem biInvariantMetric_inner_mfderiv_mul_right (N : ℕ)
    (g x : Matrix.specialOrthogonalGroup (Fin N) ℝ) (v w : TangentSpace (model N) x) :
    (biInvariantMetric N).inner (x * g) (mfderiv (model N) (model N) (· * g) x v)
        (mfderiv (model N) (model N) (· * g) x w) = (biInvariantMetric N).inner x v w :=
  TauCeti.leftInvariantMetric_inner_mfderiv_mul_right (by simp)
    (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N)
    (frobeniusForm_adInvariant N) g x v w
/-- The `RiemannianBundle` instance installed by `biInvariantMetric N`. -/
@[instance_reducible] def biInvariantRiemannianBundle (N : ℕ) :
    RiemannianBundle
      (fun x : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ TangentSpace (model N) x) :=
  ⟨(biInvariantMetric N).toRiemannianMetric⟩
/-- Continuity of the `RiemannianBundle` installed by `biInvariantMetric N`. -/
theorem biInvariantContinuousBundle (N : ℕ) :
    let _ := biInvariantRiemannianBundle N
    IsContinuousRiemannianBundle (Model N)
      (fun x : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ TangentSpace (model N) x) :=
  let _ := biInvariantRiemannianBundle N
  Bundle.instIsContinuousRiemannianBundle (biInvariantMetric N).toContinuousRiemannianMetric
/-- Smoothness of the `RiemannianBundle` installed by `biInvariantMetric N`. -/
theorem biInvariantContMDiffBundle (N : ℕ) :
    let _ := biInvariantRiemannianBundle N
    IsContMDiffRiemannianBundle (model N) ∞ (Model N)
      (fun x : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ TangentSpace (model N) x) :=
  let _ := biInvariantRiemannianBundle N
  Bundle.instIsContMDiffRiemannianBundle (biInvariantMetric N)
/-- Completeness of `Matrix.specialOrthogonalGroup (Fin N) ℝ` for the Riemannian distance of
`biInvariantMetric N`. -/
theorem completeSpace_biInvariantMetric (N : ℕ) :
    let _ := biInvariantRiemannianBundle N
    have _ := biInvariantContinuousBundle N
    let em : EMetricSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
      have _ := topologicalGroup_of_lieGroup (model N) ∞
        (G := Matrix.specialOrthogonalGroup (Fin N) ℝ)
      EMetricSpace.ofRiemannianMetric (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)
    @CompleteSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ) em.toUniformSpace := by
  dsimp only [biInvariantRiemannianBundle]
  exact TauCeti.completeSpace_leftInvariantMetric (I := model N)
    (G := Matrix.specialOrthogonalGroup (Fin N) ℝ) (m := ∞) (by simp)
    (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N)
/-- Nonnegative sectional curvature of `biInvariantMetric N`. -/
theorem sectionalCurvature_biInvariantMetric_nonneg (N : ℕ)
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) (u v : TangentSpace (model N) A) :
    let _ := biInvariantRiemannianBundle N
    let _ := biInvariantContMDiffBundle N
    0 ≤ (CovariantDerivative.leviCivitaConnection (model N)
        (Matrix.specialOrthogonalGroup (Fin N) ℝ)).sectionalCurvature
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (model N)
        (M := Matrix.specialOrthogonalGroup (Fin N) ℝ)).isMetricCompatible A u v := by
  let _ := biInvariantRiemannianBundle N; let _ := biInvariantContMDiffBundle N
  exact (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (model N)
      (M := Matrix.specialOrthogonalGroup (Fin N) ℝ)).sectionalCurvature_nonneg
    (TauCeti.inner_mulInvariantVectorField_leftInvariantMetric (by simp)
      (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N))
    (ContinuousLinearMap.lieInvariant_inner_leftInvariantMetric
      (frobeniusForm N) (frobeniusForm_symm N) (frobeniusForm_pos N)
      (frobeniusForm_adInvariant N)) A u v
end BiInvariantGeometry

section OrthonormalVectorFields
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The standard basis vector in `GroupLieAlgebra (model N) SO(N)` for `stdSoBasisMatrix N p`. -/
def stdSoTangent (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    GroupLieAlgebra (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  (tangentSpaceEquivSo N).symm (stdSoLieMatrix N p)
/-- Image of `stdSoTangent N p` under `tangentSpaceEquivSo N` is `stdSoLieMatrix N p`. -/
@[simp] theorem tangentSpaceEquivSo_stdSoTangent (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    tangentSpaceEquivSo N (stdSoTangent N p) = stdSoLieMatrix N p :=
  (tangentSpaceEquivSo N).apply_symm_apply _
/-- The left-invariant orthonormal vector field `X_p` on `SO(N)` generated by `stdSoTangent N p`. -/
def stdSoVectorField (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2})
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) : TangentSpace (model N) A :=
  mulInvariantVectorField (stdSoTangent N p) A
/-- Definitional expansion of `stdSoVectorField`. -/
theorem stdSoVectorField_def (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2})
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    stdSoVectorField N p A = mulInvariantVectorField (stdSoTangent N p) A := rfl
/-- At the identity, `stdSoVectorField N p 1 = stdSoTangent N p`. -/
@[simp] theorem stdSoVectorField_one (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    stdSoVectorField N p 1 = stdSoTangent N p :=
  mulInvariantVectorField_one (stdSoTangent N p)
/-- Every `stdSoVectorField N p` is `C^∞` on `SO(N)`. -/
theorem contMDiff_stdSoVectorField (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    ContMDiff (model N) (model N).tangent ∞
      (fun A : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦
        (stdSoVectorField N p A :
          TangentBundle (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ))) :=
  contMDiff_mulInvariantVectorField_infty (stdSoTangent N p)

section SubtypeValVectorField
open scoped Matrix.Norms.Frobenius
attribute [local instance] SpecialOrthogonalGroup.frobeniusTopologicalSpace
attribute [local instance 1100] SpecialOrthogonalGroup.soTopologicalSpacePi
/-- Differential of `Subtype.val` along `stdSoVectorField N p` at `A` is `A * E_p`. -/
@[simp] theorem mfderiv_subtypeVal_stdSoVectorField (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2})
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    mfderiv (model N) 𝓘(ℝ, Matrix (Fin N) (Fin N) ℝ)
        (fun B : Matrix.specialOrthogonalGroup (Fin N) ℝ ↦ (B : Matrix (Fin N) (Fin N) ℝ))
        A (stdSoVectorField N p A) =
      (A : Matrix (Fin N) (Fin N) ℝ) * stdSoBasisMatrix N p := by
  rw [stdSoVectorField_def, mfderiv_subtypeVal_mulInvariantVectorField,
    tangentSpaceEquivSo_stdSoTangent, coe_stdSoLieMatrix]
end SubtypeValVectorField

/-- Orthonormality of `stdSoVectorField N p` under `biInvariantMetric N` at every `A ∈ SO(N)`. -/
@[simp] theorem biInvariantMetric_inner_stdSoVectorField (N : ℕ)
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) (p q : {p : Fin N × Fin N // p.1 < p.2}) :
    (biInvariantMetric N).inner A (stdSoVectorField N p A) (stdSoVectorField N q A) =
      if p = q then 1 else 0 := by
  rw [stdSoVectorField_def, stdSoVectorField_def, biInvariantMetric_inner_mulInvariantVectorField,
    frobeniusForm_apply, tangentSpaceEquivSo_stdSoTangent, tangentSpaceEquivSo_stdSoTangent,
    coe_stdSoLieMatrix, coe_stdSoLieMatrix, trace_transpose_stdSoBasisMatrix_mul]

/-- Orthonormality of `fun p ↦ stdSoVectorField N p A` under `biInvariantMetric N`. -/
theorem orthonormal_stdSoVectorField (N : ℕ) (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    let _ := biInvariantRiemannianBundle N
    Orthonormal ℝ (fun p : {p : Fin N × Fin N // p.1 < p.2} ↦ stdSoVectorField N p A) := by
  let _ := biInvariantRiemannianBundle N
  refine orthonormal_iff_ite.mpr fun p q ↦ ?_
  change (biInvariantMetric N).inner A (stdSoVectorField N p A) (stdSoVectorField N q A) = _
  exact biInvariantMetric_inner_stdSoVectorField N A p q
/-- Spanning property of `fun p ↦ stdSoVectorField N p A` in `TangentSpace (model N) A`. -/
theorem span_stdSoVectorField (N : ℕ) (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    let _ := biInvariantRiemannianBundle N
    ⊤ ≤ Submodule.span ℝ (Set.range (fun p : {p : Fin N × Fin N // p.1 < p.2} ↦
      stdSoVectorField N p A)) := by
  let _ := biInvariantRiemannianBundle N
  rw [top_le_iff, eq_top_iff]; intro v _
  obtain ⟨X, hXeq⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  have hX : X = ∑ p : {p : Fin N × Fin N // p.1 < p.2},
      (((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace • stdSoTangent N p := by
    apply (tangentSpaceEquivSo N).injective; apply Subtype.ext
    have hlin : ((tangentSpaceEquivSo N).toLinearEquiv
        (∑ p : {p : Fin N × Fin N // p.1 < p.2},
          (((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
            Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace • stdSoTangent N p) :
          LieAlgebra.Orthogonal.so (Fin N) ℝ) =
        ∑ p : {p : Fin N × Fin N // p.1 < p.2},
          (((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
            Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace •
            stdSoLieMatrix N p := by
      simp only [map_sum, map_smul, LieEquiv.coe_toLinearEquiv, tangentSpaceEquivSo_stdSoTangent]
    change (tangentSpaceEquivSo N X : Matrix (Fin N) (Fin N) ℝ) =
      (((tangentSpaceEquivSo N).toLinearEquiv _ : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ)
    rw [hlin]
    have hcoe : ((∑ p : {p : Fin N × Fin N // p.1 < p.2},
        (((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace •
          stdSoLieMatrix N p : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ) =
        ∑ p : {p : Fin N × Fin N // p.1 < p.2},
          (((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
            Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace •
            stdSoBasisMatrix N p := by simp [coe_stdSoLieMatrix]
    rw [hcoe]; exact eq_sum_stdSoBasisMatrix_of_mem_so N (tangentSpaceEquivSo N X).2
  rw [← hXeq, hX]
  have hsum : mulInvariantVectorField
      (∑ p : {p : Fin N × Fin N // p.1 < p.2},
        (((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace • stdSoTangent N p) A =
      ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        (((tangentSpaceEquivSo N X : LieAlgebra.Orthogonal.so (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ)ᵀ * stdSoBasisMatrix N p).trace •
          stdSoVectorField N p A := by
    induction (Finset.univ : Finset {p : Fin N × Fin N // p.1 < p.2}) using
        Finset.induction_on with
    | empty => simp [mulInvariantVectorField_zero]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, mulInvariantVectorField_add,
        Pi.add_apply, mulInvariantVectorField_smul, Pi.smul_apply, ih]; rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- The standard left-invariant orthonormal basis of `TangentSpace (model N) A` induced by
`biInvariantMetric N`. -/
def stdSoOrthonormalBasis (N : ℕ) (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    let _ := biInvariantRiemannianBundle N
    OrthonormalBasis {p : Fin N × Fin N // p.1 < p.2} ℝ (TangentSpace (model N) A) :=
  let _ := biInvariantRiemannianBundle N
  OrthonormalBasis.mk (orthonormal_stdSoVectorField N A) (span_stdSoVectorField N A)
/-- Evaluation of `stdSoOrthonormalBasis N A p` yields `stdSoVectorField N p A`. -/
@[simp] theorem stdSoOrthonormalBasis_apply (N : ℕ) (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    let _ := biInvariantRiemannianBundle N
    stdSoOrthonormalBasis N A p = stdSoVectorField N p A := by
  let _ := biInvariantRiemannianBundle N
  have h : (OrthonormalBasis.mk (orthonormal_stdSoVectorField N A)
      (span_stdSoVectorField N A)) p = stdSoVectorField N p A :=
    congrFun (OrthonormalBasis.coe_mk (orthonormal_stdSoVectorField N A)
      (span_stdSoVectorField N A)) p
  exact h
end OrthonormalVectorFields
section HaarBridge
open MeasureTheory
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
/-- Left multiplication by `g : SO(N)` preserves the Riemannian volume of `biInvariantMetric N`. -/
theorem measurePreserving_mulLeft_riemannianVolume (N : ℕ)
    (g : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    let _ := biInvariantRiemannianBundle N
    have _ := biInvariantContinuousBundle N
    MeasurePreserving (g * ·)
      (TauCeti.riemannianVolume (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ))
      (TauCeti.riemannianVolume (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)) := by
  let _ := biInvariantRiemannianBundle N; have _ := biInvariantContinuousBundle N
  refine (Homeomorph.mulLeft g).measurePreserving_riemannianVolume (I := model N) (I' := model N)
    fun x v w ↦ ?_
  change (biInvariantMetric N).inner (g * x) _ _ = (biInvariantMetric N).inner x v w
  exact biInvariantMetric_inner_mfderiv_mul_left N g x v w

/-- The Riemannian volume measure of `biInvariantMetric N` is left-translation invariant. -/
theorem riemannianVolume_isMulLeftInvariant (N : ℕ) :
    let _ := biInvariantRiemannianBundle N
    have _ := biInvariantContinuousBundle N
    (TauCeti.riemannianVolume (model N)
      (Matrix.specialOrthogonalGroup (Fin N) ℝ)).IsMulLeftInvariant :=
  let _ := biInvariantRiemannianBundle N; have _ := biInvariantContinuousBundle N
  ⟨fun g ↦ (measurePreserving_mulLeft_riemannianVolume N g).map_eq⟩
/-- **Normalized Riemannian volume equals Haar probability measure on $SO(N)$**. -/
theorem normalized_riemannianVolume_eq_haarProbMeasure (N : ℕ) :
    let _ := biInvariantRiemannianBundle N
    have _ := biInvariantContinuousBundle N
    (ENNReal.ofReal (TauCeti.riemannianTotalVolume (model N)
        (Matrix.specialOrthogonalGroup (Fin N) ℝ)))⁻¹ •
        TauCeti.riemannianVolume (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ) =
      Matrix.SpecialOrthogonalGroup.haarProbMeasure N := by
  let _ := biInvariantRiemannianBundle N; have _ := biInvariantContinuousBundle N
  let vol := TauCeti.riemannianVolume (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)
  let tot := TauCeti.riemannianTotalVolume (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ)
  have htot_pos : 0 < tot :=
    TauCeti.riemannianTotalVolume_pos (I := model N) (M := Matrix.specialOrthogonalGroup (Fin N) ℝ)
  have hvol_eq : ENNReal.ofReal tot = vol Set.univ :=
    TauCeti.ofReal_riemannianTotalVolume (I := model N)
      (M := Matrix.specialOrthogonalGroup (Fin N) ℝ)
  have hne0 : vol Set.univ ≠ 0 := by rw [← hvol_eq]; exact (ENNReal.ofReal_pos.mpr htot_pos).ne'
  have hnetop : vol Set.univ ≠ ⊤ := (measure_lt_top vol Set.univ).ne
  have hleft : ((ENNReal.ofReal tot)⁻¹ • vol).IsMulLeftInvariant := by
    have _ := riemannianVolume_isMulLeftInvariant N
    exact ⟨fun g ↦ by
      rw [Measure.map_smul _ (continuous_const_mul g).measurable.aemeasurable,
        map_mul_left_eq_self vol g]⟩
  have hprob : IsProbabilityMeasure ((ENNReal.ofReal tot)⁻¹ • vol) :=
    ⟨by rw [smul_apply, smul_eq_mul, hvol_eq]; exact ENNReal.inv_mul_cancel hne0 hnetop⟩
  exact Matrix.SpecialOrthogonalGroup.eq_haarProbMeasure_of_isMulLeftInvariant N _
/-- `TauCeti.riemannianVolume` of `biInvariantMetric N` is `riemannianTotalVolume` times
`Matrix.SpecialOrthogonalGroup.haarProbMeasure N`. -/
theorem riemannianVolume_eq_totalVolume_smul_haarProbMeasure (N : ℕ) :
    let _ := biInvariantRiemannianBundle N
    have _ := biInvariantContinuousBundle N
    TauCeti.riemannianVolume (model N) (Matrix.specialOrthogonalGroup (Fin N) ℝ) =
      ENNReal.ofReal (TauCeti.riemannianTotalVolume (model N)
        (Matrix.specialOrthogonalGroup (Fin N) ℝ)) •
        Matrix.SpecialOrthogonalGroup.haarProbMeasure N := by
  dsimp only; let _ := biInvariantRiemannianBundle N; have _ := biInvariantContinuousBundle N
  have htot_pos : 0 < TauCeti.riemannianTotalVolume (model N)
      (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    TauCeti.riemannianTotalVolume_pos (I := model N) (M := Matrix.specialOrthogonalGroup (Fin N) ℝ)
  have hne0 : ENNReal.ofReal (TauCeti.riemannianTotalVolume (model N)
      (Matrix.specialOrthogonalGroup (Fin N) ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr htot_pos).ne'
  have hnorm := normalized_riemannianVolume_eq_haarProbMeasure N; dsimp only at hnorm
  rw [← hnorm, smul_smul, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_smul]
end HaarBridge

section Witnesses
open scoped Matrix.Norms.Frobenius
attribute [local instance] SpecialOrthogonalGroup.frobeniusTopologicalSpace
attribute [local instance 1100] SpecialOrthogonalGroup.soTopologicalSpacePi
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private lemma so2RotationVal_eq :
    (fun θ : ℝ ↦ (so2Rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun θ ↦ (Real.cos θ • (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (-Real.sin θ) • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        (Real.sin θ • (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Real.cos θ • (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  funext θ; ext i j; fin_cases i <;> fin_cases j <;>
    simp [so2Rotation_apply_zero_zero, so2Rotation_apply_zero_one,
      so2Rotation_apply_one_zero, so2Rotation_apply_one_one]
private lemma contDiff_so2RotationVal :
    ContDiff ℝ ∞ (fun θ : ℝ ↦ (so2Rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [so2RotationVal_eq]
  exact ((Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.neg.smul contDiff_const)).add
    ((Real.contDiff_sin.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const))
/-- Planar rotation `so2Rotation : ℝ → SO(2)` is `C^∞`-smooth for the native Lie group charts. -/
theorem contMDiff_so2Rotation : ContMDiff 𝓘(ℝ, ℝ) (model 2) ∞ so2Rotation := by
  rw [(isSmoothEmbedding_subtypeVal 2).contMDiff_iff_comp]; exact contDiff_so2RotationVal.contMDiff

/-- **Concrete $SO(2)$ rotation witness**: `so2Rotation` is smooth with `so2Rotation Real.pi ≠ 1`,
`finrank ℝ (Model 2) = 1`, and tangent velocity at `0` equal to `-√2 • E_{01}`. -/
theorem so2Rotation_witness :
    so2Rotation Real.pi ≠ 1 ∧ Module.finrank ℝ (Model 2) = 1 ∧
      ((tangentSpaceEquivSo 2 (mfderiv 𝓘(ℝ, ℝ) (model 2) so2Rotation 0 1 : Model 2) :
          LieAlgebra.Orthogonal.so (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        -Real.sqrt 2 • stdSoBasisMatrix 2 ⟨(0, 1), by decide⟩ := by
  refine ⟨so2Rotation_pi_ne_one, by simp, ?_⟩
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := model 2)
    (I'' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) 0
    ((contMDiff_subtypeVal 2).mdifferentiable (by simp) 1)
    (contMDiff_so2Rotation.mdifferentiable (by simp) 0) so2Rotation_zero (1 : ℝ)
  have hder : HasDerivAt (fun θ : ℝ ↦ (so2Rotation θ : Matrix (Fin 2) (Fin 2) ℝ))
      (-Real.sqrt 2 • stdSoBasisMatrix 2 ⟨(0, 1), by decide⟩) 0 := by
    have h0 := (((Real.hasDerivAt_cos 0).smul_const (Matrix.single 0 0 1 :
        Matrix (Fin 2) (Fin 2) ℝ)).add (((Real.hasDerivAt_sin 0).neg).smul_const
      (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℝ))).add
      (((Real.hasDerivAt_sin 0).smul_const (Matrix.single 1 0 1 :
        Matrix (Fin 2) (Fin 2) ℝ)).add ((Real.hasDerivAt_cos 0).smul_const
      (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℝ)))
    rw [so2RotationVal_eq]; convert h0 using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
        Real.sin_zero, Real.cos_zero, stdSoBasisMatrix_apply, smul_eq_mul] <;> norm_num
    · rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
    · rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
  have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (fun θ : ℝ ↦ (so2Rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 =
      -Real.sqrt 2 • stdSoBasisMatrix 2 ⟨(0, 1), by decide⟩ := by
    rw [mfderiv_eq_fderiv, hder.hasFDerivAt.fderiv]
    exact one_smul ℝ (-Real.sqrt 2 • stdSoBasisMatrix 2 ⟨(0, 1), by decide⟩)
  let v0 : GroupLieAlgebra (model 2) (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
    mfderiv 𝓘(ℝ, ℝ) (model 2) so2Rotation 0 1
  have hleft : mfderiv (model 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (fun B : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦ (B : Matrix (Fin 2) (Fin 2) ℝ)) 1 v0 =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        ((fun B : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦ (B : Matrix (Fin 2) (Fin 2) ℝ)) ∘
          so2Rotation) 0 1 := hcomp.symm
  change ((tangentSpaceEquivSo 2 v0 : LieAlgebra.Orthogonal.so (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_tangentSpaceEquivSo_apply 2 v0, hleft]; exact hmf
/-- **Concrete non-abelian $SO(3)$ Lie algebra commutator witness**:
`⁅E_{01}, E_{12}⁆ = (√2 / 2) • E_{02}` in `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem stdSoLieMatrix_fin_three_commutator :
    ⁅stdSoLieMatrix 3 ⟨(0, 1), by decide⟩, stdSoLieMatrix 3 ⟨(1, 2), by decide⟩⁆ =
      (Real.sqrt 2 / 2) • stdSoLieMatrix 3 ⟨(0, 2), by decide⟩ := by
  apply Subtype.ext
  change (stdSoBasisMatrix 3 ⟨(0, 1), by decide⟩ * stdSoBasisMatrix 3 ⟨(1, 2), by decide⟩ -
      stdSoBasisMatrix 3 ⟨(1, 2), by decide⟩ * stdSoBasisMatrix 3 ⟨(0, 1), by decide⟩) =
    (Real.sqrt 2 / 2) • stdSoBasisMatrix 3 ⟨(0, 2), by decide⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, stdSoBasisMatrix_apply, sqrt_two_div_two_mul_self]
/-- **Tangent-space non-abelian $SO(3)$ witness**: in `GroupLieAlgebra (model 3) SO(3)`,
`⁅stdSoTangent 3 E_{01}, stdSoTangent 3 E_{12}⁆ = (√2 / 2) • stdSoTangent 3 E_{02} ≠ 0`. -/
theorem stdSoTangent_fin_three_commutator :
    ⁅stdSoTangent 3 ⟨(0, 1), by decide⟩, stdSoTangent 3 ⟨(1, 2), by decide⟩⁆ =
      (Real.sqrt 2 / 2) • stdSoTangent 3 ⟨(0, 2), by decide⟩ ∧
    ⁅stdSoTangent 3 ⟨(0, 1), by decide⟩, stdSoTangent 3 ⟨(1, 2), by decide⟩⁆ ≠ 0 := by
  have heq : ⁅stdSoTangent 3 ⟨(0, 1), by decide⟩, stdSoTangent 3 ⟨(1, 2), by decide⟩⁆ =
      (Real.sqrt 2 / 2) • stdSoTangent 3 ⟨(0, 2), by decide⟩ := by
    apply (tangentSpaceEquivSo 3).injective; rw [LieHom.map_lie]
    change ⁅tangentSpaceEquivSo 3 (stdSoTangent 3 _),
        tangentSpaceEquivSo 3 (stdSoTangent 3 _)⁆ = tangentSpaceEquivSo 3 _
    rw [tangentSpaceEquivSo_stdSoTangent, tangentSpaceEquivSo_stdSoTangent,
      stdSoLieMatrix_fin_three_commutator, map_smul, tangentSpaceEquivSo_stdSoTangent]
  refine ⟨heq, fun h0 ↦ ?_⟩; rw [heq] at h0
  have hm := congrArg (fun X : GroupLieAlgebra (model 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) ↦
    ((tangentSpaceEquivSo 3 X : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) 0 2) h0
  simp only [map_smul, tangentSpaceEquivSo_stdSoTangent, SetLike.val_smul, coe_stdSoLieMatrix,
    Matrix.smul_apply, smul_eq_mul, stdSoBasisMatrix_apply, map_zero, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at hm
  norm_num [sqrt_two_div_two_mul_self] at hm
end Witnesses
end Matrix.SpecialOrthogonalGroup
end
end
