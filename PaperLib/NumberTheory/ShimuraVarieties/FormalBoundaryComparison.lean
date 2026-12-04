module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import PaperLib.NumberTheory.ShimuraVarieties.SemiabelianRaynaudExtension

/-!
# Formal-to-Analytic Boundary Comparison and Koecher Automatic Holomorphy

Formalizes Kai-Wen Lan's comparison homomorphism between algebraic formal Fourier-Jacobi series
and analytic boundary expansions on Siegel and PEL tube domains, together with the general-rank
Lan-Koecher automatic holomorphy principle and its rank-one failure (Lan 2012, Sections 4-5 and
Faltings-Chai 1990, Chapter V, Proposition 1.5).
-/

@[expose] public section

namespace ShimuraVarieties

open Matrix BigOperators Filter
open scoped ComplexOrder Topology Matrix.Norms.Elementwise

/-! ### Part 1: Complex Siegel Tube Domains, Raynaud Embeddings, and Exponential Characters -/

private lemma symmetricPeriodMatrix_def {n : ℕ} (P : RaynaudPeriodPairing n) :
    symmetricPeriodMatrix P = P.periodMatrix * P.polarizationMatrixᵀ := rfl

private lemma realPeriodMatrix_def {n : ℕ} (P : RaynaudPeriodPairing n) :
    realPeriodMatrix P = (symmetricPeriodMatrix P).map Int.cast := rfl

private lemma matrixTracePairing_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixTracePairing A B = Matrix.trace (A * B) := rfl

private lemma raynaudDegenerationRay_def {n : ℕ} (P : RaynaudPeriodPairing n) (t : ℝ) :
    raynaudDegenerationRay P t = t • realPeriodMatrix P := rfl

/-- Entrywise real part of an `n × n` complex matrix. -/
def realPartMatrix {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Z i j).re

/-- Entrywise imaginary part of an `n × n` complex matrix. -/
def imagPartMatrix {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Z i j).im

@[scoped simp] theorem imagPartMatrix_add_ofReal {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℝ) : imagPartMatrix (Z + X.map Complex.ofReal) = imagPartMatrix Z :=
  Matrix.ext fun _ _ => by simp [imagPartMatrix]

/-- Complex Siegel upper half-space `ℋ_n = {Z ∈ M_n(ℂ) : Zᵀ = Z ∧ Im(Z) ∈ C_n}`. -/
def siegelTubeDomain (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {Z | Z.IsSymm ∧ imagPartMatrix Z ∈ positiveDefiniteCone n}

/-- Translated Siegel cusp neighborhood `{Z ∈ M_n(ℂ) : Im(Z) - Y₀ ∈ C̄_n}`. -/
def siegelCuspNeighborhood {n : ℕ} (Y₀ : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ) := {Z | imagPartMatrix Z - Y₀ ∈ positiveSemidefiniteCone n}

/-- Raynaud tube embedding `Z(X, t) = X + i (t · B_P)` associated to a period pairing `P`. -/
noncomputable def raynaudTubePoint {n : ℕ} (P : RaynaudPeriodPairing n)
    (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  X.map Complex.ofReal + Complex.I • (raynaudDegenerationRay P t).map Complex.ofReal

/-- Closed rank-3 identity-polarized Raynaud period pairing. -/
def principalRankThreePairing : RaynaudPeriodPairing 3 := ⟨1, 1⟩

theorem isFaltingsChaiPositive_principalRankThreePairing :
    IsFaltingsChaiPositive principalRankThreePairing := by
  refine ⟨?_, by simp [principalRankThreePairing]⟩
  have hmat : realPeriodMatrix principalRankThreePairing = 1 := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simp [realPeriodMatrix_def, symmetricPeriodMatrix_def, principalRankThreePairing]
    · simp [realPeriodMatrix_def, symmetricPeriodMatrix_def, principalRankThreePairing, hij]
  exact hmat ▸ Matrix.PosDef.one

@[scoped simp] theorem imagPartMatrix_raynaudTubePoint {n : ℕ} (P : RaynaudPeriodPairing n)
    (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    imagPartMatrix (raynaudTubePoint P X t) = raynaudDegenerationRay P t :=
  Matrix.ext fun _ _ => by simp [raynaudTubePoint, imagPartMatrix]

theorem raynaudTubePoint_mem_siegelTubeDomain {n : ℕ} {P : RaynaudPeriodPairing n}
    (hP : IsFaltingsChaiPositive P) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    {t : ℝ} (ht : 0 < t) : raynaudTubePoint P X t ∈ siegelTubeDomain n := by
  refine ⟨?_, imagPartMatrix_raynaudTubePoint P X t ▸ raynaudDegenerationRay_posDef hP ht⟩
  have hPsymm := Matrix.isHermitian_iff_isSymm.mp hP.1.isHermitian
  exact Matrix.ext fun i j => by
    simp [raynaudTubePoint, raynaudDegenerationRay_def, hX.apply i j, hPsymm.apply i j]

theorem raynaudTubePoint_cartanRankTwo_mem_siegelTubeDomain
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsSymm) {t : ℝ} (ht : 0 < t) :
    raynaudTubePoint cartanRankTwoPairing X t ∈ siegelTubeDomain 2 :=
  raynaudTubePoint_mem_siegelTubeDomain isFaltingsChaiPositive_cartanRankTwoPairing hX ht

theorem raynaudTubePoint_mem_siegelCuspNeighborhood {n : ℕ} {P : RaynaudPeriodPairing n}
    (hP : IsFaltingsChaiPositive P) (X : Matrix (Fin n) (Fin n) ℝ) {t₀ t : ℝ} (hle : t₀ ≤ t) :
    raynaudTubePoint P X t ∈ siegelCuspNeighborhood (raynaudDegenerationRay P t₀) := by
  change (imagPartMatrix (raynaudTubePoint P X t) - raynaudDegenerationRay P t₀).PosSemidef
  rw [imagPartMatrix_raynaudTubePoint, show raynaudDegenerationRay P t -
      raynaudDegenerationRay P t₀ = (t - t₀) • realPeriodMatrix P by
        simp [raynaudDegenerationRay_def, sub_smul]]
  exact hP.1.posSemidef.smul (sub_nonneg.mpr hle)

/-- Exponential Siegel-Jacobi character `q^T(Z) = exp(2πi · tr(T Z))`. -/
noncomputable def fourierJacobiChar {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * Matrix.trace ((T.map Int.cast) * Z))

@[scoped simp] theorem fourierJacobiChar_zero {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    fourierJacobiChar (0 : Matrix (Fin n) (Fin n) ℤ) Z = 1 := by
  unfold fourierJacobiChar
  rw [show ((0 : Matrix (Fin n) (Fin n) ℤ).map Int.cast : Matrix (Fin n) (Fin n) ℂ) = 0 from
    Matrix.ext fun _ _ => by simp, Matrix.zero_mul, Matrix.trace_zero, mul_zero, Complex.exp_zero]

theorem fourierJacobiChar_add {n : ℕ} (T₁ T₂ : Matrix (Fin n) (Fin n) ℤ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    fourierJacobiChar (T₁ + T₂) Z = fourierJacobiChar T₁ Z * fourierJacobiChar T₂ Z := by
  unfold fourierJacobiChar
  rw [show (((T₁ + T₂).map Int.cast : Matrix (Fin n) (Fin n) ℂ)) = T₁.map Int.cast + T₂.map Int.cast
    from Matrix.ext fun _ _ => by simp, add_mul, Matrix.trace_add, mul_add, Complex.exp_add]

private lemma fourierJacobiChar_add_right {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℂ) :
    fourierJacobiChar T (Z₁ + Z₂) = fourierJacobiChar T Z₁ * fourierJacobiChar T Z₂ := by
  rw [fourierJacobiChar, fourierJacobiChar, fourierJacobiChar, mul_add, Matrix.trace_add, mul_add,
    Complex.exp_add]

/-- Horizontal lattice periodicity under shifts `Z ↦ Z + S` for `S ∈ M_n(ℤ)`. -/
theorem fourierJacobiChar_periodic_int {n : ℕ} (T S : Matrix (Fin n) (Fin n) ℤ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    fourierJacobiChar T (Z + S.map Int.cast) = fourierJacobiChar T Z := by
  rw [fourierJacobiChar_add_right]
  suffices hS : fourierJacobiChar T (S.map Int.cast) = 1 by rw [hS, mul_one]
  unfold fourierJacobiChar
  rw [show ((T.map Int.cast : Matrix (Fin n) (Fin n) ℂ) * S.map Int.cast) = (T * S).map Int.cast
      from Matrix.ext fun _ _ => by simp [Matrix.mul_apply],
    show Matrix.trace (((T * S).map Int.cast : Matrix (Fin n) (Fin n) ℂ)) =
      ((Matrix.trace (T * S) : ℤ) : ℂ) by simp [Matrix.trace],
    show (2 : ℂ) * Real.pi * Complex.I * ((Matrix.trace (T * S) : ℤ) : ℂ) =
      ((Matrix.trace (T * S) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
  simp

/-- Exact real-trace norm identity `‖q^T(Z)‖ = exp(-2π · tr(T · Im(Z)))`. -/
theorem norm_fourierJacobiChar {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (Z : Matrix (Fin n) (Fin n) ℂ) : ‖fourierJacobiChar T Z‖ =
      Real.exp (-2 * Real.pi * matrixTracePairing (T.map Int.cast) (imagPartMatrix Z)) := by
  unfold fourierJacobiChar
  rw [Complex.norm_exp]
  congr 1
  set w := Matrix.trace ((T.map Int.cast : Matrix (Fin n) (Fin n) ℂ) * Z)
  have him : w.im = matrixTracePairing (T.map Int.cast) (imagPartMatrix Z) := by
    simp [w, Matrix.trace, Matrix.mul_apply, matrixTracePairing_def, imagPartMatrix]
  have hcast : (2 : ℂ) * Real.pi * Complex.I * w = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * w) := by
    push_cast
    ring
  rw [hcast, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im, him]
  ring

/-- Entire complex holomorphy of `Z ↦ fourierJacobiChar T Z` on `M_n(ℂ)`. -/
theorem differentiable_fourierJacobiChar {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    Differentiable ℂ (fun Z : Matrix (Fin n) (Fin n) ℂ => fourierJacobiChar T Z) := by
  unfold fourierJacobiChar
  have hrow : ∀ j : Fin n, Differentiable ℂ (fun Z : Matrix (Fin n) (Fin n) ℂ => Z j) :=
    fun j => differentiable_apply j
  have hentry : ∀ i j : Fin n, Differentiable ℂ (fun Z : Matrix (Fin n) (Fin n) ℂ => Z j i) :=
    fun i j => Differentiable.comp (g := fun r : Fin n → ℂ => r i) (differentiable_apply i) (hrow j)
  have htr : Differentiable ℂ (fun Z : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.trace ((T.map Int.cast : Matrix (Fin n) (Fin n) ℂ) * Z)) := by
    rw [show (fun Z : Matrix (Fin n) (Fin n) ℂ =>
        Matrix.trace ((T.map Int.cast : Matrix (Fin n) (Fin n) ℂ) * Z)) =
          fun Z => ∑ i : Fin n, ∑ j : Fin n, (T i j : ℂ) * Z j i from
      funext fun Z => by simp [Matrix.trace, Matrix.mul_apply]]
    exact Differentiable.fun_sum fun i _ =>
      Differentiable.fun_sum fun j _ => (hentry i j).const_mul (T i j : ℂ)
  exact (htr.const_mul ((2 : ℂ) * Real.pi * Complex.I)).cexp

/-! ### Part 2: Cone Self-Duality, Finite Semidefinite Fibers, and Lan's Comparison Map -/

private lemma spectral_trace_mul_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) : Matrix.trace (A * B) = ∑ i : Fin n,
      (star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * A *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i i * hB.eigenvalues i := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d : Fin n → ℝ := hB.eigenvalues
  calc Matrix.trace (A * B) = Matrix.trace ((A * (U * Matrix.diagonal d)) * star U) := by
          rw [show B = U * Matrix.diagonal d * star U by
            simpa [U, d, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((star U * A * U) * Matrix.diagonal d) := by
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = ∑ i : Fin n, (star U * A * U) i i * d i := by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]

theorem posSemidef_matrixTracePairing_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ matrixTracePairing A B := by
  rw [matrixTracePairing_def, spectral_trace_mul_eq A hB.1]
  have hconj := hA.conjTranspose_mul_mul_same (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  exact Finset.sum_nonneg fun i _ => mul_nonneg hconj.diag_nonneg (hB.eigenvalues_nonneg i)

theorem posSemidef_matrixTracePairing_lower_bound {n : ℕ} (hn : 0 < n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosSemidef → c₀ * A.trace ≤ matrixTracePairing A Y := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set U : Matrix (Fin n) (Fin n) ℝ := (hY.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  refine ⟨Finset.univ.inf' hne hY.1.eigenvalues,
    (Finset.lt_inf'_iff hne).mpr fun i _ => hY.eigenvalues_pos i, fun A hA => ?_⟩
  rw [matrixTracePairing_def, spectral_trace_mul_eq A hY.1]
  have hconj : (star U * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  have hunit : U * star U = 1 := Unitary.coe_mul_star_self hY.1.eigenvectorUnitary
  have htrA : ∑ i : Fin n, (star U * A * U) i i = A.trace := by
    change Matrix.trace (star U * A * U) = A.trace
    rw [Matrix.trace_mul_comm (star U * A) U, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
  rw [← htrA, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [Finset.inf'_le hY.1.eigenvalues (Finset.mem_univ i),
      (hconj.diag_nonneg : 0 ≤ (star U * A * U) i i)]

theorem posSemidef_matrixTracePairing_pos {n : ℕ} {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hAne : A ≠ 0) (hY : Y.PosDef) : 0 < matrixTracePairing A Y := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact hAne (Matrix.ext fun i => Fin.elim0 i)
  obtain ⟨c₀, hc₀, hbound⟩ := posSemidef_matrixTracePairing_lower_bound hn hY
  have htr_ne : A.trace ≠ 0 := fun htr0 => hAne (hA.trace_eq_zero_iff.mp htr0)
  exact lt_of_lt_of_le (mul_pos hc₀ (lt_of_le_of_ne hA.trace_nonneg htr_ne.symm)) (hbound A hA)

private lemma matrixTracePairing_vecMulVec_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : matrixTracePairing A (Matrix.vecMulVec x x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [matrixTracePairing_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Self-duality of the positive-definite cone on integer matrices. -/
theorem mem_dualToroidalMonoid_positiveDefiniteCone_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    T ∈ dualToroidalMonoid (positiveDefiniteCone n) ↔
      ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  constructor
  · rintro ⟨hTsymm, hTpair⟩
    set A : Matrix (Fin n) (Fin n) ℝ := T.map Int.cast
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j => by simp [A, hTsymm.apply i j]))
      fun x => ?_
    change 0 ≤ x ⬝ᵥ (A *ᵥ x)
    by_contra hneg
    push Not at hneg
    set δ : ℝ := -(x ⬝ᵥ (A *ᵥ x))
    have hδ : 0 < δ := neg_pos.mpr hneg
    let ε : ℝ := δ / (2 * (|A.trace| + 1))
    have hε : 0 < ε := by positivity
    have hnonneg : 0 ≤ matrixTracePairing A (Matrix.vecMulVec x x + ε • 1) := hTpair _
      ((Matrix.PosDef.one.smul hε).posSemidef_add (by simpa using posSemidef_vecMulVec_self_star x))
    rw [show matrixTracePairing A (Matrix.vecMulVec x x + ε • 1) =
          matrixTracePairing A (Matrix.vecMulVec x x) + matrixTracePairing A (ε • 1) by
        simp [matrixTracePairing_def, mul_add, Matrix.trace_add], matrixTracePairing_vecMulVec_self,
      show matrixTracePairing A (ε • 1) = ε * A.trace by simp [matrixTracePairing_def]] at hnonneg
    have hlt : ε * |A.trace| < δ / 2 := by
      unfold ε
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg A.trace]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self A.trace) hε.le]
  · intro hpsd
    have hsymmR := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
    exact ⟨Matrix.ext fun i j => Int.cast_injective (hsymmR.apply i j),
      fun _ hR => posSemidef_matrixTracePairing_nonneg hpsd hR.posSemidef⟩

theorem norm_fourierJacobiChar_le_of_cusp {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ}
    (hT : T ∈ dualToroidalMonoid (positiveDefiniteCone n)) {Y₀ : Matrix (Fin n) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ siegelCuspNeighborhood Y₀) :
    ‖fourierJacobiChar T Z‖ ≤
      Real.exp (-2 * Real.pi * matrixTracePairing (T.map Int.cast) Y₀) := by
  rw [norm_fourierJacobiChar]
  refine Real.exp_le_exp.mpr ?_
  have hdiff := posSemidef_matrixTracePairing_nonneg
    ((mem_dualToroidalMonoid_positiveDefiniteCone_iff T).mp hT) hZ
  have hlin : matrixTracePairing (T.map Int.cast) (imagPartMatrix Z - Y₀) =
      matrixTracePairing (T.map Int.cast) (imagPartMatrix Z) -
        matrixTracePairing (T.map Int.cast) Y₀ := by
    simp [matrixTracePairing_def, mul_sub, Matrix.trace_sub]
  nlinarith [Real.pi_pos]

theorem norm_fourierJacobiChar_le_one {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ}
    (hT : T ∈ dualToroidalMonoid (positiveDefiniteCone n))
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ siegelTubeDomain n) :
    ‖fourierJacobiChar T Z‖ ≤ 1 := by
  rw [norm_fourierJacobiChar]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hT.2 (imagPartMatrix Z) hZ.2, Real.pi_pos])

theorem posSemidef_int_diag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ((A.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (i : Fin n) : 0 ≤ A i i := by
  exact_mod_cast (by simpa using hA.diag_nonneg (i := i) : (0 : ℝ) ≤ (A i i : ℝ))

theorem posSemidef_int_offDiag_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ((A.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (i j : Fin n) :
    |2 * A i j| ≤ A i i + A j j := by
  set M : Matrix (Fin n) (Fin n) ℝ := A.map Int.cast
  have hMji : M j i = M i j := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply i j
  have hp := (hA.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, 1]
  have hm := (hA.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, -1]
  simp only [Fin.sum_univ_two, dotProduct, mulVec, Pi.star_apply, star_trivial, submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp hm
  rw [hMji] at hp hm
  exact_mod_cast (abs_le.mpr ⟨by simpa [M] using (by linarith : -(M i i + M j j) ≤ 2 * M i j),
    by simpa [M] using (by linarith : 2 * M i j ≤ M i i + M j j)⟩ :
      |(2 : ℝ) * (A i j : ℝ)| ≤ (A i i : ℝ) + (A j j : ℝ))

theorem posSemidef_int_entry_abs_le_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ((A.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (i j : Fin n) :
    |A i j| ≤ A.trace := by
  have hoff := posSemidef_int_offDiag_abs_le hA i j
  have habs2 : |2 * A i j| = 2 * |A i j| := by
    rw [abs_mul]
    norm_num
  have hi : A i i ≤ A.trace :=
    Finset.single_le_sum (fun k _ => posSemidef_int_diag_nonneg hA k) (Finset.mem_univ i)
  have hj : A j j ≤ A.trace :=
    Finset.single_le_sum (fun k _ => posSemidef_int_diag_nonneg hA k) (Finset.mem_univ j)
  omega

/-- Fiber of pairs `(A, B)` of positive-semidefinite `n × n` integer matrices summing to `T`. -/
def semidefAddFiber {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    Set (Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ) :=
  {p | ((p.1.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    ((p.2.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧ p.1 + p.2 = T}

/-- Finiteness of integral positive-semidefinite addition fibers. -/
theorem semidefAddFiber_finite {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    (semidefAddFiber T).Finite := by
  let K : ℤ := ∑ i : Fin n, |T i i|
  have hbox : (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-K) K).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-K) K
  refine (hbox.prod hbox).subset ?_
  rintro ⟨(A : Matrix (Fin n) (Fin n) ℤ), (B : Matrix (Fin n) (Fin n) ℤ)⟩ ⟨hA, hB, hAB⟩
  have hAtr : A.trace ≤ K := (Finset.sum_le_sum (f := fun i => A i i) fun i _ => by
      have hii : A i i + B i i = T i i := congr_fun (congr_fun hAB i) i
      linarith [posSemidef_int_diag_nonneg hB i]).trans (Finset.sum_le_sum fun i _ => le_abs_self _)
  have hBtr : B.trace ≤ K := (Finset.sum_le_sum (f := fun i => B i i) fun i _ => by
      have hii : A i i + B i i = T i i := congr_fun (congr_fun hAB i) i
      linarith [posSemidef_int_diag_nonneg hA i]).trans (Finset.sum_le_sum fun i _ => le_abs_self _)
  exact ⟨fun i _ j _ => abs_le.mp ((posSemidef_int_entry_abs_le_trace hA i j).trans hAtr),
    fun i _ j _ => abs_le.mp ((posSemidef_int_entry_abs_le_trace hB i j).trans hBtr)⟩

/-- Formal boundary Fourier-Jacobi series in rank `n`. -/
abbrev FormalFourierJacobi (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℤ → ℂ

/-- Closed rank-2 formal Fourier-Jacobi series concentrated at the Cartan `A₂` period matrix. -/
def cartanRankTwoSeries : FormalFourierJacobi 2 :=
  fun T => if T = symmetricPeriodMatrix cartanRankTwoPairing then 1 else 0

/-- Closed rank-3 formal Fourier-Jacobi series concentrated at `principalRankThreePairing`. -/
def principalRankThreeSeries : FormalFourierJacobi 3 :=
  fun T => if T = symmetricPeriodMatrix principalRankThreePairing then 1 else 0

/-- Support condition restricting a formal Fourier-Jacobi series `c` to `dualToroidalMonoid σ`. -/
def IsSupportedOnDualMonoid {n : ℕ} (σ : Set (Matrix (Fin n) (Fin n) ℝ))
    (c : FormalFourierJacobi n) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) ℤ, c T ≠ 0 → T ∈ dualToroidalMonoid σ

/-- Multiplicative unit `1_FJ` of the formal Fourier-Jacobi algebra, concentrated at `T = 0`. -/
def unitFJ {n : ℕ} : FormalFourierJacobi n := fun T => if T = 0 then 1 else 0

theorem unitFJ_supported {n : ℕ} (σ : Set (Matrix (Fin n) (Fin n) ℝ)) :
    IsSupportedOnDualMonoid σ (unitFJ (n := n)) := fun T hT => by
  have hT0 : T = 0 := Decidable.byContradiction fun hne => hT (by simp [unitFJ, hne])
  exact hT0 ▸ zero_mem_dualToroidalMonoid σ

/-- Support of `cartanRankTwoSeries` on `dualToroidalMonoid (positiveDefiniteCone 2)`. -/
theorem isSupportedOnDualMonoid_cartanRankTwoSeries :
    IsSupportedOnDualMonoid (positiveDefiniteCone 2) cartanRankTwoSeries := fun T hT => by
  have hTeq : T = symmetricPeriodMatrix cartanRankTwoPairing :=
    Decidable.byContradiction fun hne => hT (by simp [cartanRankTwoSeries, hne])
  exact hTeq ▸ (mem_dualToroidalMonoid_positiveDefiniteCone_iff _).mpr
    isFaltingsChaiPositive_cartanRankTwoPairing.1.posSemidef

/-- Support of `principalRankThreeSeries` on `dualToroidalMonoid (positiveDefiniteCone 3)`. -/
theorem isSupportedOnDualMonoid_principalRankThreeSeries :
    IsSupportedOnDualMonoid (positiveDefiniteCone 3) principalRankThreeSeries := fun T hT => by
  have hTeq : T = symmetricPeriodMatrix principalRankThreePairing :=
    Decidable.byContradiction fun hne => hT (by simp [principalRankThreeSeries, hne])
  exact hTeq ▸ (mem_dualToroidalMonoid_positiveDefiniteCone_iff _).mpr
    isFaltingsChaiPositive_principalRankThreePairing.1.posSemidef

/-- Cauchy convolution product on semidefinite-supported formal Fourier-Jacobi series. -/
noncomputable def cauchyProductFJ {n : ℕ} (c₁ c₂ : FormalFourierJacobi n) :
    FormalFourierJacobi n := fun T => ∑ p ∈ (semidefAddFiber_finite T).toFinset, c₁ p.1 * c₂ p.2

theorem cauchyProductFJ_supported {n : ℕ} {σ : Set (Matrix (Fin n) (Fin n) ℝ)}
    {c₁ c₂ : FormalFourierJacobi n}
    (h₁ : IsSupportedOnDualMonoid σ c₁) (h₂ : IsSupportedOnDualMonoid σ c₂) :
    IsSupportedOnDualMonoid σ (cauchyProductFJ c₁ c₂) := fun T hT => by
  obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  rcases (Set.Finite.mem_toFinset (semidefAddFiber_finite T)).mp hp_mem with ⟨_, _, hAB⟩
  exact hAB ▸ add_mem_dualToroidalMonoid (h₁ p.1 (left_ne_zero_of_mul hp_ne))
    (h₂ p.2 (right_ne_zero_of_mul hp_ne))

theorem cauchyProductFJ_comm {n : ℕ} (c₁ c₂ : FormalFourierJacobi n) :
    cauchyProductFJ c₁ c₂ = cauchyProductFJ c₂ c₁ := by
  classical
  ext T
  unfold cauchyProductFJ
  refine Finset.sum_nbij Prod.swap ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
    (fun p _ => mul_comm (c₁ p.1) (c₂ p.2))
  · intro p hp
    simp only [Set.Finite.mem_toFinset] at hp ⊢
    exact ⟨hp.2.1, hp.1, by simpa [Prod.swap, add_comm] using hp.2.2⟩
  · intro p hp
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
    exact ⟨p.swap, Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr
      ⟨hp.2.1, hp.1, by simpa [Prod.swap, add_comm] using hp.2.2⟩), Prod.swap_swap p⟩

theorem cauchyProductFJ_assoc {n : ℕ} (c₁ c₂ c₃ : FormalFourierJacobi n) :
    cauchyProductFJ (cauchyProductFJ c₁ c₂) c₃ = cauchyProductFJ c₁ (cauchyProductFJ c₂ c₃) := by
  classical
  have hcast (M₁ M₂ : Matrix (Fin n) (Fin n) ℤ) :
      (((M₁ + M₂).map Int.cast : Matrix (Fin n) (Fin n) ℝ)) = M₁.map Int.cast + M₂.map Int.cast :=
    Matrix.ext fun _ _ => by simp
  ext T
  unfold cauchyProductFJ
  set F := fun X : Matrix (Fin n) (Fin n) ℤ => (semidefAddFiber_finite X).toFinset
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sigma (F T) (fun p => F p.1) (fun z => c₁ z.2.1 * c₂ z.2.2 * c₃ z.1.2),
      ← Finset.sum_sigma (F T) (fun p => F p.2) (fun z => c₁ z.1.1 * (c₂ z.2.1 * c₃ z.2.2))]
  refine Finset.sum_nbij (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_
    (fun x _ => mul_assoc (c₁ x.2.1) (c₂ x.2.2) (c₃ x.1.2))
  · intro x hx
    simp only [F, Finset.mem_sigma, Set.Finite.mem_toFinset] at hx ⊢
    rcases hx with ⟨⟨_, hC, hUC⟩, ⟨hA, hB, hAB⟩⟩
    exact ⟨⟨hA, hcast _ _ ▸ hB.add hC, by rw [← add_assoc, hAB, hUC]⟩, ⟨hB, hC, rfl⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx₁) with ⟨_, hx₁2⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx₂) with ⟨_, hx₂2⟩
    rcases (Set.Finite.mem_toFinset _).mp hx₁2 with ⟨_, _, hAB₁⟩
    rcases (Set.Finite.mem_toFinset _).mp hx₂2 with ⟨_, _, hAB₂⟩
    rcases Sigma.mk.inj heq with ⟨h1, h2⟩
    rcases Prod.mk.inj (eq_of_heq h2) with ⟨hBeq, hCeq⟩
    exact Sigma.ext (Prod.ext (by rw [← hAB₁, ← hAB₂, (Prod.mk.inj h1).1, hBeq]) hCeq)
      (heq_of_eq (Prod.ext (Prod.mk.inj h1).1 hBeq))
  · intro y hy
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
    rcases (Set.Finite.mem_toFinset _).mp hy1 with ⟨hA, _, hAV⟩
    rcases (Set.Finite.mem_toFinset _).mp hy2 with ⟨hB, hC, hBC⟩
    exact ⟨⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩, Finset.mem_coe.mpr <| Finset.mem_sigma.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨hcast _ _ ▸ hA.add hB, hC, by rw [add_assoc, hBC, hAV]⟩,
        (Set.Finite.mem_toFinset _).mpr ⟨hA, hB, rfl⟩⟩,
      Sigma.ext (Prod.ext rfl hBC) (heq_of_eq rfl)⟩

theorem unitFJ_cauchyProductFJ {n : ℕ} {c : FormalFourierJacobi n}
    (hc : IsSupportedOnDualMonoid (positiveDefiniteCone n) c) : cauchyProductFJ unitFJ c = c := by
  classical
  ext T
  unfold cauchyProductFJ unitFJ
  by_cases hT : ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
  · have hmem : ((0 : Matrix (Fin n) (Fin n) ℤ), T) ∈ (semidefAddFiber_finite T).toFinset :=
      (Set.Finite.mem_toFinset _).mpr
        ⟨(Matrix.ext fun _ _ => by simp :
          (((0 : Matrix (Fin n) (Fin n) ℤ).map Int.cast : Matrix (Fin n) (Fin n) ℝ)) = 0) ▸
            Matrix.PosSemidef.zero, hT, zero_add T⟩
    rw [Finset.sum_eq_single (0, T)]
    · simp
    · intro p hp hpne
      have hp1 : p.1 ≠ 0 := fun hp10 => hpne <| Prod.ext hp10 <| by
        have hsum := ((Set.Finite.mem_toFinset _).mp hp).2.2
        rwa [hp10, zero_add] at hsum
      simp [hp1]
    · exact fun hnot => False.elim (hnot hmem)
  · rw [Classical.byContradiction fun hne =>
      hT ((mem_dualToroidalMonoid_positiveDefiniteCone_iff T).mp (hc T hne))]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases (Set.Finite.mem_toFinset (semidefAddFiber_finite T)).mp hp with ⟨_, hB, hAB⟩
    have hp1 : p.1 ≠ 0 := by
      intro hp10
      rw [hp10, zero_add] at hAB
      exact hT (hAB ▸ hB)
    simp [hp1]

theorem cauchyProductFJ_unitFJ {n : ℕ} {c : FormalFourierJacobi n}
    (hc : IsSupportedOnDualMonoid (positiveDefiniteCone n) c) : cauchyProductFJ c unitFJ = c :=
  cauchyProductFJ_comm c unitFJ ▸ unitFJ_cauchyProductFJ hc

theorem cauchyProductFJ_add {n : ℕ} (c₁ c₂ c₃ : FormalFourierJacobi n) :
    cauchyProductFJ c₁ (c₂ + c₃) = cauchyProductFJ c₁ c₂ + cauchyProductFJ c₁ c₃ :=
  funext fun _ => by simp only [cauchyProductFJ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem add_cauchyProductFJ {n : ℕ} (c₁ c₂ c₃ : FormalFourierJacobi n) :
    cauchyProductFJ (c₁ + c₂) c₃ = cauchyProductFJ c₁ c₃ + cauchyProductFJ c₂ c₃ :=
  funext fun _ => by simp only [cauchyProductFJ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma summable_finVec_prod {α : Type*} {g : α → ℝ} (hnonneg : ∀ x : α, 0 ≤ g x)
    (hg : Summable g) : ∀ k : ℕ, Summable (fun v : Fin k → α => ∏ l : Fin k, g (v l))
  | 0 => Summable.of_finite
  | k + 1 => by
      have h_prod := Summable.mul_of_nonneg hg (summable_finVec_prod hnonneg hg k) hnonneg
        (fun _ => Finset.prod_nonneg fun _ _ => hnonneg _)
      let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
        { toFun := fun p => Fin.cons (α := fun _ => α) p.1 p.2, invFun := fun v => (v 0, Fin.tail v)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun v => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      exact e.summable_iff.mp (h_prod.congr fun p =>
        (Fin.prod_univ_succ fun l : Fin (k + 1) => g (Fin.cons (α := fun _ => α) p.1 p.2 l)).symm)

theorem summable_posSemidef_exp_neg_trace {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    Summable (Set.indicator {T : Matrix (Fin n) (Fin n) ℤ |
      ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef}
      (fun T => Real.exp (-α * ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).trace))) := by
  classical
  let β : ℝ := α / ((n : ℝ) * (n : ℝ))
  have hβ : 0 < β := div_pos hα (by positivity)
  have h1d : Summable (fun m : ℤ => Real.exp (-β * |(m : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun k : ℕ => Real.exp (-β * (k : ℝ))) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))).congr fun k => by
          rw [← Real.exp_nat_mul]
          ring_nf
    exact ⟨hnat.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)],
      hnat.congr fun k => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]⟩
  have hmat : Summable (fun T : Matrix (Fin n) (Fin n) ℤ =>
      ∏ i : Fin n, ∏ j : Fin n, Real.exp (-β * |(T i j : ℝ)|)) :=
    summable_finVec_prod (fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
      (summable_finVec_prod (fun _ => Real.exp_nonneg _) h1d n) n
  refine Summable.of_nonneg_of_le (fun T => by
      rw [Set.indicator_apply]
      split_ifs
      · exact Real.exp_nonneg _
      · exact le_rfl) (fun T => ?_) hmat
  rw [Set.indicator_apply]
  split_ifs with hpsd
  · simp_rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [show (∑ i : Fin n, ∑ j : Fin n, -β * |(T i j : ℝ)|) =
        -β * ∑ i : Fin n, ∑ j : Fin n, |(T i j : ℝ)| by simp_rw [Finset.mul_sum],
      show ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).trace = (T.trace : ℝ) by
        simp [Matrix.trace]]
    have hsum_le : (∑ i : Fin n, ∑ j : Fin n, |(T i j : ℝ)|) ≤
        ((n : ℝ) * (n : ℝ)) * (T.trace : ℝ) := by
      calc (∑ i : Fin n, ∑ j : Fin n, |(T i j : ℝ)|)
        _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (T.trace : ℝ) := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => by
              exact_mod_cast posSemidef_int_entry_abs_le_trace hpsd i j
        _ = ((n : ℝ) * (n : ℝ)) * (T.trace : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hβcancel : β * (((n : ℝ) * (n : ℝ)) * (T.trace : ℝ)) = α * (T.trace : ℝ) := by
      unfold β
      field_simp
    linarith [mul_le_mul_of_nonneg_left hsum_le hβ.le]
  · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _

/-- Analytic evaluation `∑' T, c(T) q^T(Z)` of a formal Fourier-Jacobi series. -/
noncomputable def evalFourierJacobi {n : ℕ} (c : FormalFourierJacobi n)
    (Z : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑' T, c T * fourierJacobiChar T Z

@[scoped simp] theorem evalFourierJacobi_unitFJ {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    evalFourierJacobi (unitFJ (n := n)) Z = 1 := by
  unfold evalFourierJacobi unitFJ
  rw [show (fun T : Matrix (Fin n) (Fin n) ℤ =>
      (if T = 0 then (1 : ℂ) else 0) * fourierJacobiChar T Z) = fun T => if T = 0 then 1 else 0 from
    funext fun T => by
      by_cases hT : T = 0
      · simp [hT, fourierJacobiChar_zero]
      · simp [hT], tsum_ite_eq]

theorem summable_norm_fourierJacobi_on_cusp {n : ℕ} {c : FormalFourierJacobi n}
    (hc : IsSupportedOnDualMonoid (positiveDefiniteCone n) c) {Y₀ : Matrix (Fin n) (Fin n) ℝ}
    (hsum : Summable (fun T : Matrix (Fin n) (Fin n) ℤ =>
      ‖c T‖ * Real.exp (-2 * Real.pi * matrixTracePairing (T.map Int.cast) Y₀)))
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ siegelCuspNeighborhood Y₀) :
    Summable (fun T : Matrix (Fin n) (Fin n) ℤ => ‖c T * fourierJacobiChar T Z‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) hsum
  rw [norm_mul]
  by_cases hcT : c T = 0
  · simp [hcT]
  · exact mul_le_mul_of_nonneg_left (norm_fourierJacobiChar_le_of_cusp (hc T hcT) hZ)
      (norm_nonneg (c T))

/-- **Lan's Comparison Homomorphism Theorem**: analytic evaluation preserves Cauchy convolution. -/
theorem evalFourierJacobi_cauchyProductFJ {n : ℕ} {c₁ c₂ : FormalFourierJacobi n}
    (h₁ : IsSupportedOnDualMonoid (positiveDefiniteCone n) c₁)
    (h₂ : IsSupportedOnDualMonoid (positiveDefiniteCone n) c₂) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hsum₁ : Summable (fun T : Matrix (Fin n) (Fin n) ℤ => ‖c₁ T * fourierJacobiChar T Z‖))
    (hsum₂ : Summable (fun T : Matrix (Fin n) (Fin n) ℤ => ‖c₂ T * fourierJacobiChar T Z‖)) :
    evalFourierJacobi (cauchyProductFJ c₁ c₂) Z =
      evalFourierJacobi c₁ Z * evalFourierJacobi c₂ Z := by
  classical
  unfold evalFourierJacobi
  rw [tsum_mul_tsum_of_summable_norm hsum₁ hsum₂]
  set f : Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ → ℂ :=
    fun p => (c₁ p.1 * fourierJacobiChar p.1 Z) * (c₂ p.2 * fourierJacobiChar p.2 Z)
  have hf : Summable f :=
    ((Summable.mul_of_nonneg hsum₁ hsum₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun _ => (norm_mul _ _).symm).of_norm
  rw [← (hf.hasSum.tsum_fiberwise (fun p => p.1 + p.2)).tsum_eq]
  congr 1
  ext T
  let gMap : {q // q ∈ (semidefAddFiber_finite T).toFinset} →
      (fun p : Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ => p.1 + p.2) ⁻¹' {T} :=
    fun q => ⟨q.1, (Set.Finite.mem_toFinset (semidefAddFiber_finite T)).mp q.2 |>.2.2⟩
  have hgMap_inj : Function.Injective gMap := fun q₁ q₂ hq => by
    have h1 : (gMap q₁).1 = (gMap q₂).1 := congr_arg Subtype.val hq
    exact Subtype.ext h1
  rw [tsum_eq_sum (s := (semidefAddFiber_finite T).toFinset.attach.map ⟨gMap, hgMap_inj⟩)]
  · unfold cauchyProductFJ
    rw [Finset.sum_mul, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk, gMap]
    rw [Finset.sum_attach]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← ((Set.Finite.mem_toFinset (semidefAddFiber_finite T)).mp hp).2.2, fourierJacobiChar_add]
    unfold f
    ring
  · intro b hb
    by_contra hfb
    have hpsd₁ := (mem_dualToroidalMonoid_positiveDefiniteCone_iff b.1.1).mp
      (h₁ b.1.1 fun h0 => hfb (by simp [f, h0]))
    have hpsd₂ := (mem_dualToroidalMonoid_positiveDefiniteCone_iff b.1.2).mp
      (h₂ b.1.2 fun h0 => hfb (by simp [f, h0]))
    exact hb (Finset.mem_map.mpr ⟨⟨b.1, (Set.Finite.mem_toFinset _).mpr ⟨hpsd₁, hpsd₂, b.2⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩)

/-- Symmetric real torsion shift `(2M)⁻¹ (B + Bᵀ)` associated to an `n × n` residue grid `B`. -/
noncomputable def gridShiftMatrix {n : ℕ} (M : ℕ) (B : Matrix (Fin n) (Fin n) (Fin M)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((2 * (M : ℝ))⁻¹) • Matrix.of fun i j => ((B i j : ℕ) : ℝ) + ((B j i : ℕ) : ℝ)

theorem isSymm_gridShiftMatrix {n : ℕ} (M : ℕ) (B : Matrix (Fin n) (Fin n) (Fin M)) :
    (gridShiftMatrix M B).IsSymm := Matrix.ext fun _ _ => by
  simp only [gridShiftMatrix, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  ring

private lemma cyclic_torsion_char_sum {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    (M : ℂ)⁻¹ * (∑ k : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((k : ℕ) : ℂ) / (M : ℂ))) =
        if (M : ℤ) ∣ m then 1 else 0 := by
  have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
  rw [Fin.sum_univ_eq_sum_range (fun k =>
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (M : ℂ))) M,
    show (∑ k ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (M : ℂ)))
      = ∑ k ∈ Finset.range M, ζ ^ k from Finset.sum_congr rfl fun k _ => by
        rw [← Complex.exp_nat_mul]
        exact congr_arg Complex.exp (by ring)]
  by_cases hdvd : (M : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      unfold ζ
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast
          field_simp,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I]
      simp
    simp [hζ1, hMneC]
  · simp only [hdvd, ↓reduceIte]
    have hζne1 : ζ ≠ 1 := fun hζ1 => hdvd <| by
      rcases Complex.exp_eq_one_iff.mp hζ1 with ⟨q, hq⟩
      have hpi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hmq : (m : ℂ) = (M : ℂ) * (q : ℂ) :=
        mul_left_cancel₀ hpi_ne (by linear_combination (div_eq_iff hMneC).mp hq)
      have hcast : ((m : ℤ) : ℂ) = (((M : ℤ) * q : ℤ) : ℂ) := by
        push_cast
        exact hmq
      exact ⟨q, Int.cast_injective hcast⟩
    have hζM : ζ ^ M = 1 := by
      unfold ζ
      rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp, Complex.exp_int_mul,
        Complex.exp_two_pi_mul_I]
      simp
    rw [geom_sum_eq hζne1 M, hζM, sub_self, zero_div, mul_zero]

private lemma gridShift_char_orthogonality {n M : ℕ} (hM : 1 ≤ M)
    {D : Matrix (Fin n) (Fin n) ℤ} (hDsymm : D.IsSymm) :
    ((∀ i j : Fin n, (M : ℤ) ∣ D i j) →
        (((M : ℂ) ^ (n * n))⁻¹) * (∑ B : Matrix (Fin n) (Fin n) (Fin M),
          fourierJacobiChar D ((gridShiftMatrix M B).map Complex.ofReal)) = 1) ∧
      (¬ (∀ i j : Fin n, (M : ℤ) ∣ D i j) →
        (((M : ℂ) ^ (n * n))⁻¹) * (∑ B : Matrix (Fin n) (Fin n) (Fin M),
          fourierJacobiChar D ((gridShiftMatrix M B).map Complex.ofReal)) = 0) := by
  have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : Fin n → Fin n → Fin M → ℂ := fun i j k =>
    Complex.exp (2 * Real.pi * Complex.I * (D i j : ℂ) * ((k : ℕ) : ℂ) / (M : ℂ))
  have hchar : ∀ B : Matrix (Fin n) (Fin n) (Fin M),
      fourierJacobiChar D ((gridShiftMatrix M B).map Complex.ofReal) =
        ∏ i : Fin n, ∏ j : Fin n, φ i j (B i j) := fun B => by
    unfold fourierJacobiChar φ
    simp_rw [← Complex.exp_sum]
    congr 1
    set SD := ∑ i : Fin n, ∑ j : Fin n, (D i j : ℂ) * ((B i j : ℕ) : ℂ)
    have hsymm1 : (∑ i : Fin n, ∑ j : Fin n, (D i j : ℂ) * ((B j i : ℕ) : ℂ)) = SD := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hDsymm.apply i j]
    have htr1 : Matrix.trace ((D.map Int.cast : Matrix (Fin n) (Fin n) ℂ) *
        (gridShiftMatrix M B).map Complex.ofReal) = ((2 * (M : ℂ))⁻¹) *
          ((∑ i : Fin n, ∑ j : Fin n, (D i j : ℂ) * ((B j i : ℕ) : ℂ)) + SD) := by
      simp only [SD, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
        gridShiftMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [htr1, hsymm1, ← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  have hprod_eq : (((M : ℂ) ^ (n * n))⁻¹) * (∑ B : Matrix (Fin n) (Fin n) (Fin M),
      fourierJacobiChar D ((gridShiftMatrix M B).map Complex.ofReal)) =
        ∏ i : Fin n, ∏ j : Fin n, (if (M : ℤ) ∣ D i j then (1 : ℂ) else 0) := by
    simp_rw [hchar]
    have hfactor : (∑ B : Matrix (Fin n) (Fin n) (Fin M), ∏ i : Fin n, ∏ j : Fin n, φ i j (B i j)) =
        ∏ i : Fin n, ∏ j : Fin n, ∑ k : Fin M, φ i j k := by
      change (∑ B : Fin n → Fin n → Fin M, ∏ i : Fin n, ∏ j : Fin n, φ i j (B i j)) =
        ∏ i : Fin n, ∏ j : Fin n, ∑ k : Fin M, φ i j k
      rw [← Fintype.prod_sum fun i (r : Fin n → Fin M) => ∏ j : Fin n, φ i j (r j)]
      exact Finset.prod_congr rfl fun i _ => (Fintype.prod_sum (φ i)).symm
    rw [hfactor, show (((M : ℂ) ^ (n * n))⁻¹) = ∏ _ : Fin n, ∏ _ : Fin n, (M : ℂ)⁻¹ by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, inv_pow],
      ← Finset.prod_mul_distrib]
    dsimp only [φ]
    simp_rw [← Finset.prod_mul_distrib, cyclic_torsion_char_sum hM]
  rw [hprod_eq]
  refine ⟨fun hall => Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
    ite_eq_left_iff.mpr fun h => False.elim (h (hall i j)), fun hall => ?_⟩
  push Not at hall
  rcases hall with ⟨i₀, j₀, hndvd⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (Finset.prod_eq_zero (Finset.mem_univ j₀)
      (ite_eq_right_iff.mpr fun h => False.elim (hndvd h)))

/-- Discrete `M`-torsion Fourier average extracting the `T₀`-th Fourier-Jacobi coefficient. -/
noncomputable def torsionFourierAverage {n : ℕ} (c : FormalFourierJacobi n)
    (Z₀ : Matrix (Fin n) (Fin n) ℂ) (T₀ : Matrix (Fin n) (Fin n) ℤ) (M : ℕ) : ℂ :=
  (((M : ℂ) ^ (n * n))⁻¹) * ∑ B : Matrix (Fin n) (Fin n) (Fin M),
    fourierJacobiChar (-T₀) (Z₀ + (gridShiftMatrix M B).map Complex.ofReal) *
      evalFourierJacobi c (Z₀ + (gridShiftMatrix M B).map Complex.ofReal)

/-- Convergence of the discrete torsion Fourier average to `c T₀` as `M → ∞`. -/
theorem tendsto_torsionFourierAverage {n : ℕ} {c : FormalFourierJacobi n}
    (hsymm : ∀ T : Matrix (Fin n) (Fin n) ℤ, c T ≠ 0 → T.IsSymm) {Z₀ : Matrix (Fin n) (Fin n) ℂ}
    (hsum : Summable (fun T : Matrix (Fin n) (Fin n) ℤ => ‖c T * fourierJacobiChar T Z₀‖))
    {T₀ : Matrix (Fin n) (Fin n) ℤ} (hT₀ : T₀.IsSymm) :
    Tendsto (torsionFourierAverage c Z₀ T₀) Filter.atTop (𝓝 (c T₀)) := by
  classical
  let f : ℕ → Matrix (Fin n) (Fin n) ℤ → ℂ := fun M T =>
    if 1 ≤ M then c T * fourierJacobiChar (T - T₀) Z₀ *
      (if ∀ i j : Fin n, (M : ℤ) ∣ (T i j - T₀ i j) then 1 else 0) else 0
  have heq_ev : ∀ᶠ M : ℕ in Filter.atTop,
      torsionFourierAverage c Z₀ T₀ M = ∑' T : Matrix (Fin n) (Fin n) ℤ, f M T := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    unfold torsionFourierAverage evalFourierJacobi
    set sB : Matrix (Fin n) (Fin n) (Fin M) → Matrix (Fin n) (Fin n) ℂ :=
      fun B => (gridShiftMatrix M B).map Complex.ofReal
    have hterm_sum : ∀ B : Matrix (Fin n) (Fin n) (Fin M), Summable (fun T =>
        fourierJacobiChar (-T₀) (Z₀ + sB B) * (c T * fourierJacobiChar T (Z₀ + sB B))) := by
      intro B
      have hnorm : Summable (fun T => ‖c T * fourierJacobiChar T (Z₀ + sB B)‖) :=
        hsum.congr fun T => by simp only [sB, norm_mul, norm_fourierJacobiChar,
          imagPartMatrix_add_ofReal]
      exact (hnorm.of_norm).mul_left _
    simp_rw [← tsum_mul_left]
    rw [(Summable.tsum_finsetSum (s := Finset.univ) fun B _ => hterm_sum B).symm, ← tsum_mul_left]
    congr 1
    ext T
    simp only [f, hM, ↓reduceIte]
    by_cases hcT : c T = 0
    · simp [hcT]
    · have hfactor : (∑ B : Matrix (Fin n) (Fin n) (Fin M),
          fourierJacobiChar (-T₀) (Z₀ + sB B) * (c T * fourierJacobiChar T (Z₀ + sB B))) =
          (c T * fourierJacobiChar (T - T₀) Z₀) *
            ∑ B : Matrix (Fin n) (Fin n) (Fin M), fourierJacobiChar (T - T₀) (sB B) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hcomb : fourierJacobiChar (-T₀) (Z₀ + sB B) * fourierJacobiChar T (Z₀ + sB B) =
            fourierJacobiChar (T - T₀) Z₀ * fourierJacobiChar (T - T₀) (sB B) := by
          rw [← fourierJacobiChar_add, neg_add_eq_sub, fourierJacobiChar_add_right]
        linear_combination c T * hcomb
      have horth := gridShift_char_orthogonality hM ((hsymm T hcT).sub hT₀)
      have hreassoc : (((M : ℂ) ^ (n * n))⁻¹) *
          ((c T * fourierJacobiChar (T - T₀) Z₀) *
            ∑ B : Matrix (Fin n) (Fin n) (Fin M), fourierJacobiChar (T - T₀) (sB B)) =
          (c T * fourierJacobiChar (T - T₀) Z₀) *
            ((((M : ℂ) ^ (n * n))⁻¹) *
              ∑ B : Matrix (Fin n) (Fin n) (Fin M),
                fourierJacobiChar (T - T₀) ((gridShiftMatrix M B).map Complex.ofReal)) := by
        dsimp only [sB]
        ring
      rw [hfactor, hreassoc]
      split_ifs with hdvd
      · rw [horth.1 hdvd]
      · rw [horth.2 hdvd]
  refine Tendsto.congr' (EventuallyEq.symm heq_ev) ?_
  let g : Matrix (Fin n) (Fin n) ℤ → ℂ := fun T => if T = T₀ then c T₀ else 0
  rw [← tsum_ite_eq T₀ (fun _ => c T₀)]
  change Tendsto (fun M => ∑' T, f M T) Filter.atTop (𝓝 (∑' T, g T))
  refine tendsto_tsum_of_dominated_convergence (hsum.mul_right ‖fourierJacobiChar (-T₀) Z₀‖)
    (fun T => ?_) (Filter.Eventually.of_forall fun M T => ?_)
  · by_cases hTeq : T = T₀
    · subst hTeq
      simp only [g, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      simp [f, hM]
    · simp only [g, hTeq, ↓reduceIte]
      have ⟨i₀, j₀, hdiff_ne⟩ : ∃ i₀ j₀ : Fin n, T i₀ j₀ - T₀ i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hTeq (Matrix.ext fun i j => sub_eq_zero.mp (hall i j))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ((T i₀ j₀ - T₀ i₀ j₀).natAbs + 1)] with M hM
      have hM1 : 1 ≤ M := by omega
      have hall_false : ¬ (∀ i j : Fin n, (M : ℤ) ∣ (T i j - T₀ i j)) := fun h => by
        have hle := Int.natAbs_le_of_dvd_ne_zero (h i₀ j₀) hdiff_ne
        omega
      simp only [f, hM1, hall_false, ↓reduceIte, mul_zero]
  · unfold f
    by_cases hM1 : 1 ≤ M
    · by_cases hall : ∀ i j : Fin n, (M : ℤ) ∣ (T i j - T₀ i j)
      · simp only [hM1, ↓reduceIte, ite_eq_left_iff.mpr fun h => False.elim (h hall), mul_one]
        rw [sub_eq_add_neg, fourierJacobiChar_add, ← mul_assoc, norm_mul]
      · simp only [hM1, hall, ↓reduceIte, mul_zero, norm_zero]
        positivity
    · simp only [hM1, ↓reduceIte, norm_zero]
      positivity

/-- **Uniqueness of Fourier-Jacobi Coefficients / Injectivity of Lan's Comparison Map**. -/
theorem evalFourierJacobi_injective_on_tube {n : ℕ} {c₁ c₂ : FormalFourierJacobi n}
    (hsymm₁ : ∀ T : Matrix (Fin n) (Fin n) ℤ, c₁ T ≠ 0 → T.IsSymm)
    (hsymm₂ : ∀ T : Matrix (Fin n) (Fin n) ℤ, c₂ T ≠ 0 → T.IsSymm)
    {Z₀ : Matrix (Fin n) (Fin n) ℂ} (hZ₀ : Z₀ ∈ siegelTubeDomain n)
    (hsum₁ : Summable (fun T : Matrix (Fin n) (Fin n) ℤ => ‖c₁ T * fourierJacobiChar T Z₀‖))
    (hsum₂ : Summable (fun T : Matrix (Fin n) (Fin n) ℤ => ‖c₂ T * fourierJacobiChar T Z₀‖))
    (heval : ∀ Z ∈ siegelTubeDomain n, evalFourierJacobi c₁ Z = evalFourierJacobi c₂ Z) :
    c₁ = c₂ := by
  ext T₀
  by_cases hT₀ : T₀.IsSymm
  · have havg_eq : torsionFourierAverage c₁ Z₀ T₀ = torsionFourierAverage c₂ Z₀ T₀ :=
      funext fun M => congr_arg _ <| Finset.sum_congr rfl fun B _ => by
        have hmem : Z₀ + (gridShiftMatrix M B).map Complex.ofReal ∈ siegelTubeDomain n :=
          ⟨Matrix.ext fun i j => by simp [hZ₀.1.apply i j, (isSymm_gridShiftMatrix M B).apply i j],
            imagPartMatrix_add_ofReal Z₀ (gridShiftMatrix M B) ▸ hZ₀.2⟩
        rw [heval _ hmem]
    exact tendsto_nhds_unique (havg_eq ▸ tendsto_torsionFourierAverage hsymm₁ hsum₁ hT₀)
      (tendsto_torsionFourierAverage hsymm₂ hsum₂ hT₀)
  · rw [Classical.byContradiction fun hne => hT₀ (hsymm₁ T₀ hne),
      Classical.byContradiction fun hne => hT₀ (hsymm₂ T₀ hne)]

/-! ### Part 3: Nilpotent Cusp Transvections and Lan-Koecher Automatic Holomorphy (`n ≥ 2`) -/

/-- Nonzero vector `w` over any commutative `StarRing` satisfying `star w ⬝ᵥ v = 0` (`n ≥ 2`). -/
def orthogonalStarVec {R : Type*} [CommRing R] [StarRing R] [DecidableEq R] {n : ℕ}
    (hn : 2 ≤ n) (v : Fin n → R) : Fin n → R :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  if v i₀ = 0 ∧ v i₁ = 0 then fun i => if i = i₀ then 1 else 0
  else fun i => if i = i₀ then -star (v i₁) else if i = i₁ then star (v i₀) else 0

theorem orthogonalStarVec_ne_zero {R : Type*} [CommRing R] [StarRing R] [Nontrivial R]
    [DecidableEq R] {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) : orthogonalStarVec hn v ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by norm_num [i₀, i₁])
  intro hz
  unfold orthogonalStarVec at hz
  by_cases hboth : v i₀ = 0 ∧ v i₁ = 0
  · exact one_ne_zero (α := R) (by simpa [i₀, i₁, hboth] using congr_fun hz i₀)
  · have hv1 : -star (v i₁) = 0 := by simpa [i₀, i₁, hboth] using congr_fun hz i₀
    have hv0 : star (v i₀) = 0 := by simpa [i₀, i₁, hboth, h10] using congr_fun hz i₁
    exact hboth ⟨star_eq_zero.mp hv0, star_eq_zero.mp (neg_eq_zero.mp hv1)⟩

theorem dotProduct_star_orthogonalStarVec {R : Type*} [CommRing R] [StarRing R]
    [DecidableEq R] {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) :
    dotProduct (star (orthogonalStarVec hn v)) v = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by norm_num [i₀, i₁])
  unfold dotProduct
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i₁⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
      star (orthogonalStarVec hn v) i * v i = 0 := Finset.sum_eq_zero fun i hi => by
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    unfold orthogonalStarVec
    by_cases hboth : v i₀ = 0 ∧ v i₁ = 0
    · simp [i₀, i₁, hboth, hi0]
    · simp [i₀, i₁, hboth, hi0, hi1]
  rw [hrest, add_zero]
  unfold orthogonalStarVec
  by_cases hboth : v i₀ = 0 ∧ v i₁ = 0
  · simp [i₀, i₁, hboth, h10]
  · simp only [Pi.star_apply, i₀, i₁, hboth, ↓reduceIte, h10, star_neg, star_star]
    ring

private lemma det_one_add_smul_vecMulVec_star {R : Type*} [CommRing R] [StarRing R]
    [DecidableEq R] {n : ℕ} (hn : 2 ≤ n) (k : R) (v : Fin n → R) :
    (1 + k • Matrix.vecMulVec v (star (orthogonalStarVec hn v))).det = 1 := by
  rw [show k • Matrix.vecMulVec v (star (orthogonalStarVec hn v)) = Matrix.replicateCol Unit (k • v)
      * Matrix.replicateRow Unit (star (orthogonalStarVec hn v)) from Matrix.ext fun _ _ => by
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
          Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul,
          Fintype.univ_punit, Finset.sum_singleton]
        exact (mul_assoc _ _ _).symm,
    Matrix.det_one_add_replicateCol_mul_replicateRow,
    show dotProduct (star (orthogonalStarVec hn v)) (k • v) =
      k * dotProduct (star (orthogonalStarVec hn v)) v by
        simp [dotProduct, Finset.mul_sum, mul_left_comm],
    dotProduct_star_orthogonalStarVec, mul_zero, add_zero]

private lemma conjTranspose_one_add_vecMulVec_trace {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {n : ℕ} (H Y₀ : Matrix (Fin n) (Fin n) 𝕜) (v w : Fin n → 𝕜) {s : 𝕜} (hs : star s = s) :
    let E := Matrix.vecMulVec v (star w)
    Matrix.trace (((1 + s • E)ᴴ * H * (1 + s • E)) * Y₀) = Matrix.trace (H * Y₀) +
      s * Matrix.trace ((Eᴴ * H + H * E) * Y₀) +
        s ^ 2 * (star v ⬝ᵥ (H *ᵥ v)) * (star w ⬝ᵥ (Y₀ *ᵥ w)) := by
  intro E
  have hmat : (1 + s • E)ᴴ * H * (1 + s • E) =
      H + s • (Eᴴ * H + H * E) + (s ^ 2) • (Eᴴ * H * E) := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, hs, add_mul, Matrix.one_mul,
      mul_add, Matrix.mul_one, add_mul, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_smul, sq, smul_add]
    abel
  set qH : 𝕜 := star v ⬝ᵥ (H *ᵥ v)
  have hentry : ∀ i j : Fin n, (Eᴴ * H * E) i j = qH * (w i * star (w j)) := fun i j => by
    simp only [qH, E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul', star_star, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hE_tr : Matrix.trace ((Eᴴ * H * E) * Y₀) = qH * (star w ⬝ᵥ (Y₀ *ᵥ w)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hentry, dotProduct, mulVec,
      Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hmat, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, hE_tr, smul_eq_mul, smul_eq_mul]
  ring

/-- Explicit nonzero integer vector orthogonal to `v : Fin n → ℤ` in rank `n ≥ 2`. -/
def orthogonalIntVec {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) : Fin n → ℤ := orthogonalStarVec hn v

theorem orthogonalIntVec_ne_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) :
    orthogonalIntVec hn v ≠ 0 := orthogonalStarVec_ne_zero hn v

theorem dotProduct_orthogonalIntVec_self {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) :
    dotProduct (orthogonalIntVec hn v) v = 0 := dotProduct_star_orthogonalStarVec hn v

/-- Rank-one nilpotent integer matrix `E_v = v · w_vᵀ` attached to `v : Fin n → ℤ` (`n ≥ 2`). -/
def nilpotentCuspMatrix {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.vecMulVec v (orthogonalIntVec hn v)

/-- Unipotent congruence-level `N` transvection `U_m = I_n + (N m) E_v ∈ SL_n(ℤ)`. -/
def transvectionCusp {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → ℤ) (m : ℤ) :
    Matrix (Fin n) (Fin n) ℤ := 1 + ((N : ℤ) * m) • nilpotentCuspMatrix hn v

theorem nilpotentCuspMatrix_mul_self {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) :
    nilpotentCuspMatrix hn v * nilpotentCuspMatrix hn v = 0 := Matrix.ext fun i j => by
  unfold nilpotentCuspMatrix
  have hfactor : (∑ k : Fin n, v i * orthogonalIntVec hn v k * (v k * orthogonalIntVec hn v j)) =
      v i * dotProduct (orthogonalIntVec hn v) v * orthogonalIntVec hn v j := by
    unfold dotProduct
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  rw [hfactor, dotProduct_orthogonalIntVec_self, mul_zero, zero_mul]

theorem transvectionCusp_mul_add {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → ℤ) (m₁ m₂ : ℤ) :
    transvectionCusp hn N v m₁ * transvectionCusp hn N v m₂ =
      transvectionCusp hn N v (m₁ + m₂) := by
  unfold transvectionCusp
  rw [add_mul, Matrix.one_mul, mul_add, Matrix.mul_one, smul_mul_smul,
    nilpotentCuspMatrix_mul_self, smul_zero, add_zero, add_assoc, ← add_smul,
    add_comm ((N : ℤ) * m₂) ((N : ℤ) * m₁), mul_add]

theorem transvectionCusp_mul_neg {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → ℤ) (m : ℤ) :
    transvectionCusp hn N v m * transvectionCusp hn N v (-m) = 1 := by
  rw [transvectionCusp_mul_add, add_neg_cancel, transvectionCusp, mul_zero, zero_smul, add_zero]

theorem transvectionCusp_neg_mul {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → ℤ) (m : ℤ) :
    transvectionCusp hn N v (-m) * transvectionCusp hn N v m = 1 := by
  rw [transvectionCusp_mul_add, neg_add_cancel, transvectionCusp, mul_zero, zero_smul, add_zero]

theorem det_transvectionCusp {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → ℤ) (m : ℤ) :
    (transvectionCusp hn N v m).det = 1 := det_one_add_smul_vecMulVec_star hn ((N : ℤ) * m) v

theorem dvd_transvectionCusp_sub_one {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → ℤ) (m : ℤ)
    (i j : Fin n) : (N : ℤ) ∣ (transvectionCusp hn N v m - 1) i j := by
  rw [transvectionCusp, add_sub_cancel_left]
  exact ⟨m * nilpotentCuspMatrix hn v i j, by simp [mul_assoc]⟩

/-- Explicit quadratic polynomial expansion in `m` of `tr((U_mᵀ T U_m) Y₀)`. -/
theorem matrixTracePairing_transvectionCusp {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → ℤ) (m : ℤ)
    (T Y₀ : Matrix (Fin n) (Fin n) ℝ) :
    matrixTracePairing (((transvectionCusp hn N v m).map Int.cast)ᵀ * T *
      (transvectionCusp hn N v m).map Int.cast) Y₀ = matrixTracePairing T Y₀ +
        ((N : ℝ) * (m : ℝ)) * matrixTracePairing
          (((nilpotentCuspMatrix hn v).map Int.cast)ᵀ * T +
            T * (nilpotentCuspMatrix hn v).map Int.cast) Y₀ +
        ((N : ℝ) ^ 2 * ((Int.cast ∘ v) ⬝ᵥ (T *ᵥ (Int.cast ∘ v))) *
          ((Int.cast ∘ orthogonalIntVec hn v) ⬝ᵥ
            (Y₀ *ᵥ (Int.cast ∘ orthogonalIntVec hn v)))) * (m : ℝ) ^ 2 := by
  set vR : Fin n → ℝ := Int.cast ∘ v
  set wR : Fin n → ℝ := Int.cast ∘ orthogonalIntVec hn v
  set ER : Matrix (Fin n) (Fin n) ℝ := (nilpotentCuspMatrix hn v).map Int.cast
  have hER : ER = Matrix.vecMulVec vR (star wR) :=
    Matrix.ext fun _ _ => by simp [ER, nilpotentCuspMatrix, vR, wR, Matrix.vecMulVec_apply]
  have hUmap : ((transvectionCusp hn N v m).map Int.cast : Matrix (Fin n) (Fin n) ℝ) =
      1 + ((N : ℝ) * (m : ℝ)) • ER := Matrix.ext fun i j => by
    simp only [transvectionCusp, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, ER]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hct : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = Mᴴ := fun _ => Matrix.ext fun _ _ => rfl
  simp_rw [matrixTracePairing_def]
  rw [hUmap, hER, hct]
  have htr := conjTranspose_one_add_vecMulVec_trace T Y₀ vR wR (s := (N : ℝ) * (m : ℝ)) rfl
  simp only [← hct, star_trivial] at htr ⊢
  rw [htr]
  ring

private lemma exp_quadratic_cusp_bound_nonneg {A B C cNorm M : ℝ} (hc : 0 < cNorm)
    (hbdd : ∀ m : ℤ, cNorm * Real.exp (-2 * Real.pi * (A + B * (m : ℝ) + C * (m : ℝ) ^ 2)) ≤ M) :
    0 ≤ C := by
  let K : ℝ := -(Real.log (M / cNorm) / (2 * Real.pi))
  have hquad : ∀ m : ℤ, K ≤ A + B * (m : ℝ) + C * (m : ℝ) ^ 2 := fun m => by
    have hlog := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hc).mpr (mul_comm cNorm _ ▸ hbdd m))
    rw [Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ 2 * Real.pi)
    rw [show -2 * Real.pi * (A + B * (m : ℝ) + C * (m : ℝ) ^ 2) / (2 * Real.pi) =
        -(A + B * (m : ℝ) + C * (m : ℝ) ^ 2) by field_simp [Real.pi_ne_zero]] at hdiv
    unfold K
    linarith
  by_contra hC
  push Not at hC
  let m : ℤ := (Int.natAbs (Int.floor ((|K - A| + 1) / (-C))) : ℤ) + 1
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  have hle : (Int.floor ((|K - A| + 1) / (-C)) : ℝ) ≤
      ((Int.natAbs (Int.floor ((|K - A| + 1) / (-C))) : ℤ) : ℝ) := by
    exact_mod_cast (le_abs_self (Int.floor ((|K - A| + 1) / (-C)))).trans (by simp)
  have hm_gt : (|K - A| + 1) / (-C) < (m : ℝ) := by
    linarith [Int.lt_floor_add_one ((|K - A| + 1) / (-C)),
      show (m : ℝ) = ((Int.natAbs (Int.floor ((|K - A| + 1) / (-C))) : ℤ) : ℝ) + 1 by simp [m]]
  have hpos := hquad m
  have hneg := hquad (-m)
  push_cast at hneg
  have hmul1 := mul_lt_mul_of_pos_left hm_gt (neg_pos.mpr hC)
  rw [mul_div_cancel₀ _ (ne_of_gt (neg_pos.mpr hC))] at hmul1
  linarith [mul_le_mul_of_nonneg_left (by nlinarith : (m : ℝ) ≤ (m : ℝ) ^ 2)
    (neg_nonneg.mpr hC.le), neg_le_abs (K - A)]

theorem lanKoecher_ratVec_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hint : ∀ v : Fin n → ℤ, 0 ≤ (Int.cast ∘ v) ⬝ᵥ (A *ᵥ (Int.cast ∘ v)))
    (q : Fin n → ℚ) : 0 ≤ (Rat.cast ∘ q) ⬝ᵥ (A *ᵥ (Rat.cast ∘ q)) := by
  let D : ℕ := ∏ i : Fin n, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  let v : Fin n → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hv_eq : (Int.cast ∘ v : Fin n → ℝ) = (D : ℝ) • (Rat.cast ∘ q) := funext fun i => by
    set ki : ℕ := D / (q i).den
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun k => (q k).den) (Finset.mem_univ i)
    have hD_cast : (D : ℝ) = ((q i).den : ℝ) * (ki : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
    change (((q i).num * (ki : ℤ) : ℤ) : ℝ) = (D : ℝ) * ((q i : ℚ) : ℝ)
    rw [Rat.cast_def, hD_cast]
    push_cast
    field_simp
  have hnonneg := hint v
  rw [hv_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hnonneg
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  nlinarith [mul_pos hDR hDR]

private lemma tendsto_floor_rat_approx (x : ℝ) :
    Tendsto (fun k : ℕ => (((Int.floor (((k : ℝ) + 1) * x) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ))
      Filter.atTop (𝓝 x) := by
  have h1 : Tendsto (fun k : ℕ => x - 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  have hcast (k : ℕ) : (((Int.floor (((k : ℝ) + 1) * x) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) =
      (Int.floor (((k : ℝ) + 1) * x) : ℝ) / ((k : ℝ) + 1) := by
    push_cast
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_) (fun k => ?_)
  · set m : ℝ := (k : ℝ) + 1
    have hm_pos : 0 < m := by positivity
    rw [hcast k, ← show (m * x - 1) / m = x - 1 / m by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (m * x)]) hm_pos.le
  · rw [hcast k, div_le_iff₀ (by positivity)]
    linarith [Int.floor_le (((k : ℝ) + 1) * x)]

/-- **Full General-Rank Lan-Koecher Automatic Holomorphy Theorem (`2 ≤ n`, level `N ≥ 1`)**. -/
theorem lanKoecher_posSemidef {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {Y₀ : Matrix (Fin n) (Fin n) ℝ} (hY₀ : Y₀ ∈ positiveDefiniteCone n) {c : FormalFourierJacobi n}
    (hinv : ∀ U : Matrix (Fin n) (Fin n) ℤ, U.det = 1 →
      (∀ i j : Fin n, (N : ℤ) ∣ (U - 1) i j) →
      ∀ S : Matrix (Fin n) (Fin n) ℤ, ‖c (Uᵀ * S * U)‖ = ‖c S‖)
    (hbdd : ∃ M : ℝ, ∀ S : Matrix (Fin n) (Fin n) ℤ, S.IsSymm →
      ‖c S‖ * Real.exp (-2 * Real.pi * matrixTracePairing (S.map Int.cast) Y₀) ≤ M)
    {T : Matrix (Fin n) (Fin n) ℤ} (hTsymm : T.IsSymm) (hcT : c T ≠ 0) :
    ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rcases hbdd with ⟨M, hM⟩
  set A : Matrix (Fin n) (Fin n) ℝ := T.map Int.cast
  have hint : ∀ v : Fin n → ℤ, 0 ≤ (Int.cast ∘ v) ⬝ᵥ (A *ᵥ (Int.cast ∘ v)) := fun v => by
    set vR : Fin n → ℝ := Int.cast ∘ v
    set wR : Fin n → ℝ := Int.cast ∘ orthogonalIntVec hn v
    set ER : Matrix (Fin n) (Fin n) ℝ := (nilpotentCuspMatrix hn v).map Int.cast
    let B₀ : ℝ := (N : ℝ) * matrixTracePairing (ERᵀ * A + A * ER) Y₀
    let C₀ : ℝ := (N : ℝ) ^ 2 * (vR ⬝ᵥ (A *ᵥ vR)) * (wR ⬝ᵥ (Y₀ *ᵥ wR))
    have hC₀ : 0 ≤ C₀ := exp_quadratic_cusp_bound_nonneg (A := matrixTracePairing A Y₀) (B := B₀)
      (C := C₀) (M := M) (norm_pos_iff.mpr hcT) fun m => by
        let Um := transvectionCusp hn N v m
        have hUm_symm : (Umᵀ * T * Um).IsSymm := by
          rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hTsymm.eq,
            Matrix.mul_assoc]
        have hstep := hM (Umᵀ * T * Um) hUm_symm
        rw [hinv Um (det_transvectionCusp hn N v m) (dvd_transvectionCusp_sub_one hn N v m) T,
          show (((Umᵀ * T * Um).map Int.cast : Matrix (Fin n) (Fin n) ℝ)) =
            (Um.map Int.cast)ᵀ * A * (Um.map Int.cast) from
              Matrix.ext fun _ _ => by simp [A, Matrix.mul_apply],
          matrixTracePairing_transvectionCusp hn N v m A Y₀] at hstep
        have hrew : matrixTracePairing A Y₀ + B₀ * (m : ℝ) + C₀ * (m : ℝ) ^ 2 =
            matrixTracePairing A Y₀ + ((N : ℝ) * (m : ℝ)) *
              matrixTracePairing (ERᵀ * A + A * ER) Y₀ + C₀ * (m : ℝ) ^ 2 := by
          unfold B₀
          ring
        rwa [hrew]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_ne : wR ≠ 0 := fun hw0 =>
      orthogonalIntVec_ne_zero hn v (funext fun i => Int.cast_eq_zero.mp (congr_fun hw0 i))
    have hwY_pos : 0 < wR ⬝ᵥ (Y₀ *ᵥ wR) := by simpa using hY₀.dotProduct_mulVec_pos hw_ne
    have hC₀_eq : C₀ = ((N : ℝ) ^ 2 * (wR ⬝ᵥ (Y₀ *ᵥ wR))) * (vR ⬝ᵥ (A *ᵥ vR)) := by
      unfold C₀
      ring
    exact nonneg_of_mul_nonneg_right (hC₀_eq ▸ hC₀) (mul_pos (by positivity) hwY_pos)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j => by simp [A, hTsymm.apply i j]))
    fun x => ?_
  change 0 ≤ x ⬝ᵥ (A *ᵥ x)
  let qSeq : ℕ → Fin n → ℚ := fun k i =>
    (Int.floor (((k : ℝ) + 1) * x i) : ℚ) / ((k : ℚ) + 1)
  have htend : Tendsto (fun k : ℕ => (Rat.cast ∘ qSeq k) ⬝ᵥ (A *ᵥ (Rat.cast ∘ qSeq k)))
      Filter.atTop (𝓝 (x ⬝ᵥ (A *ᵥ x))) := by
    simp_rw [show ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, v i * (A i j * v j)
      from fun _ => by simp [dotProduct, mulVec, Finset.mul_sum]]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_floor_rat_approx (x i)).mul (tendsto_const_nhds.mul (tendsto_floor_rat_approx (x j)))
  exact ge_of_tendsto' htend fun k => lanKoecher_ratVec_nonneg hint (qSeq k)

theorem lanKoecher_isSupportedOnDualMonoid {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {Y₀ : Matrix (Fin n) (Fin n) ℝ} (hY₀ : Y₀ ∈ positiveDefiniteCone n) {c : FormalFourierJacobi n}
    (hsymm : ∀ T : Matrix (Fin n) (Fin n) ℤ, c T ≠ 0 → T.IsSymm)
    (hinv : ∀ U : Matrix (Fin n) (Fin n) ℤ, U.det = 1 →
      (∀ i j : Fin n, (N : ℤ) ∣ (U - 1) i j) →
      ∀ S : Matrix (Fin n) (Fin n) ℤ, ‖c (Uᵀ * S * U)‖ = ‖c S‖)
    (hbdd : ∃ M : ℝ, ∀ S : Matrix (Fin n) (Fin n) ℤ, S.IsSymm →
      ‖c S‖ * Real.exp (-2 * Real.pi * matrixTracePairing (S.map Int.cast) Y₀) ≤ M) :
    IsSupportedOnDualMonoid (positiveDefiniteCone n) c := fun T hcT =>
  (mem_dualToroidalMonoid_positiveDefiniteCone_iff T).mpr
    (lanKoecher_posSemidef hn hN hY₀ hinv hbdd (hsymm T hcT) hcT)

/-! ### Complex Hermitian PEL Koecher Principle over Gaussian Integers (`n ≥ 2`) -/

/-- Unipotent congruence-level `N` Gaussian-integer transvection `I_n + (N m) v (star w)ᵀ`. -/
def transvectionHermitianCusp {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → GaussianInt) (m : ℤ) :
    Matrix (Fin n) (Fin n) GaussianInt :=
  1 + (((N : ℤ) * m : ℤ) : GaussianInt) • Matrix.vecMulVec v (star (orthogonalStarVec hn v))

theorem det_transvectionHermitianCusp {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (v : Fin n → GaussianInt)
    (m : ℤ) : (transvectionHermitianCusp hn N v m).det = 1 :=
  det_one_add_smul_vecMulVec_star hn (((N : ℤ) * m : ℤ) : GaussianInt) v

theorem dvd_transvectionHermitianCusp_sub_one {n : ℕ} (hn : 2 ≤ n) (N : ℕ)
    (v : Fin n → GaussianInt) (m : ℤ) (i j : Fin n) :
    (N : GaussianInt) ∣ (transvectionHermitianCusp hn N v m - 1) i j := by
  rw [transvectionHermitianCusp, add_sub_cancel_left]
  exact ⟨(m : GaussianInt) * Matrix.vecMulVec v (star (orthogonalStarVec hn v)) i j,
    by simp [mul_assoc]⟩

/-- **Complex Hermitian PEL Lan-Koecher Automatic Holomorphy (`2 ≤ n`, level `N ≥ 1`)**. -/
theorem hermitianLanKoecher_posSemidef {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {Y₀ : Matrix (Fin n) (Fin n) ℂ} (hY₀ : Y₀.PosDef) {c : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hinv : ∀ U : Matrix (Fin n) (Fin n) GaussianInt, U.det = 1 → (∀ i j, (N : GaussianInt) ∣
      (U - 1) i j) → ∀ S, ‖c ((U.map GaussianInt.toComplex)ᴴ * S * U.map GaussianInt.toComplex)‖ =
        ‖c S‖)
    (hbdd : ∃ M : ℝ, ∀ S : Matrix (Fin n) (Fin n) ℂ, S.IsHermitian →
      ‖c S‖ * Real.exp (-2 * Real.pi * (Matrix.trace (S * Y₀)).re) ≤ M)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (hcH : c H ≠ 0) : H.PosSemidef := by
  rcases hbdd with ⟨M, hM⟩
  have hgauss_nonneg : ∀ v : Fin n → GaussianInt,
      0 ≤ (star (fun i => (v i : ℂ)) ⬝ᵥ (H *ᵥ fun i => (v i : ℂ))).re := fun v => by
    let vC : Fin n → ℂ := fun i => (v i : ℂ)
    let wC : Fin n → ℂ := fun i => ((orthogonalStarVec hn v i : GaussianInt) : ℂ)
    let EC : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec vC (star wC)
    have hvH_im := Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm vC vC)
    have hwY_im := Complex.conj_eq_iff_im.mp (hY₀.1.star_dotProduct_mulVec_comm wC wC)
    let B₀ : ℝ := (N : ℝ) * (Matrix.trace ((ECᴴ * H + H * EC) * Y₀)).re
    let C₀ : ℝ := (N : ℝ) ^ 2 * (star vC ⬝ᵥ (H *ᵥ vC)).re * (star wC ⬝ᵥ (Y₀ *ᵥ wC)).re
    have hC₀ : 0 ≤ C₀ := exp_quadratic_cusp_bound_nonneg (A := (Matrix.trace (H * Y₀)).re)
      (B := B₀) (C := C₀) (M := M) (norm_pos_iff.mpr hcH) fun m => by
        let Um := transvectionHermitianCusp hn N v m
        let UC : Matrix (Fin n) (Fin n) ℂ := Um.map GaussianInt.toComplex
        have hUC_eq : UC = 1 + (((N : ℝ) * (m : ℝ) : ℝ) : ℂ) • EC := Matrix.ext fun i j => by
          simp only [UC, Um, transvectionHermitianCusp, Matrix.map_apply, map_add, Matrix.add_apply,
            EC, Matrix.vecMulVec_apply, vC, wC, Pi.star_apply, Matrix.smul_apply, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij
            simp [GaussianInt.toComplex_star]
          · simp [hij, GaussianInt.toComplex_star]
        have hstep := hM (UCᴴ * H * UC) (isHermitian_conjTranspose_mul_mul UC hH)
        rw [hinv Um (det_transvectionHermitianCusp hn N v m)
          (dvd_transvectionHermitianCusp_sub_one hn N v m) H] at hstep
        have htr := conjTranspose_one_add_vecMulVec_trace H Y₀ vC wC
          (s := (((N : ℝ) * (m : ℝ) : ℝ) : ℂ)) (Complex.conj_ofReal _)
        have htr_re : (Matrix.trace ((UCᴴ * H * UC) * Y₀)).re =
            (Matrix.trace (H * Y₀)).re + B₀ * (m : ℝ) + C₀ * (m : ℝ) ^ 2 := by
          rw [hUC_eq, htr, Complex.add_re, Complex.add_re, mul_assoc, Complex.re_ofReal_mul,
            ← Complex.ofReal_pow, mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, hvH_im, hwY_im]
          unfold B₀ C₀
          ring
        rwa [htr_re] at hstep
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hwC_ne : wC ≠ 0 := fun hw0 => orthogonalStarVec_ne_zero hn v <| funext fun i =>
      GaussianInt.toComplex_inj.mp (by simpa [wC] using congr_fun hw0 i)
    have hC₀_eq : C₀ = ((N : ℝ) ^ 2 * (star wC ⬝ᵥ (Y₀ *ᵥ wC)).re) * (star vC ⬝ᵥ (H *ᵥ vC)).re := by
      unfold C₀
      ring
    exact nonneg_of_mul_nonneg_right (hC₀_eq ▸ hC₀)
      (mul_pos (by positivity) (hY₀.re_dotProduct_pos hwC_ne))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm z z)).symm⟩
  let gSeq : ℕ → Fin n → GaussianInt := fun k i =>
    ⟨Int.floor (((k : ℝ) + 1) * (z i).re), Int.floor (((k : ℝ) + 1) * (z i).im)⟩
  let zSeq : ℕ → Fin n → ℂ := fun k i => (((k : ℂ) + 1)⁻¹) * (gSeq k i : ℂ)
  have hzSeq_nonneg : ∀ k : ℕ, 0 ≤ (star (zSeq k) ⬝ᵥ (H *ᵥ zSeq k)).re := fun k => by
    rw [show zSeq k = ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • fun i => (gSeq k i : ℂ) from
        funext fun _ => by simp [zSeq], mulVec_smul, star_smul, Complex.star_def,
      Complex.conj_ofReal, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (hgauss_nonneg (gSeq k))
  have hz_coord : ∀ i : Fin n, Tendsto (fun k : ℕ => zSeq k i) Filter.atTop (𝓝 (z i)) := fun i => by
    simp_rw [show ∀ k : ℕ, zSeq k i =
        ((((Int.floor (((k : ℝ) + 1) * (z i).re) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) : ℂ) + Complex.I *
          ((((Int.floor (((k : ℝ) + 1) * (z i).im) : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) : ℂ) from
      fun k => by
        simp only [zSeq, gSeq, GaussianInt.toComplex_def']
        push_cast
        ring]
    simpa [mul_comm Complex.I, Complex.re_add_im] using
      ((Complex.continuous_ofReal.tendsto _).comp (tendsto_floor_rat_approx (z i).re)).add
        ((tendsto_const_nhds (x := Complex.I)).mul
          ((Complex.continuous_ofReal.tendsto _).comp (tendsto_floor_rat_approx (z i).im)))
  have htend : Tendsto (fun k : ℕ => (star (zSeq k) ⬝ᵥ (H *ᵥ zSeq k)).re) Filter.atTop
      (𝓝 (star z ⬝ᵥ (H *ᵥ z)).re) := by
    refine (Complex.continuous_re.tendsto _).comp ?_
    simp_rw [show ∀ u : Fin n → ℂ, star u ⬝ᵥ (H *ᵥ u) =
      ∑ i : Fin n, ∑ j : Fin n, star (u i) * (H i j * u j) from
        fun _ => by simp [dotProduct, mulVec, Finset.mul_sum]]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((continuous_star.tendsto _).comp (hz_coord i)).mul (tendsto_const_nhds.mul (hz_coord j))
  exact ge_of_tendsto' htend hzSeq_nonneg

/-- **Automatic Cusp Extension Along Raynaud Degeneration Rays (`2 ≤ n`)**. -/
theorem tendsto_evalFourierJacobi_raynaudTubePoint {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {Y₀ : Matrix (Fin n) (Fin n) ℝ} (hY₀ : Y₀ ∈ positiveDefiniteCone n)
    {P : RaynaudPeriodPairing n} (hP : IsFaltingsChaiPositive P) (X : Matrix (Fin n) (Fin n) ℝ)
    {c : FormalFourierJacobi n} (hsymm : ∀ T : Matrix (Fin n) (Fin n) ℤ, c T ≠ 0 → T.IsSymm)
    (hinv : ∀ U : Matrix (Fin n) (Fin n) ℤ, U.det = 1 → (∀ i j, (N : ℤ) ∣ (U - 1) i j) →
      ∀ S : Matrix (Fin n) (Fin n) ℤ, ‖c (Uᵀ * S * U)‖ = ‖c S‖)
    (hbdd : ∃ M : ℝ, ∀ S : Matrix (Fin n) (Fin n) ℤ, S.IsSymm →
      ‖c S‖ * Real.exp (-2 * Real.pi * matrixTracePairing (S.map Int.cast) Y₀) ≤ M) :
    Tendsto (fun t : ℝ => evalFourierJacobi c (raynaudTubePoint P X t)) Filter.atTop (𝓝 (c 0)) := by
  classical
  have hsupp := lanKoecher_isSupportedOnDualMonoid hn hN hY₀ hsymm hinv hbdd
  rcases hbdd with ⟨M, hM⟩
  let M₀ : ℝ := max M 0
  obtain ⟨c₀, hc₀, hP_lb⟩ := posSemidef_matrixTracePairing_lower_bound (by omega : 0 < n) hP.1
  let C₀ : ℝ := ∑ i : Fin n, ∑ j : Fin n, |Y₀ j i|
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hY₀_ub : ∀ T : Matrix (Fin n) (Fin n) ℤ,
      ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef → matrixTracePairing (T.map Int.cast)
        Y₀ ≤ C₀ * ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).trace := fun T hTpsd => by
    rw [show ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).trace = (T.trace : ℝ) by
      simp [Matrix.trace]]
    calc matrixTracePairing (T.map Int.cast) Y₀
      _ = ∑ i : Fin n, ∑ j : Fin n, (T i j : ℝ) * Y₀ j i := by
          simp [matrixTracePairing_def, Matrix.trace, Matrix.mul_apply]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (T.trace : ℝ) * |Y₀ j i| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (le_abs_self _).trans <| by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast posSemidef_int_entry_abs_le_trace hTpsd i j) (abs_nonneg _)
      _ = C₀ * (T.trace : ℝ) := by
          unfold C₀
          simp_rw [← Finset.mul_sum]
          ring
  let bound : Matrix (Fin n) (Fin n) ℤ → ℝ := fun T =>
    if ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef then
      M₀ * Real.exp (-2 * Real.pi * ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).trace) else 0
  have hbound_sum : Summable bound := ((summable_posSemidef_exp_neg_trace (by omega : 0 < n)
      (by positivity : 0 < 2 * Real.pi)).mul_left M₀).congr fun T => by
    dsimp only [bound]
    rw [Set.indicator_apply]
    by_cases hpsd : ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
    · have hmem : T ∈ {T : Matrix (Fin n) (Fin n) ℤ |
          ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef} := hpsd
      simp only [hmem, hpsd, ↓reduceIte]
      exact congr_arg _ (congr_arg _ (by ring))
    · have hnmem : T ∉ {T : Matrix (Fin n) (Fin n) ℤ |
          ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).PosSemidef} := hpsd
      simp only [hnmem, hpsd, ↓reduceIte, mul_zero]
  rw [← tsum_ite_eq (0 : Matrix (Fin n) (Fin n) ℤ) (fun _ => c 0)]
  unfold evalFourierJacobi
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun T => ?_) ?_
  · by_cases hT0 : T = 0
    · subst hT0
      simp [fourierJacobiChar_zero]
    · simp only [hT0, ↓reduceIte]
      by_cases hcT : c T = 0
      · simp [hcT]
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        set rP : ℝ := matrixTracePairing (T.map Int.cast) (realPeriodMatrix P)
        have hTpsd := (mem_dualToroidalMonoid_positiveDefiniteCone_iff T).mp (hsupp T hcT)
        have hTR_ne : ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)) ≠ 0 := fun h0 =>
          hT0 (Matrix.ext fun i j => by simpa using congr_fun (congr_fun h0 i) j)
        have hrate_pos : 0 < 2 * Real.pi * rP :=
          mul_pos (by positivity) (posSemidef_matrixTracePairing_pos hTpsd hTR_ne hP.1)
        rw [show (fun t : ℝ => ‖c T * fourierJacobiChar T (raynaudTubePoint P X t)‖) =
            fun t => ‖c T‖ * Real.exp (-(2 * Real.pi * rP) * t) from funext fun t => by
          rw [norm_mul, norm_fourierJacobiChar, imagPartMatrix_raynaudTubePoint]
          exact congr_arg _ (congr_arg _ (by
            simp only [rP, raynaudDegenerationRay_def, matrixTracePairing_def, mul_smul_comm,
              Matrix.trace_smul, smul_eq_mul]
            ring))]
        have hlin_bot : Tendsto (fun t : ℝ => -(2 * Real.pi * rP) * t) Filter.atTop Filter.atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop hrate_pos Filter.tendsto_id)).congr fun _ => by
              dsimp only [Function.comp_apply, id_eq]
              ring
        simpa using (Real.tendsto_exp_atBot.comp hlin_bot).const_mul ‖c T‖
  · filter_upwards [Filter.eventually_ge_atTop ((C₀ + 1) / c₀)] with t ht T
    by_cases hcT : c T = 0
    · simp only [hcT, zero_mul, norm_zero, bound]
      split_ifs
      · positivity
      · exact le_rfl
    · have hTpsd := (mem_dualToroidalMonoid_positiveDefiniteCone_iff T).mp (hsupp T hcT)
      simp only [bound, hTpsd, ↓reduceIte, norm_mul, norm_fourierJacobiChar,
        imagPartMatrix_raynaudTubePoint]
      set rY : ℝ := matrixTracePairing (T.map Int.cast) Y₀
      set rP : ℝ := matrixTracePairing (T.map Int.cast) (realPeriodMatrix P)
      rw [show matrixTracePairing (T.map Int.cast) (raynaudDegenerationRay P t) = t * rP by
          simp [rP, raynaudDegenerationRay_def, matrixTracePairing_def],
        show -2 * Real.pi * (t * rP) = (-2 * Real.pi * rY) + 2 * Real.pi * (rY - t * rP) by ring,
        Real.exp_add, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right ((hM T (hsymm T hcT)).trans (le_max_left M 0))
        (Real.exp_nonneg _)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (le_max_right M 0))
      set trT : ℝ := ((T.map Int.cast : Matrix (Fin n) (Fin n) ℝ)).trace
      have hPlb := mul_le_mul_of_nonneg_left (hP_lb (T.map Int.cast) hTpsd)
        (le_trans (by positivity) ht)
      have htrP : (C₀ + 1) * trT ≤ t * rP :=
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hc₀).mp ht) hTpsd.trace_nonneg).trans
          (by rwa [mul_assoc])
      nlinarith [hY₀_ub T hTpsd, Real.pi_pos]

/-! ### Part 4: Rank-One (`n = 1`) Sharpness Counterexample to Koecher's Principle -/

/-- Closed rank-1 Faltings-Chai positive Raynaud period pairing. -/
def unitRankOnePairing : RaynaudPeriodPairing 1 := ⟨1, 1⟩

/-- Explicit polar rank-1 Fourier-Jacobi series `q⁻¹` violating Koecher's conclusion at `n = 1`. -/
def rankOnePolarSeries : FormalFourierJacobi 1 := fun T => if T = -1 then 1 else 0

theorem finOne_sl_eq_one (U : Matrix (Fin 1) (Fin 1) ℤ) (hdet : U.det = 1) : U = 1 := by
  rw [Matrix.det_fin_one] at hdet
  exact Matrix.ext fun i j =>
    Fin.cases (Fin.cases hdet (fun k => Fin.elim0 k) j) (fun k => Fin.elim0 k) i

theorem rankOnePolarSeries_sl_invariant (U : Matrix (Fin 1) (Fin 1) ℤ) (hdet : U.det = 1)
    (T : Matrix (Fin 1) (Fin 1) ℤ) : rankOnePolarSeries (Uᵀ * T * U) = rankOnePolarSeries T := by
  rw [finOne_sl_eq_one U hdet, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem rankOnePolarSeries_cusp_bounded (T : Matrix (Fin 1) (Fin 1) ℤ) :
    ‖rankOnePolarSeries T‖ * Real.exp (-2 * Real.pi * matrixTracePairing (T.map Int.cast) 1) ≤
      Real.exp (2 * Real.pi) := by
  unfold rankOnePolarSeries
  by_cases hT : T = -1
  · subst hT
    simp [show matrixTracePairing (((-1 : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :
      Matrix (Fin 1) (Fin 1) ℝ)) 1 = -1 by simp [matrixTracePairing_def, Matrix.trace]]
  · simp only [hT, ↓reduceIte, norm_zero, zero_mul]
    exact Real.exp_nonneg _

theorem not_posSemidef_neg_one_finOne :
    ¬ (((-1 : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
  fun hpsd => by
    have hdiag : (0 : ℝ) ≤ (((-1 : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :
        Matrix (Fin 1) (Fin 1) ℝ)) 0 0 := hpsd.diag_nonneg
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply_eq, Int.cast_neg,
      Int.cast_one] at hdiag
    linarith

theorem not_isSupportedOnDualMonoid_rankOnePolarSeries :
    ¬ IsSupportedOnDualMonoid (positiveDefiniteCone 1) rankOnePolarSeries := fun hsupp =>
  not_posSemidef_neg_one_finOne ((mem_dualToroidalMonoid_positiveDefiniteCone_iff (-1)).mp
    (hsupp (-1) (by simp [rankOnePolarSeries])))

theorem norm_evalFourierJacobi_rankOnePolarSeries (t : ℝ) :
    ‖evalFourierJacobi rankOnePolarSeries (raynaudTubePoint unitRankOnePairing 0 t)‖ =
      Real.exp (2 * Real.pi * t) := by
  unfold evalFourierJacobi rankOnePolarSeries
  rw [show (fun T : Matrix (Fin 1) (Fin 1) ℤ => (if T = -1 then (1 : ℂ) else 0) *
      fourierJacobiChar T (raynaudTubePoint unitRankOnePairing 0 t)) =
    fun T => if T = -1 then fourierJacobiChar (-1) (raynaudTubePoint unitRankOnePairing 0 t) else 0
      from funext fun T => by
        by_cases hT : T = -1
        · simp [hT]
        · simp [hT],
    tsum_ite_eq, norm_fourierJacobiChar, imagPartMatrix_raynaudTubePoint]
  congr 1
  rw [show matrixTracePairing (((-1 : Matrix (Fin 1) (Fin 1) ℤ).map Int.cast :
      Matrix (Fin 1) (Fin 1) ℝ)) (raynaudDegenerationRay unitRankOnePairing t) = -t by
    simp [matrixTracePairing_def, raynaudDegenerationRay_def, realPeriodMatrix_def,
      symmetricPeriodMatrix_def, unitRankOnePairing, Matrix.trace]]
  ring

theorem tendsto_atTop_rankOnePolarSeries_raynaudRay :
    Tendsto (fun t : ℝ =>
      ‖evalFourierJacobi rankOnePolarSeries (raynaudTubePoint unitRankOnePairing 0 t)‖)
      Filter.atTop Filter.atTop := by
  simp_rw [norm_evalFourierJacobi_rankOnePolarSeries]
  exact Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) Filter.tendsto_id)

end ShimuraVarieties
