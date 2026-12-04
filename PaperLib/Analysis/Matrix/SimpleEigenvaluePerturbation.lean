module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Analytic Perturbation of Simple Matrix Eigenvalues and Complex Hellmann–Feynman Formulas

This module develops the algebraic and complex-analytic perturbation theory of an algebraically
simple eigenvalue `μ₀ : ℂ` of a square complex matrix `A : Matrix n n ℂ` (`A.charpoly` having root
multiplicity `1` at `μ₀`), following the classical perturbation theory of Kato (1995), Baumgärtel
(1984), and Stewart and Sun (1990).

When `A.IsSimpleComplexEigenvalue μ₀` and `A *ᵥ v₀ = μ₀ • v₀` with `v₀ ≠ 0`, there exists a left
eigenvector `u₀ : n → ℂ` (`Aᴴ *ᵥ u₀ = star μ₀ • u₀`) biorthogonal to `v₀` (`star u₀ ⬝ᵥ v₀ = 1`).
Decomposing `n → ℂ` along `ℂ ∙ v₀` and the `A`-invariant hyperplane `W = ker (star u₀ ⬝ᵥ ·)` turns
`(A - μ₀ • 1)|_W` into a linear automorphism and solves the nonlinear eigenvalue problem for
`A + δ • E` via the complex Banach-space implicit function theorem (`ContDiffAt.implicitFunction`)
together with Goursat's theorem (`Complex.analyticOnNhd_iff_differentiableOn`), yielding unique
holomorphic eigenvalue and eigenvector branches `lam : ℂ → ℂ` and `vec : ℂ → n → ℂ` on an open
disc `Metric.ball 0 ε₀` together with the first-order complex Hellmann–Feynman derivative
`HasDerivAt lam (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0`. We then specialize to Hermitian unperturbed matrices
with arbitrary (not necessarily Hermitian) and rank-one perturbations, and give concrete `Fin 2`
witnesses including the multiplicity-two Jordan block counterexample to differentiability at `0`.

## Main declarations

* `Matrix.IsSimpleComplexEigenvalue`, `Matrix.isSimpleComplexEigenvalue_def`,
  `Matrix.isSimpleComplexEigenvalue_iff`,
  `Matrix.IsSimpleComplexEigenvalue.isRoot_charpoly`,
  `Matrix.IsSimpleComplexEigenvalue.eval_charpoly_eq_zero`,
  `Matrix.IsSimpleComplexEigenvalue.mem_spectrum`,
  `Matrix.isSimpleComplexEigenvalue_iff_eval_and_derivative`,
  `Matrix.IsSimpleComplexEigenvalue.exists_mulVec_eq_smul`: simple eigenvalue predicate,
  derivative characterization, and right eigenvector existence.
* `Matrix.IsHermitian.rootMultiplicity_charpoly_ofReal`,
  `Matrix.IsHermitian.isSimpleComplexEigenvalue_ofReal_iff`,
  `Matrix.IsHermitian.isSimpleComplexEigenvalue_ofReal_iff_existsUnique`,
  `Matrix.IsHermitian.isSimpleComplexEigenvalue_of_injective_eigenvalues`,
  `Matrix.IsHermitian.isSimpleComplexEigenvalue_map_ofReal_iff`,
  `Matrix.IsHermitian.isSimpleComplexEigenvalue_map_ofReal_iff_existsUnique`,
  `Matrix.IsHermitian.isSimpleComplexEigenvalue_map_ofReal_of_injective_eigenvalues`: Hermitian
  and real symmetric bridges from `IsHermitian.eigenvalues` multiplicity `1` to
  `IsSimpleComplexEigenvalue`.
* `Matrix.IsSimpleComplexEigenvalue.exists_conjTranspose_mulVec_and_dotProduct_eq_one`,
  `Matrix.IsHermitian.conjTranspose_mulVec_eq_star_smul`: left/right eigenvector biorthogonality.
* `Matrix.exists_analyticOnNhd_simpleEigenvalue`: holomorphic simple eigenvalue and eigenvector
  branches on `Metric.ball 0 ε₀`, spectral isolation in `Metric.ball μ₀ r₀`, and complex
  Hellmann–Feynman derivative under standard Lean axioms.
* `Matrix.hasDerivAt_simpleEigenvalue_of_differentiableAt`,
  `Matrix.deriv_simpleEigenvalue_of_differentiableAt`,
  `Matrix.IsHermitian.exists_analyticOnNhd_simpleEigenvalue`,
  `Matrix.star_dotProduct_vecMulVec_mulVec`,
  `Matrix.IsHermitian.exists_analyticOnNhd_simpleEigenvalue_vecMulVec`: standalone complex
  Hellmann–Feynman theorem and Hermitian / rank-one specializations.
* `Matrix.simpleEigenvalue_nonHermitian_rankOne_witness_fin_two`,
  `Matrix.jordanBlock_not_differentiableAt_eigenvalue_fin_two`: concrete `Fin 2` non-vacuity and
  Jordan multiplicity-two sharpness witnesses.
-/

public section

open Filter Polynomial Topology

namespace Matrix

/-! ### 1. Simple Eigenvalue Predicate, Derivative Criterion, and Hermitian Bridge -/

section SimpleEigenvalueAPI

variable {n : Type*} [Fintype n]

private lemma count_map_ofReal_univ (d : n → ℝ) (μ : ℝ) :
    Multiset.count (μ : ℂ) (Multiset.map (fun j : n ↦ (d j : ℂ)) Finset.univ.val) =
      Nat.card {j : n | d j = μ} := by
  classical
  rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Nat.card_eq_fintype_card,
    Fintype.card_ofFinset]
  congr 2
  ext j
  simp [Complex.ofReal_inj, eq_comm]

variable [DecidableEq n]

/-- `μ₀` is an algebraically simple eigenvalue of a complex matrix `A` if `μ₀` has root
multiplicity `1` in the characteristic polynomial `A.charpoly`. -/
def IsSimpleComplexEigenvalue (A : Matrix n n ℂ) (μ₀ : ℂ) : Prop :=
  A.charpoly.rootMultiplicity μ₀ = 1

/-- Definitional expansion of `Matrix.IsSimpleComplexEigenvalue`. -/
theorem isSimpleComplexEigenvalue_def (A : Matrix n n ℂ) (μ₀ : ℂ) :
    A.IsSimpleComplexEigenvalue μ₀ = (A.charpoly.rootMultiplicity μ₀ = 1) := by
  rfl

@[simp, grind =]
theorem isSimpleComplexEigenvalue_iff {A : Matrix n n ℂ} {μ₀ : ℂ} :
    A.IsSimpleComplexEigenvalue μ₀ ↔ A.charpoly.rootMultiplicity μ₀ = 1 := by
  rfl

private lemma mem_spectrum_iff_eval_charpoly_eq_zero {A : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ A ↔ A.charpoly.eval μ = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    Matrix.eval_charpoly]
  rfl

/-- An algebraically simple eigenvalue `μ₀` is a root of `A.charpoly`. -/
theorem IsSimpleComplexEigenvalue.isRoot_charpoly {A : Matrix n n ℂ} {μ₀ : ℂ}
    (h : A.IsSimpleComplexEigenvalue μ₀) : A.charpoly.IsRoot μ₀ :=
  (Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).mp
    (by rw [isSimpleComplexEigenvalue_iff.mp h]; exact Nat.zero_lt_one)

/-- An algebraically simple eigenvalue `μ₀` annihilates `A.charpoly`. -/
theorem IsSimpleComplexEigenvalue.eval_charpoly_eq_zero {A : Matrix n n ℂ} {μ₀ : ℂ}
    (h : A.IsSimpleComplexEigenvalue μ₀) : A.charpoly.eval μ₀ = 0 :=
  h.isRoot_charpoly

/-- An algebraically simple eigenvalue `μ₀` belongs to `spectrum ℂ A`. -/
theorem IsSimpleComplexEigenvalue.mem_spectrum {A : Matrix n n ℂ} {μ₀ : ℂ}
    (h : A.IsSimpleComplexEigenvalue μ₀) : μ₀ ∈ spectrum ℂ A :=
  mem_spectrum_iff_eval_charpoly_eq_zero.mpr h.eval_charpoly_eq_zero

/-- Derivative criterion: `A.IsSimpleComplexEigenvalue μ₀` holds if and only if
`A.charpoly.eval μ₀ = 0` and `A.charpoly.derivative.eval μ₀ ≠ 0`. -/
theorem isSimpleComplexEigenvalue_iff_eval_and_derivative {A : Matrix n n ℂ} {μ₀ : ℂ} :
    A.IsSimpleComplexEigenvalue μ₀ ↔
      A.charpoly.eval μ₀ = 0 ∧ A.charpoly.derivative.eval μ₀ ≠ 0 := by
  rw [isSimpleComplexEigenvalue_iff]
  set p := A.charpoly
  have hp : p ≠ 0 := A.charpoly_monic.ne_zero
  obtain ⟨q, hpq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp μ₀
  have hq0 : q.eval μ₀ ≠ 0 := by rwa [Polynomial.dvd_iff_isRoot] at hndvd
  set k := p.rootMultiplicity μ₀
  match k with
  | 0 =>
    have hp0 : p.eval μ₀ ≠ 0 := by simpa [hpq] using hq0
    exact ⟨fun h ↦ absurd h Nat.zero_ne_one, fun h ↦ absurd h.1 hp0⟩
  | 1 =>
    have heval : p.eval μ₀ = 0 := by simp [hpq]
    have hderiv : p.derivative.eval μ₀ ≠ 0 := by
      rw [hpq, pow_one, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C]
      simpa using hq0
    exact ⟨fun _ ↦ ⟨heval, hderiv⟩, fun _ ↦ rfl⟩
  | m + 2 =>
    have hderiv0 : p.derivative.eval μ₀ = 0 := by
      have hpq' : p = (X - C μ₀) ^ 2 * ((X - C μ₀) ^ m * q) := by
        rw [hpq, pow_add, mul_comm ((X - C μ₀) ^ m), mul_assoc]
      rw [hpq', Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C]
      simp [sq]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd hderiv0 h.2⟩

/-- Every algebraically simple eigenvalue admits a nonzero right eigenvector. -/
theorem IsSimpleComplexEigenvalue.exists_mulVec_eq_smul {A : Matrix n n ℂ} {μ₀ : ℂ}
    (h : A.IsSimpleComplexEigenvalue μ₀) : ∃ v₀ : n → ℂ, v₀ ≠ 0 ∧ A *ᵥ v₀ = μ₀ • v₀ := by
  have hdet : (Matrix.scalar n μ₀ - A).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact h.eval_charpoly_eq_zero
  obtain ⟨v₀, hv₀, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v₀, hv₀, ?_⟩
  have hsub : μ₀ • v₀ - A *ᵥ v₀ = 0 := by
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, diagonal_mulVec_single] using hker
  exact (sub_eq_zero.mp hsub).symm

/-- For a complex Hermitian matrix `A`, the algebraic multiplicity of `(μ : ℂ)` in `A.charpoly`
equals the number of indices `j : n` with `hA.eigenvalues j = μ`. -/
theorem IsHermitian.rootMultiplicity_charpoly_ofReal {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (μ : ℝ) :
    A.charpoly.rootMultiplicity (μ : ℂ) = Nat.card {j : n | hA.eigenvalues j = μ} := by
  rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues]
  exact count_map_ofReal_univ hA.eigenvalues μ

/-- A real number `μ` gives a simple eigenvalue `(μ : ℂ)` of a complex Hermitian matrix `A` if and
only if `|{j : n | hA.eigenvalues j = μ}| = 1`. -/
theorem IsHermitian.isSimpleComplexEigenvalue_ofReal_iff {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (μ : ℝ) :
    A.IsSimpleComplexEigenvalue (μ : ℂ) ↔ Nat.card {j : n | hA.eigenvalues j = μ} = 1 := by
  rw [isSimpleComplexEigenvalue_iff, hA.rootMultiplicity_charpoly_ofReal]

/-- A real number `μ` gives a simple eigenvalue `(μ : ℂ)` of a complex Hermitian matrix `A` if and
only if there is a unique index `j : n` with `hA.eigenvalues j = μ`. -/
theorem IsHermitian.isSimpleComplexEigenvalue_ofReal_iff_existsUnique {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (μ : ℝ) :
    A.IsSimpleComplexEigenvalue (μ : ℂ) ↔ ∃! j : n, hA.eigenvalues j = μ := by
  rw [hA.isSimpleComplexEigenvalue_ofReal_iff, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨⟨j, hj⟩, huniq⟩ ↦ ⟨j, hj, fun k hk ↦ congrArg Subtype.val (huniq ⟨k, hk⟩)⟩,
    fun ⟨j, hj, huniq⟩ ↦ ⟨⟨j, hj⟩, fun ⟨k, hk⟩ ↦ Subtype.ext (huniq k hk)⟩⟩

/-- When `hA.eigenvalues` is injective, every `hA.eigenvalues j` is a simple eigenvalue of `A`. -/
theorem IsHermitian.isSimpleComplexEigenvalue_of_injective_eigenvalues {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hinj : Function.Injective hA.eigenvalues) (j : n) :
    A.IsSimpleComplexEigenvalue (hA.eigenvalues j : ℂ) :=
  (hA.isSimpleComplexEigenvalue_ofReal_iff_existsUnique _).mpr ⟨j, rfl, fun _ hk ↦ hinj hk⟩

/-- For a real symmetric (`IsHermitian`) matrix `A`, `(μ : ℂ)` is a simple eigenvalue of
`A.map Complex.ofRealHom` if and only if `|{j : n | hA.eigenvalues j = μ}| = 1`. -/
theorem IsHermitian.isSimpleComplexEigenvalue_map_ofReal_iff {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (μ : ℝ) :
    (A.map Complex.ofRealHom).IsSimpleComplexEigenvalue (μ : ℂ) ↔
      Nat.card {j : n | hA.eigenvalues j = μ} = 1 := by
  have hchar : (A.map Complex.ofRealHom).charpoly =
      ∏ i : n, (X - C (hA.eigenvalues i : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq]
    simp [Polynomial.map_prod]
  rw [isSimpleComplexEigenvalue_iff, hchar, ← Polynomial.count_roots, Polynomial.roots_prod]
  · have hroots : (Finset.univ.val.bind fun i : n ↦ (X - C (hA.eigenvalues i : ℂ)).roots) =
        Multiset.map (fun i : n ↦ (hA.eigenvalues i : ℂ)) Finset.univ.val := by
      simp
    rw [hroots, count_map_ofReal_univ]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Unique-index form of `IsHermitian.isSimpleComplexEigenvalue_map_ofReal_iff`. -/
theorem IsHermitian.isSimpleComplexEigenvalue_map_ofReal_iff_existsUnique {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (μ : ℝ) :
    (A.map Complex.ofRealHom).IsSimpleComplexEigenvalue (μ : ℂ) ↔
      ∃! j : n, hA.eigenvalues j = μ := by
  rw [hA.isSimpleComplexEigenvalue_map_ofReal_iff, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨⟨j, hj⟩, huniq⟩ ↦ ⟨j, hj, fun k hk ↦ congrArg Subtype.val (huniq ⟨k, hk⟩)⟩,
    fun ⟨j, hj, huniq⟩ ↦ ⟨⟨j, hj⟩, fun ⟨k, hk⟩ ↦ Subtype.ext (huniq k hk)⟩⟩

/-- When `hA.eigenvalues` is injective on a real symmetric matrix `A`, every `hA.eigenvalues j`
gives a simple eigenvalue of `A.map Complex.ofRealHom`. -/
theorem IsHermitian.isSimpleComplexEigenvalue_map_ofReal_of_injective_eigenvalues
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hinj : Function.Injective hA.eigenvalues)
    (j : n) :
    (A.map Complex.ofRealHom).IsSimpleComplexEigenvalue (hA.eigenvalues j : ℂ) :=
  (hA.isSimpleComplexEigenvalue_map_ofReal_iff_existsUnique _).mpr ⟨j, rfl, fun _ hk ↦ hinj hk⟩

end SimpleEigenvalueAPI

/-! ### 2. Left/Right Eigenvector Biorthogonality and Hyperplane Block Reduction -/

section Biorthogonality

variable {n : Type*} [Fintype n]

private lemma star_dotProduct_mulVec_eq {M : Matrix n n ℂ} {u x : n → ℂ} :
    star u ⬝ᵥ (M *ᵥ x) = star (Mᴴ *ᵥ u) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

private lemma star_dotProduct_self_ne_zero {v : n → ℂ} (hv : v ≠ 0) :
    star v ⬝ᵥ v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  intro h0
  have hre : (star v ⬝ᵥ v).re = ∑ j : n, Complex.normSq (v j) := by
    simp [dotProduct, Complex.re_sum, Complex.normSq_apply]
  have hpos : 0 < ∑ j : n, Complex.normSq (v j) :=
    Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (v j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  rw [h0, Complex.zero_re] at hre
  linarith

/-- For a Hermitian matrix `A`, any nonzero right eigenvector `v₀` for `μ₀` is simultaneously a
left eigenvector for `star μ₀` (`Aᴴ *ᵥ v₀ = star μ₀ • v₀`, since `μ₀` is real). -/
theorem IsHermitian.conjTranspose_mulVec_eq_star_smul {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {μ₀ : ℂ} {v₀ : n → ℂ} (hAv₀ : A *ᵥ v₀ = μ₀ • v₀) (hv₀ : v₀ ≠ 0) :
    Aᴴ *ᵥ v₀ = star μ₀ • v₀ := by
  have hvnorm : star v₀ ⬝ᵥ v₀ ≠ 0 := star_dotProduct_self_ne_zero hv₀
  have h1 : star v₀ ⬝ᵥ (A *ᵥ v₀) = μ₀ * (star v₀ ⬝ᵥ v₀) := by
    rw [hAv₀, dotProduct_smul, smul_eq_mul]
  have h2 : star v₀ ⬝ᵥ (A *ᵥ v₀) = star μ₀ * (star v₀ ⬝ᵥ v₀) := by
    rw [star_dotProduct_mulVec_eq, hA.eq, hAv₀, star_smul, smul_dotProduct, smul_eq_mul]
  have hμ : star μ₀ = μ₀ := mul_right_cancel₀ hvnorm (h2.symm.trans h1)
  rw [hA.eq, hμ, hAv₀]

section DecidableBiorthogonality

variable [DecidableEq n]

private lemma charpoly_restrict_dvd {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (f : M →ₗ[ℂ] M) (U : Submodule ℂ M) (hU : ∀ x ∈ U, f x ∈ U) :
    (f.restrict hU).charpoly ∣ f.charpoly := by
  classical
  obtain ⟨V, hUV⟩ := U.exists_isCompl
  let e := U.prodEquivOfIsCompl V hUV
  have he_apply : ∀ p : U × V, e p = p.1.1 + p.2.1 := fun _ ↦ rfl
  let b₁ := Module.Free.chooseBasis ℂ U
  let b₂ := Module.Free.chooseBasis ℂ V
  let F := e.symm.conj f
  let Amat := LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) F
  have hchar : f.charpoly = Amat.charpoly := by
    dsimp [Amat]
    rw [LinearMap.charpoly_toMatrix, e.symm.charpoly_conj]
  let A₁₁ : Matrix _ _ ℂ := fun i j ↦ Amat (Sum.inl i) (Sum.inl j)
  let A₁₂ : Matrix _ _ ℂ := fun i j ↦ Amat (Sum.inl i) (Sum.inr j)
  let A₂₂ : Matrix _ _ ℂ := fun i j ↦ Amat (Sum.inr i) (Sum.inr j)
  have hFinl : ∀ u : U, F (u, 0) = (f.restrict hU u, 0) := fun u ↦ by
    apply e.injective
    change e (e.symm (f (e (u, 0)))) = e (f.restrict hU u, 0)
    rw [e.apply_symm_apply, he_apply, he_apply]
    simp
  have hblocks : Amat = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp [Amat, LinearMap.toMatrix_apply, Function.comp_apply, hFinl]
    · rfl
  have hA₁₁ : A₁₁ = LinearMap.toMatrix b₁ b₁ (f.restrict hU) := by
    ext i j
    simp [A₁₁, Amat, LinearMap.toMatrix_apply, Function.comp_apply, hFinl]
  rw [hchar, hblocks, Matrix.charpoly_fromBlocks_zero₂₁, hA₁₁, LinearMap.charpoly_toMatrix]
  exact dvd_mul_right _ _

private lemma rootMultiplicity_sub_scalar_zero (A : Matrix n n ℂ) (μ₀ : ℂ) :
    (A - μ₀ • (1 : Matrix n n ℂ)).charpoly.rootMultiplicity 0 =
      A.charpoly.rootMultiplicity μ₀ := by
  have hscalar : A - μ₀ • (1 : Matrix n n ℂ) = A - Matrix.scalar n μ₀ := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hscalar, Matrix.charpoly_sub_scalar]
  obtain ⟨q, hpq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    A.charpoly A.charpoly_monic.ne_zero μ₀
  have hq0 : (q.comp (X + C μ₀)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rwa [Polynomial.dvd_iff_isRoot] at hndvd
  have hcomp : A.charpoly.comp (X + C μ₀) =
      X ^ (A.charpoly.rootMultiplicity μ₀) * q.comp (X + C μ₀) := by
    conv_lhs => rw [hpq]
    simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
  have hq_ne : q.comp (X + C μ₀) ≠ 0 := fun h ↦ hq0 (by simp [h])
  rw [hcomp, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    hq_ne), Polynomial.rootMultiplicity_eq_zero hq0, add_zero]
  simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) (A.charpoly.rootMultiplicity μ₀)

/-- **Left/right eigenvector biorthogonality for a simple eigenvalue**: if `μ₀` is a simple
eigenvalue of `A` and `v₀ ≠ 0` satisfies `A *ᵥ v₀ = μ₀ • v₀`, then there exists a left eigenvector
`u₀ : n → ℂ` satisfying `Aᴴ *ᵥ u₀ = star μ₀ • u₀` and `star u₀ ⬝ᵥ v₀ = 1`. -/
theorem IsSimpleComplexEigenvalue.exists_conjTranspose_mulVec_and_dotProduct_eq_one
    {A : Matrix n n ℂ} {μ₀ : ℂ} (hμ₀ : A.IsSimpleComplexEigenvalue μ₀) {v₀ : n → ℂ}
    (hAv₀ : A *ᵥ v₀ = μ₀ • v₀) (hv₀ : v₀ ≠ 0) :
    ∃ u₀ : n → ℂ, Aᴴ *ᵥ u₀ = star μ₀ • u₀ ∧ star u₀ ⬝ᵥ v₀ = 1 := by
  let B : Matrix n n ℂ := A - μ₀ • 1
  have hBv₀ : B *ᵥ v₀ = 0 := by
    simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hAv₀]
  have hBmult : B.charpoly.rootMultiplicity 0 = 1 :=
    (rootMultiplicity_sub_scalar_zero A μ₀).trans (isSimpleComplexEigenvalue_iff.mp hμ₀)
  let R : Submodule ℂ (n → ℂ) := LinearMap.range B.mulVecLin
  have hv₀_not_mem : v₀ ∉ R := by
    rintro ⟨v₁, hv₁⟩
    change B *ᵥ v₁ = v₀ at hv₁
    have hli : LinearIndependent ℂ ![v₀, v₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
      have hBc : c 1 • v₀ = 0 := by
        have := congrArg (B *ᵥ ·) hsum
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, hBv₀, hv₁] using this
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hBc).resolve_right hv₀
      have hc0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [hc1] using hsum)).resolve_right hv₀
      intro i; fin_cases i <;> assumption
    let U : Submodule ℂ (n → ℂ) := Submodule.span ℂ (Set.range ![v₀, v₁])
    have hBU : ∀ x ∈ U, B.mulVecLin x ∈ U := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by
        rw [map_add]; exact U.add_mem hy hz) (fun a y _ hy ↦ by
        rw [map_smul]; exact U.smul_mem a hy) hx
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simp [hBv₀]
      · exact Submodule.subset_span ⟨0, by simp [hv₁]⟩
    let bU : Module.Basis (Fin 2) ℂ U := Module.Basis.span hli
    have hbU0 : (bU 0 : n → ℂ) = v₀ := by
      change (Module.Basis.span hli 0 : n → ℂ) = v₀
      rw [Module.Basis.span_apply]; rfl
    have hbU1 : (bU 1 : n → ℂ) = v₁ := by
      change (Module.Basis.span hli 1 : n → ℂ) = v₁
      rw [Module.Basis.span_apply]; rfl
    have hres0 : B.mulVecLin.restrict hBU (bU 0) = 0 := by
      apply Subtype.ext
      change B *ᵥ (bU 0 : n → ℂ) = 0
      rw [hbU0, hBv₀]
    have hres1 : B.mulVecLin.restrict hBU (bU 1) = bU 0 := by
      apply Subtype.ext
      change B *ᵥ (bU 1 : n → ℂ) = (bU 0 : n → ℂ)
      rw [hbU1, hbU0, hv₁]
    have hmat : LinearMap.toMatrix bU bU (B.mulVecLin.restrict hBU) =
        Matrix.of ![![0, 1], ![0, 0]] := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.of_apply]
      fin_cases j
      · change (bU.repr (B.mulVecLin.restrict hBU (bU 0))) i = ![![0, 1], ![0, 0]] i 0
        rw [hres0, map_zero]
        fin_cases i <;> rfl
      · change (bU.repr (B.mulVecLin.restrict hBU (bU 1))) i = ![![0, 1], ![0, 0]] i 1
        rw [hres1, Module.Basis.repr_self]
        fin_cases i <;> simp
    have hcharU : (B.mulVecLin.restrict hBU).charpoly = X ^ 2 := by
      rw [← LinearMap.charpoly_toMatrix _ bU, hmat, Matrix.charpoly_fin_two]
      simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    have hdvd : X ^ 2 ∣ B.charpoly := by
      rw [← Matrix.charpoly_mulVecLin, ← hcharU]
      exact charpoly_restrict_dvd B.mulVecLin U hBU
    have hle : 2 ≤ B.charpoly.rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff B.charpoly_monic.ne_zero).mpr (by simpa using hdvd)
    omega
  let q₀ : (n → ℂ) ⧸ R := R.mkQ v₀
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ hv₀_not_mem ((Submodule.Quotient.mk_eq_zero R).mp h0)
  obtain ⟨T, hST⟩ := (ℂ ∙ q₀).exists_isCompl
  let ψ : ((n → ℂ) ⧸ R) →ₗ[ℂ] ℂ :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ ((n → ℂ) ⧸ R) q₀ hq₀).symm.toLinearMap.comp
      (Submodule.projectionOnto (ℂ ∙ q₀) T hST)
  let φ : (n → ℂ) →ₗ[ℂ] ℂ := ψ.comp R.mkQ
  have hφv₀ : φ v₀ = 1 := by
    change (LinearEquiv.toSpanNonzeroSingleton ℂ _ q₀ hq₀).symm
      (Submodule.projectionOnto (ℂ ∙ q₀) T hST q₀) = 1
    have hproj : Submodule.projectionOnto (ℂ ∙ q₀) T hST q₀ =
        LinearEquiv.toSpanNonzeroSingleton ℂ _ q₀ hq₀ 1 := by
      simpa using Submodule.projectionOnto_apply_left hST
        (⟨q₀, Submodule.mem_span_singleton_self q₀⟩ : ↥(ℂ ∙ q₀))
    rw [hproj, LinearEquiv.symm_apply_apply]
  have hφB : ∀ x : n → ℂ, φ (B *ᵥ x) = 0 := fun x ↦ by
    have hmem : B *ᵥ x ∈ R := ⟨x, rfl⟩
    have hmk : R.mkQ (B *ᵥ x) = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hmem
    simp [φ, hmk]
  let u₀ : n → ℂ := fun i ↦ star (φ (Pi.single i 1))
  have hdot : ∀ x : n → ℂ, star u₀ ⬝ᵥ x = φ x := fun x ↦ by
    have hx : x = ∑ i : n, x i • Pi.single i (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [u₀, dotProduct, mul_comm]
  refine ⟨u₀, ?_, (hdot v₀).trans hφv₀⟩
  have hBHu₀ : Bᴴ *ᵥ u₀ = 0 := by
    ext j
    have hBcol : B *ᵥ Pi.single j (1 : ℂ) = fun i ↦ B i j := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hj : star ((Bᴴ *ᵥ u₀) j) = 0 := by
      have hcol : star ((Bᴴ *ᵥ u₀) j) = star u₀ ⬝ᵥ (B *ᵥ Pi.single j 1) := by
        rw [hBcol]
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hcol, hdot, hφB]
    exact star_eq_zero.mp hj
  have hsub : Aᴴ *ᵥ u₀ - star μ₀ • u₀ = 0 := by
    simpa [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mulVec,
      Matrix.smul_mulVec] using hBHu₀
  exact sub_eq_zero.mp hsub

private lemma charpoly_eq_X_sub_C_mul_compBlock {M : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ}
    (ℓ : (n → ℂ) →ₗ[ℂ] ℂ) (hℓv : ℓ v = 1) (hMv : M *ᵥ v = μ • v) :
    let W : Submodule ℂ (n → ℂ) := LinearMap.ker ℓ
    let MW : W →ₗ[ℂ] W :=
      { toFun := fun w ↦ ⟨M *ᵥ w.1 - ℓ (M *ᵥ w.1) • v, by
          simp [W, LinearMap.mem_ker, map_sub, map_smul, hℓv]⟩
        map_add' := fun w₁ w₂ ↦ by ext; simp [Matrix.mulVec_add, add_smul]; abel
        map_smul' := fun c w ↦ by
          apply Subtype.ext
          simp [Matrix.mulVec_smul, smul_sub, mul_smul] }
    M.charpoly = (X - C μ) * MW.charpoly := by
  classical
  intro W MW
  let P : (ℂ × W) ≃ₗ[ℂ] (n → ℂ) :=
    { toFun := fun p ↦ p.1 • v + p.2.1
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [mul_smul, smul_add]
      invFun := fun x ↦ (ℓ x, ⟨x - ℓ x • v, by simp [W, LinearMap.mem_ker, hℓv]⟩)
      left_inv := fun ⟨c, w⟩ ↦ by
        have hw : ℓ w.1 = 0 := w.2
        apply Prod.ext
        · simp [hℓv, hw]
        · apply Subtype.ext; simp [hℓv, hw]
      right_inv := fun x ↦ by simp }
  let F := P.symm.conj M.mulVecLin
  let b₁ : Module.Basis Unit ℂ ℂ := Module.Basis.singleton Unit ℂ
  let b₂ := Module.Free.chooseBasis ℂ W
  have hFinl : F (1, 0) = (μ, 0) := by
    apply P.injective
    change P (P.symm (M *ᵥ P (1, 0))) = P (μ, 0)
    rw [P.apply_symm_apply]
    simp [P, hMv]
  have hFinr : ∀ w : W, F (0, w) = (ℓ (M *ᵥ w.1), MW w) := fun w ↦ by
    simp [F, P, MW]
  let Amat := LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) F
  let A₁₁ : Matrix Unit Unit ℂ := diagonal fun _ ↦ μ
  let A₁₂ : Matrix Unit _ ℂ := fun i j ↦ Amat (Sum.inl i) (Sum.inr j)
  let A₂₂ : Matrix _ _ ℂ := LinearMap.toMatrix b₂ b₂ MW
  have hb₁_unit : b₁ () = (1 : ℂ) := Module.Basis.singleton_apply Unit ℂ ()
  have hblocks : Amat = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    ext (i | i) (j | j)
    · cases i; cases j
      simp [Amat, A₁₁, LinearMap.toMatrix_apply, hFinl, b₁]
    · rfl
    · cases j
      simp [Amat, LinearMap.toMatrix_apply, Function.comp_apply, hb₁_unit, hFinl]
    · simp [Amat, A₂₂, LinearMap.toMatrix_apply, Function.comp_apply, hFinr]
  have hchar₁₁ : A₁₁.charpoly = X - C μ := by
    simp [A₁₁, Matrix.charpoly_diagonal]
  rw [← Matrix.charpoly_mulVecLin, ← P.symm.charpoly_conj M.mulVecLin,
    ← LinearMap.charpoly_toMatrix F (b₁.prod b₂), show LinearMap.toMatrix (b₁.prod b₂)
      (b₁.prod b₂) F = Amat from rfl, hblocks, Matrix.charpoly_fromBlocks_zero₂₁, hchar₁₁,
    LinearMap.charpoly_toMatrix]

end DecidableBiorthogonality

end Biorthogonality

/-! ### 3. Analytic Simple-Eigenvalue Perturbation Theorem over `ℂ` -/

section AnalyticPerturbation

open scoped ContDiff

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuousAt_finset_sum_complex {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℂ} {x₀ : X} (hf : ∀ a ∈ s, ContinuousAt (f a) x₀) :
    ContinuousAt (fun x ↦ ∑ a ∈ s, f a x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ b ∈ insert a s, f b x) =
        fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousAt_finset_prod_complex {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℂ} {x₀ : X} (hf : ∀ a ∈ s, ContinuousAt (f a) x₀) :
    ContinuousAt (fun x ↦ ∏ a ∈ s, f a x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ b ∈ insert a s, f b x) =
        fun x ↦ f a x * ∏ b ∈ s, f b x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousAt_matrix_det {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] {M : X → Matrix ι ι ℂ} {x₀ : X}
    (h : ∀ i j : ι, ContinuousAt (fun x ↦ M x i j) x₀) :
    ContinuousAt (fun x ↦ (M x).det) x₀ := by
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, M x (σ i) i := by
    ext x; exact Matrix.det_apply (M x)
  rw [hdet]
  refine continuousAt_finset_sum_complex _ fun σ _ ↦ ContinuousAt.const_smul ?_ _
  exact continuousAt_finset_prod_complex _ fun i _ ↦ h (σ i) i

private lemma exists_implicit_simpleEigenvalue_branch {A : Matrix n n ℂ} (E : Matrix n n ℂ)
    {μ₀ : ℂ} (hμ₀ : A.IsSimpleComplexEigenvalue μ₀) {v₀ u₀ : n → ℂ}
    (hAv₀ : A *ᵥ v₀ = μ₀ • v₀) (hAu₀ : Aᴴ *ᵥ u₀ = star μ₀ • u₀)
    (hnorm : star u₀ ⬝ᵥ v₀ = 1) :
    ∃ (ε₁ : ℝ) (lam : ℂ → ℂ) (vec : ℂ → n → ℂ),
      0 < ε₁ ∧
      AnalyticOnNhd ℂ lam (Metric.ball 0 ε₁) ∧
      AnalyticOnNhd ℂ vec (Metric.ball 0 ε₁) ∧
      lam 0 = μ₀ ∧ vec 0 = v₀ ∧
      (∀ δ : ℂ, star u₀ ⬝ᵥ vec δ = 1) ∧
      (∀ δ ∈ Metric.ball (0 : ℂ) ε₁, (A + δ • E) *ᵥ vec δ = lam δ • vec δ) ∧
      HasDerivAt lam (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0 := by
  classical
  let ℓ : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ star u₀ ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add _ x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hℓv₀ : ℓ v₀ = 1 := hnorm
  have hℓA : ∀ x : n → ℂ, ℓ (A *ᵥ x) = μ₀ * ℓ x := fun x ↦ by
    change star u₀ ⬝ᵥ (A *ᵥ x) = μ₀ * (star u₀ ⬝ᵥ x)
    rw [star_dotProduct_mulVec_eq, hAu₀, star_smul, star_star, smul_dotProduct, smul_eq_mul]
  let B : Matrix n n ℂ := A - μ₀ • 1
  have hBv₀ : B *ᵥ v₀ = 0 := by simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hAv₀]
  have hℓB : ∀ x : n → ℂ, ℓ (B *ᵥ x) = 0 := fun x ↦ by
    have hBx : B *ᵥ x = A *ᵥ x - μ₀ • x := by simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hBx, map_sub, hℓA, map_smul, smul_eq_mul, sub_self]
  let W : Submodule ℂ (n → ℂ) := LinearMap.ker ℓ
  let BW : W →ₗ[ℂ] W :=
    { toFun := fun w ↦ ⟨B *ᵥ w.1, hℓB w.1⟩
      map_add' := fun w₁ w₂ ↦ by ext; simp [Matrix.mulVec_add]
      map_smul' := fun c w ↦ by apply Subtype.ext; simp [Matrix.mulVec_smul] }
  let AW0 : W →ₗ[ℂ] W :=
    { toFun := fun w ↦ ⟨A *ᵥ w.1 - ℓ (A *ᵥ w.1) • v₀, by
        simp [W, LinearMap.mem_ker, map_sub, map_smul, hℓv₀]⟩
      map_add' := fun w₁ w₂ ↦ by ext; simp [Matrix.mulVec_add, add_smul]; abel
      map_smul' := fun c w ↦ by apply Subtype.ext; simp [Matrix.mulVec_smul, smul_sub, mul_smul] }
  have hAW0_eval : AW0.charpoly.eval μ₀ ≠ 0 := by
    have hAchar : A.charpoly = (X - C μ₀) * AW0.charpoly :=
      charpoly_eq_X_sub_C_mul_compBlock ℓ hℓv₀ hAv₀
    have hderiv := (isSimpleComplexEigenvalue_iff_eval_and_derivative.mp hμ₀).2
    rw [hAchar, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C] at hderiv
    simpa using hderiv
  have hAW0_eq : AW0 = μ₀ • LinearMap.id + BW := by
    ext w i
    simp [AW0, BW, B, hℓA w.1, show ℓ w.1 = 0 from w.2, Matrix.sub_mulVec, Matrix.smul_mulVec]
  let bW := Module.Free.chooseBasis ℂ W
  let N₀ := LinearMap.toMatrix bW bW BW
  have hN₀_det : IsUnit N₀.det := by
    rw [isUnit_iff_ne_zero]; intro h0; apply hAW0_eval
    rw [← LinearMap.charpoly_toMatrix AW0 bW, Matrix.eval_charpoly]
    have hmat_sub : Matrix.scalar _ μ₀ - LinearMap.toMatrix bW bW AW0 = -N₀ := by
      rw [hAW0_eq, map_add, map_smul, LinearMap.toMatrix_id]
      ext i j; simp [N₀, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hmat_sub, Matrix.det_neg, h0, mul_zero]
  let BW_equiv : W ≃ₗ[ℂ] W :=
    { toLinearMap := BW
      invFun := Matrix.toLin bW bW N₀⁻¹
      left_inv := fun w ↦ by
        have h := LinearMap.congr_fun (Matrix.toLin_mul bW bW bW N₀⁻¹ N₀).symm w
        simpa [N₀, Matrix.nonsing_inv_mul _ hN₀_det] using h
      right_inv := fun w ↦ by
        have h := LinearMap.congr_fun (Matrix.toLin_mul bW bW bW N₀ N₀⁻¹).symm w
        simpa [N₀, Matrix.mul_nonsing_inv _ hN₀_det] using h }
  let LW : W ≃L[ℂ] W := BW_equiv.toContinuousLinearEquiv
  let qW_lin : (n → ℂ) →ₗ[ℂ] W :=
    { toFun := fun x ↦ ⟨x - ℓ x • v₀, by simp [W, LinearMap.mem_ker, hℓv₀]⟩
      map_add' := fun x y ↦ by ext; simp [add_smul]; abel
      map_smul' := fun c x ↦ by apply Subtype.ext; simp [mul_smul, smul_sub] }
  let qW : (n → ℂ) →L[ℂ] W := qW_lin.toContinuousLinearMap
  let ℓCLM : (n → ℂ) →L[ℂ] ℂ := ℓ.toContinuousLinearMap
  let ECLM : (n → ℂ) →L[ℂ] (n → ℂ) := E.mulVecLin.toContinuousLinearMap
  let vMap : ℂ × W → (n → ℂ) := fun p ↦ v₀ + W.subtypeL p.2
  let G : ℂ × W → W := fun p ↦
    (LW : W →L[ℂ] W) p.2 + p.1 • qW (ECLM (vMap p)) - (p.1 * ℓCLM (ECLM (vMap p))) • p.2
  have hvMap_smooth : ContDiff ℂ (1 : ℕ∞ω) vMap :=
    contDiff_const.add (W.subtypeL.contDiff.comp contDiff_snd)
  have hEv_smooth : ContDiff ℂ (1 : ℕ∞ω) (fun p : ℂ × W ↦ ECLM (vMap p)) :=
    ECLM.contDiff.comp hvMap_smooth
  have hG_smooth : ContDiff ℂ (1 : ℕ∞ω) G :=
    ((LW : W →L[ℂ] W).contDiff.comp contDiff_snd).add
      (contDiff_fst.smul (qW.contDiff.comp hEv_smooth)) |>.sub
      ((contDiff_fst.mul (ℓCLM.contDiff.comp hEv_smooth)).smul contDiff_snd)
  have hfderiv_inr : fderiv ℂ G (0, 0) ∘L ContinuousLinearMap.inr ℂ ℂ W = (LW : W →L[ℂ] W) := by
    have h1 : HasFDerivAt (fun w : W ↦ G (0, w))
        (fderiv ℂ G (0, 0) ∘L ContinuousLinearMap.inr ℂ ℂ W) 0 :=
      (hG_smooth.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp 0
        (ContinuousLinearMap.inr ℂ ℂ W).hasFDerivAt
    have h2 : HasFDerivAt (fun w : W ↦ G (0, w)) (LW : W →L[ℂ] W) 0 := by
      simpa [G] using (LW : W →L[ℂ] W).hasFDerivAt (x := 0)
    exact h1.unique h2
  have hinv : (fderiv ℂ G (0, 0) ∘L ContinuousLinearMap.inr ℂ ℂ W).IsInvertible := by
    rw [hfderiv_inr]; exact ContinuousLinearMap.isInvertible_equiv
  let cdf : ContDiffAt ℂ (1 : ℕ∞ω) G (0, 0) := hG_smooth.contDiffAt
  let ψ : ℂ → W := cdf.implicitFunction one_ne_zero hinv
  have hψ0 : ψ 0 = 0 := cdf.implicitFunction_apply_self one_ne_zero hinv
  have hψ_eq : ∀ᶠ δ in 𝓝 (0 : ℂ), G (δ, ψ δ) = 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero hinv] with δ hδ
    exact hδ.trans (by simp [G])
  have hψ_diff : ∀ᶠ δ in 𝓝 (0 : ℂ), DifferentiableAt ℂ ψ δ := by
    filter_upwards [(cdf.contDiffAt_implicitFunction one_ne_zero hinv).eventually
      (by simp)] with δ hδ
    exact hδ.differentiableAt one_ne_zero
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp (hψ_diff.and hψ_eq)
  let vec : ℂ → n → ℂ := fun δ ↦ v₀ + (ψ δ).1
  let lam : ℂ → ℂ := fun δ ↦ μ₀ + δ * ℓCLM (ECLM (vec δ))
  have hvec0 : vec 0 = v₀ := by simp [vec, hψ0]
  have hlam0 : lam 0 = μ₀ := by simp [lam]
  have hvec_ℓ : ∀ δ : ℂ, star u₀ ⬝ᵥ vec δ = 1 := fun δ ↦ by
    change ℓ (v₀ + (ψ δ).1) = 1
    rw [map_add, hℓv₀, (ψ δ).2, add_zero]
  have hvec_diffOn : DifferentiableOn ℂ vec (Metric.ball 0 ε₁) := fun δ hδ ↦
    ((differentiableAt_const v₀).add
      (W.subtypeL.differentiableAt.comp δ (hball₁ δ hδ).1)).differentiableWithinAt
  have hlam_diffOn : DifferentiableOn ℂ lam (Metric.ball 0 ε₁) := fun δ hδ ↦ by
    have hv : DifferentiableAt ℂ vec δ :=
      (differentiableAt_const v₀).add (W.subtypeL.differentiableAt.comp δ (hball₁ δ hδ).1)
    have hmul : DifferentiableAt ℂ (fun z : ℂ ↦ z * (ℓCLM.comp ECLM) (vec z)) δ :=
      differentiableAt_id.mul ((ℓCLM.comp ECLM).differentiableAt.comp δ hv)
    exact ((differentiableAt_const μ₀).add hmul).differentiableWithinAt
  have heig₁ : ∀ δ ∈ Metric.ball (0 : ℂ) ε₁, (A + δ • E) *ᵥ vec δ = lam δ • vec δ := by
    intro δ hδ
    have hGδ : (G (δ, ψ δ) : n → ℂ) = 0 := congrArg Subtype.val (hball₁ δ hδ).2
    have hA_eq : A *ᵥ vec δ = μ₀ • vec δ + B *ᵥ (ψ δ).1 := by
      have hsub : A *ᵥ vec δ - μ₀ • vec δ = B *ᵥ (ψ δ).1 := by
        calc A *ᵥ vec δ - μ₀ • vec δ
            = B *ᵥ (v₀ + (ψ δ).1) := by simp [B, vec, Matrix.sub_mulVec, Matrix.smul_mulVec]
          _ = B *ᵥ (ψ δ).1 := by rw [Matrix.mulVec_add, hBv₀, zero_add]
      exact sub_eq_iff_eq_add'.mp hsub
    have hG_val : (G (δ, ψ δ) : n → ℂ) =
        B *ᵥ (ψ δ).1 + δ • (E *ᵥ vec δ - ℓ (E *ᵥ vec δ) • v₀) -
          (δ * ℓ (E *ᵥ vec δ)) • (ψ δ).1 := rfl
    have hres : (A + δ • E) *ᵥ vec δ - lam δ • vec δ = (G (δ, ψ δ) : n → ℂ) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hA_eq, hG_val]
      dsimp only [lam, vec, ℓCLM, ECLM]; ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
        LinearMap.coe_toContinuousLinearMap']
      ring
    exact sub_eq_zero.mp (hres.trans hGδ)
  have hderiv_lam : HasDerivAt lam (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0 := by
    let g : ℂ → ℂ := fun δ ↦ ℓCLM (ECLM (vec δ))
    have hg_diff : DifferentiableAt ℂ g 0 :=
      (ℓCLM.comp ECLM).differentiableAt.comp 0
        ((differentiableAt_const v₀).add
          (W.subtypeL.differentiableAt.comp 0 (hball₁ 0 (Metric.mem_ball_self hε₁)).1))
    have hg0 : g 0 = star u₀ ⬝ᵥ (E *ᵥ v₀) := by simp [g, ℓCLM, ECLM, ℓ, hvec0]
    have hmul : HasDerivAt (fun δ : ℂ ↦ δ * g δ) (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0 := by
      have hraw := (hasDerivAt_id (0 : ℂ)).mul hg_diff.hasDerivAt
      rw [id_eq, one_mul, hg0, zero_mul, add_zero] at hraw
      exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    simpa [lam, g] using hmul.const_add μ₀
  exact ⟨ε₁, lam, vec, hε₁,
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hlam_diffOn,
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hvec_diffOn,
    hlam0, hvec0, hvec_ℓ, heig₁, hderiv_lam⟩

/-- **Analytic perturbation of a simple eigenvalue and eigenvector over `ℂ`**: given a simple
eigenvalue `μ₀` of `A : Matrix n n ℂ` with biorthogonal right/left eigenvectors `v₀, u₀ : n → ℂ`
(`A *ᵥ v₀ = μ₀ • v₀`, `Aᴴ *ᵥ u₀ = star μ₀ • u₀`, `star u₀ ⬝ᵥ v₀ = 1`) and any perturbation matrix
`E : Matrix n n ℂ`, there exist `ε₀ > 0`, `r₀ > 0`, and holomorphic branches `lam : ℂ → ℂ` and
`vec : ℂ → n → ℂ` on `Metric.ball 0 ε₀` with `lam 0 = μ₀` and `vec 0 = v₀` such that on
`Metric.ball 0 ε₀`, `vec δ` is `u₀`-normalized (`star u₀ ⬝ᵥ vec δ = 1`), `(A + δ • E) *ᵥ vec δ =
lam δ • vec δ`, `lam δ` remains a simple eigenvalue of `A + δ • E`, `lam δ` is the unique spectral
value of `A + δ • E` in `Metric.ball μ₀ r₀`, and `HasDerivAt lam (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0`. -/
theorem exists_analyticOnNhd_simpleEigenvalue {A E : Matrix n n ℂ} {μ₀ : ℂ}
    (hμ₀ : A.IsSimpleComplexEigenvalue μ₀) {v₀ u₀ : n → ℂ}
    (hAv₀ : A *ᵥ v₀ = μ₀ • v₀) (hAu₀ : Aᴴ *ᵥ u₀ = star μ₀ • u₀)
    (hnorm : star u₀ ⬝ᵥ v₀ = 1) :
    ∃ (ε₀ r₀ : ℝ) (lam : ℂ → ℂ) (vec : ℂ → n → ℂ),
      0 < ε₀ ∧ 0 < r₀ ∧
      AnalyticOnNhd ℂ lam (Metric.ball 0 ε₀) ∧
      AnalyticOnNhd ℂ vec (Metric.ball 0 ε₀) ∧
      lam 0 = μ₀ ∧ vec 0 = v₀ ∧
      (∀ δ ∈ Metric.ball (0 : ℂ) ε₀,
        vec δ ≠ 0 ∧
        star u₀ ⬝ᵥ vec δ = 1 ∧
        (A + δ • E) *ᵥ vec δ = lam δ • vec δ ∧
        (A + δ • E).IsSimpleComplexEigenvalue (lam δ) ∧
        spectrum ℂ (A + δ • E) ∩ Metric.ball μ₀ r₀ = {lam δ}) ∧
      HasDerivAt lam (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0 ∧
      deriv lam 0 = star u₀ ⬝ᵥ (E *ᵥ v₀) := by
  classical
  obtain ⟨ε₁, lam, vec, hε₁, hlam_anal₁, hvec_anal₁, hlam0, hvec0, hvec_ℓ, heig₁, hderiv_lam⟩ :=
    exists_implicit_simpleEigenvalue_branch E hμ₀ hAv₀ hAu₀ hnorm
  let ℓ : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ star u₀ ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add _ x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  let ℓCLM : (n → ℂ) →L[ℂ] ℂ := ℓ.toContinuousLinearMap
  let W : Submodule ℂ (n → ℂ) := LinearMap.ker ℓ
  let MW : ℂ → (W →ₗ[ℂ] W) := fun δ ↦
    { toFun := fun w ↦ ⟨(A + δ • E) *ᵥ w.1 - ℓ ((A + δ • E) *ᵥ w.1) • vec δ, by
        simp [W, LinearMap.mem_ker, map_sub, map_smul, show ℓ (vec δ) = 1 from hvec_ℓ δ]⟩
      map_add' := fun w₁ w₂ ↦ by ext; simp [Matrix.mulVec_add, add_smul]; abel
      map_smul' := fun c w ↦ by
        apply Subtype.ext; simp [Matrix.mulVec_smul, smul_sub, mul_smul] }
  have hAchar0 : A.charpoly = (X - C μ₀) * (MW 0).charpoly := by
    have h0 := charpoly_eq_X_sub_C_mul_compBlock (M := A + (0 : ℂ) • E) ℓ (hvec_ℓ 0)
      (by simpa [hvec0] using hAv₀)
    simpa [MW] using h0
  have hMW0_eval : (MW 0).charpoly.eval μ₀ ≠ 0 := by
    have hderiv := (isSimpleComplexEigenvalue_iff_eval_and_derivative.mp hμ₀).2
    rw [hAchar0, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C] at hderiv
    simpa using hderiv
  let bW := Module.Free.chooseBasis ℂ W
  let detW : ℂ × ℂ → ℂ := fun p ↦
    (Matrix.scalar _ p.2 - LinearMap.toMatrix bW bW (MW p.1)).det
  have hvec_contAt : ContinuousAt vec 0 :=
    (hvec_anal₁ 0 (Metric.mem_ball_self hε₁)).continuousAt
  have hdetW_cont : ContinuousAt detW (0, μ₀) := by
    refine continuousAt_matrix_det fun i j ↦ ?_
    simp only [Matrix.sub_apply, LinearMap.toMatrix_apply]
    refine ContinuousAt.sub ?_ ?_
    · by_cases hij : i = j
      · subst hij; simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using continuousAt_snd
      · simpa [Matrix.scalar_apply, hij] using continuousAt_const
    · have hrepr_cont : Continuous fun w : W ↦ bW.repr w i :=
        (Finsupp.lapply i ∘ₗ bW.repr.toLinearMap).continuous_of_finiteDimensional
      have hv_fst : ContinuousAt (fun p : ℂ × ℂ ↦ vec p.1) (0, μ₀) :=
        ContinuousAt.comp (g := vec) (f := Prod.fst) (x := (0, μ₀)) hvec_contAt continuousAt_fst
      have harg_cont : ContinuousAt (fun p : ℂ × ℂ ↦ MW p.1 (bW j)) (0, μ₀) := by
        rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ (A + p.1 • E) *ᵥ (bW j).1) (0, μ₀) := by
          have : (fun p : ℂ × ℂ ↦ (A + p.1 • E) *ᵥ (bW j).1) =
              fun p ↦ A *ᵥ (bW j).1 + p.1 • (E *ᵥ (bW j).1) := by
            ext p k; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [this]; exact continuousAt_const.add (continuousAt_fst.smul continuousAt_const)
        exact h1.sub ((ℓCLM.continuous.continuousAt.comp h1).smul hv_fst)
      exact hrepr_cont.continuousAt.comp harg_cont
  have hdetW0 : detW (0, μ₀) ≠ 0 := by
    have heval : (MW 0).charpoly.eval μ₀ = detW (0, μ₀) := by
      rw [← LinearMap.charpoly_toMatrix (MW 0) bW, Matrix.eval_charpoly]
    rwa [← heval]
  have hdetW_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, μ₀), detW p ≠ 0 := hdetW_cont.eventually_ne hdetW0
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hdetW_ev
  obtain ⟨U₁, hU₁, U₂, hU₂, hUprod⟩ := hdetW_ev
  obtain ⟨ε₂, hε₂, hballU₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₀, hr₀, hballU₂⟩ := Metric.mem_nhds_iff.mp hU₂
  have hlam_in_ball : ∀ᶠ δ in 𝓝 (0 : ℂ), lam δ ∈ Metric.ball μ₀ r₀ :=
    hderiv_lam.continuousAt.eventually (hlam0.symm ▸ Metric.ball_mem_nhds μ₀ hr₀)
  obtain ⟨ε₃, hε₃, hball₃⟩ := Metric.eventually_nhds_iff_ball.mp hlam_in_ball
  let ε₀ : ℝ := min ε₁ (min ε₂ ε₃)
  have hε₀ : 0 < ε₀ := lt_min hε₁ (lt_min hε₂ hε₃)
  refine ⟨ε₀, r₀, lam, vec, hε₀, hr₀,
    hlam_anal₁.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hvec_anal₁.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hlam0, hvec0, ?_, hderiv_lam, hderiv_lam.deriv⟩
  intro δ hδ
  have hδ₁ : δ ∈ Metric.ball (0 : ℂ) ε₁ := Metric.ball_subset_ball (min_le_left _ _) hδ
  have hδ₂ : δ ∈ Metric.ball (0 : ℂ) ε₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hδ
  have hδ₃ : δ ∈ Metric.ball (0 : ℂ) ε₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hδ
  have hnormδ : star u₀ ⬝ᵥ vec δ = 1 := hvec_ℓ δ
  have heigδ : (A + δ • E) *ᵥ vec δ = lam δ • vec δ := heig₁ δ hδ₁
  have hvec_ne : vec δ ≠ 0 := fun h0 ↦ by simp [h0] at hnormδ
  have hcharδ : (A + δ • E).charpoly = (X - C (lam δ)) * (MW δ).charpoly :=
    charpoly_eq_X_sub_C_mul_compBlock ℓ hnormδ heigδ
  have hMW_ne : ∀ z ∈ Metric.ball μ₀ r₀, (MW δ).charpoly.eval z ≠ 0 := fun z hz ↦ by
    rw [← LinearMap.charpoly_toMatrix (MW δ) bW, Matrix.eval_charpoly]
    exact hUprod (hballU₁ hδ₂) (hballU₂ hz)
  have hlam_mem : lam δ ∈ Metric.ball μ₀ r₀ := hball₃ δ hδ₃
  have hsimpleδ : (A + δ • E).IsSimpleComplexEigenvalue (lam δ) := by
    rw [isSimpleComplexEigenvalue_iff_eval_and_derivative]
    refine ⟨by simp [hcharδ], ?_⟩
    rw [hcharδ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C]
    simpa using hMW_ne (lam δ) hlam_mem
  have hisol : spectrum ℂ (A + δ • E) ∩ Metric.ball μ₀ r₀ = {lam δ} := by
    ext z
    simp only [Set.mem_inter_iff, mem_spectrum_iff_eval_charpoly_eq_zero, hcharδ,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hz⟩ ↦ h.resolve_right (hMW_ne z hz), fun hz ↦ ⟨Or.inl hz, hz ▸ hlam_mem⟩⟩
  exact ⟨hvec_ne, hnormδ, heigδ, hsimpleδ, hisol⟩

end AnalyticPerturbation

/-! ### 4. Standalone Complex Hellmann–Feynman and Hermitian / Rank-One Specializations -/

section HellmannFeynman

variable {n : Type*} [Fintype n]

/-- **Complex Hellmann–Feynman theorem**: for any eigenvalue and eigenvector branches
`lam : ℂ → ℂ` and `vec : ℂ → n → ℂ` differentiable at `0` with `lam 0 = μ₀`, `vec 0 = v₀`,
`(A + δ • E) *ᵥ vec δ = lam δ • vec δ` eventually near `0`, `Aᴴ *ᵥ u₀ = star μ₀ • u₀`, and
`star u₀ ⬝ᵥ v₀ = 1`, `lam` has derivative `star u₀ ⬝ᵥ (E *ᵥ v₀)` at `0`. -/
theorem hasDerivAt_simpleEigenvalue_of_differentiableAt {A E : Matrix n n ℂ} {μ₀ : ℂ}
    {v₀ u₀ : n → ℂ} {lam : ℂ → ℂ} {vec : ℂ → n → ℂ}
    (hlam : DifferentiableAt ℂ lam 0) (hvec : DifferentiableAt ℂ vec 0)
    (hlam0 : lam 0 = μ₀) (hvec0 : vec 0 = v₀)
    (heig : ∀ᶠ δ in 𝓝 (0 : ℂ), (A + δ • E) *ᵥ vec δ = lam δ • vec δ)
    (hAu₀ : Aᴴ *ᵥ u₀ = star μ₀ • u₀) (hnorm : star u₀ ⬝ᵥ v₀ = 1) :
    HasDerivAt lam (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0 := by
  let ℓCLM : (n → ℂ) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ star u₀ ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add _ x y
        map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  let ECLM : (n → ℂ) →L[ℂ] (n → ℂ) := E.mulVecLin.toContinuousLinearMap
  let s : ℂ → ℂ := fun δ ↦ ℓCLM (vec δ)
  let g : ℂ → ℂ := fun δ ↦ ℓCLM (ECLM (vec δ))
  have hs_diff : DifferentiableAt ℂ s 0 := ℓCLM.differentiableAt.comp 0 hvec
  have hg_diff : DifferentiableAt ℂ g 0 := (ℓCLM.comp ECLM).differentiableAt.comp 0 hvec
  have hs0 : s 0 = 1 := by simp [s, ℓCLM, hvec0, hnorm]
  have hg0 : g 0 = star u₀ ⬝ᵥ (E *ᵥ v₀) := by simp [g, ℓCLM, ECLM, hvec0]
  let φ : ℂ → ℂ := fun δ ↦ (μ₀ - lam δ) * s δ + δ * g δ
  have hφ_ev : φ =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [heig] with δ hδ
    have hAvec : star u₀ ⬝ᵥ (A *ᵥ vec δ) = μ₀ * (star u₀ ⬝ᵥ vec δ) := by
      rw [star_dotProduct_mulVec_eq, hAu₀, star_smul, star_star, smul_dotProduct, smul_eq_mul]
    have hpair := congrArg (star u₀ ⬝ᵥ ·) hδ
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hAvec] at hpair
    change (μ₀ - lam δ) * (star u₀ ⬝ᵥ vec δ) + δ * (star u₀ ⬝ᵥ (E *ᵥ vec δ)) = 0
    linear_combination hpair
  have hφ_zero : HasDerivAt φ 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hφ_ev
  have hφ_deriv : HasDerivAt φ (-deriv lam 0 + star u₀ ⬝ᵥ (E *ᵥ v₀)) 0 := by
    have h1 : HasDerivAt (fun δ ↦ (μ₀ - lam δ) * s δ) (-deriv lam 0) 0 := by
      have hraw := ((hasDerivAt_const (0 : ℂ) μ₀).sub hlam.hasDerivAt).mul hs_diff.hasDerivAt
      rw [Pi.sub_apply, zero_sub, hlam0, sub_self, hs0, mul_one, zero_mul, add_zero] at hraw
      exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun δ ↦ δ * g δ) (star u₀ ⬝ᵥ (E *ᵥ v₀)) 0 := by
      have hraw := (hasDerivAt_id (0 : ℂ)).mul hg_diff.hasDerivAt
      rw [id_eq, one_mul, hg0, zero_mul, add_zero] at hraw
      exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact h1.add h2
  have heq : deriv lam 0 = star u₀ ⬝ᵥ (E *ᵥ v₀) := by
    linear_combination -hφ_deriv.unique hφ_zero
  exact heq ▸ hlam.hasDerivAt

/-- Value-of-`deriv` form of `Matrix.hasDerivAt_simpleEigenvalue_of_differentiableAt`. -/
theorem deriv_simpleEigenvalue_of_differentiableAt {A E : Matrix n n ℂ} {μ₀ : ℂ}
    {v₀ u₀ : n → ℂ} {lam : ℂ → ℂ} {vec : ℂ → n → ℂ}
    (hlam : DifferentiableAt ℂ lam 0) (hvec : DifferentiableAt ℂ vec 0)
    (hlam0 : lam 0 = μ₀) (hvec0 : vec 0 = v₀)
    (heig : ∀ᶠ δ in 𝓝 (0 : ℂ), (A + δ • E) *ᵥ vec δ = lam δ • vec δ)
    (hAu₀ : Aᴴ *ᵥ u₀ = star μ₀ • u₀) (hnorm : star u₀ ⬝ᵥ v₀ = 1) :
    deriv lam 0 = star u₀ ⬝ᵥ (E *ᵥ v₀) :=
  (hasDerivAt_simpleEigenvalue_of_differentiableAt hlam hvec hlam0 hvec0 heig hAu₀ hnorm).deriv

/-- Bilinear outer-product pairing identity
`star u₀ ⬝ᵥ (vecMulVec b c *ᵥ v₀) = (star u₀ ⬝ᵥ b) * (c ⬝ᵥ v₀)`. -/
theorem star_dotProduct_vecMulVec_mulVec {R : Type*} [CommSemiring R] [Star R]
    (u₀ b c v₀ : n → R) :
    star u₀ ⬝ᵥ (Matrix.vecMulVec b c *ᵥ v₀) = (star u₀ ⬝ᵥ b) * (c ⬝ᵥ v₀) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

section HermitianPerturbation

variable [DecidableEq n]

/-- Specialization of `Matrix.exists_analyticOnNhd_simpleEigenvalue` to a Hermitian unperturbed
matrix `A` and unit eigenvector `v₀` (`star v₀ ⬝ᵥ v₀ = 1`) under an **arbitrary** (possibly
non-Hermitian) complex perturbation `E : Matrix n n ℂ`. -/
theorem IsHermitian.exists_analyticOnNhd_simpleEigenvalue {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (E : Matrix n n ℂ) {μ₀ : ℂ} (hμ₀ : A.IsSimpleComplexEigenvalue μ₀) {v₀ : n → ℂ}
    (hAv₀ : A *ᵥ v₀ = μ₀ • v₀) (hnorm : star v₀ ⬝ᵥ v₀ = 1) :
    ∃ (ε₀ r₀ : ℝ) (lam : ℂ → ℂ) (vec : ℂ → n → ℂ),
      0 < ε₀ ∧ 0 < r₀ ∧
      AnalyticOnNhd ℂ lam (Metric.ball 0 ε₀) ∧
      AnalyticOnNhd ℂ vec (Metric.ball 0 ε₀) ∧
      lam 0 = μ₀ ∧ vec 0 = v₀ ∧
      (∀ δ ∈ Metric.ball (0 : ℂ) ε₀,
        vec δ ≠ 0 ∧
        star v₀ ⬝ᵥ vec δ = 1 ∧
        (A + δ • E) *ᵥ vec δ = lam δ • vec δ ∧
        (A + δ • E).IsSimpleComplexEigenvalue (lam δ) ∧
        spectrum ℂ (A + δ • E) ∩ Metric.ball μ₀ r₀ = {lam δ}) ∧
      HasDerivAt lam (star v₀ ⬝ᵥ (E *ᵥ v₀)) 0 ∧
      deriv lam 0 = star v₀ ⬝ᵥ (E *ᵥ v₀) := by
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  exact Matrix.exists_analyticOnNhd_simpleEigenvalue hμ₀ hAv₀
    (hA.conjTranspose_mulVec_eq_star_smul hAv₀ hv₀) hnorm

/-- Rank-one perturbation specialization of `IsHermitian.exists_analyticOnNhd_simpleEigenvalue`
for `E = Matrix.vecMulVec b c` (not required to be Hermitian), yielding first-order derivative
`(star v₀ ⬝ᵥ b) * (c ⬝ᵥ v₀)` at `0`. -/
theorem IsHermitian.exists_analyticOnNhd_simpleEigenvalue_vecMulVec {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (b c : n → ℂ) {μ₀ : ℂ} (hμ₀ : A.IsSimpleComplexEigenvalue μ₀)
    {v₀ : n → ℂ} (hAv₀ : A *ᵥ v₀ = μ₀ • v₀) (hnorm : star v₀ ⬝ᵥ v₀ = 1) :
    ∃ (ε₀ r₀ : ℝ) (lam : ℂ → ℂ) (vec : ℂ → n → ℂ),
      0 < ε₀ ∧ 0 < r₀ ∧
      AnalyticOnNhd ℂ lam (Metric.ball 0 ε₀) ∧
      AnalyticOnNhd ℂ vec (Metric.ball 0 ε₀) ∧
      lam 0 = μ₀ ∧ vec 0 = v₀ ∧
      (∀ δ ∈ Metric.ball (0 : ℂ) ε₀,
        vec δ ≠ 0 ∧
        star v₀ ⬝ᵥ vec δ = 1 ∧
        (A + δ • Matrix.vecMulVec b c) *ᵥ vec δ = lam δ • vec δ ∧
        (A + δ • Matrix.vecMulVec b c).IsSimpleComplexEigenvalue (lam δ) ∧
        spectrum ℂ (A + δ • Matrix.vecMulVec b c) ∩ Metric.ball μ₀ r₀ = {lam δ}) ∧
      HasDerivAt lam ((star v₀ ⬝ᵥ b) * (c ⬝ᵥ v₀)) 0 ∧
      deriv lam 0 = (star v₀ ⬝ᵥ b) * (c ⬝ᵥ v₀) := by
  simpa only [star_dotProduct_vecMulVec_mulVec] using
    hA.exists_analyticOnNhd_simpleEigenvalue (Matrix.vecMulVec b c) hμ₀ hAv₀ hnorm

end HermitianPerturbation

end HellmannFeynman

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Jordan Multiplicity-Two Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness: `A = diagonal ![0, 2]` is Hermitian with simple
eigenvalue `0` and unit eigenvector `![1, 0]`, perturbed by the non-Hermitian rank-one matrix
`E = vecMulVec ![1, 1] ![3, Complex.I]`, yielding an analytic eigenvalue branch `lam` with
`HasDerivAt lam 3 0`. -/
theorem simpleEigenvalue_nonHermitian_rankOne_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 2]
    let b : Fin 2 → ℂ := ![1, 1]
    let c : Fin 2 → ℂ := ![3, Complex.I]
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec b c
    let v₀ : Fin 2 → ℂ := ![1, 0]
    A.IsHermitian ∧ ¬ E.IsHermitian ∧ A.IsSimpleComplexEigenvalue 0 ∧
      A *ᵥ v₀ = (0 : ℂ) • v₀ ∧ star v₀ ⬝ᵥ v₀ = 1 ∧
      ∃ (ε₀ r₀ : ℝ) (lam : ℂ → ℂ) (vec : ℂ → Fin 2 → ℂ),
        0 < ε₀ ∧ 0 < r₀ ∧
        AnalyticOnNhd ℂ lam (Metric.ball 0 ε₀) ∧
        AnalyticOnNhd ℂ vec (Metric.ball 0 ε₀) ∧
        lam 0 = 0 ∧ vec 0 = v₀ ∧
        (∀ δ ∈ Metric.ball (0 : ℂ) ε₀,
          (A + δ • E) *ᵥ vec δ = lam δ • vec δ ∧
          (A + δ • E).IsSimpleComplexEigenvalue (lam δ) ∧
          spectrum ℂ (A + δ • E) ∩ Metric.ball 0 r₀ = {lam δ}) ∧
        HasDerivAt lam 3 0 := by
  dsimp only
  have hA : (diagonal ![0, (2 : ℂ)]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hE : ¬ (Matrix.vecMulVec (![1, (1 : ℂ)]) (![3, Complex.I])).IsHermitian := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [Matrix.vecMulVec_apply, Complex.ext_iff] at h01
  have hsimple : (diagonal ![0, (2 : ℂ)]).IsSimpleComplexEigenvalue 0 := by
    rw [isSimpleComplexEigenvalue_iff_eval_and_derivative, Matrix.charpoly_diagonal]
    simp [Fin.prod_univ_two]
  have hAv₀ : (diagonal ![0, (2 : ℂ)]) *ᵥ ![1, (0 : ℂ)] = (0 : ℂ) • ![1, (0 : ℂ)] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hnorm : star (![1, (0 : ℂ)]) ⬝ᵥ ![1, (0 : ℂ)] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  obtain ⟨ε₀, r₀, lam, vec, hε₀, hr₀, hlam, hvec, hlam0, hvec0, hball, hd, -⟩ :=
    hA.exists_analyticOnNhd_simpleEigenvalue_vecMulVec (![1, 1]) (![3, Complex.I]) hsimple
      hAv₀ hnorm
  have hval : (star (![1, (0 : ℂ)]) ⬝ᵥ ![1, (1 : ℂ)]) * (![3, Complex.I] ⬝ᵥ ![1, (0 : ℂ)]) =
      (3 : ℂ) := by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨hA, hE, hsimple, hAv₀, hnorm, ε₀, r₀, lam, vec, hε₀, hr₀, hlam, hvec, hlam0, hvec0,
    fun δ hδ ↦ ⟨(hball δ hδ).2.2.1, (hball δ hδ).2.2.2.1, (hball δ hδ).2.2.2.2⟩, hval ▸ hd⟩

/-- Sharpness witness for `Matrix.IsSimpleComplexEigenvalue`: the `Fin 2` Jordan block
`J = Matrix.of ![![0, 1], ![0, 0]]` has `0 ∈ spectrum ℂ J` with algebraic multiplicity `2`
(`¬ J.IsSimpleComplexEigenvalue 0`), and under `E = Matrix.of ![![0, 0], ![1, 0]]` no eigenvalue
branch `lam : ℂ → ℂ` satisfying `∀ᶠ δ in 𝓝 0, lam δ ∈ spectrum ℂ (J + δ • E)` is differentiable
at `0` (the eigenvalues bifurcate as `±√δ`). -/
theorem jordanBlock_not_differentiableAt_eigenvalue_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    0 ∈ spectrum ℂ J ∧
      J.charpoly.rootMultiplicity 0 = 2 ∧
      ¬ J.IsSimpleComplexEigenvalue 0 ∧
      ¬ ∃ lam : ℂ → ℂ, DifferentiableAt ℂ lam 0 ∧
        ∀ᶠ δ in 𝓝 (0 : ℂ), lam δ ∈ spectrum ℂ (J + δ • E) := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
  have hJchar : J.charpoly = X ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [J, Matrix.det_fin_two, Matrix.trace_fin_two]
  have hmem0 : (0 : ℂ) ∈ spectrum ℂ J := by
    rw [mem_spectrum_iff_eval_charpoly_eq_zero, hJchar]
    simp
  have hmult : J.charpoly.rootMultiplicity 0 = 2 := by
    rw [hJchar]
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) 2
  have hnot_simple : ¬ J.IsSimpleComplexEigenvalue 0 := by
    rw [isSimpleComplexEigenvalue_iff, hmult]; decide
  refine ⟨hmem0, hmult, hnot_simple, ?_⟩
  rintro ⟨lam, hdiff, hspec⟩
  have hsq : ∀ᶠ δ in 𝓝 (0 : ℂ), (lam δ) ^ 2 = δ := by
    filter_upwards [hspec] with δ hδ
    rw [mem_spectrum_iff_eval_charpoly_eq_zero, Matrix.charpoly_fin_two] at hδ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, mul_one, zero_sub, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hδ
    linear_combination hδ
  have hlam0 : lam 0 = 0 := sq_eq_zero_iff.mp hsq.self_of_nhds
  have hd1 : HasDerivAt (fun δ : ℂ ↦ (lam δ) ^ 2) 0 0 := by
    have hraw := hdiff.hasDerivAt.pow 2
    rw [hlam0, pow_one, mul_zero, zero_mul] at hraw
    exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd2 : HasDerivAt (fun δ : ℂ ↦ (lam δ) ^ 2) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hsq
  exact zero_ne_one (hd1.unique hd2)

end Witnesses

end Matrix
