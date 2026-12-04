/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.End.Cyclic
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Strong Perron–Frobenius Matrices, Spectral Deflation, and Digraph Aperiodicity

This module develops the general theory of matrices with the strong Perron–Frobenius property
(allowing negative entries, following Noutsos 2006), quantitative spectral deflation for simple
dominant eigenvalues, monotonicity and row/column-sum bounds for the Perron root, and Varga's
digraph characterization of primitive matrices:

1. **Simple, modulus-dominant, and simple dominant eigenvalues**:
   `Matrix.IsSimpleCharpolyRoot` (root multiplicity `1` in the characteristic polynomial),
   `Matrix.IsModulusDominantEigenvalue` (strictly largest complex modulus),
   `Matrix.IsSimpleDominantEigenvalue` (bridged to `Polynomial.IsUniqueSimpleDominantRoot`), and
   `Matrix.subdominantEigenmodulus`, together with transpose and similarity invariance and existence
   of a dual left eigenvector `w` satisfying `w ⬝ᵥ v = 1`.
2. **Strong Perron–Frobenius property and cyclic non-orthogonality**:
   `Matrix.HasStrongPerronFrobenius` (existence of a simple positive dominant eigenvalue with an
   entrywise strictly positive right eigenvector), identification of that eigenvalue with
   `Matrix.perronRoot`, preservation under conjugation by invertible nonnegative matrices, and
   non-orthogonality `w ⬝ᵥ x₀ ≠ 0` for any cyclic vector `x₀`.
3. **Spectral deflation and exponential convergence**:
   for any matrix having a simple positive dominant eigenvalue `τ` and dual normalized right/left
   eigenvectors `v, w` (`w ⬝ᵥ v = 1`), the spectral radius of the deflated matrix
   `τ⁻¹ • A - vecMulVec v w` equals `(subdominantEigenmodulus A τ) / τ < 1`, yielding
   quantitative geometric decay bounds `‖(τ⁻¹ • A) ^ k - vecMulVec v w‖ ≤ C * ρ ^ k` for every
   `ρ > (subdominantEigenmodulus A τ) / τ`, even when `A` has negative entries.
4. **Primitivity, monotonicity, and row/column-sum bounds**:
   `Matrix.IsPrimitive.hasStrongPerronFrobenius`, `Matrix.IsPrimitive.mono`, and sharp row-sum
   and column-sum bounds for `Matrix.perronRoot`.
5. **Support digraph and Varga's primitivity criterion**:
   reusing `Matrix.supportDigraph`, defining `Digraph.IsAperiodic` (greatest common divisor of
   directed cycle lengths equal to `1`), and proving
   `Matrix.isPrimitive_iff_supportDigraph_stronglyConnected_aperiodic` over any linearly ordered
   strict commutative ring.
6. **Concrete witnesses**:
   a `2 × 2` matrix with a negative entry satisfying `HasStrongPerronFrobenius`, the `2 × 2` swap
   sharpness witness failing aperiodicity, and the `3 × 3` Wielandt companion matrix witnessing
   strong connectivity, aperiodicity via directed cycles of lengths `2` and `3`, and primitivity.

## Main declarations

* `Matrix.IsSimpleCharpolyRoot`, `Matrix.IsModulusDominantEigenvalue`,
  `Matrix.IsSimpleDominantEigenvalue`, `Matrix.subdominantEigenmodulus`
* `Matrix.HasStrongPerronFrobenius`,
  `Matrix.HasStrongPerronFrobenius.exists_normalized_eigenvectors`,
  `Matrix.HasStrongPerronFrobenius.conj_of_isUnit_nonneg`,
  `Matrix.dotProduct_ne_zero_of_isCyclicVector`
* `Matrix.IsSimpleDominantEigenvalue.perronRoot_deflation_lt_of_lt`,
  `Matrix.HasStrongPerronFrobenius.exists_norm_pow_smul_sub_vecMulVec_le`,
  `Matrix.HasStrongPerronFrobenius.exists_norm_pow_smul_mulVec_sub_le`
* `Matrix.IsPrimitive.hasStrongPerronFrobenius`, `Matrix.IsPrimitive.mono`,
  `Matrix.perronRoot_le_max_rowSum`, `Matrix.perronRoot_le_max_colSum`,
  `Matrix.min_rowSum_le_perronRoot`, `Matrix.min_colSum_le_perronRoot`
* `Matrix.supportDigraph_mono`, `Digraph.IsAperiodic`,
  `Matrix.isPrimitive_iff_supportDigraph_stronglyConnected_aperiodic`
* `Matrix.nonnegIndefStrongPerronWitness`, `Matrix.swapSharpnessStrongPerron`,
  `Matrix.wielandtThreeStrongPerron`
-/

public section

open scoped Matrix NNReal ENNReal Topology Matrix.Norms.Operator
open Filter Polynomial Relation

namespace Matrix

/-! ### 1. Simple, modulus-dominant, and simple dominant eigenvalues -/

section EigenvalueSimplicity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- A scalar `μ : K` is a *simple characteristic root* (simple eigenvalue over `K`) of a square
matrix `A : Matrix ι ι K` if it has algebraic multiplicity `1` in `A.charpoly`. -/
@[expose] def IsSimpleCharpolyRoot (A : Matrix ι ι K) (μ : K) : Prop :=
  A.charpoly.rootMultiplicity μ = 1

theorem isSimpleCharpolyRoot_def (A : Matrix ι ι K) (μ : K) :
    A.IsSimpleCharpolyRoot μ = (A.charpoly.rootMultiplicity μ = 1) := rfl

theorem isSimpleCharpolyRoot_iff (A : Matrix ι ι K) (μ : K) :
    A.IsSimpleCharpolyRoot μ ↔ A.charpoly.rootMultiplicity μ = 1 := Iff.rfl

/-- A simple characteristic root is a root of the characteristic polynomial. -/
theorem IsSimpleCharpolyRoot.isRoot {A : Matrix ι ι K} {μ : K} (h : A.IsSimpleCharpolyRoot μ) :
    A.charpoly.IsRoot μ :=
  (Polynomial.rootMultiplicity_pos (charpoly_monic A).ne_zero).mp (h ▸ Nat.zero_lt_one)

/-- A simple characteristic root belongs to the spectrum of the matrix. -/
theorem IsSimpleCharpolyRoot.mem_spectrum {A : Matrix ι ι K} {μ : K}
    (h : A.IsSimpleCharpolyRoot μ) : μ ∈ spectrum K A :=
  mem_spectrum_iff_isRoot_charpoly.mpr h.isRoot

@[simp]
theorem isSimpleCharpolyRoot_transpose_iff (A : Matrix ι ι K) (μ : K) :
    Aᵀ.IsSimpleCharpolyRoot μ ↔ A.IsSimpleCharpolyRoot μ := by
  simp only [isSimpleCharpolyRoot_iff, charpoly_transpose]

theorem IsSimpleCharpolyRoot.transpose {A : Matrix ι ι K} {μ : K} (h : A.IsSimpleCharpolyRoot μ) :
    Aᵀ.IsSimpleCharpolyRoot μ :=
  (isSimpleCharpolyRoot_transpose_iff A μ).mpr h

@[simp]
theorem isSimpleCharpolyRoot_conj_iff (M : (Matrix ι ι K)ˣ) (A : Matrix ι ι K) (μ : K) :
    (M.val * A * M.val⁻¹).IsSimpleCharpolyRoot μ ↔ A.IsSimpleCharpolyRoot μ := by
  simp only [isSimpleCharpolyRoot_iff, charpoly_units_conj]

/-- Every simple eigenvalue has a one-dimensional eigenspace: any two eigenvectors for `μ`, with
`v ≠ 0`, satisfy `w = c • v`. -/
theorem IsSimpleCharpolyRoot.exists_eq_smul_of_mulVec_eq_smul {A : Matrix ι ι K} {μ : K}
    (h : A.IsSimpleCharpolyRoot μ) {v w : ι → K} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v)
    (hAw : A *ᵥ w = μ • w) : ∃ c : K, w = c • v := by
  let φ : Module.End K (ι → K) := Matrix.toLin' A
  have hv_mem : v ∈ φ.eigenspace μ := Module.End.mem_eigenspace_iff.mpr (by simpa [φ] using hAv)
  have hw_mem : w ∈ φ.eigenspace μ := Module.End.mem_eigenspace_iff.mpr (by simpa [φ] using hAw)
  have hmult : φ.charpoly.rootMultiplicity μ = 1 := by
    rw [charpoly_toLin']
    exact h
  have hle : Module.finrank K (φ.eigenspace μ) ≤ 1 := by
    simpa [hmult, h.isRoot] using LinearMap.finrank_eigenspace_le φ μ
  have hspan_le : K ∙ v ≤ φ.eigenspace μ := (Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem
  have hspan_finrank : Module.finrank K (K ∙ v) = 1 := finrank_span_singleton hv
  have heq : K ∙ v = φ.eigenspace μ :=
    Submodule.eq_of_le_of_finrank_le hspan_le (hspan_finrank ▸ hle)
  have hw_span : w ∈ K ∙ v := heq ▸ hw_mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
  exact ⟨c, rfl⟩

private def dotLinear (w : ι → K) : (ι → K) →ₗ[K] K where
  toFun x := w ⬝ᵥ x
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

/-- For a simple eigenvalue `μ` with nonzero right eigenvector `v`, there exists a left
eigenvector `w` (`Aᵀ *ᵥ w = μ • w`) normalized by `w ⬝ᵥ v = 1`. -/
theorem IsSimpleCharpolyRoot.exists_dual_eigenvector_dotProduct_eq_one {A : Matrix ι ι K} {μ : K}
    (h : A.IsSimpleCharpolyRoot μ) {v : ι → K} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    ∃ w : ι → K, Aᵀ *ᵥ w = μ • w ∧ w ⬝ᵥ v = 1 := by
  have hμT : μ ∈ spectrum K Aᵀ := h.transpose.mem_spectrum
  obtain ⟨w₀, hw₀, hAw₀⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμT
  have hwv : w₀ ⬝ᵥ v ≠ 0 := by
    intro hzero
    let φ : Module.End K (ι → K) := Matrix.toLin' A
    let T : Module.End K (ι → K) := φ - μ • LinearMap.id
    let ψ := dotLinear w₀
    have hT_le : LinearMap.range T ≤ LinearMap.ker ψ := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change w₀ ⬝ᵥ (A *ᵥ x - μ • x) = 0
      have hwA : w₀ ᵥ* A = μ • w₀ := by rwa [← mulVec_transpose]
      rw [dotProduct_sub, dotProduct_mulVec, hwA, dotProduct_smul, smul_dotProduct, sub_self]
    have hψ_ne : ψ ≠ 0 := by
      intro hψ0
      apply hw₀
      ext i
      have hi := DFunLike.congr_fun hψ0 (Pi.single i 1)
      simpa [ψ, dotLinear, dotProduct_single] using hi
    have hψ_rank : Module.finrank K (LinearMap.range ψ) = 1 := by
      have hle : Module.finrank K (LinearMap.range ψ) ≤ 1 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_self K)
      have hpos : 0 < Module.finrank K (LinearMap.range ψ) :=
        Nat.pos_of_ne_zero fun h0 ↦ by
          have hbot := Submodule.finrank_eq_zero.mp h0
          obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hψ_ne
          exact hx (by simpa [hbot] using LinearMap.mem_range_self ψ x)
      omega
    have hkerψ : Module.finrank K (LinearMap.ker ψ) + 1 = Fintype.card ι := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hψ_rank, Module.finrank_pi, add_comm] at hrk
      exact hrk
    have hkerT_eq : LinearMap.ker T = φ.eigenspace μ := by
      ext x
      simp [T, φ, sub_eq_zero]
    have hmult : φ.charpoly.rootMultiplicity μ = 1 := by
      rw [charpoly_toLin']
      exact h
    have hkerT_finrank : Module.finrank K (LinearMap.ker T) = 1 := by
      have h1 : 1 ≤ Module.finrank K (φ.eigenspace μ) := by
        have hle : K ∙ v ≤ φ.eigenspace μ :=
          (Submodule.span_singleton_le_iff_mem _ _).mpr
            (Module.End.mem_eigenspace_iff.mpr (by simpa [φ] using hAv))
        simpa [finrank_span_singleton hv] using Submodule.finrank_mono hle
      have h2 : Module.finrank K (φ.eigenspace μ) ≤ 1 := by
        simpa [hmult] using LinearMap.finrank_eigenspace_le φ μ
      rw [hkerT_eq]
      omega
    have hrangeT_finrank :
        Module.finrank K (LinearMap.range T) = Module.finrank K (LinearMap.ker ψ) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker T
      rw [hkerT_finrank, Module.finrank_pi] at hrk
      omega
    have hT_eq : LinearMap.range T = LinearMap.ker ψ :=
      Submodule.eq_of_le_of_finrank_eq hT_le hrangeT_finrank
    obtain ⟨x, hx⟩ := hT_eq.symm.le (show v ∈ LinearMap.ker ψ from hzero)
    have hTv : T v = 0 := LinearMap.mem_ker.mp (hkerT_eq ▸
      Module.End.mem_eigenspace_iff.mpr (by simpa [φ] using hAv))
    have hx_gen : x ∈ φ.genEigenspace μ 2 := by
      rw [Module.End.mem_genEigenspace]
      refine ⟨2, le_rfl, ?_⟩
      change (T ^ 2) x = 0
      rw [sq, mul_apply_eq_comp, hx, hTv]
    have hv_gen : v ∈ φ.genEigenspace μ 2 := by
      rw [Module.End.mem_genEigenspace]
      exact ⟨2, le_rfl, by
        change (T ^ 2) v = 0
        rw [sq, mul_apply_eq_comp, hTv, map_zero]⟩
    have hlin : LinearIndependent K ![v, x] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hTc := congrArg T hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        map_zero, hTv, hx, smul_zero, zero_add] at hTc
      have hc1 : c 1 = 0 := by
        by_contra hne
        exact hv (smul_eq_zero_iff_right hne |>.mp hTc)
      have hc0 : c 0 = 0 := by
        rw [Fin.sum_univ_two, hc1, zero_smul, add_zero] at hc
        by_contra hne
        exact hv (smul_eq_zero_iff_right hne |>.mp hc)
      intro i
      fin_cases i <;> assumption
    have hspan_le : Submodule.span K (Set.range ![v, x]) ≤ φ.genEigenspace μ 2 :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> assumption)
    have htwo : 2 ≤ Module.finrank K (φ.genEigenspace μ 2) := by
      have hcard := finrank_span_eq_card hlin
      rw [Fintype.card_fin] at hcard
      exact le_of_eq_of_le hcard.symm (Submodule.finrank_mono hspan_le)
    have hle1 : Module.finrank K (φ.genEigenspace μ 2) ≤ 1 := by
      simpa [hmult] using LinearMap.finrank_genEigenspace_le φ μ 2
    omega
  refine ⟨(w₀ ⬝ᵥ v)⁻¹ • w₀, ?_, ?_⟩
  · rw [mulVec_smul, hAw₀, smul_comm]
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hwv]

end EigenvalueSimplicity

section RealDominant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma charpoly_map_ofReal_apply (A : Matrix ι ι ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom :=
  Matrix.charpoly_map A Complex.ofRealHom

private lemma rootMultiplicity_charpoly_map_ofReal (A : Matrix ι ι ℝ) (r : ℝ) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) =
      A.charpoly.rootMultiplicity r := by
  rw [charpoly_map_ofReal_apply]
  have hne : A.charpoly ≠ 0 := (charpoly_monic A).ne_zero
  have hneC : A.charpoly.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hne
  refine le_antisymm ?_ ?_
  · rw [Polynomial.le_rootMultiplicity_iff hne]
    have hdvd := Polynomial.pow_rootMultiplicity_dvd (A.charpoly.map Complex.ofRealHom) (r : ℂ)
    have hdvd' : Polynomial.map Complex.ofRealHom
        ((X - C r) ^ (A.charpoly.map Complex.ofRealHom).rootMultiplicity (r : ℂ)) ∣
        Polynomial.map Complex.ofRealHom A.charpoly := by
      simpa [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hdvd
    exact (Polynomial.map_dvd_map Complex.ofRealHom Complex.ofReal_injective
      ((Polynomial.monic_X_sub_C r).pow _)).mp hdvd'
  · rw [Polynomial.le_rootMultiplicity_iff hneC]
    have hdvd :=
      Polynomial.map_dvd Complex.ofRealHom (Polynomial.pow_rootMultiplicity_dvd A.charpoly r)
    simpa [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hdvd

private lemma charpoly_map_ofReal_ne_zero (A : Matrix ι ι ℝ) :
    (A.map Complex.ofReal).charpoly ≠ 0 :=
  (charpoly_monic _).ne_zero

/-- A real eigenvalue `r : ℝ` of `A : Matrix ι ι ℝ` is *modulus-dominant* if it is a root of
`A.charpoly` and every distinct complex eigenvalue `μ` satisfies `‖μ‖ < ‖(r : ℂ)‖`. -/
@[expose] def IsModulusDominantEigenvalue (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  A.charpoly.IsRoot r ∧ ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ → μ ≠ (r : ℂ) →
    ‖μ‖ < ‖(r : ℂ)‖

theorem isModulusDominantEigenvalue_def (A : Matrix ι ι ℝ) (r : ℝ) :
    A.IsModulusDominantEigenvalue r =
      (A.charpoly.IsRoot r ∧
        ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ →
          μ ≠ (r : ℂ) → ‖μ‖ < ‖(r : ℂ)‖) :=
  rfl

theorem isModulusDominantEigenvalue_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    A.IsModulusDominantEigenvalue r ↔
      A.charpoly.IsRoot r ∧
        ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.IsRoot μ →
          μ ≠ (r : ℂ) → ‖μ‖ < ‖(r : ℂ)‖ :=
  Iff.rfl

theorem IsModulusDominantEigenvalue.isRoot {A : Matrix ι ι ℝ} {r : ℝ}
    (h : A.IsModulusDominantEigenvalue r) : A.charpoly.IsRoot r :=
  h.1

theorem IsModulusDominantEigenvalue.norm_lt {A : Matrix ι ι ℝ} {r : ℝ}
    (h : A.IsModulusDominantEigenvalue r) {μ : ℂ}
    (hμ : (A.map Complex.ofReal).charpoly.IsRoot μ) (hne : μ ≠ (r : ℂ)) :
    ‖μ‖ < ‖(r : ℂ)‖ :=
  h.2 μ hμ hne

@[simp]
theorem isModulusDominantEigenvalue_transpose_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    Aᵀ.IsModulusDominantEigenvalue r ↔ A.IsModulusDominantEigenvalue r := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext; rfl
  simp only [isModulusDominantEigenvalue_iff, charpoly_transpose, hmap]

@[simp]
theorem isModulusDominantEigenvalue_conj_iff (M : (Matrix ι ι ℝ)ˣ) (A : Matrix ι ι ℝ) (r : ℝ) :
    (M.val * A * M.val⁻¹).IsModulusDominantEigenvalue r ↔
      A.IsModulusDominantEigenvalue r := by
  have hchar : ((M.val * A * M.val⁻¹).map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal_apply, charpoly_units_conj, ← charpoly_map_ofReal_apply]
  simp only [isModulusDominantEigenvalue_iff, charpoly_units_conj, hchar]

/-- A real matrix has at most one modulus-dominant real eigenvalue. -/
theorem eq_of_isModulusDominantEigenvalue {A : Matrix ι ι ℝ} {r₁ r₂ : ℝ}
    (h₁ : A.IsModulusDominantEigenvalue r₁) (h₂ : A.IsModulusDominantEigenvalue r₂) :
    r₁ = r₂ := by
  by_contra hne
  have hCne : (r₁ : ℂ) ≠ (r₂ : ℂ) := Complex.ofReal_injective.ne hne
  have hr₁C : (A.map Complex.ofReal).charpoly.IsRoot (r₁ : ℂ) :=
    charpoly_map_ofReal_apply A ▸ h₁.isRoot.map Complex.ofRealHom
  have hr₂C : (A.map Complex.ofReal).charpoly.IsRoot (r₂ : ℂ) :=
    charpoly_map_ofReal_apply A ▸ h₂.isRoot.map Complex.ofRealHom
  exact lt_asymm (h₁.norm_lt hr₂C hCne.symm) (h₂.norm_lt hr₁C hCne)

/-- A real eigenvalue `r : ℝ` of `A : Matrix ι ι ℝ` is *simple dominant* if `(r : ℂ)` is a unique
simple dominant root of `(A.map Complex.ofReal).charpoly`. -/
@[expose] def IsSimpleDominantEigenvalue (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  (A.map Complex.ofReal).charpoly.IsUniqueSimpleDominantRoot (r : ℂ)

theorem isSimpleDominantEigenvalue_def (A : Matrix ι ι ℝ) (r : ℝ) :
    A.IsSimpleDominantEigenvalue r =
      (A.map Complex.ofReal).charpoly.IsUniqueSimpleDominantRoot (r : ℂ) :=
  rfl

theorem isSimpleDominantEigenvalue_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    A.IsSimpleDominantEigenvalue r ↔
      (A.map Complex.ofReal).charpoly.IsUniqueSimpleDominantRoot (r : ℂ) :=
  Iff.rfl

/-- Characterization of `IsSimpleDominantEigenvalue` as simplicity plus modulus-dominance. -/
theorem isSimpleDominantEigenvalue_iff_isSimple_and_isModulusDominant (A : Matrix ι ι ℝ) (r : ℝ) :
    A.IsSimpleDominantEigenvalue r ↔
      A.IsSimpleCharpolyRoot r ∧ A.IsModulusDominantEigenvalue r := by
  rw [isSimpleDominantEigenvalue_iff, Polynomial.isUniqueSimpleDominantRoot_iff,
    isSimpleCharpolyRoot_iff, isModulusDominantEigenvalue_iff, rootMultiplicity_charpoly_map_ofReal]
  have hne : (A.map Complex.ofReal).charpoly ≠ 0 := charpoly_map_ofReal_ne_zero A
  constructor
  · rintro ⟨_, hmult, hdom⟩
    refine ⟨hmult, (Polynomial.rootMultiplicity_pos (charpoly_monic A).ne_zero).mp
      (hmult ▸ Nat.zero_lt_one), fun μ hμ hneμ ↦ ?_⟩
    exact hdom μ ((Polynomial.mem_rootSet_of_ne hne).mpr (by simpa [aeval_def] using hμ.eq_zero))
      hneμ
  · rintro ⟨hmult, _, hdom⟩
    refine ⟨hne, hmult, fun w hw hnew ↦ hdom w ?_ hnew⟩
    rw [Polynomial.mem_rootSet_of_ne hne] at hw
    simpa [Polynomial.IsRoot.def, aeval_def] using hw

theorem IsSimpleDominantEigenvalue.isSimpleCharpolyRoot {A : Matrix ι ι ℝ} {r : ℝ}
    (h : A.IsSimpleDominantEigenvalue r) : A.IsSimpleCharpolyRoot r :=
  ((isSimpleDominantEigenvalue_iff_isSimple_and_isModulusDominant A r).mp h).1

theorem IsSimpleDominantEigenvalue.isModulusDominantEigenvalue {A : Matrix ι ι ℝ} {r : ℝ}
    (h : A.IsSimpleDominantEigenvalue r) : A.IsModulusDominantEigenvalue r :=
  ((isSimpleDominantEigenvalue_iff_isSimple_and_isModulusDominant A r).mp h).2

theorem IsSimpleDominantEigenvalue.isUniqueSimpleDominantRoot {A : Matrix ι ι ℝ} {r : ℝ}
    (h : A.IsSimpleDominantEigenvalue r) :
    (A.map Complex.ofReal).charpoly.IsUniqueSimpleDominantRoot (r : ℂ) :=
  h

@[simp]
theorem isSimpleDominantEigenvalue_transpose_iff (A : Matrix ι ι ℝ) (r : ℝ) :
    Aᵀ.IsSimpleDominantEigenvalue r ↔ A.IsSimpleDominantEigenvalue r := by
  simp only [isSimpleDominantEigenvalue_iff_isSimple_and_isModulusDominant,
    isSimpleCharpolyRoot_transpose_iff, isModulusDominantEigenvalue_transpose_iff]

@[simp]
theorem isSimpleDominantEigenvalue_conj_iff (M : (Matrix ι ι ℝ)ˣ) (A : Matrix ι ι ℝ) (r : ℝ) :
    (M.val * A * M.val⁻¹).IsSimpleDominantEigenvalue r ↔ A.IsSimpleDominantEigenvalue r := by
  simp only [isSimpleDominantEigenvalue_iff_isSimple_and_isModulusDominant,
    isSimpleCharpolyRoot_conj_iff, isModulusDominantEigenvalue_conj_iff]

theorem eq_of_isSimpleDominantEigenvalue {A : Matrix ι ι ℝ} {r₁ r₂ : ℝ}
    (h₁ : A.IsSimpleDominantEigenvalue r₁) (h₂ : A.IsSimpleDominantEigenvalue r₂) :
    r₁ = r₂ :=
  eq_of_isModulusDominantEigenvalue h₁.isModulusDominantEigenvalue h₂.isModulusDominantEigenvalue

/-- If `r ≥ 0` is a modulus-dominant eigenvalue of `A : Matrix ι ι ℝ`, then `A.perronRoot = r`. -/
theorem IsModulusDominantEigenvalue.perronRoot_eq_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ} {r : ℝ}
    (h : A.IsModulusDominantEigenvalue r) (hr : 0 ≤ r) : A.perronRoot = r := by
  let B := A.map Complex.ofReal
  have hr_spec : (r : ℂ) ∈ spectrum ℂ B := by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal_apply]
    exact h.isRoot.map Complex.ofRealHom
  have hle : A.perronRoot ≤ r := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let ρnn : ℝ≥0 := ⟨r + ε, by linarith⟩
    have hBnn : ∀ μ ∈ spectrum ℂ B, ‖μ‖₊ < ρnn := by
      intro μ hμ
      rw [← NNReal.coe_lt_coe, coe_nnNorm]
      by_cases heq : μ = (r : ℂ)
      · subst heq
        rw [Complex.norm_real, Real.norm_of_nonneg hr]
        exact lt_add_of_pos_right r hε
      · have hlt := h.norm_lt (mem_spectrum_iff_isRoot_charpoly.mp hμ) heq
        rw [Complex.norm_real, Real.norm_of_nonneg hr] at hlt
        exact hlt.trans (lt_add_of_pos_right r hε)
    have hsrad : spectralRadius ℂ B < (ρnn : ℝ≥0∞) :=
      spectrum.spectralRadius_lt_of_forall_lt B hBnn
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hsrad
    exact (ENNReal.ofReal_lt_coe_iff (perronRoot_nonneg A)).mp hsrad
  have hge : r ≤ A.perronRoot := by
    by_contra hlt
    push Not at hlt
    have hg : gelfandRadius B < r := by
      rw [← perronRoot_eq_gelfandRadius A]
      exact hlt
    obtain ⟨r', hr'1, hr'2⟩ := exists_between hg
    have hr'nn : 0 ≤ r' := (gelfandRadius_nonneg B).trans hr'1.le
    obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B hr'1
    obtain ⟨z, hz0, hBz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hr_spec
    have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_pos : 0 < r := hr'nn.trans_lt hr'2
    have hpow_le (k : ℕ) : 1 ≤ C * (r' / r) ^ k := by
      have h1 : ‖(B ^ k) *ᵥ z‖ = r ^ k * ‖z‖ := by
        rw [pow_mulVec_eq_pow_smul hBz k, norm_smul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr]
      have h2 : ‖(B ^ k) *ᵥ z‖ ≤ ‖B ^ k‖ * ‖z‖ := Matrix.linfty_opNorm_mulVec _ _
      have h3 : r ^ k * ‖z‖ ≤ (C * r' ^ k) * ‖z‖ :=
        (h1 ▸ h2).trans (mul_le_mul_of_nonneg_right (hbound k) hz_norm.le)
      have h4 : r ^ k ≤ C * r' ^ k := le_of_mul_le_mul_right h3 hz_norm
      have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
      rw [div_pow, ← mul_div_assoc, one_le_div hrk_pos]
      simpa [mul_comm] using h4
    have htend : Tendsto (fun k : ℕ ↦ C * (r' / r) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr'nn hr_pos.le)
          ((div_lt_one hr_pos).mpr hr'2))
    have hge1 : 1 ≤ (0 : ℝ) := ge_of_tendsto' htend hpow_le
    linarith
  exact le_antisymm hle hge

/-- The maximum modulus among all complex eigenvalues of `A : Matrix ι ι ℝ` distinct from `r`,
or `0` if `A` has no other complex eigenvalues. -/
@[expose] noncomputable def subdominantEigenmodulus (A : Matrix ι ι ℝ) (r : ℝ) : ℝ :=
  (A.map Complex.ofReal).charpoly.subdominantNorm (r : ℂ)

theorem subdominantEigenmodulus_def (A : Matrix ι ι ℝ) (r : ℝ) :
    A.subdominantEigenmodulus r = (A.map Complex.ofReal).charpoly.subdominantNorm (r : ℂ) := rfl

theorem subdominantEigenmodulus_nonneg (A : Matrix ι ι ℝ) (r : ℝ) :
    0 ≤ A.subdominantEigenmodulus r :=
  Polynomial.subdominantNorm_nonneg _ _

/-- Every complex eigenvalue `μ ≠ (r : ℂ)` of `A` satisfies `‖μ‖ ≤ A.subdominantEigenmodulus r`. -/
theorem norm_le_subdominantEigenmodulus {A : Matrix ι ι ℝ} {r : ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (r : ℂ)) :
    ‖μ‖ ≤ A.subdominantEigenmodulus r := by
  refine Polynomial.norm_le_subdominantNorm ?_ hne
  rw [Polynomial.mem_rootSet_of_ne (charpoly_map_ofReal_ne_zero A)]
  simpa [aeval_def] using (mem_spectrum_iff_isRoot_charpoly.mp hμ).eq_zero

/-- Strict upper-bound characterization of `subdominantEigenmodulus` for positive thresholds. -/
theorem subdominantEigenmodulus_lt_iff {A : Matrix ι ι ℝ} {r ρ : ℝ} (hρ : 0 < ρ) :
    A.subdominantEigenmodulus r < ρ ↔
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → ‖μ‖ < ρ := by
  rw [subdominantEigenmodulus_def, Polynomial.subdominantNorm_lt_iff hρ]
  have hne : (A.map Complex.ofReal).charpoly ≠ 0 := charpoly_map_ofReal_ne_zero A
  constructor
  · intro h μ hμ hneμ
    refine h μ ?_ hneμ
    rw [Polynomial.mem_rootSet_of_ne hne]
    simpa [aeval_def] using (mem_spectrum_iff_isRoot_charpoly.mp hμ).eq_zero
  · intro h μ hμ hneμ
    refine h μ ?_ hneμ
    rw [Polynomial.mem_rootSet_of_ne hne] at hμ
    exact mem_spectrum_iff_isRoot_charpoly.mpr
      (by simpa [Polynomial.IsRoot.def, aeval_def] using hμ)

/-- For a positive simple dominant eigenvalue `r > 0`, the subdominant eigenmodulus is strictly less
than `r`. -/
theorem IsSimpleDominantEigenvalue.subdominantEigenmodulus_lt_of_pos {A : Matrix ι ι ℝ} {r : ℝ}
    (h : A.IsSimpleDominantEigenvalue r) (hr : 0 < r) :
    A.subdominantEigenmodulus r < r := by
  have hlt :=
    h.isUniqueSimpleDominantRoot.subdominantNorm_lt_norm (Complex.ofReal_ne_zero.mpr hr.ne')
  simpa [subdominantEigenmodulus_def, Real.norm_of_nonneg hr.le] using hlt

@[simp]
theorem subdominantEigenmodulus_transpose (A : Matrix ι ι ℝ) (r : ℝ) :
    Aᵀ.subdominantEigenmodulus r = A.subdominantEigenmodulus r := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext; rfl
  simp only [subdominantEigenmodulus_def, hmap, charpoly_transpose]

@[simp]
theorem subdominantEigenmodulus_conj (M : (Matrix ι ι ℝ)ˣ) (A : Matrix ι ι ℝ) (r : ℝ) :
    (M.val * A * M.val⁻¹).subdominantEigenmodulus r = A.subdominantEigenmodulus r := by
  have hchar : ((M.val * A * M.val⁻¹).map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal_apply, charpoly_units_conj, ← charpoly_map_ofReal_apply]
  simp only [subdominantEigenmodulus_def, hchar]

end RealDominant

/-! ### 2. Strong Perron–Frobenius property -/

section StrongPF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` has the *strong Perron–Frobenius property* (following Noutsos 2006)
if it has a simple positive dominant eigenvalue `τ > 0` admitting an entrywise strictly positive
right eigenvector `v`. -/
@[expose] def HasStrongPerronFrobenius (A : Matrix ι ι ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ A.IsSimpleDominantEigenvalue τ ∧
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = τ • v

theorem hasStrongPerronFrobenius_def (A : Matrix ι ι ℝ) :
    A.HasStrongPerronFrobenius =
      (∃ τ : ℝ, 0 < τ ∧ A.IsSimpleDominantEigenvalue τ ∧
        ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = τ • v) :=
  rfl

theorem hasStrongPerronFrobenius_iff (A : Matrix ι ι ℝ) :
    A.HasStrongPerronFrobenius ↔
      ∃ τ : ℝ, 0 < τ ∧ A.IsSimpleDominantEigenvalue τ ∧
        ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = τ • v :=
  Iff.rfl

/-- Any matrix with the strong Perron–Frobenius property has a nonempty index type. -/
theorem HasStrongPerronFrobenius.nonempty {A : Matrix ι ι ℝ} (h : A.HasStrongPerronFrobenius) :
    Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  obtain ⟨τ, _, hdom, _⟩ := h
  have hroot := hdom.isModulusDominantEigenvalue.isRoot
  rw [Matrix.charpoly, Matrix.det_isEmpty] at hroot
  simp at hroot

/-- Any positive simple dominant eigenvalue equals `A.perronRoot`. -/
theorem IsSimpleDominantEigenvalue.eq_perronRoot [Nonempty ι] {A : Matrix ι ι ℝ} {τ : ℝ}
    (hdom : A.IsSimpleDominantEigenvalue τ) (hτ_pos : 0 < τ) : τ = A.perronRoot :=
  (hdom.isModulusDominantEigenvalue.perronRoot_eq_of_nonneg hτ_pos.le).symm

/-- Any witnessing simple dominant positive eigenvalue equals `A.perronRoot`. -/
theorem HasStrongPerronFrobenius.eq_perronRoot [Nonempty ι] {A : Matrix ι ι ℝ} {τ : ℝ}
    (hτ_pos : 0 < τ) (hdom : A.IsSimpleDominantEigenvalue τ) : τ = A.perronRoot :=
  hdom.eq_perronRoot hτ_pos

/-- For a matrix with `HasStrongPerronFrobenius`, `A.perronRoot` is strictly positive. -/
theorem HasStrongPerronFrobenius.perronRoot_pos {A : Matrix ι ι ℝ}
    (h : A.HasStrongPerronFrobenius) : 0 < A.perronRoot := by
  have : Nonempty ι := h.nonempty
  obtain ⟨τ, hτ, hdom, _⟩ := h
  rwa [← hdom.eq_perronRoot hτ]

/-- Extract canonical Perron root `τ = A.perronRoot > 0`, strictly positive right eigenvector `v`,
and dual left eigenvector `w` normalized by `w ⬝ᵥ v = 1` from `HasStrongPerronFrobenius`. -/
theorem HasStrongPerronFrobenius.exists_normalized_eigenvectors {A : Matrix ι ι ℝ}
    (h : A.HasStrongPerronFrobenius) :
    ∃ τ : ℝ, 0 < τ ∧ τ = A.perronRoot ∧ A.IsSimpleDominantEigenvalue τ ∧
      ∃ v w : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = τ • v ∧ Aᵀ *ᵥ w = τ • w ∧ w ⬝ᵥ v = 1 := by
  have : Nonempty ι := h.nonempty
  obtain ⟨i₀⟩ := h.nonempty
  obtain ⟨τ, hτ, hdom, v, hv, hAv⟩ := h
  have hv0 : v ≠ 0 := fun hv0 ↦ (hv i₀).ne' (congrFun hv0 i₀)
  obtain ⟨w, hAw, hwv⟩ :=
    hdom.isSimpleCharpolyRoot.exists_dual_eigenvector_dotProduct_eq_one hv0 hAv
  exact ⟨τ, hτ, hdom.eq_perronRoot hτ, hdom, v, w, hv, hAv, hAw, hwv⟩

/-- The strong Perron–Frobenius property is preserved under conjugation `M.val * A * M.val⁻¹` by
any invertible matrix `M` with nonnegative entries. -/
theorem HasStrongPerronFrobenius.conj_of_isUnit_nonneg {A : Matrix ι ι ℝ}
    (hA : A.HasStrongPerronFrobenius) (M : (Matrix ι ι ℝ)ˣ) (hM : ∀ i j, 0 ≤ M.val i j) :
    (M.val * A * M.val⁻¹).HasStrongPerronFrobenius := by
  obtain ⟨τ, hτ, hdom, v, hv, hAv⟩ := hA
  have hv' : ∀ i, 0 < (M.val *ᵥ v) i := fun i ↦ by
    have hrow : ∃ j, M.val i j ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have h1 : (M.val * M.val⁻¹) i i = 1 := by simp
      have h0 : (M.val * M.val⁻¹) i i = 0 := by simp [Matrix.mul_apply, hzero]
      linarith
    obtain ⟨j, hj⟩ := hrow
    have hpos : 0 < M.val i j := lt_of_le_of_ne (hM i j) hj.symm
    exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (hM i l) (hv l).le)
      ⟨j, Finset.mem_univ j, mul_pos hpos (hv j)⟩
  refine ⟨τ, hτ, (isSimpleDominantEigenvalue_conj_iff M A τ).mpr hdom, M.val *ᵥ v, hv', ?_⟩
  calc (M.val * A * M.val⁻¹) *ᵥ (M.val *ᵥ v)
      = (M.val * A * (M.val⁻¹ * M.val)) *ᵥ v := by simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = (M.val * A) *ᵥ v := by simp
    _ = M.val *ᵥ (A *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = τ • (M.val *ᵥ v) := by rw [hAv, mulVec_smul]

/-- A cyclic vector `x₀` for `Matrix.toLin' A` cannot be orthogonal to any nonzero left eigenvector
`w` of `A`. -/
theorem dotProduct_ne_zero_of_isCyclicVector {K : Type*} [Field K] {A : Matrix ι ι K} {τ : K}
    {w x₀ : ι → K} (hcyc : Module.End.IsCyclicVector (Matrix.toLin' A) x₀) (hw : w ≠ 0)
    (hAw : Aᵀ *ᵥ w = τ • w) : w ⬝ᵥ x₀ ≠ 0 := by
  intro hzero
  have hpow (k : ℕ) : w ⬝ᵥ ((A ^ k) *ᵥ x₀) = 0 := by
    have hwT : w ᵥ* (A ^ k) = τ ^ k • w := by
      rw [← mulVec_transpose, transpose_pow]
      exact pow_mulVec_eq_pow_smul hAw k
    rw [dotProduct_mulVec, hwT, smul_dotProduct, smul_eq_mul, hzero, mul_zero]
  have hlin (y : ι → K) : w ⬝ᵥ y = 0 := by
    have hy : y ∈ LinearMap.range (Module.End.krylovEval (Matrix.toLin' A) x₀) := by
      rw [Module.End.range_krylovEval, hcyc.krylovSubmodule_eq_top]
      exact Submodule.mem_top
    obtain ⟨p, rfl⟩ := hy
    rw [Module.End.krylovEval_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      LinearMap.coe_sum, Finset.sum_apply, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_apply_eq_comp, Module.algebraMap_end_apply, dotProduct_smul]
    have hmat : ((Matrix.toLin' A) ^ k) x₀ = (A ^ k) *ᵥ x₀ := by
      rw [← Matrix.toLin'_pow, Matrix.toLin'_apply]
    rw [hmat, hpow k, smul_zero]
  apply hw
  ext i
  simpa [dotProduct_single] using hlin (Pi.single i 1)

end StrongPF

/-! ### 3. Spectral deflation and exponential convergence -/

section Deflation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma map_ofReal_pow_eq (B : Matrix ι ι ℝ) (k : ℕ) :
    (B.map Complex.ofReal) ^ k = (B ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma linfty_opNorm_real_eq_map_ofReal (B : Matrix ι ι ℝ) :
    ‖B‖ = ‖B.map Complex.ofReal‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext; simp [coe_nnNorm]

/-- **Spectral deflation for simple dominant eigenvalues**: for any real matrix `A` with a simple
positive dominant eigenvalue `τ > 0` and dual right/left eigenvectors `v, w` (`w ⬝ᵥ v = 1`),
every nonzero complex eigenvalue `μ` of `Q = τ⁻¹ • A - vecMulVec v w` gives an eigenvalue
`τ * μ ≠ τ` of `A`, hence `perronRoot Q < ρ` whenever `subdominantEigenmodulus A τ < τ * ρ`. -/
theorem IsSimpleDominantEigenvalue.perronRoot_deflation_lt_of_lt [Nonempty ι] {A : Matrix ι ι ℝ}
    {τ ρ : ℝ} (hdom : A.IsSimpleDominantEigenvalue τ) (hτ : 0 < τ) (hρ : 0 < ρ)
    {v w : ι → ℝ} (hv0 : v ≠ 0) (hAv : A *ᵥ v = τ • v) (hAw : Aᵀ *ᵥ w = τ • w)
    (hwv : w ⬝ᵥ v = 1) (hsub : A.subdominantEigenmodulus τ < τ * ρ) :
    perronRoot (τ⁻¹ • A - vecMulVec v w) < ρ := by
  set P := vecMulVec v w
  set Q := τ⁻¹ • A - P
  have hQ_spec : ∀ μ ∈ spectrum ℂ (Q.map Complex.ofReal), ‖μ‖ < ρ := by
    intro μ hμ
    by_cases hμ0 : μ = 0
    · simpa [hμ0] using hρ
    · obtain ⟨z, hz, hQz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have hPQ : P * Q = 0 := vecMulVec_mul_sub_vecMulVec hτ.ne' hAw hwv
      have hPQ_map : P.map Complex.ofReal * Q.map Complex.ofReal = 0 := by
        ext i j; simpa [Matrix.mul_apply] using congrArg Complex.ofReal (congrFun₂ hPQ i j)
      have hPz : P.map Complex.ofReal *ᵥ z = 0 := by
        have hmul : P.map Complex.ofReal *ᵥ (Q.map Complex.ofReal *ᵥ z) = 0 := by
          rw [mulVec_mulVec, hPQ_map, zero_mulVec]
        rw [hQz, mulVec_smul, smul_eq_zero] at hmul
        exact hmul.resolve_left hμ0
      have hrA_z : (τ⁻¹ • A).map Complex.ofReal *ᵥ z = μ • z := by
        have hadd : (τ⁻¹ • A).map Complex.ofReal =
            Q.map Complex.ofReal + P.map Complex.ofReal := by
          ext i j; simp [Q]
        rw [hadd, add_mulVec, hQz, hPz, add_zero]
      have hAz : A.map Complex.ofReal *ᵥ z = ((τ : ℂ) * μ) • z := by
        have hsmul : (τ⁻¹ • A).map Complex.ofReal = ((τ : ℂ)⁻¹) • A.map Complex.ofReal := by
          ext i j; simp
        rw [hsmul, smul_mulVec] at hrA_z
        have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
        simpa [smul_smul, mul_inv_cancel₀ hτC] using congrArg ((τ : ℂ) • ·) hrA_z
      have hmem : (τ : ℂ) * μ ∈ spectrum ℂ (A.map Complex.ofReal) :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩
      have hne : (τ : ℂ) * μ ≠ (τ : ℂ) := by
        intro heq; rw [heq] at hAz
        have hsim : (A.map Complex.ofReal).IsSimpleCharpolyRoot (τ : ℂ) := by
          rw [isSimpleCharpolyRoot_iff, rootMultiplicity_charpoly_map_ofReal]
          exact hdom.isSimpleCharpolyRoot
        have hvC0 : (fun i ↦ (v i : ℂ)) ≠ 0 := fun h0 ↦ hv0 (funext fun i ↦
          Complex.ofReal_injective (congrFun h0 i))
        have hAvC : A.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) =
            (τ : ℂ) • (fun i ↦ (v i : ℂ)) := by
          ext i; simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
        obtain ⟨c, rfl⟩ := hsim.exists_eq_smul_of_mulVec_eq_smul hvC0 hAvC hAz
        have hPv_real : P *ᵥ v = v := by simp [P, vecMulVec_mulVec, hwv]
        have hPv : P.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) = fun i ↦ (v i : ℂ) := by
          ext i; simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hPv_real i)
        rw [mulVec_smul, hPv] at hPz; exact hz hPz
      have hlt : ‖(τ : ℂ) * μ‖ < τ * ρ := (norm_le_subdominantEigenmodulus hmem hne).trans_lt hsub
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le] at hlt
      exact lt_of_mul_lt_mul_left hlt hτ.le
  let ρnn : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hQnn : ∀ μ ∈ spectrum ℂ (Q.map Complex.ofReal), ‖μ‖₊ < ρnn := fun μ hμ ↦ by
    rw [← NNReal.coe_lt_coe, coe_nnNorm]; exact hQ_spec μ hμ
  have hsrad : spectralRadius ℂ (Q.map Complex.ofReal) < (ρnn : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt (Q.map Complex.ofReal) hQnn
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot Q] at hsrad
  exact (ENNReal.ofReal_lt_coe_iff (perronRoot_nonneg Q)).mp hsrad

/-- **Sharp-rate geometric convergence for strong Perron–Frobenius matrices**: for any matrix
`A` satisfying `HasStrongPerronFrobenius` and any decay rate `ρ > A.subdominantEigenmodulus τ / τ`,
`(τ⁻¹ • A) ^ k` converges to the rank-one spectral projection `vecMulVec v w` at rate `O(ρ ^ k)`. -/
theorem HasStrongPerronFrobenius.exists_norm_pow_smul_sub_vecMulVec_le {A : Matrix ι ι ℝ}
    (hA : A.HasStrongPerronFrobenius) {τ ρ : ℝ} (hτ : 0 < τ)
    (hdom : A.IsSimpleDominantEigenvalue τ) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = τ • v) (hAw : Aᵀ *ᵥ w = τ • w) (hwv : w ⬝ᵥ v = 1)
    (hρ : A.subdominantEigenmodulus τ / τ < ρ) :
    ∃ C > 0, ∀ k ≥ 1,
      ‖(τ⁻¹ • A) ^ k - vecMulVec v w‖ ≤ C * ρ ^ k ∧
        ∀ i j, |((τ⁻¹ • A) ^ k) i j - vecMulVec v w i j| ≤ C * ρ ^ k := by
  have : Nonempty ι := hA.nonempty
  obtain ⟨i₀⟩ := hA.nonempty
  have hv0 : v ≠ 0 := fun h0 ↦ (hv i₀).ne' (congrFun h0 i₀)
  have hρ_pos : 0 < ρ := (div_nonneg (subdominantEigenmodulus_nonneg A τ) hτ.le).trans_lt hρ
  have hsub : A.subdominantEigenmodulus τ < τ * ρ := (div_lt_iff₀' hτ).mp hρ
  set P := vecMulVec v w
  set Q := τ⁻¹ • A - P
  have hg_lt : gelfandRadius (Q.map Complex.ofReal) < ρ := by
    rw [← perronRoot_eq_gelfandRadius Q]
    exact hdom.perronRoot_deflation_lt_of_lt hτ hρ_pos hv0 hAv hAw hwv hsub
  obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (Q.map Complex.ofReal) hg_lt
  refine ⟨C, hC, fun k hk ↦ ?_⟩
  have hsubpow : (τ⁻¹ • A) ^ k - P = Q ^ k := by
    rw [pow_smul_eq_add_pow_sub_vecMulVec hτ.ne' hAv hAw hwv hk, add_sub_cancel_left]
  have hop : ‖(τ⁻¹ • A) ^ k - P‖ ≤ C * ρ ^ k := by
    rw [hsubpow, linfty_opNorm_real_eq_map_ofReal, ← map_ofReal_pow_eq]; exact hbound k
  refine ⟨hop, fun i j ↦ ?_⟩
  calc |((τ⁻¹ • A) ^ k) i j - P i j|
      = ‖((τ⁻¹ • A) ^ k - P) i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(τ⁻¹ • A) ^ k - P‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
    _ ≤ C * ρ ^ k := hop

/-- Vector-orbit geometric convergence: for any vector `x₀` and
`ρ > subdominantEigenmodulus A τ / τ`, the normalized iterates `τ⁻¹ ^ k • (A ^ k *ᵥ x₀)` converge
to `(w ⬝ᵥ x₀) • v` at rate `O(ρ ^ k)`. -/
theorem HasStrongPerronFrobenius.exists_norm_pow_smul_mulVec_sub_le {A : Matrix ι ι ℝ}
    (hA : A.HasStrongPerronFrobenius) {τ ρ : ℝ} (hτ : 0 < τ)
    (hdom : A.IsSimpleDominantEigenvalue τ) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = τ • v) (hAw : Aᵀ *ᵥ w = τ • w) (hwv : w ⬝ᵥ v = 1)
    (hρ : A.subdominantEigenmodulus τ / τ < ρ) (x₀ : ι → ℝ) :
    ∃ C > 0, ∀ k ≥ 1, ∀ i : ι,
      |τ⁻¹ ^ k * (A ^ k *ᵥ x₀) i - (w ⬝ᵥ x₀) * v i| ≤ C * ρ ^ k := by
  have : Nonempty ι := hA.nonempty
  obtain ⟨C₁, hC₁, hbound⟩ := hA.exists_norm_pow_smul_sub_vecMulVec_le hτ hdom hv hAv hAw hwv hρ
  set M : ℝ := (∑ j, |x₀ j|) + 1
  have hM : 0 < M := by positivity
  refine ⟨C₁ * M, mul_pos hC₁ hM, fun k hk i ↦ ?_⟩
  have hdiff : τ⁻¹ ^ k * (A ^ k *ᵥ x₀) i - (w ⬝ᵥ x₀) * v i =
      (((τ⁻¹ • A) ^ k - vecMulVec v w) *ᵥ x₀) i := by
    rw [sub_mulVec, Pi.sub_apply, smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      vecMulVec_mulVec]
    simp only [Pi.smul_apply, op_smul_eq_smul, smul_eq_mul]
  rw [hdiff, mulVec, dotProduct]
  calc |∑ j, (((τ⁻¹ • A) ^ k) i j - vecMulVec v w i j) * x₀ j|
      ≤ ∑ j, |(((τ⁻¹ • A) ^ k) i j - vecMulVec v w i j) * x₀ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |((τ⁻¹ • A) ^ k) i j - vecMulVec v w i j| * |x₀ j| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ j, (C₁ * ρ ^ k) * |x₀ j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right ((hbound k hk).2 i j) (abs_nonneg _)
    _ = (C₁ * ρ ^ k) * ∑ j, |x₀ j| := (Finset.mul_sum _ _ _).symm
    _ ≤ (C₁ * ρ ^ k) * M := mul_le_mul_of_nonneg_left (by linarith) (by
        have hρ_pos : 0 < ρ :=
          (div_nonneg (subdominantEigenmodulus_nonneg A τ) hτ.le).trans_lt hρ
        exact mul_nonneg hC₁.le (pow_nonneg hρ_pos.le k))
    _ = (C₁ * M) * ρ ^ k := by ring

end Deflation

/-! ### 4. Primitivity implies strong Perron–Frobenius, monotonicity, and row/column bounds -/

section PrimitivityAndBounds

variable {ι : Type*} [Fintype ι]

/-- Every primitive real matrix on a nonempty finite index type has the strong Perron–Frobenius
property. -/
theorem IsPrimitive.hasStrongPerronFrobenius [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsPrimitive) : A.HasStrongPerronFrobenius := by
  obtain ⟨r, hr, hreq, v, _, hv, _, hAv, _, _⟩ :=
    hA.isIrreducible.exists_normalized_perron_eigenvectors
  subst hreq
  refine ⟨A.perronRoot, hr, ?_, v, hv, hAv⟩
  rw [isSimpleDominantEigenvalue_iff_isSimple_and_isModulusDominant, isSimpleCharpolyRoot_iff,
    isModulusDominantEigenvalue_iff]
  refine ⟨hA.isIrreducible.rootMultiplicity_charpoly_eq_one hv hAv,
    (Polynomial.rootMultiplicity_pos (charpoly_monic A).ne_zero).mp
      ((hA.isIrreducible.rootMultiplicity_charpoly_eq_one hv hAv) ▸ Nat.zero_lt_one),
    fun μ hμ hne ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact hA.norm_lt_of_mem_spectrum hv hAv (mem_spectrum_iff_isRoot_charpoly.mpr hμ) hne

/-- Entrywise increasing a primitive matrix preserves primitivity over any linearly ordered strict
ring. -/
theorem IsPrimitive.mono [DecidableEq ι] {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {A B : Matrix ι ι R} (hAB : ∀ i j, A i j ≤ B i j)
    (hA : A.IsPrimitive) : B.IsPrimitive := by
  obtain ⟨hAnn, k, hk, hpos⟩ := hA
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ (hAnn i j).trans (hAB i j)
  have hpow : ∀ m : ℕ, ∀ i j, (A ^ m) i j ≤ (B ^ m) i j := by
    intro m
    induction m with
    | zero => intro i j; exact le_rfl
    | succ m ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun l _ ↦ mul_le_mul (ih i l) (hAB l j) (hAnn l j)
        (pow_apply_nonneg hBnn m i l)
  exact ⟨hBnn, k, hk, fun i j ↦ (hpos i j).trans_le (hpow k i j)⟩

/-- For any entrywise nonnegative real matrix `A`, `A.perronRoot` is at most the maximum row
sum. -/
theorem perronRoot_le_max_rowSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.perronRoot ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) := by
  classical
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j)
  have hlt := perronRoot_lt_of_pow_rowSum_lt hA Nat.one_pos (M := M + ε) fun i ↦ by
    rw [pow_one]
    exact (Finset.le_sup' (fun j ↦ ∑ l, A j l) (Finset.mem_univ i)).trans_lt
      (lt_add_of_pos_right M hε)
  simpa using hlt

private lemma perronRoot_transpose_le [Nonempty ι] (A : Matrix ι ι ℝ) :
    perronRoot Aᵀ ≤ perronRoot A := by
  classical
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let ρnn : ℝ≥0 := ⟨perronRoot A + ε, by linarith [perronRoot_nonneg A]⟩
  have hBnn : ∀ μ ∈ spectrum ℂ (Aᵀ.map Complex.ofReal), ‖μ‖₊ < ρnn := by
    intro μ hμ
    have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
    have hμA : μ ∈ spectrum ℂ (A.map Complex.ofReal) := by
      rw [mem_spectrum_iff_isRoot_charpoly, hmap, charpoly_transpose] at hμ
      exact mem_spectrum_iff_isRoot_charpoly.mpr hμ
    have hle_spec : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius, quasispectrum_eq_spectrum_union_zero]
      exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (A.map Complex.ofReal) ∪ {0}) ↦
        (‖z‖₊ : ℝ≥0∞)) μ (Set.mem_union_left _ hμA)
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hle_spec
    have hnorm_le : ‖μ‖ ≤ perronRoot A := NNReal.coe_le_coe.mp (ENNReal.coe_le_coe.mp
      (hle_spec.trans_eq (ENNReal.ofReal_eq_coe_nnreal (perronRoot_nonneg A))))
    rw [← NNReal.coe_lt_coe, coe_nnNorm]
    exact hnorm_le.trans_lt (lt_add_of_pos_right _ hε)
  have hsrad : spectralRadius ℂ (Aᵀ.map Complex.ofReal) < (ρnn : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt (Aᵀ.map Complex.ofReal) hBnn
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot Aᵀ] at hsrad
  exact (ENNReal.ofReal_lt_coe_iff (perronRoot_nonneg Aᵀ)).mp hsrad

private lemma perronRoot_transpose_eq [Nonempty ι] (A : Matrix ι ι ℝ) :
    perronRoot Aᵀ = perronRoot A :=
  le_antisymm (perronRoot_transpose_le A) (by simpa using perronRoot_transpose_le Aᵀ)

/-- For any entrywise nonnegative real matrix `A`, `A.perronRoot` is at most the maximum column
sum. -/
theorem perronRoot_le_max_colSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.perronRoot ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, A i j) := by
  rw [← perronRoot_transpose_eq]
  exact perronRoot_le_max_rowSum fun i j ↦ hA j i

/-- For any entrywise nonnegative real matrix `A`, the minimum row sum is at most
`A.perronRoot`. -/
theorem min_rowSum_le_perronRoot [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) ≤ A.perronRoot := by
  set c := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j)
  have hc_nn : 0 ≤ c := (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hA i j
  exact le_perronRoot_of_le_rowSum hA hc_nn fun i ↦ Finset.inf'_le (fun j ↦ ∑ l, A j l)
    (Finset.mem_univ i)

/-- For any entrywise nonnegative real matrix `A`, the minimum column sum is at most
`A.perronRoot`. -/
theorem min_colSum_le_perronRoot [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i, A i j) ≤ A.perronRoot := by
  rw [← perronRoot_transpose_eq]
  exact min_rowSum_le_perronRoot fun i j ↦ hA j i

end PrimitivityAndBounds

/-! ### 5. Support digraph monotonicity, aperiodicity, and Varga's primitivity criterion -/

section VargaPrimitivity

/-- Entrywise domination preserves support-digraph arcs. -/
theorem supportDigraph_mono {ι R : Type*} [Zero R] [Preorder R] {A B : Matrix ι ι R}
    (hAB : ∀ i j, A i j ≤ B i j) : A.supportDigraph ≤ B.supportDigraph :=
  fun _ _ hij ↦ lt_of_lt_of_le hij (hAB _ _)

end VargaPrimitivity

end Matrix

namespace Digraph

/-- A directed graph `D` is *aperiodic* if the greatest common divisor of the lengths of its
directed cycles equals `1`. -/
@[expose] def IsAperiodic {V : Type*} (D : Digraph V) : Prop :=
  Nat.setGcd {k : ℕ | ∃ C : List V, D.IsDirectedCycle C ∧ C.length = k} = 1

theorem isAperiodic_def {V : Type*} (D : Digraph V) :
    D.IsAperiodic =
      (Nat.setGcd {k : ℕ | ∃ C : List V, D.IsDirectedCycle C ∧ C.length = k} = 1) :=
  rfl

theorem isAperiodic_iff {V : Type*} (D : Digraph V) :
    D.IsAperiodic ↔
      Nat.setGcd {k : ℕ | ∃ C : List V, D.IsDirectedCycle C ∧ C.length = k} = 1 :=
  Iff.rfl

private lemma isDirectedCycle_reverse_iff {V : Type*} {D : Digraph V} {C : List V} :
    D.reverse.IsDirectedCycle C.reverse ↔ D.IsDirectedCycle C := by
  constructor
  · intro h
    rw [Digraph.isDirectedCycle_iff] at h ⊢
    obtain ⟨hne, hnodup, hchain, hadj⟩ := h
    have hCne : C ≠ [] := List.reverse_ne_nil_iff.mp hne
    refine ⟨hCne, List.nodup_reverse.mp hnodup, ?_, ?_⟩
    · rw [← List.reverse_reverse C]; exact List.isChain_reverse.mpr hchain
    · rw [List.head_reverse hne, List.getLast_reverse hne] at hadj; exact hadj
  · intro h
    rw [Digraph.isDirectedCycle_iff] at h ⊢
    obtain ⟨hne, hnodup, hchain, hadj⟩ := h
    have hRne : C.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
    refine ⟨hRne, List.nodup_reverse.mpr hnodup, List.isChain_reverse.mpr hchain, ?_⟩
    rw [List.getLast_reverse hRne, List.head_reverse hRne]; exact hadj

@[simp]
theorem isAperiodic_reverse_iff {V : Type*} (D : Digraph V) :
    D.reverse.IsAperiodic ↔ D.IsAperiodic := by
  rw [isAperiodic_iff, isAperiodic_iff]
  refine iff_of_eq (congrArg (fun S ↦ Nat.setGcd S = 1) ?_)
  ext k
  constructor
  · rintro ⟨C, hC, rfl⟩
    have hC' : D.reverse.IsDirectedCycle C.reverse.reverse := by simpa using hC
    exact ⟨C.reverse, isDirectedCycle_reverse_iff.mp hC', by simp⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C.reverse, isDirectedCycle_reverse_iff.mpr hC, by simp⟩

theorem IsAperiodic.reverse {V : Type*} {D : Digraph V} (h : D.IsAperiodic) :
    D.reverse.IsAperiodic :=
  (isAperiodic_reverse_iff D).mpr h

theorem IsAperiodic.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsAperiodic) :
    D₂.IsAperiodic := by
  rw [isAperiodic_iff] at h ⊢
  refine Nat.dvd_one.mp ?_
  rw [← h]
  exact Nat.setGcd_mono fun k ⟨C, hC, hk⟩ ↦ ⟨C, hC.mono hle, hk⟩

theorem not_isAperiodic_bot (V : Type*) : ¬ (⊥ : Digraph V).IsAperiodic := by
  rw [isAperiodic_iff]
  have hS : {k : ℕ | ∃ C : List V, (⊥ : Digraph V).IsDirectedCycle C ∧ C.length = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro C hC _; exact hC.adj_getLast_head
  rw [hS]; simp [Nat.setGcd]

theorem isAperiodic_of_exists_loop {V : Type*} {D : Digraph V} {v : V} (hv : D.Adj v v) :
    D.IsAperiodic := by
  rw [isAperiodic_iff]
  refine Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem ⟨[v], ?_, rfl⟩)
  rw [Digraph.isDirectedCycle_iff]
  exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton _, hv⟩

theorem isAperiodic_top_of_nonempty {V : Type*} [Nonempty V] :
    (⊤ : Digraph V).IsAperiodic :=
  let ⟨v⟩ := ‹Nonempty V›
  isAperiodic_of_exists_loop (D := ⊤) (v := v) trivial

end Digraph

namespace Matrix

section VargaProof

private lemma exists_append_cons_of_not_nodup {α : Type*} :
    ∀ {L : List α}, ¬ L.Nodup → ∃ as x bs cs, L = as ++ x :: bs ++ x :: cs
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons, not_and_or, not_not] at h
    rcases h with ha | ht
    · obtain ⟨bs, cs, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, bs, cs, rfl⟩
    · obtain ⟨as, x, bs, cs, rfl⟩ := exists_append_cons_of_not_nodup ht
      exact ⟨a :: as, x, bs, cs, rfl⟩

private lemma closed_walk_length_dvd_cycle_gcd {ι : Type*} {D : Digraph ι} :
    ∀ k : ℕ, ∀ C : List ι, C.length = k → C ≠ [] → C.IsChain D.Adj →
      (hC : C ≠ []) → D.Adj (C.getLast hC) (C.head hC) →
      Nat.setGcd {m : ℕ | ∃ C₀ : List ι, D.IsDirectedCycle C₀ ∧ C₀.length = m} ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro C hk hne hchain hne' hadj
    by_cases hnd : C.Nodup
    · subst hk
      exact Nat.setGcd_dvd_of_mem ⟨C, (Digraph.isDirectedCycle_iff).mpr
        ⟨hne, hnd, hchain, hadj⟩, rfl⟩
    · obtain ⟨as, x, bs, cs, rfl⟩ := exists_append_cons_of_not_nodup hnd
      let C₁ : List ι := x :: bs
      let C₂ : List ι := as ++ x :: cs
      have hC₁_ne : C₁ ≠ [] := List.cons_ne_nil x bs
      have hC₂_ne : C₂ ≠ [] := List.append_ne_nil_of_right_ne_nil as (List.cons_ne_nil x cs)
      have hlen_sum : C₁.length + C₂.length = (as ++ x :: bs ++ x :: cs).length := by
        simp [C₁, C₂]; omega
      have hC₁_lt : C₁.length < k := by rw [← hk]; simp [C₁]; omega
      have hC₂_lt : C₂.length < k := by rw [← hk]; simp [C₂]
      have hC₁_chain : C₁.IsChain D.Adj :=
        hchain.infix ⟨as, x :: cs, by simp [C₁, List.append_assoc]⟩
      have hC₁_adj : D.Adj (C₁.getLast hC₁_ne) (C₁.head hC₁_ne) := by
        have hinf : [C₁.getLast hC₁_ne, x] <:+: (as ++ x :: bs ++ x :: cs) := by
          refine ⟨as ++ C₁.dropLast, cs, ?_⟩
          have heq : C₁.dropLast ++ [C₁.getLast hC₁_ne] = x :: bs :=
            List.dropLast_append_getLast hC₁_ne
          calc as ++ C₁.dropLast ++ [C₁.getLast hC₁_ne, x] ++ cs
              = as ++ (C₁.dropLast ++ [C₁.getLast hC₁_ne]) ++ x :: cs := by simp [List.append_assoc]
            _ = as ++ (x :: bs) ++ x :: cs := by rw [heq]
            _ = as ++ x :: bs ++ x :: cs := by simp [List.append_assoc]
        exact (List.isChain_cons_cons.mp (hchain.infix hinf)).1
      have hC₂_chain : C₂.IsChain D.Adj := by
        have hc1 : (as ++ [x]).IsChain D.Adj :=
          hchain.prefix ⟨bs ++ x :: cs, by simp [List.append_assoc]⟩
        have hc2 : (x :: cs).IsChain D.Adj :=
          hchain.suffix ⟨as ++ x :: bs, by simp [List.append_assoc]⟩
        simpa [C₂] using hc1.append_overlap hc2 (List.cons_ne_nil x [])
      have hC₂_adj : D.Adj (C₂.getLast hC₂_ne) (C₂.head hC₂_ne) := by
        have hhead : C₂.head hC₂_ne = (as ++ x :: bs ++ x :: cs).head hne := by
          cases as <;> simp [C₂]
        have hlast : C₂.getLast hC₂_ne = (as ++ x :: bs ++ x :: cs).getLast hne := by
          cases cs with
          | nil =>
            have hl1 : (as ++ [x]).getLast hC₂_ne = x :=
              List.getLast_append_singleton (l := as) (a := x)
            have heq : as ++ x :: bs ++ [x] = (as ++ x :: bs) ++ [x] := by simp [List.append_assoc]
            have hl2 : (as ++ x :: bs ++ [x]).getLast hne = x := by
              rw [List.getLast_congr hne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])) heq]
              exact List.getLast_append_singleton (l := as ++ x :: bs) (a := x)
            exact hl1.trans hl2.symm
          | cons c cs' =>
            have heq1 : as ++ x :: c :: cs' = (as ++ [x]) ++ (c :: cs') := by
              simp [List.append_assoc]
            have hl1 : (as ++ x :: c :: cs').getLast hC₂_ne =
                (c :: cs').getLast (List.cons_ne_nil c cs') := by
              rw [List.getLast_congr hC₂_ne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c cs')) heq1]
              exact List.getLast_append_of_right_ne_nil (as ++ [x]) (c :: cs')
                (List.cons_ne_nil c cs')
            have heq2 : as ++ x :: bs ++ x :: c :: cs' = (as ++ x :: bs ++ [x]) ++ (c :: cs') := by
              simp [List.append_assoc]
            have hl2 : (as ++ x :: bs ++ x :: c :: cs').getLast hne =
                (c :: cs').getLast (List.cons_ne_nil c cs') := by
              rw [List.getLast_congr hne
                (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c cs')) heq2]
              exact List.getLast_append_of_right_ne_nil (as ++ x :: bs ++ [x]) (c :: cs')
                (List.cons_ne_nil c cs')
            exact hl1.trans hl2.symm
        rw [hhead, hlast]; exact hadj
      have hd₁ := ih C₁.length hC₁_lt C₁ rfl hC₁_ne hC₁_chain hC₁_ne hC₁_adj
      have hd₂ := ih C₂.length hC₂_lt C₂ rfl hC₂_ne hC₂_chain hC₂_ne hC₂_adj
      rw [← hk, ← hlen_sum]; exact dvd_add hd₁ hd₂

private lemma pow_pos_of_isDirectedCycle {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hnn : ∀ i j, 0 ≤ A i j) {C : List ι} (hC : A.supportDigraph.IsDirectedCycle C) :
    0 < (A ^ C.length) (C.head hC.ne_nil) (C.head hC.ne_nil) := by
  let _ := toQuiver A
  have hpath : ∀ (u v : ι) (L : List ι) (hL : L ≠ []), L.head hL = u →
      L.IsChain A.supportDigraph.Adj → A.supportDigraph.Adj (L.getLast hL) v →
      Nonempty {p : Quiver.Path u v // p.length = L.length} := by
    intro u v L
    induction L generalizing u with
    | nil => intro hL; exact absurd rfl hL
    | cons a t ih =>
      intro hL hu hch hv; subst u
      change Nonempty {q : Quiver.Path a v // q.length = (a :: t).length}
      cases t with
      | nil =>
        simp only [List.getLast_singleton, supportDigraph_adj] at hv
        exact ⟨⟨Quiver.Path.nil.cons (PLift.up hv), rfl⟩⟩
      | cons b t' =>
        have hne_t : b :: t' ≠ [] := List.cons_ne_nil b t'
        have hab : 0 < A a b := (List.isChain_cons_cons.mp hch).1
        obtain ⟨⟨p, hp⟩⟩ :=
          ih b hne_t rfl (List.isChain_cons_cons.mp hch).2 (by simpa using hv)
        let hstep : Quiver.Path a b := Quiver.Path.nil.cons (PLift.up hab)
        refine ⟨⟨hstep.comp p, ?_⟩⟩
        rw [Quiver.Path.length_comp]; dsimp [hstep]; rw [hp]; simp only [List.length_cons]; omega
  obtain ⟨⟨p, hp⟩⟩ := hpath (C.head hC.ne_nil) (C.head hC.ne_nil) C hC.ne_nil rfl
    hC.isChain hC.adj_getLast_head
  exact (pow_apply_pos_iff_nonempty_path hnn C.length _ _).mpr ⟨p, hp⟩

private lemma exists_closed_list_of_pow_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hnn : ∀ i j, 0 ≤ A i j) {v : ι} {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < (A ^ k) v v) :
    ∃ C : List ι, C.length = k ∧ ∃ hne : C ≠ [],
      C.IsChain A.supportDigraph.Adj ∧ A.supportDigraph.Adj (C.getLast hne) (C.head hne) := by
  have hwalk : ∀ m : ℕ, 1 ≤ m → ∀ x y : ι, 0 < (A ^ m) x y →
      ∃ L : List ι, L.length = m ∧ ∃ hne : L ≠ [], L.head hne = x ∧
        L.IsChain A.supportDigraph.Adj ∧ A.supportDigraph.Adj (L.getLast hne) y := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm x y hxy
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [pow_one] at hxy
        exact ⟨[x], rfl, List.cons_ne_nil _ _, rfl, List.isChain_singleton _, hxy⟩
      · rw [pow_succ', Matrix.mul_apply] at hxy
        obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
          mul_nonneg (hnn x z) (pow_apply_nonneg hnn m z y)).mp hxy
        have hxz : 0 < A x z := lt_of_le_of_ne (hnn x z) fun h0 ↦ by
          rw [← h0, zero_mul] at hz; exact lt_irrefl _ hz
        have hzy : 0 < (A ^ m) z y := lt_of_le_of_ne (pow_apply_nonneg hnn m z y) fun h0 ↦ by
          rw [← h0, mul_zero] at hz; exact lt_irrefl _ hz
        obtain ⟨L, hlen, hne, hhead, hch, hlast⟩ := ih hm_pos z y hzy
        refine ⟨x :: L, by simp [hlen], List.cons_ne_nil _ _, rfl, ?_, ?_⟩
        · refine List.isChain_cons.mpr ⟨?_, hch⟩
          intro b hb
          cases L with
          | nil => simp at hb
          | cons b' t =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst hb; have hbz : b' = z := by simpa using hhead
            exact hbz ▸ hxz
        · have hget : (x :: L).getLast (List.cons_ne_nil x L) = L.getLast hne := by
            cases L with | nil => exact absurd rfl hne | cons b t => rfl
          rw [hget]; exact hlast
  obtain ⟨C, hlen, hne, hhead, hch, hlast⟩ := hwalk k hk v v hpos
  exact ⟨C, hlen, hne, hch, hhead.symm ▸ hlast⟩

private lemma reflTransGen_supportDigraph_iff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R}
    (hnn : ∀ i j, 0 ≤ A i j) (i j : ι) :
    Relation.ReflTransGen A.supportDigraph.Adj i j ↔ ∃ m : ℕ, 0 < (A ^ m) i j := by
  let _ := toQuiver A
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hnn m i l) (hnn l c))
        ⟨b, Finset.mem_univ b, mul_pos hm hbc⟩
  · rintro ⟨m, hm⟩
    obtain ⟨⟨p, hp⟩⟩ := (pow_apply_pos_iff_nonempty_path hnn m i j).mp hm
    clear hm hp
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons b c q e ih => exact Relation.ReflTransGen.tail ih e.down

/-- General ordered-ring characterization of primitivity via irreducibility and `matrixPeriod = 1`.
-/
theorem isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one_of_commRing {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    A.IsPrimitive ↔ A.IsIrreducible ∧ matrixPeriod A = 1 := by
  constructor
  · intro hprim
    obtain ⟨hnn, k, hk, hpos⟩ := hprim
    have hirr : A.IsIrreducible :=
      (isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ⟨k, hk, hpos i j⟩
    refine ⟨hirr, ?_⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h2 : 0 < (A ^ (k + 1)) i₀ i₀ := by
      rw [pow_succ, Matrix.mul_apply]
      obtain ⟨j, hj⟩ : ∃ j, 0 < A j i₀ := by
        by_contra h0; push Not at h0
        have heq0 : ∀ j, A j i₀ = 0 := fun j ↦ le_antisymm (h0 j) (hnn j i₀)
        have hbad : (A ^ (k + 1)) i₀ i₀ = 0 := by
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [heq0 j, mul_zero]
        exact (pow_apply_pos_of_le hnn hk hpos (Nat.le_succ k) i₀ i₀).ne' hbad
      exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hnn k i₀ l)
        (hnn l i₀)) ⟨j, Finset.mem_univ j, mul_pos (hpos i₀ j) hj⟩
    rw [matrixPeriod_eq_statePeriod hirr i₀]
    refine Nat.dvd_one.mp ((Nat.dvd_add_right (statePeriod_dvd_of_pow_pos hk (hpos i₀ i₀))).mp
      (statePeriod_dvd_of_pow_pos (by omega) h2))
  · rintro ⟨hirr, hper⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i₀ i₀}
    have hSgcd : Nat.setGcd S = 1 := by
      change A.statePeriod i₀ = 1; rw [← matrixPeriod_eq_statePeriod hirr i₀]; exact hper
    have hSadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := fun x hx y hy ↦ by
      have hx1 : 1 ≤ x := hx.1; have hy1 : 1 ≤ y := hy.1
      exact ⟨by omega, pow_apply_add_pos_of_pos hirr.nonneg hx.2 hy.2⟩
    have hclosure_sub : ↑(AddSubmonoid.closure S) ⊆ insert (0 : ℕ) S := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy => exact Or.inr hy
      | zero => exact Or.inl rfl
      | add x y _ _ hx' hy' =>
        rcases hx' with rfl | hxS
        · simpa using hy'
        · rcases hy' with rfl | hyS
          · simpa using Or.inr hxS
          · exact Or.inr (hSadd x hxS y hyS)
    obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge S
    have hret : ∀ m ≥ N + 1, 0 < (A ^ m) i₀ i₀ := fun m hm ↦ by
      rcases hclosure_sub (hN m (by omega) (hSgcd ▸ one_dvd m)) with rfl | hmS
      · omega
      · exact hmS.2
    choose a ha1 ha using fun i : ι ↦ hirr.hasAccess i i₀
    choose b hb1 hb using fun j : ι ↦ hirr.hasAccess i₀ j
    let Amax := Finset.univ.sup' Finset.univ_nonempty a
    let Bmax := Finset.univ.sup' Finset.univ_nonempty b
    let M : ℕ := Amax + N + 1 + Bmax
    refine ⟨hirr.nonneg, M, by omega, fun i j ↦ ?_⟩
    have hai : a i ≤ Amax := Finset.le_sup' a (Finset.mem_univ i)
    have hbj : b j ≤ Bmax := Finset.le_sup' b (Finset.mem_univ j)
    have hM_eq : M = a i + (M - a i - b j) + b j := by omega
    rw [hM_eq]
    exact pow_apply_add_pos_of_pos hirr.nonneg
      (pow_apply_add_pos_of_pos hirr.nonneg (ha i) (hret (M - a i - b j) (by omega))) (hb j)

/-- **Varga's primitivity criterion** (`[Varg, Thm. 2.4]`): an entrywise nonnegative square matrix
`A` on a nonempty finite index type is primitive if and only if its support digraph is strongly
connected and aperiodic (the gcd of its directed cycle lengths is `1`). -/
theorem isPrimitive_iff_supportDigraph_stronglyConnected_aperiodic {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} (hnn : ∀ i j, 0 ≤ A i j) :
    A.IsPrimitive ↔ A.supportDigraph.IsStronglyConnected ∧ A.supportDigraph.IsAperiodic := by
  let S_cyc : Set ℕ := {m : ℕ | ∃ C : List ι, A.supportDigraph.IsDirectedCycle C ∧ C.length = m}
  constructor
  · intro hprim
    obtain ⟨hirr, hper⟩ :=
      isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one_of_commRing.mp hprim
    refine ⟨fun i j ↦ ?_, ?_⟩
    · obtain ⟨m, _, hm⟩ := hirr.hasAccess i j
      exact (reflTransGen_supportDigraph_iff hnn i j).mpr ⟨m, hm⟩
    · rw [Digraph.isAperiodic_iff]; refine Nat.dvd_one.mp ?_; rw [← hper]
      obtain ⟨i₀⟩ := ‹Nonempty ι›; rw [matrixPeriod_eq_statePeriod hirr i₀]
      refine dvd_statePeriod_iff.mpr fun k hk1 hk ↦ ?_
      obtain ⟨C, hlen, hne, hch, hadj⟩ := exists_closed_list_of_pow_pos hnn hk1 hk
      exact closed_walk_length_dvd_cycle_gcd k C hlen hne hch hne hadj
  · rintro ⟨hconn, haper⟩
    rw [Digraph.isAperiodic_iff] at haper
    have hcyc_ne : S_cyc.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      change Nat.setGcd S_cyc = 1 at haper; rw [hemp] at haper; simp [Nat.setGcd] at haper
    obtain ⟨L, C₀, hC₀, rfl⟩ := hcyc_ne
    let u₀ : ι := C₀.head hC₀.ne_nil
    have hL_pos : 1 ≤ C₀.length := hC₀.isDirectedPath.length_pos
    have hu₀_loop : 0 < (A ^ C₀.length) u₀ u₀ := pow_pos_of_isDirectedCycle hnn hC₀
    have hirr : A.IsIrreducible := by
      rw [isIrreducible_iff_exists_pow_pos hnn]
      intro i j
      obtain ⟨m₁, hm₁⟩ := (reflTransGen_supportDigraph_iff hnn i u₀).mp (hconn i u₀)
      obtain ⟨m₂, hm₂⟩ := (reflTransGen_supportDigraph_iff hnn u₀ j).mp (hconn u₀ j)
      refine ⟨m₁ + C₀.length + m₂, by omega, ?_⟩
      exact pow_apply_add_pos_of_pos hnn (pow_apply_add_pos_of_pos hnn hm₁ hu₀_loop) hm₂
    have hper : matrixPeriod A = 1 := by
      refine Nat.dvd_one.mp ?_; change Nat.setGcd S_cyc = 1 at haper
      rw [← haper, Nat.dvd_setGcd_iff]; rintro m ⟨C, hC, rfl⟩
      rw [matrixPeriod_eq_statePeriod hirr (C.head hC.ne_nil)]
      exact statePeriod_dvd_of_pow_pos hC.isDirectedPath.length_pos
        (pow_pos_of_isDirectedCycle hnn hC)
    exact isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one_of_commRing.mpr ⟨hirr, hper⟩

end VargaProof

/-! ### 6. Concrete witnesses -/

section Witnesses

/-- Concrete `2 × 2` witness `[[5, -1], [2, 2]]` having the strong Perron–Frobenius property
with Perron root `4` and subdominant eigenmodulus `3` despite possessing a negative entry. -/
noncomputable def nonnegIndefStrongPerronWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(5 : ℝ), -1], ![2, 2]]

theorem nonnegIndefStrongPerronWitness_properties :
    nonnegIndefStrongPerronWitness.HasStrongPerronFrobenius ∧
      nonnegIndefStrongPerronWitness.perronRoot = 4 ∧
      nonnegIndefStrongPerronWitness.subdominantEigenmodulus 4 = 3 ∧
      ¬ ∀ i j, 0 ≤ nonnegIndefStrongPerronWitness i j := by
  have hchar : nonnegIndefStrongPerronWitness.charpoly = (X - C (4 : ℝ)) * (X - C 3) := by
    rw [charpoly_fin_two]; ext n
    simp only [nonnegIndefStrongPerronWitness, trace_fin_two, det_fin_two, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rcases n with _ | _ | _ | n <;> simp [coeff_X, coeff_C] <;> norm_num
  have hcharC : (nonnegIndefStrongPerronWitness.map Complex.ofReal).charpoly =
      (X - C (4 : ℂ)) * (X - C 3) := by rw [charpoly_map_ofReal_apply, hchar]; simp
  have hdom : nonnegIndefStrongPerronWitness.IsSimpleDominantEigenvalue 4 := by
    rw [isSimpleDominantEigenvalue_iff, hcharC]
    refine Polynomial.isUniqueSimpleDominantRoot_X_sub_C_mul (Polynomial.X_sub_C_ne_zero 3)
      fun w hw ↦ ?_
    have hw0 : w - 3 = 0 := by
      simpa using (Polynomial.mem_rootSet_of_ne (Polynomial.X_sub_C_ne_zero 3)).mp hw
    rw [sub_eq_zero.mp hw0]; norm_num
  have hvec : nonnegIndefStrongPerronWitness *ᵥ ![(1 : ℝ), 1] = (4 : ℝ) • ![(1 : ℝ), 1] := by
    ext i
    fin_cases i <;> norm_num [nonnegIndefStrongPerronWitness, mulVec, dotProduct, Fin.sum_univ_two]
  have hpos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hspf : nonnegIndefStrongPerronWitness.HasStrongPerronFrobenius :=
    ⟨4, by norm_num, hdom, ![(1 : ℝ), 1], hpos, hvec⟩
  have hper : nonnegIndefStrongPerronWitness.perronRoot = 4 :=
    hdom.isModulusDominantEigenvalue.perronRoot_eq_of_nonneg (by norm_num)
  have hsub : nonnegIndefStrongPerronWitness.subdominantEigenmodulus 4 = 3 := by
    rw [subdominantEigenmodulus_def, hcharC]
    have hset : ((X - C (4 : ℂ)) * (X - C 3)).rootSet ℂ = {(↑(4 : ℝ) : ℂ), (3 : ℂ)} := by
      ext w; rw [Polynomial.mem_rootSet_of_ne (mul_ne_zero (Polynomial.X_sub_C_ne_zero 4)
        (Polynomial.X_sub_C_ne_zero 3))]; simp [sub_eq_zero]
    rw [Polynomial.subdominantNorm_def, hset]
    have hdiff : (({(↑(4 : ℝ) : ℂ), (3 : ℂ)} : Set ℂ) \ {(↑(4 : ℝ) : ℂ)}) = {(3 : ℂ)} := by
      ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, by rw [h]; norm_num⟩⟩
    have hset2 : (insert (0 : ℝ) (norm '' (({(↑(4 : ℝ) : ℂ), (3 : ℂ)} : Set ℂ) \
        {(↑(4 : ℝ) : ℂ)})) : Set ℝ) = {0, 3} := by rw [hdiff, Set.image_singleton]; norm_num
    rw [hset2]
    exact le_antisymm (csSup_le (by simp) fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
      (le_csSup (Set.Finite.bddAbove (by simp)) (by simp))
  refine ⟨hspf, hper, hsub, fun hnn ↦ ?_⟩
  have h01 := hnn 0 1; norm_num [nonnegIndefStrongPerronWitness] at h01

/-- Sharpness witness `[[0, 1], [1, 0]]` whose support digraph is strongly connected yet not
aperiodic (its unique cycle length is `2`), failing both primitivity and strong Perron–Frobenius.
-/
noncomputable def swapSharpnessStrongPerron : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1], ![1, 0]]

theorem swapSharpnessStrongPerron_properties :
    swapSharpnessStrongPerron.supportDigraph.IsStronglyConnected ∧
      ¬ swapSharpnessStrongPerron.supportDigraph.IsAperiodic ∧
      ¬ swapSharpnessStrongPerron.IsPrimitive ∧
      ¬ swapSharpnessStrongPerron.HasStrongPerronFrobenius := by
  have hconn : swapSharpnessStrongPerron.supportDigraph.IsStronglyConnected := by
    intro i j; fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by norm_num [swapSharpnessStrongPerron])
    · exact Relation.ReflTransGen.single (by norm_num [swapSharpnessStrongPerron])
    · exact Relation.ReflTransGen.refl
  have hnot_aper : ¬ swapSharpnessStrongPerron.supportDigraph.IsAperiodic := by
    rw [Digraph.isAperiodic_iff]
    have hdvd2 : 2 ∣ Nat.setGcd
        {k : ℕ | ∃ C : List (Fin 2), swapSharpnessStrongPerron.supportDigraph.IsDirectedCycle C ∧
          C.length = k} := by
      rw [Nat.dvd_setGcd_iff]
      rintro k ⟨C, hC, rfl⟩
      have hlen_le : C.length ≤ 2 := by simpa using hC.nodup.length_le_card
      rcases C with _ | ⟨a, t⟩
      · exact absurd rfl hC.ne_nil
      · cases t with
        | nil =>
          have hadj := hC.adj_getLast_head
          simp only [List.head_cons, List.getLast_singleton, supportDigraph_adj] at hadj
          fin_cases a <;> norm_num [swapSharpnessStrongPerron] at hadj
        | cons b t' =>
          cases t' with | nil => exact dvd_rfl | cons c t'' => simp at hlen_le
    intro heq1; rw [heq1] at hdvd2; omega
  have hnn : ∀ i j : Fin 2, 0 ≤ swapSharpnessStrongPerron i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [swapSharpnessStrongPerron]
  have hnot_prim : ¬ swapSharpnessStrongPerron.IsPrimitive := by
    rw [isPrimitive_iff_supportDigraph_stronglyConnected_aperiodic hnn]
    exact fun ⟨_, ha⟩ ↦ hnot_aper ha
  have hnot_spf : ¬ swapSharpnessStrongPerron.HasStrongPerronFrobenius := by
    rintro ⟨τ, _, hdom, _⟩
    have hcharC : (swapSharpnessStrongPerron.map Complex.ofReal).charpoly = X ^ 2 - 1 := by
      rw [charpoly_map_ofReal_apply, charpoly_fin_two]
      ext n
      simp only [swapSharpnessStrongPerron, trace_fin_two, det_fin_two, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases n with _ | _ | _ | n <;> simp [sub_eq_add_neg]
    have huniq := hdom.isUniqueSimpleDominantRoot
    rw [hcharC] at huniq
    exact Polynomial.not_isUniqueSimpleDominantRoot_X_sq_sub_one (τ : ℂ) huniq
  exact ⟨hconn, hnot_aper, hnot_prim, hnot_spf⟩

/-- Positive witness: the `3 × 3` Wielandt companion matrix `[[0, 1, 1], [1, 0, 0], [0, 1, 0]]`
has a strongly connected and aperiodic support digraph (via directed cycles of lengths `2` and `3`),
whence it is primitive and enjoys the strong Perron–Frobenius property. -/
noncomputable def wielandtThreeStrongPerron : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 1, 1], ![1, 0, 0], ![0, 1, 0]]

theorem wielandtThreeStrongPerron_properties :
    wielandtThreeStrongPerron.supportDigraph.IsStronglyConnected ∧
      wielandtThreeStrongPerron.supportDigraph.IsAperiodic ∧
      wielandtThreeStrongPerron.IsPrimitive ∧
      wielandtThreeStrongPerron.HasStrongPerronFrobenius := by
  have ha01 : wielandtThreeStrongPerron.supportDigraph.Adj 0 1 := by
    norm_num [wielandtThreeStrongPerron]
  have ha02 : wielandtThreeStrongPerron.supportDigraph.Adj 0 2 := by
    norm_num [wielandtThreeStrongPerron]
  have ha10 : wielandtThreeStrongPerron.supportDigraph.Adj 1 0 := by
    norm_num [wielandtThreeStrongPerron]
  have ha21 : wielandtThreeStrongPerron.supportDigraph.Adj 2 1 := by
    norm_num [wielandtThreeStrongPerron]
  have hcyc2 :
      wielandtThreeStrongPerron.supportDigraph.IsDirectedCycle ([0, 1] : List (Fin 3)) := by
    rw [Digraph.isDirectedCycle_iff]
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, ?_⟩
    · rw [List.isChain_cons_cons]; exact ⟨ha01, List.isChain_singleton _⟩
    · simpa using ha10
  have hcyc3 : wielandtThreeStrongPerron.supportDigraph.IsDirectedCycle
      ([0, 2, 1] : List (Fin 3)) := by
    rw [Digraph.isDirectedCycle_iff]
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, ?_⟩
    · rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨ha02, ha21, List.isChain_singleton _⟩
    · simpa using ha10
  have haper : wielandtThreeStrongPerron.supportDigraph.IsAperiodic := by
    rw [Digraph.isAperiodic_iff]
    refine Nat.dvd_one.mp ?_
    let S_w : Set ℕ :=
      {k : ℕ | ∃ C : List (Fin 3), wielandtThreeStrongPerron.supportDigraph.IsDirectedCycle C ∧
        C.length = k}
    have hmem2 : (2 : ℕ) ∈ S_w := ⟨[0, 1], hcyc2, rfl⟩
    have hmem3 : (3 : ℕ) ∈ S_w := ⟨[0, 2, 1], hcyc3, rfl⟩
    have hdvd2 := Nat.setGcd_dvd_of_mem hmem2
    have hdvd3 := Nat.setGcd_dvd_of_mem hmem3
    exact (Nat.dvd_add_right hdvd2).mp (by simpa using hdvd3)
  have hconn : wielandtThreeStrongPerron.supportDigraph.IsStronglyConnected := by
    let R := wielandtThreeStrongPerron.supportDigraph.Adj
    have h01 : Relation.ReflTransGen R 0 1 := Relation.ReflTransGen.single ha01
    have h02 : Relation.ReflTransGen R 0 2 := Relation.ReflTransGen.single ha02
    have h10 : Relation.ReflTransGen R 1 0 := Relation.ReflTransGen.single ha10
    have h21 : Relation.ReflTransGen R 2 1 := Relation.ReflTransGen.single ha21
    intro i j; fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact h01
    · exact h02
    · exact h10
    · exact Relation.ReflTransGen.refl
    · exact h10.trans h02
    · exact h21.trans h10
    · exact h21
    · exact Relation.ReflTransGen.refl
  have hnn : ∀ i j : Fin 3, 0 ≤ wielandtThreeStrongPerron i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [wielandtThreeStrongPerron]
  have hprim : wielandtThreeStrongPerron.IsPrimitive :=
    (isPrimitive_iff_supportDigraph_stronglyConnected_aperiodic hnn).mpr ⟨hconn, haper⟩
  exact ⟨hconn, haper, hprim, hprim.hasStrongPerronFrobenius⟩

end Witnesses

end Matrix
