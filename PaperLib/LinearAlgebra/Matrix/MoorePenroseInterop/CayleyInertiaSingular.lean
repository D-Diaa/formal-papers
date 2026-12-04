module

public import PaperLib.LinearAlgebra.Matrix.MoorePenroseInterop.PseudoinversePenroseBridge
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Cayley
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Complex.Arctan
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular-Value Inversion, SVD Thresholding, Tikhonov Limits, Cayley Transforms, and Inertia

This module builds a five-part interoperability bridge across `Mathlib`, `TauCeti`, and
`PaperLib`, proved entirely under standard Lean axioms:

1. **Singular-value inversion for `LinearMap.moorePenroseInverse`**: exact action of `A⁺` on left
   singular vectors, reversal and inversion of nonzero singular values
   `σ_k(A⁺) = (σ_{r - 1 - k}(A))⁻¹` for `k < r = finrank (range A)`, and vanishing for `r ≤ k`.
2. **SVD thresholding, Eckart–Young bridge, and Tikhonov ridge convergence**: operator-level hard
   and soft singular-value thresholding (`hardThresholdSVD`, `softThresholdSVD`) with spectral
   error bounds `‖(A - T_τ(A)) x‖ ≤ τ ‖x‖`, threshold monotonicity, equivalence with
   `Matrix.truncatedSVD` at spectral gaps, and operator-level Tikhonov regularization
   `tikhonovInverse` bridging `Matrix.tikhonovMatrix` to `LinearMap.moorePenroseInverse` as
   `λ → 0⁺`.
3. **Skew-Hermitian and Hermitian Cayley transforms**: bijective correspondence between
   Hermitian (and skew-Hermitian) complex matrices and unitary matrices with `IsUnit (1 + U).det`,
   linear-isometry-equivalence bridging via `Matrix.UnitaryGroup.toLinearIsometryEquiv`, and the
   exact spectral mapping `λ ↦ (1 + i λ) / (1 - i λ) = exp (2 i arctan λ)` on the unit circle
   avoiding `-1`.
4. **Hermitian Sylvester inertia triples and Haynsworth Schur-complement additivity**: positive,
   negative, and zero inertia counts (`posInertia`, `negInertia`, `zeroInertia`, `inertiaTriple`),
   exact relations to `Matrix.IsHermitian.signature`, `Matrix.rank`, and nullity, Sylvester's
   law of inertia under `*`-congruence, and Haynsworth inertia additivity for both upper-left and
   lower-right Schur complements of Hermitian block matrices.
5. **Concrete non-degenerate witnesses**: explicit `2 × 2` witnesses for rank-1 singular-value
   inversion, Hermitian/skew-Hermitian Cayley unitary spectra, and indefinite and singular
   positive-semidefinite Haynsworth Schur complements.
-/

public section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix

namespace LinearAlgebra.MoorePenroseInterop

private theorem toEuclideanLin_mul_eq {𝕜 l m n : Type*} [RCLike 𝕜]
    [Finite l] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  let _ := Fintype.ofFinite l
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal (m := l) (n := n),
    Matrix.toEuclideanLin_eq_toLin_orthonormal (m := l) (n := m),
    Matrix.toEuclideanLin_eq_toLin_orthonormal (m := m) (n := n)]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun n 𝕜).toBasis
    (EuclideanSpace.basisFun m 𝕜).toBasis (EuclideanSpace.basisFun l 𝕜).toBasis A B

private theorem toEuclideanLin_one_eq_id {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal (m := n) (n := n), Matrix.toLin_one]

private theorem toEuclideanLin_apply_ofLp {𝕜 m n : Type*} [RCLike 𝕜]
    [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := by
  let _ := Fintype.ofFinite m
  classical
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply, Matrix.mulVec, dotProduct]

private theorem norm_sq_sum_leftSingularVector {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →ₗ[𝕜] F) (d : Fin (Module.finrank 𝕜 E) → 𝕜) :
    ‖∑ i : Fin (Module.finrank 𝕜 E), d i • A.leftSingularVector i‖ ^ 2 =
      ∑ i : Fin (Module.finrank 𝕜 E), if A.singularValues i ≠ 0 then ‖d i‖ ^ 2 else 0 := by
  rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, A.inner_leftSingularVector]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      ∑ j : Fin (Module.finrank 𝕜 E),
          (starRingEnd 𝕜) (d i) * (d j * if i = j ∧ A.singularValues i ≠ 0 then 1 else 0) =
        if A.singularValues i ≠ 0 then (starRingEnd 𝕜) (d i) * d i else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hσ : A.singularValues i ≠ 0 <;> simp [hσ]
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner]
  by_cases hσ : A.singularValues i ≠ 0 <;> simp [hσ, RCLike.conj_mul]

private theorem norm_sum_coeff_leftSingularVector_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →ₗ[𝕜] F) (c : Fin (Module.finrank 𝕜 E) → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hc : ∀ i, |c i| ≤ τ) (x : E) :
    ‖∑ i : Fin (Module.finrank 𝕜 E),
        ((c i : ℝ) : 𝕜) • ⟪A.rightSingularBasis i, x⟫_𝕜 • A.leftSingularVector i‖ ≤
      τ * ‖x‖ := by
  have hsq :
      ‖∑ i : Fin (Module.finrank 𝕜 E),
          ((c i : ℝ) : 𝕜) • ⟪A.rightSingularBasis i, x⟫_𝕜 • A.leftSingularVector i‖ ^ 2 ≤
        (τ * ‖x‖) ^ 2 := by
    simp_rw [smul_smul]
    rw [norm_sq_sum_leftSingularVector]
    calc
      ∑ i : Fin (Module.finrank 𝕜 E),
          (if A.singularValues i ≠ 0 then
            ‖((c i : ℝ) : 𝕜) * ⟪A.rightSingularBasis i, x⟫_𝕜‖ ^ 2 else 0)
        ≤ ∑ i : Fin (Module.finrank 𝕜 E),
            ‖((c i : ℝ) : 𝕜) * ⟪A.rightSingularBasis i, x⟫_𝕜‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      _ = ∑ i : Fin (Module.finrank 𝕜 E),
            (|c i| ^ 2 * ‖⟪A.rightSingularBasis i, x⟫_𝕜‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, RCLike.norm_ofReal, mul_pow]
      _ ≤ ∑ i : Fin (Module.finrank 𝕜 E),
            (τ ^ 2 * ‖⟪A.rightSingularBasis i, x⟫_𝕜‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2) (sq_nonneg _)
      _ = τ ^ 2 * ∑ i : Fin (Module.finrank 𝕜 E), ‖⟪A.rightSingularBasis i, x⟫_𝕜‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (τ * ‖x‖) ^ 2 := by
          rw [A.rightSingularBasis.sum_sq_norm_inner_right x, mul_pow]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg x)) two_ne_zero).mp hsq

private theorem rank_fromBlocks_zero_aux {𝕜 m n : Type*} [Field 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m m 𝕜) (D : Matrix n n 𝕜) :
    (Matrix.fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D).rank = A.rank + D.rank := by
  classical
  let e : (m ⊕ n → 𝕜) ≃ₗ[𝕜] (m → 𝕜) × (n → 𝕜) := LinearEquiv.sumArrowLequivProdArrow m n 𝕜 𝕜
  have hcomp :
      (Matrix.fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D).mulVecLin =
        e.symm.toLinearMap ∘ₗ LinearMap.prodMap A.mulVecLin D.mulVecLin ∘ₗ e.toLinearMap := by
    apply LinearMap.ext; intro v; funext x
    rcases x with i | j <;>
      simp [e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [Matrix.rank, hcomp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq, LinearEquiv.range, ← LinearMap.range_eq_map,
    LinearMap.range_prodMap]
  let eRange : ↥((LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin)) ≃ₗ[𝕜]
      ↥(LinearMap.range A.mulVecLin) × ↥(LinearMap.range D.mulVecLin) :=
    { toFun := fun v ↦ (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq eRange, Module.finrank_prod]
  rfl

private theorem card_trichotomy {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (Finset.univ.filter fun i : ι ↦ 0 < f i).card +
      (Finset.univ.filter fun i : ι ↦ f i < 0).card +
      (Finset.univ.filter fun i : ι ↦ f i = 0).card = Fintype.card ι := by
  classical
  let Spos := Finset.univ.filter fun i : ι ↦ 0 < f i
  let Sneg := Finset.univ.filter fun i : ι ↦ f i < 0
  let Szero := Finset.univ.filter fun i : ι ↦ f i = 0
  have h1 : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ hp hn ↦ not_lt.mpr hp.le hn
  have h2 : Disjoint (Spos ∪ Sneg) Szero := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ hp hz ↦ hp.ne' hz,
      Finset.disjoint_filter.mpr fun _ _ hn hz ↦ hn.ne hz⟩
  have hunion : Spos ∪ Sneg ∪ Szero = Finset.univ := by
    ext i
    simp only [Spos, Sneg, Szero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy (f i) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hunion,
    Finset.card_univ]

private theorem tendsto_finset_sum_aux {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem sum_sign_eq_card_sub_card {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, if 0 < f i then (1 : ℤ) else if f i < 0 then -1 else 0) =
      ((Finset.univ.filter fun i : ι ↦ 0 < f i).card : ℤ) -
        ((Finset.univ.filter fun i : ι ↦ f i < 0).card : ℤ) := by
  have hsplit :
      (∑ i : ι, if 0 < f i then (1 : ℤ) else if f i < 0 then -1 else 0) =
        (∑ i : ι, if 0 < f i then (1 : ℤ) else 0) -
          (∑ i : ι, if f i < 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (f i) 0 with h | h | h <;> simp [h, not_lt.mpr h.le]
  rw [hsplit, Finset.sum_boole, Finset.sum_boole]

/-! ### Section 1: Singular-value inversion for `LinearMap.moorePenroseInverse` -/

section SingularValueInversion

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Singular-system expansion of `A.moorePenroseInverse y` in terms of left and right singular
vectors: `A⁺ y = ∑ᵢ σᵢ⁻¹ ⟪uᵢ, y⟫ vᵢ`. -/
theorem moorePenroseInverse_apply_eq_sum_leftSingularVector (A : E →ₗ[𝕜] F) (y : F) :
    A.moorePenroseInverse y =
      ∑ i : Fin (Module.finrank 𝕜 E),
        ((A.singularValues i : ℝ) : 𝕜)⁻¹ •
          ⟪A.leftSingularVector i, y⟫_𝕜 • A.rightSingularBasis i := by
  rw [A.moorePenroseInverse_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.apply_rightSingularBasis i, inner_smul_left, RCLike.conj_ofReal, smul_smul, smul_smul]
  congr 1
  by_cases hσ : A.singularValues i = 0
  · simp [hσ]
  · have hσk : ((A.singularValues i : ℝ) : 𝕜) ≠ 0 := by simpa using hσ
    push_cast; field_simp [hσk]

/-- The Moore–Penrose inverse maps the `i`-th left singular vector to `σᵢ⁻¹ • vᵢ` (valid at every
index, including vanishing singular values under total inversion `0⁻¹ = 0`). -/
theorem moorePenroseInverse_leftSingularVector (A : E →ₗ[𝕜] F) (i : Fin (Module.finrank 𝕜 E)) :
    A.moorePenroseInverse (A.leftSingularVector i) =
      ((A.singularValues i : ℝ) : 𝕜)⁻¹ • A.rightSingularBasis i := by
  rw [moorePenroseInverse_apply_eq_sum_leftSingularVector, Finset.sum_eq_single i]
  · rw [A.inner_leftSingularVector i i]
    by_cases hσ : A.singularValues i = 0 <;> simp [hσ]
  · intro j _ hji; rw [A.inner_leftSingularVector j i]; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Norm identity on left singular vectors: `‖A⁺ uᵢ‖ = σᵢ⁻¹` at every index. -/
theorem norm_moorePenroseInverse_leftSingularVector (A : E →ₗ[𝕜] F)
    (i : Fin (Module.finrank 𝕜 E)) :
    ‖A.moorePenroseInverse (A.leftSingularVector i)‖ = (A.singularValues i)⁻¹ := by
  rw [moorePenroseInverse_leftSingularVector, norm_smul, norm_inv, RCLike.norm_ofReal,
    A.rightSingularBasis.norm_eq_one, mul_one, abs_of_nonneg (A.singularValues_nonneg _)]

/-- Action of `(A⁺)†` on right singular vectors: `(A⁺)† vᵢ = σᵢ⁻¹ • uᵢ`. -/
theorem adjoint_moorePenroseInverse_rightSingularBasis (A : E →ₗ[𝕜] F)
    (i : Fin (Module.finrank 𝕜 E)) :
    A.moorePenroseInverse.adjoint (A.rightSingularBasis i) =
      ((A.singularValues i : ℝ) : 𝕜)⁻¹ • A.leftSingularVector i := by
  apply ext_inner_right 𝕜; intro y
  rw [LinearMap.adjoint_inner_left, moorePenroseInverse_apply_eq_sum_leftSingularVector,
    inner_sum, Finset.sum_eq_single i]
  · have h1 : ⟪A.rightSingularBasis i, A.rightSingularBasis i⟫_𝕜 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, A.rightSingularBasis.norm_eq_one]; simp
    rw [inner_smul_right, inner_smul_right, inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal,
      h1, mul_one]
  · intro j _ hji
    rw [inner_smul_right, inner_smul_right, A.rightSingularBasis.orthonormal.2 hji.symm,
      mul_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Eigenvalue equation for the Gram operator `(A⁺)† A⁺` on left singular vectors:
`(A⁺)† A⁺ uᵢ = σᵢ⁻² • uᵢ`. -/
theorem adjoint_comp_self_moorePenroseInverse_leftSingularVector (A : E →ₗ[𝕜] F)
    (i : Fin (Module.finrank 𝕜 E)) :
    (A.moorePenroseInverse.adjoint ∘ₗ A.moorePenroseInverse) (A.leftSingularVector i) =
      (((A.singularValues i)⁻¹ ^ 2 : ℝ) : 𝕜) • A.leftSingularVector i := by
  rw [LinearMap.comp_apply, moorePenroseInverse_leftSingularVector, map_smul,
    adjoint_moorePenroseInverse_rightSingularBasis, smul_smul]
  push_cast; rw [sq]

/-- **Singular-value inversion for `LinearMap.moorePenroseInverse`.** Let `r = finrank (range A)`.
For every `k < r`, the `k`-th singular value of `A⁺` is the reciprocal of the `(r - 1 - k)`-th
singular value of `A`: `(A⁺).singularValues k = (A.singularValues (r - 1 - k))⁻¹`. -/
theorem singularValue_moorePenrose_inv (A : E →ₗ[𝕜] F) {k : ℕ}
    (hk : k < Module.finrank 𝕜 (LinearMap.range A)) :
    A.moorePenroseInverse.singularValues k =
      (A.singularValues (Module.finrank 𝕜 (LinearMap.range A) - 1 - k))⁻¹ := by
  set r : ℕ := Module.finrank 𝕜 (LinearMap.range A)
  have hrE : r ≤ Module.finrank 𝕜 E := A.finrank_range_le
  have hrF : r ≤ Module.finrank 𝕜 F := Submodule.finrank_le _
  obtain ⟨w, hw⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  let πFun : Fin (Module.finrank 𝕜 F) → Fin (Module.finrank 𝕜 F) := fun j ↦
    if h : (j : ℕ) < r then ⟨r - 1 - j, by omega⟩ else j
  have hπ_inv : Function.Involutive πFun := fun j ↦ by
    by_cases hj : (j : ℕ) < r
    · have hlt : r - 1 - (j : ℕ) < r := by omega
      ext; simp only [πFun, hj, hlt, dite_true]; omega
    · simp only [πFun, hj, dite_false]
  let e : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F := w.reindex hπ_inv.toPerm
  let μ : Fin (Module.finrank 𝕜 F) → ℝ := fun j ↦
    if (j : ℕ) < r then (A.singularValues (r - 1 - j))⁻¹ ^ 2 else 0
  have hμ_anti : Antitone μ := fun j₁ j₂ hle ↦ by
    by_cases h₂ : (j₂ : ℕ) < r
    · have h₁ : (j₁ : ℕ) < r := lt_of_le_of_lt hle h₂
      simp only [μ, h₁, h₂, ite_true]
      have hpos : 0 < A.singularValues (r - 1 - j₁) := by
        have hne : A.singularValues (r - 1 - j₁) ≠ 0 := by
          rw [ne_eq, A.singularValues_eq_zero_iff_le_finrank_range]; omega
        exact lt_of_le_of_ne (A.singularValues_nonneg _) hne.symm
      exact pow_le_pow_left₀ (inv_nonneg.mpr (A.singularValues_nonneg _))
        (inv_anti₀ hpos (A.singularValues_antitone (by omega))) 2
    · simp only [μ, h₂, ite_false]; split_ifs <;> positivity
  have he : ∀ j : Fin (Module.finrank 𝕜 F),
      (A.moorePenroseInverse.adjoint ∘ₗ A.moorePenroseInverse) (e j) = (μ j : 𝕜) • e j := by
    intro j
    have hej : e j = w (πFun j) := by simp [e, Function.Involutive.toPerm_symm]
    rw [hej]
    by_cases hj : (j : ℕ) < r
    · let i : Fin (Module.finrank 𝕜 E) := ⟨r - 1 - j, by omega⟩
      have hσ_ne : A.singularValues i ≠ 0 := by
        rw [ne_eq, A.singularValues_eq_zero_iff_le_finrank_range]
        change ¬ r ≤ r - 1 - (j : ℕ); omega
      have hwj : w (πFun j) = A.leftSingularVector i :=
        hw i (πFun j) (by simp [i, πFun, hj]) hσ_ne
      rw [hwj, adjoint_comp_self_moorePenroseInverse_leftSingularVector]
      simp [μ, hj, i]
    · have hπj : πFun j = j := by simp only [πFun, hj, dite_false]
      rw [hπj]
      have hmp0 : A.moorePenroseInverse (w j) = 0 := by
        rw [moorePenroseInverse_apply_eq_sum_leftSingularVector]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hσ : A.singularValues i = 0
        · simp [hσ]
        · have hi_lt : (i : ℕ) < r := by
            by_contra hge
            exact hσ (A.singularValues_eq_zero_iff_le_finrank_range.mpr (Nat.le_of_not_lt hge))
          let j' : Fin (Module.finrank 𝕜 F) := ⟨i, lt_of_lt_of_le hi_lt hrF⟩
          have hne : j' ≠ j := fun heq ↦ by have : (i : ℕ) = j := congrArg Fin.val heq; omega
          rw [← hw i j' rfl hσ, w.orthonormal.2 hne, zero_smul, smul_zero]
      simp [μ, hj, LinearMap.comp_apply, hmp0]
  have hsq :=
    A.moorePenroseInverse.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he
      ⟨k, lt_of_lt_of_le hk hrF⟩
  simp only [μ, hk, ite_true] at hsq
  exact (sq_eq_sq₀ (A.moorePenroseInverse.singularValues_nonneg _)
    (inv_nonneg.mpr (A.singularValues_nonneg _))).mp hsq

/-- Singular values of `A.moorePenroseInverse` vanish from `r = finrank (range A)` onward. -/
theorem singularValue_moorePenrose_eq_zero_of_rank_le (A : E →ₗ[𝕜] F) {k : ℕ}
    (hk : Module.finrank 𝕜 (LinearMap.range A) ≤ k) :
    A.moorePenroseInverse.singularValues k = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    range_moorePenroseInverse_eq_ker_orthogonal]
  have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A)
  have h2 := LinearMap.finrank_range_add_finrank_ker A
  omega

/-- For a nonzero operator `A` (`0 < finrank (range A)`), the largest singular value of `A⁺` is the
reciprocal of the smallest nonzero singular value of `A`. -/
theorem singularValue_moorePenrose_zero (A : E →ₗ[𝕜] F)
    (hr : 0 < Module.finrank 𝕜 (LinearMap.range A)) :
    A.moorePenroseInverse.singularValues 0 =
      (A.singularValues (Module.finrank 𝕜 (LinearMap.range A) - 1))⁻¹ := by
  simpa using singularValue_moorePenrose_inv A hr

end SingularValueInversion

/-! ### Section 2: SVD thresholding, Eckart–Young bridge, and Tikhonov regularization -/

section ThresholdingAndTikhonov

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Hard singular-value thresholding** of `A` at threshold `τ`: retains singular components with
`τ < σᵢ` and zeroes out all components with `σᵢ ≤ τ`. -/
noncomputable def hardThresholdSVD (A : E →ₗ[𝕜] F) (τ : ℝ) : E →ₗ[𝕜] F :=
  ∑ i : Fin (Module.finrank 𝕜 E),
    (((if τ < A.singularValues i then A.singularValues i else 0) : ℝ) : 𝕜) •
      (InnerProductSpace.rankOne 𝕜 (A.leftSingularVector i) (A.rightSingularBasis i)).toLinearMap

/-- Definitional expansion of `hardThresholdSVD`. -/
theorem hardThresholdSVD_def (A : E →ₗ[𝕜] F) (τ : ℝ) :
    hardThresholdSVD A τ =
      ∑ i : Fin (Module.finrank 𝕜 E),
        (((if τ < A.singularValues i then A.singularValues i else 0) : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (A.leftSingularVector i)
            (A.rightSingularBasis i)).toLinearMap := by
  rfl

/-- Pointwise evaluation of `hardThresholdSVD`. -/
@[simp]
theorem hardThresholdSVD_apply (A : E →ₗ[𝕜] F) (τ : ℝ) (x : E) :
    hardThresholdSVD A τ x =
      ∑ i : Fin (Module.finrank 𝕜 E),
        (((if τ < A.singularValues i then A.singularValues i else 0) : ℝ) : 𝕜) •
          ⟪A.rightSingularBasis i, x⟫_𝕜 • A.leftSingularVector i := by
  simp [hardThresholdSVD]

/-- Hard thresholding at threshold `0` leaves `A` unchanged. -/
@[simp]
theorem hardThresholdSVD_zero (A : E →ₗ[𝕜] F) :
    hardThresholdSVD A 0 = A := by
  conv_rhs => rw [A.eq_sum_singularValues_smul_rankOne]
  rw [hardThresholdSVD_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : 0 < A.singularValues i
  · simp [h]
  · have h0 : A.singularValues i = 0 := le_antisymm (not_lt.mp h) (A.singularValues_nonneg _)
    simp [h0]

/-- Hard thresholding at any `τ ≥ σ₀(A)` annihilates `A`. -/
theorem hardThresholdSVD_eq_zero_of_le (A : E →ₗ[𝕜] F) {τ : ℝ} (hτ : A.singularValues 0 ≤ τ) :
    hardThresholdSVD A τ = 0 := by
  rw [hardThresholdSVD_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [not_lt.mpr ((A.singularValues_antitone (Nat.zero_le _)).trans hτ)]

/-- Monotonicity of `hardThresholdSVD` in the threshold: larger thresholds reduce output norm. -/
theorem norm_hardThresholdSVD_anti (A : E →ₗ[𝕜] F) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (x : E) :
    ‖hardThresholdSVD A τ₂ x‖ ≤ ‖hardThresholdSVD A τ₁ x‖ := by
  have hsq : ‖hardThresholdSVD A τ₂ x‖ ^ 2 ≤ ‖hardThresholdSVD A τ₁ x‖ ^ 2 := by
    simp_rw [hardThresholdSVD_apply, smul_smul, norm_sq_sum_leftSingularVector]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hσ h₂ h₁
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt hτ h₂) h₁
    · simp only [RCLike.ofReal_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · exact le_rfl
    · exact le_rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Spectral-norm error bound for hard singular-value thresholding:
`‖(A - hardThresholdSVD A τ) x‖ ≤ τ * ‖x‖` for every `0 ≤ τ`. -/
theorem norm_sub_hardThresholdSVD_le (A : E →ₗ[𝕜] F) {τ : ℝ} (hτ : 0 ≤ τ) (x : E) :
    ‖(A - hardThresholdSVD A τ) x‖ ≤ τ * ‖x‖ := by
  have hdiff : (A - hardThresholdSVD A τ) x =
      ∑ i : Fin (Module.finrank 𝕜 E),
        (((if τ < A.singularValues i then 0 else A.singularValues i) : ℝ) : 𝕜) •
          ⟪A.rightSingularBasis i, x⟫_𝕜 • A.leftSingularVector i := by
    rw [LinearMap.sub_apply, A.apply_eq_sum_singularValues_smul x, hardThresholdSVD_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : τ < A.singularValues i <;> simp [h]
  rw [hdiff]
  refine norm_sum_coeff_leftSingularVector_le A _ hτ (fun i ↦ ?_) x
  by_cases h : τ < A.singularValues i
  · simp [h, hτ]
  · simp [h, abs_of_nonneg (A.singularValues_nonneg _), not_lt.mp h]

/-- **Soft singular-value thresholding** (singular-value shrinkage operator) of `A` at threshold
`τ`: replaces each singular value `σᵢ` by `max (σᵢ - τ) 0`. -/
noncomputable def softThresholdSVD (A : E →ₗ[𝕜] F) (τ : ℝ) : E →ₗ[𝕜] F :=
  ∑ i : Fin (Module.finrank 𝕜 E),
    ((max (A.singularValues i - τ) 0 : ℝ) : 𝕜) •
      (InnerProductSpace.rankOne 𝕜 (A.leftSingularVector i) (A.rightSingularBasis i)).toLinearMap

/-- Definitional expansion of `softThresholdSVD`. -/
theorem softThresholdSVD_def (A : E →ₗ[𝕜] F) (τ : ℝ) :
    softThresholdSVD A τ =
      ∑ i : Fin (Module.finrank 𝕜 E),
        ((max (A.singularValues i - τ) 0 : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (A.leftSingularVector i)
            (A.rightSingularBasis i)).toLinearMap := by
  rfl

/-- Pointwise evaluation of `softThresholdSVD`. -/
@[simp]
theorem softThresholdSVD_apply (A : E →ₗ[𝕜] F) (τ : ℝ) (x : E) :
    softThresholdSVD A τ x =
      ∑ i : Fin (Module.finrank 𝕜 E),
        ((max (A.singularValues i - τ) 0 : ℝ) : 𝕜) •
          ⟪A.rightSingularBasis i, x⟫_𝕜 • A.leftSingularVector i := by
  simp [softThresholdSVD]

/-- Soft thresholding at threshold `0` leaves `A` unchanged. -/
@[simp]
theorem softThresholdSVD_zero (A : E →ₗ[𝕜] F) :
    softThresholdSVD A 0 = A := by
  conv_rhs => rw [A.eq_sum_singularValues_smul_rankOne]
  rw [softThresholdSVD_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_zero, max_eq_left (A.singularValues_nonneg _)]

/-- Soft thresholding at any `τ ≥ σ₀(A)` annihilates `A`. -/
theorem softThresholdSVD_eq_zero_of_le (A : E →ₗ[𝕜] F) {τ : ℝ} (hτ : A.singularValues 0 ≤ τ) :
    softThresholdSVD A τ = 0 := by
  rw [softThresholdSVD_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hle : A.singularValues i - τ ≤ 0 :=
    sub_nonpos.mpr ((A.singularValues_antitone (Nat.zero_le _)).trans hτ)
  simp [max_eq_right hle]

/-- Monotonicity of `softThresholdSVD` in the threshold: larger thresholds reduce output norm. -/
theorem norm_softThresholdSVD_anti (A : E →ₗ[𝕜] F) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (x : E) :
    ‖softThresholdSVD A τ₂ x‖ ≤ ‖softThresholdSVD A τ₁ x‖ := by
  have hsq : ‖softThresholdSVD A τ₂ x‖ ^ 2 ≤ ‖softThresholdSVD A τ₁ x‖ ^ 2 := by
    simp_rw [softThresholdSVD_apply, smul_smul, norm_sq_sum_leftSingularVector]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · simp only [norm_mul, RCLike.norm_ofReal, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_left hτ _)) 2
    · exact le_rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Spectral-norm error bound for soft singular-value thresholding:
`‖(A - softThresholdSVD A τ) x‖ ≤ τ * ‖x‖` for every `0 ≤ τ`. -/
theorem norm_sub_softThresholdSVD_le (A : E →ₗ[𝕜] F) {τ : ℝ} (hτ : 0 ≤ τ) (x : E) :
    ‖(A - softThresholdSVD A τ) x‖ ≤ τ * ‖x‖ := by
  have hdiff : (A - softThresholdSVD A τ) x =
      ∑ i : Fin (Module.finrank 𝕜 E),
        (((A.singularValues i - max (A.singularValues i - τ) 0) : ℝ) : 𝕜) •
          ⟪A.rightSingularBasis i, x⟫_𝕜 • A.leftSingularVector i := by
    rw [LinearMap.sub_apply, A.apply_eq_sum_singularValues_smul x, softThresholdSVD_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]; push_cast; rfl
  rw [hdiff]
  refine norm_sum_coeff_leftSingularVector_le A _ hτ (fun i ↦ ?_) x
  have hσ : 0 ≤ A.singularValues i := A.singularValues_nonneg _
  rw [abs_le]
  exact ⟨by linarith [max_le (by linarith : A.singularValues i - τ ≤ A.singularValues i) hσ],
    by linarith [le_max_left (A.singularValues i - τ) 0]⟩

/-- Rank-one singular expansion of `Matrix.truncatedSVD`: `(A.truncatedSVD k).toEuclideanLin`
retains precisely the first `k` singular components of `A.toEuclideanLin`. -/
theorem toEuclideanLin_truncatedSVD_eq_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (k : ℕ) :
    (A.truncatedSVD k).toEuclideanLin =
      ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
        (((if (i : ℕ) < k then A.toEuclideanLin.singularValues i else 0) : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (A.toEuclideanLin.leftSingularVector i)
            (A.toEuclideanLin.rightSingularBasis i)).toLinearMap := by
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  apply v.toBasis.ext
  intro j
  simp only [OrthonormalBasis.coe_toBasis]
  have htr : (A.truncatedSVD k).toEuclideanLin (v j) = L (V.starProjection (v j)) := by
    rw [Matrix.truncatedSVD_def, LinearEquiv.apply_symm_apply]; rfl
  rw [htr]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single j]
  · have h1 : ⟪v j, v j⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, v.norm_eq_one]; simp
    rw [h1, one_smul]
    by_cases hj : (j : ℕ) < k
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hj),
        L.apply_rightSingularBasis j]
      simp [hj, L]
    · have horth : v j ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hj
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero]
      simp [hj]
  · intro i _ hij; rw [v.orthonormal.2 hij, zero_smul, smul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Eckart–Young bridge for `hardThresholdSVD`.** Whenever `τ` separates the `k`-th singular
value from the first `k` singular values (`σ_k(A) ≤ τ` and `τ < σ_i(A)` for all `i < k`),
`hardThresholdSVD A.toEuclideanLin τ` coincides with `(A.truncatedSVD k).toEuclideanLin`. -/
theorem hardThresholdSVD_toEuclideanLin_eq_truncatedSVD {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) {τ : ℝ}
    (hupper : A.toEuclideanLin.singularValues k ≤ τ)
    (hlower : ∀ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
      (i : ℕ) < k → τ < A.toEuclideanLin.singularValues i) :
    hardThresholdSVD A.toEuclideanLin τ = (A.truncatedSVD k).toEuclideanLin := by
  rw [hardThresholdSVD_def, toEuclideanLin_truncatedSVD_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < k
  · simp [hi, hlower i hi]
  · have hle : A.toEuclideanLin.singularValues i ≤ τ :=
      (A.toEuclideanLin.singularValues_antitone (Nat.le_of_not_lt hi)).trans hupper
    simp [hi, not_lt.mpr hle]

/-- **Eckart–Young spectral attainment at a spectral gap.** When `τ` separates the first `k`
singular values from `σ_k(A)`, the Euclidean spectral operator norm of
`A - toEuclideanLin.symm (hardThresholdSVD A.toEuclideanLin τ)` equals `σ_k(A)`. -/
theorem l2_opNorm_sub_hardThresholdSVD_eq_singularValue {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) {τ : ℝ}
    (hupper : A.toEuclideanLin.singularValues k ≤ τ)
    (hlower : ∀ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
      (i : ℕ) < k → τ < A.toEuclideanLin.singularValues i) :
    open scoped Matrix.Norms.L2Operator in
    ‖A - Matrix.toEuclideanLin.symm (hardThresholdSVD A.toEuclideanLin τ)‖ =
      A.toEuclideanLin.singularValues k := by
  rw [hardThresholdSVD_toEuclideanLin_eq_truncatedSVD A k hupper hlower,
    LinearEquiv.symm_apply_apply]
  exact A.l2_opNorm_sub_truncatedSVD k

/-- **Operator-level Tikhonov (ridge) regularized inverse** of `A` with parameter `lam`:
`R_lam(A) = ∑ᵢ (σᵢ / (σᵢ² + lam)) • (vᵢ ⊗ uᵢ)`. -/
noncomputable def tikhonovInverse (A : E →ₗ[𝕜] F) (lam : ℝ) : F →ₗ[𝕜] E :=
  ∑ i : Fin (Module.finrank 𝕜 E),
    ((A.singularValues i / (A.singularValues i ^ 2 + lam) : ℝ) : 𝕜) •
      (InnerProductSpace.rankOne 𝕜 (A.rightSingularBasis i) (A.leftSingularVector i)).toLinearMap

/-- Definitional expansion of `tikhonovInverse`. -/
theorem tikhonovInverse_def (A : E →ₗ[𝕜] F) (lam : ℝ) :
    tikhonovInverse A lam =
      ∑ i : Fin (Module.finrank 𝕜 E),
        ((A.singularValues i / (A.singularValues i ^ 2 + lam) : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (A.rightSingularBasis i)
            (A.leftSingularVector i)).toLinearMap := by
  rfl

/-- Pointwise evaluation of `tikhonovInverse`. -/
@[simp]
theorem tikhonovInverse_apply (A : E →ₗ[𝕜] F) (lam : ℝ) (y : F) :
    tikhonovInverse A lam y =
      ∑ i : Fin (Module.finrank 𝕜 E),
        ((A.singularValues i / (A.singularValues i ^ 2 + lam) : ℝ) : 𝕜) •
          ⟪A.leftSingularVector i, y⟫_𝕜 • A.rightSingularBasis i := by
  simp [tikhonovInverse]

/-- At `lam = 0`, `tikhonovInverse A 0` coincides with `A.moorePenroseInverse`. -/
@[simp]
theorem tikhonovInverse_zero (A : E →ₗ[𝕜] F) :
    tikhonovInverse A 0 = A.moorePenroseInverse := by
  ext y
  rw [tikhonovInverse_apply, moorePenroseInverse_apply_eq_sum_leftSingularVector]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  by_cases hσ : A.singularValues i = 0
  · simp [hσ]
  · have hσk : ((A.singularValues i : ℝ) : 𝕜) ≠ 0 := by simpa using hσ
    push_cast; rw [add_zero]; field_simp [hσk]

/-- Operator-level normal equation for Tikhonov regularization:
`(A† A + lam • I) ∘ tikhonovInverse A lam = A†` for every `0 < lam`. -/
theorem gram_add_smul_comp_tikhonovInverse (A : E →ₗ[𝕜] F) {lam : ℝ} (hlam : 0 < lam) :
    (A.adjoint ∘ₗ A + (lam : 𝕜) • LinearMap.id) ∘ₗ tikhonovInverse A lam = A.adjoint := by
  ext y
  rw [LinearMap.comp_apply, tikhonovInverse_apply, map_sum]
  conv_rhs => rw [← A.rightSingularBasis.sum_repr' (A.adjoint y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.add_apply, A.adjoint_comp_self_rightSingularBasis i,
    LinearMap.smul_apply, LinearMap.id_apply, ← add_smul, smul_smul, smul_comm,
    LinearMap.adjoint_inner_right, A.apply_rightSingularBasis i, inner_smul_left,
    RCLike.conj_ofReal, smul_smul]
  congr 1
  rw [← mul_assoc]
  have hden : A.singularValues i ^ 2 + lam ≠ 0 := by positivity
  have hreal : (A.singularValues i ^ 2 + lam) *
      (A.singularValues i / (A.singularValues i ^ 2 + lam)) = A.singularValues i := by
    field_simp [hden]
  have hcast :
      (((A.singularValues i ^ 2 : ℝ) : 𝕜) + (lam : 𝕜)) *
          ((A.singularValues i / (A.singularValues i ^ 2 + lam) : ℝ) : 𝕜) =
        ((A.singularValues i : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_add, ← RCLike.ofReal_mul, hreal]
  rw [hcast]

/-- Bridge between `Matrix.tikhonovMatrix` and operator-level `tikhonovInverse` for `0 < lam`. -/
theorem toEuclideanLin_tikhonovMatrix_eq_tikhonovInverse {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    (A.tikhonovMatrix lam).toEuclideanLin = tikhonovInverse A.toEuclideanLin lam := by
  let G : Matrix n n 𝕜 := Aᴴ * A + (lam : 𝕜) • 1
  have hG_unit : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (Matrix.isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have hG_lin : G.toEuclideanLin =
      A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin + (lam : 𝕜) • LinearMap.id := by
    simp only [G, map_add, map_smul, toEuclideanLin_mul_eq,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_one_eq_id]
  have hleft : G.toEuclideanLin ∘ₗ (A.tikhonovMatrix lam).toEuclideanLin =
      G.toEuclideanLin ∘ₗ tikhonovInverse A.toEuclideanLin lam := by
    rw [← toEuclideanLin_mul_eq, Matrix.tikhonovMatrix_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mul,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hG_lin,
      gram_add_smul_comp_tikhonovInverse A.toEuclideanLin hlam]
  have hinv : G⁻¹.toEuclideanLin ∘ₗ G.toEuclideanLin = LinearMap.id := by
    rw [← toEuclideanLin_mul_eq, Matrix.nonsing_inv_mul G hG_unit, toEuclideanLin_one_eq_id]
  calc
    (A.tikhonovMatrix lam).toEuclideanLin
      = G⁻¹.toEuclideanLin ∘ₗ (G.toEuclideanLin ∘ₗ (A.tikhonovMatrix lam).toEuclideanLin) := by
        rw [← LinearMap.comp_assoc, hinv, LinearMap.id_comp]
    _ = G⁻¹.toEuclideanLin ∘ₗ (G.toEuclideanLin ∘ₗ tikhonovInverse A.toEuclideanLin lam) := by
        rw [hleft]
    _ = tikhonovInverse A.toEuclideanLin lam := by
        rw [← LinearMap.comp_assoc, hinv, LinearMap.id_comp]

/-- Operator-level Tikhonov convergence: `tikhonovInverse A lam y → A.moorePenroseInverse y` as
`lam → 0⁺`. -/
theorem tendsto_tikhonovInverse_apply_nhdsWithin_zero (A : E →ₗ[𝕜] F) (y : F) :
    Tendsto (fun lam : ℝ ↦ tikhonovInverse A lam y) (𝓝[>] 0) (𝓝 (A.moorePenroseInverse y)) := by
  simp_rw [tikhonovInverse_apply]
  rw [moorePenroseInverse_apply_eq_sum_leftSingularVector]
  refine tendsto_finset_sum_aux Finset.univ fun i _ ↦ ?_
  have hscalar :
      Tendsto (fun lam : ℝ ↦ ((A.singularValues i / (A.singularValues i ^ 2 + lam) : ℝ) : 𝕜))
        (𝓝[>] 0) (𝓝 (((A.singularValues i : ℝ) : 𝕜)⁻¹)) := by
    by_cases hσ : A.singularValues i = 0
    · simp only [hσ, zero_div, RCLike.ofReal_zero, inv_zero]
      exact tendsto_const_nhds
    · have hcont :
          ContinuousAt (fun lam : ℝ ↦ A.singularValues i / (A.singularValues i ^ 2 + lam)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by simpa using pow_ne_zero 2 hσ)
      have hval : A.singularValues i / (A.singularValues i ^ 2 + 0) = (A.singularValues i)⁻¹ := by
        rw [add_zero]; field_simp [hσ]
      have hreal :
          Tendsto (fun lam : ℝ ↦ A.singularValues i / (A.singularValues i ^ 2 + lam))
            (𝓝 0) (𝓝 (A.singularValues i)⁻¹) := by
        have ht := hcont.tendsto
        rwa [hval] at ht
      have hcast :
          Tendsto (fun lam : ℝ ↦ ((A.singularValues i / (A.singularValues i ^ 2 + lam) : ℝ) : 𝕜))
            (𝓝 0) (𝓝 (((A.singularValues i)⁻¹ : ℝ) : 𝕜)) :=
        ((RCLike.continuous_ofReal (K := 𝕜)).tendsto _).comp hreal
      simpa [RCLike.ofReal_inv] using hcast.mono_left nhdsWithin_le_nhds
  exact hscalar.smul tendsto_const_nhds

/-- Matrix-to-operator Tikhonov convergence: as `lam → 0⁺`,
`((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ).toEuclideanLin.toContinuousLinearMap` converges in operator
topology to `A.toEuclideanLin.moorePenroseInverse.toContinuousLinearMap`. -/
theorem tendsto_tikhonovMatrix_toContinuousLinearMap_nhdsWithin_zero {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    Tendsto
      (fun lam : ℝ ↦
        LinearMap.toContinuousLinearMap ((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ).toEuclideanLin)
      (𝓝[>] 0)
      (𝓝 (LinearMap.toContinuousLinearMap A.toEuclideanLin.moorePenroseInverse)) := by
  let Φ : Matrix n m 𝕜 →ₗ[𝕜] (EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 n) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toEuclideanLin.toLinearMap
  have ht := ((LinearMap.continuous_of_finiteDimensional Φ).tendsto A.pinv).comp
    (Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero A)
  simpa only [Function.comp_def, Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Matrix.tikhonovMatrix_def, toEuclideanLin_pinv_eq_moorePenroseInverse] using ht

/-- Pointwise matrix-to-operator Tikhonov convergence: for every `b : EuclideanSpace 𝕜 m`,
`((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ).toEuclideanLin b → A.toEuclideanLin.moorePenroseInverse b`
as `lam → 0⁺`. -/
theorem tendsto_tikhonovMatrix_toEuclideanLin_apply_nhdsWithin_zero {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    Tendsto (fun lam : ℝ ↦ ((Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * Aᴴ).toEuclideanLin b)
      (𝓝[>] 0) (𝓝 (A.toEuclideanLin.moorePenroseInverse b)) := by
  simpa only [Matrix.tikhonovMatrix_def, toEuclideanLin_pinv_eq_moorePenroseInverse] using
    Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero A b

end ThresholdingAndTikhonov

/-! ### Section 3: Skew-Hermitian and Hermitian Cayley transforms -/

section CayleyTransform

/-- If `K` is skew-Hermitian (`Kᴴ = -K`), then `(-I) • K` is Hermitian. -/
theorem isHermitian_neg_I_smul_of_skewHermitian {n : Type*} {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    ((-Complex.I) • K).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hK, smul_neg, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, neg_smul]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **skew-Hermitian Cayley transform** `(1 + K) (1 - K)⁻¹` of a square complex matrix. -/
noncomputable def skewCayley (K : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + K) * (1 - K)⁻¹

/-- Definitional formula for `skewCayley`. -/
theorem skewCayley_def (K : Matrix n n ℂ) :
    skewCayley K = (1 + K) * (1 - K)⁻¹ := by
  rfl

/-- The skew-Hermitian Cayley transform of `0` is `1`. -/
@[simp]
theorem skewCayley_zero : skewCayley (0 : Matrix n n ℂ) = 1 := by
  simp [skewCayley]

/-- The **inverse Hermitian Cayley transform** `(-i) • ((U - 1) (U + 1)⁻¹)`. -/
noncomputable def invCayley (U : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • ((U - 1) * (U + 1)⁻¹)

/-- Definitional formula for `invCayley`. -/
theorem invCayley_def (U : Matrix n n ℂ) :
    invCayley U = (-Complex.I) • ((U - 1) * (U + 1)⁻¹) := by
  rfl

/-- The inverse Hermitian Cayley transform of `1` is `0`. -/
@[simp]
theorem invCayley_one : invCayley (1 : Matrix n n ℂ) = 0 := by
  simp [invCayley]

/-- The **inverse skew-Hermitian Cayley transform** `(U - 1) (U + 1)⁻¹`. -/
noncomputable def invSkewCayley (U : Matrix n n ℂ) : Matrix n n ℂ :=
  (U - 1) * (U + 1)⁻¹

/-- Definitional formula for `invSkewCayley`. -/
theorem invSkewCayley_def (U : Matrix n n ℂ) :
    invSkewCayley U = (U - 1) * (U + 1)⁻¹ := by
  rfl

/-- The inverse skew-Hermitian Cayley transform of `1` is `0`. -/
@[simp]
theorem invSkewCayley_one : invSkewCayley (1 : Matrix n n ℂ) = 0 := by
  simp [invSkewCayley]

/-- Relation between `invCayley` and `invSkewCayley`: `invCayley U = (-I) • invSkewCayley U`. -/
theorem invCayley_eq_neg_I_smul_invSkewCayley (U : Matrix n n ℂ) :
    invCayley U = (-Complex.I) • invSkewCayley U := by
  rfl

/-- Bridge between the skew-Hermitian and Hermitian Cayley transforms:
`skewCayley K = Matrix.cayley ((-I) • K)`. -/
theorem skewCayley_eq_cayley_neg_I_smul (K : Matrix n n ℂ) :
    skewCayley K = Matrix.cayley ((-Complex.I) • K) := by
  rw [skewCayley_def, Matrix.cayley_def, smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]

/-- For skew-Hermitian `K`, `1 - K` is invertible. -/
theorem isUnit_det_one_sub_of_skewHermitian {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    IsUnit (1 - K).det := by
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  simpa only [smul_smul, hI, one_smul] using
    (isHermitian_neg_I_smul_of_skewHermitian hK).isUnit_det_one_sub_I_smul

/-- For skew-Hermitian `K`, `1 + K` is invertible. -/
theorem isUnit_det_one_add_of_skewHermitian {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    IsUnit (1 + K).det := by
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  simpa only [smul_smul, hI, one_smul] using
    (isHermitian_neg_I_smul_of_skewHermitian hK).isUnit_det_one_add_I_smul

/-- The skew-Hermitian Cayley transform of a skew-Hermitian matrix is unitary. -/
theorem skewCayley_mem_unitaryGroup {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    skewCayley K ∈ Matrix.unitaryGroup n ℂ := by
  rw [skewCayley_eq_cayley_neg_I_smul]
  exact (isHermitian_neg_I_smul_of_skewHermitian hK).cayley_mem_unitaryGroup

/-- Linear-isometry-equivalence bridge for `skewCayley K` via
`Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
theorem skewCayley_toLinearIsometryEquiv_apply {K : Matrix n n ℂ} (hK : Kᴴ = -K)
    (x : EuclideanSpace ℂ n) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨skewCayley K, skewCayley_mem_unitaryGroup hK⟩ x =
      (skewCayley K).toEuclideanLin x := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  ext i
  rw [toEuclideanLin_apply_ofLp]

/-- For a skew-Hermitian matrix `K`, `(skewCayley K).toEuclideanLin` preserves Euclidean norms. -/
theorem norm_skewCayley_toEuclideanLin {K : Matrix n n ℂ} (hK : Kᴴ = -K)
    (x : EuclideanSpace ℂ n) :
    ‖(skewCayley K).toEuclideanLin x‖ = ‖x‖ := by
  rw [← skewCayley_toLinearIsometryEquiv_apply hK x]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨skewCayley K, skewCayley_mem_unitaryGroup hK⟩).norm_map x

/-- For a Hermitian matrix `A`, `1 + Matrix.cayley A` is invertible (so `-1` is not an eigenvalue
of `Matrix.cayley A`). -/
theorem isUnit_det_one_add_cayley {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    IsUnit (1 + Matrix.cayley A).det := by
  have hmul : (1 + Matrix.cayley A) * (1 - Complex.I • A) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
    rw [add_mul, Matrix.one_mul, hA.cayley_mul_one_sub_I_smul]
    ext i j; simp [two_mul]
  have hdet : (1 + Matrix.cayley A).det * (1 - Complex.I • A).det =
      (2 : ℂ) ^ Fintype.card n := by
    rw [← Matrix.det_mul, hmul, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [isUnit_iff_ne_zero]
  intro h0; rw [h0, zero_mul] at hdet
  exact pow_ne_zero (Fintype.card n) (by norm_num : (2 : ℂ) ≠ 0) hdet.symm

/-- Left inverse of the Hermitian Cayley transform: `invCayley (Matrix.cayley A) = A` for every
Hermitian matrix `A`. -/
theorem invCayley_cayley {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    invCayley (Matrix.cayley A) = A := by
  have hadd : (Matrix.cayley A + 1) * (1 - Complex.I • A) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
    rw [add_mul, Matrix.one_mul, hA.cayley_mul_one_sub_I_smul]
    ext i j; simp [two_mul]
  have hinv : (Matrix.cayley A + 1)⁻¹ = (2 : ℂ)⁻¹ • (1 - Complex.I • A) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, hadd, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hsub : (Matrix.cayley A - 1) * (1 - Complex.I • A) = (2 * Complex.I) • A := by
    rw [sub_mul, Matrix.one_mul, hA.cayley_mul_one_sub_I_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [invCayley_def, hinv, Matrix.mul_smul, hsub, smul_smul, smul_smul]
  have hcoeff : (-Complex.I) * (2 : ℂ)⁻¹ * (2 * Complex.I) = 1 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [h2]; rw [Complex.I_sq]; norm_num
  rw [hcoeff, one_smul]

/-- Left inverse of the skew-Hermitian Cayley transform: `invSkewCayley (skewCayley K) = K` for
every skew-Hermitian matrix `K`. -/
theorem invSkewCayley_skewCayley {K : Matrix n n ℂ} (hK : Kᴴ = -K) :
    invSkewCayley (skewCayley K) = K := by
  have h := invCayley_cayley (isHermitian_neg_I_smul_of_skewHermitian hK)
  rw [← skewCayley_eq_cayley_neg_I_smul, invCayley_eq_neg_I_smul_invSkewCayley] at h
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  simpa only [smul_smul, hI, one_smul] using congrArg (fun M : Matrix n n ℂ ↦ Complex.I • M) h

/-- For a unitary matrix `U` with `IsUnit (1 + U).det`, `invSkewCayley U` is skew-Hermitian. -/
theorem conjTranspose_invSkewCayley_eq_neg {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hU1 : IsUnit (1 + U).det) :
    (invSkewCayley U)ᴴ = -(invSkewCayley U) := by
  have hU_add : IsUnit (U + 1).det := by rwa [add_comm]
  have hU_add_H : IsUnit (U + 1)ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hU_add.map (starRingEnd ℂ)
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hkey : (U + 1)ᴴ * (invSkewCayley U)ᴴ * (U + 1) =
      (U + 1)ᴴ * (-(invSkewCayley U)) * (U + 1) := by
    have hLHS : (U + 1)ᴴ * (invSkewCayley U)ᴴ * (U + 1) = Uᴴ - U := by
      rw [invSkewCayley_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (U + 1)ᴴ hU_add_H, Matrix.one_mul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_add, Matrix.mul_one,
        Matrix.one_mul, hUU]; abel
    have hRHS : (U + 1)ᴴ * (-(invSkewCayley U)) * (U + 1) = Uᴴ - U := by
      rw [Matrix.mul_neg, Matrix.neg_mul, invSkewCayley_def, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul (U + 1) hU_add, Matrix.mul_one,
        Matrix.conjTranspose_add, Matrix.conjTranspose_one, add_mul, mul_sub, Matrix.mul_one,
        Matrix.one_mul, hUU]; abel
    rw [hLHS, hRHS]
  have h1 := congrArg (fun M : Matrix n n ℂ ↦ (U + 1)ᴴ⁻¹ * M * (U + 1)⁻¹) hkey
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv (U + 1) hU_add, Matrix.mul_one] at h1
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (U + 1)ᴴ hU_add_H,
    Matrix.one_mul] using h1

/-- For a unitary matrix `U` with `IsUnit (1 + U).det`, `invCayley U` is Hermitian. -/
theorem isHermitian_invCayley {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hU1 : IsUnit (1 + U).det) :
    (invCayley U).IsHermitian :=
  isHermitian_neg_I_smul_of_skewHermitian (conjTranspose_invSkewCayley_eq_neg hU hU1)

/-- Right inverse of the skew-Hermitian Cayley transform: `skewCayley (invSkewCayley U) = U`
whenever `IsUnit (1 + U).det`. -/
theorem skewCayley_invSkewCayley {U : Matrix n n ℂ} (hU1 : IsUnit (1 + U).det) :
    skewCayley (invSkewCayley U) = U := by
  have hU_add : IsUnit (U + 1).det := by rwa [add_comm]
  have hsub : 1 - invSkewCayley U = (2 : ℂ) • (U + 1)⁻¹ := by
    calc
      1 - invSkewCayley U = (U + 1) * (U + 1)⁻¹ - (U - 1) * (U + 1)⁻¹ := by
        rw [Matrix.mul_nonsing_inv (U + 1) hU_add, invSkewCayley_def]
      _ = (U + 1 - (U - 1)) * (U + 1)⁻¹ := (sub_mul _ _ _).symm
      _ = ((2 : ℂ) • (1 : Matrix n n ℂ)) * (U + 1)⁻¹ := by
        congr 1; ext i j; simp [two_mul]
      _ = (2 : ℂ) • (U + 1)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hadd : 1 + invSkewCayley U = (2 : ℂ) • (U * (U + 1)⁻¹) := by
    calc
      1 + invSkewCayley U = (U + 1) * (U + 1)⁻¹ + (U - 1) * (U + 1)⁻¹ := by
        rw [Matrix.mul_nonsing_inv (U + 1) hU_add, invSkewCayley_def]
      _ = (U + 1 + (U - 1)) * (U + 1)⁻¹ := (add_mul _ _ _).symm
      _ = ((2 : ℂ) • U) * (U + 1)⁻¹ := by
        congr 1; ext i j; simp [two_mul]
      _ = (2 : ℂ) • (U * (U + 1)⁻¹) := by rw [Matrix.smul_mul]
  have hinv : (1 - invSkewCayley U)⁻¹ = (2 : ℂ)⁻¹ • (U + 1) := by
    rw [hsub]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul,
      Matrix.nonsing_inv_mul (U + 1) hU_add]
  rw [skewCayley_def, hadd, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (U + 1) hU_add, Matrix.mul_one]

/-- Right inverse of the Hermitian Cayley transform: `Matrix.cayley (invCayley U) = U` whenever
`IsUnit (1 + U).det`. -/
theorem cayley_invCayley {U : Matrix n n ℂ} (hU1 : IsUnit (1 + U).det) :
    Matrix.cayley (invCayley U) = U := by
  rw [invCayley_eq_neg_I_smul_invSkewCayley, ← skewCayley_eq_cayley_neg_I_smul]
  exact skewCayley_invSkewCayley hU1

/-- Rational spectral action of `Matrix.cayley A` on the eigenbasis of a Hermitian matrix `A`:
`(Matrix.cayley A).toEuclideanLin (hA.eigenvectorBasis j) =
  ((1 + I * λⱼ) / (1 - I * λⱼ)) • hA.eigenvectorBasis j`. -/
theorem cayley_toEuclideanLin_eigenvectorBasis_rational {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (j : n) :
    (Matrix.cayley A).toEuclideanLin (hA.eigenvectorBasis j) =
      ((1 + Complex.I * (hA.eigenvalues j : ℂ)) /
        (1 - Complex.I * (hA.eigenvalues j : ℂ))) • hA.eigenvectorBasis j := by
  let v := hA.eigenvectorBasis j
  let lam : ℂ := (hA.eigenvalues j : ℂ)
  have hAv : A.toEuclideanLin v = lam • v := by
    ext i
    rw [toEuclideanLin_apply_ofLp]
    simpa [v, lam, RCLike.real_smul_eq_coe_smul] using congrFun (hA.mulVec_eigenvectorBasis j) i
  have hsub : (1 - Complex.I • A).toEuclideanLin v = (1 - Complex.I * lam) • v := by
    rw [map_sub, map_smul, toEuclideanLin_one_eq_id, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, hAv, smul_smul, sub_smul, one_smul]
  have hadd : (1 + Complex.I • A).toEuclideanLin v = (1 + Complex.I * lam) • v := by
    rw [map_add, map_smul, toEuclideanLin_one_eq_id, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, hAv, smul_smul, add_smul, one_smul]
  have hrel : (Matrix.cayley A).toEuclideanLin ((1 - Complex.I * lam) • v) =
      (1 + Complex.I * lam) • v := by
    rw [← hsub, ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq,
      hA.cayley_mul_one_sub_I_smul, hadd]
  have hne : (1 - Complex.I * lam : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [lam] at hre
  rw [map_smul] at hrel
  have hmul := congrArg (fun x : EuclideanSpace ℂ n ↦ (1 - Complex.I * lam)⁻¹ • x) hrel
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul, inv_mul_eq_div] at hmul
  exact hmul

/-- **Cayley transform unitary spectrum bridge.** For every Hermitian matrix `A : Matrix n n ℂ`:
1. `Matrix.cayley A ∈ Matrix.unitaryGroup n ℂ`,
2. `IsUnit (1 + Matrix.cayley A).det`, and
3. every eigenvector `hA.eigenvectorBasis j` is an eigenvector of `(Matrix.cayley A).toEuclideanLin`
   with unit-modulus eigenvalue `exp (↑(2 * Real.arctan (hA.eigenvalues j)) * I) ≠ -1`. -/
theorem cayleyTransform_unitary_spectrum_bridge {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Matrix.cayley A ∈ Matrix.unitaryGroup n ℂ ∧
      IsUnit (1 + Matrix.cayley A).det ∧
      ∀ j : n,
        (Matrix.cayley A).toEuclideanLin (hA.eigenvectorBasis j) =
            Complex.exp (↑(2 * Real.arctan (hA.eigenvalues j)) * Complex.I) •
              hA.eigenvectorBasis j ∧
          ‖Complex.exp (↑(2 * Real.arctan (hA.eigenvalues j)) * Complex.I)‖ = 1 ∧
          Complex.exp (↑(2 * Real.arctan (hA.eigenvalues j)) * Complex.I) ≠ -1 := by
  refine ⟨hA.cayley_mem_unitaryGroup, isUnit_det_one_add_cayley hA, fun j ↦ ?_⟩
  have hexp :
      (1 + Complex.I * (hA.eigenvalues j : ℂ)) / (1 - Complex.I * (hA.eigenvalues j : ℂ)) =
        Complex.exp (↑(2 * Real.arctan (hA.eigenvalues j)) * Complex.I) := by
    rw [mul_comm Complex.I (hA.eigenvalues j : ℂ)]
    exact Complex.one_add_mul_I_div_one_sub_mul_I_eq_exp (hA.eigenvalues j)
  refine ⟨by rw [← hexp]; exact cayley_toEuclideanLin_eigenvectorBasis_rational hA j,
    Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← hexp]
  have hden : 1 - Complex.I * (hA.eigenvalues j : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  intro hneg1
  rw [div_eq_iff hden] at hneg1
  have hre := congrArg Complex.re hneg1
  simp at hre
  linarith

end CayleyTransform

/-! ### Section 4: Hermitian Sylvester inertia triples and Haynsworth Schur-complement additivity -/

section InertiaAndHaynsworth

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Positive inertia index `n₊(A)`: the number of strictly positive eigenvalues of a Hermitian
matrix `A`. -/
noncomputable def posInertia {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ 0 < hA.eigenvalues i).card

/-- Definitional formula for `posInertia`. -/
theorem posInertia_def {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    posInertia hA = (Finset.univ.filter fun i : ι ↦ 0 < hA.eigenvalues i).card := by
  rfl

/-- Negative inertia index `n₋(A)`: the number of strictly negative eigenvalues of a Hermitian
matrix `A`. -/
noncomputable def negInertia {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ hA.eigenvalues i < 0).card

/-- Definitional formula for `negInertia`. -/
theorem negInertia_def {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    negInertia hA = (Finset.univ.filter fun i : ι ↦ hA.eigenvalues i < 0).card := by
  rfl

/-- Zero inertia index (nullity) `n₀(A)`: the number of zero eigenvalues of a Hermitian matrix
`A`. -/
noncomputable def zeroInertia {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ hA.eigenvalues i = 0).card

/-- Definitional formula for `zeroInertia`. -/
theorem zeroInertia_def {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    zeroInertia hA = (Finset.univ.filter fun i : ι ↦ hA.eigenvalues i = 0).card := by
  rfl

/-- The Sylvester inertia triple `(n₊(A), n₋(A), n₀(A))` of a Hermitian matrix `A`. -/
noncomputable def inertiaTriple {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) : ℕ × ℕ × ℕ :=
  (posInertia hA, negInertia hA, zeroInertia hA)

/-- Definitional formula for `inertiaTriple`. -/
theorem inertiaTriple_def {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    inertiaTriple hA = (posInertia hA, negInertia hA, zeroInertia hA) := by
  rfl

/-- The three inertia indices sum to the ambient dimension `Fintype.card ι`. -/
theorem posInertia_add_negInertia_add_zeroInertia {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    posInertia hA + negInertia hA + zeroInertia hA = Fintype.card ι :=
  card_trichotomy hA.eigenvalues

/-- The difference of positive and negative inertia indices equals `hA.signature`. -/
theorem posInertia_sub_negInertia_eq_signature {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (posInertia hA : ℤ) - (negInertia hA : ℤ) = hA.signature := by
  rw [hA.signature_def, posInertia_def, negInertia_def, sum_sign_eq_card_sub_card]

/-- The sum of positive and negative inertia indices equals `A.rank`. -/
theorem posInertia_add_negInertia_eq_rank {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    posInertia hA + negInertia hA = A.rank := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix ι ι 𝕜) *
      Matrix.diagonal (fun i : ι ↦ (hA.eigenvalues i : 𝕜)) *
      (hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]; rfl
  have hU : IsUnit ((hA.eigenvectorUnitary : Matrix ι ι 𝕜)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have hUH : IsUnit ((hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact hU.map (starRingEnd 𝕜)
  have hrank : A.rank = (Matrix.diagonal (fun i : ι ↦ (hA.eigenvalues i : 𝕜))).rank := by
    conv_lhs => rw [hspec]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUH,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU]
  rw [hrank, Matrix.rank_diagonal, Fintype.card_subtype]
  have hdisj :
      Disjoint (Finset.univ.filter fun i : ι ↦ 0 < hA.eigenvalues i)
        (Finset.univ.filter fun i : ι ↦ hA.eigenvalues i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ hp hn ↦ not_lt.mpr hp.le hn
  rw [posInertia_def, negInertia_def, ← Finset.card_union_of_disjoint hdisj]
  congr 1; ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    RCLike.ofReal_eq_zero]
  exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩

/-- The zero inertia index equals the dimension of `LinearMap.ker A.mulVecLin`. -/
theorem zeroInertia_eq_finrank_ker {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    zeroInertia hA = Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) := by
  have hsum := posInertia_add_negInertia_add_zeroInertia hA
  have hrank := posInertia_add_negInertia_eq_rank hA
  have hrn : A.rank + Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = Fintype.card ι := by
    simpa [Matrix.rank, Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  omega

/-- Negating a Hermitian matrix swaps its positive and negative inertia indices and preserves
its nullity. -/
theorem inertiaTriple_neg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    inertiaTriple hA.neg = (negInertia hA, posInertia hA, zeroInertia hA) := by
  have hsum1 := posInertia_add_negInertia_add_zeroInertia hA.neg
  have hsum2 := posInertia_add_negInertia_add_zeroInertia hA
  have hsig1 := posInertia_sub_negInertia_eq_signature hA.neg
  have hsig2 := posInertia_sub_negInertia_eq_signature hA
  have hrank1 := posInertia_add_negInertia_eq_rank hA.neg
  have hrank2 := posInertia_add_negInertia_eq_rank hA
  rw [hA.signature_neg] at hsig1; rw [Matrix.rank_neg] at hrank1
  rw [inertiaTriple_def]; ext <;> dsimp <;> omega

/-- Inertia triple of a real diagonal matrix embedded into `Matrix ι ι 𝕜`. -/
theorem inertiaTriple_diagonal (d : ι → ℝ) :
    inertiaTriple (Matrix.isHermitian_diagonal_of_self_adjoint (fun i : ι ↦ (d i : 𝕜))
        (by ext i; simp)) =
      ((Finset.univ.filter fun i : ι ↦ 0 < d i).card,
       (Finset.univ.filter fun i : ι ↦ d i < 0).card,
       (Finset.univ.filter fun i : ι ↦ d i = 0).card) := by
  let hD := Matrix.isHermitian_diagonal_of_self_adjoint (fun i : ι ↦ (d i : 𝕜)) (by ext i; simp)
  have hsum := posInertia_add_negInertia_add_zeroInertia hD
  have hsig := posInertia_sub_negInertia_eq_signature hD
  have hrank := posInertia_add_negInertia_eq_rank hD
  have hsigD : hD.signature =
      ((Finset.univ.filter fun i : ι ↦ 0 < d i).card : ℤ) -
        ((Finset.univ.filter fun i : ι ↦ d i < 0).card : ℤ) := by
    rw [Matrix.IsHermitian.signature_diagonal, sum_sign_eq_card_sub_card]
  have hrankD : (Matrix.diagonal fun i : ι ↦ (d i : 𝕜)).rank =
      (Finset.univ.filter fun i : ι ↦ 0 < d i).card +
        (Finset.univ.filter fun i : ι ↦ d i < 0).card := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hdisj :
        Disjoint (Finset.univ.filter fun i : ι ↦ 0 < d i)
          (Finset.univ.filter fun i : ι ↦ d i < 0) :=
      Finset.disjoint_filter.mpr fun _ _ hp hn ↦ not_lt.mpr hp.le hn
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq,
      RCLike.ofReal_eq_zero]
    exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have hcardD := card_trichotomy d
  rw [inertiaTriple_def]
  change (posInertia hD, negInertia hD, zeroInertia hD) = _
  ext <;> dsimp <;> omega

/-- Additivity of Sylvester inertia triples along block-diagonal Hermitian matrices. -/
theorem inertiaTriple_fromBlocks_zero {A : Matrix ι ι 𝕜} {B : Matrix κ κ 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    inertiaTriple (hA.fromBlocks Matrix.conjTranspose_zero hB) =
      (posInertia hA + posInertia hB, negInertia hA + negInertia hB,
        zeroInertia hA + zeroInertia hB) := by
  let hM := hA.fromBlocks Matrix.conjTranspose_zero hB
  have hsumM := posInertia_add_negInertia_add_zeroInertia hM
  have hsumA := posInertia_add_negInertia_add_zeroInertia hA
  have hsumB := posInertia_add_negInertia_add_zeroInertia hB
  have hsigM := posInertia_sub_negInertia_eq_signature hM
  have hsigA := posInertia_sub_negInertia_eq_signature hA
  have hsigB := posInertia_sub_negInertia_eq_signature hB
  have hrankM := posInertia_add_negInertia_eq_rank hM
  have hrankA := posInertia_add_negInertia_eq_rank hA
  have hrankB := posInertia_add_negInertia_eq_rank hB
  have hsig_add : hM.signature = hA.signature + hB.signature := hA.signature_fromBlocks_zero hB
  have hrank_add : (Matrix.fromBlocks A (0 : Matrix ι κ 𝕜) (0 : Matrix κ ι 𝕜) B).rank =
      A.rank + B.rank := rank_fromBlocks_zero_aux A B
  rw [Fintype.card_sum] at hsumM
  rw [inertiaTriple_def]
  change (posInertia hM, negInertia hM, zeroInertia hM) = _
  ext <;> dsimp <;> omega

/-- **Sylvester's law of inertia for Hermitian `*`-congruence.** For every invertible matrix `P`
(`IsUnit P.det`) and Hermitian matrix `A`, the congruent matrix `P * A * Pᴴ` has the exact same
signature and Sylvester inertia triple `(n₊, n₋, n₀)` as `A`. -/
theorem hermitianSignature_sylvester_congruence {A P : Matrix ι ι 𝕜}
    (hP : IsUnit P.det) (hA : A.IsHermitian) :
    (Matrix.isHermitian_mul_mul_conjTranspose P hA).signature = hA.signature ∧
      inertiaTriple (Matrix.isHermitian_mul_mul_conjTranspose P hA) = inertiaTriple hA := by
  let hB := Matrix.isHermitian_mul_mul_conjTranspose P hA
  have hsig : hB.signature = hA.signature := hA.signature_congr hP
  refine ⟨hsig, ?_⟩
  have hPH : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP.map (starRingEnd 𝕜)
  have hrank : (P * A * Pᴴ).rank = A.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPH,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]
  have hsumB := posInertia_add_negInertia_add_zeroInertia hB
  have hsumA := posInertia_add_negInertia_add_zeroInertia hA
  have hsigB := posInertia_sub_negInertia_eq_signature hB
  have hsigA := posInertia_sub_negInertia_eq_signature hA
  have hrankB := posInertia_add_negInertia_eq_rank hB
  have hrankA := posInertia_add_negInertia_eq_rank hA
  rw [inertiaTriple_def, inertiaTriple_def]
  change (posInertia hB, negInertia hB, zeroInertia hB) =
    (posInertia hA, negInertia hA, zeroInertia hA)
  ext <;> dsimp <;> omega

private theorem haynsworth_congr_finish {M P : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜}
    {X : Matrix ι ι 𝕜} {Y : Matrix κ κ 𝕜} (hP : IsUnit P.det) (hM : M.IsHermitian)
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (heq : P * M * Pᴴ = Matrix.fromBlocks X (0 : Matrix ι κ 𝕜) (0 : Matrix κ ι 𝕜) Y) :
    hM.signature = hX.signature + hY.signature ∧
      posInertia hM = posInertia hX + posInertia hY ∧
      negInertia hM = negInertia hX + negInertia hY ∧
      zeroInertia hM = zeroInertia hX + zeroInertia hY := by
  have hcongr := hermitianSignature_sylvester_congruence hP hM
  have hsig_eq : (Matrix.isHermitian_mul_mul_conjTranspose P hM).signature =
      (hX.fromBlocks Matrix.conjTranspose_zero hY).signature := by
    have key : ∀ {U V : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hU : U.IsHermitian) (hV : V.IsHermitian),
        U = V → hU.signature = hV.signature := by rintro U _ hU hV rfl; rfl
    exact key _ _ heq
  have htrip_eq : inertiaTriple (Matrix.isHermitian_mul_mul_conjTranspose P hM) =
      inertiaTriple (hX.fromBlocks Matrix.conjTranspose_zero hY) := by
    have key : ∀ {U V : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hU : U.IsHermitian) (hV : V.IsHermitian),
        U = V → inertiaTriple hU = inertiaTriple hV := by rintro U _ hU hV rfl; rfl
    exact key _ _ heq
  have hsig_final : hM.signature = hX.signature + hY.signature := by
    rw [← hcongr.1, hsig_eq, hX.signature_fromBlocks_zero hY]
  have htrip_final : inertiaTriple hM =
      (posInertia hX + posInertia hY, negInertia hX + negInertia hY,
        zeroInertia hX + zeroInertia hY) := by
    rw [← hcongr.2, htrip_eq, inertiaTriple_fromBlocks_zero hX hY]
  rw [inertiaTriple_def] at htrip_final
  exact ⟨hsig_final, congrArg Prod.fst htrip_final,
    congrArg (fun p ↦ p.2.1) htrip_final, congrArg (fun p ↦ p.2.2) htrip_final⟩

omit [Fintype κ] [DecidableEq κ] in
/-- Hermiticity of the upper-left Schur complement `D - Bᴴ * A⁻¹ * B`. -/
theorem isHermitian_schurComplement₁₁ {A : Matrix ι ι 𝕜} (B : Matrix ι κ 𝕜) {D : Matrix κ κ 𝕜}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (D - Bᴴ * A⁻¹ * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    hA.eq, hD.eq, Matrix.mul_assoc]

/-- **Haynsworth inertia additivity (upper-left Schur complement).** For a Hermitian block matrix
`M = fromBlocks A B Bᴴ D` with invertible `A`, let `S = D - Bᴴ * A⁻¹ * B` be the Schur complement.
Then `signature(M) = signature(A) + signature(S)` and each of `posInertia`, `negInertia`, and
`zeroInertia` is additive across `A` and `S`. -/
theorem haynsworth_inertia_additivity₁₁ {A : Matrix ι ι 𝕜} (B : Matrix ι κ 𝕜) {D : Matrix κ κ 𝕜}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hA_unit : IsUnit A.det) :
    let hM : (Matrix.fromBlocks A B Bᴴ D).IsHermitian := hA.fromBlocks rfl hD
    let hS : (D - Bᴴ * A⁻¹ * B).IsHermitian := isHermitian_schurComplement₁₁ B hA hD
    hM.signature = hA.signature + hS.signature ∧
      posInertia hM = posInertia hA + posInertia hS ∧
      negInertia hM = negInertia hA + negInertia hS ∧
      zeroInertia hM = zeroInertia hA + zeroInertia hS := by
  intro hM hS
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 :=
    Matrix.fromBlocks (1 : Matrix ι ι 𝕜) 0 (-Bᴴ * A⁻¹) (1 : Matrix κ κ 𝕜)
  have hL_unit : IsUnit L.det := by simp [L]
  have hLH : Lᴴ = Matrix.fromBlocks (1 : Matrix ι ι 𝕜) (-A⁻¹ * B) 0 (1 : Matrix κ κ 𝕜) := by
    simp only [L, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, hA.eq, Matrix.neg_mul]
  refine haynsworth_congr_finish hL_unit hM hA hS ?_
  rw [hLH]
  simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg]
  have h1 : -(Bᴴ * A⁻¹ * A) + Bᴴ = 0 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one, neg_add_cancel]
  have h2 : -(A * (A⁻¹ * B)) + B = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mul, neg_add_cancel]
  refine Matrix.fromBlocks_inj.mpr ⟨rfl, h2, h1, ?_⟩
  rw [h1, Matrix.zero_mul, neg_zero, zero_add, neg_add_eq_sub]

omit [Fintype ι] [DecidableEq ι] in
/-- Hermiticity of the lower-right Schur complement `A - B * D⁻¹ * Bᴴ`. -/
theorem isHermitian_schurComplement₂₂ {A : Matrix ι ι 𝕜} (B : Matrix ι κ 𝕜) {D : Matrix κ κ 𝕜}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (A - B * D⁻¹ * Bᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    hA.eq, hD.eq, Matrix.mul_assoc]

/-- **Haynsworth inertia additivity (lower-right Schur complement).** For a Hermitian block matrix
`M = fromBlocks A B Bᴴ D` with invertible `D`, let `S' = A - B * D⁻¹ * Bᴴ` be the lower-right
Schur complement. Then `signature(M) = signature(S') + signature(D)` and each of `posInertia`,
`negInertia`, and `zeroInertia` is additive across `S'` and `D`. -/
theorem haynsworth_inertia_additivity₂₂ {A : Matrix ι ι 𝕜} (B : Matrix ι κ 𝕜) {D : Matrix κ κ 𝕜}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hD_unit : IsUnit D.det) :
    let hM : (Matrix.fromBlocks A B Bᴴ D).IsHermitian := hA.fromBlocks rfl hD
    let hS' : (A - B * D⁻¹ * Bᴴ).IsHermitian := isHermitian_schurComplement₂₂ B hA hD
    hM.signature = hS'.signature + hD.signature ∧
      posInertia hM = posInertia hS' + posInertia hD ∧
      negInertia hM = negInertia hS' + negInertia hD ∧
      zeroInertia hM = zeroInertia hS' + zeroInertia hD := by
  intro hM hS'
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 :=
    Matrix.fromBlocks (1 : Matrix ι ι 𝕜) (-B * D⁻¹) 0 (1 : Matrix κ κ 𝕜)
  have hU_unit : IsUnit U.det := by simp [U]
  have hUH : Uᴴ = Matrix.fromBlocks (1 : Matrix ι ι 𝕜) 0 (-D⁻¹ * Bᴴ) (1 : Matrix κ κ 𝕜) := by
    simp only [U, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_nonsing_inv, hD.eq, Matrix.neg_mul]
  refine haynsworth_congr_finish hU_unit hM hS' hD ?_
  rw [hUH]
  simp only [U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
  have h1 : B + -(B * D⁻¹ * D) = 0 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul D hD_unit, Matrix.mul_one, add_neg_cancel]
  have h2 : Bᴴ + -(D * (D⁻¹ * Bᴴ)) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD_unit, Matrix.one_mul, add_neg_cancel]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, h1, h2, rfl⟩
  rw [h1, Matrix.zero_mul, neg_zero, add_zero, sub_eq_add_neg]

end InertiaAndHaynsworth

/-! ### Section 5: Concrete non-degenerate witnesses -/

section ConcreteWitnesses

private theorem inertiaTriple_fin_one_real (a : ℝ)
    (hA : (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian) :
    inertiaTriple hA =
      ((Finset.univ.filter fun _ : Fin 1 ↦ 0 < a).card,
       (Finset.univ.filter fun _ : Fin 1 ↦ a < 0).card,
       (Finset.univ.filter fun _ : Fin 1 ↦ a = 0).card) := by
  have hdiag : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ a) := by
    ext i j; fin_cases i; fin_cases j; simp
  have key : ∀ {X : Matrix (Fin 1) (Fin 1) ℝ} (hX : X.IsHermitian),
      X = Matrix.diagonal (fun _ : Fin 1 ↦ a) →
        inertiaTriple hX =
          ((Finset.univ.filter fun _ : Fin 1 ↦ 0 < a).card,
           (Finset.univ.filter fun _ : Fin 1 ↦ a < 0).card,
           (Finset.univ.filter fun _ : Fin 1 ↦ a = 0).card) := by
    rintro X hX rfl
    simpa using inertiaTriple_diagonal (𝕜 := ℝ) (fun _ : Fin 1 ↦ a)
  exact key hA hdiag

/-- Non-degenerate rank-1 diagonal singular-value inversion witness on `!![(3 : ℝ), 0; 0, 0]`:
nonzero singular value `3` inverts to `3⁻¹` and the zero singular value stays `0`. -/
theorem witness_rankOne_singularValue_moorePenrose_inv :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(3 : ℝ), 0; 0, 0]
    A.toEuclideanLin.singularValues 0 = 3 ∧
      A.toEuclideanLin.singularValues 1 = 0 ∧
      A.toEuclideanLin.moorePenroseInverse.singularValues 0 = (3 : ℝ)⁻¹ ∧
      A.toEuclideanLin.moorePenroseInverse.singularValues 1 = 0 := by
  intro A
  let d : Fin 2 → ℝ := ![3, 0]
  have hlin : A.toEuclideanLin =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Matrix.diagonal d) := by
    have hAdiag : A = Matrix.diagonal d := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, d]
    rw [hAdiag, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hanti : Antitone fun k : Fin 2 ↦ ‖d k‖ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hσ0 : A.toEuclideanLin.singularValues 0 = 3 := by
    rw [hlin]
    simpa [d] using Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ) d
      (Equiv.refl (Fin 2)) hanti 0
  have hσ1 : A.toEuclideanLin.singularValues 1 = 0 := by
    rw [hlin]
    simpa [d] using Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ) d
      (Equiv.refl (Fin 2)) hanti 1
  have hrank : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = 1 := by
    have h0 : ¬ Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ 0 := by
      rw [← LinearMap.singularValues_eq_zero_iff_le_finrank_range, hσ0]; norm_num
    have h1 : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ 1 := by
      rw [← LinearMap.singularValues_eq_zero_iff_le_finrank_range, hσ1]
    omega
  refine ⟨hσ0, hσ1, ?_, ?_⟩
  · simpa [hrank, hσ0] using singularValue_moorePenrose_inv A.toEuclideanLin (k := 0) (by omega)
  · exact singularValue_moorePenrose_eq_zero_of_rank_le A.toEuclideanLin (k := 1) (by omega)

/-- Non-degenerate `2 × 2` Hermitian Cayley unitary spectrum witness on `!![(1 : ℂ), 0; 0, -1]`. -/
theorem witness_cayley_unitary_spectrum_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]
    ∃ hA : A.IsHermitian,
      Matrix.cayley A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
        IsUnit (1 + Matrix.cayley A).det ∧
        invCayley (Matrix.cayley A) = A ∧
        ∀ j : Fin 2,
          ‖Complex.exp (↑(2 * Real.arctan (hA.eigenvalues j)) * Complex.I)‖ = 1 ∧
            Complex.exp (↑(2 * Real.arctan (hA.eigenvalues j)) * Complex.I) ≠ -1 := by
  intro A
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hbridge := cayleyTransform_unitary_spectrum_bridge hA
  exact ⟨hA, hbridge.1, hbridge.2.1, invCayley_cayley hA,
    fun j ↦ ⟨(hbridge.2.2 j).2.1, (hbridge.2.2 j).2.2⟩⟩

/-- Non-degenerate `2 × 2` skew-Hermitian Cayley witness on `!![(0 : ℂ), -1; 1, 0]`. -/
theorem witness_skewCayley_unitary_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), -1; 1, 0]
    Kᴴ = -K ∧
      skewCayley K ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      invSkewCayley (skewCayley K) = K := by
  intro K
  have hK : Kᴴ = -K := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  exact ⟨hK, skewCayley_mem_unitaryGroup hK, invSkewCayley_skewCayley hK⟩

/-- Non-degenerate `2 × 2` indefinite Haynsworth Schur-complement witness on
`fromBlocks !![1] !![1] !![1]ᴴ !![0]` (representing `!![1, 1; 1, 0]`): inertia `(1, 1, 0)` and
signature `0`. -/
theorem witness_haynsworth_indefinite_fin_two :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let D : Matrix (Fin 1) (Fin 1) ℝ := !![(0 : ℝ)]
    ∃ hM : (Matrix.fromBlocks A B Bᴴ D).IsHermitian,
      hM.signature = 0 ∧ inertiaTriple hM = (1, 1, 0) := by
  intro A B D
  have hA : A.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [A]
  have hD : D.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [D]
  have hA_unit : IsUnit A.det := by simp [A]
  have hhay := haynsworth_inertia_additivity₁₁ B hA hD hA_unit
  have hS_eq : D - Bᴴ * A⁻¹ * B = !![(-1 : ℝ)] := by
    have hA1 : A = 1 := by ext a b; fin_cases a; fin_cases b; simp [A]
    ext i j; fin_cases i; fin_cases j
    simp [D, B, hA1, Matrix.mul_apply]
  have hA_trip : inertiaTriple hA = (1, 0, 0) := by
    have h := inertiaTriple_fin_one_real 1 hA; norm_num at h; exact h
  have hS_trip : inertiaTriple (isHermitian_schurComplement₁₁ B hA hD) = (0, 1, 0) := by
    have key : ∀ {X : Matrix (Fin 1) (Fin 1) ℝ} (hX : X.IsHermitian),
        X = !![(-1 : ℝ)] → inertiaTriple hX = (0, 1, 0) := by
      rintro X hX rfl; have h := inertiaTriple_fin_one_real (-1) hX; norm_num at h; exact h
    exact key _ hS_eq
  rw [inertiaTriple_def, Prod.mk.injEq, Prod.mk.injEq] at hA_trip hS_trip
  rcases hA_trip with ⟨hpA, hnA, hzA⟩
  rcases hS_trip with ⟨hpS, hnS, hzS⟩
  rcases hhay with ⟨hsig, hp, hn, hz⟩
  refine ⟨hA.fromBlocks rfl hD, ?_, ?_⟩
  · have hsigA := posInertia_sub_negInertia_eq_signature hA
    have hsigS := posInertia_sub_negInertia_eq_signature (isHermitian_schurComplement₁₁ B hA hD)
    omega
  · rw [inertiaTriple_def, hp, hn, hz, hpA, hnA, hzA, hpS, hnS, hzS]

/-- Non-degenerate `2 × 2` singular positive-semidefinite Haynsworth Schur-complement witness on
`fromBlocks !![1] !![1] !![1]ᴴ !![1]` (representing `!![1, 1; 1, 1]`): inertia `(1, 0, 1)` and
signature `1`. -/
theorem witness_haynsworth_singular_psd_fin_two :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let D : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    ∃ hM : (Matrix.fromBlocks A B Bᴴ D).IsHermitian,
      hM.signature = 1 ∧ inertiaTriple hM = (1, 0, 1) := by
  intro A B D
  have hA : A.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [A]
  have hD : D.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [D]
  have hA_unit : IsUnit A.det := by simp [A]
  have hhay := haynsworth_inertia_additivity₁₁ B hA hD hA_unit
  have hS_eq : D - Bᴴ * A⁻¹ * B = !![(0 : ℝ)] := by
    have hA1 : A = 1 := by ext a b; fin_cases a; fin_cases b; simp [A]
    ext i j; fin_cases i; fin_cases j
    simp [D, B, hA1, Matrix.mul_apply]
  have hA_trip : inertiaTriple hA = (1, 0, 0) := by
    have h := inertiaTriple_fin_one_real 1 hA; norm_num at h; exact h
  have hS_trip : inertiaTriple (isHermitian_schurComplement₁₁ B hA hD) = (0, 0, 1) := by
    have key : ∀ {X : Matrix (Fin 1) (Fin 1) ℝ} (hX : X.IsHermitian),
        X = !![(0 : ℝ)] → inertiaTriple hX = (0, 0, 1) := by
      rintro X hX rfl; have h := inertiaTriple_fin_one_real 0 hX; norm_num at h; exact h
    exact key _ hS_eq
  rw [inertiaTriple_def, Prod.mk.injEq, Prod.mk.injEq] at hA_trip hS_trip
  rcases hA_trip with ⟨hpA, hnA, hzA⟩
  rcases hS_trip with ⟨hpS, hnS, hzS⟩
  rcases hhay with ⟨hsig, hp, hn, hz⟩
  refine ⟨hA.fromBlocks rfl hD, ?_, ?_⟩
  · have hsigA := posInertia_sub_negInertia_eq_signature hA
    have hsigS := posInertia_sub_negInertia_eq_signature (isHermitian_schurComplement₁₁ B hA hD)
    omega
  · rw [inertiaTriple_def, hp, hn, hz, hpA, hnA, hzA, hpS, hnS, hzS]

end ConcreteWitnesses

end LinearAlgebra.MoorePenroseInterop
