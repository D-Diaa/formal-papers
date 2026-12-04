module

public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

/-!
# Spatial Artin–Wedderburn Decomposition of Finite-Dimensional Von Neumann Algebras

This module establishes the spatial Artin–Wedderburn structure theorem for concrete von Neumann
algebras `M : VonNeumannAlgebra H` acting on a finite-dimensional complex Hilbert space `H`:
there exist block dimensions `k : ℕ`, `α n : Fin k → ℕ` with `α i > 0` and `n i > 0`, and a
unitary equivalence `U : H ≃ₗᵢ[ℂ] BlockHilbertSpace k α n` conjugating `M` onto the concrete
block-matrix algebra `blockMatrixAlgebra k α n` of operators `⨁ᵢ (Aᵢ ⊗ I_{nᵢ})`, `M.commutant`
onto `blockCommutantAlgebra k α n` of operators `⨁ᵢ (I_{αᵢ} ⊗ Bᵢ)`, and the central projections
`blockProj k α n i` back to the minimal central projections of `M`.

Alongside the spatial decomposition, this module provides four structural consequences for
finite-dimensional concrete von Neumann algebras:
- linear spanning of `M` by its unitary group (and extraction of a finite unitary spanning set);
- membership in `M` of the positive self-adjoint inverse square root of any positive invertible
  element of `M`;
- correspondence between two-sided ideals of `M` and central `*`-projections;
- innerness of every unital `⋆`-automorphism of `H →L[ℂ] H`.

## Main declarations

- `VonNeumannAlgebra.conjStarAlgEquiv`, `VonNeumannAlgebra.conjStarAlgEquiv_commutant`,
  `VonNeumannAlgebra.conjStarAlgEquiv_center`,
  `VonNeumannAlgebra.isMinimalProj_conjStarAlgEquiv_iff`: unitary conjugation `⋆`-algebra
  equivalence and its preservation of commutants, centers, and minimal projections.
- `VonNeumannAlgebra.BlockHilbertSpace`, `VonNeumannAlgebra.blockDiagOp`,
  `VonNeumannAlgebra.blockProj`, `VonNeumannAlgebra.blockMatrixAlgebra`,
  `VonNeumannAlgebra.blockCommutantAlgebra`, `VonNeumannAlgebra.commutant_blockMatrixAlgebra`,
  `VonNeumannAlgebra.commutant_blockCommutantAlgebra`,
  `VonNeumannAlgebra.isMinimalProj_center_blockProj`: canonical block-tensor Hilbert space and
  its mutually commutant block-matrix model von Neumann algebras.
- `VonNeumannAlgebra.exists_spatialDecomposition_of_finiteDimensional`: spatial
  Artin–Wedderburn decomposition of every von Neumann algebra on a finite-dimensional complex
  Hilbert space.
- `VonNeumannAlgebra.span_unitary_eq_toSubmodule`,
  `VonNeumannAlgebra.exists_finite_unitary_span`,
  `VonNeumannAlgebra.exists_inv_sqrt_mem`,
  `VonNeumannAlgebra.exists_centralProj_of_twoSidedIdeal`,
  `VonNeumannAlgebra.exists_unitary_conj_of_starAlgEquiv`: unitary span, inverse square-root
  closure, central-projection ideal classification, and innerness of `⋆`-automorphisms of
  `H →L[ℂ] H`.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct TensorProduct

namespace VonNeumannAlgebra

universe u v

/-! ### Section 1: Unitary Conjugation Equivalence -/

section UnitaryConjugation

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The unital `⋆`-algebra equivalence `(H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K)` given by conjugation
`T ↦ U ∘ T ∘ U⁻¹` by a linear isometric equivalence `U : H ≃ₗᵢ[ℂ] K`. -/
noncomputable def conjStarAlgEquiv (U : H ≃ₗᵢ[ℂ] K) : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K) :=
  U.conjStarAlgEquiv

/-- Formula for `VonNeumannAlgebra.conjStarAlgEquiv` as composition with `U` and `U.symm`. -/
theorem conjStarAlgEquiv_apply (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    conjStarAlgEquiv U T =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `VonNeumannAlgebra.conjStarAlgEquiv`. -/
@[simp] theorem conjStarAlgEquiv_apply_apply (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) (y : K) :
    conjStarAlgEquiv U T y = U (T (U.symm y)) := rfl

/-- Formula for the inverse of `VonNeumannAlgebra.conjStarAlgEquiv`. -/
theorem conjStarAlgEquiv_symm_apply (U : H ≃ₗᵢ[ℂ] K) (S : K →L[ℂ] K) :
    (conjStarAlgEquiv U).symm S =
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap := rfl

/-- The inverse of `VonNeumannAlgebra.conjStarAlgEquiv U` is `conjStarAlgEquiv U.symm`. -/
@[simp] theorem conjStarAlgEquiv_symm (U : H ≃ₗᵢ[ℂ] K) :
    (conjStarAlgEquiv U).symm = conjStarAlgEquiv U.symm := rfl

/-- If `U` conjugates `M` onto `N`, then `U` conjugates `M.commutant` onto `N.commutant`. -/
theorem conjStarAlgEquiv_commutant {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (U : H ≃ₗᵢ[ℂ] K)
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ conjStarAlgEquiv U T ∈ N) (T : H →L[ℂ] H) :
    T ∈ M.commutant ↔ conjStarAlgEquiv U T ∈ N.commutant := by
  simp only [mem_commutant_iff]
  refine ⟨fun hT R hRN ↦ ?_, fun hT S hSM ↦ ?_⟩
  · let S := (conjStarAlgEquiv U).symm R
    have hSR : conjStarAlgEquiv U S = R := (conjStarAlgEquiv U).apply_symm_apply R
    have hcomm := congrArg (conjStarAlgEquiv U) (hT S ((hMN S).mpr (hSR.symm ▸ hRN)))
    rwa [map_mul, map_mul, hSR] at hcomm
  · have hcomm := hT (conjStarAlgEquiv U S) ((hMN S).mp hSM)
    rw [← map_mul, ← map_mul] at hcomm
    exact EquivLike.injective (conjStarAlgEquiv U) hcomm

/-- If `U` conjugates `M` onto `N`, then `U` conjugates `M.center` onto `N.center`. -/
theorem conjStarAlgEquiv_center {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (U : H ≃ₗᵢ[ℂ] K)
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ conjStarAlgEquiv U T ∈ N) (T : H →L[ℂ] H) :
    T ∈ M.center ↔ conjStarAlgEquiv U T ∈ N.center := by
  simp only [mem_center_iff]
  exact and_congr (hMN T) (conjStarAlgEquiv_commutant U hMN T)

/-- If `U` conjugates `M` onto `N`, then `U` preserves minimal projections. -/
theorem isMinimalProj_conjStarAlgEquiv_iff {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (U : H ≃ₗᵢ[ℂ] K)
    (hMN : ∀ T : H →L[ℂ] H, T ∈ M ↔ conjStarAlgEquiv U T ∈ N) (p : H →L[ℂ] H) :
    M.IsMinimalProj p ↔ N.IsMinimalProj (conjStarAlgEquiv U p) := by
  let Φ := conjStarAlgEquiv U
  have hinj : Function.Injective Φ := EquivLike.injective Φ
  have hisp : ∀ x : H →L[ℂ] H, IsStarProjection (Φ x) ↔ IsStarProjection x := fun x ↦
    ⟨fun h ↦ ⟨hinj (by rw [map_mul]; exact h.isIdempotentElem.eq),
        hinj (by rw [map_star]; exact h.isSelfAdjoint.star_eq)⟩,
      fun h ↦ ⟨by change Φ x * Φ x = Φ x; rw [← map_mul, h.isIdempotentElem.eq],
        by change star (Φ x) = Φ x; rw [← map_star, h.isSelfAdjoint.star_eq]⟩⟩
  simp only [isMinimalProj_iff]
  refine ⟨fun ⟨hpM, hp, hpne, hmin⟩ ↦ ⟨(hMN p).mp hpM, (hisp p).mpr hp,
      fun h0 ↦ hpne (hinj (h0.trans (map_zero Φ).symm)), fun q hqN hq hqp ↦ ?_⟩,
    fun ⟨hpN, hp, hpne, hmin⟩ ↦ ⟨(hMN p).mpr hpN, (hisp p).mp hp,
      fun h0 ↦ hpne (by simp [h0]), fun q hqM hq hqp ↦ ?_⟩⟩
  · let q' := Φ.symm q
    have hqq' : Φ q' = q := Φ.apply_symm_apply q
    have hq'p : q' * p = q' := hinj (by rw [map_mul, hqq']; exact hqp)
    rcases hmin q' ((hMN q').mpr (hqq'.symm ▸ hqN)) ((hisp q').mp (hqq'.symm ▸ hq)) hq'p with
      h0 | h1
    · left; rw [← hqq', h0, map_zero]
    · right; rw [← hqq', h1]
  · rcases hmin (Φ q) ((hMN q).mp hqM) ((hisp q).mpr hq) (by rw [← map_mul, hqp]) with h0 | h1
    · left; exact hinj (h0.trans (map_zero Φ).symm)
    · right; exact hinj h1

end UnitaryConjugation

/-! ### Section 2: Concrete Block-Tensor Hilbert Space and Model Algebras -/

section BlockModel

/-- Canonical finite-dimensional block-tensor complex Hilbert space
$\bigoplus_{i < k} (\mathbb{C}^{\alpha_i} \otimes \mathbb{C}^{n_i})$ endowed with the $\ell^2$
direct-sum inner product. -/
def BlockHilbertSpace (k : ℕ) (α n : Fin k → ℕ) : Type :=
  PiLp 2 (fun i : Fin k ↦ EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))

namespace BlockHilbertSpace

/-- Normed additive commutative group structure on `BlockHilbertSpace k α n`. -/
noncomputable instance instNormedAddCommGroup (k : ℕ) (α n : Fin k → ℕ) :
    NormedAddCommGroup (BlockHilbertSpace k α n) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 (fun i : Fin k ↦
    EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))))

/-- Complex Hilbert inner product structure on `BlockHilbertSpace k α n`. -/
noncomputable instance instInnerProductSpace (k : ℕ) (α n : Fin k → ℕ) :
    InnerProductSpace ℂ (BlockHilbertSpace k α n) :=
  inferInstanceAs (InnerProductSpace ℂ (PiLp 2 (fun i : Fin k ↦
    EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))))

/-- Completeness of `BlockHilbertSpace k α n`. -/
instance instCompleteSpace (k : ℕ) (α n : Fin k → ℕ) : CompleteSpace (BlockHilbertSpace k α n) :=
  inferInstanceAs (CompleteSpace (PiLp 2 (fun i : Fin k ↦
    EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))))

/-- Finite-dimensionality of `BlockHilbertSpace k α n` over `ℂ`. -/
instance instFiniteDimensional (k : ℕ) (α n : Fin k → ℕ) :
    FiniteDimensional ℂ (BlockHilbertSpace k α n) :=
  (WithLp.linearEquiv 2 ℂ
    (∀ i : Fin k, EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))).symm
    |>.finiteDimensional

/-- `DFunLike` instance evaluating a vector in `BlockHilbertSpace k α n` at its `i`-th block. -/
instance instDFunLike (k : ℕ) (α n : Fin k → ℕ) :
    DFunLike (BlockHilbertSpace k α n) (Fin k)
      (fun i ↦ EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) where
  coe x := WithLp.ofLp x
  coe_injective _ _ h := PiLp.ext (congrFun h)

/-- Extensionality for `BlockHilbertSpace k α n`. -/
@[ext] theorem ext {k : ℕ} {α n : Fin k → ℕ} {x y : BlockHilbertSpace k α n}
    (h : ∀ i : Fin k, x i = y i) : x = y := DFunLike.ext _ _ h

/-- Construct a vector in `BlockHilbertSpace k α n` from a family of block coordinates. -/
def ofFun {k : ℕ} {α n : Fin k → ℕ}
    (f : ∀ i : Fin k, EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    BlockHilbertSpace k α n := WithLp.toLp 2 f

/-- Coordinate evaluation of `BlockHilbertSpace.ofFun`. -/
@[simp] theorem ofFun_apply {k : ℕ} {α n : Fin k → ℕ}
    (f : ∀ i : Fin k, EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))
    (i : Fin k) : ofFun f i = f i := rfl

/-- Zero vector in `BlockHilbertSpace k α n` vanishes on every block. -/
@[simp] theorem zero_apply {k : ℕ} {α n : Fin k → ℕ} (i : Fin k) :
    (0 : BlockHilbertSpace k α n) i = 0 := rfl

/-- Blockwise addition in `BlockHilbertSpace k α n`. -/
@[simp] theorem add_apply {k : ℕ} {α n : Fin k → ℕ} (x y : BlockHilbertSpace k α n) (i : Fin k) :
    (x + y) i = x i + y i := rfl

/-- Blockwise scalar multiplication in `BlockHilbertSpace k α n`. -/
@[simp] theorem smul_apply {k : ℕ} {α n : Fin k → ℕ} (c : ℂ) (x : BlockHilbertSpace k α n)
    (i : Fin k) : (c • x) i = c • x i := rfl

/-- Blockwise evaluation of finite sums in `BlockHilbertSpace k α n`. -/
@[simp] theorem sum_apply {k : ℕ} {α n : Fin k → ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BlockHilbertSpace k α n) (i : Fin k) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Orthogonal direct-sum inner product formula on `BlockHilbertSpace k α n`. -/
theorem inner_apply {k : ℕ} {α n : Fin k → ℕ} (x y : BlockHilbertSpace k α n) :
    ⟪x, y⟫_ℂ = ∑ i : Fin k, ⟪x i, y i⟫_ℂ := PiLp.inner_apply x y

/-- Coordinate injection into the `i`-th summand of `BlockHilbertSpace k α n`. -/
def single (k : ℕ) (α n : Fin k → ℕ) (i : Fin k)
    (v : EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    BlockHilbertSpace k α n :=
  ofFun fun j ↦ if hji : j = i then hji ▸ v else 0

/-- Evaluation of `BlockHilbertSpace.single` at the matching block index. -/
@[simp] theorem single_apply_same (k : ℕ) (α n : Fin k → ℕ) (i : Fin k)
    (v : EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    single k α n i v i = v := by simp [single]

/-- Evaluation of `BlockHilbertSpace.single` at a distinct block index vanishes. -/
theorem single_apply_of_ne (k : ℕ) (α n : Fin k → ℕ) {i j : Fin k} (hji : j ≠ i)
    (v : EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    single k α n i v j = 0 := by simp [single, hji]

end BlockHilbertSpace

/-- Block-diagonal bounded linear operator acting coordinatewise by `f i` on the `i`-th
tensor-product summand of `BlockHilbertSpace k α n`. -/
noncomputable def blockDiagOp (k : ℕ) (α n : Fin k → ℕ)
    (f : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))) :
    BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ BlockHilbertSpace.ofFun (fun i ↦ f i (x i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

/-- Coordinatewise action of `VonNeumannAlgebra.blockDiagOp`. -/
@[simp] theorem blockDiagOp_apply (k : ℕ) (α n : Fin k → ℕ)
    (f : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))))
    (x : BlockHilbertSpace k α n) (i : Fin k) :
    blockDiagOp k α n f x i = f i (x i) := rfl

/-- `blockDiagOp` sends the zero family to `0`. -/
@[simp] theorem blockDiagOp_zero (k : ℕ) (α n : Fin k → ℕ) :
    blockDiagOp k α n (fun _ ↦ 0) = 0 := by ext x i; simp

/-- `blockDiagOp` sends the identity family to `1`. -/
@[simp] theorem blockDiagOp_one (k : ℕ) (α n : Fin k → ℕ) :
    blockDiagOp k α n (fun _ ↦ 1) = 1 := by ext x i; simp

/-- `blockDiagOp` is multiplicative in its coordinate operators. -/
@[simp] theorem blockDiagOp_mul (k : ℕ) (α n : Fin k → ℕ)
    (f g : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))) :
    blockDiagOp k α n f * blockDiagOp k α n g = blockDiagOp k α n (fun i ↦ f i * g i) := by
  ext x i; rfl

/-- `blockDiagOp` commutes with the Hilbert-space adjoint (`star`). -/
@[simp] theorem blockDiagOp_star (k : ℕ) (α n : Fin k → ℕ)
    (f : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))) :
    star (blockDiagOp k α n f) = blockDiagOp k α n (fun i ↦ star (f i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y; simp only [BlockHilbertSpace.inner_apply, blockDiagOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- `blockDiagOp` is additive in its coordinate operators. -/
@[simp] theorem blockDiagOp_add (k : ℕ) (α n : Fin k → ℕ)
    (f g : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))) :
    blockDiagOp k α n f + blockDiagOp k α n g = blockDiagOp k α n (fun i ↦ f i + g i) := by
  ext x i; simp

/-- `blockDiagOp` is `ℂ`-homogeneous in its coordinate operators. -/
@[simp] theorem blockDiagOp_smul (k : ℕ) (α n : Fin k → ℕ) (c : ℂ)
    (f : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i)))) :
    c • blockDiagOp k α n f = blockDiagOp k α n (fun i ↦ c • f i) := by
  ext x i; simp

/-- `blockDiagOp` is injective on coordinate operator families. -/
theorem blockDiagOp_injective (k : ℕ) (α n : Fin k → ℕ) :
    Function.Injective (blockDiagOp k α n) := by
  intro f g hfg; funext i; ext v
  simpa using congrArg (fun T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n ↦
    T (BlockHilbertSpace.single k α n i v) i) hfg

/-- The orthogonal projection onto the `i`-th summand of `BlockHilbertSpace k α n`. -/
noncomputable def blockProj (k : ℕ) (α n : Fin k → ℕ) (i : Fin k) :
    BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n :=
  blockDiagOp k α n (fun j ↦ if j = i then 1 else 0)

/-- Definitional unfolding of `VonNeumannAlgebra.blockProj`. -/
theorem blockProj_def (k : ℕ) (α n : Fin k → ℕ) (i : Fin k) :
    blockProj k α n i = blockDiagOp k α n (fun j ↦ if j = i then 1 else 0) := rfl

/-- Coordinatewise evaluation of `VonNeumannAlgebra.blockProj`. -/
@[simp] theorem blockProj_apply (k : ℕ) (α n : Fin k → ℕ) (i : Fin k)
    (x : BlockHilbertSpace k α n) (j : Fin k) :
    blockProj k α n i x j = if j = i then x j else 0 := by
  rw [blockProj_def, blockDiagOp_apply]; split_ifs <;> simp

/-- Every `blockProj k α n i` is a `*`-projection. -/
theorem isStarProjection_blockProj (k : ℕ) (α n : Fin k → ℕ) (i : Fin k) :
    IsStarProjection (blockProj k α n i) := by
  refine ⟨?_, ?_⟩
  · change blockProj k α n i * blockProj k α n i = blockProj k α n i
    rw [blockProj_def, blockDiagOp_mul]; congr 1; funext j; split_ifs <;> simp
  · change star (blockProj k α n i) = blockProj k α n i
    rw [blockProj_def, blockDiagOp_star]; congr 1; funext j
    split_ifs
    · exact star_one _
    · exact star_zero _

/-- Distinct block projections are mutually orthogonal. -/
theorem blockProj_mul_of_ne {k : ℕ} {α n : Fin k → ℕ} {i j : Fin k} (hij : i ≠ j) :
    blockProj k α n i * blockProj k α n j = 0 := by
  rw [blockProj_def, blockProj_def, blockDiagOp_mul, ← blockDiagOp_zero]
  congr 1; funext l; by_cases hli : l = i
  · subst hli; simp [hij]
  · simp [hli]

/-- The block projections form a partition of unity on `BlockHilbertSpace k α n`. -/
theorem sum_blockProj_eq_one (k : ℕ) (α n : Fin k → ℕ) :
    ∑ i : Fin k, blockProj k α n i = 1 := by ext x j; simp [Finset.sum_ite_eq]

private lemma single_add_block {k : ℕ} {α n : Fin k → ℕ} (i : Fin k)
    (v w : EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    BlockHilbertSpace.single k α n i (v + w) =
      BlockHilbertSpace.single k α n i v + BlockHilbertSpace.single k α n i w := by
  ext l; by_cases hli : l = i
  · subst hli; simp
  · simp [BlockHilbertSpace.single_apply_of_ne k α n hli]

private lemma single_smul_block {k : ℕ} {α n : Fin k → ℕ} (i : Fin k) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    BlockHilbertSpace.single k α n i (c • v) = c • BlockHilbertSpace.single k α n i v := by
  ext l; by_cases hli : l = i
  · subst hli; simp
  · simp [BlockHilbertSpace.single_apply_of_ne k α n hli]

private lemma inner_basisFun {m : ℕ} (r r' : Fin m) :
    ⟪EuclideanSpace.basisFun (Fin m) ℂ r, EuclideanSpace.basisFun (Fin m) ℂ r'⟫_ℂ =
      if r = r' then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal r r'

private lemma tmul_inner_smul_right {p q : ℕ}
    (u v : EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) (c : ℂ) :
    ⟪u, c • v⟫_ℂ = c * ⟪u, v⟫_ℂ := inner_smul_right u v c

private lemma tmul_inner_smul_left {p q : ℕ}
    (u v : EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) (c : ℂ) :
    ⟪c • u, v⟫_ℂ = starRingEnd ℂ c * ⟪u, v⟫_ℂ := inner_smul_left u v c

private lemma blockDiag_of_comm_blockProj {k : ℕ} {α n : Fin k → ℕ}
    {T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n}
    (hproj : ∀ i : Fin k, blockProj k α n i * T = T * blockProj k α n i) :
    ∃ f : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))),
      T = blockDiagOp k α n f := by
  have hdiag_off : ∀ (i j : Fin k) (v : _), i ≠ j →
      T (BlockHilbertSpace.single k α n j v) i = 0 := by
    intro i j v hij
    have h1 := congrArg (fun w : BlockHilbertSpace k α n ↦ w i)
      (DFunLike.congr_fun (hproj i) (BlockHilbertSpace.single k α n j v))
    change blockProj k α n i (T (BlockHilbertSpace.single k α n j v)) i =
      T (blockProj k α n i (BlockHilbertSpace.single k α n j v)) i at h1
    have h2 : blockProj k α n i (BlockHilbertSpace.single k α n j v) = 0 := by
      ext l; rw [blockProj_apply]; by_cases hli : l = i
      · subst hli; simp [BlockHilbertSpace.single_apply_of_ne k α n hij]
      · simp [hli]
    simpa [blockProj_apply, h2] using h1
  let f : ∀ i : Fin k,
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) →L[ℂ]
      (EuclideanSpace ℂ (Fin (α i)) ⊗[ℂ] EuclideanSpace ℂ (Fin (n i))) := fun i ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ T (BlockHilbertSpace.single k α n i v) i
        map_add' := fun v w ↦ by simp [single_add_block]
        map_smul' := fun c v ↦ by simp [single_smul_block] }
  refine ⟨f, ?_⟩
  ext x i
  have hx : x = ∑ j : Fin k, BlockHilbertSpace.single k α n j (x j) := by
    ext l; rw [BlockHilbertSpace.sum_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
    · simp
    · intro j _ hjl; exact BlockHilbertSpace.single_apply_of_ne k α n (Ne.symm hjl) _
  conv_lhs => rw [hx, map_sum]
  rw [BlockHilbertSpace.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [blockDiagOp_apply]; rfl
  · intro j _ hji; exact hdiag_off i j (x j) (Ne.symm hji)

private lemma single_block_rTensor_comm {p q : ℕ}
    {S : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
         (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))}
    (hcomm : ∀ A : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p),
      A.rTensor (EuclideanSpace ℂ (Fin q)) * S = S * A.rTensor (EuclideanSpace ℂ (Fin q))) :
    ∃ B : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q),
      S = B.lTensor (EuclideanSpace ℂ (Fin p)) := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨0, ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y ↦ ?_)⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · let r0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
    let bE := EuclideanSpace.basisFun (Fin p) ℂ
    let bF := EuclideanSpace.basisFun (Fin q) ℂ
    let B_lin : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin q) :=
      { toFun := fun y ↦ ∑ s : Fin q, ⟪bE r0 ⊗ₜ[ℂ] bF s, S (bE r0 ⊗ₜ[ℂ] y)⟫_ℂ • bF s
        map_add' := fun y₁ y₂ ↦ by
          simp only [TensorProduct.tmul_add, map_add, inner_add_right, add_smul,
            Finset.sum_add_distrib]
        map_smul' := fun c y ↦ by
          simp only [TensorProduct.tmul_smul, map_smul, tmul_inner_smul_right, RingHom.id_apply,
            Finset.smul_sum, smul_smul] }
    let B : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q) := B_lin.toContinuousLinearMap
    refine ⟨B, ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y ↦ ?_)⟩
    rw [← bE.sum_repr' x]
    simp only [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    change S (bE r ⊗ₜ[ℂ] y) = B.lTensor (EuclideanSpace ℂ (Fin p)) (bE r ⊗ₜ[ℂ] y)
    let E_r : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p) :=
      InnerProductSpace.rankOne ℂ (bE r) (bE r0)
    have hEr_apply : ∀ r' : Fin p, E_r (bE r') = if r0 = r' then bE r else 0 := fun r' ↦ by
      rw [InnerProductSpace.rankOne_apply, inner_basisFun]
      split_ifs <;> simp
    have hstep : S (bE r ⊗ₜ[ℂ] y) =
        E_r.rTensor (EuclideanSpace ℂ (Fin q)) (S (bE r0 ⊗ₜ[ℂ] y)) := by
      have htm : E_r.rTensor (EuclideanSpace ℂ (Fin q)) (bE r0 ⊗ₜ[ℂ] y) = bE r ⊗ₜ[ℂ] y := by
        simp [hEr_apply]
      rw [← htm]
      exact (DFunLike.congr_fun (hcomm E_r) (bE r0 ⊗ₜ[ℂ] y)).symm
    rw [hstep]
    have hexp : S (bE r0 ⊗ₜ[ℂ] y) =
        ∑ r' : Fin p, ∑ s : Fin q,
          ⟪bE r' ⊗ₜ[ℂ] bF s, S (bE r0 ⊗ₜ[ℂ] y)⟫_ℂ • (bE r' ⊗ₜ[ℂ] bF s) := by
      have h := ((bE.tensorProduct bF).sum_repr' (S (bE r0 ⊗ₜ[ℂ] y))).symm
      rw [Fintype.sum_prod_type] at h
      simpa [OrthonormalBasis.tensorProduct_apply] using h
    rw [hexp]
    simp only [map_sum, map_smul, ContinuousLinearMap.rTensor_tmul, hEr_apply]
    rw [Finset.sum_eq_single_of_mem r0 (Finset.mem_univ r0)]
    · simp only [↓reduceIte, ContinuousLinearMap.lTensor_tmul, B, B_lin,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    · intro r' _ hr'; simp [Ne.symm hr']

private lemma single_block_lTensor_comm {p q : ℕ}
    {S : (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q)) →L[ℂ]
         (EuclideanSpace ℂ (Fin p) ⊗[ℂ] EuclideanSpace ℂ (Fin q))}
    (hcomm : ∀ B : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q),
      B.lTensor (EuclideanSpace ℂ (Fin p)) * S = S * B.lTensor (EuclideanSpace ℂ (Fin p))) :
    ∃ A : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p),
      S = A.rTensor (EuclideanSpace ℂ (Fin q)) := by
  let c := TensorProduct.commIsometry ℂ (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin q))
  let S' := c.conjStarAlgEquiv S
  have hcomm' : ∀ B : EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin q),
      B.rTensor (EuclideanSpace ℂ (Fin p)) * S' = S' * B.rTensor (EuclideanSpace ℂ (Fin p)) := by
    intro B
    have hB : c.conjStarAlgEquiv (B.lTensor (EuclideanSpace ℂ (Fin p))) =
        B.rTensor (EuclideanSpace ℂ (Fin p)) := by
      apply ContinuousLinearMap.coe_inj.mp
      exact TensorProduct.ext' fun y x ↦ by simp [c]
    rw [← hB, ← map_mul, ← map_mul, hcomm B]
  obtain ⟨A, hA⟩ := single_block_rTensor_comm hcomm'
  refine ⟨A, ?_⟩
  apply ContinuousLinearMap.coe_inj.mp
  exact TensorProduct.ext' fun x y ↦ by
    have h := congrArg c.symm (DFunLike.congr_fun hA (y ⊗ₜ[ℂ] x))
    simpa [S', c] using h

private lemma centralizer_blockMatrix_carrier (k : ℕ) (α n : Fin k → ℕ) :
    Set.centralizer {T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n |
      ∃ A : ∀ i : Fin k, EuclideanSpace ℂ (Fin (α i)) →L[ℂ] EuclideanSpace ℂ (Fin (α i)),
        T = blockDiagOp k α n (fun i ↦ (A i).rTensor (EuclideanSpace ℂ (Fin (n i))))} =
    {T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n |
      ∃ B : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)),
        T = blockDiagOp k α n (fun i ↦ (B i).lTensor (EuclideanSpace ℂ (Fin (α i))))} := by
  ext T
  simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  refine ⟨fun hT ↦ ?_, ?_⟩
  · have hproj : ∀ i : Fin k, blockProj k α n i * T = T * blockProj k α n i := fun i ↦
      hT _ ⟨fun j ↦ if j = i then 1 else 0, by
        rw [blockProj_def]; congr 1; funext j; by_cases hji : j = i <;> simp [hji]⟩
    obtain ⟨f, rfl⟩ := blockDiag_of_comm_blockProj hproj
    have hblock : ∀ (i : Fin k)
        (A : EuclideanSpace ℂ (Fin (α i)) →L[ℂ] EuclideanSpace ℂ (Fin (α i))),
        A.rTensor (EuclideanSpace ℂ (Fin (n i))) * f i =
          f i * A.rTensor (EuclideanSpace ℂ (Fin (n i))) := by
      intro i A
      let A_fam : ∀ j : Fin k,
          EuclideanSpace ℂ (Fin (α j)) →L[ℂ] EuclideanSpace ℂ (Fin (α j)) :=
        fun j ↦ if hji : j = i then hji ▸ A else 0
      have hmul := hT _ ⟨A_fam, rfl⟩
      rw [blockDiagOp_mul, blockDiagOp_mul] at hmul
      simpa [A_fam] using congrFun (blockDiagOp_injective k α n hmul) i
    choose B hB using fun i ↦ single_block_rTensor_comm (hblock i)
    exact ⟨B, by congr 1; funext i; exact hB i⟩
  · rintro ⟨B, rfl⟩ _ ⟨A, rfl⟩
    rw [blockDiagOp_mul, blockDiagOp_mul]
    congr 1; funext i; ext x
    exact ContinuousLinearMap.rTensor_lTensor_apply_comm (A i) (B i) x

private lemma centralizer_blockCommutant_carrier (k : ℕ) (α n : Fin k → ℕ) :
    Set.centralizer {T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n |
      ∃ B : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)),
        T = blockDiagOp k α n (fun i ↦ (B i).lTensor (EuclideanSpace ℂ (Fin (α i))))} =
    {T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n |
      ∃ A : ∀ i : Fin k, EuclideanSpace ℂ (Fin (α i)) →L[ℂ] EuclideanSpace ℂ (Fin (α i)),
        T = blockDiagOp k α n (fun i ↦ (A i).rTensor (EuclideanSpace ℂ (Fin (n i))))} := by
  ext T
  simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  refine ⟨fun hT ↦ ?_, ?_⟩
  · have hproj : ∀ i : Fin k, blockProj k α n i * T = T * blockProj k α n i := fun i ↦
      hT _ ⟨fun j ↦ if j = i then 1 else 0, by
        rw [blockProj_def]; congr 1; funext j; by_cases hji : j = i <;> simp [hji]⟩
    obtain ⟨f, rfl⟩ := blockDiag_of_comm_blockProj hproj
    have hblock : ∀ (i : Fin k)
        (B : EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i))),
        B.lTensor (EuclideanSpace ℂ (Fin (α i))) * f i =
          f i * B.lTensor (EuclideanSpace ℂ (Fin (α i))) := by
      intro i B
      let B_fam : ∀ j : Fin k,
          EuclideanSpace ℂ (Fin (n j)) →L[ℂ] EuclideanSpace ℂ (Fin (n j)) :=
        fun j ↦ if hji : j = i then hji ▸ B else 0
      have hmul := hT _ ⟨B_fam, rfl⟩
      rw [blockDiagOp_mul, blockDiagOp_mul] at hmul
      simpa [B_fam] using congrFun (blockDiagOp_injective k α n hmul) i
    choose A hA using fun i ↦ single_block_lTensor_comm (hblock i)
    exact ⟨A, by congr 1; funext i; exact hA i⟩
  · rintro ⟨A, rfl⟩ _ ⟨B, rfl⟩
    rw [blockDiagOp_mul, blockDiagOp_mul]
    congr 1; funext i; ext x
    exact (ContinuousLinearMap.rTensor_lTensor_apply_comm (A i) (B i) x).symm

/-- The canonical block-matrix concrete von Neumann algebra
$\bigoplus_{i < k} (\mathcal{B}(\mathbb{C}^{\alpha_i}) \otimes I_{n_i})$ on
`BlockHilbertSpace k α n`. -/
noncomputable def blockMatrixAlgebra (k : ℕ) (α n : Fin k → ℕ) :
    VonNeumannAlgebra (BlockHilbertSpace k α n) where
  carrier := {T | ∃ A : ∀ i : Fin k,
    EuclideanSpace ℂ (Fin (α i)) →L[ℂ] EuclideanSpace ℂ (Fin (α i)),
    T = blockDiagOp k α n (fun i ↦ (A i).rTensor (EuclideanSpace ℂ (Fin (n i))))}
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨fun i ↦ A i * B i, by simp [ContinuousLinearMap.rTensor_mul]⟩
  one_mem' := ⟨fun _ ↦ 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨fun i ↦ A i + B i, by simp⟩
  zero_mem' := ⟨fun _ ↦ 0, by simp⟩
  algebraMap_mem' c := ⟨fun _ ↦ c • 1, by ext x i; simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨A, rfl⟩
    refine ⟨fun i ↦ star (A i), ?_⟩
    rw [blockDiagOp_star]; congr 1; funext i; simp [ContinuousLinearMap.star_eq_adjoint]
  centralizer_centralizer' := by
    rw [centralizer_blockMatrix_carrier, centralizer_blockCommutant_carrier]

/-- The canonical block-commutant concrete von Neumann algebra
$\bigoplus_{i < k} (I_{\alpha_i} \otimes \mathcal{B}(\mathbb{C}^{n_i}))$ on
`BlockHilbertSpace k α n`. -/
noncomputable def blockCommutantAlgebra (k : ℕ) (α n : Fin k → ℕ) :
    VonNeumannAlgebra (BlockHilbertSpace k α n) where
  carrier := {T | ∃ B : ∀ i : Fin k,
    EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)),
    T = blockDiagOp k α n (fun i ↦ (B i).lTensor (EuclideanSpace ℂ (Fin (α i))))}
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨fun i ↦ A i * B i, by simp [ContinuousLinearMap.lTensor_mul]⟩
  one_mem' := ⟨fun _ ↦ 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨fun i ↦ A i + B i, by simp⟩
  zero_mem' := ⟨fun _ ↦ 0, by simp⟩
  algebraMap_mem' c := ⟨fun _ ↦ c • 1, by ext x i; simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨B, rfl⟩
    refine ⟨fun i ↦ star (B i), ?_⟩
    rw [blockDiagOp_star]; congr 1; funext i; simp [ContinuousLinearMap.star_eq_adjoint]
  centralizer_centralizer' := by
    rw [centralizer_blockCommutant_carrier, centralizer_blockMatrix_carrier]

/-- Membership characterization for `VonNeumannAlgebra.blockMatrixAlgebra`. -/
@[simp, grind =]
theorem mem_blockMatrixAlgebra_iff (k : ℕ) (α n : Fin k → ℕ)
    {T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n} :
    T ∈ blockMatrixAlgebra k α n ↔
      ∃ A : ∀ i : Fin k, EuclideanSpace ℂ (Fin (α i)) →L[ℂ] EuclideanSpace ℂ (Fin (α i)),
        T = blockDiagOp k α n (fun i ↦ (A i).rTensor (EuclideanSpace ℂ (Fin (n i)))) :=
  Iff.rfl

/-- Membership characterization for `VonNeumannAlgebra.blockCommutantAlgebra`. -/
@[simp, grind =]
theorem mem_blockCommutantAlgebra_iff (k : ℕ) (α n : Fin k → ℕ)
    {T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n} :
    T ∈ blockCommutantAlgebra k α n ↔
      ∃ B : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)),
        T = blockDiagOp k α n (fun i ↦ (B i).lTensor (EuclideanSpace ℂ (Fin (α i)))) :=
  Iff.rfl

/-- Every block projection belongs to `blockMatrixAlgebra k α n`. -/
theorem blockProj_mem_blockMatrixAlgebra (k : ℕ) (α n : Fin k → ℕ) (i : Fin k) :
    blockProj k α n i ∈ blockMatrixAlgebra k α n := by
  refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
  rw [blockProj_def]; congr 1; funext j; by_cases hji : j = i <;> simp [hji]

/-- Every block projection belongs to `blockCommutantAlgebra k α n`. -/
theorem blockProj_mem_blockCommutantAlgebra (k : ℕ) (α n : Fin k → ℕ) (i : Fin k) :
    blockProj k α n i ∈ blockCommutantAlgebra k α n := by
  refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
  rw [blockProj_def]; congr 1; funext j; by_cases hji : j = i <;> simp [hji]

/-- The commutant of `blockMatrixAlgebra k α n` is `blockCommutantAlgebra k α n`. -/
theorem commutant_blockMatrixAlgebra (k : ℕ) (α n : Fin k → ℕ) :
    (blockMatrixAlgebra k α n).commutant = blockCommutantAlgebra k α n :=
  SetLike.coe_injective (by
    rw [coe_commutant]
    exact centralizer_blockMatrix_carrier k α n)

/-- The commutant of `blockCommutantAlgebra k α n` is `blockMatrixAlgebra k α n`. -/
theorem commutant_blockCommutantAlgebra (k : ℕ) (α n : Fin k → ℕ) :
    (blockCommutantAlgebra k α n).commutant = blockMatrixAlgebra k α n := by
  rw [← commutant_blockMatrixAlgebra, commutant_commutant]

/-- For each block `i` with `0 < α i` and `0 < n i`, `blockProj k α n i` is a minimal central
projection of `blockMatrixAlgebra k α n`. -/
theorem isMinimalProj_center_blockProj {k : ℕ} {α n : Fin k → ℕ} {i : Fin k}
    (hα : 0 < α i) (hn : 0 < n i) :
    (blockMatrixAlgebra k α n).center.IsMinimalProj (blockProj k α n i) := by
  have : FiniteDimensional ℂ (blockMatrixAlgebra k α n).center :=
    FiniteDimensional.of_injective
      (blockMatrixAlgebra k α n).center.toStarSubalgebra.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  rw [isMinimalProj_iff_corner_eq_scalars]
  have hmem : blockProj k α n i ∈ (blockMatrixAlgebra k α n).center := by
    rw [mem_center_iff, commutant_blockMatrixAlgebra]
    exact ⟨blockProj_mem_blockMatrixAlgebra k α n i, blockProj_mem_blockCommutantAlgebra k α n i⟩
  have hne : blockProj k α n i ≠ 0 := by
    intro h0
    let r0 : Fin (α i) := ⟨0, hα⟩
    let s0 : Fin (n i) := ⟨0, hn⟩
    let e0 := EuclideanSpace.basisFun (Fin (α i)) ℂ r0
    let f0 := EuclideanSpace.basisFun (Fin (n i)) ℂ s0
    have hval := congrArg (fun T : BlockHilbertSpace k α n →L[ℂ] BlockHilbertSpace k α n ↦
      T (BlockHilbertSpace.single k α n i (e0 ⊗ₜ[ℂ] f0)) i) h0
    simp only [blockProj_apply, ↓reduceIte, BlockHilbertSpace.single_apply_same, zero_apply,
      BlockHilbertSpace.zero_apply] at hval
    have hnorm : ‖e0 ⊗ₜ[ℂ] f0‖ = 1 := by
      rw [TensorProduct.norm_tmul, (EuclideanSpace.basisFun (Fin (α i)) ℂ).orthonormal.1 r0,
        (EuclideanSpace.basisFun (Fin (n i)) ℂ).orthonormal.1 s0, mul_one]
    rw [hval, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨hmem, isStarProjection_blockProj k α n i, hne, fun T hT ↦ ?_⟩
  rw [mem_center_iff, commutant_blockMatrixAlgebra, mem_blockMatrixAlgebra_iff,
    mem_blockCommutantAlgebra_iff] at hT
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hT
  have heq_i : (A i).rTensor (EuclideanSpace ℂ (Fin (n i))) =
      (B i).lTensor (EuclideanSpace ℂ (Fin (α i))) :=
    congrFun (blockDiagOp_injective k α n (hA.symm.trans hB)) i
  let s0 : Fin (n i) := ⟨0, hn⟩
  let f0 := EuclideanSpace.basisFun (Fin (n i)) ℂ s0
  have hf0_norm : ⟪f0, f0⟫_ℂ = 1 := by simp [f0]
  let c : ℂ := ⟪f0, B i f0⟫_ℂ
  have hAi : A i = c • 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro x'
    have htmul : (A i).rTensor (EuclideanSpace ℂ (Fin (n i))) (x ⊗ₜ[ℂ] f0) =
        (B i).lTensor (EuclideanSpace ℂ (Fin (α i))) (x ⊗ₜ[ℂ] f0) :=
      DFunLike.congr_fun heq_i (x ⊗ₜ[ℂ] f0)
    have hinner := congrArg (⟪x' ⊗ₜ[ℂ] f0, ·⟫_ℂ) htmul
    simp only [ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.lTensor_tmul,
      TensorProduct.inner_tmul, hf0_norm, mul_one] at hinner
    simpa [c, inner_smul_right, mul_comm] using hinner
  refine ⟨c, ?_⟩
  rw [hA, blockProj_def, blockDiagOp_mul, blockDiagOp_mul, blockDiagOp_smul]
  congr 1; funext j
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, one_mul, mul_one, hAi, ContinuousLinearMap.rTensor_smul,
      ContinuousLinearMap.rTensor_one]
  · simp only [hji, ↓reduceIte, zero_mul, mul_zero, smul_zero]

end BlockModel

/-! ### Section 3: Spatial Artin–Wedderburn Decomposition -/

section SpatialDecomposition

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mul_init_of_star_mul_eq {v e₀ : H →L[ℂ] H} (he₀ : IsStarProjection e₀)
    (hinit : star v * v = e₀) : v * e₀ = v := by
  have h : star (v * (1 - e₀)) * (v * (1 - e₀)) = 0 := by
    simp only [star_mul, star_sub, star_one, he₀.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (star v), hinit, mul_sub, mul_one, he₀.isIdempotentElem.eq, sub_self, mul_zero]
  have hn := CStarRing.norm_star_mul_self (x := v * (1 - e₀))
  rw [h, norm_zero, ← sq] at hn
  exact (sub_eq_zero.mp (by simpa [mul_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))).symm

private lemma expand_clm_rankOne_fin {m : ℕ}
    (A : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    A = ∑ r : Fin m, ∑ r' : Fin m,
      ⟪EuclideanSpace.basisFun (Fin m) ℂ r, A (EuclideanSpace.basisFun (Fin m) ℂ r')⟫_ℂ •
        InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin m) ℂ r)
          (EuclideanSpace.basisFun (Fin m) ℂ r') := by
  let bE := EuclideanSpace.basisFun (Fin m) ℂ
  apply ContinuousLinearMap.ext
  intro x
  rw [← bE.sum_repr' x]
  simp only [map_sum, map_smul, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (⟪bE p, x⟫_ℂ • ·) ?_
  symm
  rw [← bE.sum_repr' (A (bE p))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · dsimp only [bE]; rw [inner_basisFun]; simp
  · intro r' _ hr'; dsimp only [bE]; rw [inner_basisFun]; simp [hr']

private lemma blockHilbertSpace_basis_repr {k : ℕ} {α n : Fin k → ℕ}
    (y : BlockHilbertSpace k α n) :
    y = ∑ j : Fin k, ∑ p : Fin (α j), ∑ q : Fin (n j),
      ⟪EuclideanSpace.basisFun (Fin (α j)) ℂ p ⊗ₜ[ℂ]
        EuclideanSpace.basisFun (Fin (n j)) ℂ q, y j⟫_ℂ •
        BlockHilbertSpace.single k α n j (EuclideanSpace.basisFun (Fin (α j)) ℂ p ⊗ₜ[ℂ]
          EuclideanSpace.basisFun (Fin (n j)) ℂ q) := by
  ext l
  simp only [BlockHilbertSpace.sum_apply, BlockHilbertSpace.smul_apply]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · simp only [BlockHilbertSpace.single_apply_same]
    have h := ((EuclideanSpace.basisFun (Fin (α l)) ℂ).tensorProduct
      (EuclideanSpace.basisFun (Fin (n l)) ℂ)).sum_repr' (y l)
    rw [Fintype.sum_prod_type] at h
    simpa [OrthonormalBasis.tensorProduct_apply] using h.symm
  · intro j _ hjl
    exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [BlockHilbertSpace.single_apply_of_ne k α n (Ne.symm hjl), smul_zero]

omit [CompleteSpace H] in
private lemma exists_blockUnitary {k : ℕ} {α n : Fin k → ℕ}
    (b : ∀ i : Fin k, Fin (α i) → Fin (n i) → H)
    (horth : ∀ (i j : Fin k) (r : Fin (α i)) (s : Fin (n i))
      (r' : Fin (α j)) (s' : Fin (n j)),
      ⟪b i r s, b j r' s'⟫_ℂ =
        if hij : i = j then if r = hij ▸ r' ∧ s = hij ▸ s' then 1 else 0 else 0)
    (hspan : ∀ x : H, ∑ i : Fin k, ∑ r : Fin (α i), ∑ s : Fin (n i),
      ⟪b i r s, x⟫_ℂ • b i r s = x) :
    ∃ U : H ≃ₗᵢ[ℂ] BlockHilbertSpace k α n,
      ∀ (i : Fin k) (r : Fin (α i)) (s : Fin (n i)),
        U (b i r s) = BlockHilbertSpace.single k α n i
          (EuclideanSpace.basisFun (Fin (α i)) ℂ r ⊗ₜ[ℂ]
            EuclideanSpace.basisFun (Fin (n i)) ℂ s) := by
  let bE : ∀ i : Fin k, OrthonormalBasis (Fin (α i)) ℂ (EuclideanSpace ℂ (Fin (α i))) :=
    fun i ↦ EuclideanSpace.basisFun (Fin (α i)) ℂ
  let bF : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (EuclideanSpace ℂ (Fin (n i))) :=
    fun i ↦ EuclideanSpace.basisFun (Fin (n i)) ℂ
  have hinner_EF : ∀ (i : Fin k) (r r' : Fin (α i)) (s s' : Fin (n i)),
      ⟪bE i r ⊗ₜ[ℂ] bF i s, bE i r' ⊗ₜ[ℂ] bF i s'⟫_ℂ = if r = r' ∧ s = s' then 1 else 0 := by
    intro i r r' s s'
    rw [TensorProduct.inner_tmul, inner_basisFun, inner_basisFun]
    split_ifs <;> simp_all
  let U_fwd : H →ₗ[ℂ] BlockHilbertSpace k α n :=
    { toFun := fun x ↦ BlockHilbertSpace.ofFun fun i ↦
        ∑ r : Fin (α i), ∑ s : Fin (n i), ⟪b i r s, x⟫_ℂ • (bE i r ⊗ₜ[ℂ] bF i s)
      map_add' := fun x y ↦ by
        ext i
        simp only [BlockHilbertSpace.ofFun_apply, BlockHilbertSpace.add_apply, inner_add_right,
          add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i
        simp only [RingHom.id_apply, BlockHilbertSpace.ofFun_apply, BlockHilbertSpace.smul_apply,
          inner_smul_right, Finset.smul_sum, smul_smul] }
  let U_inv : BlockHilbertSpace k α n → H := fun y ↦
    ∑ i : Fin k, ∑ r : Fin (α i), ∑ s : Fin (n i),
      ⟪bE i r ⊗ₜ[ℂ] bF i s, y i⟫_ℂ • b i r s
  have hU_fwd_b : ∀ (i : Fin k) (r : Fin (α i)) (s : Fin (n i)),
      U_fwd (b i r s) = BlockHilbertSpace.single k α n i (bE i r ⊗ₜ[ℂ] bF i s) := by
    intro i r s
    ext j
    change (∑ r' : Fin (α j), ∑ s' : Fin (n j),
      ⟪b j r' s', b i r s⟫_ℂ • (bE j r' ⊗ₜ[ℂ] bF j s')) =
        BlockHilbertSpace.single k α n i (bE i r ⊗ₜ[ℂ] bF i s) j
    by_cases hji : j = i
    · subst hji
      rw [BlockHilbertSpace.single_apply_same, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
      · rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
        · rw [horth]; simp
        · intro s' _ hs'; rw [horth]; simp [hs']
      · intro r' _ hr'; exact Finset.sum_eq_zero fun s' _ ↦ by rw [horth]; simp [hr']
    · rw [BlockHilbertSpace.single_apply_of_ne k α n hji]
      exact Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun s' _ ↦ by rw [horth]; simp [hji]
  have hU_left : Function.LeftInverse U_inv U_fwd := by
    intro x
    change ∑ i : Fin k, ∑ r : Fin (α i), ∑ s : Fin (n i),
      ⟪bE i r ⊗ₜ[ℂ] bF i s, (U_fwd x) i⟫_ℂ • b i r s = x
    have hcoeff : ∀ (i : Fin k) (r : Fin (α i)) (s : Fin (n i)),
        ⟪bE i r ⊗ₜ[ℂ] bF i s, (U_fwd x) i⟫_ℂ = ⟪b i r s, x⟫_ℂ := by
      intro i r s
      change ⟪bE i r ⊗ₜ[ℂ] bF i s,
        ∑ r' : Fin (α i), ∑ s' : Fin (n i),
          ⟪b i r' s', x⟫_ℂ • (bE i r' ⊗ₜ[ℂ] bF i s')⟫_ℂ = ⟪b i r s, x⟫_ℂ
      simp only [inner_sum, tmul_inner_smul_right, hinner_EF]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
      · rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
        · simp
        · intro s' _ hs'; simp [Ne.symm hs']
      · intro r' _ hr'; exact Finset.sum_eq_zero fun s' _ ↦ by simp [Ne.symm hr']
    simp_rw [hcoeff]; exact hspan x
  have hU_right : Function.RightInverse U_inv U_fwd := by
    intro y
    have hmap : U_fwd (U_inv y) =
        ∑ i : Fin k, ∑ r : Fin (α i), ∑ s : Fin (n i),
          ⟪bE i r ⊗ₜ[ℂ] bF i s, y i⟫_ℂ •
            BlockHilbertSpace.single k α n i (bE i r ⊗ₜ[ℂ] bF i s) := by
      simp only [U_inv, map_sum, map_smul, hU_fwd_b]
    rw [hmap]; exact (blockHilbertSpace_basis_repr y).symm
  have hU_norm : ∀ x : H, ‖U_fwd x‖ = ‖x‖ := by
    intro x
    have h1 : ⟪U_fwd x, U_fwd x⟫_ℂ =
        ∑ i : Fin k, ∑ r : Fin (α i), ∑ s : Fin (n i),
          starRingEnd ℂ ⟪b i r s, x⟫_ℂ * ⟪b i r s, x⟫_ℂ := by
      rw [BlockHilbertSpace.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪∑ r : Fin (α i), ∑ s : Fin (n i), ⟪b i r s, x⟫_ℂ • (bE i r ⊗ₜ[ℂ] bF i s),
        ∑ r' : Fin (α i), ∑ s' : Fin (n i), ⟪b i r' s', x⟫_ℂ • (bE i r' ⊗ₜ[ℂ] bF i s')⟫_ℂ = _
      simp only [sum_inner, inner_sum, tmul_inner_smul_left, tmul_inner_smul_right, hinner_EF]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
      · rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
        · simp [mul_comm]
        · intro s' _ hs'; simp [hs']
      · intro r' _ hr'; exact Finset.sum_eq_zero fun s' _ ↦ by simp [hr']
    have h2 : ⟪x, x⟫_ℂ =
        ∑ i : Fin k, ∑ r : Fin (α i), ∑ s : Fin (n i),
          starRingEnd ℂ ⟪b i r s, x⟫_ℂ * ⟪b i r s, x⟫_ℂ := by
      nth_rw 1 [← hspan x]; simp only [sum_inner, inner_smul_left]
    have hsq : ‖U_fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hre := congrArg Complex.re (h1.trans h2.symm)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
      exact_mod_cast hre
    nlinarith [norm_nonneg (U_fwd x), norm_nonneg x]
  exact ⟨{ toLinearEquiv := { U_fwd with
             invFun := U_inv, left_inv := hU_left, right_inv := hU_right }
           norm_map' := hU_norm }, hU_fwd_b⟩

private lemma conj_matrixUnit_eq_blockDiagOp {k : ℕ} {α n : Fin k → ℕ}
    (U : H ≃ₗᵢ[ℂ] BlockHilbertSpace k α n)
    (v : ∀ i : Fin k, Fin (α i) → H →L[ℂ] H) (w : ∀ i : Fin k, Fin (n i) → H)
    (hv_init : ∀ (i : Fin k) (r : Fin (α i)) (s : Fin (n i)),
      (star (v i r) * v i r) (w i s) = w i s)
    (hv_orth : ∀ (i : Fin k) (r r' : Fin (α i)), r ≠ r' → star (v i r) * v i r' = 0)
    (hv_cross : ∀ (i j : Fin k) (r : Fin (α i)) (r' : Fin (α j)),
      i ≠ j → star (v i r) * v j r' = 0)
    (hU_b : ∀ (i : Fin k) (r : Fin (α i)) (s : Fin (n i)),
      U (v i r (w i s)) = BlockHilbertSpace.single k α n i
        (EuclideanSpace.basisFun (Fin (α i)) ℂ r ⊗ₜ[ℂ]
          EuclideanSpace.basisFun (Fin (n i)) ℂ s))
    (i : Fin k) (r r' : Fin (α i)) :
    conjStarAlgEquiv U (v i r * star (v i r')) =
      blockDiagOp k α n (fun j ↦
        if hji : j = i then
          hji ▸ (InnerProductSpace.rankOne ℂ
            (EuclideanSpace.basisFun (Fin (α i)) ℂ r)
            (EuclideanSpace.basisFun (Fin (α i)) ℂ r')).rTensor
            (EuclideanSpace ℂ (Fin (n i)))
        else 0) := by
  let bE : ∀ j : Fin k, OrthonormalBasis (Fin (α j)) ℂ (EuclideanSpace ℂ (Fin (α j))) :=
    fun j ↦ EuclideanSpace.basisFun (Fin (α j)) ℂ
  let bF : ∀ j : Fin k, OrthonormalBasis (Fin (n j)) ℂ (EuclideanSpace ℂ (Fin (n j))) :=
    fun j ↦ EuclideanSpace.basisFun (Fin (n j)) ℂ
  have hU_symm_b : ∀ (j : Fin k) (p : Fin (α j)) (q : Fin (n j)),
      U.symm (BlockHilbertSpace.single k α n j (bE j p ⊗ₜ[ℂ] bF j q)) = v j p (w j q) := by
    intro j p q; rw [← hU_b j p q, U.symm_apply_apply]
  apply ContinuousLinearMap.ext
  intro y
  rw [blockHilbertSpace_basis_repr y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rw [conjStarAlgEquiv_apply_apply, hU_symm_b j p q]
  change U (v i r ((star (v i r') * v j p) (w j q))) = _
  by_cases hji : j = i
  · subst hji
    by_cases hpr : p = r'
    · subst hpr
      rw [hv_init j p q, hU_b j r q]
      ext l
      rw [blockDiagOp_apply]
      by_cases hlj : l = j
      · subst hlj
        simp only [↓reduceDIte, BlockHilbertSpace.single_apply_same,
          ContinuousLinearMap.rTensor_tmul, InnerProductSpace.rankOne_apply, inner_basisFun,
          ↓reduceIte, one_smul]
      · simp [hlj, BlockHilbertSpace.single_apply_of_ne k α n hlj]
    · rw [hv_orth j r' p (Ne.symm hpr), zero_apply, map_zero, map_zero]
      ext l
      rw [blockDiagOp_apply]
      by_cases hlj : l = j
      · subst hlj
        simp only [↓reduceDIte, BlockHilbertSpace.single_apply_same,
          ContinuousLinearMap.rTensor_tmul, InnerProductSpace.rankOne_apply, inner_basisFun,
          Ne.symm hpr, ↓reduceIte, zero_smul, TensorProduct.zero_tmul]
        rfl
      · simp [hlj]
  · rw [hv_cross i j r' p (Ne.symm hji), zero_apply, map_zero, map_zero]
    ext l
    rw [blockDiagOp_apply]
    by_cases hli : l = i
    · subst hli; simp [BlockHilbertSpace.single_apply_of_ne k α n (Ne.symm hji)]
    · simp [hli]

/-- **Spatial Artin–Wedderburn decomposition of a finite-dimensional concrete von Neumann
algebra.** For every concrete von Neumann algebra `M` on a finite-dimensional complex Hilbert
space `H`, there exist `k : ℕ`, positive integer dimensions `α n : Fin k → ℕ`, and a unitary
equivalence `U : H ≃ₗᵢ[ℂ] BlockHilbertSpace k α n` conjugating `M` onto `blockMatrixAlgebra k α n`,
`M.commutant` onto `blockCommutantAlgebra k α n`, and each `blockProj k α n i` back to a minimal
central projection of `M`. -/
theorem exists_spatialDecomposition_of_finiteDimensional [FiniteDimensional ℂ H]
    (M : VonNeumannAlgebra H) :
    ∃ (k : ℕ) (α n : Fin k → ℕ) (U : H ≃ₗᵢ[ℂ] BlockHilbertSpace k α n),
      (∀ i, 0 < α i ∧ 0 < n i) ∧
      (∀ T : H →L[ℂ] H, T ∈ M ↔ conjStarAlgEquiv U T ∈ blockMatrixAlgebra k α n) ∧
      (∀ T : H →L[ℂ] H, T ∈ M.commutant ↔ conjStarAlgEquiv U T ∈ blockCommutantAlgebra k α n) ∧
      (∀ i : Fin k, M.center.IsMinimalProj ((conjStarAlgEquiv U).symm (blockProj k α n i))) := by
  classical
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.of_injective
      M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype Subtype.val_injective
  obtain ⟨k, z, hz_min, hz_orth, hz_sum⟩ := exists_central_decomp_of_finiteDimensional M
  choose α hα v hvM he0_min hv_init hv_orth hv_sum hv_expand using
    fun i ↦ exists_matrixUnits_of_isMinimalProj_center (hz_min i)
  let e₀ : Fin k → H →L[ℂ] H := fun i ↦ star (v i ⟨0, hα i⟩) * v i ⟨0, hα i⟩
  have he0_star : ∀ i : Fin k, star (e₀ i) = e₀ i := fun i ↦ (he0_min i).2.1.isSelfAdjoint.star_eq
  have hv_right : ∀ (i : Fin k) (r : Fin (α i)), v i r * e₀ i = v i r :=
    fun i r ↦ mul_init_of_star_mul_eq (he0_min i).2.1 (hv_init i r)
  have he_star : ∀ (i : Fin k) (r : Fin (α i)), e₀ i * star (v i r) = star (v i r) := fun i r ↦ by
    have h := congrArg star (hv_right i r); rwa [star_mul, he0_star i] at h
  have hzv : ∀ (i : Fin k) (r : Fin (α i)), z i * v i r = v i r := by
    intro i r
    rw [← hv_sum i, Finset.sum_mul, Finset.sum_eq_single r]
    · rw [mul_assoc, hv_init i r, hv_right i r]
    · intro r' _ hr'; rw [mul_assoc, hv_orth i r' r hr', mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  have hstar_vz : ∀ (i : Fin k) (r : Fin (α i)), star (v i r) * z i = star (v i r) := fun i r ↦ by
    have h := congrArg star (hzv i r)
    rwa [star_mul, (hz_min i).2.1.isSelfAdjoint.star_eq] at h
  have hv_cross : ∀ (i j : Fin k) (r : Fin (α i)) (r' : Fin (α j)),
      i ≠ j → star (v i r) * v j r' = 0 := fun i j r r' hij ↦ by
    calc star (v i r) * v j r'
        = (star (v i r) * z i) * (z j * v j r') := by rw [hstar_vz i r, hzv j r']
      _ = star (v i r) * (z i * z j) * v j r' := by simp [mul_assoc]
      _ = 0 := by rw [hz_orth i j hij, mul_zero, zero_mul]
  let W : Fin k → Submodule ℂ H := fun i ↦ LinearMap.range (e₀ i).toLinearMap
  let n : Fin k → ℕ := fun i ↦ Module.finrank ℂ (W i)
  have hn : ∀ i : Fin k, 0 < n i := fun i ↦ by
    have hne : ∃ x : H, e₀ i x ≠ 0 := by
      by_contra hall; push Not at hall
      exact (he0_min i).2.2.1 (ContinuousLinearMap.ext hall)
    obtain ⟨x, hx⟩ := hne
    have : Nontrivial (W i) := ⟨⟨⟨e₀ i x, ⟨x, rfl⟩⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  let w : ∀ i : Fin k, OrthonormalBasis (Fin (n i)) ℂ (W i) :=
    fun i ↦ stdOrthonormalBasis ℂ (W i)
  have he0_w : ∀ (i : Fin k) (s : Fin (n i)), e₀ i (w i s : H) = (w i s : H) := fun i s ↦ by
    obtain ⟨x, hx⟩ := (w i s).2
    rw [← hx]
    exact DFunLike.congr_fun (he0_min i).2.1.isIdempotentElem.eq x
  let b : ∀ i : Fin k, Fin (α i) → Fin (n i) → H := fun i r s ↦ v i r (w i s : H)
  have horth_b : ∀ (i j : Fin k) (r : Fin (α i)) (s : Fin (n i))
      (r' : Fin (α j)) (s' : Fin (n j)),
      ⟪b i r s, b j r' s'⟫_ℂ =
        if hij : i = j then if r = hij ▸ r' ∧ s = hij ▸ s' then 1 else 0 else 0 := by
    intro i j r s r' s'
    have hstep : ⟪b i r s, b j r' s'⟫_ℂ =
        ⟪(w i s : H), (star (v i r) * v j r') (w j s' : H)⟫_ℂ := by
      change ⟪v i r (w i s : H), v j r' (w j s' : H)⟫_ℂ =
        ⟪(w i s : H), (star (v i r)) (v j r' (w j s' : H))⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hstep]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte]
      by_cases hrr' : r = r'
      · subst hrr'
        rw [hv_init i r, he0_w i s']
        have hws : ⟪(w i s : H), (w i s' : H)⟫_ℂ = ⟪w i s, w i s'⟫_ℂ := rfl
        rw [hws, orthonormal_iff_ite.mp (w i).orthonormal]; simp
      · rw [hv_orth i r r' hrr']; simp [hrr']
    · rw [hv_cross i j r r' hij]; simp [hij]
  have hspan_b : ∀ x : H,
      ∑ i : Fin k, ∑ r : Fin (α i), ∑ s : Fin (n i), ⟪b i r s, x⟫_ℂ • b i r s = x := by
    intro x
    have hx1 : ∑ i : Fin k, ∑ r : Fin (α i), v i r (star (v i r) x) = x := by
      calc ∑ i : Fin k, ∑ r : Fin (α i), v i r (star (v i r) x)
          = ∑ i : Fin k, (∑ r : Fin (α i), v i r * star (v i r)) x :=
              Finset.sum_congr rfl fun i _ ↦ by simp [sum_apply]
        _ = (∑ i : Fin k, z i) x := by simp [hv_sum, sum_apply]
        _ = x := by rw [hz_sum]; simp
    conv_rhs => rw [← hx1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hmem : star (v i r) x ∈ W i := ⟨star (v i r) x, DFunLike.congr_fun (he_star i r) x⟩
    have hexp_H : ∑ s : Fin (n i), ⟪(w i s : H), star (v i r) x⟫_ℂ • (w i s : H) =
        star (v i r) x := by
      simpa [Submodule.coe_sum] using congrArg Subtype.val ((w i).sum_repr' ⟨star (v i r) x, hmem⟩)
    rw [← hexp_H, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul]; congr 1
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨U, hU_b⟩ := exists_blockUnitary b horth_b hspan_b
  have hconj_unit := conj_matrixUnit_eq_blockDiagOp U v (fun i s ↦ (w i s : H))
    (fun i r s ↦ by rw [hv_init i r, he0_w i s]) hv_orth hv_cross hU_b
  have hM_iff : ∀ T : H →L[ℂ] H, T ∈ M ↔ conjStarAlgEquiv U T ∈ blockMatrixAlgebra k α n := by
    intro T
    refine ⟨fun hTM ↦ ?_, fun hTblock ↦ ?_⟩
    · choose C hC _ using fun i ↦ hv_expand i T hTM
      have hT_decomp : T = ∑ i : Fin k, ∑ r : Fin (α i), ∑ r' : Fin (α i),
          C i r r' • (v i r * star (v i r')) := by
        calc T = (∑ i : Fin k, z i) * T := by rw [hz_sum, one_mul]
          _ = ∑ i : Fin k, z i * T := Finset.sum_mul ..
          _ = _ := Finset.sum_congr rfl fun i _ ↦ hC i
      rw [hT_decomp, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [map_sum]; refine sum_mem fun r _ ↦ ?_
      rw [map_sum]; refine sum_mem fun r' _ ↦ ?_
      rw [map_smul, hconj_unit i r r']
      refine SMulMemClass.smul_mem _ ((mem_blockMatrixAlgebra_iff k α n).mpr ?_)
      refine ⟨fun j ↦ if hji : j = i then
          hji ▸ InnerProductSpace.rankOne ℂ
            (EuclideanSpace.basisFun (Fin (α i)) ℂ r)
            (EuclideanSpace.basisFun (Fin (α i)) ℂ r') else 0, ?_⟩
      congr 1; funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · obtain ⟨A, hA⟩ := (mem_blockMatrixAlgebra_iff k α n).mp hTblock
      let bE : ∀ i : Fin k, OrthonormalBasis (Fin (α i)) ℂ (EuclideanSpace ℂ (Fin (α i))) :=
        fun i ↦ EuclideanSpace.basisFun (Fin (α i)) ℂ
      let T' : H →L[ℂ] H := ∑ i : Fin k, ∑ r : Fin (α i), ∑ r' : Fin (α i),
        ⟪bE i r, A i (bE i r')⟫_ℂ • (v i r * star (v i r'))
      have hT'_mem : T' ∈ M :=
        sum_mem fun i _ ↦ sum_mem fun r _ ↦ sum_mem fun r' _ ↦
          SMulMemClass.smul_mem _ (mul_mem (hvM i r) (star_mem (hvM i r')))
      have hconj_T' : conjStarAlgEquiv U T' = conjStarAlgEquiv U T := by
        rw [hA]; simp only [T', map_sum, map_smul, hconj_unit]
        ext y j
        simp only [sum_apply, smul_apply, BlockHilbertSpace.sum_apply,
          BlockHilbertSpace.smul_apply, blockDiagOp_apply]
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp only [↓reduceDIte]
          conv_rhs => rw [expand_clm_rankOne_fin (A j)]
          have hrTensor_sum : ∀ {ι : Type} (s : Finset ι)
              (g : ι → EuclideanSpace ℂ (Fin (α j)) →L[ℂ] EuclideanSpace ℂ (Fin (α j))),
              (∑ x ∈ s, g x).rTensor (EuclideanSpace ℂ (Fin (n j))) =
                ∑ x ∈ s, (g x).rTensor (EuclideanSpace ℂ (Fin (n j))) := fun s g ↦ by
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousLinearMap.rTensor_add, ih]
          dsimp only [bE]
          simp only [hrTensor_sum, ContinuousLinearMap.rTensor_smul, sum_apply, smul_apply]
        · intro i _ hij
          exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [Ne.symm hij]
      exact (EquivLike.injective (conjStarAlgEquiv U) hconj_T').symm ▸ hT'_mem
  refine ⟨k, α, n, U, fun i ↦ ⟨hα i, hn i⟩, hM_iff, ?_, ?_⟩
  · intro T; rw [conjStarAlgEquiv_commutant U hM_iff T, commutant_blockMatrixAlgebra]
  · intro i
    have hcenter := conjStarAlgEquiv_center U hM_iff
    rw [isMinimalProj_conjStarAlgEquiv_iff U hcenter, (conjStarAlgEquiv U).apply_symm_apply]
    exact isMinimalProj_center_blockProj (hα i) (hn i)

end SpatialDecomposition

/-! ### Section 4: Auxiliary Finite-Dimensional Von Neumann Algebra Structure Theorems -/

section AuxiliaryStructure

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every finite-dimensional concrete von Neumann algebra is spanned as a `ℂ`-vector space by its
unitary operators. -/
theorem span_unitary_eq_toSubmodule [FiniteDimensional ℂ H] (M : VonNeumannAlgebra H) :
    Submodule.span ℂ {u : H →L[ℂ] H | u ∈ M ∧ u ∈ unitary (H →L[ℂ] H)} =
      M.toStarSubalgebra.toSubmodule := by
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.of_injective
      M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype Subtype.val_injective
  refine le_antisymm (Submodule.span_le.mpr fun u hu ↦ hu.1) ?_
  let S : Set (H →L[ℂ] H) := {u : H →L[ℂ] H | u ∈ M ∧ u ∈ unitary (H →L[ℂ] H)}
  have hproj_mem : ∀ p : H →L[ℂ] H, p ∈ M → IsStarProjection p → p ∈ Submodule.span ℂ S := by
    intro p hpM hp
    let u : H →L[ℂ] H := (2 : ℂ) • p - 1
    have huM : u ∈ M := sub_mem (SMulMemClass.smul_mem (2 : ℂ) hpM) (one_mem M)
    have hu_sa : star u = u := by simp [u, star_sub, star_smul, hp.isSelfAdjoint.star_eq]
    have hu_sq : u * u = 1 := by
      have hp2 : p * p = p := hp.isIdempotentElem.eq
      calc u * u = ((2 : ℂ) • p) * ((2 : ℂ) • p) - (2 : ℂ) • p - ((2 : ℂ) • p - 1) := by
            simp only [u, sub_mul, mul_sub, one_mul, mul_one]
        _ = (4 : ℂ) • p - (2 : ℂ) • p - ((2 : ℂ) • p - 1) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, hp2]; norm_num
        _ = ((4 - 2 - 2 : ℂ) • p) + 1 := by simp only [sub_smul]; abel
        _ = 1 := by norm_num
    have hu_unit : u ∈ unitary (H →L[ℂ] H) := ⟨by rw [hu_sa, hu_sq], by rw [hu_sa, hu_sq]⟩
    have hp_eq : p = (2⁻¹ : ℂ) • (1 + u) := by simp only [u, add_sub_cancel, smul_smul]; norm_num
    rw [hp_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span ⟨one_mem M, one_mem _⟩) (Submodule.subset_span ⟨huM, hu_unit⟩))
  have hsa_mem : ∀ h : H →L[ℂ] H, h ∈ M → IsSelfAdjoint h → h ∈ Submodule.span ℂ S := by
    intro h hhM hh
    obtain ⟨Spec, e, _, heM, _, _, hsum, _⟩ := exists_spectral_decomp_of_finiteDimensional hhM hh
    rw [← hsum]
    exact Submodule.sum_mem _ fun μ hμ ↦
      Submodule.smul_mem _ _ (hproj_mem (e μ) (heM μ hμ).1 (heM μ hμ).2.1)
  intro a haM
  let b₁ : H →L[ℂ] H := (2⁻¹ : ℂ) • (a + star a)
  let b₂ : H →L[ℂ] H := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
  have hb₁_mem : b₁ ∈ Submodule.span ℂ S :=
    hsa_mem b₁ (SMulMemClass.smul_mem _ (add_mem haM (star_mem haM)))
      (by change star b₁ = b₁; simp [b₁, star_smul, star_add, add_comm])
  have hb₂_mem : b₂ ∈ Submodule.span ℂ S :=
    hsa_mem b₂ (SMulMemClass.smul_mem _ (sub_mem haM (star_mem haM)))
      (by change star b₂ = b₂; simp [b₂, star_smul, neg_mul, smul_sub, sub_eq_add_neg, add_comm])
  have ha_eq : a = b₁ + Complex.I • b₂ := by
    simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    have h2 : (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a = a := by rw [← add_smul]; norm_num
    rw [hI]; exact h2.symm.trans (by abel)
  rw [ha_eq]
  exact Submodule.add_mem _ hb₁_mem (Submodule.smul_mem _ Complex.I hb₂_mem)

/-- Every finite-dimensional concrete von Neumann algebra admits a nonempty finite spanning family
of unitary elements in `M`. -/
theorem exists_finite_unitary_span [FiniteDimensional ℂ H] (M : VonNeumannAlgebra H) :
    ∃ (d : ℕ) (_ : 0 < d) (u : Fin d → H →L[ℂ] H),
      (∀ i, u i ∈ M ∧ u i ∈ unitary (H →L[ℂ] H)) ∧
      Submodule.span ℂ (Set.range u) = M.toStarSubalgebra.toSubmodule := by
  classical
  let S : Set (H →L[ℂ] H) := {u : H →L[ℂ] H | u ∈ M ∧ u ∈ unitary (H →L[ℂ] H)}
  have hspan := span_unitary_eq_toSubmodule M
  let b := Module.finBasis ℂ M.toStarSubalgebra.toSubmodule
  have hfin : ∀ j, ∃ F : Finset (H →L[ℂ] H),
      (F : Set (H →L[ℂ] H)) ⊆ S ∧ (b j : H →L[ℂ] H) ∈ Submodule.span ℂ (F : Set (H →L[ℂ] H)) := by
    intro j
    have hmem : (b j : H →L[ℂ] H) ∈ Submodule.span ℂ S := by rw [hspan]; exact (b j).2
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp hmem
    refine ⟨Finset.univ.image (fun i : Fin n ↦ (g i : H →L[ℂ] H)), ?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (g i).2
    · rw [← hg]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  choose F hFS hFb using hfin
  let G : Finset (H →L[ℂ] H) := insert 1 (Finset.univ.biUnion F)
  have hG_pos : 0 < G.card := Finset.card_pos.mpr ⟨1, Finset.mem_insert_self 1 _⟩
  have hGS : (G : Set (H →L[ℂ] H)) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxU
    · exact ⟨one_mem M, one_mem _⟩
    · obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hxU
      exact hFS j (Finset.mem_coe.mpr hxj)
  let e : G ≃ Fin G.card := G.equivFin
  let u : Fin G.card → H →L[ℂ] H := fun i ↦ (e.symm i : H →L[ℂ] H)
  have hrange : Set.range u = (G : Set (H →L[ℂ] H)) := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e ⟨x, Finset.mem_coe.mp hx⟩, by simp [u]⟩⟩
    rintro ⟨i, rfl⟩; exact Finset.mem_coe.mpr (e.symm i).2
  refine ⟨G.card, hG_pos, u, fun i ↦ hGS (Finset.mem_coe.mpr (e.symm i).2), ?_⟩
  rw [hrange]
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ (hGS hx).1) ?_
  intro x hxM
  have hx_val : x = ∑ j, b.repr ⟨x, hxM⟩ j • (b j : H →L[ℂ] H) := by
    have h := congrArg M.toStarSubalgebra.toSubmodule.subtype (b.sum_repr ⟨x, hxM⟩).symm
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using h
  rw [hx_val]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.span_mono (fun y hy ↦ ?_) (hFb j)
  exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_coe.mp hy⟩))

/-- Every positive invertible operator `a ∈ M` in a finite-dimensional concrete von Neumann
algebra admits a self-adjoint invertible inverse square root `b ∈ M` satisfying
`b * a * b = 1`, `b * b * a = 1`, and `a * b * b = 1`. -/
theorem exists_inv_sqrt_mem [FiniteDimensional ℂ H] {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (haM : a ∈ M) (hpos : a.toLinearMap.IsPositive) (hunit : IsUnit a) :
    ∃ b ∈ M, IsSelfAdjoint b ∧ IsUnit b ∧ b * a * b = 1 ∧ b * b * a = 1 ∧ a * b * b = 1 := by
  obtain ⟨u, rfl⟩ := hunit
  let aInv : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  have hua : (u : H →L[ℂ] H) * aInv = 1 := u.mul_inv
  have hau : aInv * (u : H →L[ℂ] H) = 1 := u.inv_mul
  have hu_sa : IsSelfAdjoint (u : H →L[ℂ] H) :=
    ((ContinuousLinearMap.isPositive_toLinearMap_iff (u : H →L[ℂ] H)).mp hpos).isSelfAdjoint
  have haInv_sa : IsSelfAdjoint aInv := by
    change star aInv = aInv
    calc star aInv = star aInv * ((u : H →L[ℂ] H) * aInv) := by rw [hua, mul_one]
      _ = (star aInv * star (u : H →L[ℂ] H)) * aInv := by rw [hu_sa.star_eq, mul_assoc]
      _ = star ((u : H →L[ℂ] H) * aInv) * aInv := by rw [star_mul]
      _ = aInv := by rw [hua, star_one, one_mul]
  have haInv_pos : aInv.toLinearMap.IsPositive := by
    rw [ContinuousLinearMap.isPositive_toLinearMap_iff, ContinuousLinearMap.isPositive_def']
    refine ⟨haInv_sa, fun x ↦ ?_⟩
    have hx : (u : H →L[ℂ] H) (aInv x) = x := DFunLike.congr_fun hua x
    have hre : aInv.reApplyInnerSelf x = RCLike.re ⟪aInv x, (u : H →L[ℂ] H) (aInv x)⟫_ℂ := by
      simp [ContinuousLinearMap.reApplyInnerSelf, hx]
    rw [hre]; exact hpos.re_inner_nonneg_right (aInv x)
  let b : H →L[ℂ] H := haInv_pos.sqrt.toContinuousLinearMap
  have hb_sq : b * b = aInv := by ext x; exact DFunLike.congr_fun haInv_pos.sqrt_sq x
  have hb_sa : IsSelfAdjoint b := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]
    exact fun x y ↦ haInv_pos.sqrt_isSymmetric x y
  have hb_comm_a : (u : H →L[ℂ] H) * b = b * (u : H →L[ℂ] H) := by
    have hcomm_inv : Commute (u : H →L[ℂ] H).toLinearMap aInv.toLinearMap := by
      ext x; exact DFunLike.congr_fun (hua.trans hau.symm) x
    ext x; exact DFunLike.congr_fun (haInv_pos.commute_sqrt hcomm_inv) x
  have hb_mem : b ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro c hc
    have hcu : (u : H →L[ℂ] H) * c = c * (u : H →L[ℂ] H) :=
      (mem_commutant_iff.mp hc) (u : H →L[ℂ] H) haM
    have hc_inv : c * aInv = aInv * c := by
      calc c * aInv = (aInv * (u : H →L[ℂ] H)) * c * aInv := by rw [hau, one_mul]
        _ = aInv * ((u : H →L[ℂ] H) * c) * aInv := by simp [mul_assoc]
        _ = aInv * (c * ((u : H →L[ℂ] H) * aInv)) := by rw [hcu]; simp [mul_assoc]
        _ = aInv * c := by rw [hua, mul_one]
    have hcomm_lin : Commute c.toLinearMap aInv.toLinearMap := by
      ext x; exact DFunLike.congr_fun hc_inv x
    ext x; exact DFunLike.congr_fun (haInv_pos.commute_sqrt hcomm_lin) x
  have hbab : b * (u : H →L[ℂ] H) * b = 1 := by
    rw [mul_assoc, hb_comm_a, ← mul_assoc, hb_sq, hau]
  have hbba : b * b * (u : H →L[ℂ] H) = 1 := by rw [hb_sq, hau]
  have habb : (u : H →L[ℂ] H) * b * b = 1 := by rw [mul_assoc, hb_sq, hua]
  exact ⟨b, hb_mem, hb_sa, ⟨⟨b, b * (u : H →L[ℂ] H), by rw [← mul_assoc, hbba], hbab⟩, rfl⟩,
    hbab, hbba, habb⟩

/-- Every two-sided ideal of a finite-dimensional concrete von Neumann algebra `M` is the
annihilator of a central `*`-projection `z ∈ M.center`. -/
theorem exists_centralProj_of_twoSidedIdeal [FiniteDimensional ℂ H] (M : VonNeumannAlgebra H)
    (I : TwoSidedIdeal M) :
    ∃ z : H →L[ℂ] H, z ∈ M.center ∧ IsStarProjection z ∧
      ∀ a : M, a ∈ I ↔ (a : H →L[ℂ] H) * z = 0 := by
  classical
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.of_injective
      M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype Subtype.val_injective
  let coeM : M →+ (H →L[ℂ] H) := ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩
  obtain ⟨k, z, hz_min, hz_orth, hz_sum⟩ := exists_central_decomp_of_finiteDimensional M
  let zM : Fin k → M := fun i ↦ ⟨z i, M.center_le (hz_min i).1⟩
  have hdichot : ∀ i : Fin k, zM i ∈ I ∨ ∀ a : M, a ∈ I → (a : H →L[ℂ] H) * z i = 0 := by
    intro i
    by_cases hzi : zM i ∈ I
    · exact Or.inl hzi
    · right
      intro a haI
      by_contra hne
      obtain ⟨m, hm, v, hvM, he0_min, hv_init, hv_orth, hv_sum, hv_expand⟩ :=
        exists_matrixUnits_of_isMinimalProj_center (hz_min i)
      let e₀ := star (v ⟨0, hm⟩) * v ⟨0, hm⟩
      have hv_right : ∀ r : Fin m, v r * e₀ = v r :=
        fun r ↦ mul_init_of_star_mul_eq he0_min.2.1 (hv_init r)
      obtain ⟨C, hC, _⟩ := hv_expand (a : H →L[ℂ] H) a.2
      have hza_ne : z i * (a : H →L[ℂ] H) ≠ 0 := by
        rwa [mul_comm_of_mem_center (hz_min i).1 a.2]
      have hC_ne : ∃ r₀ r₁ : Fin m, C r₀ r₁ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hza_ne; rw [hC]
        exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [hall r r']
      obtain ⟨r₀, r₁, hC01⟩ := hC_ne
      have hproj_eq : star (v r₀) * (z i * (a : H →L[ℂ] H)) * v r₁ = C r₀ r₁ • e₀ := by
        rw [hC, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single_of_mem r₀ (Finset.mem_univ r₀)]
        · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single_of_mem r₁ (Finset.mem_univ r₁)]
          · simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc]
            rw [hv_init r₀, mul_assoc, hv_init r₁, he0_min.2.1.isIdempotentElem.eq]
          · intro l _ hl
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, hv_orth l r₁ hl, mul_zero,
              smul_zero]
        · intro r _ hr
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_eq_zero fun l _ ↦ by
            simp only [mul_smul_comm, ← mul_assoc, hv_orth r₀ r (Ne.symm hr), zero_mul, smul_zero]
      have hver_mem : ∀ r : Fin m,
          (⟨v r * star (v r), mul_mem (hvM r) (star_mem (hvM r))⟩ : M) ∈ I := by
        intro r
        let leftOp : M :=
          ⟨(C r₀ r₁)⁻¹ • (v r * star (v r₀) * z i),
            SMulMemClass.smul_mem _ (mul_mem (mul_mem (hvM r) (star_mem (hvM r₀)))
              (M.center_le (hz_min i).1))⟩
        let rightOp : M := ⟨v r₁ * star (v r), mul_mem (hvM r₁) (star_mem (hvM r))⟩
        have hmem := I.mul_mem_right (leftOp * a) rightOp (I.mul_mem_left leftOp a haI)
        have heq_val : ((leftOp * a * rightOp : M) : H →L[ℂ] H) = v r * star (v r) := by
          change ((C r₀ r₁)⁻¹ • (v r * star (v r₀) * z i)) * (a : H →L[ℂ] H) *
            (v r₁ * star (v r)) = v r * star (v r)
          calc ((C r₀ r₁)⁻¹ • (v r * star (v r₀) * z i)) * (a : H →L[ℂ] H) * (v r₁ * star (v r))
              = (C r₀ r₁)⁻¹ • (v r * (star (v r₀) * (z i * (a : H →L[ℂ] H)) * v r₁) *
                  star (v r)) := by simp [mul_assoc]
            _ = (C r₀ r₁)⁻¹ • (v r * (C r₀ r₁ • e₀) * star (v r)) := by rw [hproj_eq]
            _ = ((C r₀ r₁)⁻¹ * C r₀ r₁) • (v r * e₀ * star (v r)) := by simp [smul_smul]
            _ = v r * star (v r) := by rw [inv_mul_cancel₀ hC01, one_smul, hv_right r]
        exact (Subtype.ext heq_val : leftOp * a * rightOp =
          (⟨v r * star (v r), mul_mem (hvM r) (star_mem (hvM r))⟩ : M)) ▸ hmem
      have hz_eq : zM i = ∑ r : Fin m, ⟨v r * star (v r), mul_mem (hvM r) (star_mem (hvM r))⟩ := by
        apply Subtype.ext
        change z i = coeM (∑ r : Fin m, ⟨v r * star (v r), mul_mem (hvM r) (star_mem (hvM r))⟩)
        rw [map_sum]; exact hv_sum.symm
      exact hzi (hz_eq ▸ sum_mem fun r _ ↦ hver_mem r)
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ zM i ∉ I
  let Z : H →L[ℂ] H := ∑ i ∈ S, z i
  have hZ_proj : IsStarProjection Z := by
    refine ⟨?_, ?_⟩
    · change (∑ i ∈ S, z i) * (∑ j ∈ S, z j) = ∑ i ∈ S, z i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
      · exact (hz_min i).2.1.isIdempotentElem.eq
      · intro j _ hji; exact hz_orth i j (Ne.symm hji)
    · change star (∑ i ∈ S, z i) = ∑ i ∈ S, z i
      rw [star_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hz_min i).2.1.isSelfAdjoint.star_eq
  refine ⟨Z, sum_mem fun i _ ↦ (hz_min i).1, hZ_proj, fun a ↦ ⟨fun haI ↦ ?_, fun haZ ↦ ?_⟩⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi ↦
      (hdichot i).resolve_left (Finset.mem_filter.mp hi).2 a haI
  · have ha_sum : a = ∑ i ∈ Sᶜ, a * zM i := by
      apply Subtype.ext
      change (a : H →L[ℂ] H) = coeM (∑ i ∈ Sᶜ, a * zM i)
      rw [map_sum]
      have h1 : (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * (∑ i : Fin k, z i) := by rw [hz_sum, mul_one]
      have h2 : ∑ i : Fin k, z i = Z + ∑ i ∈ Sᶜ, z i := by rw [Finset.sum_add_sum_compl]
      rw [h1, h2, mul_add, haZ, zero_add, Finset.mul_sum]; rfl
    rw [ha_sum]
    refine sum_mem fun i hi ↦ I.mul_mem_left a (zM i) ?_
    have hi' : i ∉ S := Finset.mem_compl.mp hi
    by_contra hnot; exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)

/-- Every unital `⋆`-automorphism of `H →L[ℂ] H` on a finite-dimensional complex Hilbert space
`H` is inner, i.e., given by conjugation by a unitary operator `u ∈ unitary (H →L[ℂ] H)`. -/
theorem exists_unitary_conj_of_starAlgEquiv [FiniteDimensional ℂ H]
    (Φ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ∃ u : H →L[ℂ] H, u ∈ unitary (H →L[ℂ] H) ∧ ∀ T : H →L[ℂ] H, Φ T = u * T * star u := by
  have hcont : Continuous Φ := Φ.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨U, hU⟩ := StarAlgEquiv.eq_linearIsometryEquivConjStarAlgEquiv Φ hcont
  let u : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm U
  refine ⟨(u : H →L[ℂ] H), u.2, fun T ↦ ?_⟩
  have hconj := Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv U
  have hT := congrArg (fun Ψ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) ↦ Ψ T) (hU.trans hconj.symm)
  simpa [u, Unitary.conjStarAlgAut_apply] using hT

end AuxiliaryStructure

/-! ### Section 5: Non-Degenerate Concrete Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Concrete intended-domain witness on `BlockHilbertSpace 2 ![2, 1] ![1, 2]`: the model algebra
`M₂(ℂ) ⊕ (ℂ ⊗ I₂)` is strictly between `⊥` and `⊤`, its commutant `(I₂ ⊗ ℂ) ⊕ M₂(ℂ)` is strictly
between `⊥` and `⊤`, and both block projections are minimal central projections. -/
theorem blockMatrixAlgebra_two_blocks_witness :
    let M := blockMatrixAlgebra 2 ![2, 1] ![1, 2]
    M ≠ ⊥ ∧ M ≠ ⊤ ∧ M.commutant ≠ ⊥ ∧ M.commutant ≠ ⊤ ∧
      M.center.IsMinimalProj (blockProj 2 ![2, 1] ![1, 2] 0) ∧
      M.center.IsMinimalProj (blockProj 2 ![2, 1] ![1, 2] 1) := by
  intro M
  have hmin0 : M.center.IsMinimalProj (blockProj 2 ![2, 1] ![1, 2] 0) :=
    isMinimalProj_center_blockProj (by decide) (by decide)
  have hmin1 : M.center.IsMinimalProj (blockProj 2 ![2, 1] ![1, 2] 1) :=
    isMinimalProj_center_blockProj (by decide) (by decide)
  have hp0_ne_one : blockProj 2 ![2, 1] ![1, 2] 0 ≠ 1 := fun h ↦ by
    have hmul : blockProj 2 ![2, 1] ![1, 2] 0 * blockProj 2 ![2, 1] ![1, 2] 1 = 0 :=
      blockProj_mul_of_ne (by decide)
    rw [h, one_mul] at hmul; exact hmin1.2.2.1 hmul
  have hp0_not_bot : blockProj 2 ![2, 1] ![1, 2] 0 ∉ (⊥ : VonNeumannAlgebra _) := by
    rw [mem_bot]; rintro ⟨c, hc⟩
    have hidem := hmin0.2.1.isIdempotentElem.eq
    rw [← hc] at hidem
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_smul, mul_one] at hidem
    let oneOp : BlockHilbertSpace 2 ![2, 1] ![1, 2] →L[ℂ] BlockHilbertSpace 2 ![2, 1] ![1, 2] := 1
    have h1ne : oneOp ≠ 0 := fun h10 ↦ hmin0.2.2.1 (by
      rw [← mul_one (blockProj 2 ![2, 1] ![1, 2] 0)]
      change blockProj 2 ![2, 1] ![1, 2] 0 * oneOp = 0; rw [h10, mul_zero])
    have hcc : (c * c - c) • oneOp = 0 := by rw [sub_smul, hidem, sub_self]
    rcases mul_eq_zero.mp (by linear_combination (smul_eq_zero.mp hcc).resolve_right h1ne :
        c * (c - 1) = 0) with rfl | hc1
    · exact hmin0.2.2.1 (by simpa using hc.symm)
    · exact hp0_ne_one (by simpa [sub_eq_zero.mp hc1] using hc.symm)
  have hM_ne_bot : M ≠ ⊥ := fun h ↦
    hp0_not_bot (h ▸ blockProj_mem_blockMatrixAlgebra 2 ![2, 1] ![1, 2] 0)
  have hMc_ne_bot : M.commutant ≠ ⊥ := by
    rw [commutant_blockMatrixAlgebra]
    exact fun h ↦ hp0_not_bot (h ▸ blockProj_mem_blockCommutantAlgebra 2 ![2, 1] ![1, 2] 0)
  exact ⟨hM_ne_bot, fun h ↦ hMc_ne_bot (by rw [h, commutant_top]), hMc_ne_bot,
    fun h ↦ hM_ne_bot (by rw [← M.commutant_commutant, h, commutant_top]), hmin0, hmin1⟩

/-- Concrete non-vacuity witness for `exists_unitary_conj_of_starAlgEquiv` on
`EuclideanSpace ℂ (Fin 2)`: every `⋆`-automorphism of `B(ℂ²)` is unitarily inner, illustrated on
the non-identity coordinate-swap automorphism. -/
theorem exists_unitary_conj_coordinateSwap_fin2 :
    let Uswap : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
    let Φ := conjStarAlgEquiv Uswap
    Φ ≠ StarAlgEquiv.refl ℂ _ ∧
      ∃ u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        u ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
        ∀ T, Φ T = u * T * star u := by
  intro Uswap Φ
  refine ⟨fun h ↦ ?_, exists_unitary_conj_of_starAlgEquiv Φ⟩
  let P0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := diagTwoStarAlgHom ![1, 0]
  have h0 := congrArg (fun Ψ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ↦
    Ψ P0 (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) 0) h
  have h1 : Φ P0 (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) 0 = 0 := by
    simp [Φ, Uswap, P0, diagTwoStarAlgHom_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  have h2 : (StarAlgEquiv.refl ℂ
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) P0
      (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) 0 = 1 := by simp [P0, diagTwoStarAlgHom_apply]
  rw [h1, h2] at h0; exact zero_ne_one h0

end ConcreteWitnesses

end VonNeumannAlgebra
