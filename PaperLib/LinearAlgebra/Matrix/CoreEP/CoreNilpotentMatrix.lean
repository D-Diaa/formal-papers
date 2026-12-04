module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core–Nilpotent Block Similarity, QDR Factorization, and Drazin Inverse Representations

This module establishes matrix block-similarity, nilpotency-index, QDR factorization, and
full-rank generalized-inverse representation theorems building on
`PaperLib.LinearAlgebra.Matrix.CoreEP.Basic`,
`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`, and
`PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank`:

1. **Core–nilpotent block similarity**: every square matrix `A : Matrix n n K` over a field `K`
   with `r = (A ^ drazinIndex A).rank` is similar via an invertible matrix `P` and block
   reindexing `e : Fin r ⊕ Fin (Fintype.card n - r) ≃ n` to `fromBlocks C 0 0 N`, where `C` is
   invertible, `N` is nilpotent (with `N ^ drazinIndex A = 0` when `1 ≤ drazinIndex A`), and
   `corePart A`, `nilpotentPart A`, and `drazinInverse A` correspond simultaneously to
   `fromBlocks C 0 0 0`, `fromBlocks 0 0 0 N`, and `fromBlocks C⁻¹ 0 0 0`.
2. **Drazin index of the nilpotent part**: over any nonempty finite index type `n`,
   `drazinIndex (nilpotentPart A) = max (drazinIndex A) 1` (and `drazinIndex (nilpotentPart A) =
   drazinIndex A` whenever `1 ≤ drazinIndex A`, while `drazinIndex (nilpotentPart A) = 0` when `n`
   is empty).
3. **Full-rank QDR factorization and triple-product pseudoinverse**: every `A : Matrix (Fin m)
   (Fin n) 𝕜` over `ℝ` or `ℂ` factors as `A = Q * D * R` with `Q.IsUnitaryCols`, `D.IsDiag`,
   `IsUnit D`, `∀ j, 0 < D j j`, and `R.rank = A.rank`. Over any star-ordered field, any full-rank
   triple factorization `Aᴴ = Q * D * R₀` satisfies `IsUnit (R₀ * A * Q)` and
   `A.pinv = Q * (R₀ * A * Q)⁻¹ * R₀`.
4. **Full-rank and QDR Drazin inverse representations**: for any square matrix `A : Matrix m m K`
   over a field `K` and `p ≥ drazinIndex A`, any full-rank factorization `A ^ p = L * R₀` yields
   `IsUnit (R₀ * A * L)` and `drazinInverse A = L * (R₀ * A * L)⁻¹ * R₀`, and any triple
   factorization `A ^ p = Q * D * R₀` with invertible `D` yields
   `drazinInverse A = Q * (R₀ * A * Q)⁻¹ * R₀`.
5. **Concrete `Fin 3` and `Fin 2` witnesses**: explicit block-similarity, nilpotent-index, and QDR
   Drazin/Moore–Penrose computations on `PaperLib.Matrix.finThreeCoreEPBenchmark` over `ℚ` and on a
   non-EP index-`1` `2 × 2` matrix over `ℝ`.

## Main declarations

* `PaperLib.Matrix.exists_core_nilpotent_block_similarity`.
* `PaperLib.Matrix.nilpotentPart_pow_eq_zero_iff`,
  `PaperLib.Matrix.drazinIndex_nilpotentPart_eq`,
  `PaperLib.Matrix.drazinIndex_nilpotentPart_eq_of_one_le`,
  `PaperLib.Matrix.drazinIndex_nilpotentPart_eq_zero_of_isEmpty`.
* `PaperLib.Matrix.exists_qdr_factorization`, `PaperLib.Matrix.pinv_eq_of_qdr_conjTranspose`,
  `PaperLib.Matrix.pinv_eq_of_full_rank_conjTranspose`.
* `PaperLib.Matrix.isUnit_mul_mul_of_full_rank_pow`,
  `PaperLib.Matrix.drazinInverse_eq_of_full_rank_pow`,
  `PaperLib.Matrix.drazinInverse_eq_of_qdr_pow`,
  `PaperLib.Matrix.exists_qdr_drazinInverse_of_pow`.
* `PaperLib.Matrix.core_nilpotent_block_similarity_finThreeCoreEPBenchmark`,
  `PaperLib.Matrix.drazinIndex_nilpotentPart_finThreeCoreEPBenchmark`,
  `PaperLib.Matrix.qdr_drazinInverse_finThreeCoreEPBenchmark`,
  `PaperLib.Matrix.finTwoNonEPWitness_coreNilpotent_and_qdr`.

## References

* M. P. Drazin, *Pseudo-Inverses in Associative Rings and Semigroups*, Amer. Math. Monthly 65
  (1958), 506–514, doi:10.1080/00029890.1958.11991949.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*, SIAM, 2009,
  doi:10.1137/1.9780898719048.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, doi:10.56021/9781421407944.
-/

public section

open scoped Matrix ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Core–nilpotent block similarity -/

section BlockSimilarity

private lemma isUnit_of_linearEquiv_toMatrix {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module K V] (b : Module.Basis ι K V) (e : V ≃ₗ[K] V) :
    IsUnit (LinearMap.toMatrix b b e.toLinearMap) := by
  refine IsUnit.of_mul_eq_one (LinearMap.toMatrix b b e.symm.toLinearMap) ?_
  rw [← LinearMap.toMatrix_comp]
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext x; simp
  rw [hcomp, LinearMap.toMatrix_id]

private lemma conj_fromBlocks_add {K n r s : Type*} [Field K] [Fintype n] [DecidableEq n]
    (e : r ⊕ s ≃ n) (P : Matrix n n K)
    (A₁₁ B₁₁ : Matrix r r K) (A₁₂ B₁₂ : Matrix r s K)
    (A₂₁ B₂₁ : Matrix s r K) (A₂₂ B₂₂ : Matrix s s K) :
    P * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e * P⁻¹ +
      P * (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e * P⁻¹ =
      P * (fromBlocks (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₂₁ + B₂₁) (A₂₂ + B₂₂)).reindex e e * P⁻¹ := by
  classical
  calc P * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e * P⁻¹ +
        P * (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e * P⁻¹
      = (P * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e +
          P * (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e) * P⁻¹ := (Matrix.add_mul _ _ _).symm
    _ = P * ((fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e +
          (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e) * P⁻¹ := by rw [← Matrix.mul_add]
    _ = P * (fromBlocks (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₂₁ + B₂₁) (A₂₂ + B₂₂)).reindex e e * P⁻¹ := by
        congr 2; ext i j
        simp only [Matrix.add_apply, reindex_apply, submatrix_apply]
        cases e.symm i <;> cases e.symm j <;> rfl

private lemma fromBlocks_zero_left_pow {K r s : Type*} [Semiring K] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (N : Matrix s s K) :
    ∀ m : ℕ, 1 ≤ m → (fromBlocks (0 : Matrix r r K) 0 0 N) ^ m = fromBlocks 0 0 0 (N ^ m)
  | 0, hm => absurd hm (Nat.not_succ_le_zero 0)
  | 1, _ => by simp
  | m + 2, _ => by
    rw [pow_succ, fromBlocks_zero_left_pow N (m + 1) (Nat.succ_pos m), fromBlocks_multiply]
    simp [pow_succ]

private lemma conj_fromBlocks_mul {K n r s : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Fintype r] [Fintype s]
    (e : r ⊕ s ≃ n) {P : Matrix n n K} (hP : IsUnit P)
    (A₁₁ B₁₁ : Matrix r r K) (A₁₂ B₁₂ : Matrix r s K)
    (A₂₁ B₂₁ : Matrix s r K) (A₂₂ B₂₂ : Matrix s s K) :
    (P * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e * P⁻¹) *
        (P * (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e * P⁻¹) =
      P * ((fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) * (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)).reindex e e * P⁻¹ := by
  classical
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPinv : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
  calc (P * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e * P⁻¹) *
        (P * (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e * P⁻¹)
      = P * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e * (P⁻¹ * P) *
          (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = P * ((fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e *
          (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).reindex e e) * P⁻¹ := by
        rw [hPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = P * ((fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) * (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)).reindex e e * P⁻¹ := by
        change P * (reindexAlgEquiv K K e (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) *
          reindexAlgEquiv K K e (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)) * P⁻¹ = _
        rw [← map_mul]; rfl

private lemma conj_pow {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {P : Matrix n n K} (hP : IsUnit P) (M : Matrix n n K) :
    ∀ m : ℕ, 1 ≤ m → (P * M * P⁻¹) ^ m = P * M ^ m * P⁻¹
  | 0, hm => absurd hm (Nat.not_succ_le_zero 0)
  | 1, _ => by simp
  | k + 2, _ => by
    have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
    have hPinv : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
    rw [pow_succ, conj_pow hP M (k + 1) (Nat.succ_pos k)]
    calc (P * M ^ (k + 1) * P⁻¹) * (P * M * P⁻¹)
        = P * M ^ (k + 1) * (P⁻¹ * P) * M * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (M ^ (k + 1) * M) * P⁻¹ := by
          rw [hPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * M ^ (k + 2) * P⁻¹ := by rw [← pow_succ]

private lemma reindex_pow {K a b : Type*} [Field K] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (M : Matrix a a K) (m : ℕ) :
    (M.reindex e e) ^ m = (M ^ m).reindex e e := by
  change (reindexAlgEquiv K K e M) ^ m = reindexAlgEquiv K K e (M ^ m)
  rw [map_pow]

/-- **Core–nilpotent block similarity theorem**: over any field `K`, every square matrix
`A : Matrix n n K` with Fitting core rank `r = (A ^ drazinIndex A).rank` is simultaneously similar
via a block reindexing `e : Fin r ⊕ Fin (Fintype.card n - r) ≃ n` and an invertible matrix
`P : Matrix n n K` to `fromBlocks C 0 0 N`, where `C` is invertible, `N` is nilpotent (and
`N ^ drazinIndex A = 0` when `1 ≤ drazinIndex A`), and `corePart A`, `nilpotentPart A`, and
`drazinInverse A` are carried to `fromBlocks C 0 0 0`, `fromBlocks 0 0 0 N`, and
`fromBlocks C⁻¹ 0 0 0`. -/
theorem exists_core_nilpotent_block_similarity {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) :
    let r := (A ^ drazinIndex A).rank
    ∃ (e : Fin r ⊕ Fin (Fintype.card n - r) ≃ n) (P : Matrix n n K)
      (C : Matrix (Fin r) (Fin r) K)
      (N : Matrix (Fin (Fintype.card n - r)) (Fin (Fintype.card n - r)) K),
      IsUnit P ∧ IsUnit C ∧ IsNilpotent N ∧
      (1 ≤ drazinIndex A → N ^ drazinIndex A = 0) ∧
      A = P * (fromBlocks C 0 0 N).reindex e e * P⁻¹ ∧
      corePart A = P * (fromBlocks C 0 0 0).reindex e e * P⁻¹ ∧
      nilpotentPart A = P * (fromBlocks 0 0 0 N).reindex e e * P⁻¹ ∧
      drazinInverse A = P * (fromBlocks C⁻¹ 0 0 0).reindex e e * P⁻¹ := by
  intro r
  set k := drazinIndex A
  set f : Module.End K (n → K) := A.mulVecLin
  set U : Submodule K (n → K) := LinearMap.range (A ^ k).mulVecLin
  set V : Submodule K (n → K) := LinearMap.ker (A ^ k).mulVecLin
  have hUV : IsCompl U V := isCompl_range_pow_drazinIndex_ker_pow_drazinIndex A
  have hrU : Module.finrank K U = r := rfl
  have hrn : r ≤ Fintype.card n := (A ^ k).rank_le_card_width
  have hdim_sum : Module.finrank K U + Module.finrank K V = Fintype.card n := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
  have hrV : Module.finrank K V = Fintype.card n - r := by omega
  let bU : Module.Basis (Fin r) K U := Module.finBasisOfFinrankEq K U hrU
  let bV : Module.Basis (Fin (Fintype.card n - r)) K V := Module.finBasisOfFinrankEq K V hrV
  let eUV : (U × V) ≃ₗ[K] (n → K) := Submodule.prodEquivOfIsCompl U V hUV
  let b : Module.Basis (Fin r ⊕ Fin (Fintype.card n - r)) K (n → K) := (bU.prod bV).map eUV
  let e : Fin r ⊕ Fin (Fintype.card n - r) ≃ n := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
  let b' : Module.Basis n K (n → K) := b.reindex e
  let std : Module.Basis n K (n → K) := Pi.basisFun K n
  let P : Matrix n n K := std.toMatrix b'
  have hU_inv : ∀ x ∈ U, f x ∈ U := by
    rintro _ ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← pow_succ']
    have hmem : (A ^ (k + 1)).mulVecLin w ∈ LinearMap.range (A ^ (k + 1)).mulVecLin :=
      ⟨w, rfl⟩
    rwa [range_pow_eq_of_drazinIndex_le (Nat.le_succ k)] at hmem
  have hV_inv : ∀ x ∈ V, f x ∈ V := by
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [mulVecLin_apply, mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, hx, mulVec_zero]
  let fU : Module.End K U := f.restrict hU_inv
  let fV : Module.End K V := f.restrict hV_inv
  have hfU_bij : Function.Bijective fU := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨y, hyU⟩ hy
      rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.restrict_apply] at hy
      have hy0 : f y = 0 := by simpa using hy
      have hyV : y ∈ V := by
        have hker : y ∈ LinearMap.ker (A ^ (k + 1)).mulVecLin := by
          rw [LinearMap.mem_ker, mulVecLin_apply, pow_succ, ← mulVec_mulVec]
          change (A ^ k).mulVecLin (f y) = 0
          rw [hy0, map_zero]
        rwa [ker_pow_eq_of_drazinIndex_le (Nat.le_succ k)] at hker
      have hybot : y ∈ U ⊓ V := ⟨hyU, hyV⟩
      rw [hUV.inf_eq_bot, Submodule.mem_bot] at hybot
      exact Subtype.ext hybot
    · rintro ⟨y, hyU⟩
      have hy1 : y ∈ LinearMap.range (A ^ (k + 1)).mulVecLin := by
        rwa [range_pow_eq_of_drazinIndex_le (Nat.le_succ k)]
      rcases hy1 with ⟨w, hw⟩
      refine ⟨⟨(A ^ k).mulVecLin w, ⟨w, rfl⟩⟩, Subtype.ext ?_⟩
      simpa [fU, f, pow_succ', mulVecLin_apply, mulVec_mulVec] using hw
  let eU : U ≃ₗ[K] U := LinearEquiv.ofBijective fU hfU_bij
  let C : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix bU bU fU
  let N : Matrix (Fin (Fintype.card n - r)) (Fin (Fintype.card n - r)) K :=
    LinearMap.toMatrix bV bV fV
  have hP_unit : IsUnit P :=
    IsUnit.of_mul_eq_one (b'.toMatrix std) (std.toMatrix_mul_toMatrix_flip b')
  have hP_inv : P⁻¹ = b'.toMatrix std :=
    inv_eq_right_inv (std.toMatrix_mul_toMatrix_flip b')
  have hC_unit : IsUnit C := by
    change IsUnit (LinearMap.toMatrix bU bU eU.toLinearMap)
    exact isUnit_of_linearEquiv_toMatrix bU eU
  have hfV_pow : fV ^ k = 0 := by
    ext ⟨x, hxV⟩
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero]
    have hpow_apply : ∀ m : ℕ, ((fV ^ m) ⟨x, hxV⟩ : n → K) = (A ^ m).mulVecLin x := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        calc ((fV ^ (m + 1)) ⟨x, hxV⟩ : n → K)
            = f (((fV ^ m) ⟨x, hxV⟩ : n → K)) := by rw [pow_succ']; rfl
          _ = A *ᵥ ((A ^ m).mulVecLin x) := by rw [ihm]; rfl
          _ = (A * A ^ m) *ᵥ x := by rw [mulVecLin_apply, ← mulVec_mulVec]
          _ = (A ^ (m + 1)).mulVecLin x := by rw [← pow_succ', mulVecLin_apply]
    have hx0 : (A ^ k).mulVecLin x = 0 := LinearMap.mem_ker.mp hxV
    rw [hpow_apply k, hx0]
  have hNk_of_pos : 1 ≤ k → N ^ k = 0 := fun _ ↦ by
    rw [LinearMap.toMatrix_pow, hfV_pow, map_zero]
  have hN_nil : IsNilpotent N := by
    by_cases hk0 : k = 0
    · refine ⟨1, ?_⟩
      have hV_bot : V = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        simpa [V, hk0] using hx
      have hr_eq : r = Fintype.card n := by
        have hfin0 : Module.finrank K V = 0 := by rw [hV_bot]; simp
        omega
      ext i j
      exact Fin.elim0 (Fin.cast (by omega) i)
    · exact ⟨k, hNk_of_pos (Nat.one_le_iff_ne_zero.mpr hk0)⟩
  have hmat_b : LinearMap.toMatrix b b f = fromBlocks C 0 0 N := by
    have hb_inl : ∀ i : Fin r, b (Sum.inl i) = (bU i : n → K) := fun i ↦ by
      simp [b, eUV]
    have hb_inr : ∀ j : Fin (Fintype.card n - r), b (Sum.inr j) = (bV j : n → K) := fun j ↦ by
      simp [b, eUV]
    have hrepr_U : ∀ (u : U),
        (∀ i : Fin r, b.repr (u : n → K) (Sum.inl i) = bU.repr u i) ∧
        (∀ i : Fin (Fintype.card n - r), b.repr (u : n → K) (Sum.inr i) = 0) := fun u ↦ by
      have hrep : b.repr (u : n → K) = (bU.prod bV).repr (u, 0) := by
        rw [show b = (bU.prod bV).map eUV from rfl, Module.Basis.map_repr]
        simp [eUV]
      simp [hrep, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
    have hrepr_V : ∀ (v : V),
        (∀ i : Fin r, b.repr (v : n → K) (Sum.inl i) = 0) ∧
        (∀ i : Fin (Fintype.card n - r), b.repr (v : n → K) (Sum.inr i) = bV.repr v i) :=
        fun v ↦ by
      have hrep : b.repr (v : n → K) = (bU.prod bV).repr (0, v) := by
        rw [show b = (bU.prod bV).map eUV from rfl, Module.Basis.map_repr]
        simp [eUV]
      simp [hrep, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix_apply, hb_inl j, show f (bU j : n → K) = (fU (bU j) : n → K)
        from rfl, (hrepr_U (fU (bU j))).1 i, C]
    · simp [LinearMap.toMatrix_apply, hb_inr j, show f (bV j : n → K) = (fV (bV j) : n → K)
        from rfl, (hrepr_V (fV (bV j))).1 i]
    · simp [LinearMap.toMatrix_apply, hb_inl j, show f (bU j : n → K) = (fU (bU j) : n → K)
        from rfl, (hrepr_U (fU (bU j))).2 i]
    · simp [LinearMap.toMatrix_apply, hb_inr j, show f (bV j : n → K) = (fV (bV j) : n → K)
        from rfl, (hrepr_V (fV (bV j))).2 i, N]
  have hmat_b' : LinearMap.toMatrix b' b' f = (fromBlocks C 0 0 N).reindex e e := by
    rw [← hmat_b]
    ext i j
    simp [b', LinearMap.toMatrix_apply, reindex_apply]
  have hA_eq : A = P * (fromBlocks C 0 0 N).reindex e e * P⁻¹ := by
    have hstd : LinearMap.toMatrix std std f = A := by
      rw [LinearMap.toMatrix_eq_toMatrix']
      exact LinearMap.toMatrix'_toLin' A
    rw [← hstd, ← hmat_b', hP_inv]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := std) (c := std)
      (b' := b') (c' := b') (f := f)).symm
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC_unit
  have hCCinv : C * C⁻¹ = 1 := mul_nonsing_inv C hCdet
  have hCinvC : C⁻¹ * C = 1 := nonsing_inv_mul C hCdet
  let Ctilde : Matrix n n K := P * (fromBlocks C 0 0 (0 : Matrix (Fin (Fintype.card n - r))
    (Fin (Fintype.card n - r)) K)).reindex e e * P⁻¹
  let Ntilde : Matrix n n K := P * (fromBlocks (0 : Matrix (Fin r) (Fin r) K) 0 0 N).reindex
    e e * P⁻¹
  let Xtilde : Matrix n n K := P * (fromBlocks C⁻¹ 0 0 (0 : Matrix (Fin (Fintype.card n - r))
    (Fin (Fintype.card n - r)) K)).reindex e e * P⁻¹
  have hsum_CN : A = Ctilde + Ntilde := by
    rw [hA_eq, conj_fromBlocks_add]; simp
  have hCN : Ctilde * Ntilde = 0 := by
    rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]; simp
  have hNC : Ntilde * Ctilde = 0 := by
    rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]; simp
  have hNtilde_nil : IsNilpotent Ntilde := by
    obtain ⟨m, hm⟩ := hN_nil
    refine ⟨m + 1, ?_⟩
    have hm1 : N ^ (m + 1) = 0 := by rw [pow_succ, hm, Matrix.zero_mul]
    rw [conj_pow hP_unit _ (m + 1) (Nat.succ_pos m), reindex_pow,
      fromBlocks_zero_left_pow N (m + 1) (Nat.succ_pos m), hm1, fromBlocks_zero]
    simp
  have hCX_drazin : IsDrazinInverseOf Ctilde Xtilde 1 := by
    rw [isDrazinInverseOf_one_iff_mul_and_comm]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Ctilde, Xtilde]
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hCCinv]
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]
      simp
    · dsimp only [Ctilde, Xtilde]
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hCinvC]
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]
      simp
    · dsimp only [Ctilde, Xtilde]
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hCCinv]
      symm
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]
      simp [hCinvC]
  have hdecomp := eq_corePart_and_nilpotentPart_of_decomp hCX_drazin.drazinIndex_le hNtilde_nil
    hsum_CN hCN hNC
  have hX_drazin : IsDrazinInverseOf A Xtilde (max k 1) := by
    have hNX : Ntilde * Xtilde = 0 := by
      dsimp only [Ntilde, Xtilde]
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]; simp
    have hXN : Xtilde * Ntilde = 0 := by
      dsimp only [Ntilde, Xtilde]
      rw [conj_fromBlocks_mul e hP_unit, fromBlocks_multiply]; simp
    have hcommAX : Commute A Xtilde := by
      rw [hsum_CN, Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add, hNX, hXN, add_zero,
        add_zero, hCX_drazin.commute.eq]
    have hXAX : Xtilde * A * Xtilde = Xtilde := by
      rw [hsum_CN, Matrix.mul_add, hXN, add_zero, hCX_drazin.mul_self]
    refine isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hcommAX, hXAX, ?_⟩
    have hm1 : 1 ≤ max k 1 := le_max_right k 1
    have hmk : k ≤ max k 1 := le_max_left k 1
    have hAm : A ^ max k 1 = Ctilde ^ max k 1 := by
      rw [hdecomp.1]
      exact (pow_corePart_eq_pow hm1 hmk).symm
    have hAm1 : A ^ (max k 1 + 1) = Ctilde ^ (max k 1 + 1) := by
      rw [hdecomp.1]
      exact (pow_corePart_eq_pow (Nat.le_succ_of_le hm1) (hmk.trans (Nat.le_succ _))).symm
    rw [hAm1, hAm]
    exact hCX_drazin.pow_succ_mul_eq_pow hm1
  exact ⟨e, P, C, N, hP_unit, hC_unit, hN_nil, hNk_of_pos, hA_eq, hdecomp.1.symm,
    hdecomp.2.symm, hX_drazin.eq_drazinInverse.symm⟩

end BlockSimilarity

/-! ### 2. Drazin index of the nilpotent part -/

section NilpotentDrazinIndex

private lemma pow_corePart_eq_pow_of_nilpotentPart_pow {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {A : Matrix n n K} {m : ℕ} (hNm : nilpotentPart A ^ m = 0) (hm : 1 ≤ m) :
    corePart A ^ m = A ^ m := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  subst ht
  have hsplit : (corePart A + nilpotentPart A) ^ (t + 1) =
      corePart A ^ (t + 1) + nilpotentPart A ^ (t + 1) := by
    clear hNm hm
    induction t with
    | zero => simp
    | succ t ih =>
      have hcn : corePart A ^ (t + 1) * nilpotentPart A = 0 := by
        rw [pow_succ, Matrix.mul_assoc, corePart_mul_nilpotentPart, Matrix.mul_zero]
      have hnc : nilpotentPart A ^ (t + 1) * corePart A = 0 := by
        rw [pow_succ, Matrix.mul_assoc, nilpotentPart_mul_corePart, Matrix.mul_zero]
      rw [pow_succ _ (t + 1), ih, add_mul, mul_add, mul_add, hcn, hnc, add_zero, zero_add,
        ← pow_succ, ← pow_succ]
  calc corePart A ^ (t + 1)
      = corePart A ^ (t + 1) + nilpotentPart A ^ (t + 1) := by rw [hNm, add_zero]
    _ = (corePart A + nilpotentPart A) ^ (t + 1) := hsplit.symm
    _ = A ^ (t + 1) := by rw [corePart_add_nilpotentPart]

/-- For every square matrix `A : Matrix n n K` over a field `K` and every `m ≥ 1`,
`nilpotentPart A ^ m = 0` holds if and only if `drazinIndex A ≤ m`. -/
theorem nilpotentPart_pow_eq_zero_iff {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) {m : ℕ} (hm : 1 ≤ m) :
    nilpotentPart A ^ m = 0 ↔ drazinIndex A ≤ m := by
  refine ⟨fun hNm ↦ ?_, fun hmk ↦ nilpotentPart_pow_eq_zero_of_le hm hmk⟩
  have hcore : A ^ m = corePart A ^ m := (pow_corePart_eq_pow_of_nilpotentPart_pow hNm hm).symm
  have hNm1 : nilpotentPart A ^ (m + 1) = 0 := by rw [pow_succ, hNm, Matrix.zero_mul]
  have hcore1 : A ^ (m + 1) = corePart A ^ (m + 1) :=
    (pow_corePart_eq_pow_of_nilpotentPart_pow hNm1 (Nat.le_succ_of_le hm)).symm
  have hd : IsDrazinInverseOf A (drazinInverse A) m := by
    refine isDrazinInverseOf_iff_pow_succ_mul.mpr
      ⟨commute_drazinInverse_self A, drazinInverse_mul_self_mul A, ?_⟩
    rw [hcore1, hcore, ← drazinInverse_corePart A]
    exact (isDrazinInverseOf_drazinInverse (corePart A)).pow_succ_mul_eq_pow
      ((drazinIndex_corePart_le_one A).trans hm)
  exact hd.drazinIndex_le

/-- When the index type `n` is empty, `Matrix n n K` is trivial, so
`drazinIndex (nilpotentPart A) = 0`. -/
theorem drazinIndex_nilpotentPart_eq_zero_of_isEmpty {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] [IsEmpty n] (A : Matrix n n K) :
    drazinIndex (nilpotentPart A) = 0 := by
  have hunit : IsUnit (nilpotentPart A) :=
    IsUnit.of_mul_eq_one 1 (Subsingleton.elim _ _)
  exact drazinIndex_eq_zero_iff_isUnit.mpr hunit

/-- Over any nonempty finite index type `n` and field `K`, the Drazin index of `nilpotentPart A`
equals `max (drazinIndex A) 1`. -/
theorem drazinIndex_nilpotentPart_eq {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n K) :
    drazinIndex (nilpotentPart A) = max (drazinIndex A) 1 := by
  have hle : drazinIndex (nilpotentPart A) ≤ max (drazinIndex A) 1 := by
    have hpow := nilpotentPart_pow_eq_zero_of_le (le_max_right (drazinIndex A) 1)
      (le_max_left (drazinIndex A) 1)
    exact (IsDrazinInverseOf.zero_of_pow_eq_zero hpow).drazinIndex_le
  have hm1 : 1 ≤ drazinIndex (nilpotentPart A) := by
    by_contra hlt
    have hm0 : drazinIndex (nilpotentPart A) = 0 := by omega
    have hunit : IsUnit (nilpotentPart A) := drazinIndex_eq_zero_iff_isUnit.mp hm0
    obtain ⟨k, hk⟩ := isNilpotent_nilpotentPart A
    have hunitk : IsUnit (nilpotentPart A ^ k) := hunit.pow k
    rw [hk] at hunitk
    rcases hunitk with ⟨u, hu⟩
    have h10 : (1 : Matrix n n K) = 0 := by
      calc (1 : Matrix n n K) = ↑u * ↑u⁻¹ := u.mul_inv.symm
        _ = 0 * ↑u⁻¹ := by rw [hu]
        _ = 0 := Matrix.zero_mul _
    exact one_ne_zero h10
  have hpowN : nilpotentPart A ^ drazinIndex (nilpotentPart A) = 0 := by
    have h := pow_drazinIndex_mul_drazinInverse_mul (nilpotentPart A)
    rwa [drazinInverse_of_isNilpotent (isNilpotent_nilpotentPart A), Matrix.mul_zero,
      Matrix.zero_mul, eq_comm] at h
  exact le_antisymm hle (max_le ((nilpotentPart_pow_eq_zero_iff A hm1).mp hpowN) hm1)

/-- When `1 ≤ drazinIndex A`, `drazinIndex (nilpotentPart A) = drazinIndex A` (without assuming
`[Nonempty n]`, since `1 ≤ drazinIndex A` already rules out empty `n`). -/
theorem drazinIndex_nilpotentPart_eq_of_one_le {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (h : 1 ≤ drazinIndex A) :
    drazinIndex (nilpotentPart A) = drazinIndex A := by
  have hne : Nonempty n := by
    by_contra hempty
    have : IsEmpty n := not_nonempty_iff.mp hempty
    have hunit : IsUnit A := IsUnit.of_mul_eq_one 1 (Subsingleton.elim _ _)
    have h0 : drazinIndex A = 0 := drazinIndex_eq_zero_iff_isUnit.mpr hunit
    omega
  rw [drazinIndex_nilpotentPart_eq, max_eq_left h]

end NilpotentDrazinIndex

/-! ### 3. Full-rank QDR factorization and triple-product pseudoinverse -/

section QDRAndPinv

/-- **Full-rank QDR factorization**: every matrix `A : Matrix (Fin m) (Fin n) 𝕜` over `ℝ` or `ℂ`
with `r = A.rank` factors as `A = Q * D * R` where `Q : Matrix (Fin m) (Fin r) 𝕜` has unitary
columns (`Qᴴ * Q = 1`), `D : Matrix (Fin r) (Fin r) 𝕜` is diagonal and invertible with strictly
positive real diagonal entries `0 < D j j`, and `R : Matrix (Fin r) (Fin n) 𝕜` has full row rank
`R.rank = r`. -/
theorem exists_qdr_factorization {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    let r := A.rank
    ∃ (Q : Matrix (Fin m) (Fin r) 𝕜) (D : Matrix (Fin r) (Fin r) 𝕜)
      (R : Matrix (Fin r) (Fin n) 𝕜),
      Q.IsUnitaryCols ∧ D.IsDiag ∧ IsUnit D ∧ (∀ j : Fin r, 0 < D j j) ∧
      R.rank = r ∧ A = Q * D * R := by
  intro r
  obtain ⟨L, R₀, hA_LR⟩ := Matrix.exists_eq_mul_fin_rank A
  have hr_card : A.rank = Fintype.card (Fin r) := (Fintype.card_fin r).symm
  have hL_rank : L.rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_left_factor_eq hr_card hA_LR
  have hrm : r ≤ m := by simpa only [Fintype.card_fin] using A.rank_le_card_height
  obtain ⟨Q, U, hQ, _, _, hL_QU, hU_pos⟩ := exists_thin_qr_factorization hrm L
  have hU_diag_pos : ∀ j : Fin r, 0 < U j j := hU_pos hL_rank
  let D : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun j ↦ U j j
  have hD_diag : D.IsDiag := isDiag_diagonal _
  have hD_pos : ∀ j : Fin r, 0 < D j j := fun j ↦ by simpa [D] using hU_diag_pos j
  have hD_unit : IsUnit D :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ isUnit_iff_ne_zero.mpr (hU_diag_pos j).ne')
  have hD_det : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD_unit
  let R : Matrix (Fin r) (Fin n) 𝕜 := (D⁻¹ * U) * R₀
  have hA_QDR : A = Q * D * R := by
    calc A = L * R₀ := hA_LR
      _ = (Q * U) * R₀ := by rw [hL_QU]
      _ = Q * (D * (D⁻¹ * U)) * R₀ := by
          rw [← Matrix.mul_assoc D, mul_nonsing_inv D hD_det, Matrix.one_mul]
      _ = Q * D * R := by simp only [R, Matrix.mul_assoc]
  have hR_rank : R.rank = r := by
    have hle1 : r ≤ R.rank := by
      calc r = A.rank := rfl
        _ = (Q * D * R).rank := by rw [hA_QDR]
        _ ≤ R.rank := rank_mul_le_right (Q * D) R
    have hle2 : R.rank ≤ r := by simpa only [Fintype.card_fin] using R.rank_le_card_height
    exact le_antisymm hle2 hle1
  exact ⟨Q, D, R, hQ, hD_diag, hD_unit, hD_pos, hR_rank, hA_QDR⟩

/-- **Triple-product pseudoinverse formula**: over any star-ordered field `R`, if `Aᴴ = Q * D * R₀`
with `Q.rank = Fintype.card k`, `IsUnit D`, and `R₀.rank = Fintype.card k`, then `R₀ * A * Q` is
invertible and `A.pinv = Q * (R₀ * A * Q)⁻¹ * R₀`. -/
theorem pinv_eq_of_qdr_conjTranspose {R m n k : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n R} {Q : Matrix n k R} {D : Matrix k k R} {R₀ : Matrix k m R}
    (hQ : Q.rank = Fintype.card k) (hD : IsUnit D) (hR₀ : R₀.rank = Fintype.card k)
    (hA : Aᴴ = Q * D * R₀) :
    IsUnit (R₀ * A * Q) ∧ A.pinv = Q * (R₀ * A * Q)⁻¹ * R₀ := by
  classical
  have hQ_inj : Function.Injective Q.mulVec := Q.rank_eq_card_iff_mulVec_injective.mp hQ
  have hR₀_inj : Function.Injective R₀.vecMul := R₀.rank_eq_card_iff_vecMul_injective.mp hR₀
  have hQQ : IsUnit (Qᴴ * Q) := (isUnit_conjTranspose_mul_self_iff_mulVec_injective Q).mpr hQ_inj
  have hRR : IsUnit (R₀ * R₀ᴴ) :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective R₀).mpr hR₀_inj
  have hD' : IsUnit Dᴴ := (isUnit_conjTranspose D).mpr hD
  have hA' : A = R₀ᴴ * Dᴴ * Qᴴ := by
    calc A = Aᴴᴴ := (conjTranspose_conjTranspose A).symm
      _ = (Q * D * R₀)ᴴ := by rw [hA]
      _ = R₀ᴴ * Dᴴ * Qᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hprod : R₀ * A * Q = (R₀ * R₀ᴴ) * Dᴴ * (Qᴴ * Q) := by
    rw [hA']; simp only [Matrix.mul_assoc]
  have hunit : IsUnit (R₀ * A * Q) := by
    rw [hprod]; exact (hRR.mul hD').mul hQQ
  have hQQ_det : IsUnit (Qᴴ * Q).det := (isUnit_iff_isUnit_det _).mp hQQ
  have hRR_det : IsUnit (R₀ * R₀ᴴ).det := (isUnit_iff_isUnit_det _).mp hRR
  have hD'_det : IsUnit Dᴴ.det := (isUnit_iff_isUnit_det _).mp hD'
  have hinv : (R₀ * A * Q)⁻¹ = (Qᴴ * Q)⁻¹ * Dᴴ⁻¹ * (R₀ * R₀ᴴ)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [hprod]
    calc ((R₀ * R₀ᴴ) * Dᴴ * (Qᴴ * Q)) * ((Qᴴ * Q)⁻¹ * Dᴴ⁻¹ * (R₀ * R₀ᴴ)⁻¹)
        = (R₀ * R₀ᴴ) * Dᴴ * ((Qᴴ * Q) * (Qᴴ * Q)⁻¹) * Dᴴ⁻¹ * (R₀ * R₀ᴴ)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (R₀ * R₀ᴴ) * (Dᴴ * Dᴴ⁻¹) * (R₀ * R₀ᴴ)⁻¹ := by
            rw [mul_nonsing_inv _ hQQ_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹ := by rw [mul_nonsing_inv _ hD'_det, Matrix.mul_one]
      _ = 1 := mul_nonsing_inv _ hRR_det
  have hAh_pinv : Aᴴ.pinv = R₀.pinv * D⁻¹ * Q.pinv := by
    rw [hA]; exact pinv_mul_mul_of_full_rank hQ_inj hD hR₀_inj
  have hQ_pinvH : Q.pinvᴴ = Q * (Qᴴ * Q)⁻¹ := by
    have hQQ_herm : (Qᴴ * Q)ᴴ = Qᴴ * Q := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [pinv_eq_of_mulVec_injective hQ_inj, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, hQQ_herm]
  have hR₀_pinvH : R₀.pinvᴴ = (R₀ * R₀ᴴ)⁻¹ * R₀ := by
    have hRR_herm : (R₀ * R₀ᴴ)ᴴ = R₀ * R₀ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [pinv_eq_of_vecMul_injective hR₀_inj, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, hRR_herm]
  refine ⟨hunit, ?_⟩
  calc A.pinv = Aᴴ.pinvᴴ := by rw [pinv_conjTranspose, conjTranspose_conjTranspose]
    _ = (R₀.pinv * D⁻¹ * Q.pinv)ᴴ := by rw [hAh_pinv]
    _ = Q.pinvᴴ * D⁻¹ᴴ * R₀.pinvᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Q.pinvᴴ * Dᴴ⁻¹ * R₀.pinvᴴ := by rw [conjTranspose_nonsing_inv]
    _ = Q * ((Qᴴ * Q)⁻¹ * Dᴴ⁻¹ * (R₀ * R₀ᴴ)⁻¹) * R₀ := by
          rw [hQ_pinvH, hR₀_pinvH]; simp only [Matrix.mul_assoc]
    _ = Q * (R₀ * A * Q)⁻¹ * R₀ := by rw [← hinv]

/-- Specialization of `Matrix.pinv_eq_of_qdr_conjTranspose` to a full-rank two-factor
decomposition `Aᴴ = L * R₀` (`D = 1`). -/
theorem pinv_eq_of_full_rank_conjTranspose {R m n k : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n R} {L : Matrix n k R} {R₀ : Matrix k m R}
    (hL : L.rank = Fintype.card k) (hR₀ : R₀.rank = Fintype.card k) (hA : Aᴴ = L * R₀) :
    IsUnit (R₀ * A * L) ∧ A.pinv = L * (R₀ * A * L)⁻¹ * R₀ :=
  pinv_eq_of_qdr_conjTranspose hL isUnit_one hR₀ (by simpa only [Matrix.mul_one] using hA)

end QDRAndPinv

/-! ### 4. Full-rank and QDR Drazin inverse representations -/

section FullRankDrazin

private lemma mul_left_cancel_of_rank_eq_card {K m r o : Type*} [Field K] [Finite m] [Fintype r]
    {L : Matrix m r K} (hL : L.rank = Fintype.card r) {B C : Matrix r o K}
    (h : L * B = L * C) : B = C := by
  have := Fintype.ofFinite m
  have hinj : Function.Injective L.mulVec := L.rank_eq_card_iff_mulVec_injective.mp hL
  classical
  ext i j
  have hcol : L *ᵥ (fun k ↦ B k j) = L *ᵥ (fun k ↦ C k j) := by
    ext a
    have ha := congrFun (congrFun h a) j
    simpa only [Matrix.mul_apply, mulVec, dotProduct] using ha
  exact congrFun (hinj hcol) i

/-- **Core invertibility in full-rank power factorization**: if `drazinIndex A ≤ p` and
`A ^ p = L * R₀` with `L.rank = Fintype.card r` and `R₀.rank = Fintype.card r`, then `R₀ * A * L`
is invertible. -/
theorem isUnit_mul_mul_of_full_rank_pow {K m r : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {A : Matrix m m K} {p : ℕ} (hp : drazinIndex A ≤ p)
    {L : Matrix m r K} {R₀ : Matrix r m K} (hL : L.rank = Fintype.card r)
    (hR₀ : R₀.rank = Fintype.card r) (hAp : A ^ p = L * R₀) :
    IsUnit (R₀ * A * L) := by
  have hr_Ap : (A ^ p).rank = Fintype.card r := by
    rw [hAp, rank_mul_eq_right_of_rank_eq_card L R₀ hL, hR₀]
  have hp2 : drazinIndex A ≤ 2 * p + 1 := hp.trans (by omega)
  have hr_2p1 : (A ^ (2 * p + 1)).rank = Fintype.card r := by
    rw [rank_pow_eq_of_drazinIndex_le hp2, ← rank_pow_eq_of_drazinIndex_le hp, hr_Ap]
  have hpow : A ^ (2 * p + 1) = L * (R₀ * A * L) * R₀ := by
    calc A ^ (2 * p + 1) = A ^ (p + 1 + p) := by rw [show 2 * p + 1 = p + 1 + p by omega]
      _ = A ^ p * A * A ^ p := by rw [pow_add, pow_succ]
      _ = (L * R₀) * A * (L * R₀) := by rw [hAp]
      _ = L * (R₀ * A * L) * R₀ := by simp only [Matrix.mul_assoc]
  have hr_RAL : (R₀ * A * L).rank = Fintype.card r := by
    refine le_antisymm (R₀ * A * L).rank_le_card_width ?_
    calc Fintype.card r = (A ^ (2 * p + 1)).rank := hr_2p1.symm
      _ = (L * (R₀ * A * L) * R₀).rank := by rw [hpow]
      _ ≤ (L * (R₀ * A * L)).rank := rank_mul_le_left _ R₀
      _ ≤ (R₀ * A * L).rank := rank_mul_le_right L _
  exact mulVec_injective_iff_isUnit.mp ((R₀ * A * L).rank_eq_card_iff_mulVec_injective.mp hr_RAL)

/-- **Full-rank Drazin inverse representation**: if `drazinIndex A ≤ p` and `A ^ p = L * R₀` with
`L.rank = Fintype.card r` and `R₀.rank = Fintype.card r`, then
`drazinInverse A = L * (R₀ * A * L)⁻¹ * R₀`. -/
theorem drazinInverse_eq_of_full_rank_pow {K m r : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {A : Matrix m m K} {p : ℕ} (hp : drazinIndex A ≤ p)
    {L : Matrix m r K} {R₀ : Matrix r m K} (hL : L.rank = Fintype.card r)
    (hR₀ : R₀.rank = Fintype.card r) (hAp : A ^ p = L * R₀) :
    drazinInverse A = L * (R₀ * A * L)⁻¹ * R₀ := by
  set X : Matrix m m K := drazinInverse A
  have hunit : IsUnit (R₀ * A * L) := isUnit_mul_mul_of_full_rank_pow hp hL hR₀ hAp
  have hdet : IsUnit (R₀ * A * L).det := (isUnit_iff_isUnit_det _).mp hunit
  have hAp1X : A ^ (p + 1) * X = A ^ p :=
    (isDrazinInverseOf_drazinInverse A).pow_succ_mul_eq_pow hp
  have hL_eq : L * (R₀ * A * X) = L * R₀ := by
    calc L * (R₀ * A * X) = (L * R₀) * A * X := by simp only [Matrix.mul_assoc]
      _ = A ^ (p + 1) * X := by rw [← hAp, ← pow_succ]
      _ = A ^ p := hAp1X
      _ = L * R₀ := hAp
  have hRAX : R₀ * A * X = R₀ := mul_left_cancel_of_rank_eq_card hL hL_eq
  have hX_pow : X = A ^ p * X ^ (p + 1) :=
    eq_pow_mul_pow_succ_of_commute_of_mul_self (commute_drazinInverse_self A)
      (drazinInverse_mul_self_mul A) p
  have hX_fac : X = L * (R₀ * X ^ (p + 1)) := by
    conv_lhs => rw [hX_pow]
    rw [hAp, Matrix.mul_assoc]
  have hRAL_eq : (R₀ * A * L) * (R₀ * X ^ (p + 1)) = R₀ := by
    calc (R₀ * A * L) * (R₀ * X ^ (p + 1))
        = R₀ * A * (L * (R₀ * X ^ (p + 1))) := by simp only [Matrix.mul_assoc]
      _ = R₀ * A * X := by rw [← hX_fac]
      _ = R₀ := hRAX
  have hRX_eq : R₀ * X ^ (p + 1) = (R₀ * A * L)⁻¹ * R₀ := by
    calc R₀ * X ^ (p + 1)
        = ((R₀ * A * L)⁻¹ * (R₀ * A * L)) * (R₀ * X ^ (p + 1)) := by
            rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (R₀ * A * L)⁻¹ * R₀ := by rw [Matrix.mul_assoc, hRAL_eq]
  calc X = L * (R₀ * X ^ (p + 1)) := hX_fac
    _ = L * ((R₀ * A * L)⁻¹ * R₀) := by rw [hRX_eq]
    _ = L * (R₀ * A * L)⁻¹ * R₀ := (Matrix.mul_assoc _ _ _).symm

/-- **QDR Drazin inverse representation**: if `drazinIndex A ≤ p` and `A ^ p = Q * D * R₀` with
`Q.rank = Fintype.card r`, `IsUnit D`, and `R₀.rank = Fintype.card r`, then `R₀ * A * Q * D`,
`D * R₀ * A * Q`, and `R₀ * A * Q` are all invertible, and
`drazinInverse A = Q * (R₀ * A * Q)⁻¹ * R₀`. -/
theorem drazinInverse_eq_of_qdr_pow {K m r : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {A : Matrix m m K} {p : ℕ} (hp : drazinIndex A ≤ p)
    {Q : Matrix m r K} {D : Matrix r r K} {R₀ : Matrix r m K}
    (hQ : Q.rank = Fintype.card r) (hD : IsUnit D) (hR₀ : R₀.rank = Fintype.card r)
    (hAp : A ^ p = Q * D * R₀) :
    IsUnit (R₀ * A * Q * D) ∧ IsUnit (D * R₀ * A * Q) ∧ IsUnit (R₀ * A * Q) ∧
      drazinInverse A = Q * (R₀ * A * Q)⁻¹ * R₀ := by
  have hD_rank : D.rank = Fintype.card r :=
    D.rank_eq_card_iff_mulVec_injective.mpr (mulVec_injective_iff_isUnit.mpr hD)
  have hDR₀_rank : (D * R₀).rank = Fintype.card r := by
    rw [rank_mul_eq_right_of_rank_eq_card D R₀ hD_rank, hR₀]
  have hAp' : A ^ p = Q * (D * R₀) := by rw [hAp, Matrix.mul_assoc]
  have hDRAQ_unit : IsUnit (D * R₀ * A * Q) := by
    simpa only [Matrix.mul_assoc] using isUnit_mul_mul_of_full_rank_pow hp hQ hDR₀_rank hAp'
  have hD_det : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD
  have hDinv_unit : IsUnit D⁻¹ := IsUnit.of_mul_eq_one D (nonsing_inv_mul D hD_det)
  have hRAQ_unit : IsUnit (R₀ * A * Q) := by
    have hprod : D⁻¹ * (D * R₀ * A * Q) = R₀ * A * Q := by
      calc D⁻¹ * (D * R₀ * A * Q)
          = (D⁻¹ * D) * (R₀ * A * Q) := by simp only [Matrix.mul_assoc]
        _ = R₀ * A * Q := by rw [nonsing_inv_mul D hD_det, Matrix.one_mul]
    rw [← hprod]
    exact hDinv_unit.mul hDRAQ_unit
  have hRAQD_unit : IsUnit (R₀ * A * Q * D) := hRAQ_unit.mul hD
  have hfull : drazinInverse A = Q * (D * R₀ * A * Q)⁻¹ * (D * R₀) := by
    simpa only [Matrix.mul_assoc] using drazinInverse_eq_of_full_rank_pow hp hQ hDR₀_rank hAp'
  have hinv_rev : (D * R₀ * A * Q)⁻¹ = (R₀ * A * Q)⁻¹ * D⁻¹ := by
    rw [show D * R₀ * A * Q = D * (R₀ * A * Q) by simp only [Matrix.mul_assoc], Matrix.mul_inv_rev]
  refine ⟨hRAQD_unit, hDRAQ_unit, hRAQ_unit, ?_⟩
  calc drazinInverse A = Q * ((R₀ * A * Q)⁻¹ * D⁻¹) * (D * R₀) := by rw [hfull, hinv_rev]
    _ = Q * (R₀ * A * Q)⁻¹ * (D⁻¹ * D) * R₀ := by simp only [Matrix.mul_assoc]
    _ = Q * (R₀ * A * Q)⁻¹ * R₀ := by rw [nonsing_inv_mul D hD_det, Matrix.mul_one]

/-- Over `ℝ` or `ℂ`, combining `PaperLib.Matrix.exists_qdr_factorization` on `A ^ p`
(`drazinIndex A ≤ p`) with `PaperLib.Matrix.drazinInverse_eq_of_qdr_pow` produces an explicit QDR
representation of `drazinInverse A`. -/
theorem exists_qdr_drazinInverse_of_pow {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) 𝕜) {p : ℕ} (hp : drazinIndex A ≤ p) :
    let r := (A ^ p).rank
    ∃ (Q : Matrix (Fin m) (Fin r) 𝕜) (D : Matrix (Fin r) (Fin r) 𝕜)
      (R₀ : Matrix (Fin r) (Fin m) 𝕜),
      Q.IsUnitaryCols ∧ D.IsDiag ∧ IsUnit D ∧ (∀ j : Fin r, 0 < D j j) ∧
      R₀.rank = r ∧ A ^ p = Q * D * R₀ ∧ IsUnit (R₀ * A * Q) ∧
      drazinInverse A = Q * (R₀ * A * Q)⁻¹ * R₀ := by
  intro r
  obtain ⟨Q, D, R₀, hQ, hDdiag, hDu, hDpos, hR₀, hAp⟩ := exists_qdr_factorization (A ^ p)
  have hQ_rank : Q.rank = Fintype.card (Fin r) := hQ.rank_eq_card
  have hR₀_card : R₀.rank = Fintype.card (Fin r) := hR₀.trans (Fintype.card_fin r).symm
  obtain ⟨_, _, hRAQ, hdraz⟩ := drazinInverse_eq_of_qdr_pow hp hQ_rank hDu hR₀_card hAp
  exact ⟨Q, D, R₀, hQ, hDdiag, hDu, hDpos, hR₀, hAp, hRAQ, hdraz⟩

end FullRankDrazin

/-! ### 5. Concrete `Fin 3` and `Fin 2` witnesses -/

section Witnesses

private lemma rank_fin_one_row_eq_one {K : Type*} [Field K] {n : ℕ}
    (R₀ : Matrix (Fin 1) (Fin n) K) (j : Fin n) (hj : R₀ 0 j ≠ 0) :
    R₀.rank = Fintype.card (Fin 1) := by
  refine R₀.rank_eq_card_iff_vecMul_injective.mpr ?_
  intro u v huv
  have huv' : u ᵥ* R₀ = v ᵥ* R₀ := huv
  have hsub : (u - v) ᵥ* R₀ = 0 := by rw [sub_vecMul, huv', sub_self]
  have h0j : (u - v) 0 * R₀ 0 j = 0 := by
    have h := congrFun hsub j
    simpa [vecMul, dotProduct] using h
  have huv0 : u 0 - v 0 = 0 := (mul_eq_zero.mp h0j).resolve_right hj
  ext i; fin_cases i; exact sub_eq_zero.mp huv0

private lemma finOne_isUnit_of_ne_zero {K : Type*} [Field K] (M : Matrix (Fin 1) (Fin 1) K)
    (hM : M 0 0 ≠ 0) : IsUnit M :=
  (isUnit_iff_isUnit_det M).mpr (by simpa [det_fin_one] using isUnit_iff_ne_zero.mpr hM)

/-- The nilpotent part of `PaperLib.Matrix.finThreeCoreEPBenchmark` has Drazin index `2`. -/
theorem drazinIndex_nilpotentPart_finThreeCoreEPBenchmark :
    drazinIndex (nilpotentPart finThreeCoreEPBenchmark) = 2 := by
  rw [drazinIndex_nilpotentPart_eq, drazinIndex_finThreeCoreEPBenchmark]
  norm_num

/-- Explicit core–nilpotent block-similarity witness on `PaperLib.Matrix.finThreeCoreEPBenchmark`
(`diag(1) ⊕ J_2(0)` over `ℚ`), exhibiting `C = 1`, `N = J_2(0)` (`N ≠ 0`, `N ^ 2 = 0`), and
simultaneous block recovery for `A`, `corePart A`, `nilpotentPart A`, and `drazinInverse A`. -/
theorem core_nilpotent_block_similarity_finThreeCoreEPBenchmark :
    let A := finThreeCoreEPBenchmark
    let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
    let P : Matrix (Fin 3) (Fin 3) ℚ := 1
    let C : Matrix (Fin 1) (Fin 1) ℚ := 1
    let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
    IsUnit P ∧ IsUnit C ∧ IsNilpotent N ∧ N ≠ 0 ∧ N ^ 2 = 0 ∧
      A = P * (fromBlocks C 0 0 N).reindex e e * P⁻¹ ∧
      corePart A = P * (fromBlocks C 0 0 0).reindex e e * P⁻¹ ∧
      nilpotentPart A = P * (fromBlocks 0 0 0 N).reindex e e * P⁻¹ ∧
      drazinInverse A = P * (fromBlocks C⁻¹ 0 0 0).reindex e e * P⁻¹ := by
  intro A e P C N
  have hN2 : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hN_ne : N ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [N] at h01
  have he0 : e.symm 0 = Sum.inl 0 := by decide
  have he1 : e.symm 1 = Sum.inr 0 := by decide
  have he2 : e.symm 2 = Sum.inr 1 := by decide
  refine ⟨isUnit_one, isUnit_one, ⟨2, hN2⟩, hN_ne, hN2, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, C, N, finThreeCoreEPBenchmark_def, reindex_apply, he0, he1, he2]
  · rw [corePart_finThreeCoreEPBenchmark]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, C, reindex_apply, he0, he1, he2]
  · rw [nilpotentPart_finThreeCoreEPBenchmark]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, N, reindex_apply, he0, he1, he2]
  · rw [drazinInverse_finThreeCoreEPBenchmark]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, C, reindex_apply, he0, he1, he2]

/-- QDR Drazin inverse verification on `PaperLib.Matrix.finThreeCoreEPBenchmark` at `p = 2` with
nontrivial diagonal scale `D = diag(2)` (`D ≠ 1`). -/
theorem qdr_drazinInverse_finThreeCoreEPBenchmark :
    let A := finThreeCoreEPBenchmark
    let Q : Matrix (Fin 3) (Fin 1) ℚ := Matrix.of ![![1], ![0], ![0]]
    let D : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of ![![2]]
    let R₀ : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![1 / 2, 0, 0]]
    Q.IsUnitaryCols ∧ D.IsDiag ∧ IsUnit D ∧ 0 < D 0 0 ∧ R₀.rank = 1 ∧
      A ^ 2 = Q * D * R₀ ∧ IsUnit (R₀ * A * Q) ∧
      drazinInverse A = Q * (R₀ * A * Q)⁻¹ * R₀ := by
  intro A Q D R₀
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hDdiag : D.IsDiag := fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij
  have hDunit : IsUnit D := finOne_isUnit_of_ne_zero D (by simp [D])
  have hR₀ : R₀.rank = 1 :=
    (rank_fin_one_row_eq_one R₀ 0 (by simp [R₀])).trans (Fintype.card_fin 1)
  have hA2 : A ^ 2 = Q * D * R₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, D, R₀, finThreeCoreEPBenchmark_def, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ_rank : Q.rank = Fintype.card (Fin 1) := hQ.rank_eq_card
  have hp : drazinIndex A ≤ 2 := drazinIndex_finThreeCoreEPBenchmark.le
  obtain ⟨_, _, hRAQ, hdraz⟩ :=
    drazinInverse_eq_of_qdr_pow hp hQ_rank hDunit (hR₀.trans (Fintype.card_fin 1).symm) hA2
  exact ⟨hQ, hDdiag, hDunit, by simp [D], hR₀, hA2, hRAQ, hdraz⟩

/-- Concrete `Fin 2` non-EP index-`1` witness `A = ![![3, 4], ![0, 0]]` over `ℝ` instantiating
non-identity block similarity (`P ≠ 1`), QDR Moore–Penrose inversion
(`pinv_eq_of_qdr_conjTranspose`), QDR Drazin inversion (`drazinInverse_eq_of_qdr_pow`), and
`A.pinv ≠ drazinInverse A`. -/
theorem finTwoNonEPWitness_coreNilpotent_and_qdr :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 4], ![0, 0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -4], ![0, 3]]
    let Qp : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![5]]
    let Rp : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let Qd : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Rd : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3 / 5, 4 / 5]]
    P ≠ 1 ∧ IsUnit P ∧
      A = P * (fromBlocks (Matrix.of ![![(3 : ℝ)]]) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).reindex
        finSumFinEquiv finSumFinEquiv * P⁻¹ ∧
      drazinIndex A = 1 ∧
      Qp.IsUnitaryCols ∧ Aᴴ = Qp * D * Rp ∧
      A.pinv = Qp * (Rp * A * Qp)⁻¹ * Rp ∧
      A.pinv = Matrix.of ![![3 / 25, 0], ![4 / 25, 0]] ∧
      Qd.IsUnitaryCols ∧ A = Qd * D * Rd ∧
      drazinInverse A = Qd * (Rd * A * Qd)⁻¹ * Rd ∧
      drazinInverse A = Matrix.of ![![1 / 3, 4 / 9], ![0, 0]] ∧
      A.pinv ≠ drazinInverse A := by
  intro A P Qp D Rp Qd Rd
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 4 / 3], ![0, 1 / 3]]
  have hPPinv : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hPunit : IsUnit P := IsUnit.of_mul_eq_one Pinv hPPinv
  have hPinv_eq : P⁻¹ = Pinv := inv_eq_right_inv hPPinv
  have hP_ne : P ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [P] at h01
  have he0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := by decide
  have he1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := by decide
  have hblk : (fromBlocks (Matrix.of ![![(3 : ℝ)]]) 0 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ)).reindex finSumFinEquiv finSumFinEquiv =
      Matrix.of ![![(3 : ℝ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [reindex_apply, he0, he1]
  have hsim : A = P * (fromBlocks (Matrix.of ![![(3 : ℝ)]]) 0 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ)).reindex finSumFinEquiv finSumFinEquiv * P⁻¹ := by
    rw [hPinv_eq, hblk]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  let Xd : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 3, 4 / 9], ![0, 0]]
  have hXd_drazin : IsDrazinInverseOf A Xd 1 := by
    rw [isDrazinInverseOf_one_iff_mul_and_comm]
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, Xd, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hdraz_eq : drazinInverse A = Xd := hXd_drazin.eq_drazinInverse.symm
  have hnot_unit : ¬ IsUnit A := fun h ↦ by
    have hdet : A.det = 0 := by simp [A, det_fin_two]
    exact ((isUnit_iff_isUnit_det A).mp h).ne_zero hdet
  have hidx : drazinIndex A = 1 := by
    have hpos : 1 ≤ drazinIndex A :=
      (isDrazinInvertible A).one_le_drazinIndex_iff_not_isUnit.mpr hnot_unit
    exact le_antisymm hXd_drazin.drazinIndex_le hpos
  have hQp : Qp.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Qp, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hDunit : IsUnit D := finOne_isUnit_of_ne_zero D (by simp [D])
  have hRp_rank : Rp.rank = Fintype.card (Fin 1) :=
    rank_fin_one_row_eq_one Rp 0 (by simp [Rp])
  have hAH : Aᴴ = Qp * D * Rp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Qp, D, Rp, Matrix.mul_apply]
  have hpinv_qdr := (pinv_eq_of_qdr_conjTranspose hQp.rank_eq_card hDunit hRp_rank hAH).2
  have hRpAQp : Rp * A * Qp = Matrix.of ![![5]] := by
    ext i j; fin_cases i; fin_cases j
    simp [Rp, A, Qp, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hRpAQp_inv : (Rp * A * Qp)⁻¹ = Matrix.of ![![1 / 5]] := by
    rw [hRpAQp]
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hpinv_val : A.pinv = Matrix.of ![![3 / 25, 0], ![4 / 25, 0]] := by
    rw [hpinv_qdr, hRpAQp_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qp, Rp, Matrix.mul_apply]
    all_goals norm_num
  have hQd : Qd.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i; fin_cases j
    simp [Qd, Matrix.mul_apply, Fin.sum_univ_two]
  have hRd_rank : Rd.rank = Fintype.card (Fin 1) :=
    rank_fin_one_row_eq_one Rd 0 (by simp [Rd])
  have hAQd : A ^ 1 = Qd * D * Rd := by
    rw [pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Qd, D, Rd, Matrix.mul_apply] <;> norm_num
  have hdraz_qdr :=
    (drazinInverse_eq_of_qdr_pow hidx.le hQd.rank_eq_card hDunit hRd_rank hAQd).2.2.2
  have hne : A.pinv ≠ drazinInverse A := fun h ↦ by
    rw [hpinv_val, hdraz_eq] at h
    have h00 := congrFun (congrFun h 0) 0
    simp [Xd] at h00; norm_num at h00
  refine ⟨hP_ne, hPunit, hsim, hidx, hQp, hAH, hpinv_qdr, hpinv_val, hQd, by simpa using hAQd,
    hdraz_qdr, hdraz_eq, hne⟩

end Witnesses

end PaperLib.Matrix
