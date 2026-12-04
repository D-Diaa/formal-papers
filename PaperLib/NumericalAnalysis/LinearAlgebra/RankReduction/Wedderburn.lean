module

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cline–Funderlic Rank Reduction and Wedderburn Rank-One Deflation

This module develops the exact rank-reduction theory of Cline–Funderlic and Chu–Funderlic–Golub
together with Wedderburn's rank-one deflation sequence over an arbitrary field with involution
`[Field K] [StarRing K]`:

1. **Cline–Funderlic / Chu–Funderlic–Golub rank-reduction theorem**:
   - `Matrix.range_inf_eq_bot_and_le_of_rank_sub`: additive rank splitting
     `(A - B).rank = A.rank - B.rank` implies disjointness of `range (A - B).mulVecLin` and
     `range B.mulVecLin` together with column- and row-space inclusions `range B ≤ range A` and
     `range Bᴴ ≤ range Aᴴ`.
   - `Matrix.rank_sub_mul_inv_mul_eq`: for any two-sided sketch `Ωc`, `Ωr` such that
     `G⁻¹ = Ωrᴴ * A * Ωc` with `IsUnit G`, putting `F := A * Ωc` and `H := Aᴴ * Ωr`, the
     rank-`k` update `F * G * Hᴴ` achieves exact rank reduction
     `(A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank`.
   - `Matrix.rank_sub_eq_sub_rank_iff_of_rank_eq`: when `(F * G * Hᴴ).rank = Fintype.card k`,
     exact rank reduction `(A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank` holds if and
     only if `F = A * Ωc`, `H = Aᴴ * Ωr`, `IsUnit G`, and `G⁻¹ = Ωrᴴ * A * Ωc` for some sketch
     matrices `Ωc` and `Ωr`.
2. **Wedderburn rank-one reduction sequence (`Matrix.wedderburnStep`, `Matrix.wedderburnMat`)**:
   one-step deflation `A - (star v ⬝ᵥ (A *ᵥ u))⁻¹ • vecMulVec (A *ᵥ u) (star v ᵥ* A)`, kernel
   and cokernel annihilation, rank drop by `1`, finite termination at `k = A.rank`, outer-product
   decomposition, factored form `A = F * G * Hᴴ`, induced exact sketch factorization
   `A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A`, and unconditional existence of valid Wedderburn
   pivot sequences `Matrix.exists_wedderburn_seq`.
3. **Concrete witnesses and sharpness counterexample**:
   positive `2 × 2` non-diagonal rank-`2` Wedderburn reductions over `ℚ` and `ℝ`, and a `2 × 2`
   counterexample showing that the `→` direction of `Matrix.rank_sub_eq_sub_rank_iff_of_rank_eq`
   fails when `(F * G * Hᴴ).rank < Fintype.card k`, even with `A = 1`, `G = 1` invertible, and
   `F, H ≠ 0`.

## Main declarations

- `Matrix.rank_sub_eq_iff_rank_eq_add`, `Matrix.range_inf_eq_bot_and_le_of_rank_sub`,
  `Matrix.rank_sub_mul_inv_mul_eq`, `Matrix.rank_sub_eq_sub_rank_iff_of_rank_eq`.
- `Matrix.wedderburnStep`, `Matrix.wedderburnStep_def`, `Matrix.wedderburnStep_apply`,
  `Matrix.wedderburnStep_zero`, `Matrix.wedderburnStep_mulVec`, `Matrix.vecMul_wedderburnStep`,
  `Matrix.rank_wedderburnStep_eq`.
- `Matrix.wedderburnMat`, `Matrix.wedderburnMat_def`, `Matrix.wedderburnMat_zero`,
  `Matrix.wedderburnMat_succ`, `Matrix.wedderburnMat_rank_eq`,
  `Matrix.wedderburnMat_eq_zero_of_rank_eq`, `Matrix.eq_sum_wedderburn_outerProduct`,
  `Matrix.eq_mul_diagonal_inv_mul_of_wedderburn`, `Matrix.exists_sketch_eq_of_wedderburn`,
  `Matrix.exists_wedderburn_seq`.
- `Matrix.wedderburn_fin_two_witness_rat`, `Matrix.wedderburn_fin_two_witness_real`,
  `Matrix.exists_rank_sub_eq_and_not_sketch_fin_two`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Cline–Funderlic and Chu–Funderlic–Golub rank-reduction theorem -/

section RankReduction

private lemma rank_eq_zero_iff_eq_zero {K m n : Type*} [Field K] [Fintype n]
    (M : Matrix m n K) : M.rank = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact Matrix.rank_zero⟩
  have hrange : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  classical
  have hj : M *ᵥ Pi.single j (1 : K) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hrange, Submodule.mem_bot] at hj
  have hij := congrFun hj i
  simpa [mulVec_single_one] using hij

private lemma isUnit_and_inv_eq_of_mul_eq_one {K k : Type*} [Field K] [Fintype k]
    [DecidableEq k] {G M : Matrix k k K} (h : G * M = 1) :
    IsUnit G ∧ G⁻¹ = M := by
  have hMG : M * G = 1 := mul_eq_one_comm.mp h
  have hG : IsUnit G := ⟨⟨G, M, h, hMG⟩, rfl⟩
  exact ⟨hG, inv_eq_left_inv hMG⟩

private lemma rank_eq_add_of_range_inf_eq_bot_and_le {K m n : Type*} [Field K] [Fintype n]
    {A B : Matrix m n K}
    (hinf : LinearMap.range (A - B).mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥)
    (hle : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    A.rank = (A - B).rank + B.rank := by
  have hsub_le : LinearMap.range (A - B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, sub_mulVec]
    exact sub_mem ⟨x, rfl⟩ (hle ⟨x, rfl⟩)
  have hrange_eq :
      LinearMap.range (A - B).mulVecLin ⊔ LinearMap.range B.mulVecLin =
        LinearMap.range A.mulVecLin := by
    refine le_antisymm (sup_le hsub_le hle) ?_
    rintro _ ⟨x, rfl⟩
    have hadd : A.mulVecLin x = (A - B).mulVecLin x + B.mulVecLin x := by
      rw [mulVecLin_apply, mulVecLin_apply, mulVecLin_apply, sub_mulVec, sub_add_cancel]
    rw [hadd]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (A - B).mulVecLin) (LinearMap.range B.mulVecLin)
  rw [hrange_eq, hinf, finrank_bot, add_zero] at hdim
  exact hdim

private lemma range_inf_eq_bot_and_le_of_rank_eq_add {K m n : Type*} [Field K] [Fintype n]
    {A B : Matrix m n K} (h : A.rank = (A - B).rank + B.rank) :
    LinearMap.range (A - B).mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  let U : Submodule K (m → K) := LinearMap.range (A - B).mulVecLin
  let V : Submodule K (m → K) := LinearMap.range B.mulVecLin
  let W : Submodule K (m → K) := LinearMap.range A.mulVecLin
  have hW_le : W ≤ U ⊔ V := by
    have hsum : A.mulVecLin = (A - B).mulVecLin + B.mulVecLin := by
      ext x i
      simp
    change LinearMap.range A.mulVecLin ≤ U ⊔ V
    rw [hsum]
    exact LinearMap.range_add_le _ _
  have hdim_le : Module.finrank K W ≤ Module.finrank K ↥(U ⊔ V) := Submodule.finrank_mono hW_le
  have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hrank_sum : Module.finrank K U + Module.finrank K V = Module.finrank K W := h.symm
  have hinf_zero : Module.finrank K ↥(U ⊓ V) = 0 := by omega
  have hinf_bot : U ⊓ V = ⊥ := Submodule.finrank_eq_zero.mp hinf_zero
  have hfin_eq : Module.finrank K W = Module.finrank K ↥(U ⊔ V) := by omega
  have hW_eq : W = U ⊔ V := Submodule.eq_of_le_of_finrank_eq hW_le hfin_eq
  refine ⟨hinf_bot, ?_⟩
  change V ≤ W
  rw [hW_eq]
  exact le_sup_right

/-- Over an arbitrary field `K`, `(A - B).rank = A.rank - B.rank` (with truncated `ℕ` subtraction)
is equivalent to the exact additive rank splitting `A.rank = (A - B).rank + B.rank`. In
particular, `(A - B).rank = A.rank - B.rank` automatically entails `B.rank ≤ A.rank`. -/
theorem rank_sub_eq_iff_rank_eq_add {K m n : Type*} [Field K] [Fintype n] (A B : Matrix m n K) :
    (A - B).rank = A.rank - B.rank ↔ A.rank = (A - B).rank + B.rank := by
  refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
  by_cases hle : B.rank ≤ A.rank
  · omega
  · have hlt : A.rank < B.rank := Nat.lt_of_not_le hle
    have hzero : (A - B).rank = 0 := by omega
    have hAB : A = B := sub_eq_zero.mp ((rank_eq_zero_iff_eq_zero (A - B)).mp hzero)
    subst hAB
    exact False.elim (lt_irrefl _ hlt)

section FieldStar

variable {K m n k : Type*} [Field K] [StarRing K] [Fintype m] [Fintype n]

/-- **Cline–Funderlic range-disjointness and subspace-inclusion theorem.** Over an arbitrary field
with involution `[Field K] [StarRing K]`, exact rank reduction `(A - B).rank = A.rank - B.rank`
implies that `range (A - B).mulVecLin` and `range B.mulVecLin` meet trivially, and both the column
space and the conjugate-transpose (row) space of `B` are contained in those of `A`. -/
theorem range_inf_eq_bot_and_le_of_rank_sub {A B : Matrix m n K}
    (h : (A - B).rank = A.rank - B.rank) :
    LinearMap.range (A - B).mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ ∧
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ∧
      LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin := by
  have hadd : A.rank = (A - B).rank + B.rank := (rank_sub_eq_iff_rank_eq_add A B).mp h
  obtain ⟨hinf, hcol⟩ := range_inf_eq_bot_and_le_of_rank_eq_add hadd
  have hadd_conj : Aᴴ.rank = (Aᴴ - Bᴴ).rank + Bᴴ.rank := by
    rw [← conjTranspose_sub, rank_conjTranspose_of_field, rank_conjTranspose_of_field,
      rank_conjTranspose_of_field, hadd]
  obtain ⟨_, hrow⟩ := range_inf_eq_bot_and_le_of_rank_eq_add hadd_conj
  exact ⟨hinf, hcol, hrow⟩

variable [Fintype k] [DecidableEq k]

/-- **Sufficiency direction of the Chu–Funderlic–Golub rank-reduction theorem.** Given a rank-`k`
two-sided sketch `G⁻¹ = Ωrᴴ * A * Ωc` with `IsUnit G`, putting `F := A * Ωc` and `H := Aᴴ * Ωr`,
the matrix `F * G * Hᴴ` has full rank `Fintype.card k` and achieves exact rank reduction
`(A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank`. -/
theorem rank_sub_mul_inv_mul_eq {A : Matrix m n K} {Ωc : Matrix n k K} {Ωr : Matrix m k K}
    {G : Matrix k k K} (hG : IsUnit G) (hGinv : G⁻¹ = Ωrᴴ * A * Ωc) :
    let F := A * Ωc
    let H := Aᴴ * Ωr
    (F * G * Hᴴ).rank = Fintype.card k ∧
      (A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank ∧
      (A - F * G * Hᴴ).rank + Fintype.card k = A.rank := by
  intro F H
  have hdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG
  have hGGinv : G * (Ωrᴴ * A * Ωc) = 1 := by rw [← hGinv, mul_nonsing_inv G hdet]
  have hGinvG : (Ωrᴴ * A * Ωc) * G = 1 := by rw [← hGinv, nonsing_inv_mul G hdet]
  have hH : Hᴴ = Ωrᴴ * A := by simp only [H, conjTranspose_mul, conjTranspose_conjTranspose]
  let B : Matrix m n K := F * G * Hᴴ
  have hΩrB : Ωrᴴ * B = Ωrᴴ * A := by
    calc Ωrᴴ * B = Ωrᴴ * (A * Ωc * G * (Ωrᴴ * A)) := by simp only [B, F, hH]
      _ = ((Ωrᴴ * A * Ωc) * G) * (Ωrᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix k k K) * (Ωrᴴ * A) := by rw [hGinvG]
      _ = Ωrᴴ * A := Matrix.one_mul (Ωrᴴ * A)
  have hΩr_sub : Ωrᴴ * (A - B) = 0 := by rw [Matrix.mul_sub, hΩrB, sub_self]
  have hB_rank : B.rank = Fintype.card k := by
    refine le_antisymm ((rank_mul_le_left _ _).trans
      ((rank_mul_le_left _ _).trans F.rank_le_card_width)) ?_
    have hprod : (G * Ωrᴴ) * B * Ωc = 1 := by
      calc (G * Ωrᴴ) * B * Ωc = G * (Ωrᴴ * B) * Ωc := by simp only [Matrix.mul_assoc]
        _ = G * (Ωrᴴ * A * Ωc) := by rw [hΩrB, Matrix.mul_assoc]
        _ = 1 := hGGinv
    calc Fintype.card k = (1 : Matrix k k K).rank := (Matrix.rank_one).symm
      _ = ((G * Ωrᴴ) * B * Ωc).rank := by rw [hprod]
      _ ≤ ((G * Ωrᴴ) * B).rank := rank_mul_le_left _ _
      _ ≤ B.rank := rank_mul_le_right _ _
  have hinf : LinearMap.range (A - B).mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    refine eq_bot_iff.mpr fun y ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦ ?_
    simp only [mulVecLin_apply] at hx₁ hx₂
    have hy1 : Ωrᴴ *ᵥ y = 0 := by rw [← hx₁, mulVec_mulVec, hΩr_sub, zero_mulVec]
    have hΩrAx₂ : (Ωrᴴ * A) *ᵥ x₂ = 0 := by
      rw [← hΩrB, ← mulVec_mulVec, hx₂, hy1]
    have hy0 : y = 0 := by
      rw [hx₂.symm, show B = F * G * (Ωrᴴ * A) by simp only [B, hH], ← mulVec_mulVec,
        hΩrAx₂, mulVec_zero]
    exact (Submodule.mem_bot K).mpr hy0
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [show B = A * (Ωc * G * Hᴴ) by simp only [B, F, Matrix.mul_assoc], mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hadd : A.rank = (A - B).rank + B.rank := rank_eq_add_of_range_inf_eq_bot_and_le hinf hle
  refine ⟨hB_rank, (rank_sub_eq_iff_rank_eq_add A B).mpr hadd, ?_⟩
  rw [← hB_rank]
  exact hadd.symm

/-- Equivalent form of `Matrix.rank_sub_mul_inv_mul_eq` parameterized by
`G * (Ωrᴴ * A * Ωc) = 1`. -/
theorem rank_sub_mul_inv_mul_eq_of_mul_eq_one {A : Matrix m n K} {Ωc : Matrix n k K}
    {Ωr : Matrix m k K} {G : Matrix k k K} (hG : G * (Ωrᴴ * A * Ωc) = 1) :
    let F := A * Ωc
    let H := Aᴴ * Ωr
    (F * G * Hᴴ).rank = Fintype.card k ∧
      (A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank ∧
      (A - F * G * Hᴴ).rank + Fintype.card k = A.rank := by
  obtain ⟨hU, hinv⟩ := isUnit_and_inv_eq_of_mul_eq_one hG
  exact rank_sub_mul_inv_mul_eq hU hinv

/-- **Chu–Funderlic–Golub characterization of exact rank reduction.** When `F * G * Hᴴ` has full
rank `Fintype.card k`, subtracting `F * G * Hᴴ` reduces the rank of `A` by `Fintype.card k` if and
only if there exist sketch matrices `Ωc` and `Ωr` with `F = A * Ωc`, `H = Aᴴ * Ωr`, `IsUnit G`,
and `G⁻¹ = Ωrᴴ * A * Ωc`. -/
theorem rank_sub_eq_sub_rank_iff_of_rank_eq {A : Matrix m n K} {F : Matrix m k K}
    {G : Matrix k k K} {H : Matrix n k K} (hrank : (F * G * Hᴴ).rank = Fintype.card k) :
    (A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank ↔
      ∃ (Ωc : Matrix n k K) (Ωr : Matrix m k K),
        F = A * Ωc ∧ H = Aᴴ * Ωr ∧ IsUnit G ∧ G⁻¹ = Ωrᴴ * A * Ωc := by
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · let B : Matrix m n K := F * G * Hᴴ
    obtain ⟨hinf, hcol, hrow⟩ := range_inf_eq_bot_and_le_of_rank_sub hsub
    have hF_rank : F.rank = Fintype.card k :=
      rank_left_factor_eq hrank (Matrix.mul_assoc F G Hᴴ)
    have hF_range : LinearMap.range F.mulVecLin = LinearMap.range B.mulVecLin :=
      range_left_factor_eq hrank (Matrix.mul_assoc F G Hᴴ)
    have hF_le : LinearMap.range F.mulVecLin ≤ LinearMap.range A.mulVecLin := hF_range ▸ hcol
    obtain ⟨Ωc, hΩc⟩ := exists_mul_eq_of_range_le (L := A) (L' := F)
      fun j ↦ hF_le (col_mem_range_mulVecLin F j)
    have hB_conj : Bᴴ = H * (Gᴴ * Fᴴ) := by
      simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hB_conj_rank : Bᴴ.rank = Fintype.card k := by rwa [rank_conjTranspose_of_field]
    have hH_range : LinearMap.range H.mulVecLin = LinearMap.range Bᴴ.mulVecLin :=
      range_left_factor_eq hB_conj_rank hB_conj
    have hH_le : LinearMap.range H.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin := hH_range ▸ hrow
    obtain ⟨Ωr, hΩr⟩ := exists_mul_eq_of_range_le (L := Aᴴ) (L' := H)
      fun j ↦ hH_le (col_mem_range_mulVecLin H j)
    have hG_rank : G.rank = Fintype.card k := by
      refine le_antisymm G.rank_le_card_width ?_
      calc Fintype.card k = (F * G * Hᴴ).rank := hrank.symm
        _ ≤ (F * G).rank := rank_mul_le_left _ _
        _ ≤ G.rank := rank_mul_le_right _ _
    have hG_unit : IsUnit G :=
      mulVec_injective_iff_isUnit.mp ((rank_eq_card_iff_mulVec_injective G).mp hG_rank)
    have hH_conj : Hᴴ = Ωrᴴ * A := by rw [← hΩr, conjTranspose_mul, conjTranspose_conjTranspose]
    have hsub_mul : (A - B) * Ωc = F * ((1 : Matrix k k K) - G * (Ωrᴴ * A * Ωc)) := by
      calc (A - B) * Ωc = A * Ωc - (F * G * Hᴴ) * Ωc := Matrix.sub_mul _ _ _
        _ = F - F * G * (Ωrᴴ * A) * Ωc := by rw [hΩc, hH_conj]
        _ = F * (1 : Matrix k k K) - F * (G * (Ωrᴴ * A * Ωc)) := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = F * ((1 : Matrix k k K) - G * (Ωrᴴ * A * Ωc)) := (Matrix.mul_sub _ _ _).symm
    have hcol_zero : (A - B) * Ωc = 0 := by
      ext i j
      have hcol_mem_sub : ((A - B) * Ωc).col j ∈ LinearMap.range (A - B).mulVecLin := by
        refine ⟨Ωc.col j, ?_⟩
        ext r
        simp [Matrix.mul_apply, Matrix.col_apply, mulVec, dotProduct, sub_mul,
          Finset.sum_sub_distrib]
      have hcol_mem_B : ((A - B) * Ωc).col j ∈ LinearMap.range B.mulVecLin := by
        rw [← hF_range, hsub_mul]
        refine ⟨((1 : Matrix k k K) - G * (Ωrᴴ * A * Ωc)).col j, ?_⟩
        ext r
        simp [Matrix.mul_apply, Matrix.col_apply, mulVec, dotProduct]
      have hbot : ((A - B) * Ωc).col j ∈ (⊥ : Submodule K (m → K)) := by
        rw [← hinf]; exact ⟨hcol_mem_sub, hcol_mem_B⟩
      rw [Submodule.mem_bot] at hbot
      exact congrFun hbot i
    have hF_inj : Function.Injective F.mulVec := (rank_eq_card_iff_mulVec_injective F).mp hF_rank
    have hprod_zero : F * ((1 : Matrix k k K) - G * (Ωrᴴ * A * Ωc)) = F * (0 : Matrix k k K) := by
      rw [← hsub_mul, hcol_zero, Matrix.mul_zero]
    have h1_sub : (1 : Matrix k k K) - G * (Ωrᴴ * A * Ωc) = 0 :=
      mul_left_cancel_of_mulVec_injective hF_inj hprod_zero
    obtain ⟨_, hGinv⟩ := isUnit_and_inv_eq_of_mul_eq_one (sub_eq_zero.mp h1_sub).symm
    exact ⟨Ωc, Ωr, hΩc.symm, hΩr.symm, hG_unit, hGinv⟩
  · rintro ⟨Ωc, Ωr, rfl, rfl, hG, hGinv⟩
    exact (rank_sub_mul_inv_mul_eq hG hGinv).2.1

end FieldStar

end RankReduction

/-! ### 2. Wedderburn rank-one reduction sequence -/

section WedderburnStep

variable {K m n : Type*} [Field K] [StarRing K] [Fintype m] [Fintype n]

/-- One step of **Wedderburn's rank-one reduction**:
`wedderburnStep A u v = A - (star v ⬝ᵥ (A *ᵥ u))⁻¹ • vecMulVec (A *ᵥ u) (star v ᵥ* A)`. -/
def wedderburnStep (A : Matrix m n K) (u : n → K) (v : m → K) : Matrix m n K :=
  A - (star v ⬝ᵥ (A *ᵥ u))⁻¹ • vecMulVec (A *ᵥ u) (star v ᵥ* A)

/-- Definitional expansion of `Matrix.wedderburnStep`. -/
theorem wedderburnStep_def (A : Matrix m n K) (u : n → K) (v : m → K) :
    wedderburnStep A u v = A - (star v ⬝ᵥ (A *ᵥ u))⁻¹ • vecMulVec (A *ᵥ u) (star v ᵥ* A) :=
  rfl

/-- Entrywise evaluation of `Matrix.wedderburnStep`. -/
@[simp, grind =] theorem wedderburnStep_apply (A : Matrix m n K) (u : n → K) (v : m → K)
    (i : m) (j : n) :
    wedderburnStep A u v i j =
      A i j - (star v ⬝ᵥ (A *ᵥ u))⁻¹ * ((A *ᵥ u) i * (star v ᵥ* A) j) := by
  simp only [wedderburnStep_def, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

/-- Applying `wedderburnStep` to the zero matrix yields `0`. -/
@[simp, grind =] theorem wedderburnStep_zero (u : n → K) (v : m → K) :
    wedderburnStep (0 : Matrix m n K) u v = 0 := by
  simp [wedderburnStep_def]

/-- Applying `wedderburnStep` with column vector `u = 0` leaves `A` unchanged. -/
@[simp, grind =] theorem wedderburnStep_zero_col (A : Matrix m n K) (v : m → K) :
    wedderburnStep A 0 v = A := by
  simp [wedderburnStep_def]

/-- Applying `wedderburnStep` with row vector `v = 0` leaves `A` unchanged. -/
@[simp, grind =] theorem wedderburnStep_zero_row (A : Matrix m n K) (u : n → K) :
    wedderburnStep A u 0 = A := by
  simp [wedderburnStep_def]

/-- **Right-nullspace property of Wedderburn reduction**: whenever `star v ⬝ᵥ (A *ᵥ u) ≠ 0`,
`u` lies in the right kernel of `wedderburnStep A u v`. -/
theorem wedderburnStep_mulVec {A : Matrix m n K} {u : n → K} {v : m → K}
    (h : star v ⬝ᵥ (A *ᵥ u) ≠ 0) :
    wedderburnStep A u v *ᵥ u = 0 := by
  rw [wedderburnStep_def, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    ← dotProduct_mulVec, smul_smul, inv_mul_cancel₀ h, one_smul, sub_self]

/-- **Left-nullspace property of Wedderburn reduction**: whenever `star v ⬝ᵥ (A *ᵥ u) ≠ 0`,
`star v` lies in the left kernel of `wedderburnStep A u v`. -/
theorem vecMul_wedderburnStep {A : Matrix m n K} {u : n → K} {v : m → K}
    (h : star v ⬝ᵥ (A *ᵥ u) ≠ 0) :
    star v ᵥ* wedderburnStep A u v = 0 := by
  rw [wedderburnStep_def, vecMul_sub, vecMul_smul, vecMul_vecMulVec, smul_smul, inv_mul_cancel₀ h,
    one_smul, sub_self]

omit [Fintype n] in
private lemma star_conjTranspose_mulVec (A : Matrix m n K) (v : m → K) :
    star (Aᴴ *ᵥ v) = star v ᵥ* A := by
  ext j
  simp [mulVec, vecMul, dotProduct, mul_comm]

/-- **Single-step rank drop of Wedderburn reduction**: whenever `star v ⬝ᵥ (A *ᵥ u) ≠ 0`,
`1 ≤ A.rank` and `(wedderburnStep A u v).rank = A.rank - 1`. -/
theorem rank_wedderburnStep_eq {A : Matrix m n K} {u : n → K} {v : m → K}
    (h : star v ⬝ᵥ (A *ᵥ u) ≠ 0) :
    1 ≤ A.rank ∧ (wedderburnStep A u v).rank = A.rank - 1 := by
  let Ωc : Matrix n (Fin 1) K := Matrix.of fun i _ ↦ u i
  let Ωr : Matrix m (Fin 1) K := Matrix.of fun i _ ↦ v i
  let δ : K := star v ⬝ᵥ (A *ᵥ u)
  let G : Matrix (Fin 1) (Fin 1) K := diagonal fun _ ↦ δ⁻¹
  have hprod : Ωrᴴ * A * Ωc = diagonal fun _ ↦ δ := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h0 : (Ωrᴴ * A * Ωc) 0 0 = ((Ωrᴴ * A) *ᵥ u) 0 := by
      simp [Ωc, Matrix.mul_apply, mulVec, dotProduct]
    have h1 : ((Ωrᴴ * A) *ᵥ u) 0 = (star v ᵥ* A) ⬝ᵥ u := by
      simp [Ωr, Matrix.mul_apply, mulVec, vecMul, dotProduct]
    rw [h0, h1, ← dotProduct_mulVec]
    simp [δ]
  have hGmul : G * (Ωrᴴ * A * Ωc) = 1 := by
    rw [hprod]
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [G, δ, inv_mul_cancel₀ h]
  have hstep : wedderburnStep A u v = A - (A * Ωc) * G * (Aᴴ * Ωr)ᴴ := by
    ext i j
    have hH0 : ((Aᴴ * Ωr)ᴴ) 0 j = (star v ᵥ* A) j := by
      have hcol : (Aᴴ * Ωr) j 0 = (Aᴴ *ᵥ v) j := by simp [Ωr, Matrix.mul_apply, mulVec, dotProduct]
      rw [conjTranspose_apply, hcol, ← star_conjTranspose_mulVec A v, Pi.star_apply]
    have hF0 : (A * Ωc) i 0 = (A *ᵥ u) i := by simp [Ωc, Matrix.mul_apply, mulVec, dotProduct]
    have hG0 : ((A * Ωc) * G * (Aᴴ * Ωr)ᴴ) i j = (A *ᵥ u) i * δ⁻¹ * (star v ᵥ* A) j := by
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, hF0, hH0]
      simp [G]
    rw [wedderburnStep_apply, Matrix.sub_apply, hG0]
    simp only [δ]
    ring
  have hred := rank_sub_mul_inv_mul_eq_of_mul_eq_one hGmul
  dsimp only at hred
  obtain ⟨hr1, hr2, hr3⟩ := hred
  rw [Fintype.card_fin] at hr1 hr3
  rw [hr1] at hr2
  rw [hstep]
  exact ⟨by omega, hr2⟩

end WedderburnStep

section WedderburnSeq

variable {K m n : Type*} [Field K] [StarRing K] [Fintype m] [Fintype n]

/-- The **Wedderburn rank-one reduction sequence** `A₀, A₁, …` initialized at `A₀ = A` with
`A_{r+1} = wedderburnStep A_r (u r) (v r)`. -/
def wedderburnMat (A : Matrix m n K) (u : ℕ → n → K) (v : ℕ → m → K) : ℕ → Matrix m n K :=
  Nat.rec A fun r M ↦ wedderburnStep M (u r) (v r)

/-- Definitional recursion formula for `Matrix.wedderburnMat`. -/
theorem wedderburnMat_def (A : Matrix m n K) (u : ℕ → n → K) (v : ℕ → m → K) :
    wedderburnMat A u v = Nat.rec A fun r M ↦ wedderburnStep M (u r) (v r) := rfl

/-- Initial matrix `wedderburnMat A u v 0 = A`. -/
@[simp, grind =] theorem wedderburnMat_zero (A : Matrix m n K) (u : ℕ → n → K)
    (v : ℕ → m → K) : wedderburnMat A u v 0 = A := rfl

/-- Recursive step
`wedderburnMat A u v (r + 1) = wedderburnStep (wedderburnMat A u v r) (u r) (v r)`. -/
@[simp, grind =] theorem wedderburnMat_succ (A : Matrix m n K) (u : ℕ → n → K)
    (v : ℕ → m → K) (r : ℕ) :
    wedderburnMat A u v (r + 1) = wedderburnStep (wedderburnMat A u v r) (u r) (v r) := rfl

/-- All Wedderburn iterates of the zero matrix vanish. -/
@[simp, grind =] theorem wedderburnMat_zero_matrix (u : ℕ → n → K) (v : ℕ → m → K) (r : ℕ) :
    wedderburnMat (0 : Matrix m n K) u v r = 0 := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih]

/-- **Multi-step rank decay**: if the first `t` Wedderburn pivots are nonzero, then `t ≤ A.rank`
and `(wedderburnMat A u v t).rank = A.rank - t`. -/
theorem wedderburnMat_rank_eq {A : Matrix m n K} {u : ℕ → n → K} {v : ℕ → m → K} {t : ℕ}
    (h : ∀ r < t, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) :
    t ≤ A.rank ∧ (wedderburnMat A u v t).rank = A.rank - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ht, hrt⟩ := ih fun r hr ↦ h r (Nat.lt_succ_of_lt hr)
    obtain ⟨h1, hstep⟩ := rank_wedderburnStep_eq (h t (Nat.lt_succ_self t))
    rw [wedderburnMat_succ]
    omega

/-- **Finite termination of Wedderburn reduction**: after `k = A.rank` nonzero pivot steps, the
reduced matrix vanishes (`wedderburnMat A u v k = 0`). -/
theorem wedderburnMat_eq_zero_of_rank_eq {A : Matrix m n K} {u : ℕ → n → K} {v : ℕ → m → K}
    {k : ℕ} (hk : k = A.rank)
    (h : ∀ r < k, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) :
    wedderburnMat A u v k = 0 := by
  have hrank : (wedderburnMat A u v k).rank = 0 := by
    have hdec := (wedderburnMat_rank_eq h).2
    omega
  exact (rank_eq_zero_iff_eq_zero _).mp hrank

/-- Telescoping sum identity for `t` steps of Wedderburn rank-one reduction. -/
theorem sub_wedderburnMat_eq_sum (A : Matrix m n K) (u : ℕ → n → K) (v : ℕ → m → K) (t : ℕ) :
    A - wedderburnMat A u v t = ∑ r : Fin t,
      (star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r))⁻¹ •
        vecMulVec (wedderburnMat A u v r *ᵥ u r) (star (v r) ᵥ* wedderburnMat A u v r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih, wedderburnMat_succ, wedderburnStep_def]
    abel

/-- **Wedderburn outer-product decomposition**: after `k = A.rank` nonzero pivot steps, `A` equals
the sum of the `k` rank-one Wedderburn updates. -/
theorem eq_sum_wedderburn_outerProduct {A : Matrix m n K} {u : ℕ → n → K} {v : ℕ → m → K}
    {k : ℕ} (hk : k = A.rank)
    (h : ∀ r : Fin k, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) :
    A = ∑ r : Fin k,
      (star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r))⁻¹ •
        vecMulVec (wedderburnMat A u v r *ᵥ u r) (star (v r) ᵥ* wedderburnMat A u v r) := by
  have hlt : ∀ r < k, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0 :=
    fun r hr ↦ h ⟨r, hr⟩
  have hzero := wedderburnMat_eq_zero_of_rank_eq hk hlt
  have hsum := sub_wedderburnMat_eq_sum A u v k
  rw [hzero, sub_zero] at hsum
  exact hsum

/-- **Matrix-factor form of Wedderburn rank reduction**: putting `F` and `H` from the Wedderburn
columns/rows and `G` as the diagonal matrix of inverse pivots, `A = F * G * Hᴴ` and
`(F * G * Hᴴ).rank = k`. -/
theorem eq_mul_diagonal_inv_mul_of_wedderburn {A : Matrix m n K} {u : ℕ → n → K} {v : ℕ → m → K}
    {k : ℕ} (hk : k = A.rank)
    (h : ∀ r : Fin k, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) :
    let F : Matrix m (Fin k) K := Matrix.of fun i r ↦ (wedderburnMat A u v r *ᵥ u r) i
    let G : Matrix (Fin k) (Fin k) K :=
      diagonal fun r ↦ (star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r))⁻¹
    let H : Matrix n (Fin k) K := Matrix.of fun j r ↦ ((wedderburnMat A u v r)ᴴ *ᵥ v r) j
    A = F * G * Hᴴ ∧ (F * G * Hᴴ).rank = k := by
  intro F G H
  have hsum := eq_sum_wedderburn_outerProduct hk h
  have hFGH : F * G * Hᴴ = A := by
    rw [hsum]
    ext i j
    rw [Matrix.mul_apply]
    simp only [G, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hF : F i r = (wedderburnMat A u v r *ᵥ u r) i := rfl
    have hH : star (H j r) = (star (v r) ᵥ* wedderburnMat A u v r) j :=
      congrFun (star_conjTranspose_mulVec (wedderburnMat A u v r) (v r)) j
    rw [hF, hH]
    ring
  refine ⟨hFGH.symm, ?_⟩
  rw [hFGH, hk]

/-- **Sketch-matrix reconstruction from Wedderburn reduction**: the factors `F, G, H` of a
complete Wedderburn sequence satisfy `F = A * Ωc`, `H = Aᴴ * Ωr`, `IsUnit G`, `G⁻¹ = Ωrᴴ * A * Ωc`,
and `A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A` for some sketch matrices `Ωc` and `Ωr`. -/
theorem exists_sketch_eq_of_wedderburn {A : Matrix m n K} {u : ℕ → n → K} {v : ℕ → m → K}
    {k : ℕ} (hk : k = A.rank)
    (h : ∀ r : Fin k, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) :
    let F : Matrix m (Fin k) K := Matrix.of fun i r ↦ (wedderburnMat A u v r *ᵥ u r) i
    let G : Matrix (Fin k) (Fin k) K :=
      diagonal fun r ↦ (star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r))⁻¹
    let H : Matrix n (Fin k) K := Matrix.of fun j r ↦ ((wedderburnMat A u v r)ᴴ *ᵥ v r) j
    ∃ (Ωc : Matrix n (Fin k) K) (Ωr : Matrix m (Fin k) K),
      F = A * Ωc ∧ H = Aᴴ * Ωr ∧ IsUnit G ∧ G⁻¹ = Ωrᴴ * A * Ωc ∧
        A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A := by
  intro F G H
  obtain ⟨hA_eq, hFGH_rank⟩ := eq_mul_diagonal_inv_mul_of_wedderburn hk h
  have hfull : (F * G * Hᴴ).rank = Fintype.card (Fin k) := by
    rw [hFGH_rank, Fintype.card_fin]
  have hsub : (A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank := by
    rw [← hA_eq, sub_self, Matrix.rank_zero, Nat.sub_self]
  obtain ⟨Ωc, Ωr, hF, hH, hG, hGinv⟩ :=
    (rank_sub_eq_sub_rank_iff_of_rank_eq hfull).mp hsub
  have hG_inv_inv : (Ωrᴴ * A * Ωc)⁻¹ = G := by
    rw [← hGinv, nonsing_inv_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG)]
  have hA_sketch : A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A := by
    calc A = F * G * Hᴴ := hA_eq
      _ = (A * Ωc) * (Ωrᴴ * A * Ωc)⁻¹ * (Aᴴ * Ωr)ᴴ := by rw [hF, hG_inv_inv, hH]
      _ = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * (Ωrᴴ * A) := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A := by simp only [Matrix.mul_assoc]
  exact ⟨Ωc, Ωr, hF, hH, hG, hGinv, hA_sketch⟩

private lemma exists_pivot_of_ne_zero {M : Matrix m n K} (hM : M ≠ 0) :
    ∃ (u : n → K) (v : m → K), star v ⬝ᵥ (M *ᵥ u) ≠ 0 := by
  classical
  have hent : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (ext h)
  obtain ⟨i₀, j₀, hij⟩ := hent
  refine ⟨Pi.single j₀ (1 : K), Pi.single i₀ (1 : K), ?_⟩
  have hstar : star (Pi.single i₀ (1 : K) : m → K) = Pi.single i₀ (1 : K) := by
    ext i
    by_cases hi : i = i₀ <;> simp [hi]
  rw [hstar, mulVec_single_one, dotProduct]
  simpa [Pi.single_apply] using hij

/-- **Unconditional existence of a full Wedderburn pivot sequence**: every matrix
`A : Matrix m n K` over a field with involution admits sequences `u : ℕ → n → K` and
`v : ℕ → m → K` with nonzero pivots for all `r < A.rank`. -/
theorem exists_wedderburn_seq (A : Matrix m n K) :
    ∃ (u : ℕ → n → K) (v : ℕ → m → K),
      ∀ r < A.rank, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0 := by
  classical
  have hpiv : ∀ M : Matrix m n K,
      ∃ (u₀ : n → K) (v₀ : m → K), M ≠ 0 → star v₀ ⬝ᵥ (M *ᵥ u₀) ≠ 0 := by
    intro M
    by_cases hM : M ≠ 0
    · obtain ⟨u₀, v₀, h0⟩ := exists_pivot_of_ne_zero hM
      exact ⟨u₀, v₀, fun _ ↦ h0⟩
    · exact ⟨0, 0, fun h ↦ False.elim (hM h)⟩
  let chooseU : Matrix m n K → n → K := fun M ↦ (hpiv M).choose
  let chooseV : Matrix m n K → m → K := fun M ↦ (hpiv M).choose_spec.choose
  have hchooseUV : ∀ {M : Matrix m n K}, M ≠ 0 →
      star (chooseV M) ⬝ᵥ (M *ᵥ chooseU M) ≠ 0 :=
    fun {M} hM ↦ (hpiv M).choose_spec.choose_spec hM
  let state : ℕ → Matrix m n K :=
    Nat.rec A fun _ M ↦ wedderburnStep M (chooseU M) (chooseV M)
  let u : ℕ → n → K := fun r ↦ chooseU (state r)
  let v : ℕ → m → K := fun r ↦ chooseV (state r)
  have hstate : ∀ r, wedderburnMat A u v r = state r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [wedderburnMat_succ, ih]
  have hrank : ∀ r ≤ A.rank, (state r).rank = A.rank - r := by
    intro r hr
    induction r with
    | zero => simp [state]
    | succ r ih =>
      have hr0 : (state r).rank = A.rank - r := ih (Nat.le_of_succ_le hr)
      have hne : state r ≠ 0 := fun hz ↦ by rw [hz, Matrix.rank_zero] at hr0; omega
      have hdrop := (rank_wedderburnStep_eq (hchooseUV hne)).2
      change (wedderburnStep (state r) (u r) (v r)).rank = A.rank - (r + 1)
      rw [hdrop, hr0]
      omega
  refine ⟨u, v, fun r hr ↦ ?_⟩
  rw [hstate r]
  have hr_eq : (state r).rank = A.rank - r := hrank r hr.le
  exact hchooseUV fun hz ↦ by rw [hz, Matrix.rank_zero] at hr_eq; omega

end WedderburnSeq

/-! ### 3. Concrete witnesses and sharpness counterexample -/

section Witnesses

private lemma wedderburn_fin_two_witness_aux {K : Type*} [Field K] [StarRing K]
    (h2 : (2 : K) ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 2], ![3, 5]]
    let u : ℕ → Fin 2 → K := fun r ↦ if r = 0 then ![1, 0] else ![0, 1]
    let v : ℕ → Fin 2 → K := fun r ↦ if r = 0 then ![1, 0] else ![0, 1]
    A ≠ diagonal A.diag ∧ A.rank = 2 ∧
      (∀ r : Fin 2, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) ∧
      (wedderburnMat A u v 1).rank = 1 ∧
      wedderburnMat A u v 2 = 0 ∧
      (let F : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i r ↦ (wedderburnMat A u v r *ᵥ u r) i
       let G : Matrix (Fin 2) (Fin 2) K :=
         diagonal fun r ↦ (star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r))⁻¹
       let H : Matrix (Fin 2) (Fin 2) K := Matrix.of fun j r ↦ ((wedderburnMat A u v r)ᴴ *ᵥ v r) j
       A = F * G * Hᴴ ∧ (F * G * Hᴴ).rank = 2) ∧
      ∃ (Ωc : Matrix (Fin 2) (Fin 2) K) (Ωr : Matrix (Fin 2) (Fin 2) K),
        IsUnit (Ωrᴴ * A * Ωc) ∧ A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A := by
  intro A u v
  have hA_nondiag : A ≠ diagonal A.diag := by
    intro h
    have h01 : (2 : K) = 0 := by
      simpa only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] using congrFun₂ h 0 1
    exact h2 h01
  have hA_det : A.det = -1 := by
    rw [Matrix.det_fin_two]
    simp [A]
    ring
  have hA_rank : A.rank = 2 :=
    (rank_of_det_ne_zero (by rw [hA_det]; exact neg_ne_zero.mpr one_ne_zero)).trans
      (Fintype.card_fin 2)
  have hA1 : wedderburnMat A u v 1 = Matrix.of ![![0, 0], ![0, -1]] := by
    rw [wedderburnMat_succ, wedderburnMat_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, u, v, wedderburnStep_apply, dotProduct, mulVec, vecMul, Fin.sum_univ_two]
    ring
  have hpiv0 : star (v 0) ⬝ᵥ (wedderburnMat A u v 0 *ᵥ u 0) = 1 := by
    simp [A, u, v, dotProduct, mulVec, Fin.sum_univ_two]
  have hpiv1 : star (v 1) ⬝ᵥ (wedderburnMat A u v 1 *ᵥ u 1) = -1 := by
    rw [hA1]
    simp [u, v, dotProduct, mulVec, Fin.sum_univ_two]
  have hpiv : ∀ r : Fin 2, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0 := by
    intro r
    fin_cases r
    · rw [hpiv0]; exact one_ne_zero
    · rw [hpiv1]; exact neg_ne_zero.mpr one_ne_zero
  have hrank1 : (wedderburnMat A u v 1).rank = 1 :=
    (wedderburnMat_rank_eq fun r hr ↦ by
      interval_cases r
      simpa using hpiv 0).2.trans (by rw [hA_rank])
  have hA2 : wedderburnMat A u v 2 = 0 :=
    wedderburnMat_eq_zero_of_rank_eq hA_rank.symm fun r hr ↦ hpiv ⟨r, hr⟩
  have hfact := eq_mul_diagonal_inv_mul_of_wedderburn hA_rank.symm hpiv
  obtain ⟨Ωc, Ωr, _, _, hG, hGinv, hsketch⟩ :=
    exists_sketch_eq_of_wedderburn hA_rank.symm hpiv
  have hunit_sketch : IsUnit (Ωrᴴ * A * Ωc) := by
    rw [← hGinv]
    exact isUnit_nonsing_inv_iff.mpr hG
  exact ⟨hA_nondiag, hA_rank, hpiv, hrank1, hA2, hfact, Ωc, Ωr, hunit_sketch, hsketch⟩

/-- **Concrete `2 × 2` Wedderburn witness over `ℚ`**: on the non-diagonal rank-`2` matrix
`A = ![![1, 2], ![3, 5]]`, standard coordinate pivots terminate in two steps (`rank 2 → 1 → 0`),
realizing the factored reconstruction `A = F * G * Hᴴ` and sketch formula
`A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A`. -/
theorem wedderburn_fin_two_witness_rat :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 2], ![3, 5]]
    let u : ℕ → Fin 2 → ℚ := fun r ↦ if r = 0 then ![1, 0] else ![0, 1]
    let v : ℕ → Fin 2 → ℚ := fun r ↦ if r = 0 then ![1, 0] else ![0, 1]
    A ≠ diagonal A.diag ∧ A.rank = 2 ∧
      (∀ r : Fin 2, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) ∧
      (wedderburnMat A u v 1).rank = 1 ∧
      wedderburnMat A u v 2 = 0 ∧
      (let F : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i r ↦ (wedderburnMat A u v r *ᵥ u r) i
       let G : Matrix (Fin 2) (Fin 2) ℚ :=
         diagonal fun r ↦ (star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r))⁻¹
       let H : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun j r ↦ ((wedderburnMat A u v r)ᴴ *ᵥ v r) j
       A = F * G * Hᴴ ∧ (F * G * Hᴴ).rank = 2) ∧
      ∃ (Ωc : Matrix (Fin 2) (Fin 2) ℚ) (Ωr : Matrix (Fin 2) (Fin 2) ℚ),
        IsUnit (Ωrᴴ * A * Ωc) ∧ A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A :=
  wedderburn_fin_two_witness_aux (K := ℚ) (by norm_num)

/-- **Concrete `2 × 2` Wedderburn witness over `ℝ`**: on the non-diagonal rank-`2` matrix
`A = ![![1, 2], ![3, 5]]`, standard coordinate pivots terminate in two steps (`rank 2 → 1 → 0`),
realizing the factored reconstruction `A = F * G * Hᴴ` and sketch formula
`A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A`. -/
theorem wedderburn_fin_two_witness_real :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 5]]
    let u : ℕ → Fin 2 → ℝ := fun r ↦ if r = 0 then ![1, 0] else ![0, 1]
    let v : ℕ → Fin 2 → ℝ := fun r ↦ if r = 0 then ![1, 0] else ![0, 1]
    A ≠ diagonal A.diag ∧ A.rank = 2 ∧
      (∀ r : Fin 2, star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r) ≠ 0) ∧
      (wedderburnMat A u v 1).rank = 1 ∧
      wedderburnMat A u v 2 = 0 ∧
      (let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i r ↦ (wedderburnMat A u v r *ᵥ u r) i
       let G : Matrix (Fin 2) (Fin 2) ℝ :=
         diagonal fun r ↦ (star (v r) ⬝ᵥ (wedderburnMat A u v r *ᵥ u r))⁻¹
       let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j r ↦ ((wedderburnMat A u v r)ᴴ *ᵥ v r) j
       A = F * G * Hᴴ ∧ (F * G * Hᴴ).rank = 2) ∧
      ∃ (Ωc : Matrix (Fin 2) (Fin 2) ℝ) (Ωr : Matrix (Fin 2) (Fin 2) ℝ),
        IsUnit (Ωrᴴ * A * Ωc) ∧ A = A * Ωc * (Ωrᴴ * A * Ωc)⁻¹ * Ωrᴴ * A :=
  wedderburn_fin_two_witness_aux (K := ℝ) (by norm_num)

/-- **Sharpness counterexample for Chu–Funderlic–Golub when `(F * G * Hᴴ).rank < Fintype.card k`**:
over any field with involution `[Field K] [StarRing K]`, taking `A = 1`, `G = 1` (invertible), and
`F = H = Matrix.of ![![1, 0], ![0, 0]]` gives `F ≠ 0`, `H ≠ 0`, `(F * G * Hᴴ).rank = 1 < 2`, and
exact rank reduction `(A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank`, yet no `Ωc, Ωr` exist
with `F = A * Ωc`, `H = Aᴴ * Ωr`, `IsUnit G`, and `G⁻¹ = Ωrᴴ * A * Ωc`. -/
theorem exists_rank_sub_eq_and_not_sketch_fin_two (K : Type*) [Field K] [StarRing K] :
    let A : Matrix (Fin 2) (Fin 2) K := 1
    let G : Matrix (Fin 2) (Fin 2) K := 1
    let F : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 0], ![0, 0]]
    let H : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 0], ![0, 0]]
    F ≠ 0 ∧ H ≠ 0 ∧ IsUnit G ∧
      (F * G * Hᴴ).rank < Fintype.card (Fin 2) ∧
      (A - F * G * Hᴴ).rank = A.rank - (F * G * Hᴴ).rank ∧
      ¬ ∃ (Ωc : Matrix (Fin 2) (Fin 2) K) (Ωr : Matrix (Fin 2) (Fin 2) K),
        F = A * Ωc ∧ H = Aᴴ * Ωr ∧ IsUnit G ∧ G⁻¹ = Ωrᴴ * A * Ωc := by
  intro A G F H
  have hF_ne : F ≠ 0 := fun h ↦ by simpa [F] using congrFun₂ h 0 0
  have hF_diag : F = diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F]
  have hFGH : F * G * Hᴴ = F := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, G, H, Matrix.mul_apply, Fin.sum_univ_two]
  have hF_rank : F.rank = 1 := by
    classical
    rw [hF_diag, rank_diagonal]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    fin_cases i
    · rfl
    · simp at hi
  have hsub_diag : A - F * G * Hᴴ = diagonal ![0, 1] := by
    rw [hFGH]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, F]
  have hsub_rank : (A - F * G * Hᴴ).rank = 1 := by
    classical
    rw [hsub_diag, rank_diagonal]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨1, by simp⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    fin_cases i
    · simp at hi
    · rfl
  have hA_rank : A.rank = 2 := (Matrix.rank_one (R := K) (n := Fin 2)).trans (Fintype.card_fin 2)
  refine ⟨hF_ne, hF_ne, isUnit_one, ?_, ?_, ?_⟩
  · rw [hFGH, hF_rank, Fintype.card_fin]; omega
  · rw [hsub_rank, hFGH, hF_rank, hA_rank]
  · rintro ⟨Ωc, Ωr, hFc, hHr, _, hinv⟩
    have hΩc : Ωc = F := by simpa [A] using hFc.symm
    have hΩr : Ωr = F := by simpa [A, H] using hHr.symm
    rw [hΩc, hΩr] at hinv
    have h11 := congrFun₂ hinv 1 1
    simp [A, G, F, Matrix.mul_apply, Fin.sum_univ_two] at h11

end Witnesses

end Matrix

