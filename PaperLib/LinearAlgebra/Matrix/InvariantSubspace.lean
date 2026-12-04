module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Algebra.Spectrum.Basic

import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Invariant Subspaces, Column-Space Rank Criteria, and Spectral Containment

This module develops reusable linear-algebraic infrastructure for column-partitioned rank criteria,
matrix invariant subspaces `range (W * X) ≤ range X`, spectral inclusion (Stewart--Sun Theorem 3.9),
resolvent intertwining, eigenvalue-annihilation subspace bounds, and change-of-basis column
splitting over arbitrary fields `F`, under standard Lean axioms:

1. **Column-space join and rank criteria for `[X | A]`**:
   `Matrix.range_fromCols_mulVecLin` identifies `LinearMap.range (fromCols X A).mulVecLin` with
   `LinearMap.range X.mulVecLin ⊔ LinearMap.range A.mulVecLin`. When `X.mulVec` is injective,
   `Matrix.card_le_rank_fromCols_left` gives `Fintype.card κ ≤ (fromCols X A).rank`,
   `Matrix.rank_fromCols_le_add` and `Matrix.rank_fromCols_le_two_mul_card` bound the combined rank
   from above, `Matrix.rank_fromCols_eq_iff_range_le` proves
   `(fromCols X A).rank = Fintype.card κ ↔`
   `LinearMap.range A.mulVecLin ≤ LinearMap.range X.mulVecLin`,
   and `Matrix.card_lt_rank_fromCols_iff` characterizes strict rank increase.
2. **Matrix representation of invariant subspaces**:
   `Matrix.range_mul_le_iff_exists_mul` shows that for full-column-rank `X`,
   `LinearMap.range (W * X).mulVecLin ≤ LinearMap.range X.mulVecLin` holds if and only if there
   exists `A : Matrix κ κ F` with `W * X = X * A`, and `Matrix.existsUnique_mul_of_range_le`
   establishes uniqueness of `A`.
3. **Spectral containment and shifted resolvent intertwining**:
   Whenever `X.mulVec` is injective and `W * X = X * A`, `Matrix.spectrum_subset_of_mul_eq_mul`
   proves `spectrum F A ⊆ spectrum F W`, `Matrix.isUnit_one_sub_smul_of_mul_eq_mul` lifts
   invertibility of `1 - c • W` to `1 - c • A`, `Matrix.inv_one_sub_smul_mul_eq_mul_inv` proves
   `(1 - c • W)⁻¹ * X = X * (1 - c • A)⁻¹`, and `Matrix.range_one_sub_smul_mul_eq_iff`
   characterizes `W`-invariance of `range X` in terms of `range ((1 - c • W) * X) = range X` for
   `c ≠ 0`.
4. **Eigenvalue-annihilation bounds and right-invertible column splitting**:
   `Matrix.eq_of_range_sub_smul_le` proves uniqueness of `ω` when `range (ω • 1 - W) ≤ S < ⊤`,
   `Matrix.card_sub_finrank_ker_le_of_range_sub_le` derives the nullity lower bound
   `Fintype.card ι - finrank F (ker (ω • 1 - W)) ≤ Fintype.card κ`, and
   `Matrix.exists_units_mul_eq_fromCols_of_subspace_le` constructs `Q : (Matrix κ κ F)ˣ` and a
   column permutation `e : κ ≃ Fin r ⊕ Fin d` splitting `X * Q.val` into `(fromCols X₁ X₂)` with
   `range X₁ = S`.
5. **Non-vacuity and sharpness witnesses**:
   `Matrix.exists_subspace_not_column_span_witness` constructs a `3 × 2` full-column-rank rational
   matrix `X` and a `1`-dimensional subspace `S ≤ range X` not spanned by any subset of columns
   of `X`, verifying the right-unit splitting `(Q, X₁, X₂, e)`.
   `Matrix.exists_invariant_subspace_spectrum_witness` provides a concrete `3 × 3` / `3 × 2` /
   `2 × 2` rational witness of `W * X = X * A` with strict spectral containment
   `spectrum ℚ A ⊂ spectrum ℚ W`.

## Main declarations

* `Matrix.range_fromCols_mulVecLin`, `Matrix.card_le_rank_fromCols_left`,
  `Matrix.rank_fromCols_le_add`, `Matrix.rank_fromCols_le_two_mul_card`,
  `Matrix.rank_fromCols_eq_iff_range_le`, `Matrix.card_lt_rank_fromCols_iff`.
* `Matrix.range_mul_le_iff_exists_mul`, `Matrix.existsUnique_mul_of_range_le`.
* `Matrix.spectrum_subset_of_mul_eq_mul`, `Matrix.one_sub_smul_mul_eq_mul_one_sub_smul`,
  `Matrix.isUnit_one_sub_smul_of_mul_eq_mul`, `Matrix.inv_one_sub_smul_mul_eq_mul_inv`,
  `Matrix.range_one_sub_smul_mul_eq_iff`.
* `Matrix.eq_of_range_sub_smul_le`, `Matrix.card_sub_finrank_ker_le_of_range_sub_le`,
  `Matrix.exists_units_mul_eq_fromCols_of_subspace_le`.
* `Matrix.exists_subspace_not_column_span_witness`,
  `Matrix.exists_invariant_subspace_spectrum_witness`.
-/

public section

namespace Matrix

variable {F ι κ μ : Type*} [Field F]

private lemma isUnit_of_mulVec_injective [Fintype κ] [DecidableEq κ] {M : Matrix κ κ F}
    (hinj : Function.Injective M.mulVec) : IsUnit M := by
  have hker : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨U, hU⟩ := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
  let N : Matrix κ κ F := LinearMap.toMatrix' U⁻¹.val
  have hN_mulVec : ∀ v : κ → F, N *ᵥ v = U⁻¹.val v :=
    LinearMap.toMatrix'_mulVec U⁻¹.val
  have hMN : M * N = 1 := by
    ext i j
    have h1 : (M * N) *ᵥ Pi.single j 1 = (1 : Matrix κ κ F) *ᵥ Pi.single j 1 := by
      rw [← mulVec_mulVec, hN_mulVec, one_mulVec]
      change M.mulVecLin (U⁻¹.val (Pi.single j 1)) = Pi.single j 1
      rw [← hU]
      exact LinearMap.congr_fun U.mul_inv (Pi.single j 1)
    simpa [mulVec_single] using congr_fun h1 i
  have hNM : N * M = 1 := by
    ext i j
    have h1 : (N * M) *ᵥ Pi.single j 1 = (1 : Matrix κ κ F) *ᵥ Pi.single j 1 := by
      rw [← mulVec_mulVec, hN_mulVec, one_mulVec]
      change U⁻¹.val (M.mulVecLin (Pi.single j 1)) = Pi.single j 1
      rw [← hU]
      exact LinearMap.congr_fun U.inv_mul (Pi.single j 1)
    simpa [mulVec_single] using congr_fun h1 i
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-! ### Column-space join and rank criteria for `[X | A]` -/

/-- The column space of `[X | A]` is the join of the column spaces of `X` and `A`. -/
theorem range_fromCols_mulVecLin [Fintype κ] [Fintype μ]
    (X : Matrix ι κ F) (A : Matrix ι μ F) :
    LinearMap.range (fromCols X A).mulVecLin =
      LinearMap.range X.mulVecLin ⊔ LinearMap.range A.mulVecLin := by
  ext w
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_sup]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨X *ᵥ (z ∘ Sum.inl), ⟨z ∘ Sum.inl, rfl⟩, A *ᵥ (z ∘ Sum.inr), ⟨z ∘ Sum.inr, rfl⟩, ?_⟩
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      ext j
      cases j <;> rfl
    conv_rhs => rw [hz]
    exact (Matrix.fromCols_mulVec_sumElim X A (z ∘ Sum.inl) (z ∘ Sum.inr)).symm
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨Sum.elim u v, Matrix.fromCols_mulVec_sumElim X A u v⟩

/-- If `X` has injective `mulVec`, then `rank [X | A] ≥ card κ`. -/
theorem card_le_rank_fromCols_left [Fintype κ] [Fintype μ]
    {X : Matrix ι κ F} (hX : Function.Injective X.mulVec) (A : Matrix ι μ F) :
    Fintype.card κ ≤ (fromCols X A).rank := by
  have hle : LinearMap.range X.mulVecLin ≤ LinearMap.range (fromCols X A).mulVecLin := by
    rw [range_fromCols_mulVecLin]
    exact le_sup_left
  rw [← (rank_eq_card_iff_mulVec_injective X).mpr hX]
  exact Submodule.finrank_mono hle

/-- Subadditivity of rank for column-concatenated matrices: `rank [X | A] ≤ rank X + rank A`. -/
private theorem rank_fromCols_le_add [Fintype κ] [Fintype μ]
    (X : Matrix ι κ F) (A : Matrix ι μ F) :
    (fromCols X A).rank ≤ X.rank + A.rank := by
  change Module.finrank F (LinearMap.range (fromCols X A).mulVecLin) ≤
    Module.finrank F (LinearMap.range X.mulVecLin) +
      Module.finrank F (LinearMap.range A.mulVecLin)
  rw [range_fromCols_mulVecLin]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.mulVecLin) (LinearMap.range A.mulVecLin)
  omega

/-- For `X, A : Matrix ι κ F`, `rank [X | A] ≤ 2 * card κ`. -/
theorem rank_fromCols_le_two_mul_card [Fintype κ]
    (X A : Matrix ι κ F) :
    (fromCols X A).rank ≤ 2 * Fintype.card κ := by
  have hXle : X.rank ≤ Fintype.card κ := by
    calc
      X.rank = Module.finrank F (LinearMap.range X.mulVecLin) := rfl
      _ ≤ Module.finrank F (κ → F) := LinearMap.finrank_range_le X.mulVecLin
      _ = Fintype.card κ := Module.finrank_pi F
  have hAle : A.rank ≤ Fintype.card κ := by
    calc
      A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
      _ ≤ Module.finrank F (κ → F) := LinearMap.finrank_range_le A.mulVecLin
      _ = Fintype.card κ := Module.finrank_pi F
  have hadd := rank_fromCols_le_add X A
  omega

/-- When `X` has full column rank, `rank [X | A] = card κ` if and only if the column space of `A`
is contained in the column space of `X`. -/
theorem rank_fromCols_eq_iff_range_le [Fintype κ] [Fintype μ]
    {X : Matrix ι κ F} (hX : Function.Injective X.mulVec) (A : Matrix ι μ F) :
    (fromCols X A).rank = Fintype.card κ ↔
      LinearMap.range A.mulVecLin ≤ LinearMap.range X.mulVecLin := by
  have hXrank : X.rank = Fintype.card κ := (rank_eq_card_iff_mulVec_injective X).mpr hX
  constructor
  · intro hrank
    have hsup : Module.finrank F
        ((LinearMap.range X.mulVecLin ⊔ LinearMap.range A.mulVecLin : Submodule F (ι → F))) =
        Module.finrank F (LinearMap.range X.mulVecLin) := by
      rw [← range_fromCols_mulVecLin]
      exact hrank.trans hXrank.symm
    have hle : LinearMap.range X.mulVecLin ≤
        LinearMap.range X.mulVecLin ⊔ LinearMap.range A.mulVecLin := le_sup_left
    have heq : LinearMap.range X.mulVecLin =
        LinearMap.range X.mulVecLin ⊔ LinearMap.range A.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq (K := F) (V := ι → F) hle hsup.symm
    exact sup_eq_left.mp heq.symm
  · intro hle
    change Module.finrank F (LinearMap.range (fromCols X A).mulVecLin) = Fintype.card κ
    rw [range_fromCols_mulVecLin, sup_eq_left.mpr hle]
    exact hXrank

/-- When `X` has full column rank, `card κ < rank [X | A]` if and only if the column space of `A`
is not contained in the column space of `X`. -/
theorem card_lt_rank_fromCols_iff [Fintype κ] [Fintype μ]
    {X : Matrix ι κ F} (hX : Function.Injective X.mulVec) (A : Matrix ι μ F) :
    Fintype.card κ < (fromCols X A).rank ↔
      ¬ LinearMap.range A.mulVecLin ≤ LinearMap.range X.mulVecLin := by
  rw [lt_iff_le_and_ne, ← rank_fromCols_eq_iff_range_le hX A, eq_comm]
  exact and_iff_right (card_le_rank_fromCols_left hX A)

/-! ### Matrix representation of invariant subspaces -/

private lemma range_mulVecLin_le_iff_exists_mul_rect [Fintype κ] [Fintype μ]
    (X : Matrix ι κ F) (Y : Matrix ι μ F) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin ↔
      ∃ A : Matrix κ μ F, Y = X * A := by
  classical
  constructor
  · intro hle
    have hcol : ∀ j : μ, ∃ a : κ → F, X *ᵥ a = Y *ᵥ Pi.single j 1 := by
      intro j
      have hj : Y *ᵥ Pi.single j 1 ∈ LinearMap.range Y.mulVecLin := ⟨Pi.single j 1, rfl⟩
      exact hle hj
    choose a ha using hcol
    refine ⟨Matrix.of fun i j ↦ a j i, ?_⟩
    ext i j
    have hcolj := congr_fun (ha j) i
    rw [mulVec_single] at hcolj
    simp only [MulOpposite.op_one, one_smul, col_apply] at hcolj
    rw [Matrix.mul_apply]
    simpa [mulVec, dotProduct] using hcolj.symm
  · rintro ⟨A, rfl⟩
    rintro _ ⟨v, rfl⟩
    exact ⟨A *ᵥ v, mulVec_mulVec v X A⟩

/-- `range (W * X) ≤ range X` holds if and only if there exists `A : Matrix κ κ F` such that
`W * X = X * A`. -/
theorem range_mul_le_iff_exists_mul [Fintype ι] [Fintype κ]
    (W : Matrix ι ι F) (X : Matrix ι κ F) :
    LinearMap.range (W * X).mulVecLin ≤ LinearMap.range X.mulVecLin ↔
      ∃ A : Matrix κ κ F, W * X = X * A :=
  range_mulVecLin_le_iff_exists_mul_rect X (W * X)

/-- When `X` has injective `mulVec` and `range (W * X) ≤ range X`, the representation matrix
`A : Matrix κ κ F` satisfying `W * X = X * A` is unique. -/
theorem existsUnique_mul_of_range_le [Fintype ι] [Fintype κ]
    {W : Matrix ι ι F} {X : Matrix ι κ F} (hX : Function.Injective X.mulVec)
    (hW : LinearMap.range (W * X).mulVecLin ≤ LinearMap.range X.mulVecLin) :
    ∃! A : Matrix κ κ F, W * X = X * A := by
  classical
  obtain ⟨A, hA⟩ := (range_mul_le_iff_exists_mul W X).mp hW
  refine ⟨A, hA, fun B hB ↦ ?_⟩
  ext i j
  have hcol : X *ᵥ (B *ᵥ Pi.single j 1) = X *ᵥ (A *ᵥ Pi.single j 1) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← hB, ← hA]
  have hvec := congr_fun (hX hcol) i
  simpa [mulVec_single] using hvec

/-! ### Spectral containment and shifted resolvent intertwining -/

/-- Stewart--Sun spectral inclusion: if `X.mulVec` is injective and `W * X = X * A`, then every
eigenvalue (spectral element) of `A` belongs to the spectrum of `W`. -/
theorem spectrum_subset_of_mul_eq_mul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι F} {X : Matrix ι κ F} {A : Matrix κ κ F}
    (hX : Function.Injective X.mulVec) (h : W * X = X * A) :
    spectrum F A ⊆ spectrum F W := by
  intro lam hlam
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hlam ⊢
  obtain ⟨v, hv0, hv⟩ := hlam
  refine ⟨X *ᵥ v, ?_, ?_⟩
  · intro hXv
    apply hv0
    apply hX
    simpa using hXv
  · rw [mulVec_mulVec, h, ← mulVec_mulVec, hv, mulVec_smul]

/-- Intertwining of shifted pencils `(1 - c • W) * X = X * (1 - c • A)` from `W * X = X * A`. -/
theorem one_sub_smul_mul_eq_mul_one_sub_smul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι F} {X : Matrix ι κ F} {A : Matrix κ κ F}
    (h : W * X = X * A) (c : F) :
    (1 - c • W) * X = X * (1 - c • A) := by
  calc
    (1 - c • W) * X = (1 : Matrix ι ι F) * X - (c • W) * X :=
      Matrix.sub_mul (1 : Matrix ι ι F) (c • W) X
    _ = X - c • (W * X) := by rw [Matrix.one_mul, Matrix.smul_mul]
    _ = X - c • (X * A) := by rw [h]
    _ = X * (1 : Matrix κ κ F) - X * (c • A) := by rw [Matrix.mul_one, Matrix.mul_smul]
    _ = X * (1 - c • A) := (Matrix.mul_sub X (1 : Matrix κ κ F) (c • A)).symm

/-- If `X.mulVec` is injective, `W * X = X * A`, and `1 - c • W` is a unit, then `1 - c • A` is
also a unit. -/
theorem isUnit_one_sub_smul_of_mul_eq_mul [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι F} {X : Matrix ι κ F} {A : Matrix κ κ F}
    (hX : Function.Injective X.mulVec) (h : W * X = X * A) (c : F)
    (hW : IsUnit (1 - c • W)) :
    IsUnit (1 - c • A) := by
  have hWdet : IsUnit (1 - c • W).det := hW.map Matrix.detMonoidHom
  have hinj : Function.Injective (1 - c • A).mulVec := by
    intro u v huv
    have h1 : (1 - c • A) *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    have h2 : (1 - c • W) *ᵥ (X *ᵥ (u - v)) = 0 := by
      rw [mulVec_mulVec, one_sub_smul_mul_eq_mul_one_sub_smul h c, ← mulVec_mulVec, h1, mulVec_zero]
    have h3 : X *ᵥ (u - v) = 0 := by
      have hmul := congr_arg ((1 - c • W)⁻¹ *ᵥ ·) h2
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hWdet, one_mulVec, mulVec_zero] at hmul
      exact hmul
    have h4 : u - v = 0 := by
      apply hX
      simpa using h3
    exact sub_eq_zero.mp h4
  exact isUnit_of_mulVec_injective hinj

/-- Resolvent intertwining: when `X.mulVec` is injective, `W * X = X * A`, and `1 - c • W` is a
unit, `(1 - c • W)⁻¹ * X = X * (1 - c • A)⁻¹`. -/
theorem inv_one_sub_smul_mul_eq_mul_inv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι F} {X : Matrix ι κ F} {A : Matrix κ κ F}
    (hX : Function.Injective X.mulVec) (h : W * X = X * A) (c : F)
    (hW : IsUnit (1 - c • W)) :
    (1 - c • W)⁻¹ * X = X * (1 - c • A)⁻¹ := by
  have hA : IsUnit (1 - c • A) := isUnit_one_sub_smul_of_mul_eq_mul hX h c hW
  have hWdet : IsUnit (1 - c • W).det := hW.map Matrix.detMonoidHom
  have hAdet : IsUnit (1 - c • A).det := hA.map Matrix.detMonoidHom
  have hinvW : (1 - c • W)⁻¹ * (1 - c • W) = 1 := Matrix.nonsing_inv_mul _ hWdet
  have hinvA : (1 - c • A) * (1 - c • A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAdet
  calc
    (1 - c • W)⁻¹ * X = (1 - c • W)⁻¹ * (X * ((1 - c • A) * (1 - c • A)⁻¹)) := by
      rw [hinvA, Matrix.mul_one]
    _ = ((1 - c • W)⁻¹ * (X * (1 - c • A))) * (1 - c • A)⁻¹ := by
      simp [Matrix.mul_assoc]
    _ = ((1 - c • W)⁻¹ * ((1 - c • W) * X)) * (1 - c • A)⁻¹ := by
      rw [one_sub_smul_mul_eq_mul_one_sub_smul h c]
    _ = (((1 - c • W)⁻¹ * (1 - c • W)) * X) * (1 - c • A)⁻¹ := by
      simp [Matrix.mul_assoc]
    _ = X * (1 - c • A)⁻¹ := by
      rw [hinvW, Matrix.one_mul]

/-- For `c ≠ 0` with `1 - c • W` invertible and `X` of full column rank, `range ((1 - c • W) * X)`
equals `range X` if and only if `range X` is `W`-invariant (`range (W * X) ≤ range X`). -/
theorem range_one_sub_smul_mul_eq_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    {W : Matrix ι ι F} {X : Matrix ι κ F}
    (hX : Function.Injective X.mulVec) {c : F} (hc : c ≠ 0)
    (hW : IsUnit (1 - c • W)) :
    LinearMap.range ((1 - c • W) * X).mulVecLin = LinearMap.range X.mulVecLin ↔
      LinearMap.range (W * X).mulVecLin ≤ LinearMap.range X.mulVecLin := by
  classical
  constructor
  · intro heq
    rintro _ ⟨v, rfl⟩
    have hv1 : X *ᵥ v ∈ LinearMap.range X.mulVecLin := ⟨v, rfl⟩
    have hv2 : ((1 - c • W) * X) *ᵥ v ∈ LinearMap.range X.mulVecLin := by
      rw [← heq]
      exact ⟨v, rfl⟩
    have hsub : c • ((W * X) *ᵥ v) ∈ LinearMap.range X.mulVecLin := by
      have hid : c • ((W * X) *ᵥ v) = X *ᵥ v - ((1 - c • W) * X) *ᵥ v := by
        have h1 : (1 - c • W) * X = X - c • (W * X) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
        rw [h1, sub_mulVec, smul_mulVec, sub_sub_cancel]
      rw [hid]
      exact Submodule.sub_mem _ hv1 hv2
    have hscaled := Submodule.smul_mem (LinearMap.range X.mulVecLin) c⁻¹ hsub
    rwa [inv_smul_smul₀ hc] at hscaled
  · intro hinv
    obtain ⟨A, hA⟩ := (range_mul_le_iff_exists_mul W X).mp hinv
    have hAunit : IsUnit (1 - c • A) := isUnit_one_sub_smul_of_mul_eq_mul hX hA c hW
    have hAdet : IsUnit (1 - c • A).det := hAunit.map Matrix.detMonoidHom
    rw [one_sub_smul_mul_eq_mul_one_sub_smul hA c]
    ext y
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(1 - c • A) *ᵥ v, by rw [← mulVec_mulVec]⟩
    · rintro ⟨u, rfl⟩
      refine ⟨(1 - c • A)⁻¹ *ᵥ u, ?_⟩
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAdet, Matrix.mul_one]

/-! ### Eigenvalue-annihilation bounds and right-invertible column splitting -/

/-- If `range (ω₁ • 1 - W) ≤ S` and `range (ω₂ • 1 - W) ≤ S` for a proper submodule `S < ⊤`, then
`ω₁ = ω₂`. -/
theorem eq_of_range_sub_smul_le [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι F) {S : Submodule F (ι → F)} (hS : S < ⊤) {ω₁ ω₂ : F}
    (h₁ : LinearMap.range (ω₁ • 1 - W).mulVecLin ≤ S)
    (h₂ : LinearMap.range (ω₂ • 1 - W).mulVecLin ≤ S) :
    ω₁ = ω₂ := by
  by_contra hne
  have hdiff : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  apply hS.not_ge
  intro v _
  have hv1 : (ω₁ • (1 : Matrix ι ι F) - W) *ᵥ v ∈ S := h₁ ⟨v, rfl⟩
  have hv2 : (ω₂ • (1 : Matrix ι ι F) - W) *ᵥ v ∈ S := h₂ ⟨v, rfl⟩
  have hsub : (ω₁ - ω₂) • v ∈ S := by
    have hid : (ω₁ - ω₂) • v =
        (ω₁ • (1 : Matrix ι ι F) - W) *ᵥ v - (ω₂ • (1 : Matrix ι ι F) - W) *ᵥ v := by
      simp [sub_mulVec, smul_mulVec, one_mulVec, sub_smul]
    rw [hid]
    exact Submodule.sub_mem S hv1 hv2
  have hscaled := Submodule.smul_mem S (ω₁ - ω₂)⁻¹ hsub
  rwa [inv_smul_smul₀ hdiff] at hscaled

/-- If `range (ω • 1 - W) ≤ range X` and `X.mulVec` is injective, then
`card ι - finrank F (ker (ω • 1 - W).mulVecLin) ≤ card κ`. -/
theorem card_sub_finrank_ker_le_of_range_sub_le [Fintype ι] [DecidableEq ι] [Fintype κ]
    {W : Matrix ι ι F} {X : Matrix ι κ F} (hX : Function.Injective X.mulVec) {ω : F}
    (h : LinearMap.range (ω • 1 - W).mulVecLin ≤ LinearMap.range X.mulVecLin) :
    Fintype.card ι - Module.finrank F (LinearMap.ker (ω • 1 - W).mulVecLin) ≤
      Fintype.card κ := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (ω • (1 : Matrix ι ι F) - W).mulVecLin
  rw [Module.finrank_pi] at hrk
  have hle : Module.finrank F (LinearMap.range (ω • (1 : Matrix ι ι F) - W).mulVecLin) ≤
      Fintype.card κ := by
    calc
      Module.finrank F (LinearMap.range (ω • (1 : Matrix ι ι F) - W).mulVecLin) ≤
          Module.finrank F (LinearMap.range X.mulVecLin) := Submodule.finrank_mono h
      _ = X.rank := rfl
      _ = Fintype.card κ := (rank_eq_card_iff_mulVec_injective X).mpr hX
  omega

private noncomputable def basisFromCompl {V : Type*} [AddCommGroup V] [Module F V]
    {S₀ S₁ : Submodule F V} (hCompl : IsCompl S₀ S₁)
    {r d : ℕ} (b₁ : Module.Basis (Fin r) F S₀) (b₂ : Module.Basis (Fin d) F S₁) :
    Module.Basis (Fin r ⊕ Fin d) F V := by
  refine Module.Basis.mk
    (v := Sum.elim (fun i ↦ (b₁ i : V)) (fun j ↦ (b₂ j : V))) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    have hmem₀ : (∑ i : Fin r, c (Sum.inl i) • (b₁ i : V)) ∈ S₀ :=
      Submodule.sum_mem S₀ fun i _ ↦ Submodule.smul_mem S₀ _ (b₁ i).2
    have hmem₁ : (∑ j : Fin d, c (Sum.inr j) • (b₂ j : V)) ∈ S₁ :=
      Submodule.sum_mem S₁ fun j _ ↦ Submodule.smul_mem S₁ _ (b₂ j).2
    have heq : (∑ i : Fin r, c (Sum.inl i) • (b₁ i : V)) =
        -(∑ j : Fin d, c (Sum.inr j) • (b₂ j : V)) := eq_neg_of_add_eq_zero_left hc
    have hbot : (∑ i : Fin r, c (Sum.inl i) • (b₁ i : V)) ∈ S₀ ⊓ S₁ := by
      refine ⟨hmem₀, ?_⟩
      rw [heq]
      exact Submodule.neg_mem S₁ hmem₁
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hbot
    have hbot₂ : (∑ j : Fin d, c (Sum.inr j) • (b₂ j : V)) = 0 := by
      rw [hbot, zero_add] at hc
      exact hc
    intro x
    cases x with
    | inl i =>
      have hsub : (∑ i' : Fin r, c (Sum.inl i') • b₁ i') = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hbot
      exact Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun i' ↦ c (Sum.inl i')) hsub i
    | inr j =>
      have hsub : (∑ j' : Fin d, c (Sum.inr j') • b₂ j') = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hbot₂
      exact Fintype.linearIndependent_iff.mp b₂.linearIndependent (fun j' ↦ c (Sum.inr j')) hsub j
  · intro v _
    have htop : v ∈ S₀ ⊔ S₁ := by
      rw [hCompl.sup_eq_top]
      trivial
    obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp htop
    have hv₀_span : v₀ ∈ Submodule.span F (Set.range (fun i ↦ (b₁ i : V))) := by
      have hmem : (⟨v₀, hv₀⟩ : S₀) ∈ Submodule.span F (Set.range b₁) := by
        rw [b₁.span_eq]
        trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem ⊢
      obtain ⟨f, hf⟩ := hmem
      refine ⟨f, ?_⟩
      have hval := congr_arg Subtype.val hf
      rw [Finsupp.sum, Submodule.coe_sum] at hval
      simpa [Finsupp.sum, Submodule.coe_smul] using hval
    have hv₁_span : v₁ ∈ Submodule.span F (Set.range (fun j ↦ (b₂ j : V))) := by
      have hmem : (⟨v₁, hv₁⟩ : S₁) ∈ Submodule.span F (Set.range b₂) := by
        rw [b₂.span_eq]
        trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem ⊢
      obtain ⟨f, hf⟩ := hmem
      refine ⟨f, ?_⟩
      have hval := congr_arg Subtype.val hf
      rw [Finsupp.sum, Submodule.coe_sum] at hval
      simpa [Finsupp.sum, Submodule.coe_smul] using hval
    refine Submodule.add_mem _ (Submodule.span_mono ?_ hv₀_span) (Submodule.span_mono ?_ hv₁_span)
    · rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨Sum.inr j, rfl⟩

/-- Right-invertible column basis alignment: given full-column-rank `X : Matrix ι κ F` and a
subspace `S ≤ range X` of dimension `r`, there exist an invertible right multiplier
`Q : (Matrix κ κ F)ˣ`, a column permutation `e : κ ≃ Fin r ⊕ Fin d` (`d = card κ - r`), and
matrices `X₁ : Matrix ι (Fin r) F` and `X₂ : Matrix ι (Fin d) F` such that `X₁.mulVec` is
injective, `range X₁ = S`, and `X * Q.val = (fromCols X₁ X₂).submatrix id e`. -/
theorem exists_units_mul_eq_fromCols_of_subspace_le [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ F) (hX : Function.Injective X.mulVec)
    (S : Submodule F (ι → F)) (hS : S ≤ LinearMap.range X.mulVecLin) :
    let r := Module.finrank F S
    let d := Fintype.card κ - r
    ∃ (Q : (Matrix κ κ F)ˣ) (X₁ : Matrix ι (Fin r) F) (X₂ : Matrix ι (Fin d) F)
      (e : κ ≃ Fin r ⊕ Fin d),
      Function.Injective X₁.mulVec ∧
      LinearMap.range X₁.mulVecLin = S ∧
      X * Q.val = (fromCols X₁ X₂).submatrix id e := by
  intro r d
  have hr_le : r ≤ Fintype.card κ := by
    calc
      r = Module.finrank F S := rfl
      _ ≤ Module.finrank F (LinearMap.range X.mulVecLin) := Submodule.finrank_mono hS
      _ = X.rank := rfl
      _ = Fintype.card κ := (rank_eq_card_iff_mulVec_injective X).mpr hX
  have hrd : r + d = Fintype.card κ := Nat.add_sub_of_le hr_le
  have he_card : Fintype.card κ = Fintype.card (Fin r ⊕ Fin d) := by
    simp [hrd]
  let e : κ ≃ Fin r ⊕ Fin d := Fintype.equivOfCardEq he_card
  let S₀ : Submodule F (κ → F) := S.comap X.mulVecLin
  have hS₀_map : S₀.map X.mulVecLin = S := by
    ext y
    simp only [Submodule.mem_map, S₀, Submodule.mem_comap, mulVecLin_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hy
      obtain ⟨v, rfl⟩ := hS hy
      exact ⟨v, hy, rfl⟩
  have hS₀_finrank : Module.finrank F S₀ = r := by
    have hinj : Function.Injective (X.mulVecLin.domRestrict S₀) := by
      intro ⟨u, _⟩ ⟨v, _⟩ huv
      exact Subtype.ext (hX huv)
    have hrange : LinearMap.range (X.mulVecLin.domRestrict S₀) = S := by
      rw [LinearMap.range_domRestrict, hS₀_map]
    calc
      Module.finrank F S₀ =
          Module.finrank F (LinearMap.range (X.mulVecLin.domRestrict S₀)) :=
        (LinearEquiv.ofInjective _ hinj).finrank_eq
      _ = Module.finrank F S := by rw [hrange]
      _ = r := rfl
  obtain ⟨S₁, hCompl⟩ := Submodule.exists_isCompl S₀
  have hS₁_finrank : Module.finrank F S₁ = d := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₀ S₁
    rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_pi,
      hS₀_finrank] at hsum
    omega
  let b₁ : Module.Basis (Fin r) F S₀ := Module.finBasisOfFinrankEq F S₀ hS₀_finrank
  let b₂ : Module.Basis (Fin d) F S₁ := Module.finBasisOfFinrankEq F S₁ hS₁_finrank
  let bSum : Module.Basis (Fin r ⊕ Fin d) F (κ → F) := basisFromCompl hCompl b₁ b₂
  let b : Module.Basis κ F (κ → F) := bSum.reindex e.symm
  let Qmat : Matrix κ κ F := Matrix.of fun i k ↦ b k i
  have hQmat_mulVec : ∀ k : κ, Qmat *ᵥ Pi.single k 1 = b k := by
    intro k
    ext i
    simp [Qmat, mulVec_single]
  have hQmat_inj : Function.Injective Qmat.mulVec := by
    intro u v huv
    have h1 : Qmat *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    have hrepr : u - v = ∑ k : κ, (u - v) k • Pi.single k 1 := by
      ext k
      simp [Pi.single_apply]
    rw [hrepr, mulVec_sum] at h1
    simp only [mulVec_smul, hQmat_mulVec] at h1
    have hzero := Fintype.linearIndependent_iff.mp b.linearIndependent (fun k ↦ (u - v) k) h1
    ext k
    exact sub_eq_zero.mp (hzero k)
  have hQmat_unit : IsUnit Qmat := isUnit_of_mulVec_injective hQmat_inj
  let Q : (Matrix κ κ F)ˣ := hQmat_unit.unit
  let X₁ : Matrix ι (Fin r) F := Matrix.of fun i j ↦ (X *ᵥ (b₁ j : κ → F)) i
  let X₂ : Matrix ι (Fin d) F := Matrix.of fun i j ↦ (X *ᵥ (b₂ j : κ → F)) i
  have hX₁_mulVec : ∀ c : Fin r → F, X₁ *ᵥ c = X *ᵥ (∑ j : Fin r, c j • (b₁ j : κ → F)) := by
    intro c
    ext i
    simp only [X₁, mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨Q, X₁, X₂, e, ?_, ?_, ?_⟩
  · intro c₁ c₂ hc
    have h1 : X₁ *ᵥ (c₁ - c₂) = 0 := by
      rw [mulVec_sub, hc, sub_self]
    rw [hX₁_mulVec] at h1
    have h2 : (∑ j : Fin r, (c₁ - c₂) j • (b₁ j : κ → F)) = 0 := by
      apply hX
      simpa using h1
    have h3 : (∑ j : Fin r, (c₁ - c₂) j • b₁ j) = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h2
    have hzero := Fintype.linearIndependent_iff.mp b₁.linearIndependent (fun j ↦ (c₁ - c₂) j) h3
    ext j
    exact sub_eq_zero.mp (hzero j)
  · ext y
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      rw [hX₁_mulVec, ← hS₀_map]
      refine ⟨∑ j : Fin r, c j • (b₁ j : κ → F), ?_, rfl⟩
      exact Submodule.sum_mem S₀ fun j _ ↦ Submodule.smul_mem S₀ _ (b₁ j).2
    · intro hy
      rw [← hS₀_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      refine ⟨b₁.repr ⟨v, hv⟩, ?_⟩
      rw [hX₁_mulVec]
      congr 1
      have hsum : ∑ j : Fin r, b₁.repr ⟨v, hv⟩ j • b₁ j = ⟨v, hv⟩ := b₁.sum_repr ⟨v, hv⟩
      have hval := congr_arg Subtype.val hsum
      rw [Submodule.coe_sum] at hval
      simpa [Submodule.coe_smul] using hval
  · ext i k
    have hcol : (X * Q.val) *ᵥ Pi.single k 1 = X *ᵥ b k := by
      rw [← mulVec_mulVec]
      congr 1
      exact hQmat_mulVec k
    have hcol_i := congr_fun hcol i
    have hleft : (X * Q.val) i k = (X *ᵥ b k) i := by
      simpa [mulVec_single] using hcol_i
    rw [hleft]
    simp only [submatrix_apply, id_eq, b, Module.Basis.reindex_apply, Equiv.symm_symm]
    cases hek : e k with
    | inl j =>
      simp [bSum, basisFromCompl, fromCols_apply_inl, X₁]
    | inr j =>
      simp [bSum, basisFromCompl, fromCols_apply_inr, X₂]

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for right-invertible column alignment: a full-column-rank
`3 × 2` rational matrix `X` and a `1`-dimensional subspace `S ≤ range X` not spanned by any
subset of columns of `X`, together with `(Q, X₁, X₂, e)` satisfying `X * Q.val = [X₁ | X₂] ∘ e`. -/
theorem exists_subspace_not_column_span_witness :
    ∃ (X : Matrix (Fin 3) (Fin 2) ℚ) (S : Submodule ℚ (Fin 3 → ℚ))
      (Q : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) (X₁ : Matrix (Fin 3) (Fin 1) ℚ)
      (X₂ : Matrix (Fin 3) (Fin 1) ℚ) (e : Fin 2 ≃ Fin 1 ⊕ Fin 1),
      Function.Injective X.mulVec ∧
      S ≤ LinearMap.range X.mulVecLin ∧
      (∀ J : Set (Fin 2), Submodule.span ℚ ((fun j i ↦ X i j) '' J) ≠ S) ∧
      Function.Injective X₁.mulVec ∧
      LinearMap.range X₁.mulVecLin = S ∧
      X * Q.val = (fromCols X₁ X₂).submatrix id e := by
  let X : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 0, 0]
  let w : Fin 3 → ℚ := ![1, 1, 0]
  let S : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {w}
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congr_fun huv 0
    have h1 := congr_fun huv 1
    simp [X, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext j
    fin_cases j <;> simp [h0, h1]
  have hS : S ≤ LinearMap.range X.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨![1, 1], ?_⟩
    ext i
    fin_cases i <;> simp [X, w, mulVec, dotProduct, Fin.sum_univ_two]
  have hnot_col : ∀ J : Set (Fin 2), Submodule.span ℚ ((fun j i ↦ X i j) '' J) ≠ S := by
    intro J hEq
    have hmem_S : ∀ z ∈ S, z 0 = z 1 := by
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      simp [w]
    by_cases h0 : (0 : Fin 2) ∈ J
    · have hcol0 : (fun i ↦ X i 0) ∈ S := by
        rw [← hEq]
        exact Submodule.subset_span ⟨0, h0, rfl⟩
      have h01 := hmem_S _ hcol0
      simp [X] at h01
    · by_cases h1 : (1 : Fin 2) ∈ J
      · have hcol1 : (fun i ↦ X i 1) ∈ S := by
          rw [← hEq]
          exact Submodule.subset_span ⟨1, h1, rfl⟩
        have h01 := hmem_S _ hcol1
        simp [X] at h01
      · have hJ : J = ∅ := by
          ext j
          fin_cases j <;> simp [h0, h1]
        have hw : w ∈ S := Submodule.subset_span (Set.mem_singleton w)
        rw [← hEq, hJ, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hw
        have hw0 := congr_fun hw 0
        simp [w] at hw0
  have hfinrank : Module.finrank ℚ S = 1 := by
    refine finrank_span_singleton ?_
    intro hw0
    have := congr_fun hw0 0
    simp [w] at this
  have hd : Fintype.card (Fin 2) - Module.finrank ℚ S = 1 := by
    simp [hfinrank]
  obtain ⟨Q, X₁, X₂, e, hX₁, hrange, hsplit⟩ :=
    exists_units_mul_eq_fromCols_of_subspace_le X hX S hS
  let e₁ : Fin 1 ≃ Fin (Module.finrank ℚ S) := finCongr hfinrank.symm
  let e₂ : Fin 1 ≃ Fin (Fintype.card (Fin 2) - Module.finrank ℚ S) := finCongr hd.symm
  let X₁' : Matrix (Fin 3) (Fin 1) ℚ := X₁.submatrix id e₁
  let X₂' : Matrix (Fin 3) (Fin 1) ℚ := X₂.submatrix id e₂
  let e' : Fin 2 ≃ Fin 1 ⊕ Fin 1 := e.trans (Equiv.sumCongr e₁.symm e₂.symm)
  have hX₁'_mulVec : ∀ c : Fin 1 → ℚ, X₁' *ᵥ c = X₁ *ᵥ (c ∘ e₁.symm) := by
    intro c
    ext i
    simp only [X₁', mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
    rw [← e₁.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  refine ⟨X, S, Q, X₁', X₂', e', hX, hS, hnot_col, ?_, ?_, ?_⟩
  · intro u v huv
    rw [hX₁'_mulVec, hX₁'_mulVec] at huv
    have heq := hX₁ huv
    ext j
    simpa using congr_fun heq (e₁ j)
  · ext y
    simp only [LinearMap.mem_range, mulVecLin_apply]
    rw [← hrange]
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c ∘ e₁.symm, (hX₁'_mulVec c).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c ∘ e₁, ?_⟩
      rw [hX₁'_mulVec]
      congr 1
  · ext i j
    have hij := congr_fun (congr_fun hsplit i) j
    rw [hij]
    simp only [submatrix_apply, id_eq, e', Equiv.trans_apply]
    cases e j with
    | inl k => simp [fromCols_apply_inl, X₁']
    | inr k => simp [fromCols_apply_inr, X₂']

/-- Concrete witness of an invariant subspace `W * X = X * A` with strict spectral inclusion
`spectrum ℚ A ⊂ spectrum ℚ W` (`{2, 3} ⊂ {2, 3, 5}`). -/
theorem exists_invariant_subspace_spectrum_witness :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℚ) (X : Matrix (Fin 3) (Fin 2) ℚ)
      (A : Matrix (Fin 2) (Fin 2) ℚ),
      Function.Injective X.mulVec ∧
      W * X = X * A ∧
      spectrum ℚ A ⊆ spectrum ℚ W ∧
      (2 : ℚ) ∈ spectrum ℚ A ∧
      (3 : ℚ) ∈ spectrum ℚ A ∧
      (5 : ℚ) ∈ spectrum ℚ W ∧
      (5 : ℚ) ∉ spectrum ℚ A := by
  let W : Matrix (Fin 3) (Fin 3) ℚ := !![2, 1, 0; 0, 3, 0; 0, 0, 5]
  let X : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 0, 0]
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 0, 3]
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congr_fun huv 0
    have h1 := congr_fun huv 1
    simp [X, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext j
    fin_cases j <;> simp [h0, h1]
  have hWX : W * X = X * A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, X, A]
  have hspec2 : (2 : ℚ) ∈ spectrum ℚ A := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp at this
    · ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hspec3 : (3 : ℚ) ∈ spectrum ℚ A := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 1], ?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp at this
    · ext i
      fin_cases i
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hspec5W : (5 : ℚ) ∈ spectrum ℚ W := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![0, 0, 1], ?_, ?_⟩
    · intro h0
      have := congr_fun h0 2
      simp at this
    · ext i
      fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_three]
  have hnot5A : (5 : ℚ) ∉ spectrum ℚ A := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    rintro ⟨v, hv0, hv⟩
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp [A, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hv1 : v 1 = 0 := by linarith
    have hv0' : v 0 = 0 := by linarith
    apply hv0
    ext j
    fin_cases j <;> simp [hv0', hv1]
  exact ⟨W, X, A, hX, hWX, spectrum_subset_of_mul_eq_mul hX hWX, hspec2, hspec3, hspec5W, hnot5A⟩

end Matrix
