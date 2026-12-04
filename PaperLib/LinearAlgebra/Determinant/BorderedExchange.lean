module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.FittingIdeal.Matrix

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Bordered-Minor Exchange Lemma and Rank-Drop Criteria

This module develops the indexed bordered `(r + 1) × (r + 1)` minor `Matrix.borderedMinorEntry`
for arbitrary rectangular matrices `M : Matrix m n R` over a commutative ring `R`, together with
the universal bordered-minor exchange lemma and row-deletion / hyperplane-deletion rank-drop
criteria used in determinantal and polar-variety geometry.

## Main declarations

* `Matrix.borderedMinorEntry`, `Matrix.borderedMinorEntry_def`, `Matrix.borderedMinorEntry_apply`,
  `Matrix.map_borderedMinorEntry`, `Matrix.borderedMinorEntry_transpose`,
  `Matrix.borderedMinorEntry_eq_zero_of_mem_range_row`,
  `Matrix.borderedMinorEntry_eq_zero_of_mem_range_col`,
  `Matrix.borderedMinorEntry_fromBlocks_eq_borderedMinor`,
  `Matrix.borderedMinorEntry_eq_det_mul_sub_sum_adjugate`
* `Matrix.minorsIdeal_range_eq_span_borderedMinorEntry_of_isUnit`,
  `Matrix.minorsIdeal_range_map_localizationAway_eq_span_borderedMinorEntry`,
  `Matrix.exists_det_pow_mul_det_submatrix_mem_span_borderedMinorEntry`,
  `Matrix.minorsIdeal_range_eq_span_borderedMinorEntry_last_of_isUnit`,
  `Matrix.minorsIdeal_range_map_localizationAway_eq_span_borderedMinorEntry_last`,
  `Matrix.rank_le_iff_forall_borderedMinorEntry_eq_zero`,
  `Matrix.rank_le_iff_forall_borderedMinorEntry_last_eq_zero`
* `Matrix.rank_submatrix_row_le`, `Matrix.minorsIdeal_range_submatrix_row_le`,
  `Matrix.rank_fromRows_lt_iff_forall_succAbove`,
  `Matrix.inf_span_succAbove_ne_bot_of_two_le_finrank_inf`,
  `Matrix.exists_inf_span_succAbove_eq_bot_of_finrank_inf_eq_one`
* `Matrix.exists_borderedMinorEntry_ne_zero`,
  `Matrix.exists_rank_le_and_borderedMinorEntry_zero_rat`,
  `Matrix.exists_rank_gt_and_borderedMinorEntry_ne_zero_rat`,
  `Matrix.exists_fromRows_rank_drop_and_preserve_rat`
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Indexed bordered `(r + 1) × (r + 1)` minors -/

section BorderedMinorEntry

variable {m n R : Type*} [CommRing R]

/-- The `(r + 1) × (r + 1)` minor of `M : Matrix m n R` obtained by bordering the `r × r`
submatrix indexed by `(ρ, γ)` with row `i : m` and column `j : n`. -/
def borderedMinorEntry {r : ℕ} (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n)
    (i : m) (j : n) : R :=
  (M.submatrix (Fin.snoc ρ i) (Fin.snoc γ j)).det

/-- Definitional equation for `Matrix.borderedMinorEntry`. -/
theorem borderedMinorEntry_def {r : ℕ} (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n)
    (i : m) (j : n) :
    M.borderedMinorEntry ρ γ i j = (M.submatrix (Fin.snoc ρ i) (Fin.snoc γ j)).det := rfl

/-- Evaluation formula for `Matrix.borderedMinorEntry`. -/
@[simp, grind =]
theorem borderedMinorEntry_apply {r : ℕ} (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n)
    (i : m) (j : n) :
    M.borderedMinorEntry ρ γ i j = (M.submatrix (Fin.snoc ρ i) (Fin.snoc γ j)).det := rfl

/-- Ring-homomorphism naturality of `Matrix.borderedMinorEntry`. -/
@[grind =]
theorem map_borderedMinorEntry {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ}
    (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n) (i : m) (j : n) :
    f (M.borderedMinorEntry ρ γ i j) = (M.map f).borderedMinorEntry ρ γ i j := by
  rw [borderedMinorEntry_apply, borderedMinorEntry_apply, f.map_det]; congr 1

/-- Transposing `M` swaps the row and column pivot tuples and the bordering indices. -/
@[grind =]
theorem borderedMinorEntry_transpose {r : ℕ} (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n)
    (i : m) (j : n) :
    Mᵀ.borderedMinorEntry γ ρ j i = M.borderedMinorEntry ρ γ i j := by
  rw [borderedMinorEntry_apply, borderedMinorEntry_apply, ← det_transpose, transpose_submatrix,
    transpose_transpose]

/-- If the bordering row `i` already appears in `ρ`, the bordered minor vanishes. -/
theorem borderedMinorEntry_eq_zero_of_mem_range_row {r : ℕ} (M : Matrix m n R)
    (ρ : Fin r → m) (γ : Fin r → n) {i : m} (hi : i ∈ Set.range ρ) (j : n) :
    M.borderedMinorEntry ρ γ i j = 0 := by
  obtain ⟨k, rfl⟩ := hi
  rw [borderedMinorEntry_apply]
  refine det_zero_of_row_eq (i := k.castSucc) (j := Fin.last r) (Fin.castSucc_lt_last k).ne ?_
  ext s; simp [submatrix_apply]

/-- If the bordering column `j` already appears in `γ`, the bordered minor vanishes. -/
theorem borderedMinorEntry_eq_zero_of_mem_range_col {r : ℕ} (M : Matrix m n R)
    (ρ : Fin r → m) (γ : Fin r → n) (i : m) {j : n} (hj : j ∈ Set.range γ) :
    M.borderedMinorEntry ρ γ i j = 0 := by
  rw [← borderedMinorEntry_transpose]
  exact Mᵀ.borderedMinorEntry_eq_zero_of_mem_range_row γ ρ hj i

/-- On a block-partitioned matrix `fromBlocks A B C D`, bordering the top-left `p × p` pivot block
`A` with row `Sum.inr i` and column `Sum.inr j` agrees with `Matrix.borderedMinor A B C D i j`. -/
theorem borderedMinorEntry_fromBlocks_eq_borderedMinor {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) R) (B : Matrix (Fin p) (Fin q) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin q) R) (i j : Fin q) :
    (fromBlocks A B C D).borderedMinorEntry Sum.inl Sum.inl (Sum.inr i) (Sum.inr j) =
      borderedMinor A B C D i j := by
  rw [borderedMinorEntry_apply, borderedMinor_apply]
  have hcast (a : Fin p) : Fin.castAdd 1 a = a.castSucc := rfl
  have hnat : Fin.natAdd p (0 : Fin 1) = Fin.last p := by ext; simp
  have hsub :
      fromBlocks A (of fun r (_ : Fin 1) ↦ B r j) (of fun (_ : Fin 1) s ↦ C i s)
        (of fun (_ _ : Fin 1) ↦ D i j) =
      ((fromBlocks A B C D).submatrix (Fin.snoc Sum.inl (Sum.inr i))
        (Fin.snoc Sum.inl (Sum.inr j))).submatrix finSumFinEquiv finSumFinEquiv := by
    ext (a | a) (b | b)
    · simp [finSumFinEquiv_apply_left, hcast]
    · rw [Subsingleton.elim b 0]
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hnat]
    · rw [Subsingleton.elim a 0]
      simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hnat]
    · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [finSumFinEquiv_apply_right, hnat]
  rw [hsub, det_submatrix_equiv_self]

/-- **Cleared Schur-complement adjugate expansion** for `Matrix.borderedMinorEntry`: for any
`M : Matrix m n R`, pivot `r`-tuples `(ρ, γ)`, and bordering indices `(i, j)`,
`borderedMinorEntry M ρ γ i j = (M.submatrix ρ γ).det * M i j -
∑ a, ∑ b, M i (γ b) * (M.submatrix ρ γ).adjugate b a * M (ρ a) j`. -/
theorem borderedMinorEntry_eq_det_mul_sub_sum_adjugate {r : ℕ} (M : Matrix m n R)
    (ρ : Fin r → m) (γ : Fin r → n) (i : m) (j : n) :
    M.borderedMinorEntry ρ γ i j =
      (M.submatrix ρ γ).det * M i j -
        ∑ a : Fin r, ∑ b : Fin r,
          M i (γ b) * (M.submatrix ρ γ).adjugate b a * M (ρ a) j := by
  set A : Matrix (Fin r) (Fin r) R := M.submatrix ρ γ
  set B : Matrix (Fin r) (Fin 1) R := of fun a _ ↦ M (ρ a) j
  set C : Matrix (Fin 1) (Fin r) R := of fun _ b ↦ M i (γ b)
  set D : Matrix (Fin 1) (Fin 1) R := of fun _ _ ↦ M i j
  have hbm : M.borderedMinorEntry ρ γ i j = borderedMinor A B C D 0 0 := by
    rw [← borderedMinorEntry_fromBlocks_eq_borderedMinor A B C D 0 0,
      borderedMinorEntry_apply, borderedMinorEntry_apply]
    congr 1; ext u v
    refine Fin.lastCases ?_ (fun a ↦ ?_) u <;> refine Fin.lastCases ?_ (fun b ↦ ?_) v <;>
      simp [A, B, C, D]
  rw [hbm, borderedMinor_eq_smul_sub_mul_adjugate_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_mul, A, B, C, D, of_apply]

end BorderedMinorEntry

/-! ### 2. The bordered-minor exchange lemma and field rank criteria -/

section ExchangeLemma

variable {m n R : Type*} [CommRing R]

private theorem schur_eliminated_matrix_mul_eq {r : ℕ} (M : Matrix m n R)
    (ρ : Fin r → m) (γ : Fin r → n) {u : Rˣ}
    (hu : (M.submatrix ρ γ).det = (u : R)) (i : m) (j : n) :
    M i j =
      (↑u⁻¹ : R) * M.borderedMinorEntry ρ γ i j +
        ∑ a : Fin r, ∑ b : Fin r,
          (↑u⁻¹ : R) * M i (γ b) * (M.submatrix ρ γ).adjugate b a * M (ρ a) j := by
  have hexp := M.borderedMinorEntry_eq_det_mul_sub_sum_adjugate ρ γ i j
  rw [hu] at hexp
  have h1 : (↑u⁻¹ : R) * M.borderedMinorEntry ρ γ i j =
      M i j - (↑u⁻¹ : R) * ∑ a : Fin r, ∑ b : Fin r,
        M i (γ b) * (M.submatrix ρ γ).adjugate b a * M (ρ a) j := by
    rw [hexp, mul_sub, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h1, Finset.mul_sum, show ∑ a : Fin r, (↑u⁻¹ : R) * ∑ b : Fin r,
      M i (γ b) * (M.submatrix ρ γ).adjugate b a * M (ρ a) j =
      ∑ a : Fin r, ∑ b : Fin r,
        (↑u⁻¹ : R) * M i (γ b) * (M.submatrix ρ γ).adjugate b a * M (ρ a) j from
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring, sub_add_cancel]

private theorem det_submatrix_mem_span_borderedMinorEntry_of_isUnit {r : ℕ}
    (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n)
    (hdet : IsUnit (M.submatrix ρ γ).det) (ρ' : Fin (r + 1) → m) (γ' : Fin (r + 1) → n) :
    (M.submatrix ρ' γ').det ∈
      Ideal.span (Set.range fun p : m × n ↦ M.borderedMinorEntry ρ γ p.1 p.2) := by
  set I : Ideal R := Ideal.span (Set.range fun p : m × n ↦ M.borderedMinorEntry ρ γ p.1 p.2)
  obtain ⟨u, hu⟩ := hdet
  set E : Fin (r + 1) → (Fin (r + 1) → R) :=
    fun x y ↦ (↑u⁻¹ : R) * M.borderedMinorEntry ρ γ (ρ' x) (γ' y)
  set U : Fin (r + 1) → Fin r → R :=
    fun x a ↦ ∑ b : Fin r, (↑u⁻¹ : R) * M (ρ' x) (γ b) * (M.submatrix ρ γ).adjugate b a
  set V : Fin r → (Fin (r + 1) → R) := fun a y ↦ M (ρ a) (γ' y)
  set rows : Fin (r + 1) → (Fin (r + 1) → R) := fun x y ↦ M (ρ' x) (γ' y)
  have hrow (x : Fin (r + 1)) : rows x = E x + ∑ a : Fin r, U x a • V a := funext fun y ↦ by
    simpa only [rows, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E, U, V,
      Finset.sum_mul] using schur_eliminated_matrix_mul_eq M ρ γ hu.symm (ρ' x) (γ' y)
  let T : Set (Fin (r + 1) → R) := Set.range E ∪ Set.range V
  have hmemT (x : Fin (r + 1)) : rows x ∈ Submodule.span R T := by
    rw [hrow x]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_union_left _ ⟨x, rfl⟩))
      (Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_right _ ⟨a, rfl⟩)))
  have hspan : (Matrix.detRowAlternating (R := R) (n := Fin (r + 1))).toMultilinearMap rows ∈
      Submodule.span R
        ((Matrix.detRowAlternating (R := R) (n := Fin (r + 1))).toMultilinearMap ''
          Set.pi Set.univ fun _ : Fin (r + 1) ↦ T) :=
    (Matrix.detRowAlternating (R := R) (n := Fin (r + 1))).toMultilinearMap.map_mem_span_image_pi
      (fun _ ↦ T) hmemT
  refine Submodule.span_le.2 ?_ hspan
  rintro _ ⟨w, hw, rfl⟩
  change (Matrix.of w).det ∈ I
  by_cases hE : ∃ x : Fin (r + 1), w x ∈ Set.range E
  · obtain ⟨x, x₀, hx₀⟩ := hE
    rw [Matrix.det_succ_row _ x]
    refine Submodule.sum_mem I fun y _ ↦ ?_
    have hxy : (Matrix.of w) x y ∈ I := by
      change w x y ∈ I; rw [← hx₀]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(ρ' x₀, γ' y), rfl⟩)
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hxy)
  · push Not at hE
    choose f hf using fun x : Fin (r + 1) ↦ (hw x trivial).resolve_left (hE x)
    have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
      have hcard := Fintype.card_le_of_injective f hinj; simp at hcard
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    obtain ⟨x₁, x₂, hfeq, hne⟩ := hnotinj
    have hroweq : (Matrix.of w) x₁ = (Matrix.of w) x₂ := by
      change w x₁ = w x₂; rw [← hf x₁, ← hf x₂, hfeq]
    rw [Matrix.det_zero_of_row_eq hne hroweq]
    exact I.zero_mem

private theorem det_map_submatrix {S : Type*} [CommRing S] (f : R →+* S) {k : ℕ}
    (M : Matrix m n R) (ρ : Fin k → m) (γ : Fin k → n) :
    ((M.map f).submatrix ρ γ).det = f (M.submatrix ρ γ).det := by
  rw [f.map_det]; congr 1

private theorem map_span_borderedMinorEntry {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ}
    (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n) :
    (Ideal.span (Set.range fun p : m × n ↦ M.borderedMinorEntry ρ γ p.1 p.2)).map f =
      Ideal.span (Set.range fun p : m × n ↦ (M.map f).borderedMinorEntry ρ γ p.1 p.2) := by
  rw [Ideal.map_span]
  congr 1; ext s
  simp only [Set.mem_image, Set.mem_range, Prod.exists, ← map_borderedMinorEntry f]
  constructor
  · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩; exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩; exact ⟨_, ⟨i, j, rfl⟩, rfl⟩

/-- **Bordered-minor exchange lemma (unit-pivot form).** If an `r × r` submatrix `M.submatrix ρ γ`
has unit determinant in `R`, then `(LinearMap.range M.mulVecLin).minorsIdeal (r + 1)` equals the
ideal generated by all `(r + 1) × (r + 1)` minors bordering `(ρ, γ)`. -/
theorem minorsIdeal_range_eq_span_borderedMinorEntry_of_isUnit [Finite m] [Fintype n] {r : ℕ}
    (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n)
    (hdet : IsUnit (M.submatrix ρ γ).det) :
    (LinearMap.range M.mulVecLin).minorsIdeal (r + 1) =
      Ideal.span (Set.range fun p : m × n ↦ M.borderedMinorEntry ρ γ p.1 p.2) := by
  rw [M.minorsIdeal_range_eq_span_det_submatrix (r + 1)]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨ρ', γ'⟩, rfl⟩
    exact det_submatrix_mem_span_borderedMinorEntry_of_isUnit M ρ γ hdet ρ' γ'
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Ideal.subset_span ⟨(Fin.snoc ρ i, Fin.snoc γ j), rfl⟩

/-- **Bordered-minor exchange lemma (localization away from the pivot minor).** For any commutative
ring `R` and any `r × r` submatrix `M.submatrix ρ γ`, after localizing away from
`d := (M.submatrix ρ γ).det`, the extended `(r + 1)`-minors ideal equals the extension of the ideal
generated by the bordered minors `M.borderedMinorEntry ρ γ i j`. -/
theorem minorsIdeal_range_map_localizationAway_eq_span_borderedMinorEntry
    [Finite m] [Fintype n] {r : ℕ} (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n) :
    let S := Localization.Away (M.submatrix ρ γ).det
    ((LinearMap.range M.mulVecLin).minorsIdeal (r + 1)).map (algebraMap R S) =
      (Ideal.span (Set.range fun p : m × n ↦ M.borderedMinorEntry ρ γ p.1 p.2)).map
        (algebraMap R S) := by
  intro S
  set f : R →+* S := algebraMap R S
  have hunit : IsUnit ((M.map f).submatrix ρ γ).det := by
    rw [det_map_submatrix]
    exact IsLocalization.Away.algebraMap_isUnit (M.submatrix ρ γ).det
  have hmap_minors :
      ((LinearMap.range M.mulVecLin).minorsIdeal (r + 1)).map f =
        (LinearMap.range (M.map f).mulVecLin).minorsIdeal (r + 1) := by
    rw [M.minorsIdeal_range_eq_span_det_submatrix (r + 1),
      (M.map f).minorsIdeal_range_eq_span_det_submatrix (r + 1), Ideal.map_span]
    congr 1; ext s
    simp only [Set.mem_image, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨_, ⟨ρ', γ', rfl⟩, rfl⟩; exact ⟨ρ', γ', det_map_submatrix f M ρ' γ'⟩
    · rintro ⟨ρ', γ', rfl⟩
      exact ⟨(M.submatrix ρ' γ').det, ⟨ρ', γ', rfl⟩, (det_map_submatrix f M ρ' γ').symm⟩
  rw [hmap_minors, map_span_borderedMinorEntry]
  exact (M.map f).minorsIdeal_range_eq_span_borderedMinorEntry_of_isUnit ρ γ hunit

/-- **Universal clearing corollary over any commutative ring `R`.** For every `(r + 1) × (r + 1)`
submatrix `M.submatrix ρ' γ'`, some power of the pivot minor `(M.submatrix ρ γ).det` multiplies
`(M.submatrix ρ' γ').det` into the ideal generated by the bordered minors
`M.borderedMinorEntry ρ γ i j`. -/
theorem exists_det_pow_mul_det_submatrix_mem_span_borderedMinorEntry {r : ℕ}
    (M : Matrix m n R) (ρ : Fin r → m) (γ : Fin r → n)
    (ρ' : Fin (r + 1) → m) (γ' : Fin (r + 1) → n) :
    ∃ k : ℕ, (M.submatrix ρ γ).det ^ k * (M.submatrix ρ' γ').det ∈
      Ideal.span (Set.range fun p : m × n ↦ M.borderedMinorEntry ρ γ p.1 p.2) := by
  set d : R := (M.submatrix ρ γ).det
  set S := Localization.Away d
  set f : R →+* S := algebraMap R S
  have hunit : IsUnit ((M.map f).submatrix ρ γ).det := by
    rw [det_map_submatrix]
    exact IsLocalization.Away.algebraMap_isUnit d
  have hmem : ((M.map f).submatrix ρ' γ').det ∈
      Ideal.span (Set.range fun p : m × n ↦ (M.map f).borderedMinorEntry ρ γ p.1 p.2) :=
    det_submatrix_mem_span_borderedMinorEntry_of_isUnit (M.map f) ρ γ hunit ρ' γ'
  rw [← map_span_borderedMinorEntry f M ρ γ, det_map_submatrix,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers d)] at hmem
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hmem
  exact ⟨k, hk⟩

private theorem span_borderedMinorEntry_castSucc_eq_span_last {r : ℕ}
    (M : Matrix (Fin (r + 1)) n R) (γ : Fin r → n) :
    Ideal.span (Set.range fun p : Fin (r + 1) × n ↦
        M.borderedMinorEntry Fin.castSucc γ p.1 p.2) =
      Ideal.span (Set.range fun j : n ↦
        M.borderedMinorEntry Fin.castSucc γ (Fin.last r) j) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    refine Fin.lastCases (Ideal.subset_span ⟨j, rfl⟩) (fun a ↦ ?_) i
    rw [M.borderedMinorEntry_eq_zero_of_mem_range_row Fin.castSucc γ ⟨a, rfl⟩ j]
    exact Ideal.zero_mem _
  · rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨(Fin.last r, j), rfl⟩

/-- **One-extra-row unit-pivot exchange lemma.** When `M : Matrix (Fin (r + 1)) n R` has a unit
`r × r` minor on the first `r` rows `Fin.castSucc` and columns `γ`, the `(r + 1)`-minors ideal is
generated by the last-row bordered minors `M.borderedMinorEntry Fin.castSucc γ (Fin.last r) j`. -/
theorem minorsIdeal_range_eq_span_borderedMinorEntry_last_of_isUnit [Fintype n] {r : ℕ}
    (M : Matrix (Fin (r + 1)) n R) (γ : Fin r → n)
    (hdet : IsUnit (M.submatrix Fin.castSucc γ).det) :
    (LinearMap.range M.mulVecLin).minorsIdeal (r + 1) =
      Ideal.span (Set.range fun j : n ↦ M.borderedMinorEntry Fin.castSucc γ (Fin.last r) j) := by
  rw [M.minorsIdeal_range_eq_span_borderedMinorEntry_of_isUnit Fin.castSucc γ hdet,
    span_borderedMinorEntry_castSucc_eq_span_last]

/-- **One-extra-row localization exchange lemma.** For `M : Matrix (Fin (r + 1)) n R` and
`γ : Fin r → n`, localizing away from `(M.submatrix Fin.castSucc γ).det` identifies the
`(r + 1)`-minors ideal with the ideal generated by the last-row bordered minors
`M.borderedMinorEntry Fin.castSucc γ (Fin.last r) j`. -/
theorem minorsIdeal_range_map_localizationAway_eq_span_borderedMinorEntry_last
    [Fintype n] {r : ℕ} (M : Matrix (Fin (r + 1)) n R) (γ : Fin r → n) :
    let S := Localization.Away (M.submatrix Fin.castSucc γ).det
    ((LinearMap.range M.mulVecLin).minorsIdeal (r + 1)).map (algebraMap R S) =
      (Ideal.span (Set.range fun j : n ↦
        M.borderedMinorEntry Fin.castSucc γ (Fin.last r) j)).map (algebraMap R S) := by
  intro S
  rw [M.minorsIdeal_range_map_localizationAway_eq_span_borderedMinorEntry Fin.castSucc γ,
    span_borderedMinorEntry_castSucc_eq_span_last]

end ExchangeLemma

section FieldRankCriterion

variable {m n K : Type*} [Field K]

/-- **Bordered-minor rank criterion over a field.** If `M : Matrix m n K` has a nonsingular `r × r`
submatrix `M.submatrix ρ γ`, then `M.rank ≤ r` if and only if every `(r + 1) × (r + 1)` minor
bordering `(ρ, γ)` vanishes. -/
theorem rank_le_iff_forall_borderedMinorEntry_eq_zero [Finite m] [Fintype n] {r : ℕ}
    (M : Matrix m n K) (ρ : Fin r → m) (γ : Fin r → n)
    (hdet : (M.submatrix ρ γ).det ≠ 0) :
    M.rank ≤ r ↔ ∀ (i : m) (j : n), M.borderedMinorEntry ρ γ i j = 0 := by
  have hlt : M.rank ≤ r ↔ M.rank < r + 1 := Nat.lt_succ_iff.symm
  rw [hlt, Matrix.rank, ← Submodule.minorsIdeal_eq_bot_iff_finrank_lt,
    M.minorsIdeal_range_eq_span_borderedMinorEntry_of_isUnit ρ γ (isUnit_iff_ne_zero.mpr hdet),
    Ideal.span_eq_bot]
  constructor
  · intro h i j; exact h _ ⟨(i, j), rfl⟩
  · rintro h _ ⟨⟨i, j⟩, rfl⟩; exact h i j

/-- **One-extra-row bordered-minor rank criterion over a field.** If `M : Matrix (Fin (r + 1)) n K`
has a nonsingular `r × r` submatrix on the first `r` rows `Fin.castSucc` and columns `γ`, then
`M.rank ≤ r` if and only if every last-row bordered minor vanishes. -/
theorem rank_le_iff_forall_borderedMinorEntry_last_eq_zero [Fintype n] {r : ℕ}
    (M : Matrix (Fin (r + 1)) n K) (γ : Fin r → n)
    (hdet : (M.submatrix Fin.castSucc γ).det ≠ 0) :
    M.rank ≤ r ↔ ∀ j : n, M.borderedMinorEntry Fin.castSucc γ (Fin.last r) j = 0 := by
  rw [M.rank_le_iff_forall_borderedMinorEntry_eq_zero Fin.castSucc γ hdet]
  refine ⟨fun h j ↦ h (Fin.last r) j, fun h i j ↦ ?_⟩
  refine Fin.lastCases (h j) (fun a ↦ ?_) i
  exact M.borderedMinorEntry_eq_zero_of_mem_range_row Fin.castSucc γ ⟨a, rfl⟩ j

end FieldRankCriterion

/-! ### 3. Row-submatrix monotonicity and row-deletion / hyperplane-deletion rank-drop criteria -/

section RowDeletion

/-- Dropping or reindexing rows cannot increase matrix rank. -/
theorem rank_submatrix_row_le {m m₀ n R : Type*} [CommSemiring R] [StrongRankCondition R]
    [Fintype n] (M : Matrix m n R) (f : m₀ → m) :
    (M.submatrix f id).rank ≤ M.rank :=
  M.rank_submatrix_le f id

/-- Dropping or reindexing rows cannot increase the ideal of `p`-minors of the column range. -/
theorem minorsIdeal_range_submatrix_row_le {m m₀ n R : Type*} [CommRing R] [Fintype n]
    (M : Matrix m n R) (f : m₀ → m) (p : ℕ) :
    (LinearMap.range (M.submatrix f id).mulVecLin).minorsIdeal p ≤
      (LinearMap.range M.mulVecLin).minorsIdeal p := by
  have hmap : LinearMap.range (M.submatrix f id).mulVecLin =
      (LinearMap.range M.mulVecLin).map (LinearMap.funLeft R R f) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨M.mulVecLin x, ⟨x, rfl⟩, hx ▸ by ext i; rfl⟩,
      fun ⟨_, ⟨x, rfl⟩, hv⟩ ↦ ⟨x, hv ▸ by ext i; rfl⟩⟩
  rw [hmap]
  exact Submodule.minorsIdeal_map_le _ _ _

/-- **Block row-deletion rank-drop equivalence.** Let `J : Matrix (Fin p) (Fin n) K` have full row
rank `p` and let `A : Matrix (Fin (k' + 1)) (Fin n) K` over a field `K`. Then the stacked matrix
`fromRows J A` has rank `< p + k'` if and only if deleting any single row `h : Fin (k' + 1)` of
`A` leaves a matrix of rank `< p + k'`. -/
theorem rank_fromRows_lt_iff_forall_succAbove {K : Type*} [Field K] {p k' n : ℕ}
    (J : Matrix (Fin p) (Fin n) K) (A : Matrix (Fin (k' + 1)) (Fin n) K)
    (hJ : J.rank = p) :
    (Matrix.fromRows J A).rank < p + k' ↔
      ∀ h : Fin (k' + 1), (Matrix.fromRows J (A.submatrix h.succAbove id)).rank < p + k' := by
  classical
  constructor
  · intro hlt h
    have hsub : Matrix.fromRows J (A.submatrix h.succAbove id) =
        (Matrix.fromRows J A).submatrix (Sum.map id h.succAbove) id := by
      ext (i | i) j <;> rfl
    rw [hsub]
    exact (rank_submatrix_row_le (Matrix.fromRows J A) (Sum.map id h.succAbove)).trans_lt hlt
  · intro hall
    by_contra! hge
    have hJli : LinearIndependent K J.row := linearIndependent_iff_card_eq_finrank_span.mpr <| by
      change Fintype.card (Fin p) = Module.finrank K (Submodule.span K (Set.range J.row))
      rw [← J.rank_eq_finrank_span_row, hJ, Fintype.card_fin]
    set RJA : Matrix (Fin p ⊕ Fin (k' + 1)) (Fin n) K := Matrix.fromRows J A
    set S_J : Set (Fin n → K) := Set.range J.row
    set S_JA : Set (Fin n → K) := Set.range RJA.row
    have hSJ_sub : S_J ⊆ S_JA := fun _ ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi ▸ by ext j; rfl⟩
    obtain ⟨B, hB_sub, hSJ_B, hSJA_spanB, hB_li⟩ :=
      exists_linearIndepOn_id_extension (by simpa [S_J] using hJli.linearIndepOn_id) hSJ_sub
    have hB_span : Submodule.span K B = Submodule.span K S_JA :=
      le_antisymm (Submodule.span_mono hB_sub) (Submodule.span_le.mpr hSJA_spanB)
    have hB_fin : B.Finite := (Set.finite_range RJA.row).subset hB_sub
    let : Fintype B := hB_fin.fintype
    have hcardB : hB_fin.toFinset.card = RJA.rank := by
      rw [RJA.rank_eq_finrank_span_row, ← hB_span, finrank_span_set_eq_card hB_li]; simp
    have hSJ_fin : S_J.Finite := Set.finite_range J.row
    have hcard_SJ : hSJ_fin.toFinset.card = p := by
      have hcard_eq : hSJ_fin.toFinset = Finset.univ.image J.row := by ext v; simp [S_J]
      rw [hcard_eq, Finset.card_image_of_injective _ hJli.injective, Finset.card_univ,
        Fintype.card_fin]
    have hdiff_sub : hB_fin.toFinset \ hSJ_fin.toFinset ⊆ Finset.univ.image A.row := by
      intro v hv
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hv
      obtain ⟨i | i, rfl⟩ := hB_sub hv.1
      · exact absurd ⟨i, by ext j; rfl⟩ hv.2
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by ext j; rfl⟩
    have hcard_diff : k' ≤ (hB_fin.toFinset \ hSJ_fin.toFinset).card := by
      have hsub_fin : hSJ_fin.toFinset ⊆ hB_fin.toFinset := fun x hx ↦
        hB_fin.mem_toFinset.mpr (hSJ_B (hSJ_fin.mem_toFinset.mp hx))
      have hsdiff := Finset.card_sdiff_of_subset hsub_fin
      omega
    obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hcard_diff
    have hD_ex : ∀ v : D, ∃ i : Fin (k' + 1), A.row i = v.1 := fun v ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hdiff_sub (hD_sub v.2)); exact ⟨i, hi⟩
    choose g hg using hD_ex
    have hg_inj : Function.Injective g := fun x y hxy ↦
      Subtype.ext (by rw [← hg x, ← hg y, hxy])
    set I_img : Finset (Fin (k' + 1)) := Finset.univ.image g
    have hI_card : I_img.card = k' := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe, hD_card]
    obtain ⟨h, hh⟩ : ∃ h : Fin (k' + 1), h ∉ I_img := by
      by_contra! hall_mem
      have := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall_mem)
      rw [hI_card, Finset.card_univ, Fintype.card_fin] at this; omega
    set Mh := Matrix.fromRows J (A.submatrix h.succAbove id)
    set C : Finset (Fin n → K) := hSJ_fin.toFinset ∪ D
    have hC_sub_B : (C : Set (Fin n → K)) ⊆ B := fun v hv ↦
      (Finset.mem_union.mp hv).elim (fun hvJ ↦ hSJ_B (hSJ_fin.mem_toFinset.mp hvJ))
        (fun hvD ↦ hB_fin.mem_toFinset.mp (Finset.mem_sdiff.mp (hD_sub hvD)).1)
    have hC_sub_Mh : (C : Set (Fin n → K)) ⊆ Set.range Mh.row := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvJ | hvD
      · obtain ⟨i, rfl⟩ := hSJ_fin.mem_toFinset.mp hvJ; exact ⟨Sum.inl i, by ext j; rfl⟩
      · have hgne : g ⟨v, hvD⟩ ≠ h := fun heq ↦
          hh (Finset.mem_image.mpr ⟨⟨v, hvD⟩, Finset.mem_univ _, heq⟩)
        obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hgne
        refine ⟨Sum.inr idx, funext fun j ↦ ?_⟩
        simpa only [Mh, row_apply, fromRows_apply_inr, submatrix_apply, id_eq, hidx] using
          congrFun (hg ⟨v, hvD⟩) j
    have hdisj : Disjoint hSJ_fin.toFinset D := Finset.disjoint_left.mpr fun v hvJ hvD ↦
      (Finset.mem_sdiff.mp (hD_sub hvD)).2 hvJ
    have hC_card : C.card = p + k' := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_SJ, hD_card]
    have hrank_ge : p + k' ≤ Mh.rank := by
      rw [Mh.rank_eq_finrank_span_row, ← hC_card]
      calc C.card = Module.finrank K (Submodule.span K (C : Set (Fin n → K))) := by
            rw [finrank_span_set_eq_card (hB_li.mono hC_sub_B)]; simp
        _ ≤ Module.finrank K (Submodule.span K (Set.range Mh.row)) :=
            Submodule.finrank_mono (Submodule.span_mono hC_sub_Mh)
    exact (hall h).not_ge hrank_ge

private theorem mem_span_succAbove_iff_repr_eq_zero {K : Type*} [Field K] {k' n : ℕ}
    (v : Fin (k' + 1) → (Fin n → K)) (hv : LinearIndependent K v) (h : Fin (k' + 1))
    (x : Submodule.span K (Set.range v)) :
    (x : Fin n → K) ∈ Submodule.span K (Set.range (v ∘ h.succAbove)) ↔
      (Module.Basis.span hv).repr x h = 0 := by
  classical
  let b := Module.Basis.span hv
  have hx_sum : (x : Fin n → K) = ∑ i : Fin (k' + 1), b.repr x i • v i := by
    simpa [b, Module.Basis.span_apply] using (congrArg Subtype.val (b.sum_repr x)).symm
  constructor
  · intro hxEh
    have hli' : LinearIndependent K (v ∘ h.succAbove) :=
      hv.comp h.succAbove h.succAbove_right_injective
    let bh := Module.Basis.span hli'
    have hxh : (x : Fin n → K) = ∑ j : Fin k', bh.repr ⟨x, hxEh⟩ j • v (h.succAbove j) := by
      simpa [bh, Module.Basis.span_apply, Function.comp_apply] using
        (congrArg Subtype.val (bh.sum_repr ⟨x, hxEh⟩)).symm
    set c : Fin (k' + 1) → K := fun i ↦
      if hi : i = h then 0 else bh.repr ⟨x, hxEh⟩ (Fin.exists_succAbove_eq hi).choose
    have hsum_c : ∑ i : Fin (k' + 1), c i • v i =
        ∑ j : Fin k', bh.repr ⟨x, hxEh⟩ j • v (h.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ h]
      simp only [c, ↓reduceDIte, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : h.succAbove j ≠ h := Fin.succAbove_ne h j
      simp only [hne, ↓reduceDIte]
      rw [h.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec]
    have hcomb : ∑ i : Fin (k' + 1), (b.repr x i - c i) • v i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hx_sum, hsum_c, ← hxh, sub_self]
    simpa [c, sub_eq_zero] using (Fintype.linearIndependent_iff.mp hv) _ hcomb h
  · intro h0
    rw [hx_sum, Fin.sum_univ_succAbove _ h, h0, zero_smul, zero_add]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Dual hyperplane-deletion criterion (dimension `≥ 2`).** Let `N ≤ (Fin n → K)` be a subspace
and let `v : Fin (k' + 1) → (Fin n → K)` be linearly independent vectors spanning `E`. If
`2 ≤ Module.finrank K ↥(N ⊓ E)`, then deleting any single generator `v h` leaves a nontrivial
intersection `N ⊓ Submodule.span K (Set.range (v ∘ h.succAbove)) ≠ ⊥`. -/
theorem inf_span_succAbove_ne_bot_of_two_le_finrank_inf {K : Type*} [Field K] {k' n : ℕ}
    (N : Submodule K (Fin n → K)) (v : Fin (k' + 1) → (Fin n → K))
    (hv : LinearIndependent K v)
    (hdim : 2 ≤ Module.finrank K ↥(N ⊓ Submodule.span K (Set.range v)))
    (h : Fin (k' + 1)) :
    N ⊓ Submodule.span K (Set.range (v ∘ h.succAbove)) ≠ ⊥ := by
  set E := Submodule.span K (Set.range v)
  let b : Module.Basis (Fin (k' + 1)) K E := Module.Basis.span hv
  let φ : ↥(N ⊓ E) →ₗ[K] K := (b.coord h).comp (Submodule.inclusion inf_le_right)
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank K (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self K)
  have hker_ne_bot : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hrank; omega
  obtain ⟨⟨y, hyN, hyE⟩, hyker, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  intro hbot
  have hcoord0 : b.repr ⟨y, hyE⟩ h = 0 := by
    change φ ⟨y, hyN, hyE⟩ = 0 at hyker
    simpa only [φ, LinearMap.comp_apply, Submodule.inclusion_apply, Module.Basis.coord_apply]
      using hyker
  have hyEh := (mem_span_succAbove_iff_repr_eq_zero v hv h ⟨y, hyE⟩).mpr hcoord0
  exact hyne (Subtype.ext ((Submodule.mem_bot K).mp (hbot ▸ ⟨hyN, hyEh⟩)))

/-- **Dual hyperplane-deletion criterion (dimension `= 1`).** Let `N ≤ (Fin n → K)` be a subspace
and let `v : Fin (k' + 1) → (Fin n → K)` be linearly independent vectors spanning `E`. If
`Module.finrank K ↥(N ⊓ E) = 1`, then there exists an index `h : Fin (k' + 1)` such that deleting
`v h` makes the intersection trivial: `N ⊓ Submodule.span K (Set.range (v ∘ h.succAbove)) = ⊥`. -/
theorem exists_inf_span_succAbove_eq_bot_of_finrank_inf_eq_one {K : Type*} [Field K] {k' n : ℕ}
    (N : Submodule K (Fin n → K)) (v : Fin (k' + 1) → (Fin n → K))
    (hv : LinearIndependent K v)
    (hdim : Module.finrank K ↥(N ⊓ Submodule.span K (Set.range v)) = 1) :
    ∃ h : Fin (k' + 1), N ⊓ Submodule.span K (Set.range (v ∘ h.succAbove)) = ⊥ := by
  set E := Submodule.span K (Set.range v)
  have hne_bot : N ⊓ E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨w, ⟨hwN, hwE⟩, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let b : Module.Basis (Fin (k' + 1)) K E := Module.Basis.span hv
  have hrepr_ne : b.repr ⟨w, hwE⟩ ≠ 0 := by
    intro h0
    have hwsub : (⟨w, hwE⟩ : E) = 0 := b.repr.injective (by rw [h0, map_zero])
    exact hwne (congrArg Subtype.val hwsub)
  obtain ⟨h, hh⟩ : ∃ h : Fin (k' + 1), b.repr ⟨w, hwE⟩ h ≠ 0 := by
    by_contra! hall; exact hrepr_ne (Finsupp.ext hall)
  refine ⟨h, eq_bot_iff.mpr fun x ⟨hxN, hxEh⟩ ↦ ?_⟩
  rw [Submodule.mem_bot]
  have hxE : x ∈ E :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨h.succAbove i, rfl⟩) hxEh
  have hspan_w : Submodule.span K ({⟨w, hwN, hwE⟩} : Set ↥(N ⊓ E)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [hdim, finrank_span_singleton (fun h0 ↦ hwne (congrArg Subtype.val h0))]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show (⟨x, hxN, hxE⟩ : ↥(N ⊓ E)) ∈ Submodule.span K ({⟨w, hwN, hwE⟩} : Set ↥(N ⊓ E)) by
      rw [hspan_w]; trivial)
  have hxw_sub : (⟨x, hxE⟩ : E) = c • (⟨w, hwE⟩ : E) :=
    Subtype.ext (congrArg Subtype.val hc).symm
  have hx0 := (mem_span_succAbove_iff_repr_eq_zero v hv h ⟨x, hxE⟩).mp hxEh
  rw [hxw_sub, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hx0
  rcases hx0 with rfl | h0
  · simpa using congrArg Subtype.val hxw_sub
  · exact absurd h0 hh

end RowDeletion

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- Non-vacuity witness over any nontrivial commutative ring `R`: on the `2 × 2` identity matrix,
bordering the `(0, 0)` pivot with row `1` and column `1` gives `1 ≠ 0`. -/
theorem exists_borderedMinorEntry_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (M : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 1 → Fin 2) (i j : Fin 2),
      M.borderedMinorEntry ρ γ i j ≠ 0 := by
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, 1, 1, ?_⟩
  rw [borderedMinorEntry_apply, det_fin_two]
  simp [Fin.snoc]

/-- Positive witness over `ℚ`: a `2 × 3` matrix of rank `1` with nonzero `(0, 0)` pivot minor and
all `2 × 2` bordered minors vanishing. -/
theorem exists_rank_le_and_borderedMinorEntry_zero_rat :
    ∃ (M : Matrix (Fin 2) (Fin 3) ℚ) (γ : Fin 1 → Fin 3),
      (M.submatrix Fin.castSucc γ).det ≠ 0 ∧
        M.rank ≤ 1 ∧
        ∀ j : Fin 3, M.borderedMinorEntry Fin.castSucc γ (Fin.last 1) j = 0 := by
  let M : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 3)
    else (if j = 0 then 2 else if j = 1 then 4 else 6)
  have hdet : (M.submatrix Fin.castSucc fun _ : Fin 1 ↦ (0 : Fin 3)).det ≠ 0 := by
    rw [det_fin_one]; simp [M]
  have hbm : ∀ j : Fin 3, M.borderedMinorEntry Fin.castSucc (fun _ ↦ 0) (Fin.last 1) j = 0 :=
    fun j ↦ by
      rw [borderedMinorEntry_apply, det_fin_two]
      fin_cases j <;> simp [M, Fin.snoc] <;> norm_num
  exact ⟨M, fun _ ↦ 0, hdet,
    (M.rank_le_iff_forall_borderedMinorEntry_last_eq_zero _ hdet).mpr hbm, hbm⟩

/-- Negative witness over `ℚ`: a `2 × 3` matrix of rank `2 > 1` with nonzero `(0, 0)` pivot minor
and a nonvanishing `2 × 2` bordered minor. -/
theorem exists_rank_gt_and_borderedMinorEntry_ne_zero_rat :
    ∃ (M : Matrix (Fin 2) (Fin 3) ℚ) (γ : Fin 1 → Fin 3),
      (M.submatrix Fin.castSucc γ).det ≠ 0 ∧
        1 < M.rank ∧
        ∃ j : Fin 3, M.borderedMinorEntry Fin.castSucc γ (Fin.last 1) j ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 1 then 1 else 0)
  have hdet : (M.submatrix Fin.castSucc fun _ : Fin 1 ↦ (0 : Fin 3)).det ≠ 0 := by
    rw [det_fin_one]; simp [M]
  have hbm : M.borderedMinorEntry Fin.castSucc (fun _ ↦ 0) (Fin.last 1) 1 ≠ 0 := by
    rw [borderedMinorEntry_apply, det_fin_two]; simp [M, Fin.snoc]
  have hgt : 1 < M.rank := by
    by_contra! hle
    exact hbm ((M.rank_le_iff_forall_borderedMinorEntry_last_eq_zero _ hdet).mp hle 1)
  exact ⟨M, fun _ ↦ 0, hdet, hgt, ⟨1, hbm⟩⟩

/-- Positive and negative witnesses over `ℚ` for the block row-deletion rank-drop equivalence
(`p = 1`, `k' = 1`, `n = 3`): both a stacked matrix of rank `< 2` (every row deletion drops rank
below `2`) and a stacked matrix of rank `≥ 2` (some row deletion preserves rank `≥ 2`). -/
theorem exists_fromRows_rank_drop_and_preserve_rat :
    (∃ (J : Matrix (Fin 1) (Fin 3) ℚ) (A : Matrix (Fin 2) (Fin 3) ℚ),
      J.rank = 1 ∧ (Matrix.fromRows J A).rank < 2 ∧
        ∀ h : Fin 2, (Matrix.fromRows J (A.submatrix h.succAbove id)).rank < 2) ∧
    (∃ (J : Matrix (Fin 1) (Fin 3) ℚ) (A : Matrix (Fin 2) (Fin 3) ℚ),
      J.rank = 1 ∧ 2 ≤ (Matrix.fromRows J A).rank ∧
        ∃ h : Fin 2, 2 ≤ (Matrix.fromRows J (A.submatrix h.succAbove id)).rank) := by
  let J : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hJ : J.rank = 1 := le_antisymm J.rank_le_height <| by
    by_contra! hlt
    have hzero := (J.rank_le_iff_forall_borderedMinorEntry_eq_zero
      (r := 0) Fin.elim0 Fin.elim0 (by simp)).mp (by omega) 0 0
    rw [borderedMinorEntry_apply, det_fin_one] at hzero; simp [J, Fin.snoc] at hzero
  constructor
  · let A₁ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun _ j ↦ if j = 0 then 2 else 0
    have hlt : (Matrix.fromRows J A₁).rank < 2 := Nat.lt_succ_iff.mpr <|
      ((Matrix.fromRows J A₁).rank_le_iff_forall_borderedMinorEntry_eq_zero
        (fun _ : Fin 1 ↦ Sum.inl 0) (fun _ : Fin 1 ↦ (0 : Fin 3))
        (by rw [det_fin_one]; simp [J])).mpr fun i j ↦ by
          rw [borderedMinorEntry_apply, det_fin_two]
          rcases i with i | i <;> fin_cases i <;> fin_cases j <;> simp [J, A₁, Fin.snoc]
    exact ⟨J, A₁, hJ, hlt, (rank_fromRows_lt_iff_forall_succAbove J A₁ hJ).mp hlt⟩
  · let A₂ : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    have hge : 2 ≤ (Matrix.fromRows J A₂).rank := by
      by_contra! hlt
      have hbm := ((Matrix.fromRows J A₂).rank_le_iff_forall_borderedMinorEntry_eq_zero
        (fun _ : Fin 1 ↦ Sum.inl 0) (fun _ : Fin 1 ↦ (0 : Fin 3))
        (by rw [det_fin_one]; simp [J])).mp (by omega) (Sum.inr 0) 1
      rw [borderedMinorEntry_apply, det_fin_two] at hbm; simp [J, A₂, Fin.snoc] at hbm
    have hex : ∃ h : Fin 2, 2 ≤ (Matrix.fromRows J (A₂.submatrix h.succAbove id)).rank := by
      by_contra! hall
      exact (not_lt_of_ge hge) ((rank_fromRows_lt_iff_forall_succAbove J A₂ hJ).mpr hall)
    exact ⟨J, A₂, hJ, hge, hex⟩

end Witnesses

end Matrix
