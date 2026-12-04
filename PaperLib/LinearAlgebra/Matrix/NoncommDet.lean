module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Row-Ordered Noncommutative Matrix Determinants

This module develops the row-ordered (Cayley) noncommutative determinant `Matrix.ncDet` of square
matrices `M : Matrix (Fin n) (Fin n) A` over an arbitrary associative ring `[Ring A]` (without
requiring commutativity of `A`):
$$
  \mathrm{ncDet}(M)
  = \sum_{\sigma \in \mathfrak{S}_n} \mathrm{sgn}(\sigma)\, M_{0, \sigma(0)} \cdots
    M_{n-1, \sigma(n-1)}.
$$

Over a noncommutative ring, multiplying entries strictly from row `0` to row `n - 1` breaks row
alternation (swapping two rows reverses the multiplication order of their entries), while
preserving:
1. **Low-degree formulas, ring-homomorphism naturality, and commutative specialization**:
   `Matrix.ncDet_zero`, `Matrix.ncDet_one`, `Matrix.ncDet_fin_zero`, `Matrix.ncDet_fin_one`,
   `Matrix.ncDet_fin_two`, `Matrix.ncDet_diagonal`, `Matrix.ncDet_eq_det` (over `[CommRing A]`),
   and `Matrix.map_ncDet` (along any ring homomorphism `f : A →+* B`).
2. **Top-row Laplace expansion and row multilinearity**:
   `Matrix.ncDet_succ_row_zero` expanding `M.ncDet` along row `0` via left multiplication
   `M 0 j * (M.submatrix Fin.succ j.succAbove).ncDet`; single-entry top-row collapse
   `Matrix.ncDet_eq_mul_of_row_zero_eq_single`; row additivity, negation, subtraction, zero-row
   vanishing, central/`Algebra` scalar homogeneity, `ℤ`-scalar homogeneity, top-row arbitrary
   left-multiplication, and central matrix scaling (`Matrix.ncDet_updateRow_add`,
   `Matrix.ncDet_updateRow_zero`, `Matrix.ncDet_updateRow_neg`, `Matrix.ncDet_updateRow_sub`,
   `Matrix.ncDet_updateRow_smul`, `Matrix.ncDet_updateRow_zsmul`,
   `Matrix.ncDet_updateRow_zero_left_mul`, `Matrix.ncDet_smul`).
3. **Column operations and triangular formulas over noncommutative rings**:
   permuting columns multiplies `Matrix.ncDet` by `Equiv.Perm.sign τ` over any `[Ring A]`
   (`Matrix.ncDet_submatrix_col_perm`), repeated columns force `M.ncDet = 0` even in
   characteristic `2` (`Matrix.ncDet_eq_zero_of_col_eq`), column-wise linearity and elementary
   column shears (`Matrix.ncDet_updateCol_add`, `Matrix.ncDet_updateCol_zero`,
   `Matrix.ncDet_updateCol_smul`, `Matrix.ncDet_updateCol_add_smul_self`), zero-row and
   zero-column vanishing (`Matrix.ncDet_eq_zero_of_row_zero`, `Matrix.ncDet_eq_zero_of_col_zero`),
   and upper/lower triangular diagonal-product laws (`Matrix.ncDet_of_upperTriangular`,
   `Matrix.ncDet_of_lowerTriangular`).
4. **Noncommutativity separation witness**:
   `Matrix.ncDet_fin_two_swap_rows_ne` exhibits an explicit `2 × 2` matrix over the noncommutative
   ring `Matrix (Fin 2) (Fin 2) ℤ` whose row swap fails to negate `ncDet`, whereas its column swap
   does negate `ncDet`.

## Main declarations

* `Matrix.ncDet`, `Matrix.ncDet_def`: row-ordered noncommutative determinant over `[Ring A]`.
* `Matrix.ncDet_zero`, `Matrix.ncDet_one`, `Matrix.ncDet_fin_zero`, `Matrix.ncDet_fin_one`,
  `Matrix.ncDet_fin_two`, `Matrix.ncDet_diagonal`, `Matrix.ncDet_eq_det`, `Matrix.map_ncDet`:
  foundational evaluations, diagonal formula, commutative specialization, and homomorphism
  naturality.
* `Matrix.ncDet_succ_row_zero`, `Matrix.ncDet_eq_mul_of_row_zero_eq_single`: top-row Laplace
  expansion and single-entry top-row specialization.
* `Matrix.ncDet_updateRow_add`, `Matrix.ncDet_updateRow_zero`, `Matrix.ncDet_updateRow_neg`,
  `Matrix.ncDet_updateRow_sub`, `Matrix.ncDet_updateRow_smul`, `Matrix.ncDet_updateRow_zsmul`,
  `Matrix.ncDet_updateRow_zero_left_mul`, `Matrix.ncDet_smul`: row-wise multilinearity,
  top-row left multiplication, and central matrix scaling.
* `Matrix.ncDet_submatrix_col_perm`, `Matrix.ncDet_eq_zero_of_col_eq`,
  `Matrix.ncDet_updateCol_add`, `Matrix.ncDet_updateCol_zero`, `Matrix.ncDet_updateCol_smul`,
  `Matrix.ncDet_updateCol_add_smul_self`, `Matrix.ncDet_eq_zero_of_row_zero`,
  `Matrix.ncDet_eq_zero_of_col_zero`, `Matrix.ncDet_of_upperTriangular`,
  `Matrix.ncDet_of_lowerTriangular`: column permutation skew-symmetry, characteristic-free
  repeated-column vanishing, column linearity and shears, zero row/column vanishing, and
  triangular formulas.
* `Matrix.ncDet_fin_two_swap_rows_ne`: concrete witness over `Matrix (Fin 2) (Fin 2) ℤ` separating
  column alternation from row alternation over noncommutative rings.
-/

@[expose] public section

namespace Matrix

open Equiv Equiv.Perm Finset

section Basic

variable {A : Type*} [Ring A]

/-- The row-ordered (Cayley) noncommutative determinant of a square matrix
`M : Matrix (Fin n) (Fin n) A` over an associative ring `A`:
$$\mathrm{ncDet}(M) = \sum_{\sigma \in \mathfrak{S}_n} \mathrm{sgn}(\sigma)\,
  M_{0, \sigma(0)} M_{1, \sigma(1)} \cdots M_{n-1, \sigma(n-1)}.$$ -/
def ncDet {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ • (List.ofFn fun i : Fin n ↦ M i (σ i)).prod

/-- Definitional expansion of `Matrix.ncDet`. -/
theorem ncDet_def {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    M.ncDet = ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • (List.ofFn fun i : Fin n ↦ M i (σ i)).prod :=
  rfl

/-- The row-ordered noncommutative determinant of any `0 × 0` matrix is `1`. -/
@[simp, grind =]
theorem ncDet_fin_zero (M : Matrix (Fin 0) (Fin 0) A) : M.ncDet = 1 := by
  simp [ncDet_def]

/-- The row-ordered noncommutative determinant of a `1 × 1` matrix is its sole entry `M 0 0`. -/
@[simp, grind =]
theorem ncDet_fin_one (M : Matrix (Fin 1) (Fin 1) A) : M.ncDet = M 0 0 := by
  simp [ncDet_def]

/-- The row-ordered noncommutative determinant of the `0` matrix of positive size is `0`. -/
@[simp]
theorem ncDet_zero {n : ℕ} [NeZero n] : (0 : Matrix (Fin n) (Fin n) A).ncDet = 0 := by
  rw [ncDet_def]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hmem : (0 : A) ∈ List.ofFn fun i : Fin n ↦ (0 : Matrix (Fin n) (Fin n) A) i (σ i) := by
    rw [List.mem_ofFn]
    exact ⟨0, rfl⟩
  rw [List.prod_eq_zero hmem, smul_zero]

/-- The row-ordered noncommutative determinant of a diagonal matrix is the ordered product of its
diagonal entries. -/
@[simp]
theorem ncDet_diagonal {n : ℕ} (d : Fin n → A) :
    (diagonal d).ncDet = (List.ofFn d).prod := by
  rw [ncDet_def]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) ?_ ?_).trans ?_
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hσ)
    have hmem : (0 : A) ∈ List.ofFn fun k : Fin n ↦ diagonal d k (σ k) := by
      rw [List.mem_ofFn]
      exact ⟨i, diagonal_apply_ne d (Ne.symm hi)⟩
    rw [List.prod_eq_zero hmem, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim
  · simp

/-- The row-ordered noncommutative determinant of the identity matrix is `1`. -/
@[simp, grind =]
theorem ncDet_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) A).ncDet = 1 := by
  rw [← diagonal_one, ncDet_diagonal]
  simp

/-- Ring-homomorphism naturality of `Matrix.ncDet`: any ring homomorphism `f : A →+* B` commutes
with the row-ordered noncommutative determinant. -/
theorem map_ncDet {B : Type*} [Ring B] (f : A →+* B) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    f M.ncDet = (M.map f).ncDet := by
  rw [ncDet_def, ncDet_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]
  rfl

/-- Top-row Laplace expansion of the row-ordered noncommutative determinant over any associative
ring `A`:
$$\mathrm{ncDet}(M) = \sum_{j=0}^{n} (-1)^j\, M_{0, j}\,
  \mathrm{ncDet}(M_{\mathrm{succ}, \mathrm{succAbove}_j}).$$ -/
theorem ncDet_succ_row_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) :
    M.ncDet = ∑ j : Fin (n + 1),
      (-1 : ℤ) ^ (j : ℕ) • (M 0 j * (M.submatrix Fin.succ j.succAbove).ncDet) := by
  rcases n with _ | m
  · simp
  · rw [ncDet_def, ← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ncDet_def, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Equiv.Perm.decomposeFin'_symm, Equiv.Perm.sign_decomposeFin'Symm, List.ofFn_succ,
      List.prod_cons, Equiv.Perm.decomposeFin'Symm_zero]
    simp only [Equiv.Perm.decomposeFin'Symm_succ, submatrix_apply, Units.smul_def,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_smul, mul_smul_comm]

/-- The row-ordered noncommutative determinant of a `2 × 2` matrix is
`M 0 0 * M 1 1 - M 0 1 * M 1 0`. -/
theorem ncDet_fin_two (M : Matrix (Fin 2) (Fin 2) A) :
    M.ncDet = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  rw [ncDet_succ_row_zero, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- If row `0` of `M` vanishes outside column `j₀`, then `M.ncDet` collapses to the single signed
cofactor product `(-1) ^ (j₀ : ℕ) • (M 0 j₀ * (M.submatrix Fin.succ j₀.succAbove).ncDet)`. -/
theorem ncDet_eq_mul_of_row_zero_eq_single {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (j₀ : Fin (n + 1))
    (h : ∀ j, j ≠ j₀ → M 0 j = 0) :
    M.ncDet = (-1 : ℤ) ^ (j₀ : ℕ) • (M 0 j₀ * (M.submatrix Fin.succ j₀.succAbove).ncDet) := by
  rw [ncDet_succ_row_zero]
  refine Finset.sum_eq_single j₀ ?_ (fun hmem ↦ (hmem (Finset.mem_univ j₀)).elim)
  intro j _ hne
  rw [h j hne, zero_mul, smul_zero]

end Basic

section Commutative

variable {R : Type*} [CommRing R]

private lemma list_prod_ofFn_eq_finset_prod {R : Type*} [CommMonoid R] :
    ∀ {n : ℕ} (f : Fin n → R), (List.ofFn f).prod = ∏ i : Fin n, f i
  | 0, _ => by simp
  | _ + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_prod_ofFn_eq_finset_prod]

/-- Over a commutative ring `R`, the row-ordered noncommutative determinant `Matrix.ncDet` coincides
with Mathlib's classical determinant `Matrix.det`. -/
@[simp]
theorem ncDet_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : M.ncDet = M.det := by
  rw [← det_transpose, ncDet_def, det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [list_prod_ofFn_eq_finset_prod]
  rfl

end Commutative

/-! ### Private `List.ofFn` Update Helpers -/

section ListUpdateHelpers

private lemma list_prod_ofFn_update_add {A : Type*} [Ring A] :
    ∀ {n : ℕ} (f : Fin n → A) (i : Fin n) (a b : A),
      (List.ofFn (Function.update f i (a + b))).prod =
        (List.ofFn (Function.update f i a)).prod +
          (List.ofFn (Function.update f i b)).prod
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, f, i, a, b => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _), add_mul]
    · simp only [List.ofFn_succ, List.prod_cons,
        Function.update_of_ne (Fin.succ_ne_zero i').symm]
      have hcomp (x : A) : (fun k ↦ Function.update f i'.succ x k.succ) =
          Function.update (f ∘ Fin.succ) i' x := by
        ext k
        by_cases hk : k = i'
        · subst hk; simp
        · simp [Function.update_of_ne hk, Function.update_of_ne ((Fin.succ_injective _).ne hk)]
      rw [hcomp (a + b), hcomp a, hcomp b, list_prod_ofFn_update_add (f ∘ Fin.succ) i' a b,
        mul_add]

private lemma list_prod_ofFn_update_zero {A : Type*} [Ring A] {n : ℕ}
    (f : Fin n → A) (i : Fin n) :
    (List.ofFn (Function.update f i 0)).prod = 0 := by
  refine List.prod_eq_zero ?_
  rw [List.mem_ofFn]
  exact ⟨i, Function.update_self i 0 f⟩

private lemma list_prod_ofFn_update_smul {R A : Type*} [Monoid R] [Ring A]
    [DistribMulAction R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    ∀ {n : ℕ} (f : Fin n → A) (i : Fin n) (r : R) (a : A),
      (List.ofFn (Function.update f i (r • a))).prod =
        r • (List.ofFn (Function.update f i a)).prod
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, f, i, r, a => by
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _), smul_mul_assoc]
    · simp only [List.ofFn_succ, List.prod_cons,
        Function.update_of_ne (Fin.succ_ne_zero i').symm]
      have hcomp (x : A) : (fun k ↦ Function.update f i'.succ x k.succ) =
          Function.update (f ∘ Fin.succ) i' x := by
        ext k
        by_cases hk : k = i'
        · subst hk; simp
        · simp [Function.update_of_ne hk, Function.update_of_ne ((Fin.succ_injective _).ne hk)]
      rw [hcomp (r • a), hcomp a, list_prod_ofFn_update_smul (f ∘ Fin.succ) i' r a,
        mul_smul_comm]

private lemma list_prod_ofFn_update_left_mul {A : Type*} [Ring A] :
    ∀ {n : ℕ} (f : Fin (n + 1) → A) (a : A),
      (List.ofFn (Function.update f 0 (a * f 0))).prod = a * (List.ofFn f).prod
  | _, f, a => by
    simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
      Function.update_of_ne (Fin.succ_ne_zero _), mul_assoc]

private lemma updateRow_perm_eq_update {A : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (i : Fin n) (w : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    (fun k : Fin n ↦ M.updateRow i w k (σ k)) =
      Function.update (fun k : Fin n ↦ M k (σ k)) i (w (σ i)) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Matrix.updateRow_ne hk, Function.update_of_ne hk]

private lemma updateCol_perm_eq_update {A : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (j : Fin n) (w : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    (fun k : Fin n ↦ M.updateCol j w k (σ k)) =
      Function.update (fun k : Fin n ↦ M k (σ k)) (σ.symm j) (w (σ.symm j)) := by
  ext k
  by_cases hk : k = σ.symm j
  · subst hk; simp
  · have hne : σ k ≠ j := fun h ↦ hk (σ.injective (by simp [h]))
    simp [Matrix.updateCol_ne hne, Function.update_of_ne hk]

private lemma list_prod_ofFn_smul {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (r : R) : ∀ {n : ℕ} (f : Fin n → A),
      (List.ofFn fun i : Fin n ↦ r • f i).prod = r ^ n • (List.ofFn f).prod
  | 0, _ => by simp
  | _ + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_smul r (fun i ↦ f i.succ), List.ofFn_succ,
      List.prod_cons, smul_mul_smul_comm, pow_succ']

end ListUpdateHelpers

section RowMultilinearity

variable {A : Type*} [Ring A]

/-- Additivity of `Matrix.ncDet` in any row `i` over an arbitrary associative ring `A`. -/
theorem ncDet_updateRow_add {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i : Fin n)
    (u v : Fin n → A) :
    (M.updateRow i (u + v)).ncDet = (M.updateRow i u).ncDet + (M.updateRow i v).ncDet := by
  rw [ncDet_def, ncDet_def, ncDet_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [updateRow_perm_eq_update, updateRow_perm_eq_update, updateRow_perm_eq_update,
    Pi.add_apply, list_prod_ofFn_update_add (fun k ↦ M k (σ k)) i (u (σ i)) (v (σ i)), smul_add]

/-- Vanishing of `Matrix.ncDet` when any row `i` is replaced by `0`. -/
@[simp]
theorem ncDet_updateRow_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    (M.updateRow i 0).ncDet = 0 := by
  rw [ncDet_def]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [updateRow_perm_eq_update, Pi.zero_apply, list_prod_ofFn_update_zero, smul_zero]

/-- Homogeneity of `Matrix.ncDet` in any row `i` with respect to central (`Algebra R A`) scalar
multiplication. -/
theorem ncDet_updateRow_smul {R : Type*} [CommSemiring R] [Algebra R A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (i : Fin n) (r : R) (u : Fin n → A) :
    (M.updateRow i (r • u)).ncDet = r • (M.updateRow i u).ncDet := by
  rw [ncDet_def, ncDet_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [updateRow_perm_eq_update, updateRow_perm_eq_update, Pi.smul_apply,
    list_prod_ofFn_update_smul (fun k ↦ M k (σ k)) i r (u (σ i)), smul_comm]

/-- Homogeneity of `Matrix.ncDet` in any row `i` with respect to `ℤ`-scalar multiplication over any
associative ring `A`. -/
theorem ncDet_updateRow_zsmul {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i : Fin n)
    (z : ℤ) (u : Fin n → A) :
    (M.updateRow i (z • u)).ncDet = z • (M.updateRow i u).ncDet := by
  rw [ncDet_def, ncDet_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [updateRow_perm_eq_update, updateRow_perm_eq_update, Pi.smul_apply,
    list_prod_ofFn_update_smul (fun k ↦ M k (σ k)) i z (u (σ i)), smul_comm]

/-- Negating a single row `i` negates `Matrix.ncDet`. -/
theorem ncDet_updateRow_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i : Fin n)
    (u : Fin n → A) :
    (M.updateRow i (-u)).ncDet = -(M.updateRow i u).ncDet := by
  simpa using ncDet_updateRow_zsmul M i (-1) u

/-- Subtraction linearity of `Matrix.ncDet` in any row `i`. -/
theorem ncDet_updateRow_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i : Fin n)
    (u v : Fin n → A) :
    (M.updateRow i (u - v)).ncDet = (M.updateRow i u).ncDet - (M.updateRow i v).ncDet := by
  rw [sub_eq_add_neg, ncDet_updateRow_add, ncDet_updateRow_neg, ← sub_eq_add_neg]

/-- Left-multiplying the top row `0` by an arbitrary (not necessarily central) ring element `a : A`
left-multiplies `Matrix.ncDet` by `a`. -/
theorem ncDet_updateRow_zero_left_mul {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (a : A) :
    (M.updateRow 0 (fun j ↦ a * M 0 j)).ncDet = a * M.ncDet := by
  rw [ncDet_def, ncDet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [updateRow_perm_eq_update, list_prod_ofFn_update_left_mul, mul_smul_comm]

/-- Scaling the entire matrix by a central (`Algebra R A`) scalar `r : R` multiplies `Matrix.ncDet`
by `r ^ n`. -/
theorem ncDet_smul {R : Type*} [CommSemiring R] [Algebra R A] {n : ℕ}
    (r : R) (M : Matrix (Fin n) (Fin n) A) :
    (r • M).ncDet = r ^ n • M.ncDet := by
  rw [ncDet_def, ncDet_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show (fun i : Fin n ↦ (r • M) i (σ i)) = fun i ↦ r • M i (σ i) from rfl,
    list_prod_ofFn_smul, smul_comm]

end RowMultilinearity

section ColumnOperations

variable {A : Type*} [Ring A]

/-- Permuting the columns of `M` by `τ : Equiv.Perm (Fin n)` multiplies `Matrix.ncDet` by
`Equiv.Perm.sign τ`, unconditionally over any associative ring `A`. -/
theorem ncDet_submatrix_col_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (τ : Equiv.Perm (Fin n)) :
    (M.submatrix id τ).ncDet = Equiv.Perm.sign τ • M.ncDet := by
  rw [ncDet_def, ncDet_def, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.coe_mulLeft, submatrix_apply, id_eq, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply, map_mul, Equiv.Perm.sign_symm, mul_smul]

/-- Characteristic-free column alternation: if `M` has two equal columns at distinct indices
`j₁ ≠ j₂`, then `M.ncDet = 0` over any associative ring `A` (including characteristic `2`). -/
theorem ncDet_eq_zero_of_col_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (heq : ∀ i, M i j₁ = M i j₂) :
    M.ncDet = 0 := by
  rw [ncDet_def]
  refine Finset.sum_involution (fun σ _ ↦ Equiv.swap j₁ j₂ * σ)
    (fun σ _ ↦ ?_) (fun σ _ _ ↦ (not_congr Equiv.swap_mul_eq_iff).mpr hne)
    (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ Equiv.swap_mul_involutive j₁ j₂ σ)
  have hswap : ∀ i : Fin n, M i (Equiv.swap j₁ j₂ (σ i)) = M i (σ i) := fun i ↦ by
    rcases eq_or_ne (σ i) j₁ with h1 | h1
    · rw [h1, Equiv.swap_apply_left, heq i]
    · rcases eq_or_ne (σ i) j₂ with h2 | h2
      · rw [h2, Equiv.swap_apply_right, (heq i).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp [Equiv.Perm.mul_apply, hswap, map_mul, Equiv.Perm.sign_swap hne]

/-- Additivity of `Matrix.ncDet` in any column `j` over an arbitrary associative ring `A`. -/
theorem ncDet_updateCol_add {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (j : Fin n)
    (u v : Fin n → A) :
    (M.updateCol j (u + v)).ncDet = (M.updateCol j u).ncDet + (M.updateCol j v).ncDet := by
  rw [ncDet_def, ncDet_def, ncDet_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [updateCol_perm_eq_update, updateCol_perm_eq_update, updateCol_perm_eq_update,
    Pi.add_apply, list_prod_ofFn_update_add (fun k ↦ M k (σ k)) (σ.symm j) (u (σ.symm j))
      (v (σ.symm j)), smul_add]

/-- Vanishing of `Matrix.ncDet` when any column `j` is replaced by `0`. -/
@[simp]
theorem ncDet_updateCol_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (j : Fin n) :
    (M.updateCol j 0).ncDet = 0 := by
  rw [ncDet_def]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [updateCol_perm_eq_update, Pi.zero_apply, list_prod_ofFn_update_zero, smul_zero]

/-- Homogeneity of `Matrix.ncDet` in any column `j` with respect to central (`Algebra R A`) scalar
multiplication. -/
theorem ncDet_updateCol_smul {R : Type*} [CommSemiring R] [Algebra R A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (j : Fin n) (r : R) (u : Fin n → A) :
    (M.updateCol j (r • u)).ncDet = r • (M.updateCol j u).ncDet := by
  rw [ncDet_def, ncDet_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [updateCol_perm_eq_update, updateCol_perm_eq_update, Pi.smul_apply,
    list_prod_ofFn_update_smul (fun k ↦ M k (σ k)) (σ.symm j) r (u (σ.symm j)), smul_comm]

/-- Adding a central scalar multiple of column `j₂` to a distinct column `j₁` leaves `Matrix.ncDet`
unchanged over any associative `R`-algebra `A`. -/
theorem ncDet_updateCol_add_smul_self {R : Type*} [CommSemiring R] [Algebra R A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (r : R) :
    (M.updateCol j₁ (fun i ↦ M i j₁ + r • M i j₂)).ncDet = M.ncDet := by
  have hcol : (fun i ↦ M i j₁ + r • M i j₂) = (fun i ↦ M i j₁) + r • (fun i ↦ M i j₂) := rfl
  rw [hcol, ncDet_updateCol_add, ncDet_updateCol_smul, updateCol_eq_self]
  have hzero : (M.updateCol j₁ fun i ↦ M i j₂).ncDet = 0 :=
    ncDet_eq_zero_of_col_eq _ hne fun i ↦ by
      simp [Matrix.updateCol_self, Matrix.updateCol_ne hne.symm]
  rw [hzero, smul_zero, add_zero]

/-- If row `i` of `M` is identically zero, then `M.ncDet = 0`. -/
theorem ncDet_eq_zero_of_row_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (i : Fin n) (h : ∀ j, M i j = 0) :
    M.ncDet = 0 := by
  have hupd : M.updateRow i 0 = M := by
    ext r c
    by_cases hr : r = i
    · subst hr; simp [h c]
    · simp [Matrix.updateRow_ne hr]
  rw [← hupd, ncDet_updateRow_zero]

/-- If column `j` of `M` is identically zero, then `M.ncDet = 0`. -/
theorem ncDet_eq_zero_of_col_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (j : Fin n) (h : ∀ i, M i j = 0) :
    M.ncDet = 0 := by
  have hupd : M.updateCol j 0 = M := by
    ext r c
    by_cases hc : c = j
    · subst hc; simp [h r]
    · simp [Matrix.updateCol_ne hc]
  rw [← hupd, ncDet_updateCol_zero]

/-- For an upper-triangular matrix (`M i j = 0` whenever `j < i`) over any associative ring `A`,
`Matrix.ncDet` equals the row-ordered product of its diagonal entries. -/
theorem ncDet_of_upperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (hM : ∀ i j : Fin n, j < i → M i j = 0) :
    M.ncDet = (List.ofFn fun i : Fin n ↦ M i i).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ncDet_succ_row_zero, List.ofFn_succ, List.prod_cons]
    have hzero : ∀ j : Fin (k + 1), j ≠ 0 →
        (M.submatrix Fin.succ j.succAbove).ncDet = 0 := by
      intro j hj
      have hk : 0 < k := by
        have hpos : 0 < j.val := Fin.pos_of_ne_zero hj
        omega
      refine ncDet_eq_zero_of_col_zero _ ⟨0, hk⟩ fun i ↦ ?_
      rw [submatrix_apply]
      apply hM
      have h0 : j.succAbove ⟨0, hk⟩ = 0 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.pos_of_ne_zero hj
      rw [h0]
      exact Fin.succ_pos i
    have hsum : ∑ j : Fin (k + 1),
        (-1 : ℤ) ^ (j : ℕ) • (M 0 j * (M.submatrix Fin.succ j.succAbove).ncDet) =
        M 0 0 * (M.submatrix Fin.succ (0 : Fin (k + 1)).succAbove).ncDet := by
      refine (Finset.sum_eq_single (0 : Fin (k + 1)) ?_
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)).trans (by simp)
      intro j _ hj
      rw [hzero j hj, mul_zero, smul_zero]
    rw [hsum, ih (M.submatrix Fin.succ (0 : Fin (k + 1)).succAbove) (fun i j hij ↦ by
      rw [submatrix_apply, Fin.zero_succAbove]
      exact hM i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))]
    congr 1

/-- For a lower-triangular matrix (`M i j = 0` whenever `i < j`) over any associative ring `A`,
`Matrix.ncDet` equals the row-ordered product of its diagonal entries. -/
theorem ncDet_of_lowerTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (hM : ∀ i j : Fin n, i < j → M i j = 0) :
    M.ncDet = (List.ofFn fun i : Fin n ↦ M i i).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ncDet_eq_mul_of_row_zero_eq_single M 0 (fun j hj ↦ hM 0 j (Fin.pos_of_ne_zero hj)),
      Fin.val_zero, pow_zero, one_smul, List.ofFn_succ, List.prod_cons,
      ih (M.submatrix Fin.succ (0 : Fin (k + 1)).succAbove) (fun i j hij ↦ by
        rw [submatrix_apply, Fin.zero_succAbove]
        exact hM i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))]
    congr 1

end ColumnOperations

section Witnesses

/-- Noncommutativity separation witness over `Matrix (Fin 2) (Fin 2) ℤ`: there exists a `2 × 2`
matrix `M` with entries in `Matrix (Fin 2) (Fin 2) ℤ` whose row swap fails to negate
`Matrix.ncDet` (`(M.submatrix (Equiv.swap 0 1) id).ncDet ≠ -M.ncDet`), while its column swap
does negate `Matrix.ncDet` (`(M.submatrix id (Equiv.swap 0 1)).ncDet = -M.ncDet`). -/
theorem ncDet_fin_two_swap_rows_ne :
    ∃ M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      (M.submatrix (Equiv.swap (0 : Fin 2) 1) id).ncDet ≠ -M.ncDet ∧
        (M.submatrix id (Equiv.swap (0 : Fin 2) 1)).ncDet = -M.ncDet := by
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then E01 else 0) else (if j = 0 then 0 else E10)
  have hrow : (M.submatrix (Equiv.swap (0 : Fin 2) 1) id).ncDet ≠ -M.ncDet := by
    rw [ncDet_fin_two, ncDet_fin_two]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [M, E01, E10, Matrix.mul_apply] at h00
  have hcol : (M.submatrix id (Equiv.swap (0 : Fin 2) 1)).ncDet = -M.ncDet := by
    rw [ncDet_submatrix_col_perm]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  exact ⟨M, hrow, hcol⟩

end Witnesses

end Matrix
