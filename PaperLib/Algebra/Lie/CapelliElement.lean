module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# The Capelli Matrix, Capelli Elements, and Row-Ordered Determinants

This module defines the row-ordered (vertical) noncommutative determinant `Matrix.verticalDet`
and the Capelli matrix and Capelli elements in the universal enveloping algebra
`UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)` of the general linear Lie algebra
`\mathfrak{gl}_n(R)` over a field `R` with `2 ≠ 0` (`[NeZero (2 : R)]`).

## Main declarations

* `Matrix.verticalDet`: the row-ordered determinant of an `n × n` matrix over a (possibly
  noncommutative) ring `R`, multiplying entries from row `0` down to row `n - 1`.
* `Matrix.verticalDet_of_comm`, `Matrix.verticalDet_zero`, `Matrix.verticalDet_one`,
  `Matrix.verticalDet_two`, `Matrix.verticalDet_map`, `Matrix.verticalDet_submatrix_orderEmb`:
  specialization to commutative rings, low-dimensional formulas, ring-homomorphism functoriality,
  and compatibility with order-preserving principal submatrix embeddings.
* `Matrix.verticalDet_diagonal_X_add_map_C_eq_sum`,
  `Matrix.verticalDet_diagonal_X_add_map_C_coeff`: noncommutative minor expansion of
  `Matrix.verticalDet (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C)`.
* `Matrix.capelliEntry`, `Matrix.capelliMatrix`, `Matrix.capelliCharpoly`, `Matrix.capelliDet`,
  `Matrix.capelliElement`: the shifted matrix-unit entries
  `E_{i, j} - \delta_{i, j} ((n - 1 - 2i) / 2) \cdot 1`, the Capelli matrix `\mathcal{E}`,
  the Capelli characteristic polynomial `\det(X I_n + \mathcal{E})`, the Capelli determinant,
  and the Capelli elements `C_p` (`p`-th principal minor sums).
* `Matrix.capelliCharpoly_coeff`, `Matrix.capelliCharpoly_monic`,
  `Matrix.capelliCharpoly_natDegree`, `Matrix.capelliCharpoly_eq_sum`,
  `Matrix.capelliCharpoly_eval_of_commute`: coefficient identification, monicity, degree, and
  central specialization of the Capelli polynomial.
* `Matrix.capelliElement_zero`, `Matrix.capelliElement_one`, `Matrix.capelliElement_two`,
  `Matrix.capelliElement_self`, `Matrix.capelliElement_gt`: explicit evaluations of the
  Capelli elements, including vanishing of the trace shift in `C_1`.
* `Matrix.lie_ι_single_single`, `Matrix.mul_sub_mul_map_ι_single`, `Matrix.commute_map_ι_single`,
  `Matrix.map_capelliElement`, `Matrix.lift_capelliElement`, `Matrix.glLiftOfLinearMap`,
  `Matrix.glLiftOfUnits`, `Matrix.capelliElement_one_mem_center`,
  `Matrix.capelliDet_two_mem_center`: commutator relations in `U(\mathfrak{gl}_n(R))`,
  ergonomic evaluation bridges for `UniversalEnvelopingAlgebra.lift`, and centrality checks for
  `C_1` and the `2 × 2` Capelli determinant.
-/

public section

namespace Matrix

section

/-- The row-ordered (vertical) determinant of an `n × n` matrix `M` over an arbitrary ring `R`,
multiplying entries in increasing row order from `0` to `n - 1`. -/
def verticalDet {R : Type*} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : R) * ((List.finRange n).map fun i ↦ M i (σ i)).prod

/-- Definitional expansion of `Matrix.verticalDet`. -/
theorem verticalDet_def {R : Type*} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.verticalDet =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : R) * ((List.finRange n).map fun i ↦ M i (σ i)).prod := by
  unfold verticalDet
  rfl

/-- Over a commutative ring, the row-ordered determinant agrees with `Matrix.det`. -/
theorem verticalDet_of_comm {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.verticalDet = M.det := by
  rw [verticalDet_def, ← Matrix.det_transpose M, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Fin.prod_univ_def]

/-- The row-ordered determinant of a `0 × 0` matrix is `1`. -/
@[simp, grind =]
theorem verticalDet_zero {R : Type*} [Ring R] (M : Matrix (Fin 0) (Fin 0) R) :
    M.verticalDet = 1 := by
  simp [verticalDet_def]

/-- The row-ordered determinant of a `1 × 1` matrix is its unique entry. -/
@[simp, grind =]
theorem verticalDet_one {R : Type*} [Ring R] (M : Matrix (Fin 1) (Fin 1) R) :
    M.verticalDet = M 0 0 := by
  simp [verticalDet_def, List.finRange_succ]

/-- Explicit formula `M 0 0 * M 1 1 - M 0 1 * M 1 0` for the row-ordered determinant of a
`2 × 2` matrix over a possibly noncommutative ring. -/
theorem verticalDet_two {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.verticalDet = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  have huniv :
      (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  rw [verticalDet_def, huniv, Finset.sum_pair (by decide)]
  simp [List.finRange_succ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    sub_eq_add_neg]

/-- The row-ordered determinant of a diagonal matrix is the ordered product of its diagonal
entries. -/
theorem verticalDet_diagonal {R : Type*} [Ring R] {n : ℕ} (d : Fin n → R) :
    (Matrix.diagonal d).verticalDet = ((List.finRange n).map d).prod := by
  rw [verticalDet_def]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) ?_ ?_).trans ?_
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hσ)
    have hzero : (0 : R) ∈ (List.finRange n).map fun j ↦ Matrix.diagonal d j (σ j) := by
      refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
      exact Matrix.diagonal_apply_ne d (Ne.symm hi)
    rw [List.prod_eq_zero hzero, mul_zero]
  · intro h1
    exact absurd (Finset.mem_univ 1) h1
  · simp

/-- The row-ordered determinant of the `n × n` identity matrix is `1`. -/
@[simp]
theorem verticalDet_one_matrix {R : Type*} [Ring R] {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).verticalDet = 1 := by
  rw [← Matrix.diagonal_one, verticalDet_diagonal]
  simp

/-- The row-ordered determinant of the `n × n` zero matrix vanishes when `0 < n`. -/
theorem verticalDet_zero_matrix {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) :
    (0 : Matrix (Fin n) (Fin n) R).verticalDet = 0 := by
  rw [← Matrix.diagonal_zero, verticalDet_diagonal]
  exact List.prod_eq_zero <| List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩

/-- Applying a unital ring homomorphism entrywise commutes with `Matrix.verticalDet`. -/
theorem verticalDet_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (M.map f).verticalDet = f M.verticalDet := by
  simp only [verticalDet_def, map_sum, map_mul, map_intCast, map_list_prod, List.map_map,
    Function.comp_def, Matrix.map_apply]

private lemma list_map_prod_filter_of_eq_one {α R : Type*} [Monoid R] (p : α → Bool)
    (g : α → R) :
    ∀ l : List α, (∀ x ∈ l, p x = false → g x = 1) →
      (l.map g).prod = ((l.filter p).map g).prod
  | [], _ => rfl
  | x :: xs, hx => by
    have hxs : ∀ y ∈ xs, p y = false → g y = 1 :=
      fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    cases hpx : p x
    · have hgx : g x = 1 := hx x List.mem_cons_self hpx
      have hf : (x :: xs).filter p = xs.filter p :=
        List.filter_cons_of_neg (by simp [hpx])
      simp only [List.map_cons, List.prod_cons, hgx, one_mul, hf,
        list_map_prod_filter_of_eq_one p g xs hxs]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons_of_pos hpx,
        list_map_prod_filter_of_eq_one p g xs hxs]

private lemma list_filter_finRange_eq_map {n k : ℕ} (s : Finset (Fin n)) (e : Fin k ↪o Fin n)
    (he : Finset.image e Finset.univ = s) :
    (List.finRange n).filter (fun i ↦ decide (i ∈ s)) = (List.finRange k).map e := by
  let l : List (Fin n) := (List.finRange n).filter (fun i ↦ decide (i ∈ s))
  have hl_nodup : l.Nodup := (List.nodup_finRange n).filter _
  have hl_toFinset : l.toFinset = s := by
    ext i
    simp [l]
  have hl_pw : l.Pairwise (· ≤ ·) := by
    have hlt : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa using hij
    exact (hlt.imp fun h ↦ le_of_lt h).filter _
  have hs_sort : s.sort = l := by
    rw [← hl_toFinset]
    exact (List.toFinset_sort (· ≤ ·) hl_nodup).mpr hl_pw
  have hs_card : s.card = k := by
    rw [← he, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have he_eq : e = s.orderEmbOfFin hs_card :=
    Finset.orderEmbOfFin_unique' hs_card fun a ↦ he ▸ Finset.mem_image_of_mem e (Finset.mem_univ a)
  change l = (List.finRange k).map e
  rw [← hs_sort, he_eq, Finset.listMap_orderEmbOfFin_finRange]

private lemma sum_perm_viaFintypeEmbedding {R : Type*} [AddCommMonoid R] {n k : ℕ}
    (e : Fin k ↪ Fin n) (F : Equiv.Perm (Fin n) → R)
    (hzero : ∀ σ : Equiv.Perm (Fin n), (∃ i, i ∉ Set.range e ∧ σ i ≠ i) → F σ = 0) :
    ∑ σ : Equiv.Perm (Fin n), F σ = ∑ τ : Equiv.Perm (Fin k), F (τ.viaFintypeEmbedding e) := by
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ ↦ ∀ i, i ∉ Set.range e → σ i = i)
  have hsub : ∑ σ : Equiv.Perm (Fin n), F σ = ∑ σ ∈ S, F σ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hσ
    rcases hσ with ⟨i, hi, hne⟩
    exact hzero σ ⟨i, hi, hne⟩
  rw [hsub]
  refine (Finset.sum_bij (fun τ _ ↦ τ.viaFintypeEmbedding e) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro τ _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ e hi
  · intro τ₁ _ τ₂ _ hτ
    refine Equiv.Perm.ext fun a ↦ e.injective ?_
    have hcongr := DFunLike.congr_fun hτ (e a)
    simpa only [Equiv.Perm.viaFintypeEmbedding_apply_image] using hcongr
  · intro σ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hrange : ∀ a : Fin k, σ (e a) ∈ Set.range e := by
      intro a
      by_contra hnot
      have hfix : σ (σ (e a)) = σ (e a) := hσ _ hnot
      exact hnot ⟨a, (σ.injective hfix).symm⟩
    have hinv_fix : ∀ i, i ∉ Set.range e → σ⁻¹ i = i := fun i hi ↦
      (σ.symm_apply_eq).mpr (hσ i hi).symm
    have hrange_inv : ∀ a : Fin k, σ⁻¹ (e a) ∈ Set.range e := by
      intro a
      by_contra hnot
      have hfix : σ⁻¹ (σ⁻¹ (e a)) = σ⁻¹ (e a) := hinv_fix _ hnot
      exact hnot ⟨a, (σ⁻¹.injective hfix).symm⟩
    let g := Equiv.ofInjective e e.injective
    have hg : ∀ y : Set.range e, e (g.symm y) = y.1 :=
      fun y ↦ congrArg Subtype.val (g.apply_symm_apply y)
    let τ : Equiv.Perm (Fin k) :=
      { toFun := fun a ↦ g.symm ⟨σ (e a), hrange a⟩
        invFun := fun a ↦ g.symm ⟨σ⁻¹ (e a), hrange_inv a⟩
        left_inv := fun a ↦ e.injective <| by
          dsimp only
          rw [hg]
          dsimp only
          rw [hg]
          dsimp only
          simp
        right_inv := fun a ↦ e.injective <| by
          dsimp only
          rw [hg]
          dsimp only
          rw [hg]
          dsimp only
          simp }
    refine ⟨τ, Finset.mem_univ τ, ?_⟩
    refine Equiv.Perm.ext fun i ↦ ?_
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
      exact hg ⟨σ (e a), hrange a⟩
    · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ e hi, hσ i hi]

private lemma sum_perm_filter_submatrix_orderEmb {R : Type*} [Ring R] {n k : ℕ}
    (s : Finset (Fin n)) (e : Fin k ↪o Fin n) (he : Finset.image e Finset.univ = s)
    (M : Matrix (Fin n) (Fin n) R) :
    (∑ σ : Equiv.Perm (Fin n),
        (if ∀ i, i ∉ s → σ i = i then
          ((Equiv.Perm.sign σ : ℤ) : R) *
            (((List.finRange n).filter (fun i ↦ decide (i ∈ s))).map fun i ↦ M i (σ i)).prod
        else 0)) =
      (M.submatrix e e).verticalDet := by
  have hrange_iff : ∀ i : Fin n, i ∈ Set.range e ↔ i ∈ s := fun i ↦ by
    rw [← he]
    simp
  rw [sum_perm_viaFintypeEmbedding e.toEmbedding]
  · rw [verticalDet_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hfix : ∀ i, i ∉ s → (τ.viaFintypeEmbedding e.toEmbedding) i = i := fun i hi ↦
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ e.toEmbedding ((hrange_iff i).not.mpr hi)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hfix hn), Equiv.Perm.viaFintypeEmbedding_sign,
      list_filter_finRange_eq_map s e he, List.map_map]
    congr 2
    refine List.map_congr_left fun a _ ↦ ?_
    change M (e a) ((τ.viaFintypeEmbedding e.toEmbedding) (e.toEmbedding a)) =
      (M.submatrix e e) a (τ a)
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Matrix.submatrix_apply]
    rfl
  · intro σ ⟨i, hi, hne⟩
    have his : i ∉ s := (hrange_iff i).not.mp hi
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h i his) hne

/-- Compatibility of `Matrix.verticalDet` with order-preserving principal submatrix embeddings:
embedding via `e : Fin k ↪o Fin n` equals the row-ordered determinant of the `n × n` matrix
obtained by keeping rows in `Finset.image e Finset.univ` and setting outside rows to the
identity matrix. -/
theorem verticalDet_submatrix_orderEmb {R : Type*} [Ring R] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (e : Fin k ↪o Fin n) :
    (M.submatrix e e).verticalDet =
      (Matrix.of fun i j ↦
        if i ∈ Finset.image e Finset.univ then M i j else if i = j then 1 else 0).verticalDet := by
  let s : Finset (Fin n) := Finset.image e Finset.univ
  let A : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if i ∈ s then M i j else if i = j then 1 else 0
  change (M.submatrix e e).verticalDet = A.verticalDet
  rw [verticalDet_def A]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : R) * ((List.finRange n).map fun i ↦ A i (σ i)).prod =
        if ∀ i, i ∉ s → σ i = i then
          ((Equiv.Perm.sign σ : ℤ) : R) *
            (((List.finRange n).filter (fun i ↦ decide (i ∈ s))).map fun i ↦ M i (σ i)).prod
        else 0 := by
    intro σ
    split_ifs with hfix
    · congr 1
      have hprod1 : ((List.finRange n).map fun i ↦ A i (σ i)).prod =
          (((List.finRange n).filter (fun i ↦ decide (i ∈ s))).map fun i ↦ A i (σ i)).prod :=
        list_map_prod_filter_of_eq_one (fun i ↦ decide (i ∈ s)) (fun i ↦ A i (σ i))
          (List.finRange n) fun i _ hi ↦ by
            have his : i ∉ s := by simpa using hi
            simp [A, his, hfix i his]
      rw [hprod1]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have his : i ∈ s := by simpa [List.mem_filter] using hi
      simp [A, his]
    · push Not at hfix
      obtain ⟨i, his, hne⟩ := hfix
      have hzero : (0 : R) ∈ (List.finRange n).map fun j ↦ A j (σ j) := by
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        simp [A, his, hne.symm]
      rw [List.prod_eq_zero hzero, mul_zero]
  simp_rw [hterm]
  exact (sum_perm_filter_submatrix_orderEmb s e rfl M).symm

/-- Compatibility of `Matrix.verticalDet` with `Finset.orderEmbOfFin`. -/
theorem verticalDet_submatrix_orderEmbOfFin {R : Type*} [Ring R] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) (hs : s.card = k) :
    (M.submatrix (s.orderEmbOfFin hs) (s.orderEmbOfFin hs)).verticalDet =
      (Matrix.of fun i j ↦ if i ∈ s then M i j else if i = j then 1 else 0).verticalDet := by
  have he : Finset.image (s.orderEmbOfFin hs) Finset.univ = s :=
    Finset.image_orderEmbOfFin_univ s hs
  simpa only [he] using verticalDet_submatrix_orderEmb M (s.orderEmbOfFin hs)

/-- Re-indexing `s.orderEmbOfFin hs` to `s.orderEmbOfFin rfl` preserves `Matrix.verticalDet`. -/
theorem verticalDet_submatrix_orderEmbOfFin_cast {R : Type*} [Ring R] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) (hs : s.card = k) :
    (M.submatrix (s.orderEmbOfFin hs) (s.orderEmbOfFin hs)).verticalDet =
      (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).verticalDet := by
  rw [verticalDet_submatrix_orderEmbOfFin M s hs,
    verticalDet_submatrix_orderEmbOfFin M s rfl]

private lemma list_prod_comm_of_central {ι R : Type*} [Ring R] (a : ι → R)
    (ha : ∀ i (x : R), a i * x = x * a i) (l : List ι) (x : R) :
    (l.map a).prod * x = x * (l.map a).prod := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, ih]
    rw [← mul_assoc (a y) x _, ha y x, mul_assoc]

private lemma list_map_add_prod_of_central {ι R : Type*} [DecidableEq ι] [Ring R]
    (a b : ι → R) (ha : ∀ i (x : R), a i * x = x * a i) :
    ∀ l : List ι, l.Nodup →
      (l.map fun i ↦ a i + b i).prod =
        ∑ s ∈ l.toFinset.powerset,
          ((l.filter (fun i ↦ decide (i ∈ s))).map a).prod *
            ((l.filter (fun i ↦ decide (i ∉ s))).map b).prod
  | [], _ => by simp
  | x :: xs, hnodup => by
    have hx : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hxs_mem : x ∉ xs.toFinset := by simpa using hx
    have ih := list_map_add_prod_of_central a b ha xs hxs
    simp only [List.map_cons, List.prod_cons, add_mul, ih, Finset.mul_sum, List.toFinset_cons]
    rw [Finset.powerset_insert xs.toFinset x]
    have hdisj : Disjoint xs.toFinset.powerset
        (Finset.image (insert x) xs.toFinset.powerset) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_powerset] at hs1
      rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
      exact hxs_mem (hs1 (Finset.mem_insert_self x t))
    rw [Finset.sum_add_distrib, Finset.sum_union hdisj, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hxs_notin : x ∉ s := fun hmem ↦ hxs_mem ((Finset.mem_powerset.mp hs) hmem)
      simp only [List.filter_cons, hxs_notin, not_false_eq_true, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [← mul_assoc, ← list_prod_comm_of_central a ha _ (b x), mul_assoc]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hf1 : (x :: xs).filter (fun i ↦ decide (i ∈ insert x s)) =
            x :: xs.filter (fun i ↦ decide (i ∈ s)) := by
          simp only [List.filter_cons, Finset.mem_insert, true_or, decide_true, ↓reduceIte]
          congr 1
          refine List.filter_congr fun y hy ↦ ?_
          have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
          simp [hyx]
        have hf2 : (x :: xs).filter (fun i ↦ decide (i ∉ insert x s)) =
            xs.filter (fun i ↦ decide (i ∉ s)) := by
          simp only [List.filter_cons, Finset.mem_insert, true_or, not_true_eq_false, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          refine List.filter_congr fun y hy ↦ ?_
          have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
          simp [hyx]
        rw [hf1, hf2, List.map_cons, List.prod_cons, mul_assoc]
      · intro s hs t ht heq
        have hsx : x ∉ s := fun hmem ↦ hxs_mem ((Finset.mem_powerset.mp hs) hmem)
        have htx : x ∉ t := fun hmem ↦ hxs_mem ((Finset.mem_powerset.mp ht) hmem)
        have := congrArg (fun u ↦ Finset.erase u x) heq
        simpa [Finset.erase_insert hsx, Finset.erase_insert htx] using this

private lemma list_prod_filter_ite_X {R : Type*} [Ring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (t : Finset (Fin n)) :
    (((List.finRange n).filter (fun i ↦ decide (i ∈ t))).map
        fun i ↦ if i = σ i then (Polynomial.X : Polynomial R) else 0).prod =
      if ∀ i ∈ t, σ i = i then Polynomial.X ^ t.card else 0 := by
  split_ifs with hfix
  · have hall : ∀ p ∈ ((List.finRange n).filter (fun i ↦ decide (i ∈ t))).map
        (fun i ↦ if i = σ i then (Polynomial.X : Polynomial R) else 0),
        p = Polynomial.X := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
      have hit : i ∈ t := by simpa using hi
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hfix i hit).symm hne]
    have hlen : ((List.finRange n).filter (fun i ↦ decide (i ∈ t))).length = t.card := by
      have hnd : ((List.finRange n).filter (fun i ↦ decide (i ∈ t))).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext i
      simp
    have hmap_len : (((List.finRange n).filter (fun i ↦ decide (i ∈ t))).map
        fun i ↦ if i = σ i then (Polynomial.X : Polynomial R) else 0).length = t.card := by
      simpa using hlen
    rw [List.eq_replicate_iff.mpr ⟨hmap_len, hall⟩, List.prod_replicate]
  · push Not at hfix
    obtain ⟨i, hit, hne⟩ := hfix
    refine List.prod_eq_zero ?_
    refine List.mem_map.mpr ⟨i, ?_, by simp [hne.symm]⟩
    simp [List.mem_filter, hit]

/-- Full polynomial minor expansion of
`Matrix.verticalDet (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C)` over an
arbitrary (possibly noncommutative) ring `R`. -/
theorem verticalDet_diagonal_X_add_map_C_eq_sum {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C).verticalDet =
      ∑ s : Finset (Fin n),
        Polynomial.C ((M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).verticalDet) *
          Polynomial.X ^ (n - s.card) := by
  rw [verticalDet_def]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ((List.finRange n).map fun i ↦
          ((Matrix.diagonal (fun _ ↦ Polynomial.X) :
              Matrix (Fin n) (Fin n) (Polynomial R)) + M.map Polynomial.C) i (σ i)).prod =
        ∑ s : Finset (Fin n),
          (if ∀ i, i ∉ s → σ i = i then
            Polynomial.X ^ (n - s.card) *
              Polynomial.C (((List.finRange n).filter (fun i ↦ decide (i ∈ s))).map
                fun i ↦ M i (σ i)).prod
          else 0) := by
    intro σ
    have hcent : ∀ (i : Fin n) (p : Polynomial R),
        (if i = σ i then (Polynomial.X : Polynomial R) else 0) * p =
          p * (if i = σ i then (Polynomial.X : Polynomial R) else 0) := by
      intro i p
      split_ifs <;> simp [Polynomial.X_mul]
    have hmap : ((List.finRange n).map fun i ↦
        ((Matrix.diagonal (fun _ ↦ Polynomial.X) :
            Matrix (Fin n) (Fin n) (Polynomial R)) + M.map Polynomial.C) i (σ i)) =
        (List.finRange n).map fun i ↦
          (if i = σ i then Polynomial.X else 0) + Polynomial.C (M i (σ i)) := by
      refine List.map_congr_left fun i _ ↦ ?_
      simp [Matrix.diagonal_apply]
    rw [hmap, list_map_add_prod_of_central _ _ hcent _ (List.nodup_finRange n)]
    have hpow : (List.finRange n).toFinset.powerset = Finset.univ := by
      ext t
      simp
    rw [hpow]
    let eCompl : Finset (Fin n) ≃ Finset (Fin n) :=
      ⟨compl, compl, compl_compl, compl_compl⟩
    refine Fintype.sum_equiv eCompl _ _ fun t ↦ ?_
    have hcard : n - (eCompl t).card = t.card := by
      have hle : t.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ t
      simp [eCompl, Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self hle]
    have hforall : (∀ i, i ∉ eCompl t → σ i = i) ↔ ∀ i ∈ t, σ i = i := by
      simp [eCompl]
    have hf_eq : (List.finRange n).filter (fun i ↦ decide (i ∈ eCompl t)) =
        (List.finRange n).filter (fun i ↦ decide (i ∉ t)) := by
      refine List.filter_congr fun i _ ↦ ?_
      simp [eCompl]
    simp only [hcard, hforall, hf_eq]
    rw [list_prod_filter_ite_X σ t]
    split_ifs with hfix
    · congr 1
      rw [map_list_prod Polynomial.C, List.map_map]
      rfl
    · rw [zero_mul]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : Polynomial R) *
          (if ∀ i, i ∉ s → σ i = i then
            Polynomial.X ^ (n - s.card) *
              Polynomial.C (((List.finRange n).filter (fun i ↦ decide (i ∈ s))).map
                fun i ↦ M i (σ i)).prod
          else 0) =
        Polynomial.X ^ (n - s.card) *
          Polynomial.C (if ∀ i, i ∉ s → σ i = i then
            ((Equiv.Perm.sign σ : ℤ) : R) *
              (((List.finRange n).filter (fun i ↦ decide (i ∈ s))).map fun i ↦ M i (σ i)).prod
          else 0) := by
    intro σ
    split_ifs with hfix
    · rw [← map_intCast (Polynomial.C : R →+* Polynomial R),
        Polynomial.X_pow_mul_C, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.X_pow_mul_C]
    · simp
  simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
  rw [sum_perm_filter_submatrix_orderEmb s (s.orderEmbOfFin rfl)
    (Finset.image_orderEmbOfFin_univ s rfl) M]
  exact Polynomial.X_pow_mul_C _ _

/-- Coefficient formula for
`Matrix.verticalDet (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C)`: for `p ≤ n`,
the coefficient of `X ^ (n - p)` is the sum of the `p × p` principal row-ordered minors. -/
theorem verticalDet_diagonal_X_add_map_C_coeff {R : Type*} [Ring R] {n p : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hp : p ≤ n) :
    (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C).verticalDet.coeff (n - p) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).verticalDet := by
  rw [verticalDet_diagonal_X_add_map_C_eq_sum M, Polynomial.finsetSum_coeff]
  have hterm : ∀ s : Finset (Fin n),
      (Polynomial.C ((M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).verticalDet) *
          Polynomial.X ^ (n - s.card)).coeff (n - p) =
        if s.card = p then
          (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).verticalDet
        else 0 := by
    intro s
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
    have hcard : s.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ s
    have hiff : n - s.card = n - p ↔ s.card = p := by omega
    simp [hiff]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp [Finset.mem_powersetCard]

/-- Coefficients above degree `n` in
`Matrix.verticalDet (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C)` vanish. -/
theorem verticalDet_diagonal_X_add_map_C_coeff_of_gt {R : Type*} [Ring R] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hk : n < k) :
    (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C).verticalDet.coeff k = 0 := by
  rw [verticalDet_diagonal_X_add_map_C_eq_sum M, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
  have hne : n - s.card ≠ k := by omega
  simp [hne]

/-- The polynomial `Matrix.verticalDet (Matrix.diagonal (fun _ ↦ X) + M.map C)` is monic. -/
theorem verticalDet_diagonal_X_add_map_C_monic {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C).verticalDet.Monic := by
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    exact verticalDet_diagonal_X_add_map_C_coeff_of_gt M hk
  · have h := verticalDet_diagonal_X_add_map_C_coeff M (Nat.zero_le n)
    simpa only [Nat.sub_zero, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.card_empty, verticalDet_zero] using h

/-- Over any nontrivial ring,
`Matrix.verticalDet (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C)` has natural
degree `n`. -/
theorem verticalDet_diagonal_X_add_map_C_natDegree {R : Type*} [Ring R] [Nontrivial R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    (Matrix.diagonal (fun _ ↦ Polynomial.X) + M.map Polynomial.C).verticalDet.natDegree = n :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
      verticalDet_diagonal_X_add_map_C_coeff_of_gt M hk)
    (by
      have h := verticalDet_diagonal_X_add_map_C_coeff M (Nat.zero_le n)
      simp only [Nat.sub_zero, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.card_empty, verticalDet_zero] at h
      rw [h]
      exact one_ne_zero)

end

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `(i, j)`-entry of the `n × n` Capelli matrix in `U(\mathfrak{gl}_n(R))` (with `2 ≠ 0` in
`R`), namely `ι(E_{i, j}) - \delta_{i, j} ((n - 1 - 2i) / 2) \cdot 1`. -/
noncomputable def capelliEntry (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (i j : Fin n) :
    UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) :=
  let _ : Invertible (2 : R) := invertibleOfNonzero (NeZero.ne (2 : R))
  UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R)) -
    if i = j then
      (((n : R) - 1 - 2 * (i : R)) * ⅟(2 : R)) •
        (1 : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R))
    else 0

/-- Definitional expansion of `Matrix.capelliEntry`. -/
theorem capelliEntry_def (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (i j : Fin n) :
    capelliEntry R n i j =
      UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R)) -
        if i = j then
          (((n : R) - 1 - 2 * (i : R)) / 2) •
            (1 : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R))
        else 0 := by
  unfold capelliEntry
  split_ifs <;> simp [invOf_eq_inv, div_eq_mul_inv]

/-- Diagonal entries of `Matrix.capelliEntry`. -/
@[simp, grind =]
theorem capelliEntry_diag (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (i : Fin n) :
    capelliEntry R n i i =
      UniversalEnvelopingAlgebra.ι R (Matrix.single i i (1 : R)) -
        (((n : R) - 1 - 2 * (i : R)) / 2) •
          (1 : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) := by
  simp [capelliEntry_def]

/-- Off-diagonal entries of `Matrix.capelliEntry` have zero shift. -/
@[simp]
theorem capelliEntry_of_ne (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) {i j : Fin n}
    (hij : i ≠ j) :
    capelliEntry R n i j = UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R)) := by
  simp [capelliEntry_def, hij]

/-- The `n × n` Capelli matrix with entries in `U(\mathfrak{gl}_n(R))`. -/
noncomputable def capelliMatrix (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    Matrix (Fin n) (Fin n) (UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) :=
  Matrix.of (capelliEntry R n)

/-- Definitional expansion of `Matrix.capelliMatrix`. -/
theorem capelliMatrix_def (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliMatrix R n = Matrix.of (capelliEntry R n) := by unfold capelliMatrix; rfl

/-- Entry formula for `Matrix.capelliMatrix`. -/
@[simp, grind =]
theorem capelliMatrix_apply (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (i j : Fin n) :
    capelliMatrix R n i j = capelliEntry R n i j := by unfold capelliMatrix; rfl

/-- The Capelli characteristic polynomial
`\det^{\mathrm{vert}}(X \cdot I_n + \mathcal{E}) \in U(\mathfrak{gl}_n(R))[X]`. -/
noncomputable def capelliCharpoly (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    Polynomial (UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) :=
  verticalDet
    (Matrix.diagonal (fun _ ↦ Polynomial.X) + (capelliMatrix R n).map Polynomial.C)

/-- Definitional expansion of `Matrix.capelliCharpoly`. -/
theorem capelliCharpoly_def (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliCharpoly R n =
      verticalDet
        (Matrix.diagonal (fun _ ↦ Polynomial.X) + (capelliMatrix R n).map Polynomial.C) := by
  unfold capelliCharpoly; rfl

/-- The `n × n` Capelli determinant in `U(\mathfrak{gl}_n(R))`. -/
noncomputable def capelliDet (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) :=
  verticalDet (capelliMatrix R n)

/-- Definitional expansion of `Matrix.capelliDet`. -/
theorem capelliDet_def (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliDet R n = verticalDet (capelliMatrix R n) := by unfold capelliDet; rfl

/-- The `p`-th Capelli element in `U(\mathfrak{gl}_n(R))`, defined as the sum of the `p × p`
principal row-ordered minors of `Matrix.capelliMatrix R n`. -/
noncomputable def capelliElement (R : Type*) [Field R] [NeZero (2 : R)] (n p : ℕ) :
    UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
    verticalDet ((capelliMatrix R n).submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl))

/-- Definitional expansion of `Matrix.capelliElement`. -/
theorem capelliElement_def (R : Type*) [Field R] [NeZero (2 : R)] (n p : ℕ) :
    capelliElement R n p =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        verticalDet
          ((capelliMatrix R n).submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) := by
  unfold capelliElement; rfl

private lemma nontrivial_uea (R L : Type*) [CommRing R] [Nontrivial R]
    [LieRing L] [LieAlgebra R L] : Nontrivial (UniversalEnvelopingAlgebra R L) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (UniversalEnvelopingAlgebra.lift R (0 : L →ₗ⁅R⁆ R)) h
  simp only [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- For `p ≤ n`, the coefficient of `X ^ (n - p)` in `Matrix.capelliCharpoly R n` equals
`Matrix.capelliElement R n p`. -/
theorem capelliCharpoly_coeff (R : Type*) [Field R] [NeZero (2 : R)] {n p : ℕ} (hp : p ≤ n) :
    (capelliCharpoly R n).coeff (n - p) = capelliElement R n p := by
  rw [capelliCharpoly_def, capelliElement_def]
  exact verticalDet_diagonal_X_add_map_C_coeff (capelliMatrix R n) hp

/-- Coefficients of `Matrix.capelliCharpoly R n` above degree `n` vanish. -/
theorem capelliCharpoly_coeff_of_gt (R : Type*) [Field R] [NeZero (2 : R)] {n k : ℕ}
    (hk : n < k) :
    (capelliCharpoly R n).coeff k = 0 := by
  rw [capelliCharpoly_def]
  exact verticalDet_diagonal_X_add_map_C_coeff_of_gt (capelliMatrix R n) hk

/-- `Matrix.capelliCharpoly R n` is monic. -/
theorem capelliCharpoly_monic (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    (capelliCharpoly R n).Monic := by
  rw [capelliCharpoly_def]
  exact verticalDet_diagonal_X_add_map_C_monic (capelliMatrix R n)

/-- `Matrix.capelliCharpoly R n` has natural degree `n`. -/
theorem capelliCharpoly_natDegree (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    (capelliCharpoly R n).natDegree = n := by
  have hnt : Nontrivial (UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) :=
    nontrivial_uea R _
  rw [capelliCharpoly_def]
  exact verticalDet_diagonal_X_add_map_C_natDegree (capelliMatrix R n)

/-- Polynomial expansion
`capelliCharpoly R n = ∑ p ∈ range (n + 1), C (capelliElement R n p) * X ^ (n - p)`. -/
theorem capelliCharpoly_eq_sum (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliCharpoly R n =
      ∑ p ∈ Finset.range (n + 1),
        Polynomial.C (capelliElement R n p) * Polynomial.X ^ (n - p) := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ n
  · have hp : n - k ≤ n := Nat.sub_le n k
    have hkk : n - (n - k) = k := Nat.sub_sub_self hk
    rw [← hkk, capelliCharpoly_coeff R hp, hkk]
    symm
    refine (Finset.sum_eq_single (n - k) ?_ ?_).trans ?_
    · intro p hp_mem _
      have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem)
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
      have hne : n - p ≠ k := by omega
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) hnot
    · rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
        ite_eq_left_iff.mpr fun hne ↦ absurd hkk hne]
  · have hgt : n < k := Nat.lt_of_not_ge hk
    rw [capelliCharpoly_coeff_of_gt R hgt]
    refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
    have hne : n - p ≠ k := by omega
    simp [hne]

/-- Evaluating `Matrix.capelliCharpoly R n` at a central element `t` gives
`Matrix.verticalDet (Matrix.diagonal (fun _ ↦ t) + Matrix.capelliMatrix R n)`. -/
theorem capelliCharpoly_eval_of_commute (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ)
    {t : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)}
    (ht : ∀ a : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R), Commute a t) :
    (capelliCharpoly R n).eval t =
      verticalDet (Matrix.diagonal (fun _ ↦ t) + capelliMatrix R n) := by
  let ev : Polynomial (UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) →+*
      UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) :=
    Polynomial.eval₂RingHom' (RingHom.id _) t fun a ↦ by simpa using ht a
  have hev : (capelliCharpoly R n).eval t = ev (capelliCharpoly R n) := rfl
  rw [hev, capelliCharpoly_def, ← verticalDet_map ev]
  congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [ev]

/-- Evaluating `Matrix.capelliCharpoly R n` at a scalar `algebraMap R _ r` gives
`Matrix.verticalDet (Matrix.diagonal (fun _ ↦ algebraMap R _ r) + Matrix.capelliMatrix R n)`. -/
theorem capelliCharpoly_eval_algebraMap (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (r : R) :
    (capelliCharpoly R n).eval (algebraMap R _ r) =
      verticalDet (Matrix.diagonal (fun _ ↦ algebraMap R _ r) + capelliMatrix R n) :=
  capelliCharpoly_eval_of_commute R n fun _ ↦ (Algebra.commutes r _).symm

/-- Evaluating `Matrix.capelliCharpoly R n` at `0` recovers `Matrix.capelliDet R n`. -/
@[simp]
theorem capelliCharpoly_eval_zero (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    (capelliCharpoly R n).eval 0 = capelliDet R n := by
  have h0 := capelliCharpoly_eval_of_commute R n (t := 0) fun a ↦ Commute.zero_right a
  simpa [capelliDet_def] using h0

/-- The `0 × 0` Capelli determinant is `1`. -/
@[simp, grind =]
theorem capelliDet_zero (R : Type*) [Field R] [NeZero (2 : R)] : capelliDet R 0 = 1 := by
  rw [capelliDet_def, verticalDet_zero]

/-- The `1 × 1` Capelli determinant is `ι(E_{0, 0})`. -/
@[simp, grind =]
theorem capelliDet_one (R : Type*) [Field R] [NeZero (2 : R)] :
    capelliDet R 1 = UniversalEnvelopingAlgebra.ι R (Matrix.single (0 : Fin 1) 0 1) := by
  rw [capelliDet_def, verticalDet_one, capelliMatrix_apply, capelliEntry_diag]; simp

/-- The `2 × 2` Capelli determinant is
`capelliEntry R 2 0 0 * capelliEntry R 2 1 1 - ι(E_{0, 1}) * ι(E_{1, 0})`. -/
theorem capelliDet_two (R : Type*) [Field R] [NeZero (2 : R)] :
    capelliDet R 2 =
      capelliEntry R 2 0 0 * capelliEntry R 2 1 1 -
        UniversalEnvelopingAlgebra.ι R (Matrix.single (0 : Fin 2) 1 1) *
          UniversalEnvelopingAlgebra.ι R (Matrix.single (1 : Fin 2) 0 1) := by
  rw [capelliDet_def, verticalDet_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [h01, h10]

/-- The `0`-th Capelli element is `1`. -/
@[simp, grind =]
theorem capelliElement_zero (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliElement R n 0 = 1 := by
  simp [capelliElement_def]

/-- Capelli elements vanish for `n < p`. -/
@[simp]
theorem capelliElement_gt (R : Type*) [Field R] [NeZero (2 : R)] {n p : ℕ} (hp : n < p) :
    capelliElement R n p = 0 := by
  rw [capelliElement_def, Finset.powersetCard_eq_empty.mpr (by simpa using hp), Finset.sum_empty]

/-- The `n`-th Capelli element equals `Matrix.capelliDet R n`. -/
@[simp]
theorem capelliElement_self (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliElement R n n = capelliDet R n := by
  rw [capelliElement_def, capelliDet_def]
  have huniv : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [huniv, Finset.sum_singleton]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  rw [← verticalDet_submatrix_orderEmbOfFin_cast (capelliMatrix R n) Finset.univ hcard]
  have he : ∀ i : Fin n, (Finset.univ : Finset (Fin n)).orderEmbOfFin hcard i = i := fun i ↦
    congrFun (Finset.orderEmbOfFin_unique hcard (fun _ ↦ Finset.mem_univ _) strictMono_id).symm i
  have hsub : (capelliMatrix R n).submatrix
      ((Finset.univ : Finset (Fin n)).orderEmbOfFin hcard)
      ((Finset.univ : Finset (Fin n)).orderEmbOfFin hcard) = capelliMatrix R n := by
    ext a b
    simp [he]
  rw [hsub]

private lemma sum_shift_eq_zero (R : Type*) [Field R] (n : ℕ) :
    ∑ i : Fin n, (((n : R) - 1 - 2 * (i : R)) / 2) = 0 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hnum : ∑ i : Fin n, ((n : R) - 1 - 2 * (i : R)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((n : R) - 1 - 2 * (i : R)))]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, show (∑ i ∈ Finset.range n, (i : R)) =
        ((∑ i ∈ Finset.range n, i : ℕ) : R) by simp]
    have hmul2 : 2 * ((∑ i ∈ Finset.range n, i : ℕ) : R) = ((n * (n - 1) : ℕ) : R) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, mul_comm 2 _, Finset.sum_range_id_mul_two]
    rw [hmul2]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  rw [hnum, zero_mul]

/-- The first Capelli element equals the trace `\sum_i \iota(E_{i, i})`, as the diagonal shifts
cancel in the trace. -/
theorem capelliElement_one (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliElement R n 1 =
      ∑ i : Fin n, UniversalEnvelopingAlgebra.ι R (Matrix.single i i (1 : R)) := by
  rw [capelliElement_def, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ i : Fin n,
      verticalDet ((capelliMatrix R n).submatrix
        (({i} : Finset (Fin n)).orderEmbOfFin rfl)
        (({i} : Finset (Fin n)).orderEmbOfFin rfl)) = capelliEntry R n i i := fun i ↦ by
    rw [← verticalDet_submatrix_orderEmbOfFin_cast (capelliMatrix R n) {i}
        (Finset.card_singleton i),
      verticalDet_one, Matrix.submatrix_apply, Finset.orderEmbOfFin_singleton, capelliMatrix_apply]
  simp_rw [hterm, capelliEntry_diag, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_shift_eq_zero,
    zero_smul, sub_zero]

/-- Explicit expansion of the second Capelli element over `Finset.powersetCard 2`. -/
theorem capelliElement_two_eq_sum_powersetCard (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliElement R n 2 =
      ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).attach,
        let e := s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
        capelliEntry R n (e 0) (e 0) * capelliEntry R n (e 1) (e 1) -
          UniversalEnvelopingAlgebra.ι R (Matrix.single (e 0) (e 1) 1) *
            UniversalEnvelopingAlgebra.ι R (Matrix.single (e 1) (e 0) 1) := by
  rw [capelliElement_def, ← Finset.sum_attach ((Finset.univ : Finset (Fin n)).powersetCard 2)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
  rw [← verticalDet_submatrix_orderEmbOfFin_cast (capelliMatrix R n) s.1 hs2, verticalDet_two]
  have hne : s.1.orderEmbOfFin hs2 0 ≠ s.1.orderEmbOfFin hs2 1 :=
    ((s.1.orderEmbOfFin hs2).strictMono (by decide : (0 : Fin 2) < 1)).ne
  simp [hne, hne.symm]

/-- Explicit ordered-pair formula for the second Capelli element `C_2` as a sum over `i < j`. -/
theorem capelliElement_two (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliElement R n 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (capelliEntry R n i i * capelliEntry R n j j -
          UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R)) *
            UniversalEnvelopingAlgebra.ι R (Matrix.single j i (1 : R))) := by
  rw [capelliElement_two_eq_sum_powersetCard]
  have hpair : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (capelliEntry R n i i * capelliEntry R n j j -
        UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R)) *
          UniversalEnvelopingAlgebra.ι R (Matrix.single j i (1 : R)))) =
      ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun x ↦ x.1 < x.2),
        (capelliEntry R n x.1 x.1 * capelliEntry R n x.2 x.2 -
          UniversalEnvelopingAlgebra.ι R (Matrix.single x.1 x.2 (1 : R)) *
            UniversalEnvelopingAlgebra.ι R (Matrix.single x.2 x.1 (1 : R))) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  rw [hpair]
  refine (Finset.sum_bij
    (fun (x : Fin n × Fin n) hx ↦
      ⟨{x.1, x.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair (Finset.mem_filter.mp hx).2.ne⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_).symm
  · intro x₁ hx₁ x₂ hx₂ heq
    have hlt₁ : x₁.1 < x₁.2 := (Finset.mem_filter.mp hx₁).2
    have hlt₂ : x₂.1 < x₂.2 := (Finset.mem_filter.mp hx₂).2
    have hset : ({x₁.1, x₁.2} : Finset (Fin n)) = {x₂.1, x₂.2} := congrArg Subtype.val heq
    have hm1 : x₁.1 ∈ ({x₂.1, x₂.2} : Finset (Fin n)) := hset ▸ by simp
    have hm2 : x₂.1 ∈ ({x₁.1, x₁.2} : Finset (Fin n)) := hset.symm ▸ by simp
    have hn1 : x₁.2 ∈ ({x₂.1, x₂.2} : Finset (Fin n)) := hset ▸ by simp
    have hn2 : x₂.2 ∈ ({x₁.1, x₁.2} : Finset (Fin n)) := hset.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1 hn2
    ext <;> omega
  · intro s _
    have hs2 : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
    rcases Finset.card_eq_two.mp hs2 with ⟨a, b, hab, hs_eq⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Subtype.ext hs_eq.symm⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Subtype.ext (by simp [hs_eq, Finset.pair_comm])⟩
  · intro x hx
    have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    have hc : ({x.1, x.2} : Finset (Fin n)).card = 2 := Finset.card_pair hlt.ne
    let f : Fin 2 → Fin n := ![x.1, x.2]
    have hf_mem : ∀ k : Fin 2, f k ∈ ({x.1, x.2} : Finset (Fin n)) := fun k ↦ by
      fin_cases k <;> simp [f]
    have hf_mono : StrictMono f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [f]
    have heq : f = ({x.1, x.2} : Finset (Fin n)).orderEmbOfFin hc :=
      Finset.orderEmbOfFin_unique hc hf_mem hf_mono
    have he0 : ({x.1, x.2} : Finset (Fin n)).orderEmbOfFin hc 0 = x.1 := by rw [← heq]; rfl
    have he1 : ({x.1, x.2} : Finset (Fin n)).orderEmbOfFin hc 1 = x.2 := by rw [← heq]; rfl
    dsimp only
    rw [he0, he1]

end

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie bracket of canonical matrix-unit generators in `U(\mathfrak{gl}_m(R))`. -/
theorem lie_ι_single_single {R m : Type*} [CommRing R] [DecidableEq m] [Fintype m]
    (a b i j : m) (c d : R) :
    ⁅UniversalEnvelopingAlgebra.ι R (Matrix.single a b c),
        UniversalEnvelopingAlgebra.ι R (Matrix.single i j d)⁆ =
      UniversalEnvelopingAlgebra.ι R
        ((if b = i then Matrix.single a j (c * d) else 0) -
          if j = a then Matrix.single i b (d * c) else 0) := by
  rw [← LieHom.map_lie, Matrix.lie_single_single]

/-- Ring commutator of images of matrix units under any (possibly non-unital) ring homomorphism
from `U(\mathfrak{gl}_m(R))`. -/
theorem mul_sub_mul_map_ι_single {R m B F : Type*} [CommRing R] [DecidableEq m] [Fintype m]
    [NonUnitalRing B] [FunLike F (UniversalEnvelopingAlgebra R (Matrix m m R)) B]
    [NonUnitalRingHomClass F (UniversalEnvelopingAlgebra R (Matrix m m R)) B]
    (ρ : F) (a b i j : m) (c d : R) :
    ρ (UniversalEnvelopingAlgebra.ι R (Matrix.single a b c)) *
          ρ (UniversalEnvelopingAlgebra.ι R (Matrix.single i j d)) -
        ρ (UniversalEnvelopingAlgebra.ι R (Matrix.single i j d)) *
          ρ (UniversalEnvelopingAlgebra.ι R (Matrix.single a b c)) =
      ρ (UniversalEnvelopingAlgebra.ι R
        ((if b = i then Matrix.single a j (c * d) else 0) -
          if j = a then Matrix.single i b (d * c) else 0)) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie, Matrix.lie_single_single]

/-- Images of matrix units `E_{a, b}` and `E_{i, j}` commute whenever `b ≠ i` and `j ≠ a`. -/
theorem commute_map_ι_single {R m B F : Type*} [CommRing R] [DecidableEq m] [Fintype m]
    [NonUnitalRing B] [FunLike F (UniversalEnvelopingAlgebra R (Matrix m m R)) B]
    [NonUnitalRingHomClass F (UniversalEnvelopingAlgebra R (Matrix m m R)) B]
    (ρ : F) {a b i j : m} (hbi : b ≠ i) (hja : j ≠ a) (c d : R) :
    Commute (ρ (UniversalEnvelopingAlgebra.ι R (Matrix.single a b c)))
      (ρ (UniversalEnvelopingAlgebra.ι R (Matrix.single i j d))) :=
  TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero ρ <| by
    simp [Matrix.lie_single_single, hbi, hja]

/-- Canonical matrix units `ι(E_{a, b})` and `ι(E_{i, j})` commute in `U(\mathfrak{gl}_m(R))`
whenever `b ≠ i` and `j ≠ a`. -/
theorem commute_ι_single {R m : Type*} [CommRing R] [DecidableEq m] [Fintype m]
    {a b i j : m} (hbi : b ≠ i) (hja : j ≠ a) (c d : R) :
    Commute (UniversalEnvelopingAlgebra.ι R (Matrix.single a b c))
      (UniversalEnvelopingAlgebra.ι R (Matrix.single i j d)) :=
  commute_map_ι_single (RingHom.id _) hbi hja c d

/-- Entries `capelliEntry R n a b` and `capelliEntry R n i j` commute whenever `b ≠ i` and
`j ≠ a`. -/
theorem commute_capelliEntry_of_disjoint (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ)
    {a b i j : Fin n} (hbi : b ≠ i) (hja : j ≠ a) :
    Commute (capelliEntry R n a b) (capelliEntry R n i j) := by
  rw [capelliEntry_def, capelliEntry_def]
  have h1 : Commute (UniversalEnvelopingAlgebra.ι R (Matrix.single a b (1 : R)))
      (UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R))) :=
    commute_ι_single hbi hja 1 1
  have hc1 : ∀ x : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R),
      Commute x (if i = j then
        (((n : R) - 1 - 2 * (i : R)) / 2) •
          (1 : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) else 0) := fun x ↦ by
    split_ifs
    · rw [Algebra.smul_def, mul_one]
      exact (Algebra.commutes _ x).symm
    · exact Commute.zero_right x
  have hc2 : ∀ x : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R),
      Commute (if a = b then
        (((n : R) - 1 - 2 * (a : R)) / 2) •
          (1 : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) else 0) x := fun x ↦ by
    split_ifs
    · rw [Algebra.smul_def, mul_one]
      exact Algebra.commutes _ x
    · exact Commute.zero_left x
  exact (h1.sub_right (hc1 _)).sub_left (hc2 _)

/-- Evaluating `Matrix.capelliEntry` under an `R`-algebra homomorphism out of
`U(\mathfrak{gl}_n(R))`. -/
theorem map_capelliEntry {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A] {n : ℕ}
    (F : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] A) (i j : Fin n) :
    F (capelliEntry R n i j) =
      F (UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R))) -
        if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0 := by
  rw [capelliEntry_def, map_sub]
  congr 1
  split_ifs <;> simp

/-- Evaluating `Matrix.capelliDet` under an `R`-algebra homomorphism out of
`U(\mathfrak{gl}_n(R))`. -/
theorem map_capelliDet {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A] {n : ℕ}
    (F : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] A) :
    F (capelliDet R n) = verticalDet ((capelliMatrix R n).map F) := by
  rw [capelliDet_def]
  change F.toRingHom (capelliMatrix R n).verticalDet = _
  rw [← verticalDet_map F.toRingHom]; rfl

/-- Evaluating `Matrix.capelliElement` under an `R`-algebra homomorphism out of
`U(\mathfrak{gl}_n(R))`. -/
theorem map_capelliElement {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A]
    {n p : ℕ} (F : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] A) :
    F (capelliElement R n p) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        verticalDet (((capelliMatrix R n).submatrix
          (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).map F) := by
  rw [capelliElement_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change F.toRingHom _ = _
  rw [← verticalDet_map F.toRingHom]; rfl

/-- Pushing `Matrix.capelliCharpoly` forward along an `R`-algebra homomorphism out of
`U(\mathfrak{gl}_n(R))`. -/
theorem map_capelliCharpoly {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A]
    {n : ℕ} (F : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] A) :
    (capelliCharpoly R n).map F.toRingHom =
      verticalDet (Matrix.diagonal (fun _ ↦ Polynomial.X) +
        ((capelliMatrix R n).map F).map Polynomial.C) := by
  rw [capelliCharpoly_def]
  change Polynomial.mapRingHom F.toRingHom _ = _
  rw [← verticalDet_map (Polynomial.mapRingHom F.toRingHom)]
  congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Polynomial.coe_mapRingHom]
  split_ifs <;> simp

/-- Evaluating `Matrix.capelliCharpoly` along an `R`-algebra homomorphism `F` at a central target
element `t : A`. -/
theorem eval₂_capelliCharpoly_of_commute {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A]
    [Algebra R A] {n : ℕ} (F : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] A)
    {t : A} (ht : ∀ a : A, Commute a t) :
    Polynomial.eval₂ F.toRingHom t (capelliCharpoly R n) =
      verticalDet (Matrix.diagonal (fun _ ↦ t) + (capelliMatrix R n).map F) := by
  let ev : Polynomial (UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) →+* A :=
    Polynomial.eval₂RingHom' F.toRingHom t fun a ↦ ht (F a)
  have hev :
      Polynomial.eval₂ F.toRingHom t (capelliCharpoly R n) = ev (capelliCharpoly R n) := rfl
  rw [hev, capelliCharpoly_def, ← verticalDet_map ev]
  congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [ev]

/-- Evaluating `Matrix.capelliCharpoly` along an `R`-algebra homomorphism `F` at a scalar
`algebraMap R A r`. -/
theorem eval₂_capelliCharpoly_algebraMap {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A]
    [Algebra R A] {n : ℕ}
    (F : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] A) (r : R) :
    Polynomial.eval₂ F.toRingHom (algebraMap R A r) (capelliCharpoly R n) =
      verticalDet
        (Matrix.diagonal (fun _ ↦ algebraMap R A r) + (capelliMatrix R n).map F) :=
  eval₂_capelliCharpoly_of_commute F fun _ ↦ (Algebra.commutes r _).symm

/-- Evaluating `Matrix.capelliCharpoly` along an `R`-algebra homomorphism `F` at `0` recovers
`F (Matrix.capelliDet R n)`. -/
theorem eval₂_capelliCharpoly_zero {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A]
    [Algebra R A] {n : ℕ} (F : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R) →ₐ[R] A) :
    Polynomial.eval₂ F.toRingHom 0 (capelliCharpoly R n) = F (capelliDet R n) := by
  have h := eval₂_capelliCharpoly_of_commute F (t := 0) fun a ↦ Commute.zero_right a
  simpa [map_capelliDet] using h

/-- Evaluating `Matrix.capelliEntry` under `UniversalEnvelopingAlgebra.lift R f`. -/
theorem lift_capelliEntry {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A]
    {n : ℕ} (f : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ A) (i j : Fin n) :
    UniversalEnvelopingAlgebra.lift R f (capelliEntry R n i j) =
      f (Matrix.single i j (1 : R)) -
        if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0 := by
  rw [map_capelliEntry, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- Entrywise image of `Matrix.capelliMatrix` under `UniversalEnvelopingAlgebra.lift R f`. -/
theorem lift_capelliMatrix_map {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A]
    {n : ℕ} (f : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ A) :
    (capelliMatrix R n).map (UniversalEnvelopingAlgebra.lift R f) =
      Matrix.of fun i j ↦
        f (Matrix.single i j (1 : R)) -
          if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0 := by
  ext i j; exact lift_capelliEntry f i j

/-- Evaluating `Matrix.capelliDet` under `UniversalEnvelopingAlgebra.lift R f`. -/
theorem lift_capelliDet {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A] {n : ℕ}
    (f : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ A) :
    UniversalEnvelopingAlgebra.lift R f (capelliDet R n) =
      verticalDet (Matrix.of fun i j ↦
        f (Matrix.single i j (1 : R)) -
          if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0) := by
  rw [map_capelliDet, lift_capelliMatrix_map]

/-- Evaluating `Matrix.capelliElement` under `UniversalEnvelopingAlgebra.lift R f`. -/
theorem lift_capelliElement {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A]
    {n p : ℕ} (f : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ A) :
    UniversalEnvelopingAlgebra.lift R f (capelliElement R n p) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        verticalDet ((Matrix.of fun i j ↦
          f (Matrix.single i j (1 : R)) -
            if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0).submatrix
          (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) := by
  rw [map_capelliElement]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; ext a b; exact lift_capelliEntry f _ _

/-- Pushing `Matrix.capelliCharpoly` forward along `UniversalEnvelopingAlgebra.lift R f`. -/
theorem lift_capelliCharpoly {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A] [Algebra R A]
    {n : ℕ} (f : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ A) :
    (capelliCharpoly R n).map (UniversalEnvelopingAlgebra.lift R f).toRingHom =
      verticalDet (Matrix.diagonal (fun _ ↦ Polynomial.X) +
        (Matrix.of fun i j ↦
          f (Matrix.single i j (1 : R)) -
            if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0).map
          Polynomial.C) := by
  rw [map_capelliCharpoly, lift_capelliMatrix_map]

/-- Evaluating `Matrix.capelliEntry` on any Lie module `M` via
`TauCeti.UniversalEnvelopingAlgebra.representation`. -/
theorem representation_capelliEntry (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module R M] [LieRingModule (Matrix (Fin n) (Fin n) R) M]
    [LieModule R (Matrix (Fin n) (Fin n) R) M] (i j : Fin n) :
    TauCeti.UniversalEnvelopingAlgebra.representation R (Matrix (Fin n) (Fin n) R) M
        (capelliEntry R n i j) =
      LieModule.toEnd R (Matrix (Fin n) (Fin n) R) M (Matrix.single i j (1 : R)) -
        if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : Module.End R M) else 0 := by
  rw [TauCeti.UniversalEnvelopingAlgebra.representation_def, lift_capelliEntry]

/-- Evaluating `Matrix.capelliDet` on any Lie module `M` via
`TauCeti.UniversalEnvelopingAlgebra.representation`. -/
theorem representation_capelliDet (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module R M] [LieRingModule (Matrix (Fin n) (Fin n) R) M]
    [LieModule R (Matrix (Fin n) (Fin n) R) M] :
    TauCeti.UniversalEnvelopingAlgebra.representation R (Matrix (Fin n) (Fin n) R) M
        (capelliDet R n) =
      verticalDet (Matrix.of fun i j ↦
        LieModule.toEnd R (Matrix (Fin n) (Fin n) R) M (Matrix.single i j (1 : R)) -
          if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : Module.End R M) else 0) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.representation_def, lift_capelliDet]

/-- Evaluating `Matrix.capelliElement` on any Lie module `M` via
`TauCeti.UniversalEnvelopingAlgebra.representation`. -/
theorem representation_capelliElement (R : Type*) [Field R] [NeZero (2 : R)] (n p : ℕ)
    (M : Type*) [AddCommGroup M] [Module R M] [LieRingModule (Matrix (Fin n) (Fin n) R) M]
    [LieModule R (Matrix (Fin n) (Fin n) R) M] :
    TauCeti.UniversalEnvelopingAlgebra.representation R (Matrix (Fin n) (Fin n) R) M
        (capelliElement R n p) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        verticalDet ((Matrix.of fun i j ↦
          LieModule.toEnd R (Matrix (Fin n) (Fin n) R) M (Matrix.single i j (1 : R)) -
            if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : Module.End R M) else 0).submatrix
          (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.representation_def, lift_capelliElement]

/-- Construct a Lie homomorphism `Matrix m m R →ₗ⁅R⁆ A` from an `R`-linear map preserving
matrix commutators, without requiring the caller to supply `LieRing (Matrix m m R)`. -/
def glLieHomOfLinearMap {R A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (g : Matrix m m R →ₗ[R] A)
    (hg : ∀ X Y, g (X * Y - Y * X) = g X * g Y - g Y * g X) :
    Matrix m m R →ₗ⁅R⁆ A where
  __ := g
  map_lie' {x y} := hg x y

/-- Application rule for `Matrix.glLieHomOfLinearMap`. -/
theorem glLieHomOfLinearMap_apply {R A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (g : Matrix m m R →ₗ[R] A)
    (hg : ∀ X Y, g (X * Y - Y * X) = g X * g Y - g Y * g X) (X : Matrix m m R) :
    glLieHomOfLinearMap g hg X = g X := by unfold glLieHomOfLinearMap; rfl

/-- Lift an `R`-linear commutator-preserving map `Matrix m m R →ₗ[R] A` directly to an
`R`-algebra homomorphism `U(\mathfrak{gl}_m(R)) →ₐ[R] A`. -/
noncomputable def glLiftOfLinearMap {R A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (g : Matrix m m R →ₗ[R] A)
    (hg : ∀ X Y, g (X * Y - Y * X) = g X * g Y - g Y * g X) :
    UniversalEnvelopingAlgebra R (Matrix m m R) →ₐ[R] A :=
  UniversalEnvelopingAlgebra.lift R (glLieHomOfLinearMap g hg)

/-- Definitional expansion of `Matrix.glLiftOfLinearMap`. -/
theorem glLiftOfLinearMap_def {R A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (g : Matrix m m R →ₗ[R] A)
    (hg : ∀ X Y, g (X * Y - Y * X) = g X * g Y - g Y * g X) :
    glLiftOfLinearMap g hg = UniversalEnvelopingAlgebra.lift R (glLieHomOfLinearMap g hg) := by
  unfold glLiftOfLinearMap; rfl

/-- `Matrix.glLiftOfLinearMap g hg` sends `ι(X)` to `g X`. -/
theorem glLiftOfLinearMap_ι {R A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (g : Matrix m m R →ₗ[R] A)
    (hg : ∀ X Y, g (X * Y - Y * X) = g X * g Y - g Y * g X) (X : Matrix m m R) :
    glLiftOfLinearMap g hg (UniversalEnvelopingAlgebra.ι R X) = g X :=
  UniversalEnvelopingAlgebra.lift_ι_apply R _ X

/-- The `R`-linear map `Matrix m m R →ₗ[R] A` induced by a matrix-indexed family `E : m → m → A`
via `M ↦ ∑ i, ∑ j, M i j • E i j`. -/
def glLinearMapOfUnits (R : Type*) {A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype m] (E : m → m → A) : Matrix m m R →ₗ[R] A where
  toFun M := ∑ i : m, ∑ j : m, M i j • E i j
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul]

/-- Definitional expansion of `Matrix.glLinearMapOfUnits`. -/
theorem glLinearMapOfUnits_def (R : Type*) {A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype m] (E : m → m → A) (M : Matrix m m R) :
    glLinearMapOfUnits R E M = ∑ i : m, ∑ j : m, M i j • E i j := by
  unfold glLinearMapOfUnits; rfl

/-- `Matrix.glLinearMapOfUnits` sends `Matrix.single i j r` to `r • E i j`. -/
@[simp]
theorem glLinearMapOfUnits_single (R : Type*) {A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (E : m → m → A) (i j : m) (r : R) :
    glLinearMapOfUnits R E (Matrix.single i j r) = r • E i j := by
  rw [glLinearMapOfUnits_def]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.single_apply_of_row_ne ha.symm, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by
      rw [Matrix.single_apply_of_col_ne _ _ hb.symm, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.single_apply_same]

/-- A family `E : m → m → A` satisfying the `\mathfrak{gl}_m` matrix-unit commutation relations
makes `Matrix.glLinearMapOfUnits R E` preserve all matrix commutators. -/
theorem glLinearMapOfUnits_commutator (R : Type*) {A m : Type*} [CommRing R] [Ring A]
    [Algebra R A] [DecidableEq m] [Fintype m] (E : m → m → A)
    (hE : ∀ a b i j, E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if j = a then E i b else 0))
    (X Y : Matrix m m R) :
    glLinearMapOfUnits R E (X * Y - Y * X) =
      glLinearMapOfUnits R E X * glLinearMapOfUnits R E Y -
        glLinearMapOfUnits R E Y * glLinearMapOfUnits R E X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => simp only [add_mul, mul_add, add_sub_add_comm, map_add, hp, hq]
  | h_std_basis a b c =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q hp hq => simp only [mul_add, add_mul, add_sub_add_comm, map_add, hp, hq]
    | h_std_basis i j d =>
      have hcomm : Matrix.single a b c * Matrix.single i j d -
          Matrix.single i j d * Matrix.single a b c =
          ⁅Matrix.single a b c, Matrix.single i j d⁆ := rfl
      rw [hcomm, Matrix.lie_single_single, map_sub, glLinearMapOfUnits_single,
        glLinearMapOfUnits_single]
      have h1 : glLinearMapOfUnits R E (if b = i then Matrix.single a j (c * d) else 0) =
          if b = i then (c * d) • E a j else 0 := by split_ifs <;> simp
      have h2 : glLinearMapOfUnits R E (if j = a then Matrix.single i b (d * c) else 0) =
          if j = a then (d * c) • E i b else 0 := by split_ifs <;> simp
      rw [h1, h2]
      calc
        (if b = i then (c * d) • E a j else 0) - (if j = a then (d * c) • E i b else 0)
          = (c * d) • ((if b = i then E a j else 0) - (if j = a then E i b else 0)) := by
              rw [smul_sub, mul_comm d c]
              congr 1 <;> split_ifs <;> simp
        _ = (c * d) • (E a b * E i j - E i j * E a b) := by rw [hE a b i j]
        _ = (c • E a b) * (d • E i j) - (d • E i j) * (c • E a b) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
                Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm d c,
                ← smul_sub]

/-- Lift a family `E : m → m → A` satisfying the `\mathfrak{gl}_m` commutation relations
directly to an `R`-algebra homomorphism `U(\mathfrak{gl}_m(R)) →ₐ[R] A`. -/
noncomputable def glLiftOfUnits (R : Type*) {A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (E : m → m → A)
    (hE : ∀ a b i j, E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if j = a then E i b else 0)) :
    UniversalEnvelopingAlgebra R (Matrix m m R) →ₐ[R] A :=
  glLiftOfLinearMap (glLinearMapOfUnits R E) (glLinearMapOfUnits_commutator R E hE)

/-- Definitional expansion of `Matrix.glLiftOfUnits`. -/
theorem glLiftOfUnits_def (R : Type*) {A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (E : m → m → A)
    (hE : ∀ a b i j, E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if j = a then E i b else 0)) :
    glLiftOfUnits R E hE =
      glLiftOfLinearMap (glLinearMapOfUnits R E) (glLinearMapOfUnits_commutator R E hE) := by
  unfold glLiftOfUnits; rfl

/-- `Matrix.glLiftOfUnits` sends `ι(r • E_{i, j})` to `r • E i j`. -/
theorem glLiftOfUnits_ι_single (R : Type*) {A m : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq m] [Fintype m] (E : m → m → A)
    (hE : ∀ a b i j, E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if j = a then E i b else 0))
    (i j : m) (r : R) :
    glLiftOfUnits R E hE (UniversalEnvelopingAlgebra.ι R (Matrix.single i j r)) = r • E i j := by
  rw [glLiftOfUnits_def, glLiftOfLinearMap_ι, glLinearMapOfUnits_single]

/-- Evaluating `Matrix.capelliEntry` under `Matrix.glLiftOfUnits`. -/
theorem glLiftOfUnits_capelliEntry {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A]
    [Algebra R A] {n : ℕ} (E : Fin n → Fin n → A)
    (hE : ∀ a b i j, E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if j = a then E i b else 0))
    (i j : Fin n) :
    glLiftOfUnits R E hE (capelliEntry R n i j) =
      E i j - if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0 := by
  rw [map_capelliEntry, glLiftOfUnits_ι_single, one_smul]

/-- Evaluating `Matrix.capelliDet` under `Matrix.glLiftOfUnits`. -/
theorem glLiftOfUnits_capelliDet {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A]
    [Algebra R A] {n : ℕ} (E : Fin n → Fin n → A)
    (hE : ∀ a b i j, E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if j = a then E i b else 0)) :
    glLiftOfUnits R E hE (capelliDet R n) =
      verticalDet (Matrix.of fun i j ↦
        E i j - if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0) := by
  rw [map_capelliDet]; congr 1; ext i j; exact glLiftOfUnits_capelliEntry E hE i j

/-- Evaluating `Matrix.capelliElement` under `Matrix.glLiftOfUnits`. -/
theorem glLiftOfUnits_capelliElement {R A : Type*} [Field R] [NeZero (2 : R)] [Ring A]
    [Algebra R A] {n p : ℕ} (E : Fin n → Fin n → A)
    (hE : ∀ a b i j, E a b * E i j - E i j * E a b =
      (if b = i then E a j else 0) - (if j = a then E i b else 0)) :
    glLiftOfUnits R E hE (capelliElement R n p) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
        verticalDet ((Matrix.of fun i j ↦
          E i j - if i = j then (((n : R) - 1 - 2 * (i : R)) / 2) • (1 : A) else 0).submatrix
          (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) := by
  rw [map_capelliElement]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; ext a b; exact glLiftOfUnits_capelliEntry E hE _ _

/-- For any field `R` with `2 ≠ 0`, the first Capelli element `C_1 = ∑ i, ι(E_{i, i})` lies in
the center of `U(\mathfrak{gl}_n(R))`. -/
theorem capelliElement_one_mem_center (R : Type*) [Field R] [NeZero (2 : R)] (n : ℕ) :
    capelliElement R n 1 ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι, capelliElement_one]
  intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => simp only [map_add, lie_add, hp, hq, add_zero]
  | h_std_basis a b c =>
    have hsum_lie : ∀ (f : Fin n → UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R))
        (z : UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)),
        ⁅∑ i : Fin n, f i, z⁆ = ∑ i : Fin n, ⁅f i, z⁆ := fun f z ↦ by
      simp only [LieRing.of_associative_ring_bracket, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_sub_distrib]
    rw [hsum_lie]
    simp_rw [lie_ι_single_single, one_mul, mul_one]
    have hsum : (∑ i : Fin n, UniversalEnvelopingAlgebra.ι R
        ((if i = a then Matrix.single i b c else 0) -
          if b = i then Matrix.single a i c else 0)) =
        UniversalEnvelopingAlgebra.ι R (∑ i : Fin n,
          ((if i = a then Matrix.single i b c else 0) -
            if b = i then Matrix.single a i c else 0)) :=
      (map_sum (UniversalEnvelopingAlgebra.ι R).toLinearMap _ _).symm
    rw [hsum, Finset.sum_sub_distrib]; simp

/-- Over any field of characteristic different from `2`, the `2 × 2` Capelli determinant lies in
the center of `U(\mathfrak{gl}_2(R))`. -/
theorem capelliDet_two_mem_center (R : Type*) [Field R] [NeZero (2 : R)] :
    capelliDet R 2 ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (Matrix (Fin 2) (Fin 2) R)) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι, capelliDet_two]
  intro X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => simp only [map_add, lie_add, hp, hq, add_zero]
  | h_std_basis a b c =>
    have htwo : (2 : R) ≠ 0 := NeZero.ne 2
    let U := UniversalEnvelopingAlgebra R (Matrix (Fin 2) (Fin 2) R)
    let E : Fin 2 → Fin 2 → U :=
      fun i j ↦ UniversalEnvelopingAlgebra.ι R (Matrix.single i j (1 : R))
    have hsc : UniversalEnvelopingAlgebra.ι R (Matrix.single a b c) = c • E a b := by
      dsimp only [E]
      rw [show Matrix.single a b c = c • Matrix.single a b (1 : R) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]]
      exact map_smul (UniversalEnvelopingAlgebra.ι R).toLinearMap c _
    rw [hsc, lie_smul]
    suffices h : ⁅capelliEntry R 2 0 0 * capelliEntry R 2 1 1 -
        E 0 1 * E 1 0, E a b⁆ = 0 by rw [h, smul_zero]
    have hmul : ∀ x y z : U, ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := fun x y z ↦ by
      simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]; abel
    have hshift : ∀ (r : R) (z : U), ⁅r • (1 : U), z⁆ = 0 := fun r z ↦ by
      rw [LieRing.of_associative_ring_bracket, Algebra.smul_def, mul_one, Algebra.commutes,
        sub_self]
    have h00 : capelliEntry R 2 0 0 = E 0 0 - (2 : R)⁻¹ • (1 : U) := by
      rw [capelliEntry_diag]; congr 2
      simp only [Nat.cast_ofNat, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
      rw [show (2 : R) - 1 = 1 by ring, one_div]
    have h11 : capelliEntry R 2 1 1 = E 1 1 + (2 : R)⁻¹ • (1 : U) := by
      rw [capelliEntry_diag, sub_eq_add_neg, ← neg_smul]; congr 2
      have hnum : -((((2 : ℕ) : R) - 1 - 2 * ((1 : Fin 2) : R)) / 2) = 1 / (2 : R) := by
        simp only [Nat.cast_ofNat, Fin.val_one, Nat.cast_one, mul_one]; ring
      rw [hnum, one_div]
    have hle00 : ∀ z : U, ⁅capelliEntry R 2 0 0, z⁆ = ⁅E 0 0, z⁆ :=
      fun z ↦ by rw [h00, sub_lie, hshift, sub_zero]
    have hle11 : ∀ z : U, ⁅capelliEntry R 2 1 1, z⁆ = ⁅E 1 1, z⁆ :=
      fun z ↦ by rw [h11, add_lie, hshift, add_zero]
    have hE_comm : ∀ i j : Fin 2, ⁅E i j, E a b⁆ =
        (if j = a then E i b else 0) - if b = i then E a j else 0 := fun i j ↦ by
      dsimp only [E]
      rw [lie_ι_single_single, one_mul, map_sub]
      congr 1 <;> split_ifs <;> simp
    have hhalf : ∀ x : U, (2 : R)⁻¹ • x + (2 : R)⁻¹ • x = x :=
      fun x ↦ by rw [← add_smul, ← two_mul, mul_inv_cancel₀ htwo, one_smul]
    have h00_01 : E 0 1 * E 0 0 - E 0 0 * E 0 1 = -E 0 1 := by
      have := lie_ι_single_single (R := R) (0 : Fin 2) 1 0 0 1 1
      simpa [LieRing.of_associative_ring_bracket, E] using this
    have h11_10 : E 1 1 * E 1 0 - E 1 0 * E 1 1 = E 1 0 := by
      have := lie_ι_single_single (R := R) (1 : Fin 2) 1 1 0 1 1
      simpa [LieRing.of_associative_ring_bracket, E] using this
    rw [sub_lie, hmul, hmul, hle00, hle11, hE_comm 0 0, hE_comm 1 1, hE_comm 0 1, hE_comm 1 0,
      h00, h11]
    have h0ne1 : (0 : Fin 2) ≠ 1 := by decide
    have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
    have hFin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hFin2 a with rfl | rfl <;> rcases hFin2 b with rfl | rfl
    · simp [h0ne1, h1ne0]
    · simp only [↓reduceIte, h1ne0, sub_zero, zero_sub, mul_neg, mul_sub, sub_mul, mul_add,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
      rw [zero_mul, add_zero]
      have hid : -(E 0 0 * E 0 1 - (2 : R)⁻¹ • E 0 1) +
          (E 0 1 * E 1 1 + (2 : R)⁻¹ • E 0 1) - (E 0 1 * E 1 1 - E 0 1 * E 0 0) =
          (E 0 1 * E 0 0 - E 0 0 * E 0 1) + ((2 : R)⁻¹ • E 0 1 + (2 : R)⁻¹ • E 0 1) := by abel
      rw [hid, h00_01, hhalf, neg_add_cancel]
    · simp only [↓reduceIte, h0ne1, sub_zero, zero_sub, neg_mul, sub_mul, mul_add,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
      rw [mul_zero, zero_add, smul_neg]
      have hid : E 0 0 * E 1 0 - (2 : R)⁻¹ • E 1 0 +
          (-(E 1 0 * E 1 1) + -((2 : R)⁻¹ • E 1 0)) - (E 0 0 * E 1 0 - E 1 1 * E 1 0) =
          (E 1 1 * E 1 0 - E 1 0 * E 1 1) - ((2 : R)⁻¹ • E 1 0 + (2 : R)⁻¹ • E 1 0) := by abel
      rw [hid, h11_10, hhalf, sub_self]
    · simp [h0ne1, h1ne0]

end

end Matrix
