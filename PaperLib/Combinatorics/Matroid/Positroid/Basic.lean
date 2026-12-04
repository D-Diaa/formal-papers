module

public import PaperLib.Combinatorics.Matroid.GenericMatrix

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Positroids, Totally Nonnegative Maximal Minors, and Interval Transversal Matroids

This module develops totally nonnegative maximal minors of rectangular matrices over partially
ordered commutative rings, positroids over linearly ordered fields as column matroids of full-rank
totally nonnegative matrices, uniform-matroid and Plücker non-positroid witnesses, and the
Billey–Coskun theorem that every full-rank transversal matroid of order-connected intervals in
`Fin n` is a positroid over every linearly ordered field.

## Main declarations

- `PaperLib.Matrix.IsTotallyNonnegMaximal`, `PaperLib.Matrix.isTotallyNonnegMaximal_def`,
  `PaperLib.Matrix.isTotallyNonnegMaximal_iff`,
  `PaperLib.Matrix.IsTotallyNonnegMaximal.det_nonneg_of_strictMono`,
  `PaperLib.Matrix.IsTotallyNonnegMaximal.zero`, `PaperLib.Matrix.IsTotallyNonnegMaximal.one`,
  `PaperLib.Matrix.IsTotallyNonnegMaximal.mul_left`,
  `PaperLib.Matrix.IsTotallyNonnegMaximal.submatrix_col`,
  `PaperLib.Matrix.exists_isTotallyNonnegMaximal_and_not_isTotallyNonnegMaximal`:
  total nonnegativity of order-preserving maximal minors, closure properties, and `[Nontrivial]`
  witnesses.
- `PaperLib.Matroid.IsPositroid`, `PaperLib.Matroid.isPositroid_def`,
  `PaperLib.Matroid.isPositroid_iff`, `PaperLib.Matroid.IsPositroid.ground_eq`,
  `PaperLib.Matroid.IsPositroid.isRepresentableOver`, `PaperLib.Matroid.isPositroid_colMatroid`,
  `PaperLib.Matroid.isPositroid_unif`, `PaperLib.Matroid.not_isPositroid_alternatingParallel_fin4`,
  `PaperLib.Matroid.exists_isPositroid_and_not_isPositroid`:
  positroids over linearly ordered fields, uniform-matroid positroids via Vandermonde matrices,
  and a rank-2 non-positroid witness on `Fin 4` proved by the three-term Plücker identity.
- `PaperLib.Matroid.isPositroid_transversalMatroid_of_ordConnected`:
  the Billey–Coskun theorem showing that any full-rank transversal matroid of order-connected
  intervals in `Fin n` is a positroid over every linearly ordered field `K`.
-/

public section

open Set Function
open scoped Matrix

/-! ### 1. Totally Nonnegative Maximal Minors -/

namespace PaperLib.Matrix

open _root_.Matrix

section TotallyNonnegMaximal

variable {K : Type*} [CommRing K] [PartialOrder K] {k m n : ℕ}

/-- A `k × n` matrix `M` over a partially ordered commutative ring `K` has *totally nonnegative
maximal minors* if every `k × k` submatrix selected by an order-preserving column embedding
`e : Fin k ↪o Fin n` has nonnegative determinant. -/
@[expose]
def IsTotallyNonnegMaximal (M : Matrix (Fin k) (Fin n) K) : Prop :=
  ∀ e : Fin k ↪o Fin n, 0 ≤ (M.submatrix id e).det

/-- Definitional unfolding of `PaperLib.Matrix.IsTotallyNonnegMaximal`. -/
theorem isTotallyNonnegMaximal_def (M : Matrix (Fin k) (Fin n) K) :
    IsTotallyNonnegMaximal M = (∀ e : Fin k ↪o Fin n, 0 ≤ (M.submatrix id e).det) := rfl

/-- Characterization of `PaperLib.Matrix.IsTotallyNonnegMaximal`. -/
@[grind =]
theorem isTotallyNonnegMaximal_iff {M : Matrix (Fin k) (Fin n) K} :
    IsTotallyNonnegMaximal M ↔ ∀ e : Fin k ↪o Fin n, 0 ≤ (M.submatrix id e).det := Iff.rfl

/-- Applying `IsTotallyNonnegMaximal` to any strictly monotone column selector `f : Fin k → Fin n`.
-/
theorem IsTotallyNonnegMaximal.det_nonneg_of_strictMono {M : Matrix (Fin k) (Fin n) K}
    (hM : IsTotallyNonnegMaximal M) {f : Fin k → Fin n} (hf : StrictMono f) :
    0 ≤ (M.submatrix id f).det :=
  hM (OrderEmbedding.ofStrictMono f hf)

/-- The zero `k × n` matrix has totally nonnegative maximal minors whenever `0 ≤ (1 : K)`. -/
theorem IsTotallyNonnegMaximal.zero [ZeroLEOneClass K] :
    IsTotallyNonnegMaximal (0 : Matrix (Fin k) (Fin n) K) := by
  intro e
  cases k with
  | zero => simp
  | succ k' =>
    have hsub : ((0 : Matrix (Fin (k' + 1)) (Fin n) K).submatrix id e) = 0 := rfl
    rw [hsub, Matrix.det_zero]

/-- The identity matrix `1 : Matrix (Fin k) (Fin k) K` has totally nonnegative maximal minors
whenever `0 ≤ (1 : K)`. -/
theorem IsTotallyNonnegMaximal.one [ZeroLEOneClass K] :
    IsTotallyNonnegMaximal (1 : Matrix (Fin k) (Fin k) K) := by
  intro e
  have he : ⇑e = id := by
    cases k with
    | zero => funext i; exact i.elim0
    | succ k' =>
      have hmono : ∀ i : Fin (k' + 1), (i : ℕ) ≤ (e i : ℕ) := by
        intro i
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ j ih =>
          have hlt : (e j.castSucc : ℕ) < (e j.succ : ℕ) :=
            e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
      have hge : ∀ i : Fin (k' + 1), (e i : ℕ) ≤ (i : ℕ) := by
        intro i
        induction i using Fin.reverseInduction with
        | last => exact Nat.le_of_lt_succ (e (Fin.last k')).isLt
        | cast j ih =>
          have hlt : (e j.castSucc : ℕ) < (e j.succ : ℕ) :=
            e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j))
          exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt ih)
      funext i
      exact Fin.ext (le_antisymm (hge i) (hmono i))
  have hsub : (1 : Matrix (Fin k) (Fin k) K).submatrix id e = 1 := by
    ext i j
    simp [submatrix_apply, he]
    rfl
  rw [hsub, det_one]
  exact zero_le_one

/-- Left multiplication by a `k × k` matrix of nonnegative determinant preserves
`PaperLib.Matrix.IsTotallyNonnegMaximal`. -/
theorem IsTotallyNonnegMaximal.mul_left [IsOrderedRing K] {U : Matrix (Fin k) (Fin k) K}
    {M : Matrix (Fin k) (Fin n) K} (hU : 0 ≤ U.det) (hM : IsTotallyNonnegMaximal M) :
    IsTotallyNonnegMaximal (U * M) := by
  intro e
  have hsub : (U * M).submatrix id e = U * M.submatrix id e := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hsub, det_mul]
  exact mul_nonneg hU (hM e)

/-- Restricting columns along an order-preserving embedding preserves
`PaperLib.Matrix.IsTotallyNonnegMaximal`. -/
theorem IsTotallyNonnegMaximal.submatrix_col {M : Matrix (Fin k) (Fin n) K}
    (hM : IsTotallyNonnegMaximal M) (g : Fin m ↪o Fin n) :
    IsTotallyNonnegMaximal (M.submatrix id g) := by
  intro e
  have hsub : (M.submatrix id g).submatrix id e = M.submatrix id (e.trans g) := rfl
  rw [hsub]
  exact hM (e.trans g)

/-- Non-vacuity and non-tautology witnesses for `PaperLib.Matrix.IsTotallyNonnegMaximal` over `ℤ` on
`Fin 2 × Fin 2`. -/
theorem exists_isTotallyNonnegMaximal_and_not_isTotallyNonnegMaximal :
    (∃ M : Matrix (Fin 2) (Fin 2) ℤ, IsTotallyNonnegMaximal M) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsTotallyNonnegMaximal M) := by
  refine ⟨⟨1, IsTotallyNonnegMaximal.one⟩, ?_⟩
  let S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1
  refine ⟨S, fun hS ↦ ?_⟩
  have h0 := hS (OrderIso.refl (Fin 2)).toOrderEmbedding
  have hdet : (S.submatrix id (OrderIso.refl (Fin 2)).toOrderEmbedding).det = -1 := by
    rw [Matrix.det_fin_two]
    simp [S]
  omega

end TotallyNonnegMaximal

end PaperLib.Matrix

/-! ### 2. Positroids, Uniform Matroids, and the Plücker Counterexample -/

namespace PaperLib.Matroid

open _root_.Matroid
open PaperLib.Matrix

private lemma range_orderEmbOfFin_eq {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) : Set.range (s.orderEmbOfFin hs) = (s : Set α) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem s hs i
  · intro hx
    rw [← Finset.image_orderEmbOfFin_univ s hs] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, rfl⟩

section PositroidDef

/-- A matroid `M` on `Fin n` is a *positroid* over an ordered field `K` if its ground set
is `Set.univ` and it is realized as the column matroid of a full-rank `k × n` matrix over `K`
whose order-preserving `k × k` maximal minors are all nonnegative. -/
@[expose]
def IsPositroid (K : Type*) [Field K] [PartialOrder K]
    {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  M.E = Set.univ ∧
    ∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) K),
      IsTotallyNonnegMaximal A ∧ M.rank = k ∧ M = A.colMatroid

/-- Definitional unfolding of `PaperLib.Matroid.IsPositroid`. -/
theorem isPositroid_def (K : Type*) [Field K] [PartialOrder K]
    {n : ℕ} (M : Matroid (Fin n)) :
    IsPositroid K M =
      (M.E = Set.univ ∧
        ∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) K),
          IsTotallyNonnegMaximal A ∧ M.rank = k ∧ M = A.colMatroid) := rfl

/-- Characterization of `PaperLib.Matroid.IsPositroid`. -/
@[grind =]
theorem isPositroid_iff (K : Type*) [Field K] [PartialOrder K]
    {n : ℕ} {M : Matroid (Fin n)} :
    IsPositroid K M ↔
      M.E = Set.univ ∧
        ∃ (k : ℕ) (A : Matrix (Fin k) (Fin n) K),
          IsTotallyNonnegMaximal A ∧ M.rank = k ∧ M = A.colMatroid := Iff.rfl

end PositroidDef

section PositroidBasic

variable {K : Type*} [Field K] [PartialOrder K]

/-- Every positroid on `Fin n` has ground set `Set.univ`. -/
theorem IsPositroid.ground_eq {n : ℕ} {M : Matroid (Fin n)} (hM : IsPositroid K M) :
    M.E = Set.univ :=
  hM.1

/-- Every positroid over `K` is linearly representable over `K`. -/
theorem IsPositroid.isRepresentableOver {n : ℕ} {M : Matroid (Fin n)} (hM : IsPositroid K M) :
    M.IsRepresentableOver K := by
  obtain ⟨_, k, A, _, _, rfl⟩ := hM
  exact A.colMatroid_isRepresentableOver

/-- The column matroid of any full-rank `k × n` matrix with totally nonnegative maximal minors is a
positroid. -/
theorem isPositroid_colMatroid {k n : ℕ} {A : Matrix (Fin k) (Fin n) K}
    (hTNN : IsTotallyNonnegMaximal A) (hrk : A.colMatroid.rank = k) :
    IsPositroid K A.colMatroid :=
  ⟨Matrix.colMatroid_ground A, k, A, hTNN, hrk, rfl⟩

end PositroidBasic

section PositroidExamples

/-- Every uniform matroid `Matroid.unif k n` with `k ≤ n` is a positroid over any linearly ordered
field `K`, realized by the `k × n` transposed Vandermonde matrix `(j : K) ^ (i : ℕ)`. -/
theorem isPositroid_unif (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k n : ℕ} (hk : k ≤ n) : IsPositroid K (Matroid.unif k n) := by
  let A : Matrix (Fin k) (Fin n) K := Matrix.of fun i j ↦ ((j : ℕ) : K) ^ (i : ℕ)
  have hdet_pos : ∀ e : Fin k ↪o Fin n, 0 < (A.submatrix id e).det := by
    intro e
    have htr : (A.submatrix id e)ᵀ = Matrix.vandermonde (fun j : Fin k ↦ ((e j : ℕ) : K)) := by
      ext j i
      simp [A, Matrix.vandermonde_apply]
    rw [← Matrix.det_transpose, htr, Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hlt : (e i : ℕ) < (e j : ℕ) := e.strictMono hij
    exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hTNN : IsTotallyNonnegMaximal A := fun e ↦ (hdet_pos e).le
  have heq : Matroid.unif k n = A.colMatroid := by
    refine Matroid.ext_isBase (by simp) fun B _ ↦ ?_
    rw [Matroid.unif_isBase_iff hk]
    constructor
    · intro hcard
      have hBfin : B.Finite := Set.toFinite B
      have hcard' : hBfin.toFinset.card = k := by
        have h1 : (hBfin.toFinset.card : ℕ∞) = k := by
          rw [← Set.ncard_coe_finset, hBfin.coe_toFinset, hBfin.cast_ncard_eq, hcard]
        exact Nat.cast_inj.mp h1
      let e : Fin k ↪o Fin n := hBfin.toFinset.orderEmbOfFin hcard'
      have hrange : Set.range e = B :=
        (range_orderEmbOfFin_eq hcard').trans hBfin.coe_toFinset
      rw [← hrange]
      exact Matrix.colMatroid_isBase_of_det_ne_zero A (hdet_pos e).ne'
    · intro hB
      have hBfin : B.Finite := Set.toFinite B
      have hle : A.colMatroid.rank ≤ k := by
        simpa using Matrix.colMatroid_rank_le A
      have hge : k ≤ A.colMatroid.rank := by
        let e₀ : Fin k ↪o Fin n := Fin.castLEOrderEmb hk
        have hbase₀ : A.colMatroid.IsBase (Set.range e₀) :=
          Matrix.colMatroid_isBase_of_det_ne_zero A (hdet_pos e₀).ne'
        have hnc := hbase₀.ncard_eq_rank
        rw [Set.ncard_range_of_injective e₀.injective, Nat.card_eq_fintype_card,
          Fintype.card_fin] at hnc
        exact hnc.le
      have hrk : A.colMatroid.rank = k := le_antisymm hle hge
      rw [← hBfin.cast_ncard_eq, hB.ncard_eq_rank, hrk]
  have hrk : (Matroid.unif k n).rank = k := by
    let e₀ : Fin k ↪o Fin n := Fin.castLEOrderEmb hk
    have hbase₀ : (Matroid.unif k n).IsBase (Set.range e₀) := by
      rw [Matroid.unif_isBase_iff hk, ← (Set.finite_range e₀).cast_ncard_eq,
        Set.ncard_range_of_injective e₀.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hnc := hbase₀.ncard_eq_rank
    rw [Set.ncard_range_of_injective e₀.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    exact hnc.symm
  exact ⟨Matroid.unif_ground k n, k, A, hTNN, hrk, heq⟩

private def alternatingPairFamily : Fin 2 → Set (Fin 4) :=
  fun i ↦ if i = 0 then {0, 2} else {1, 3}

/-- The rank-2 transversal matroid on `Fin 4` with non-interval parallel classes `{0, 2}` and
`{1, 3}` (bases `{0, 1}, {1, 2}, {2, 3}, {0, 3}`) is not a positroid over any linearly ordered
field `K`, because any totally nonnegative realization violates the three-term Plücker identity
`p_{02} p_{13} = p_{01} p_{23} + p_{03} p_{12}`. This also demonstrates sharpness of the
order-connectedness hypothesis in `PaperLib.Matroid.isPositroid_transversalMatroid_of_ordConnected`.
-/
theorem not_isPositroid_alternatingParallel_fin4
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ IsPositroid K (transversalMatroid (Set.univ : Set (Fin 4))
        (fun i : Fin 2 ↦ if i = 0 then ({0, 2} : Set (Fin 4)) else {1, 3})) := by
  let M : Matroid (Fin 4) := transversalMatroid Set.univ alternatingPairFamily
  change ¬ IsPositroid K M
  rintro ⟨_, k, A, hTNN, hrk, hMA⟩
  have hind_pair : ∀ (a b : Fin 4), a ∈ ({0, 2} : Set (Fin 4)) → b ∈ ({1, 3} : Set (Fin 4)) →
      M.Indep ({a, b} : Set (Fin 4)) := by
    intro a b ha hb
    have hab : a ≠ b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    rw [transversalMatroid_indep_iff]
    refine ⟨Set.subset_univ _, fun x ↦ if (x : Fin 4) = a then 0 else 1, ?_, ?_⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · intro ⟨x, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simpa [alternatingPairFamily] using ha
      · simpa [alternatingPairFamily, hab.symm] using hb
  have hM_rk : M.rank = 2 := by
    refine le_antisymm ?_ ?_
    · simpa using transversalMatroid_rank_le (Set.univ : Set (Fin 4)) alternatingPairFamily
    · have hle := (hind_pair 0 1 (by simp) (by simp)).encard_le_eRank
      rw [← M.cast_rank_eq, Set.encard_pair (by decide : (0 : Fin 4) ≠ 1)] at hle
      exact Nat.cast_le.mp hle
  have hk2 : k = 2 := hrk.symm.trans hM_rk
  subst hk2
  let pairEmb : ∀ (a b : Fin 4), a < b → Fin 2 ↪o Fin 4 := fun a b hab ↦
    OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then a else b) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
  have hpair0 : ∀ (a b : Fin 4) (hab : a < b), pairEmb a b hab 0 = a := fun _ _ _ ↦ rfl
  have hpair1 : ∀ (a b : Fin 4) (hab : a < b), pairEmb a b hab 1 = b := fun _ _ _ ↦ rfl
  let p : Fin 4 → Fin 4 → K := fun a b ↦ A 0 a * A 1 b - A 0 b * A 1 a
  have hp_eq : ∀ (a b : Fin 4) (hab : a < b),
      p a b = (A.submatrix id (pairEmb a b hab)).det := by
    intro a b hab
    rw [Matrix.det_fin_two]
    simp [p, hpair0, hpair1]
  have hrange_pair : ∀ (a b : Fin 4) (hab : a < b),
      Set.range (pairEmb a b hab) = ({a, b} : Set (Fin 4)) := by
    intro a b hab
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (hpair0 a b hab)
      · exact Or.inr (hpair1 a b hab)
    · rintro (rfl | rfl)
      · exact ⟨0, hpair0 x b hab⟩
      · exact ⟨1, hpair1 a x hab⟩
  have hp_pos : ∀ (a b : Fin 4) (hab : a < b),
      M.Indep ({a, b} : Set (Fin 4)) → 0 < p a b := by
    intro a b hab hind
    rw [hp_eq a b hab]
    have hnn : 0 ≤ (A.submatrix id (pairEmb a b hab)).det := hTNN (pairEmb a b hab)
    rw [hMA, ← hrange_pair a b hab] at hind
    have hne : (A.submatrix id (pairEmb a b hab)).det ≠ 0 :=
      (Matrix.colMatroid_indep_range_iff_det_ne_zero A (pairEmb a b hab).injective).mp hind
    exact lt_of_le_of_ne hnn hne.symm
  have hp01 : 0 < p 0 1 := hp_pos 0 1 (by decide) (hind_pair 0 1 (by simp) (by simp))
  have hp23 : 0 < p 2 3 := hp_pos 2 3 (by decide) (hind_pair 2 3 (by simp) (by simp))
  have hp03 : 0 < p 0 3 := hp_pos 0 3 (by decide) (hind_pair 0 3 (by simp) (by simp))
  have hp12 : 0 < p 1 2 := hp_pos 1 2 (by decide) (by
    rw [Set.pair_comm]
    exact hind_pair 2 1 (by simp) (by simp))
  have hnot02 : ¬ M.Indep ({0, 2} : Set (Fin 4)) := by
    rw [transversalMatroid_indep_iff]
    rintro ⟨-, f, hf_inj, hf_mem⟩
    have h0 : f ⟨0, by simp⟩ = 0 := by
      have hm := hf_mem ⟨0, by simp⟩
      by_contra hne
      have h1 : f ⟨0, by simp⟩ = 1 := by omega
      simp [h1, alternatingPairFamily] at hm
    have h2 : f ⟨2, by simp⟩ = 0 := by
      have hm := hf_mem ⟨2, by simp⟩
      by_contra hne
      have h1 : f ⟨2, by simp⟩ = 1 := by omega
      simp [h1, alternatingPairFamily] at hm
    exact (by decide : (0 : Fin 4) ≠ 2) (congr_arg Subtype.val (hf_inj (h0.trans h2.symm)))
  have hp02 : p 0 2 = 0 := by
    by_contra hne
    apply hnot02
    rw [hMA, ← hrange_pair 0 2 (by decide)]
    rw [hp_eq 0 2 (by decide)] at hne
    exact (Matrix.colMatroid_indep_range_iff_det_ne_zero A
      (pairEmb 0 2 (by decide)).injective).mpr hne
  have hplucker : p 0 2 * p 1 3 = p 0 1 * p 2 3 + p 0 3 * p 1 2 := by
    dsimp only [p]
    ring
  have hpos : 0 < p 0 1 * p 2 3 + p 0 3 * p 1 2 :=
    add_pos (mul_pos hp01 hp23) (mul_pos hp03 hp12)
  rw [hp02, zero_mul] at hplucker
  exact hpos.ne hplucker

/-- Non-vacuity and non-tautology witnesses for `PaperLib.Matroid.IsPositroid K` on `Fin 4`. -/
theorem exists_isPositroid_and_not_isPositroid
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∃ M : Matroid (Fin 4), IsPositroid K M) ∧ (∃ M : Matroid (Fin 4), ¬ IsPositroid K M) :=
  ⟨⟨Matroid.unif 2 4, isPositroid_unif K (by decide)⟩,
    ⟨_, not_isPositroid_alternatingParallel_fin4 K⟩⟩

end PositroidExamples

/-! ### 3. Billey–Coskun Theorem for Interval Transversal Matroids -/

section BilleyCoskun

private lemma sum_geom_mul_lt (n : ℕ) :
    ∀ d : ℕ, (∑ i ∈ Finset.range d, (n + 1) ^ i * n) < (n + 1) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := sum_geom_mul_lt n d
    nlinarith

private lemma sum_base_lt_of_lex {k n : ℕ} {a b : Fin k → ℕ}
    (ha : ∀ i, a i ≤ n) {i₀ : Fin k} (hlt : a i₀ < b i₀)
    (heq : ∀ m : Fin k, i₀ < m → a m = b m) :
    ∑ i : Fin k, (n + 1) ^ (i : ℕ) * a i < ∑ i : Fin k, (n + 1) ^ (i : ℕ) * b i := by
  have hsplit : ∀ f : Fin k → ℕ,
      ∑ i : Fin k, (n + 1) ^ (i : ℕ) * f i =
        (∑ i ∈ Finset.univ.filter (· < i₀), (n + 1) ^ (i : ℕ) * f i) +
          (n + 1) ^ (i₀ : ℕ) * f i₀ +
          (∑ i ∈ Finset.univ.filter (i₀ < ·), (n + 1) ^ (i : ℕ) * f i) := by
    intro f
    have hdisj₁ : Disjoint (Finset.univ.filter (· < i₀)) {i₀} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj₂ : Disjoint (Finset.univ.filter (· < i₀) ∪ {i₀}) (Finset.univ.filter (i₀ < ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx hy
      rcases hx with hlt' | rfl
      · exact lt_asymm hlt' hy
      · exact lt_irrefl _ hy
    have hunion :
        (Finset.univ.filter (· < i₀) ∪ {i₀}) ∪ Finset.univ.filter (i₀ < ·) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x i₀ with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, Finset.sum_singleton]
  rw [hsplit a, hsplit b]
  have htail :
      ∑ i ∈ Finset.univ.filter (i₀ < ·), (n + 1) ^ (i : ℕ) * a i =
        ∑ i ∈ Finset.univ.filter (i₀ < ·), (n + 1) ^ (i : ℕ) * b i :=
    Finset.sum_congr rfl fun m hm ↦ by rw [heq m (Finset.mem_filter.mp hm).2]
  have hhead :
      ∑ i ∈ Finset.univ.filter (· < i₀), (n + 1) ^ (i : ℕ) * a i < (n + 1) ^ (i₀ : ℕ) := by
    calc
      ∑ i ∈ Finset.univ.filter (· < i₀), (n + 1) ^ (i : ℕ) * a i
          ≤ ∑ i ∈ Finset.univ.filter (· < i₀), (n + 1) ^ (i : ℕ) * n :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (ha i)
      _ = ∑ m ∈ Finset.range (i₀ : ℕ), (n + 1) ^ m * n := by
        refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro _ _ _ _ h
          exact Fin.ext h
        · intro m hm
          have hm' : m < (i₀ : ℕ) := Finset.mem_range.mp hm
          exact ⟨⟨m, hm'.trans i₀.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        · intro _ _
          rfl
      _ < (n + 1) ^ (i₀ : ℕ) := sum_geom_mul_lt n i₀
  have hmid : (n + 1) ^ (i₀ : ℕ) * a i₀ + (n + 1) ^ (i₀ : ℕ) ≤ (n + 1) ^ (i₀ : ℕ) * b i₀ := by
    calc
      (n + 1) ^ (i₀ : ℕ) * a i₀ + (n + 1) ^ (i₀ : ℕ)
          = (n + 1) ^ (i₀ : ℕ) * (a i₀ + 1) := by ring
      _ ≤ (n + 1) ^ (i₀ : ℕ) * b i₀ := Nat.mul_le_mul_left _ hlt
  omega

private lemma sum_base_injective {k n : ℕ} {a b : Fin k → ℕ}
    (ha : ∀ i, a i ≤ n) (hb : ∀ i, b i ≤ n)
    (heq : ∑ i : Fin k, (n + 1) ^ (i : ℕ) * a i = ∑ i : Fin k, (n + 1) ^ (i : ℕ) * b i) :
    a = b := by
  by_contra hne
  have hdiff : (Finset.univ.filter fun i : Fin k ↦ a i ≠ b i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ := (Finset.univ.filter fun i : Fin k ↦ a i ≠ b i).max' hdiff
  have hi₀_mem : a i₀ ≠ b i₀ := (Finset.mem_filter.mp (Finset.max'_mem _ hdiff)).2
  have habove : ∀ m : Fin k, i₀ < m → a m = b m := by
    intro m hm
    by_contra hmne
    have hle := Finset.le_max' (Finset.univ.filter fun i : Fin k ↦ a i ≠ b i) m
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmne⟩)
    exact not_lt_of_ge hle hm
  rcases lt_or_gt_of_ne hi₀_mem with hlt | hgt
  · exact (sum_base_lt_of_lex ha hlt habove).ne heq
  · exact (sum_base_lt_of_lex hb hgt fun m hm ↦ (habove m hm).symm).ne heq.symm

private lemma transversalMatroid_comp_equiv {m m' n : Type*} [Finite m] [Finite m']
    (E : Set n) (A : m → Set n) (τ : m' ≃ m) :
    transversalMatroid E (A ∘ τ) = transversalMatroid E A := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [transversalMatroid_indep_iff, transversalMatroid_indep_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf_inj, hf_mem⟩
    exact ⟨τ ∘ f, τ.injective.comp hf_inj, fun x ↦ hf_mem x⟩
  · rintro ⟨f, hf_inj, hf_mem⟩
    refine ⟨τ.symm ∘ f, τ.symm.injective.comp hf_inj, fun x ↦ ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hf_mem x

private def intervalPositroidMatrix (K : Type*) [Field K] {k n : ℕ}
    (A : Fin k → Finset (Fin n)) (hne : ∀ i, (A i).Nonempty) : Matrix (Fin k) (Fin n) K :=
  let l : Fin k → Fin n := fun i ↦ (A i).min' (hne i)
  let c : Fin k → Fin n → ℕ :=
    fun i j ↦ (Finset.univ.filter fun i' : Fin k ↦ i' < i ∧ j < l i').card
  let T : K := (k.factorial : K) + 1
  Matrix.of fun i j ↦
    if j ∈ A i then (-1 : K) ^ (c i j) * T ^ ((n + 1) ^ (i : ℕ) * (j : ℕ)) else 0

private lemma det_intervalPositroidMatrix_pos_and_eq_zero
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k n : ℕ} (A : Fin k → Finset (Fin n))
    (hne : ∀ i, (A i).Nonempty)
    (hord : ∀ i, (A i : Set (Fin n)).OrdConnected)
    (hmono : Monotone fun i ↦ (A i).max' (hne i))
    (e : Fin k ↪o Fin n) :
    (IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (Set.range e) →
      0 < ((intervalPositroidMatrix K A hne).submatrix id e).det) ∧
    (¬ IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (Set.range e) →
      ((intervalPositroidMatrix K A hne).submatrix id e).det = 0) := by
  let l : Fin k → Fin n := fun i ↦ (A i).min' (hne i)
  let r : Fin k → Fin n := fun i ↦ (A i).max' (hne i)
  have hmem_A : ∀ (i : Fin k) (j : Fin n), j ∈ A i ↔ l i ≤ j ∧ j ≤ r i := fun i j ↦
    ⟨fun hj ↦ ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩,
      fun ⟨hl, hr⟩ ↦ (hord i).out (Finset.min'_mem (A i) (hne i))
        (Finset.max'_mem (A i) (hne i)) ⟨hl, hr⟩⟩
  let c : Fin k → Fin n → ℕ :=
    fun i j ↦ (Finset.univ.filter fun i' : Fin k ↦ i' < i ∧ j < l i').card
  let T : K := (k.factorial : K) + 1
  have hT_pos : (0 : K) < T := by
    have hf : (0 : K) < (k.factorial : K) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    linarith
  have hT_ge_one : (1 : K) ≤ T := by
    have hf : (1 : K) ≤ (k.factorial : K) := by exact_mod_cast Nat.factorial_pos k
    linarith
  let weight : Equiv.Perm (Fin k) → ℕ :=
    fun σ ↦ ∑ i : Fin k, (n + 1) ^ (i : ℕ) * (e (σ i) : ℕ)
  have hweight_inj : Injective weight := by
    intro σ₁ σ₂ heq
    have hfun := sum_base_injective
      (fun i ↦ Nat.le_of_lt (e (σ₁ i)).isLt)
      (fun i ↦ Nat.le_of_lt (e (σ₂ i)).isLt) heq
    exact Equiv.ext fun i ↦ e.injective (Fin.ext (congr_fun hfun i))
  let S : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ ∀ i : Fin k, e (σ i) ∈ A i
  have hS_iff : S.Nonempty ↔ IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (Set.range e) := by
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ.trans (Equiv.ofInjective e e.injective), fun i ↦ (Finset.mem_filter.mp hσ).2 i⟩
    · rintro ⟨f, hf⟩
      let σ : Equiv.Perm (Fin k) := f.trans (Equiv.ofInjective e e.injective).symm
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩
      have hval : e (σ i) = (f i : Fin n) :=
        congr_arg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply (f i))
      exact hval ▸ hf i
  have hdet_sum : ((intervalPositroidMatrix K A hne).submatrix id e).det =
      ∑ σ ∈ S, (Equiv.Perm.sign σ : K) *
        ((-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) * T ^ (weight σ)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤˣ) •
            (∏ i : Fin k, ((intervalPositroidMatrix K A hne).submatrix id e)ᵀ (σ i) i) =
          if σ ∈ S then
            (Equiv.Perm.sign σ : K) *
              ((-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) * T ^ (weight σ))
          else 0 := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul]
      change (Equiv.Perm.sign σ : K) * (∏ i : Fin k, intervalPositroidMatrix K A hne i (e (σ i))) =
        _
      by_cases hσ : σ ∈ S
      · rw [ite_eq_left hσ]
        have hmem := (Finset.mem_filter.mp hσ).2
        congr 1
        calc
          ∏ i : Fin k, intervalPositroidMatrix K A hne i (e (σ i))
              = ∏ i : Fin k, ((-1 : K) ^ (c i (e (σ i))) *
                  T ^ ((n + 1) ^ (i : ℕ) * (e (σ i) : ℕ))) :=
            Finset.prod_congr rfl fun i _ ↦ by simp [intervalPositroidMatrix, c, l, T, hmem i]
          _ = (∏ i : Fin k, (-1 : K) ^ (c i (e (σ i)))) *
                (∏ i : Fin k, T ^ ((n + 1) ^ (i : ℕ) * (e (σ i) : ℕ))) :=
            Finset.prod_mul_distrib
          _ = (-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) * T ^ (weight σ) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      · rw [ite_eq_right hσ]
        have hex : ∃ i : Fin k, e (σ i) ∉ A i := by
          by_contra hall; push Not at hall
          exact hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [intervalPositroidMatrix, hi₀]),
          mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  constructor
  · intro hft
    obtain ⟨σstar, hσstar_mem, hσstar_max⟩ := S.exists_max_image weight (hS_iff.mpr hft)
    have hσstar_valid : ∀ i : Fin k, e (σstar i) ∈ A i := (Finset.mem_filter.mp hσstar_mem).2
    have hinv_iff : ∀ i' i : Fin k, i' < i → (σstar i < σstar i' ↔ e (σstar i) < l i') := by
      intro i' i hi'i
      refine ⟨fun hinv ↦ ?_, fun hlt_l ↦
        e.lt_iff_lt.mp (lt_of_lt_of_le hlt_l ((hmem_A i' _).mp (hσstar_valid i')).1)⟩
      by_contra hge
      push Not at hge
      have hlt_val : e (σstar i) < e (σstar i') := e.strictMono hinv
      have hi'_valid : e (σstar i) ∈ A i' :=
        (hmem_A i' _).mpr ⟨hge, hlt_val.le.trans ((hmem_A i' _).mp (hσstar_valid i')).2⟩
      have hi_valid : e (σstar i') ∈ A i :=
        (hmem_A i _).mpr
          ⟨((hmem_A i _).mp (hσstar_valid i)).1.trans hlt_val.le,
            ((hmem_A i' _).mp (hσstar_valid i')).2.trans (hmono hi'i.le)⟩
      let σ' : Equiv.Perm (Fin k) := σstar * Equiv.swap i' i
      have hσ'_mem : σ' ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ ?_⟩
        by_cases hm₁ : m = i'
        · subst hm₁; simpa [σ', Equiv.Perm.mul_apply] using hi'_valid
        · by_cases hm₂ : m = i
          · subst hm₂; simpa [σ', Equiv.Perm.mul_apply] using hi_valid
          · simpa [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hm₁ hm₂] using
              hσstar_valid m
      have hlt_w : weight σstar < weight σ' :=
        sum_base_lt_of_lex (fun m ↦ Nat.le_of_lt (e (σstar m)).isLt) (i₀ := i)
          (by simpa [σ', Equiv.Perm.mul_apply] using hlt_val)
          (fun m hm ↦ by
            simp [σ', Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne (hi'i.trans hm).ne' hm.ne'])
      exact not_lt_of_ge (hσstar_max σ' hσ'_mem) hlt_w
    have hinv_card : (Finset.univ.inversions σstar).card = ∑ i : Fin k, c i (e (σstar i)) := by
      rw [Finset.inversions_univ]
      let emb : (i : Fin k) → Fin k ↪ Fin k × Fin k := fun i ↦
        ⟨fun i' ↦ (i', i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      have hbi :
          (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ σstar p.2 < σstar p.1) =
            Finset.univ.biUnion fun i : Fin k ↦
              (Finset.univ.filter fun i' : Fin k ↦ i' < i ∧ e (σstar i) < l i').map (emb i) := by
        ext ⟨i', i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨hi'i, hinv⟩
          exact ⟨i, i', ⟨hi'i, (hinv_iff i' i hi'i).mp hinv⟩, rfl⟩
        · rintro ⟨j, j', ⟨hj'j, hlt⟩, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨hj'j, (hinv_iff j' j hj'j).mpr hlt⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map (emb i)
      · intro i₁ _ i₂ _ hne₁₂
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_map] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁
        obtain ⟨_, _, h⟩ := hp₂
        exact hne₁₂ (Prod.mk.inj h).2.symm
    have hsign_star :
        (Equiv.Perm.sign σstar : K) * (-1 : K) ^ (∑ i : Fin k, c i (e (σstar i))) = 1 := by
      rw [TauCeti.sign_eq_neg_one_pow_card_inversion, hinv_card]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [hdet_sum, ← Finset.add_sum_erase S _ hσstar_mem, ← mul_assoc, hsign_star, one_mul]
    by_cases herase : (S.erase σstar).Nonempty
    · obtain ⟨σ₀, hσ₀⟩ := herase
      have hlt_of_erase : ∀ σ ∈ S.erase σstar, weight σ < weight σstar := fun σ hσ ↦
        lt_of_le_of_ne (hσstar_max σ (Finset.mem_of_mem_erase hσ))
          fun heq ↦ Finset.ne_of_mem_erase hσ (hweight_inj heq)
      have hw_pos : 1 ≤ weight σstar :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt_of_erase σ₀ hσ₀))
      have hterm_ge : ∀ σ ∈ S.erase σstar,
          -T ^ (weight σstar - 1) ≤
            (Equiv.Perm.sign σ : K) *
              ((-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) * T ^ (weight σ)) := by
        intro σ hσ
        have hpow_le : T ^ (weight σ) ≤ T ^ (weight σstar - 1) :=
          pow_le_pow_right₀ hT_ge_one (Nat.le_sub_one_of_lt (hlt_of_erase σ hσ))
        have hpm : (Equiv.Perm.sign σ : K) * (-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) = 1 ∨
            (Equiv.Perm.sign σ : K) * (-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) = -1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
            rcases neg_one_pow_eq_or K (∑ i : Fin k, c i (e (σ i))) with hc | hc <;>
            simp [hs, hc]
        rw [← mul_assoc]
        rcases hpm with h1 | h1
        · rw [h1, one_mul]
          have hp0 : (0 : K) ≤ T ^ (weight σ) := pow_nonneg hT_pos.le _
          have hp1 : (0 : K) ≤ T ^ (weight σstar - 1) := pow_nonneg hT_pos.le _
          linarith
        · rw [h1, neg_one_mul]
          exact neg_le_neg hpow_le
      have hsum_ge : -((S.erase σstar).card : K) * T ^ (weight σstar - 1) ≤
          ∑ σ ∈ S.erase σstar, (Equiv.Perm.sign σ : K) *
            ((-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) * T ^ (weight σ)) := by
        calc
          -((S.erase σstar).card : K) * T ^ (weight σstar - 1)
              = ∑ _σ ∈ S.erase σstar, -T ^ (weight σstar - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ σ ∈ S.erase σstar, (Equiv.Perm.sign σ : K) *
                ((-1 : K) ^ (∑ i : Fin k, c i (e (σ i))) * T ^ (weight σ)) :=
            Finset.sum_le_sum hterm_ge
      have hcard_lt : ((S.erase σstar).card : K) < T := by
        have hlt_nat : (S.erase σstar).card < k.factorial + 1 := by
          have h1 : (S.erase σstar).card ≤ Fintype.card (Equiv.Perm (Fin k)) :=
            Finset.card_le_univ _
          rw [Fintype.card_perm, Fintype.card_fin] at h1
          omega
        change ((S.erase σstar).card : K) < (k.factorial : K) + 1
        exact_mod_cast hlt_nat
      have hpow_split : T ^ (weight σstar) = T * T ^ (weight σstar - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hw_pos, pow_succ']
      have hstrict : ((S.erase σstar).card : K) * T ^ (weight σstar - 1) <
          T * T ^ (weight σstar - 1) :=
        mul_lt_mul_of_pos_right hcard_lt (pow_pos hT_pos _)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at herase
      rw [herase, Finset.sum_empty, add_zero]
      exact pow_pos hT_pos _
  · intro hnot
    have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (mt hS_iff.mp hnot)
    rw [hdet_sum, hSempty, Finset.sum_empty]

private lemma isPositroid_transversalMatroid_of_ordConnected_monotone
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k n : ℕ} (A : Fin k → Finset (Fin n))
    (hne : ∀ i, (A i).Nonempty)
    (hord : ∀ i, (A i : Set (Fin n)).OrdConnected)
    (hmono : Monotone fun i ↦ (A i).max' (hne i))
    (hfull : ∃ B : Finset (Fin n),
      IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (B : Set (Fin n))) :
    IsPositroid K (transversalMatroid Set.univ (fun i ↦ (A i : Set (Fin n)))) := by
  let M : Matrix (Fin k) (Fin n) K := intervalPositroidMatrix K A hne
  have hdet_cases := det_intervalPositroidMatrix_pos_and_eq_zero K A hne hord hmono
  have hTNN : IsTotallyNonnegMaximal M := fun e ↦ by
    by_cases hft : IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (Set.range e)
    · exact ((hdet_cases e).1 hft).le
    · rw [(hdet_cases e).2 hft]
  let N : Matroid (Fin n) := transversalMatroid Set.univ (fun i ↦ (A i : Set (Fin n)))
  obtain ⟨B₀, hB₀⟩ := hfull
  have hB₀_card : B₀.card = k := by
    simpa using (isFullTransversal_iff_isPartialTransversal.mp hB₀).1
  have hB₀_indep : N.Indep (B₀ : Set (Fin n)) :=
    transversalMatroid_indep_iff.mpr
      ⟨Set.subset_univ _, (isFullTransversal_iff_isPartialTransversal.mp hB₀).2⟩
  have hN_rk : N.rank = k := by
    refine le_antisymm ?_ ?_
    · simpa using transversalMatroid_rank_le (Set.univ : Set (Fin n))
        (fun i ↦ (A i : Set (Fin n)))
    · have hle := hB₀_indep.encard_le_eRank
      rw [← N.cast_rank_eq, Set.encard_coe_eq_coe_finsetCard, hB₀_card] at hle
      exact Nat.cast_le.mp hle
  have hM_rk : M.colMatroid.rank = k := by
    refine le_antisymm (by simpa using Matrix.colMatroid_rank_le M) ?_
    let e₀ : Fin k ↪o Fin n := B₀.orderEmbOfFin hB₀_card
    have hrange₀ : Set.range e₀ = (B₀ : Set (Fin n)) := range_orderEmbOfFin_eq hB₀_card
    have hbase₀ : M.colMatroid.IsBase (Set.range e₀) :=
      Matrix.colMatroid_isBase_of_det_ne_zero M ((hdet_cases e₀).1 (hrange₀.symm ▸ hB₀)).ne'
    have hnc := hbase₀.ncard_eq_rank
    rw [Set.ncard_range_of_injective e₀.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    exact hnc.le
  have hNM : N = M.colMatroid := by
    refine Matroid.ext_isBase rfl fun B _ ↦ ?_
    have hBfin : B.Finite := Set.toFinite B
    let Bf : Finset (Fin n) := hBfin.toFinset
    rw [← hBfin.coe_toFinset]
    have hN_iff : N.IsBase (Bf : Set (Fin n)) ↔
        IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (Bf : Set (Fin n)) := by
      rw [isFullTransversal_iff_isPartialTransversal]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      refine ⟨fun hB ↦ ⟨?_, (transversalMatroid_indep_iff.mp hB.indep).2⟩, fun ⟨hcard, hpt⟩ ↦ ?_⟩
      · have hnc := hB.ncard_eq_rank
        rwa [Set.ncard_coe_finset, hN_rk] at hnc
      · have hind : Matroid.Indep N (Bf : Set (Fin n)) :=
          transversalMatroid_indep_iff.mpr ⟨Set.subset_univ _, hpt⟩
        refine hind.isBase_of_eRk_ge Bf.finite_toSet ?_
        rw [hind.eRk_eq_encard, ← N.cast_rank_eq, Set.encard_coe_eq_coe_finsetCard, hcard, hN_rk]
    have hM_iff : M.colMatroid.IsBase (Bf : Set (Fin n)) ↔
        IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (Bf : Set (Fin n)) := by
      constructor
      · intro hB
        have hcard : Bf.card = k := by
          have hnc := hB.ncard_eq_rank
          rwa [Set.ncard_coe_finset, hM_rk] at hnc
        let e : Fin k ↪o Fin n := Bf.orderEmbOfFin hcard
        have hrange : Set.range e = (Bf : Set (Fin n)) := range_orderEmbOfFin_eq hcard
        have hdet_ne : (M.submatrix id e).det ≠ 0 :=
          (Matrix.colMatroid_indep_range_iff_det_ne_zero M e.injective).mp (hrange.symm ▸ hB.indep)
        rw [← hrange]
        by_contra hnot
        exact hdet_ne ((hdet_cases e).2 hnot)
      · intro hft
        have hcard : Bf.card = k := by
          simpa using (isFullTransversal_iff_isPartialTransversal.mp hft).1
        let e : Fin k ↪o Fin n := Bf.orderEmbOfFin hcard
        have hrange : Set.range e = (Bf : Set (Fin n)) := range_orderEmbOfFin_eq hcard
        rw [← hrange]
        exact Matrix.colMatroid_isBase_of_det_ne_zero M ((hdet_cases e).1 (hrange.symm ▸ hft)).ne'
    rw [hN_iff, hM_iff]
  exact ⟨transversalMatroid_ground _ _, k, M, hTNN, hN_rk, hNM⟩

/-- **Billey–Coskun Interval Transversal Positroid Theorem**: for any family of order-connected
intervals `A : Fin k → Finset (Fin n)` admitting at least one full transversal, the transversal
matroid `Matroid.transversalMatroid Set.univ (fun i ↦ (A i : Set (Fin n)))` is a positroid over
every linearly ordered field `K`. -/
theorem isPositroid_transversalMatroid_of_ordConnected
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k n : ℕ} (A : Fin k → Finset (Fin n))
    (hord : ∀ i, (A i : Set (Fin n)).OrdConnected)
    (hfull : ∃ B : Finset (Fin n),
      IsFullTransversal (fun i ↦ (A i : Set (Fin n))) (B : Set (Fin n))) :
    IsPositroid K (transversalMatroid Set.univ (fun i ↦ (A i : Set (Fin n)))) := by
  have hne : ∀ i : Fin k, (A i).Nonempty := by
    obtain ⟨B, e, he⟩ := hfull
    exact fun i ↦ ⟨(e i : Fin n), he i⟩
  let r : Fin k → Fin n := fun i ↦ (A i).max' (hne i)
  let τ : Equiv.Perm (Fin k) := Tuple.sort r
  have hmono : Monotone fun i : Fin k ↦ (A (τ i)).max' (hne (τ i)) := Tuple.monotone_sort r
  have hfull' : ∃ B : Finset (Fin n),
      IsFullTransversal (fun i ↦ (A (τ i) : Set (Fin n))) (B : Set (Fin n)) := by
    obtain ⟨B, e, he⟩ := hfull
    exact ⟨B, τ.trans e, fun i ↦ he (τ i)⟩
  have hpos := isPositroid_transversalMatroid_of_ordConnected_monotone K (fun i ↦ A (τ i))
    (fun i ↦ hne (τ i)) (fun i ↦ hord (τ i)) hmono hfull'
  have heq : transversalMatroid Set.univ (fun i ↦ (A (τ i) : Set (Fin n))) =
      transversalMatroid Set.univ (fun i ↦ (A i : Set (Fin n))) :=
    transversalMatroid_comp_equiv Set.univ (fun i ↦ (A i : Set (Fin n))) τ
  rwa [heq] at hpos

end BilleyCoskun

end PaperLib.Matroid
