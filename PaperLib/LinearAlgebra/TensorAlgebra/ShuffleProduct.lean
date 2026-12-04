module

public import PaperLib.LinearAlgebra.TensorAlgebra.ExtendedTensorTopology
public import PaperLib.RingTheory.WordSeries.Shuffle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shuffle Product on Truncated and Extended Tensor Algebras

This module lifts the noncommutative word-series shuffle product `⧢` to the coordinate truncated
tensor algebra `TruncatedTensor R ι k`, the coordinate-free truncated tensor algebra
`TruncatedTensorAlgebra R M N`, and the extended formal tensor algebra `ExtendedTensorAlgebra R M`,
and establishes its algebraic laws, truncation compatibility, and factorial power law on
degree-`1` elements:

1. **Word-series bridge and shuffle product on `TruncatedTensor` (`TruncatedTensor.toWordSeries`,
   `TruncatedTensor.fromWordSeries`, `TruncatedTensor.shuffleMul`, `TruncatedTensor.shufflePow`)**:
   degree-bounded embedding into `TauCeti.WordSeries ι R` and projection back, associative
   unital bilinear shuffle product `S ⧢ T` (commutative over `[CommSemiring R]`), single-letter
   removal expansion against degree-`1` generators (`evalWord_shuffleMul_single_right`), and
   `S.shufflePow n = (n.factorial : R) • (S ^ n)` when `S` is concentrated in degree `1`.
2. **Coordinate-free truncated shuffle product (`TruncatedTensorAlgebra.shuffleMul`,
   `TruncatedTensorAlgebra.shufflePow`)**: basis-induced transport via
   `algEquivTruncatedTensor b N`, word-coordinate formula up to length `N`, algebraic laws, and
   the factorial shuffle power identity for degree-`1` truncated tensors.
3. **Extended formal shuffle product (`ExtendedTensorAlgebra.shuffleMul`,
   `ExtendedTensorAlgebra.shufflePow`)**: basis-induced synthesis via `ofWordFun b` and
   `wordCoordLinearMap b`, compatibility with `truncateAlgHom N`, algebraic laws, and the factorial
   shuffle power identity for degree-`1` formal tensor series.
4. **Concrete witnesses on `ℝ` and `Fin 2`**: explicit degree-`1` elements in
   `TruncatedTensor ℝ (Fin 2) 2` whose shuffle product commutes while their concatenation product
   does not, and a degree-`1` Euclidean tensor series satisfying `shufflePow = 2 • (y ^ 2)` with
   nonzero degree-`2` component.

## Main declarations

- `TruncatedTensor.toWordSeries`, `TruncatedTensor.fromWordSeries`,
  `TruncatedTensor.fromWordSeries_toWordSeries`, `TruncatedTensor.shuffleMul`,
  `TruncatedTensor.evalWord_shuffleMul_of_length_le`, `TruncatedTensor.shuffleMul_comm`,
  `TruncatedTensor.shuffleMul_assoc`, `TruncatedTensor.shuffleMulBilinear`,
  `TruncatedTensor.shufflePow`, `TruncatedTensor.evalWord_shuffleMul_single_right`,
  `TruncatedTensor.shufflePow_eq_factorial_nsmul_pow_of_levelOne`,
  `TruncatedTensor.single_zero_shuffleMul_single_one_eq_and_mul_ne`.
- `TruncatedTensorAlgebra.shuffleMul`, `TruncatedTensorAlgebra.wordCoordLinearMap_shuffleMul`,
  `TruncatedTensorAlgebra.algEquivTruncatedTensor_shuffleMul`, `TruncatedTensorAlgebra.shufflePow`,
  `TruncatedTensorAlgebra.shuffleMul_comm`, `TruncatedTensorAlgebra.shuffleMul_assoc`,
  `TruncatedTensorAlgebra.shufflePow_eq_factorial_nsmul_pow_of_levelOne`.
- `ExtendedTensorAlgebra.shuffleMul`, `ExtendedTensorAlgebra.wordCoordLinearMap_shuffleMul`,
  `ExtendedTensorAlgebra.truncateAlgHom_shuffleMul`, `ExtendedTensorAlgebra.shufflePow`,
  `ExtendedTensorAlgebra.shuffleMul_comm`, `ExtendedTensorAlgebra.shuffleMul_assoc`,
  `ExtendedTensorAlgebra.shufflePow_eq_factorial_nsmul_pow_of_levelOne`,
  `ExtendedTensorAlgebra.ofVector_stdBasis_shufflePow_two`.
-/

public section

/-! ### 1. Word-Series Bridge and Shuffle Product on `TruncatedTensor` -/

namespace TruncatedTensor

section UnshuffleHelpers

private def unshuffleSplits3 {α : Type*} : List α → List (List α × List α × List α)
  | [] => [([], [], [])]
  | a :: w =>
      (unshuffleSplits3 w).map (fun t ↦ (a :: t.1, t.2.1, t.2.2)) ++
        (unshuffleSplits3 w).map (fun t ↦ (t.1, a :: t.2.1, t.2.2)) ++
          (unshuffleSplits3 w).map (fun t ↦ (t.1, t.2.1, a :: t.2.2))

private lemma sum_map_unshuffleSplits_left {α M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → List α → List α → M) :
    ((List.unshuffleSplits w).map fun p ↦
      ((List.unshuffleSplits p.1).map fun q ↦ φ q.1 q.2 p.2).sum).sum =
      ((unshuffleSplits3 w).map fun t ↦ φ t.1 t.2.1 t.2.2).sum := by
  induction w generalizing φ with
  | nil => simp [unshuffleSplits3]
  | cons a w ih =>
    simp only [List.unshuffleSplits_cons, unshuffleSplits3, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.sum_map_add, add_assoc]
    rw [ih (fun u v z ↦ φ (a :: u) v z), ih (fun u v z ↦ φ u (a :: v) z),
      ih (fun u v z ↦ φ u v (a :: z)), ← add_assoc]

private lemma sum_map_unshuffleSplits_right {α M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → List α → List α → M) :
    ((List.unshuffleSplits w).map fun p ↦
      ((List.unshuffleSplits p.2).map fun q ↦ φ p.1 q.1 q.2).sum).sum =
      ((unshuffleSplits3 w).map fun t ↦ φ t.1 t.2.1 t.2.2).sum := by
  induction w generalizing φ with
  | nil => simp [unshuffleSplits3]
  | cons a w ih =>
    simp only [List.unshuffleSplits_cons, unshuffleSplits3, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.sum_map_add, add_assoc]
    rw [ih (fun u v z ↦ φ (a :: u) v z), ih (fun u v z ↦ φ u (a :: v) z),
      ih (fun u v z ↦ φ u v (a :: z)), ← add_assoc]

private lemma sum_map_unshuffleSplits_ite_nil_left {α M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → M) :
    ((List.unshuffleSplits w).map fun p ↦ if p.1 = [] then φ p.2 else 0).sum = φ w := by
  induction w generalizing φ with
  | nil => simp
  | cons a w ih =>
    simp only [List.unshuffleSplits_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    have h0 : ((List.unshuffleSplits w).map fun x ↦
        if a :: x.1 = [] then φ x.2 else (0 : M)).sum = 0 :=
      List.sum_eq_zero fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; simp
    rw [h0, zero_add, ih (fun v ↦ φ (a :: v))]

private lemma sum_map_unshuffleSplits_ite_nil_right {α M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → M) :
    ((List.unshuffleSplits w).map fun p ↦ if p.2 = [] then φ p.1 else 0).sum = φ w := by
  have hperm :=
    ((List.unshuffleSplits_perm_swap w).map fun p ↦ if p.1 = [] then φ p.2 else 0).sum_eq
  rw [List.map_map] at hperm
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap,
    sum_map_unshuffleSplits_ite_nil_left] using hperm

private lemma sum_map_unshuffleSplits_length_one_right {α M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → α → M) :
    ((List.unshuffleSplits w).map fun p ↦
      if h : p.2.length = 1 then φ p.1 (p.2[0]'(by omega)) else 0).sum =
      ∑ r : Fin w.length, φ (w.eraseIdx r.val) w[r.val] := by
  induction w generalizing φ with
  | nil => simp
  | cons a w ih =>
    rw [List.unshuffleSplits_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : ((List.unshuffleSplits w).map (fun x ↦
        if h : x.2.length = 1 then φ (a :: x.1) (x.2[0]'(by omega)) else 0)).sum =
        ∑ r : Fin w.length, φ ((a :: w).eraseIdx (r.succ.val)) (a :: w)[r.succ.val] := by
      simpa only [Fin.val_succ, List.eraseIdx_cons_succ, List.getElem_cons_succ] using
        ih (fun u b ↦ φ (a :: u) b)
    have h2 : ((List.unshuffleSplits w).map (fun x ↦
        if h : (a :: x.2).length = 1 then φ x.1 ((a :: x.2)[0]'(by omega)) else 0)).sum =
        φ ((a :: w).eraseIdx 0) (a :: w)[0] := by
      have hcongr : (List.unshuffleSplits w).map (fun x ↦
          if h : (a :: x.2).length = 1 then φ x.1 ((a :: x.2)[0]'(by omega)) else 0) =
          (List.unshuffleSplits w).map (fun x ↦ if x.2 = [] then φ x.1 a else 0) := by
        refine List.map_congr_left fun x _ ↦ ?_
        rcases x with ⟨u, v⟩
        cases v with
        | nil => simp
        | cons b l => simp
      rw [hcongr, sum_map_unshuffleSplits_ite_nil_right w (fun u ↦ φ u a)]
      simp
    have hsum : (∑ r : Fin (a :: w).length, φ ((a :: w).eraseIdx r.val) (a :: w)[r.val]) =
        φ ((a :: w).eraseIdx 0) (a :: w)[0] +
          ∑ r : Fin w.length, φ ((a :: w).eraseIdx r.succ.val) (a :: w)[r.succ.val] := by
      change (∑ r : Fin (w.length + 1), φ ((a :: w).eraseIdx r.val) (a :: w)[r.val]) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero]
    simp only [Function.comp_def]
    rw [h1, h2, add_comm, hsum]

end UnshuffleHelpers

section WordSeriesBridge

/-- Embed a truncated coordinate tensor `S : TruncatedTensor R ι k` into `TauCeti.WordSeries ι R`
by extending `S.evalWord` to `FreeMonoid ι`. -/
@[expose] def toWordSeries {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    TauCeti.WordSeries ι R :=
  TauCeti.WordSeries.mk (fun w ↦ S.evalWord w.toList)

/-- Definitional unfolding of `TruncatedTensor.toWordSeries`. -/
theorem toWordSeries_def {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    S.toWordSeries = TauCeti.WordSeries.mk (fun w ↦ S.evalWord w.toList) := rfl

/-- Extracting the `w`-coefficient of `S.toWordSeries` evaluates `S.evalWord w.toList`. -/
@[simp, grind =]
theorem coeff_toWordSeries {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k)
    (w : FreeMonoid ι) :
    TauCeti.WordSeries.coeff w S.toWordSeries = S.evalWord w.toList := by
  rw [toWordSeries_def, TauCeti.WordSeries.coeff_mk]

/-- Embedding `0 : TruncatedTensor R ι k` gives `0 : TauCeti.WordSeries ι R`. -/
@[simp]
theorem toWordSeries_zero {R ι : Type*} [Semiring R] {k : ℕ} :
    (0 : TruncatedTensor R ι k).toWordSeries = 0 := by
  ext w
  simp

/-- Embedding `1 : TruncatedTensor R ι k` gives `1 : TauCeti.WordSeries ι R`. -/
@[simp]
theorem toWordSeries_one {R ι : Type*} [Semiring R] {k : ℕ} :
    (1 : TruncatedTensor R ι k).toWordSeries = 1 := by
  classical
  ext w
  rw [coeff_toWordSeries, evalWord_one, TauCeti.WordSeries.coeff_one]
  have h1 : w = 1 ↔ w.toList.length = 0 := by
    rw [List.length_eq_zero_iff]
    exact ⟨fun h ↦ by simp [h], fun h ↦ FreeMonoid.ext (by simpa using h)⟩
  by_cases hw : w = 1
  · simp [hw]
  · have hw' : w.toList.length ≠ 0 := fun h ↦ hw (h1.mpr h)
    simp [hw, hw']

/-- `TruncatedTensor.toWordSeries` preserves addition. -/
@[simp]
theorem toWordSeries_add {R ι : Type*} [Semiring R] {k : ℕ} (S T : TruncatedTensor R ι k) :
    (S + T).toWordSeries = S.toWordSeries + T.toWordSeries := by
  ext w
  simp [evalWord_add]

/-- `TruncatedTensor.toWordSeries` preserves `M`-scalar multiplication for any `M`-module `R`. -/
@[simp]
theorem toWordSeries_smul {M R ι : Type*} [Semiring M] [Semiring R] [Module M R] {k : ℕ}
    (m : M) (S : TruncatedTensor R ι k) :
    (m • S).toWordSeries = m • S.toWordSeries := by
  ext w
  simp [evalWord_smul]

/-- `TruncatedTensor.toWordSeries` preserves negation over a ring `R`. -/
@[simp]
theorem toWordSeries_neg {R ι : Type*} [Ring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    (-S).toWordSeries = -S.toWordSeries := by
  ext w
  rw [coeff_toWordSeries, TauCeti.WordSeries.coeff_neg, coeff_toWordSeries]
  by_cases hw : w.toList.length ≤ k
  · simp [evalWord_of_length_le _ hw]
  · simp [Nat.lt_of_not_ge hw]

/-- `TruncatedTensor.toWordSeries` preserves subtraction over a ring `R`. -/
@[simp]
theorem toWordSeries_sub {R ι : Type*} [Ring R] {k : ℕ} (S T : TruncatedTensor R ι k) :
    (S - T).toWordSeries = S.toWordSeries - T.toWordSeries := by
  rw [sub_eq_add_neg, toWordSeries_add, toWordSeries_neg, ← sub_eq_add_neg]

/-- Truncate a noncommutative word series `f : TauCeti.WordSeries ι R` to level `k` in
`TruncatedTensor R ι k`. -/
@[expose] def fromWordSeries {R ι : Type*} (k : ℕ) (f : TauCeti.WordSeries ι R) :
    TruncatedTensor R ι k :=
  ⟨fun _ u ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList (List.ofFn u)) f⟩

/-- Definitional unfolding of `TruncatedTensor.fromWordSeries`. -/
theorem fromWordSeries_def {R ι : Type*} (k : ℕ) (f : TauCeti.WordSeries ι R) :
    fromWordSeries k f =
      ⟨fun _ u ↦ TauCeti.WordSeries.coeff (FreeMonoid.ofList (List.ofFn u)) f⟩ := rfl

/-- Level-`j` coordinate of `fromWordSeries k f` at tuple `u`. -/
@[simp, grind =]
theorem coeff_fromWordSeries {R ι : Type*} (k : ℕ) (f : TauCeti.WordSeries ι R)
    (j : Fin (k + 1)) (u : Fin j.val → ι) :
    (fromWordSeries k f).coeff j u =
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (List.ofFn u)) f := rfl

/-- On words `w` of length at most `k`, `(fromWordSeries k f).evalWord w` extracts the
`FreeMonoid.ofList w`-coefficient of `f`. -/
theorem evalWord_fromWordSeries_of_le {R ι : Type*} [Zero R] (k : ℕ)
    (f : TauCeti.WordSeries ι R) {w : List ι} (hw : w.length ≤ k) :
    (fromWordSeries k f).evalWord w = TauCeti.WordSeries.coeff (FreeMonoid.ofList w) f := by
  rw [evalWord_of_length_le _ hw, coeff_fromWordSeries, List.ofFn_getElem]

/-- On words `w` of length strictly greater than `k`, `(fromWordSeries k f).evalWord w` vanishes. -/
theorem evalWord_fromWordSeries_of_lt_length {R ι : Type*} [Zero R] (k : ℕ)
    (f : TauCeti.WordSeries ι R) {w : List ι} (hw : k < w.length) :
    (fromWordSeries k f).evalWord w = 0 :=
  evalWord_of_lt_length _ hw

/-- Projecting `S.toWordSeries` back to `TruncatedTensor R ι k` recovers `S`. -/
@[simp, grind =]
theorem fromWordSeries_toWordSeries {R ι : Type*} [Semiring R] {k : ℕ}
    (S : TruncatedTensor R ι k) :
    fromWordSeries k S.toWordSeries = S := by
  ext j u
  rw [coeff_fromWordSeries, coeff_toWordSeries, FreeMonoid.toList_ofList,
    S.evalWord_ofFn_of_le (Nat.le_of_lt_succ j.isLt)]

/-- Injectivity of `TruncatedTensor.toWordSeries`. -/
theorem toWordSeries_injective {R ι : Type*} [Semiring R] {k : ℕ} :
    Function.Injective (toWordSeries (R := R) (ι := ι) (k := k)) :=
  fun S T h ↦ by simpa using congrArg (fromWordSeries k) h

/-- `TruncatedTensor.fromWordSeries k` sends `0` to `0`. -/
@[simp]
theorem fromWordSeries_zero {R ι : Type*} [Zero R] (k : ℕ) :
    fromWordSeries k (0 : TauCeti.WordSeries ι R) = 0 := by
  ext j u
  simp

/-- `TruncatedTensor.fromWordSeries k` preserves addition. -/
@[simp]
theorem fromWordSeries_add {R ι : Type*} [AddCommMonoid R] (k : ℕ)
    (f g : TauCeti.WordSeries ι R) :
    fromWordSeries k (f + g) = fromWordSeries k f + fromWordSeries k g := by
  ext j u
  simp

/-- `TruncatedTensor.fromWordSeries k` preserves scalar multiplication. -/
@[simp]
theorem fromWordSeries_smul {M R ι : Type*} [Semiring M] [AddCommMonoid R] [Module M R]
    (k : ℕ) (m : M) (f : TauCeti.WordSeries ι R) :
    fromWordSeries k (m • f) = m • fromWordSeries k f := by
  ext j u
  simp

end WordSeriesBridge

section ShuffleProduct

/-- The shuffle product `S ⧢ T` on `TruncatedTensor R ι k`, obtained by truncating the
word-series shuffle product of `S.toWordSeries` and `T.toWordSeries` at level `k`. -/
@[expose] def shuffleMul {R ι : Type*} [Semiring R] {k : ℕ} (S T : TruncatedTensor R ι k) :
    TruncatedTensor R ι k :=
  fromWordSeries k <| TauCeti.WordSeries.mk fun w ↦
    ((List.unshuffleSplits w.toList).map fun p ↦
      TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) S.toWordSeries *
        TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) T.toWordSeries).sum

/-- Scoped infix notation `⧢` for `TruncatedTensor.shuffleMul`. -/
scoped infixl:70 " ⧢ " => shuffleMul

/-- Definitional formula for `TruncatedTensor.shuffleMul`. -/
theorem shuffleMul_def {R ι : Type*} [Semiring R] {k : ℕ} (S T : TruncatedTensor R ι k) :
    S ⧢ T = fromWordSeries k (TauCeti.WordSeries.mk fun w ↦
      ((List.unshuffleSplits w.toList).map fun p ↦
        TauCeti.WordSeries.coeff (FreeMonoid.ofList p.1) S.toWordSeries *
          TauCeti.WordSeries.coeff (FreeMonoid.ofList p.2) T.toWordSeries).sum) := rfl

/-- Over a commutative semiring `R`, `S ⧢ T` equals `fromWordSeries k` applied to
`TauCeti.WordSeries.shuffleMul S.toWordSeries T.toWordSeries`. -/
theorem shuffleMul_eq_fromWordSeries {R ι : Type*} [CommSemiring R] {k : ℕ}
    (S T : TruncatedTensor R ι k) :
    S ⧢ T =
      fromWordSeries k (TauCeti.WordSeries.shuffleMul S.toWordSeries T.toWordSeries) := by
  rw [shuffleMul_def, TauCeti.WordSeries.shuffleMul_def]

/-- Coordinate formula for `S ⧢ T` at level `j` and tuple `u`. -/
@[simp, grind =]
theorem coeff_shuffleMul {R ι : Type*} [Semiring R] {k : ℕ} (S T : TruncatedTensor R ι k)
    (j : Fin (k + 1)) (u : Fin j.val → ι) :
    (S ⧢ T).coeff j u =
      ((List.unshuffleSplits (List.ofFn u)).map fun p ↦
        S.evalWord p.1 * T.evalWord p.2).sum := by
  rw [shuffleMul_def, coeff_fromWordSeries, TauCeti.WordSeries.coeff_mk,
    FreeMonoid.toList_ofList]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  rw [coeff_toWordSeries, coeff_toWordSeries, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]

/-- On words `w` of length at most `k`, `(S ⧢ T).evalWord w` equals the unshuffle-splitting sum
of `S.evalWord p.1 * T.evalWord p.2`. -/
theorem evalWord_shuffleMul_of_length_le {R ι : Type*} [Semiring R] {k : ℕ}
    (S T : TruncatedTensor R ι k) {w : List ι} (hw : w.length ≤ k) :
    (S ⧢ T).evalWord w =
      ((List.unshuffleSplits w).map fun p ↦ S.evalWord p.1 * T.evalWord p.2).sum := by
  rw [evalWord_of_length_le _ hw, coeff_shuffleMul, List.ofFn_getElem]

/-- On words `w` of length strictly greater than `k`, `(S ⧢ T).evalWord w` vanishes. -/
theorem evalWord_shuffleMul_of_lt_length {R ι : Type*} [Semiring R] {k : ℕ}
    (S T : TruncatedTensor R ι k) {w : List ι} (hw : k < w.length) :
    (S ⧢ T).evalWord w = 0 :=
  evalWord_of_lt_length _ hw

/-- Agreement of `(S ⧢ T).toWordSeries` with `TauCeti.WordSeries.shuffleMul` on words of length
at most `k`. -/
theorem coeff_toWordSeries_shuffleMul_of_length_le {R ι : Type*} [CommSemiring R] {k : ℕ}
    (S T : TruncatedTensor R ι k) {w : FreeMonoid ι} (hw : w.toList.length ≤ k) :
    TauCeti.WordSeries.coeff w (S ⧢ T).toWordSeries =
      TauCeti.WordSeries.coeff w
        (TauCeti.WordSeries.shuffleMul S.toWordSeries T.toWordSeries) := by
  rw [coeff_toWordSeries, evalWord_shuffleMul_of_length_le S T hw,
    TauCeti.WordSeries.coeff_shuffleMul]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
  rw [coeff_toWordSeries, coeff_toWordSeries, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]

/-- Commutativity of `TruncatedTensor.shuffleMul` over a commutative semiring `R`. -/
theorem shuffleMul_comm {R ι : Type*} [CommSemiring R] {k : ℕ}
    (S T : TruncatedTensor R ι k) :
    S ⧢ T = T ⧢ S := by
  rw [shuffleMul_eq_fromWordSeries, shuffleMul_eq_fromWordSeries,
    TauCeti.WordSeries.shuffleMul_comm]

/-- Associativity of `TruncatedTensor.shuffleMul` over any semiring `R`. -/
theorem shuffleMul_assoc {R ι : Type*} [Semiring R] {k : ℕ}
    (S T U : TruncatedTensor R ι k) :
    (S ⧢ T) ⧢ U = S ⧢ (T ⧢ U) := by
  ext j u
  have hju : (List.ofFn u).length ≤ k := by simp; omega
  rw [coeff_shuffleMul, coeff_shuffleMul]
  have hl : (List.unshuffleSplits (List.ofFn u)).map (fun p ↦
      (S ⧢ T).evalWord p.1 * U.evalWord p.2) =
      (List.unshuffleSplits (List.ofFn u)).map (fun p ↦ ((List.unshuffleSplits p.1).map fun q ↦
        S.evalWord q.1 * T.evalWord q.2 * U.evalWord p.2).sum) :=
    List.map_congr_left fun p hp ↦ by
      have hlen := List.length_add_length_of_mem_unshuffleSplits hp
      rw [evalWord_shuffleMul_of_length_le S T (by omega), List.sum_map_mul_right]
  have hr : (List.unshuffleSplits (List.ofFn u)).map (fun p ↦
      S.evalWord p.1 * (T ⧢ U).evalWord p.2) =
      (List.unshuffleSplits (List.ofFn u)).map (fun p ↦ ((List.unshuffleSplits p.2).map fun q ↦
        S.evalWord p.1 * (T.evalWord q.1 * U.evalWord q.2)).sum) :=
    List.map_congr_left fun p hp ↦ by
      have hlen := List.length_add_length_of_mem_unshuffleSplits hp
      rw [evalWord_shuffleMul_of_length_le T U (by omega), List.sum_map_mul_left]
  rw [hl, hr, sum_map_unshuffleSplits_left (List.ofFn u)
    (fun a b c ↦ S.evalWord a * T.evalWord b * U.evalWord c),
    sum_map_unshuffleSplits_right (List.ofFn u)
    (fun a b c ↦ S.evalWord a * (T.evalWord b * U.evalWord c))]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ mul_assoc _ _ _)

private lemma evalWord_one_eq_ite {R ι : Type*} [Zero R] [One R] {k : ℕ} (w : List ι) :
    (1 : TruncatedTensor R ι k).evalWord w = if w = [] then 1 else 0 := by
  rw [evalWord_one]
  by_cases hw : w = []
  · simp [hw]
  · simp [hw, (List.length_pos_of_ne_nil hw).ne']

/-- Left multiplicative identity for `TruncatedTensor.shuffleMul`: `1 ⧢ S = S`. -/
theorem one_shuffleMul {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    1 ⧢ S = S := by
  classical
  ext j u
  rw [coeff_shuffleMul]
  have hmap : (List.unshuffleSplits (List.ofFn u)).map (fun p ↦
      (1 : TruncatedTensor R ι k).evalWord p.1 * S.evalWord p.2) =
      (List.unshuffleSplits (List.ofFn u)).map (fun p ↦
        if p.1 = [] then S.evalWord p.2 else 0) :=
    List.map_congr_left fun p _ ↦ by
      rw [evalWord_one_eq_ite]; split_ifs <;> simp
  rw [hmap, sum_map_unshuffleSplits_ite_nil_left, S.evalWord_ofFn_of_le (Nat.le_of_lt_succ j.isLt)]

/-- Right multiplicative identity for `TruncatedTensor.shuffleMul`: `S ⧢ 1 = S`. -/
theorem shuffleMul_one {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    S ⧢ 1 = S := by
  classical
  ext j u
  rw [coeff_shuffleMul]
  have hmap : (List.unshuffleSplits (List.ofFn u)).map (fun p ↦
      S.evalWord p.1 * (1 : TruncatedTensor R ι k).evalWord p.2) =
      (List.unshuffleSplits (List.ofFn u)).map (fun p ↦
        if p.2 = [] then S.evalWord p.1 else 0) :=
    List.map_congr_left fun p _ ↦ by
      rw [evalWord_one_eq_ite]; split_ifs <;> simp
  rw [hmap, sum_map_unshuffleSplits_ite_nil_right, S.evalWord_ofFn_of_le (Nat.le_of_lt_succ j.isLt)]

/-- Left absorption by zero for `TruncatedTensor.shuffleMul`: `0 ⧢ S = 0`. -/
theorem zero_shuffleMul {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    0 ⧢ S = 0 := by
  ext j u
  simp

/-- Right absorption by zero for `TruncatedTensor.shuffleMul`: `S ⧢ 0 = 0`. -/
theorem shuffleMul_zero {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    S ⧢ 0 = 0 := by
  ext j u
  simp

/-- Left distributivity of `TruncatedTensor.shuffleMul` over addition. -/
theorem add_shuffleMul {R ι : Type*} [Semiring R] {k : ℕ}
    (S T U : TruncatedTensor R ι k) :
    (S + T) ⧢ U = S ⧢ U + T ⧢ U := by
  ext j u
  simp only [coeff_shuffleMul, coeff_add, evalWord_add, add_mul, List.sum_map_add]

/-- Right distributivity of `TruncatedTensor.shuffleMul` over addition. -/
theorem shuffleMul_add {R ι : Type*} [Semiring R] {k : ℕ}
    (S T U : TruncatedTensor R ι k) :
    S ⧢ (T + U) = S ⧢ T + S ⧢ U := by
  ext j u
  simp only [coeff_shuffleMul, coeff_add, evalWord_add, mul_add, List.sum_map_add]

/-- Left scalar compatibility of `TruncatedTensor.shuffleMul` for any distributive scalar tower
`IsScalarTower M R R`. -/
theorem smul_shuffleMul {M R ι : Type*} [Semiring R] [DistribSMul M R] [IsScalarTower M R R]
    {k : ℕ} (m : M) (S T : TruncatedTensor R ι k) :
    (m • S) ⧢ T = m • (S ⧢ T) := by
  ext j u
  simp only [coeff_shuffleMul, coeff_smul, evalWord_smul, smul_mul_assoc]
  have hfun : (fun p : List ι × List ι ↦ m • (S.evalWord p.1 * T.evalWord p.2)) =
      (DistribSMul.toAddMonoidHom R m) ∘ fun p ↦ S.evalWord p.1 * T.evalWord p.2 := rfl
  rw [hfun, ← List.map_map, ← map_list_sum]
  rfl

/-- Right scalar compatibility of `TruncatedTensor.shuffleMul` for any commuting distributive
scalar action `SMulCommClass M R R`. -/
theorem shuffleMul_smul {M R ι : Type*} [Semiring R] [DistribSMul M R] [SMulCommClass M R R]
    {k : ℕ} (m : M) (S T : TruncatedTensor R ι k) :
    S ⧢ (m • T) = m • (S ⧢ T) := by
  ext j u
  simp only [coeff_shuffleMul, coeff_smul, evalWord_smul, mul_smul_comm]
  have hfun : (fun p : List ι × List ι ↦ m • (S.evalWord p.1 * T.evalWord p.2)) =
      (DistribSMul.toAddMonoidHom R m) ∘ fun p ↦ S.evalWord p.1 * T.evalWord p.2 := rfl
  rw [hfun, ← List.map_map, ← map_list_sum]
  rfl

/-- Bundled `R`-bilinear shuffle multiplication map on `TruncatedTensor R ι k`. -/
@[expose] def shuffleMulBilinear {R ι : Type*} [CommSemiring R] {k : ℕ} :
    TruncatedTensor R ι k →ₗ[R] TruncatedTensor R ι k →ₗ[R] TruncatedTensor R ι k :=
  LinearMap.mk₂ R shuffleMul add_shuffleMul (fun r S T ↦ smul_shuffleMul r S T)
    shuffleMul_add (fun r S T ↦ shuffleMul_smul r S T)

/-- Definitional unfolding of `TruncatedTensor.shuffleMulBilinear`. -/
theorem shuffleMulBilinear_def {R ι : Type*} [CommSemiring R] {k : ℕ} :
    (shuffleMulBilinear :
      TruncatedTensor R ι k →ₗ[R] TruncatedTensor R ι k →ₗ[R] TruncatedTensor R ι k) =
      LinearMap.mk₂ R (shuffleMul (R := R) (ι := ι) (k := k)) add_shuffleMul
        (fun r S T ↦ smul_shuffleMul r S T) shuffleMul_add
        (fun r S T ↦ shuffleMul_smul r S T) := by
  rfl

/-- Evaluating `shuffleMulBilinear` on `S` and `T` yields `S ⧢ T`. -/
@[simp, grind =]
theorem shuffleMulBilinear_apply {R ι : Type*} [CommSemiring R] {k : ℕ}
    (S T : TruncatedTensor R ι k) :
    shuffleMulBilinear S T = S ⧢ T := rfl

/-- The `n`-th shuffle power of `S : TruncatedTensor R ι k`. -/
@[expose] def shufflePow {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k)
    (n : ℕ) : TruncatedTensor R ι k :=
  Nat.rec 1 (fun _ ih ↦ ih ⧢ S) n

/-- Definitional recurrence for `TruncatedTensor.shufflePow`. -/
theorem shufflePow_def {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k)
    (n : ℕ) :
    S.shufflePow n = Nat.rec 1 (fun _ ih ↦ ih ⧢ S) n := rfl

/-- Zeroth shuffle power equals `1`. -/
@[simp, grind =]
theorem shufflePow_zero {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    S.shufflePow 0 = 1 := rfl

/-- Successor recurrence for `TruncatedTensor.shufflePow`:
`S.shufflePow (n + 1) = S.shufflePow n ⧢ S`. -/
theorem shufflePow_succ {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k)
    (n : ℕ) :
    S.shufflePow (n + 1) = S.shufflePow n ⧢ S := rfl

/-- First shuffle power equals `S`. -/
@[simp, grind =]
theorem shufflePow_one {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k) :
    S.shufflePow 1 = S :=
  one_shuffleMul S

/-- Additive exponent law for `TruncatedTensor.shufflePow`. -/
theorem shufflePow_add {R ι : Type*} [Semiring R] {k : ℕ} (S : TruncatedTensor R ι k)
    (m n : ℕ) :
    S.shufflePow (m + n) = S.shufflePow m ⧢ S.shufflePow n := by
  induction n with
  | zero => rw [Nat.add_zero, shufflePow_zero, shuffleMul_one]
  | succ n ih => rw [← Nat.add_assoc, shufflePow_succ, ih, shufflePow_succ, shuffleMul_assoc]

/-- Shuffling any truncated tensor `T` on the right with a tensor `S` concentrated in degree `1`
evaluates on words `w` of length at most `k` as the sum over all single-letter removals of `w`. -/
theorem evalWord_shuffleMul_levelOne_right {R ι : Type*} [Semiring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : ∀ j : Fin (k + 1), j.val ≠ 1 → S.coeff j = 0)
    (T : TruncatedTensor R ι k) {w : List ι} (hw : w.length ≤ k) :
    (T ⧢ S).evalWord w =
      ∑ r : Fin w.length, T.evalWord (w.eraseIdx r.val) * S.evalWord [w[r.val]] := by
  rw [evalWord_shuffleMul_of_length_le T S hw]
  have hcongr : (List.unshuffleSplits w).map (fun p ↦ T.evalWord p.1 * S.evalWord p.2) =
      (List.unshuffleSplits w).map (fun p ↦
        if h : p.2.length = 1 then T.evalWord p.1 * S.evalWord [p.2[0]'(by omega)] else 0) := by
    refine List.map_congr_left fun p hp ↦ ?_
    have hlen := List.length_add_length_of_mem_unshuffleSplits hp
    have hp2 : p.2.length ≤ k := by omega
    by_cases h1 : p.2.length = 1
    · simp only [h1, ↓reduceDIte]
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      simp [ha]
    · simp only [h1, ↓reduceDIte, evalWord_of_length_le S hp2,
        hS ⟨p.2.length, Nat.lt_succ_of_le hp2⟩ h1]
      simp
  exact (congrArg List.sum hcongr).trans
    (sum_map_unshuffleSplits_length_one_right w fun u a ↦ T.evalWord u * S.evalWord [a])

/-- Shuffling `T` on the right with the level-`1` linear inclusion `inclLinearMap R ι k v`
evaluates on words `w` of length at most `k` as the `v`-weighted single-letter removal sum. -/
theorem evalWord_shuffleMul_inclLinearMap_right {R ι : Type*} [CommSemiring R] {k : ℕ}
    (T : TruncatedTensor R ι k) (v : ι → R) {w : List ι} (hw : w.length ≤ k) :
    (T ⧢ inclLinearMap R ι k v).evalWord w =
      ∑ r : Fin w.length, T.evalWord (w.eraseIdx r.val) * v w[r.val] := by
  have hlevel : ∀ j : Fin (k + 1), j.val ≠ 1 → (inclLinearMap R ι k v).coeff j = 0 := by
    intro j hj
    ext u
    simp [coeff_inclLinearMap, hj]
  rw [evalWord_shuffleMul_levelOne_right hlevel T hw]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hw_pos : [w[r.val]].length ≤ k := by have := r.isLt; simp; omega
  rw [TruncatedTensor.evalWord_of_length_le (inclLinearMap R ι k v) hw_pos]
  simp

/-- Shuffling any truncated tensor `T` with a degree-`1` singleton basis element
`inclLinearMap R ι k (Pi.single i 1)` gives the sum over all `w.length` single-letter removals
matching `i`. -/
theorem evalWord_shuffleMul_single_right {R ι : Type*} [CommSemiring R] [DecidableEq ι] {k : ℕ}
    (T : TruncatedTensor R ι k) (i : ι) {w : List ι} (hw : w.length ≤ k) :
    (T ⧢ inclLinearMap R ι k (Pi.single i (1 : R))).evalWord w =
      ∑ r : Fin w.length, if w[r.val] = i then T.evalWord (w.eraseIdx r.val) else 0 := by
  rw [evalWord_shuffleMul_inclLinearMap_right T (Pi.single i (1 : R)) hw]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : w[r.val] = i
  · simp [hr]
  · simp [hr]

private lemma evalWord_pow_of_levelOne {R ι : Type*} [CommSemiring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : ∀ j : Fin (k + 1), j.val ≠ 1 → S.coeff j = 0) :
    ∀ (n : ℕ) {w : List ι}, w.length ≤ k →
      (S ^ n).evalWord w = if w.length = n then (w.map fun i ↦ S.evalWord [i]).prod else 0
  | 0, w, hw => by
    rw [pow_zero, evalWord_one]
    by_cases h0 : w.length = 0
    · simp [List.length_eq_zero_iff.mp h0]
    · simp [h0]
  | n + 1, w, hw => by
    rw [pow_succ', evalWord_mul_of_length_le S (S ^ n) hw]
    cases w with
    | nil =>
      rw [List.wordConv_nil]
      have hS0 : S.evalWord [] = 0 := by
        rw [S.evalWord_of_length_le (w := []) (Nat.zero_le k)]
        simp only [List.length_nil]
        rw [hS ⟨0, Nat.zero_lt_succ k⟩ (by simp)]
        rfl
      simp [hS0]
    | cons a u =>
      rw [List.wordConv_cons]
      have hS0 : S.evalWord [] = 0 := by
        rw [S.evalWord_of_length_le (w := []) (Nat.zero_le k)]
        simp only [List.length_nil]
        rw [hS ⟨0, Nat.zero_lt_succ k⟩ (by simp)]
        rfl
      rw [hS0, zero_mul, zero_add]
      cases u with
      | nil =>
        rw [List.wordConv_nil,
          evalWord_pow_of_levelOne hS n (by simp only [List.length_cons] at hw; omega)]
        simp [eq_comm]
      | cons b v =>
        rw [List.wordConv_cons]
        have hconv0 : List.wordConv (fun x ↦ S.evalWord (a :: b :: x)) (S ^ n).evalWord v = 0 := by
          rw [List.wordConv_def]
          refine List.sum_eq_zero fun y hy ↦ ?_
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
          have hplen := List.append_eq_of_mem_wordSplits hp
          have hlen : (a :: b :: p.1).length ≤ k := by
            simp only [List.length_cons] at hw
            have := congrArg List.length hplen
            simp only [List.length_cons, List.length_append] at this ⊢
            omega
          have hne : (a :: b :: p.1).length ≠ 1 := by simp
          rw [evalWord_of_length_le S hlen,
            hS ⟨(a :: b :: p.1).length, Nat.lt_succ_of_le hlen⟩ hne]
          simp
        rw [hconv0, add_zero,
          evalWord_pow_of_levelOne hS n (by simp only [List.length_cons] at hw ⊢; omega)]
        simp [mul_ite]

/-- When `S : TruncatedTensor R ι k` is concentrated in degree `1`, its `n`-th shuffle power equals
`n! • S ^ n` for every `n : ℕ`. -/
theorem shufflePow_eq_factorial_nsmul_pow_of_levelOne {R ι : Type*} [CommSemiring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : ∀ j : Fin (k + 1), j.val ≠ 1 → S.coeff j = 0) (n : ℕ) :
    S.shufflePow n = (n.factorial : R) • (S ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext j u
    have hju : (List.ofFn u).length ≤ k := by simp; omega
    rw [← (S.shufflePow (n + 1)).evalWord_ofFn_of_le (Nat.le_of_lt_succ j.isLt),
      ← ((Nat.factorial (n + 1) : R) • S ^ (n + 1)).evalWord_ofFn_of_le
        (Nat.le_of_lt_succ j.isLt)]
    rw [shufflePow_succ, evalWord_shuffleMul_levelOne_right hS (S.shufflePow n) hju, ih,
      evalWord_smul, smul_eq_mul, evalWord_pow_of_levelOne hS (n + 1) hju]
    have hsum : (∑ r : Fin (List.ofFn u).length,
        ((n.factorial : R) • (S ^ n)).evalWord ((List.ofFn u).eraseIdx r.val) *
          S.evalWord [(List.ofFn u)[r.val]]) =
        ∑ r : Fin (List.ofFn u).length,
          if (List.ofFn u).length = n + 1 then
            (n.factorial : R) * ((List.ofFn u).map fun i ↦ S.evalWord [i]).prod
          else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have herase_len : ((List.ofFn u).eraseIdx r.val).length = (List.ofFn u).length - 1 :=
        List.length_eraseIdx_of_lt r.isLt
      have herase_le : ((List.ofFn u).eraseIdx r.val).length ≤ k := by omega
      rw [evalWord_smul, smul_eq_mul, evalWord_pow_of_levelOne hS n herase_le, herase_len]
      simp only [List.length_ofFn]
      split_ifs with h1 h2
      · rw [mul_assoc]
        congr 1
        rw [mul_comm, ← List.eraseIdx_map]
        have hlt : r.val < ((List.ofFn u).map fun i ↦ S.evalWord [i]).length := by
          simpa using r.isLt
        have hmul := List.CommMonoid.mul_prod_eraseIdx hlt
        simpa only [List.getElem_map] using hmul
      · exfalso; have hr := r.isLt; simp only [List.length_ofFn] at hr; omega
      · exfalso; omega
      · rw [mul_zero, zero_mul]
    rw [hsum]
    split_ifs with hn
    · rw [Finset.sum_const, Finset.card_fin, hn, nsmul_eq_mul, ← mul_assoc,
        ← Nat.cast_mul, Nat.factorial_succ]
    · simp

/-- Non-vacuity and separation witness on `TruncatedTensor ℝ (Fin 2) 2`: the degree-`1` singleton
basis generators `e₀` and `e₁` commute under `⧢` while failing to commute under concatenation `*`.
-/
theorem single_zero_shuffleMul_single_one_eq_and_mul_ne :
    inclLinearMap ℝ (Fin 2) 2 (Pi.single 0 1) ⧢ inclLinearMap ℝ (Fin 2) 2 (Pi.single 1 1) =
      inclLinearMap ℝ (Fin 2) 2 (Pi.single 1 1) ⧢ inclLinearMap ℝ (Fin 2) 2 (Pi.single 0 1) ∧
    inclLinearMap ℝ (Fin 2) 2 (Pi.single 0 1) * inclLinearMap ℝ (Fin 2) 2 (Pi.single 1 1) ≠
      inclLinearMap ℝ (Fin 2) 2 (Pi.single 1 1) * inclLinearMap ℝ (Fin 2) 2 (Pi.single 0 1) := by
  let X : TruncatedTensor ℝ (Fin 2) 2 := inclLinearMap ℝ (Fin 2) 2 (Pi.single 0 1)
  let Y : TruncatedTensor ℝ (Fin 2) 2 := inclLinearMap ℝ (Fin 2) 2 (Pi.single 1 1)
  refine ⟨shuffleMul_comm X Y, fun h ↦ ?_⟩
  have hc := congrArg (fun Z : TruncatedTensor ℝ (Fin 2) 2 ↦ Z.coeff 2 ![0, 1]) h
  rw [coeff_mul] at hc
  dsimp at hc
  rw [Fin.sum_univ_three] at hc
  simp at hc

/-- Existential non-vacuity witness on `TruncatedTensor ℝ (Fin 2) 2`: there exist tensors whose
shuffle product commutes while their concatenation product does not. -/
theorem exists_shuffleMul_comm_and_mul_ne :
    ∃ X Y : TruncatedTensor ℝ (Fin 2) 2, X ⧢ Y = Y ⧢ X ∧ X * Y ≠ Y * X :=
  ⟨_, _, single_zero_shuffleMul_single_one_eq_and_mul_ne⟩

end ShuffleProduct

end TruncatedTensor

/-! ### 2. Shuffle Product on `TruncatedTensorAlgebra` -/

namespace TruncatedTensorAlgebra

section ShuffleProduct

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι] {N : ℕ}

/-- Shuffle product on `TruncatedTensorAlgebra R M N` induced by a finite `R`-basis
`b : Module.Basis ι R M` via the canonical algebra equivalence `algEquivTruncatedTensor b N`. -/
@[expose] noncomputable def shuffleMul (b : Module.Basis ι R M)
    (x y : TruncatedTensorAlgebra R M N) :
    TruncatedTensorAlgebra R M N :=
  (algEquivTruncatedTensor b N).symm
    (TruncatedTensor.shuffleMul (algEquivTruncatedTensor b N x) (algEquivTruncatedTensor b N y))

/-- Definitional formula for `TruncatedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_def (b : Module.Basis ι R M) (x y : TruncatedTensorAlgebra R M N) :
    shuffleMul b x y =
      (algEquivTruncatedTensor b N).symm
        (TruncatedTensor.shuffleMul (algEquivTruncatedTensor b N x)
          (algEquivTruncatedTensor b N y)) := rfl

/-- `algEquivTruncatedTensor b N` intertwines `TruncatedTensorAlgebra.shuffleMul b` with
`TruncatedTensor.shuffleMul`. -/
@[simp, grind =]
theorem algEquivTruncatedTensor_shuffleMul (b : Module.Basis ι R M)
    (x y : TruncatedTensorAlgebra R M N) :
    algEquivTruncatedTensor b N (shuffleMul b x y) =
      TruncatedTensor.shuffleMul (algEquivTruncatedTensor b N x)
        (algEquivTruncatedTensor b N y) :=
  (algEquivTruncatedTensor b N).apply_symm_apply _

private lemma evalWord_algEquivTruncatedTensor (b : Module.Basis ι R M)
    (x : TruncatedTensorAlgebra R M N) {w : List ι} (hw : w.length ≤ N) :
    (algEquivTruncatedTensor b N x).evalWord w = wordCoordLinearMap b w x := by
  rw [TruncatedTensor.evalWord_of_length_le _ hw, coeff_algEquivTruncatedTensor,
    List.ofFn_getElem]

/-- Word-coordinate formula for `TruncatedTensorAlgebra.shuffleMul b x y` on words `w` of length
at most `N`. -/
@[simp, grind =]
theorem wordCoordLinearMap_shuffleMul (b : Module.Basis ι R M) {w : List ι} (hw : w.length ≤ N)
    (x y : TruncatedTensorAlgebra R M N) :
    wordCoordLinearMap b w (shuffleMul b x y) =
      ((List.unshuffleSplits w).map fun p ↦
        wordCoordLinearMap b p.1 x * wordCoordLinearMap b p.2 y).sum := by
  rw [← evalWord_algEquivTruncatedTensor b (shuffleMul b x y) hw,
    algEquivTruncatedTensor_shuffleMul, TruncatedTensor.evalWord_shuffleMul_of_length_le _ _ hw]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  have hlen := List.length_add_length_of_mem_unshuffleSplits hp
  rw [evalWord_algEquivTruncatedTensor b x (by omega),
    evalWord_algEquivTruncatedTensor b y (by omega)]

/-- Commutativity of `TruncatedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_comm (b : Module.Basis ι R M) (x y : TruncatedTensorAlgebra R M N) :
    shuffleMul b x y = shuffleMul b y x := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul]
  exact TruncatedTensor.shuffleMul_comm _ _

/-- Associativity of `TruncatedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_assoc (b : Module.Basis ι R M) (x y z : TruncatedTensorAlgebra R M N) :
    shuffleMul b (shuffleMul b x y) z = shuffleMul b x (shuffleMul b y z) := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul]
  exact TruncatedTensor.shuffleMul_assoc _ _ _

/-- Left multiplicative identity for `TruncatedTensorAlgebra.shuffleMul`. -/
theorem one_shuffleMul (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) :
    shuffleMul b 1 x = x := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_one]
  exact TruncatedTensor.one_shuffleMul _

/-- Right multiplicative identity for `TruncatedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_one (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) :
    shuffleMul b x 1 = x := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_one]
  exact TruncatedTensor.shuffleMul_one _

/-- Left absorption by zero for `TruncatedTensorAlgebra.shuffleMul`. -/
theorem zero_shuffleMul (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) :
    shuffleMul b 0 x = 0 := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_zero]
  exact TruncatedTensor.zero_shuffleMul _

/-- Right absorption by zero for `TruncatedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_zero (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) :
    shuffleMul b x 0 = 0 := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_zero]
  exact TruncatedTensor.shuffleMul_zero _

/-- Left distributivity of `TruncatedTensorAlgebra.shuffleMul` over addition. -/
theorem add_shuffleMul (b : Module.Basis ι R M) (x y z : TruncatedTensorAlgebra R M N) :
    shuffleMul b (x + y) z = shuffleMul b x z + shuffleMul b y z := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_add]
  exact TruncatedTensor.add_shuffleMul _ _ _

/-- Right distributivity of `TruncatedTensorAlgebra.shuffleMul` over addition. -/
theorem shuffleMul_add (b : Module.Basis ι R M) (x y z : TruncatedTensorAlgebra R M N) :
    shuffleMul b x (y + z) = shuffleMul b x y + shuffleMul b x z := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_add]
  exact TruncatedTensor.shuffleMul_add _ _ _

/-- Left `R`-scalar compatibility of `TruncatedTensorAlgebra.shuffleMul`. -/
theorem smul_shuffleMul (b : Module.Basis ι R M) (r : R)
    (x y : TruncatedTensorAlgebra R M N) :
    shuffleMul b (r • x) y = r • shuffleMul b x y := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_smul]
  exact TruncatedTensor.smul_shuffleMul r _ _

/-- Right `R`-scalar compatibility of `TruncatedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_smul (b : Module.Basis ι R M) (r : R)
    (x y : TruncatedTensorAlgebra R M N) :
    shuffleMul b x (r • y) = r • shuffleMul b x y := by
  apply (algEquivTruncatedTensor b N).injective
  simp only [algEquivTruncatedTensor_shuffleMul, map_smul]
  exact TruncatedTensor.shuffleMul_smul r _ _

/-- The `n`-th shuffle power of `x : TruncatedTensorAlgebra R M N` with respect to `b`. -/
@[expose] noncomputable def shufflePow (b : Module.Basis ι R M)
    (x : TruncatedTensorAlgebra R M N) (n : ℕ) : TruncatedTensorAlgebra R M N :=
  Nat.rec 1 (fun _ ih ↦ shuffleMul b ih x) n

/-- Definitional recurrence for `TruncatedTensorAlgebra.shufflePow`. -/
theorem shufflePow_def (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) (n : ℕ) :
    shufflePow b x n = Nat.rec 1 (fun _ ih ↦ shuffleMul b ih x) n := rfl

/-- Zeroth shuffle power in `TruncatedTensorAlgebra` equals `1`. -/
@[simp, grind =]
theorem shufflePow_zero (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) :
    shufflePow b x 0 = 1 := rfl

/-- Successor recurrence for `TruncatedTensorAlgebra.shufflePow`. -/
theorem shufflePow_succ (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) (n : ℕ) :
    shufflePow b x (n + 1) = shuffleMul b (shufflePow b x n) x := rfl

/-- First shuffle power in `TruncatedTensorAlgebra` equals `x`. -/
@[simp, grind =]
theorem shufflePow_one (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) :
    shufflePow b x 1 = x :=
  one_shuffleMul b x

/-- Additive exponent law for `TruncatedTensorAlgebra.shufflePow`. -/
theorem shufflePow_add (b : Module.Basis ι R M) (x : TruncatedTensorAlgebra R M N) (m n : ℕ) :
    shufflePow b x (m + n) = shuffleMul b (shufflePow b x m) (shufflePow b x n) := by
  induction n with
  | zero => rw [Nat.add_zero, shufflePow_zero, shuffleMul_one]
  | succ n ih => rw [← Nat.add_assoc, shufflePow_succ, ih, shufflePow_succ, shuffleMul_assoc]

/-- `algEquivTruncatedTensor b N` intertwines `TruncatedTensorAlgebra.shufflePow` with
`TruncatedTensor.shufflePow`. -/
@[simp, grind =]
theorem algEquivTruncatedTensor_shufflePow (b : Module.Basis ι R M)
    (x : TruncatedTensorAlgebra R M N) (n : ℕ) :
    algEquivTruncatedTensor b N (shufflePow b x n) =
      (algEquivTruncatedTensor b N x).shufflePow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [shufflePow_succ, algEquivTruncatedTensor_shuffleMul, ih, TruncatedTensor.shufflePow_succ]

/-- When `x : TruncatedTensorAlgebra R M N` is concentrated in degree `1`, its `n`-th shuffle power
equals `(n.factorial : R) • (x ^ n)`. -/
theorem shufflePow_eq_factorial_nsmul_pow_of_levelOne (b : Module.Basis ι R M)
    {x : TruncatedTensorAlgebra R M N} (hx : ∀ j : Fin (N + 1), j.val ≠ 1 → x.coeff j = 0)
    (n : ℕ) :
    shufflePow b x n = (n.factorial : R) • (x ^ n) := by
  apply (algEquivTruncatedTensor b N).injective
  rw [algEquivTruncatedTensor_shufflePow, map_smul, map_pow]
  refine TruncatedTensor.shufflePow_eq_factorial_nsmul_pow_of_levelOne (fun j hj ↦ ?_) n
  ext u
  rw [coeff_algEquivTruncatedTensor, wordCoordLinearMap_apply]
  have hlen : (List.ofFn u).length ≤ N := by simp; omega
  simp only [hlen, ↓reduceDIte]
  have hzero : x.coeff ⟨(List.ofFn u).length, Nat.lt_succ_of_le hlen⟩ = 0 := by
    apply hx
    simpa using hj
  rw [hzero, map_zero]
  rfl

end ShuffleProduct

end TruncatedTensorAlgebra

/-! ### 3. Shuffle Product on `ExtendedTensorAlgebra` -/

namespace ExtendedTensorAlgebra

section ShuffleProduct

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- Basis-induced shuffle product on `ExtendedTensorAlgebra R M`, synthesized from word coordinates
via `ofWordFun b` and `wordCoordLinearMap b`. -/
@[expose] noncomputable def shuffleMul (b : Module.Basis ι R M) (x y : ExtendedTensorAlgebra R M) :
    ExtendedTensorAlgebra R M :=
  ofWordFun b (fun w ↦ ((List.unshuffleSplits w).map fun p ↦
    wordCoordLinearMap b p.1 x * wordCoordLinearMap b p.2 y).sum)

/-- Definitional formula for `ExtendedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_def (b : Module.Basis ι R M) (x y : ExtendedTensorAlgebra R M) :
    shuffleMul b x y =
      ofWordFun b (fun w ↦ ((List.unshuffleSplits w).map fun p ↦
        wordCoordLinearMap b p.1 x * wordCoordLinearMap b p.2 y).sum) := rfl

/-- Word-coordinate extraction formula for `ExtendedTensorAlgebra.shuffleMul`. -/
@[simp, grind =]
theorem wordCoordLinearMap_shuffleMul (b : Module.Basis ι R M) (w : List ι)
    (x y : ExtendedTensorAlgebra R M) :
    wordCoordLinearMap b w (shuffleMul b x y) =
      ((List.unshuffleSplits w).map fun p ↦
        wordCoordLinearMap b p.1 x * wordCoordLinearMap b p.2 y).sum := by
  rw [shuffleMul_def, wordCoordLinearMap_ofWordFun]

/-- Truncation compatibility: `truncateAlgHom N` sends `ExtendedTensorAlgebra.shuffleMul b x y`
to `TruncatedTensorAlgebra.shuffleMul b (x.truncateAlgHom N) (y.truncateAlgHom N)`. -/
@[simp, grind =]
theorem truncateAlgHom_shuffleMul (b : Module.Basis ι R M) (N : ℕ)
    (x y : ExtendedTensorAlgebra R M) :
    (shuffleMul b x y).truncateAlgHom N =
      TruncatedTensorAlgebra.shuffleMul b (x.truncateAlgHom N) (y.truncateAlgHom N) := by
  apply (TruncatedTensorAlgebra.algEquivTruncatedTensor b N).injective
  ext j u
  have hj : (List.ofFn u).length ≤ N := by simp; omega
  rw [TruncatedTensorAlgebra.coeff_algEquivTruncatedTensor,
    TruncatedTensorAlgebra.coeff_algEquivTruncatedTensor,
    TruncatedTensorAlgebra.wordCoordLinearMap_truncateAlgHom b hj,
    wordCoordLinearMap_shuffleMul,
    TruncatedTensorAlgebra.wordCoordLinearMap_shuffleMul b hj]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  have hlen := List.length_add_length_of_mem_unshuffleSplits hp
  rw [TruncatedTensorAlgebra.wordCoordLinearMap_truncateAlgHom b (by omega),
    TruncatedTensorAlgebra.wordCoordLinearMap_truncateAlgHom b (by omega)]

/-- Commutativity of `ExtendedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_comm (b : Module.Basis ι R M) (x y : ExtendedTensorAlgebra R M) :
    shuffleMul b x y = shuffleMul b y x := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul]
  exact TruncatedTensorAlgebra.shuffleMul_comm b _ _

/-- Associativity of `ExtendedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_assoc (b : Module.Basis ι R M) (x y z : ExtendedTensorAlgebra R M) :
    shuffleMul b (shuffleMul b x y) z = shuffleMul b x (shuffleMul b y z) := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul]
  exact TruncatedTensorAlgebra.shuffleMul_assoc b _ _ _

/-- Left multiplicative identity for `ExtendedTensorAlgebra.shuffleMul`. -/
theorem one_shuffleMul (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) :
    shuffleMul b 1 x = x := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_one]
  exact TruncatedTensorAlgebra.one_shuffleMul b _

/-- Right multiplicative identity for `ExtendedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_one (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) :
    shuffleMul b x 1 = x := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_one]
  exact TruncatedTensorAlgebra.shuffleMul_one b _

/-- Left absorption by zero for `ExtendedTensorAlgebra.shuffleMul`. -/
theorem zero_shuffleMul (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) :
    shuffleMul b 0 x = 0 := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_zero]
  exact TruncatedTensorAlgebra.zero_shuffleMul b _

/-- Right absorption by zero for `ExtendedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_zero (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) :
    shuffleMul b x 0 = 0 := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_zero]
  exact TruncatedTensorAlgebra.shuffleMul_zero b _

/-- Left distributivity of `ExtendedTensorAlgebra.shuffleMul` over addition. -/
theorem add_shuffleMul (b : Module.Basis ι R M) (x y z : ExtendedTensorAlgebra R M) :
    shuffleMul b (x + y) z = shuffleMul b x z + shuffleMul b y z := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_add]
  exact TruncatedTensorAlgebra.add_shuffleMul b _ _ _

/-- Right distributivity of `ExtendedTensorAlgebra.shuffleMul` over addition. -/
theorem shuffleMul_add (b : Module.Basis ι R M) (x y z : ExtendedTensorAlgebra R M) :
    shuffleMul b x (y + z) = shuffleMul b x y + shuffleMul b x z := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_add]
  exact TruncatedTensorAlgebra.shuffleMul_add b _ _ _

/-- Left `R`-scalar compatibility of `ExtendedTensorAlgebra.shuffleMul`. -/
theorem smul_shuffleMul (b : Module.Basis ι R M) (r : R) (x y : ExtendedTensorAlgebra R M) :
    shuffleMul b (r • x) y = r • shuffleMul b x y := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_smul]
  exact TruncatedTensorAlgebra.smul_shuffleMul b r _ _

/-- Right `R`-scalar compatibility of `ExtendedTensorAlgebra.shuffleMul`. -/
theorem shuffleMul_smul (b : Module.Basis ι R M) (r : R) (x y : ExtendedTensorAlgebra R M) :
    shuffleMul b x (r • y) = r • shuffleMul b x y := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  simp only [truncateAlgHom_shuffleMul, map_smul]
  exact TruncatedTensorAlgebra.shuffleMul_smul b r _ _

/-- The `n`-th shuffle power of `x : ExtendedTensorAlgebra R M` with respect to `b`. -/
@[expose] noncomputable def shufflePow (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M)
    (n : ℕ) : ExtendedTensorAlgebra R M :=
  Nat.rec 1 (fun _ ih ↦ shuffleMul b ih x) n

/-- Definitional recurrence for `ExtendedTensorAlgebra.shufflePow`. -/
theorem shufflePow_def (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) (n : ℕ) :
    shufflePow b x n = Nat.rec 1 (fun _ ih ↦ shuffleMul b ih x) n := rfl

/-- Zeroth shuffle power in `ExtendedTensorAlgebra` equals `1`. -/
@[simp, grind =]
theorem shufflePow_zero (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) :
    shufflePow b x 0 = 1 := rfl

/-- Successor recurrence for `ExtendedTensorAlgebra.shufflePow`. -/
theorem shufflePow_succ (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) (n : ℕ) :
    shufflePow b x (n + 1) = shuffleMul b (shufflePow b x n) x := rfl

/-- First shuffle power in `ExtendedTensorAlgebra` equals `x`. -/
@[simp, grind =]
theorem shufflePow_one (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) :
    shufflePow b x 1 = x :=
  one_shuffleMul b x

/-- Additive exponent law for `ExtendedTensorAlgebra.shufflePow`. -/
theorem shufflePow_add (b : Module.Basis ι R M) (x : ExtendedTensorAlgebra R M) (m n : ℕ) :
    shufflePow b x (m + n) = shuffleMul b (shufflePow b x m) (shufflePow b x n) := by
  induction n with
  | zero => rw [Nat.add_zero, shufflePow_zero, shuffleMul_one]
  | succ n ih => rw [← Nat.add_assoc, shufflePow_succ, ih, shufflePow_succ, shuffleMul_assoc]

/-- Truncation compatibility for `ExtendedTensorAlgebra.shufflePow`. -/
@[simp, grind =]
theorem truncateAlgHom_shufflePow (b : Module.Basis ι R M) (N : ℕ)
    (x : ExtendedTensorAlgebra R M) (n : ℕ) :
    (shufflePow b x n).truncateAlgHom N =
      TruncatedTensorAlgebra.shufflePow b (x.truncateAlgHom N) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [shufflePow_succ, truncateAlgHom_shuffleMul, ih, TruncatedTensorAlgebra.shufflePow_succ]

/-- When `x : ExtendedTensorAlgebra R M` is concentrated in degree `1`, its `n`-th shuffle power
equals `(n.factorial : R) • (x ^ n)`. -/
theorem shufflePow_eq_factorial_nsmul_pow_of_levelOne (b : Module.Basis ι R M)
    {x : ExtendedTensorAlgebra R M} (hx : ∀ m : ℕ, m ≠ 1 → x.coeff m = 0) (n : ℕ) :
    shufflePow b x n = (n.factorial : R) • (x ^ n) := by
  rw [ext_iff_forall_truncateAlgHom]
  intro N
  rw [truncateAlgHom_shufflePow, map_smul, map_pow]
  exact TruncatedTensorAlgebra.shufflePow_eq_factorial_nsmul_pow_of_levelOne b
    (fun j hj ↦ by rw [coeff_truncateAlgHom]; exact hx j.val hj) n

/-- Concrete non-vacuity witness on `ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin 2))`: the
degree-`1` basis element `y = ofVector (EuclideanSpace.stdBasis 2 0)` satisfies
`shufflePow (EuclideanSpace.stdBasis 2) y 2 = 2 • (y ^ 2)` with non-vanishing degree-`2`
component. -/
theorem ofVector_stdBasis_shufflePow_two :
    let y : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ofVector (EuclideanSpace.stdBasis 2 0)
    shufflePow (EuclideanSpace.stdBasis 2) y 2 = (2 : ℕ) • (y ^ 2) ∧
      (shufflePow (EuclideanSpace.stdBasis 2) y 2).coeff 2 ≠ 0 := by
  let b := EuclideanSpace.stdBasis 2
  let y : ExtendedTensorAlgebra ℝ (EuclideanSpace ℝ (Fin 2)) := ofVector (b 0)
  have hy : ∀ m : ℕ, m ≠ 1 → y.coeff m = 0 := by
    intro m hm
    rcases m with _ | _ | k
    · exact coeff_ofVector_zero (b 0)
    · exact absurd rfl hm
    · rfl
  have hpow : shufflePow b y 2 = (2 : ℕ) • (y ^ 2) := by
    rw [shufflePow_eq_factorial_nsmul_pow_of_levelOne b hy 2, Nat.cast_smul_eq_nsmul,
      Nat.factorial_two]
  refine ⟨hpow, fun h0 ↦ ?_⟩
  have hw0 : wordCoordLinearMap b [0, 0] (shufflePow b y 2) = 0 := by
    rw [wordCoordLinearMap_apply]
    have h2 : (shufflePow b y 2).coeff 2 = 0 := h0
    exact (congrArg
      (TensorPower.multilinearMapToDual ℝ (EuclideanSpace ℝ (Fin 2)) 2
        fun r ↦ b.coord ([0, 0] : List (Fin 2))[r.val]) h2).trans (map_zero _)
  have hw1 : wordCoordLinearMap b [0, 0] (shufflePow b y 2) = 2 := by
    have h00 : wordCoordLinearMap b [0] y = 1 := by
      simp [y, Module.Basis.coord_apply]
    have hnil : wordCoordLinearMap b [] y = 0 := by
      simp [y]
    rw [hpow, map_nsmul, pow_two, wordCoordLinearMap_mul]
    simp only [List.wordConv_cons, List.wordConv_nil, hnil, zero_mul, mul_zero, zero_add,
      add_zero, h00]
    norm_num
  rw [hw0] at hw1
  norm_num at hw1

end ShuffleProduct

end ExtendedTensorAlgebra
