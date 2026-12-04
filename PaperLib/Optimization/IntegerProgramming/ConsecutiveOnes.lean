/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.ConsecutiveIntervals
public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints

/-!
# Consecutive-Ones Matrices, Fulkerson–Gross Total Unimodularity, and Set-Covering Polyhedra

This module develops consecutive-ones vectors and matrices over ordered column index types,
proves the **Fulkerson–Gross total unimodularity theorem** for row- and column-consecutive-ones
matrices (including up to arbitrary column or row permutations), establishes **Hoffman–Kruskal
integrality and integer-hull exactness** for consecutive-ones set-covering box polytopes, and
provides positive consecutive-ones vs. circular-ones separation witnesses. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Consecutive-ones rows and matrices**: `PaperLib.Matrix.IsConsecutiveOnesRow` characterizes
  vectors `r : n → R` whose `1`-entries form an order-connected interval `S : Set n` with all
  remaining entries `0`, and `PaperLib.Matrix.IsConsecutiveOnesMatrix` lifts this row-wise to
  `Matrix m n R`. Bridge lemmas connect `Fin k` consecutive-ones rows to explicit half-open index
  intervals `[a, b)` and `Finset.IsConsecutiveInterval`.
- **Fulkerson–Gross theorem**: over any commutative ring `R` and any linearly ordered index type
  `n`, every row-consecutive-ones matrix `A : Matrix m n R` is `Matrix.IsTotallyUnimodular`,
  proved by lifting entries to `ℤ`, sorting arbitrary injective `Fin s → n` column samples to
  strictly monotone embeddings, right-multiplying by an upper-bidiagonal unit-determinant integer
  matrix `U` (`U.det = 1`), and reducing every row of the product to
  `Matrix.IsDifferenceOrUnitRow` (`Matrix.isTotallyUnimodular_of_differenceOrUnitRows`).
  Transposition and column-permutation invariance yield column-consecutive-ones and
  permuted-consecutive-ones total unimodularity.
- **Set-covering polyhedra**: `PaperLib.Matrix.setCoveringPolytope B b ℓ u` captures bounded
  covering polyhedra `{x | (∀ j, ℓ j ≤ x j ≤ u j) ∧ ∀ i, b i ≤ (B *ᵥ x) i}`, with
  extreme-point integrality and `integerHull P = P` for totally unimodular (and in particular row-
  or column-consecutive-ones) integer matrices.
- **Separation witnesses**: nontrivial positive `2 × 3` consecutive-ones witness vs. the `3 × 3`
  circular-ones set-covering matrix (`oddCycleSumMatrix`), which admits no consecutive-ones linear
  order on columns and produces a half-integer extreme point `(1/2, 1/2, 1/2)` outside its
  integer hull.

## Main definitions

- `PaperLib.Matrix.IsConsecutiveOnesRow`, `PaperLib.Matrix.IsConsecutiveOnesMatrix`:
  consecutive-ones predicates for vectors over `[Preorder n]` and matrices over ordered columns.
- `PaperLib.Matrix.setCoveringPolytope`: box-constrained set-covering polyhedron
  `{x | (∀ j, ℓ j ≤ x j ≤ u j) ∧ ∀ i, b i ≤ (B *ᵥ x) i}`.
- `PaperLib.Optimization.consecutiveOnesWitnessMatrix`,
  `PaperLib.Optimization.circularOnesCoverPolytope`: positive `2 × 3` consecutive-ones witness
  matrix and `3 × 3` circular-ones covering polytope.

## Main results

- `PaperLib.Matrix.isConsecutiveOnesRow_iff_zero_or_one_and_ordConnected`,
  `PaperLib.Matrix.isConsecutiveOnesRow_fin_iff_exists_lt`,
  `PaperLib.Matrix.isConsecutiveOnesRow_fin_of_isConsecutiveInterval`: order-connected `{0, 1}`
  characterization and `Fin k` interval bridges.
- `PaperLib.Matrix.IsConsecutiveOnesRow.isTotallyUnimodular`,
  `PaperLib.Matrix.IsConsecutiveOnesMatrix.isTotallyUnimodular`,
  `PaperLib.Matrix.isTotallyUnimodular_of_isConsecutiveOnes_cols`,
  `PaperLib.Matrix.isTotallyUnimodular_of_equiv_isConsecutiveOnes`,
  `PaperLib.Matrix.isTotallyUnimodular_of_mem_ordConnected`: Fulkerson–Gross total unimodularity
  for row-, column-, and permutation-reordered consecutive-ones matrices over any commutative ring.
- `PaperLib.Matrix.convex_setCoveringPolytope`,
  `PaperLib.Matrix.IsTotallyUnimodular.extremePoints_setCoveringPolytope_subset_intPoints`,
  `PaperLib.Matrix.IsTotallyUnimodular.integerHull_setCoveringPolytope_eq`,
  `PaperLib.Matrix.IsConsecutiveOnesMatrix.extremePoints_setCoveringPolytope_subset_intPoints`,
  `PaperLib.Matrix.IsConsecutiveOnesMatrix.integerHull_setCoveringPolytope_eq`: convexity,
  extreme-point integrality, and integer-hull exactness for set-covering polytopes.
- `PaperLib.Optimization.integerHull_consecutiveOnesWitnessCover_eq`,
  `PaperLib.Optimization.not_exists_linearOrder_isConsecutiveOnes_oddCycleSumMatrix`,
  `PaperLib.Optimization.half_mem_extremePoints_circularOnesCoverPolytope`,
  `PaperLib.Optimization.integerHull_circularOnesCoverPolytope_ne`,
  `PaperLib.Optimization.exists_nontrivial_consecutiveOnes_separation`: positive consecutive-ones
  and circular-ones sharpness witnesses.

## References

- D. R. Fulkerson and O. A. Gross, *Incidence matrices and interval graphs*, Pacific Journal of
  Mathematics **15** (1965), no. 3, 835–855.
- I. Heller and C. B. Tompkins, *An extension of a theorem of Dantzig's*, in *Linear Inequalities
  and Related Systems*, Annals of Mathematics Studies **38**, Princeton University Press,
  Princeton, NJ, 1956, pp. 247–254.
- A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*, in *Linear
  Inequalities and Related Systems*, Annals of Mathematics Studies **38**, Princeton University
  Press, Princeton, NJ, 1956, pp. 223–246.
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley-Interscience Series in Discrete
  Mathematics, John Wiley & Sons, Chichester, 1986, Section 19.3, ISBN 0-471-90854-1.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics **271**, Springer, Cham, 2014, Chapter 4, ISBN 978-3-319-11007-3.

## Tags

consecutive-ones matrix, total unimodularity, Fulkerson-Gross, set covering, integer hull
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Consecutive-ones rows and matrices -/

section ConsecutiveRows

/-- A vector `r : n → R` indexed by a preorder `n` is a *consecutive-ones row* if there exists an
order-connected subset `S : Set n` such that `r j = 1` on `S` and `r j = 0` outside `S`. -/
@[expose] def IsConsecutiveOnesRow {n R : Type*} [Preorder n] [Zero R] [One R] (r : n → R) :
    Prop :=
  ∃ S : Set n, S.OrdConnected ∧ (∀ j ∈ S, r j = 1) ∧ (∀ j ∉ S, r j = 0)

/-- Definitional unfolding of `PaperLib.Matrix.IsConsecutiveOnesRow`. -/
lemma isConsecutiveOnesRow_def {n R : Type*} [Preorder n] [Zero R] [One R] (r : n → R) :
    IsConsecutiveOnesRow r =
      (∃ S : Set n, S.OrdConnected ∧ (∀ j ∈ S, r j = 1) ∧ (∀ j ∉ S, r j = 0)) :=
  rfl

/-- Logical characterization of `PaperLib.Matrix.IsConsecutiveOnesRow`. -/
lemma isConsecutiveOnesRow_iff {n R : Type*} [Preorder n] [Zero R] [One R] {r : n → R} :
    IsConsecutiveOnesRow r ↔
      ∃ S : Set n, S.OrdConnected ∧ (∀ j ∈ S, r j = 1) ∧ (∀ j ∉ S, r j = 0) :=
  Iff.rfl

/-- Equivalence between `IsConsecutiveOnesRow r` and `{0, 1}`-valuedness with order-connected
`1`-support. -/
theorem isConsecutiveOnesRow_iff_zero_or_one_and_ordConnected {n R : Type*} [Preorder n]
    [Zero R] [One R] (r : n → R) :
    IsConsecutiveOnesRow r ↔ (∀ j, r j = 0 ∨ r j = 1) ∧ {j : n | r j = 1}.OrdConnected := by
  classical
  constructor
  · rintro ⟨S, hS, h1, h0⟩
    refine ⟨fun j ↦ if hj : j ∈ S then Or.inr (h1 j hj) else Or.inl (h0 j hj), ?_⟩
    by_cases h01 : (0 : R) = 1
    · have huniv : {j : n | r j = 1} = Set.univ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases hj : j ∈ S
        · exact h1 j hj
        · exact (h0 j hj).trans h01
      rw [huniv]
      exact Set.ordConnected_univ
    · have heq : {j : n | r j = 1} = S := by
        ext j
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun hj ↦ ?_, h1 j⟩
        by_contra hnot
        exact h01 ((h0 j hnot).symm.trans hj)
      rwa [heq]
  · rintro ⟨h01, hord⟩
    refine ⟨{j : n | r j = 1}, hord, fun j hj ↦ hj, fun j hj ↦ ?_⟩
    rcases h01 j with hzero | hone
    · exact hzero
    · exact False.elim (hj hone)

/-- Every entry of a consecutive-ones row is either `0` or `1`. -/
theorem IsConsecutiveOnesRow.zero_or_one {n R : Type*} [Preorder n] [Zero R] [One R]
    {r : n → R} (hr : IsConsecutiveOnesRow r) (j : n) : r j = 0 ∨ r j = 1 :=
  (isConsecutiveOnesRow_iff_zero_or_one_and_ordConnected r).mp hr |>.1 j

/-- The `1`-support of a consecutive-ones row is order-connected. -/
theorem IsConsecutiveOnesRow.ordConnected {n R : Type*} [Preorder n] [Zero R] [One R]
    {r : n → R} (hr : IsConsecutiveOnesRow r) : {j : n | r j = 1}.OrdConnected :=
  (isConsecutiveOnesRow_iff_zero_or_one_and_ordConnected r).mp hr |>.2

/-- Order-convexity of `1`-entries in a consecutive-ones row: if `r i = 1`, `r k = 1`, and
`i ≤ j ≤ k`, then `r j = 1`. -/
theorem IsConsecutiveOnesRow.eq_one_of_le_of_le {n R : Type*} [Preorder n] [Zero R] [One R]
    {r : n → R} (hr : IsConsecutiveOnesRow r) {i j k : n} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : r i = 1) (hk : r k = 1) : r j = 1 :=
  hr.ordConnected.out' hi hk ⟨hij, hjk⟩

/-- The zero row is a consecutive-ones row. -/
@[simp]
theorem isConsecutiveOnesRow_zero {n R : Type*} [Preorder n] [Zero R] [One R] :
    IsConsecutiveOnesRow (0 : n → R) :=
  ⟨∅, Set.ordConnected_empty, fun _ hx ↦ False.elim hx, fun _ _ ↦ rfl⟩

/-- The all-ones row is a consecutive-ones row. -/
@[simp]
theorem isConsecutiveOnesRow_const_one {n R : Type*} [Preorder n] [Zero R] [One R] :
    IsConsecutiveOnesRow (fun _ : n ↦ (1 : R)) :=
  ⟨Set.univ, Set.ordConnected_univ, fun _ _ ↦ rfl, fun _ hx ↦ False.elim (hx trivial)⟩

/-- Every positive standard basis vector `Pi.single j₀ 1` is a consecutive-ones row over any
partial order. -/
@[simp]
theorem isConsecutiveOnesRow_single_one {n R : Type*} [PartialOrder n] [DecidableEq n]
    [Zero R] [One R] (j₀ : n) :
    IsConsecutiveOnesRow (Pi.single j₀ (1 : R)) :=
  ⟨{j₀}, Set.ordConnected_singleton,
    fun j hj ↦ by rw [Set.mem_singleton_iff.mp hj, Pi.single_eq_same],
    fun j hj ↦ by simp [Set.mem_singleton_iff.not.mp hj]⟩

/-- Pulling back a consecutive-ones row along any monotone map preserves `IsConsecutiveOnesRow`. -/
theorem IsConsecutiveOnesRow.comp_mono {m n R : Type*} [Preorder m] [Preorder n] [Zero R] [One R]
    {r : n → R} (hr : IsConsecutiveOnesRow r) {g : m → n} (hg : Monotone g) :
    IsConsecutiveOnesRow (r ∘ g) := by
  rcases hr with ⟨S, hS, h1, h0⟩
  exact ⟨g ⁻¹' S, hS.preimage_mono hg, fun j hj ↦ h1 (g j) hj, fun j hj ↦ h0 (g j) hj⟩

/-- On `Fin k`, a row is consecutive-ones if and only if its `1`-entries form an interval
`a ≤ j.val < b` for some `a ≤ b ≤ k`. -/
theorem isConsecutiveOnesRow_fin_iff_exists_lt {k : ℕ} {R : Type*} [Zero R] [One R]
    (r : Fin k → R) :
    IsConsecutiveOnesRow r ↔
      ∃ a b : ℕ, a ≤ b ∧ b ≤ k ∧
        (∀ j : Fin k, a ≤ j.val → j.val < b → r j = 1) ∧
        (∀ j : Fin k, ¬ (a ≤ j.val ∧ j.val < b) → r j = 0) := by
  classical
  constructor
  · rintro ⟨S, hS, h1, h0⟩
    let F : Finset (Fin k) := S.toFinset
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨0, 0, le_rfl, Nat.zero_le k, fun _ _ hlt ↦ by omega, fun j _ ↦ ?_⟩
      apply h0
      intro hjS
      have hjF : j ∈ F := Set.mem_toFinset.mpr hjS
      rw [hF] at hjF
      exact Finset.notMem_empty j hjF
    · refine ⟨(F.min' hF).val, (F.max' hF).val + 1,
        Nat.le_trans (F.min'_le _ (F.max'_mem hF)) (Nat.le_succ _), (F.max' hF).isLt,
        fun j haj hjb ↦ h1 j ?_, fun j hjnot ↦ h0 j ?_⟩
      · have hmin : F.min' hF ∈ S := Set.mem_toFinset.mp (F.min'_mem hF)
        have hmax : F.max' hF ∈ S := Set.mem_toFinset.mp (F.max'_mem hF)
        exact hS.out' hmin hmax ⟨haj, Nat.lt_succ_iff.mp hjb⟩
      · intro hjS
        have hjF : j ∈ F := Set.mem_toFinset.mpr hjS
        exact hjnot ⟨F.min'_le j hjF, Nat.lt_succ_of_le (F.le_max' j hjF)⟩
  · rintro ⟨a, b, -, -, h1, h0⟩
    refine ⟨{j : Fin k | a ≤ j.val ∧ j.val < b}, ?_, ?_, ?_⟩
    · refine ⟨fun x hx y hy z hz ↦ ?_⟩
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      exact ⟨le_trans hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
    · intro j hj
      exact h1 j hj.1 hj.2
    · intro j hj
      exact h0 j hj

/-- Bridges `Finset.IsConsecutiveInterval` and `PaperLib.Matrix.IsConsecutiveOnesRow` on `Fin k`:
a `{0, 1}`-valued vector whose `1`-positions belong to `I : Finset ℕ` is a consecutive-ones row
whenever `I` is empty or a `Finset.IsConsecutiveInterval`. -/
theorem isConsecutiveOnesRow_fin_of_isConsecutiveInterval {k : ℕ} {R : Type*} [Zero R] [One R]
    {I : Finset ℕ} (hI : I = ∅ ∨ I.IsConsecutiveInterval) {r : Fin k → R}
    (h1 : ∀ j : Fin k, j.val ∈ I → r j = 1) (h0 : ∀ j : Fin k, j.val ∉ I → r j = 0) :
    IsConsecutiveOnesRow r := by
  refine ⟨{j : Fin k | j.val ∈ I}, ⟨fun x hx y hy z hz ↦ ?_⟩, h1, h0⟩
  rcases hI with rfl | hcon
  · exact False.elim (Finset.notMem_empty x.val hx)
  · exact hcon.mem_of_le_of_le hx hy hz.1 hz.2

/-- A matrix `A : Matrix m n R` has row-wise consecutive ones if every row `A i` satisfies
`IsConsecutiveOnesRow`. -/
@[expose] def IsConsecutiveOnesMatrix {m n R : Type*} [Preorder n] [Zero R] [One R]
    (A : Matrix m n R) : Prop :=
  ∀ i : m, IsConsecutiveOnesRow (A i)

/-- Definitional unfolding of `PaperLib.Matrix.IsConsecutiveOnesMatrix`. -/
lemma isConsecutiveOnesMatrix_def {m n R : Type*} [Preorder n] [Zero R] [One R]
    (A : Matrix m n R) :
    IsConsecutiveOnesMatrix A = (∀ i : m, IsConsecutiveOnesRow (A i)) :=
  rfl

/-- Logical characterization of `PaperLib.Matrix.IsConsecutiveOnesMatrix`. -/
lemma isConsecutiveOnesMatrix_iff {m n R : Type*} [Preorder n] [Zero R] [One R]
    {A : Matrix m n R} :
    IsConsecutiveOnesMatrix A ↔ ∀ i : m, IsConsecutiveOnesRow (A i) :=
  Iff.rfl

/-- Every row of a consecutive-ones matrix is a consecutive-ones row. -/
theorem IsConsecutiveOnesMatrix.row {m n R : Type*} [Preorder n] [Zero R] [One R]
    {A : Matrix m n R} (hA : IsConsecutiveOnesMatrix A) (i : m) :
    IsConsecutiveOnesRow (A i) :=
  hA i

/-- The zero matrix is a consecutive-ones matrix. -/
@[simp]
theorem isConsecutiveOnesMatrix_zero {m n R : Type*} [Preorder n] [Zero R] [One R] :
    IsConsecutiveOnesMatrix (0 : Matrix m n R) :=
  fun _ ↦ isConsecutiveOnesRow_zero

/-- Extracting arbitrary rows `f : m' → m` and monotone columns `g : n' → n` preserves
`IsConsecutiveOnesMatrix`. -/
theorem IsConsecutiveOnesMatrix.submatrix_mono {m m' n n' R : Type*} [Preorder n] [Preorder n']
    [Zero R] [One R] {A : Matrix m n R} (hA : IsConsecutiveOnesMatrix A)
    (f : m' → m) {g : n' → n} (hg : Monotone g) :
    IsConsecutiveOnesMatrix (A.submatrix f g) :=
  fun i ↦ (hA (f i)).comp_mono hg

end ConsecutiveRows

/-! ### Fulkerson–Gross total unimodularity -/

section FulkersonGross

/-- Upper-bidiagonal unit-determinant matrix `U` satisfying `(B * U) i j = B i j - B i (j - 1)`. -/
private def upperBidiagDiff (s : ℕ) : Matrix (Fin s) (Fin s) ℤ :=
  of fun i j ↦ if i = j then 1 else if i.val + 1 = j.val then -1 else 0

private lemma isUpperTriangular_upperBidiagDiff (s : ℕ) :
    (upperBidiagDiff s).IsUpperTriangular := by
  intro i j hij
  have hij_ne : i ≠ j := ne_of_gt hij
  have hsucc : i.val + 1 ≠ j.val := by
    have hlt : j.val < i.val := hij
    omega
  simp [upperBidiagDiff, hij_ne, hsucc]

private lemma det_upperBidiagDiff (s : ℕ) : (upperBidiagDiff s).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_upperBidiagDiff s)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [upperBidiagDiff]

private lemma mul_upperBidiagDiff_apply {s : ℕ} (B : Matrix (Fin s) (Fin s) ℤ) (i j : Fin s) :
    (B * upperBidiagDiff s) i j =
      if h : 0 < j.val then B i j - B i ⟨j.val - 1, by omega⟩ else B i j := by
  rw [_root_.Matrix.mul_apply]
  have hcol (l : Fin s) :
      (upperBidiagDiff s) l j =
        (if l = j then (1 : ℤ) else 0) + (if l.val + 1 = j.val then -1 else 0) := by
    simp only [upperBidiagDiff, of_apply]
    split_ifs with h1 h2
    · exfalso; subst h1; omega
    all_goals simp
  simp_rw [hcol, mul_add, Finset.sum_add_distrib]
  have hs1 : ∑ l : Fin s, B i l * (if l = j then (1 : ℤ) else 0) = B i j := by
    simp
  rw [hs1]
  split_ifs with hj0
  · let prev : Fin s := ⟨j.val - 1, by omega⟩
    have hs2 :
        ∑ l : Fin s, B i l * (if l.val + 1 = j.val then (-1 : ℤ) else 0) = - B i prev := by
      rw [Finset.sum_eq_single prev]
      · have hsucc : prev.val + 1 = j.val := by dsimp [prev]; omega
        simp [hsucc]
      · intro l _ hl_ne
        have hl_succ : l.val + 1 ≠ j.val := by
          intro h
          apply hl_ne
          ext
          dsimp [prev]
          omega
        simp [hl_succ]
      · intro hp
        exact False.elim (hp (Finset.mem_univ prev))
    rw [hs2]
    ring
  · have hs2 : ∑ l : Fin s, B i l * (if l.val + 1 = j.val then (-1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hl_succ : l.val + 1 ≠ j.val := by omega
      simp [hl_succ]
    rw [hs2, add_zero]

private lemma optionSingle_dite_lt_apply {s : ℕ} (k : ℕ) (j : Fin s) :
    optionSingle (if h : k < s then some ⟨k, h⟩ else none) (1 : ℤ) j =
      if j.val = k then 1 else 0 := by
  by_cases hk : k < s
  · by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
      simp [hk, hj_eq]
    · have hj_ne : j ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Fin.val h)
      simp [hk, hjk, hj_ne]
  · have hj_ne : j.val ≠ k := by omega
    simp [hk, hj_ne]

private lemma isDifferenceOrUnitRow_mul_upperBidiagDiff_row {s : ℕ}
    (B : Matrix (Fin s) (Fin s) ℤ) (hB : ∀ i, IsConsecutiveOnesRow (B i)) (i : Fin s) :
    IsDifferenceOrUnitRow ((B * upperBidiagDiff s) i) := by
  obtain ⟨a, b, hab, _, h1, h0⟩ := (isConsecutiveOnesRow_fin_iff_exists_lt (B i)).mp (hB i)
  have hval (j : Fin s) : B i j = if a ≤ j.val ∧ j.val < b then 1 else 0 := by
    split_ifs with h
    · exact h1 j h.1 h.2
    · exact h0 j h
  rcases eq_or_lt_of_le hab with rfl | halt
  · have hzero (k : ℕ) : ¬ (a ≤ k ∧ k < a) := fun ⟨hk1, hk2⟩ ↦ Nat.not_lt_of_ge hk1 hk2
    refine ⟨none, none, funext fun j ↦ ?_⟩
    rw [mul_upperBidiagDiff_apply]
    split_ifs <;> simp [hval, hzero]
  · let pos : Option (Fin s) := if h : a < s then some ⟨a, h⟩ else none
    let neg : Option (Fin s) := if h : b < s then some ⟨b, h⟩ else none
    refine ⟨pos, neg, funext fun j ↦ ?_⟩
    rw [mul_upperBidiagDiff_apply]
    have hpos_eval : optionSingle pos (1 : ℤ) j = if j.val = a then 1 else 0 :=
      optionSingle_dite_lt_apply a j
    have hneg_eval : optionSingle neg (1 : ℤ) j = if j.val = b then 1 else 0 :=
      optionSingle_dite_lt_apply b j
    simp only [Pi.sub_apply, hpos_eval, hneg_eval]
    split_ifs with hj0 <;> simp only [hval] <;> split_ifs <;> omega

/-- Every square integer matrix over `Fin s` whose rows satisfy `IsConsecutiveOnesRow` has
determinant in `{-1, 0, 1}`. -/
private lemma det_fin_mem_range_sign_of_isConsecutiveOnesRow {s : ℕ}
    (B : Matrix (Fin s) (Fin s) ℤ) (hB : ∀ i, IsConsecutiveOnesRow (B i)) :
    B.det ∈ Set.range SignType.cast := by
  have hBU_tu : (B * upperBidiagDiff s).IsTotallyUnimodular :=
    isTotallyUnimodular_of_differenceOrUnitRows (isDifferenceOrUnitRow_mul_upperBidiagDiff_row B hB)
  obtain ⟨t, ht⟩ :=
    (isTotallyUnimodular_iff_fintype (B * upperBidiagDiff s)).mp hBU_tu (Fin s) id id
  rw [submatrix_id_id, det_mul, det_upperBidiagDiff, mul_one] at ht
  exact ⟨t, ht⟩

private lemma det_submatrix_fin_mem_range_sign_of_isConsecutiveOnesRow {m n : Type*} [LinearOrder n]
    (A : Matrix m n ℤ) (hA : ∀ i, IsConsecutiveOnesRow (A i)) {s : ℕ}
    (f : Fin s → m) {g : Fin s → n} (hg : Function.Injective g) :
    (A.submatrix f g).det ∈ Set.range SignType.cast := by
  classical
  -- Step 1: Sort the injective column sample `g` via `Finset.orderIsoOfFin`.
  let img : Finset n := Finset.univ.image g
  have hcard : img.card = s := by
    rw [Finset.card_image_of_injective Finset.univ hg, Finset.card_fin]
  let emb : Fin s ↪o n := img.orderEmbOfFin hcard
  let toImg : Fin s → img := fun j ↦ ⟨g j, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
  have htoImg_bij : Function.Bijective toImg :=
    (Fintype.bijective_iff_injective_and_card toImg).mpr
      ⟨fun _ _ h ↦ hg (congrArg Subtype.val h), by simp [hcard]⟩
  let τ : Equiv.Perm (Fin s) :=
    (Equiv.ofBijective toImg htoImg_bij).trans (img.orderIsoOfFin hcard).symm.toEquiv
  have hg_symm : ∀ k : Fin s, g (τ.symm k) = emb k := fun k ↦ by
    have hτ : toImg (τ.symm k) = img.orderIsoOfFin hcard k := by
      simp [τ, Equiv.ofBijective_apply_symm_apply]
    have hval := congrArg Subtype.val hτ
    simpa [toImg, emb, Finset.coe_orderIsoOfFin_apply] using hval
  -- Step 2: Permute columns of `A.submatrix f g` so every row is consecutive-ones over `Fin s`.
  let B : Matrix (Fin s) (Fin s) ℤ := (A.submatrix f g).submatrix id τ.symm
  have hB_rows : ∀ r : Fin s, IsConsecutiveOnesRow (B r) := fun r ↦ by
    have heq_fun : B r = A (f r) ∘ emb := funext fun c ↦ by simp [B, hg_symm]
    rw [heq_fun]
    exact (hA (f r)).comp_mono emb.monotone
  obtain ⟨t, ht⟩ := det_fin_mem_range_sign_of_isConsecutiveOnesRow B hB_rows
  -- Step 3: Recover `det (A.submatrix f g) = sign τ⁻¹ * det B ∈ {-1, 0, 1}`.
  have hdetB : B.det = (Equiv.Perm.sign τ.symm : ℤ) * (A.submatrix f g).det :=
    det_permute' τ.symm (A.submatrix f g)
  have hdet_eq : (A.submatrix f g).det = (Equiv.Perm.sign τ.symm : ℤ) * B.det := by
    rw [hdetB, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  rw [hdet_eq, ← ht]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ.symm) with hsig | hsig
  · rw [hsig, Units.val_one, one_mul]
    exact ⟨t, rfl⟩
  · rw [hsig, Units.val_neg, Units.val_one, neg_one_mul]
    exact ⟨-t, by simp⟩

/-- **Fulkerson–Gross theorem for consecutive-ones rows.** Over any commutative ring `R` and any
linearly ordered column index type `n`, any matrix `A : Matrix m n R` every row of which is a
consecutive-ones row is totally unimodular. -/
theorem IsConsecutiveOnesRow.isTotallyUnimodular {m n R : Type*} [LinearOrder n] [CommRing R]
    {A : Matrix m n R} (hA : ∀ i, IsConsecutiveOnesRow (A i)) :
    A.IsTotallyUnimodular := by
  classical
  -- Step 1: Lift the `{0, 1}`-valued rows of `A` to an integer consecutive-ones matrix `A_ℤ`.
  choose S hS_ord hS1 hS0 using hA
  let A_ℤ : Matrix m n ℤ := of fun i j ↦ if j ∈ S i then 1 else 0
  have hA_ℤ_rows : ∀ i, IsConsecutiveOnesRow (A_ℤ i) := fun i ↦
    ⟨S i, hS_ord i, fun j hj ↦ by simp [A_ℤ, hj], fun j hj ↦ by simp [A_ℤ, hj]⟩
  -- Step 2: Establish total unimodularity of `A_ℤ` via sorted `Fin s` column minors.
  have hA_ℤ_tu : A_ℤ.IsTotallyUnimodular := fun _ f _ _ hg ↦
    det_submatrix_fin_mem_range_sign_of_isConsecutiveOnesRow A_ℤ hA_ℤ_rows f hg
  -- Step 3: Transfer total unimodularity along `Int.castRingHom R`.
  have hmap : A_ℤ.map (Int.castRingHom R) = A := by
    ext i j
    by_cases hj : j ∈ S i
    · simp [A_ℤ, hj, hS1 i j hj]
    · simp [A_ℤ, hj, hS0 i j hj]
  rw [← hmap]
  exact hA_ℤ_tu.map (Int.castRingHom R)

/-- Every row-consecutive-ones matrix over a linearly ordered column index type is totally
unimodular over any commutative ring. -/
theorem IsConsecutiveOnesMatrix.isTotallyUnimodular {m n R : Type*} [LinearOrder n] [CommRing R]
    {A : Matrix m n R} (hA : IsConsecutiveOnesMatrix A) :
    A.IsTotallyUnimodular :=
  IsConsecutiveOnesRow.isTotallyUnimodular hA

/-- **Fulkerson–Gross theorem for consecutive-ones columns.** Over any commutative ring `R` and any
linearly ordered row index type `m`, any matrix `A : Matrix m n R` every column of which is a
consecutive-ones row is totally unimodular. -/
theorem isTotallyUnimodular_of_isConsecutiveOnes_cols {m n R : Type*} [LinearOrder m] [CommRing R]
    {A : Matrix m n R} (hA : ∀ j, IsConsecutiveOnesRow (fun i ↦ A i j)) :
    A.IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff]
  exact IsConsecutiveOnesRow.isTotallyUnimodular hA

/-- **Permutation-invariant Fulkerson–Gross theorem.** If there exists a bijection `e : n ≃ k` to
a linearly ordered type `k` under which every row of `A` reindexed by `e.symm` is a
consecutive-ones row, then `A` is totally unimodular. -/
theorem isTotallyUnimodular_of_equiv_isConsecutiveOnes {m n k R : Type*} [LinearOrder k]
    [CommRing R] {A : Matrix m n R} (e : n ≃ k)
    (hA : ∀ i, IsConsecutiveOnesRow (A i ∘ e.symm)) :
    A.IsTotallyUnimodular := by
  let B : Matrix m k R := A.submatrix id e.symm
  have hB : B.IsTotallyUnimodular := IsConsecutiveOnesRow.isTotallyUnimodular hA
  have hsub : A = B.submatrix id e := by
    ext i j
    simp [B]
  rw [hsub]
  exact hB.submatrix id e

/-- **Set-family consecutive-ones total unimodularity.** Any `{0, 1}`-incidence matrix
`of fun i j ↦ if j ∈ S i then 1 else 0` whose support sets `S i` become `OrdConnected` along an
equivalence `e : n ≃ k` to a linear order `k` is totally unimodular over any commutative ring
`R`. -/
theorem isTotallyUnimodular_of_mem_ordConnected {m n k R : Type*} [LinearOrder k] [CommRing R]
    (e : n ≃ k) (S : m → Set n) [∀ i, DecidablePred (· ∈ S i)]
    (hS : ∀ i, (e '' S i).OrdConnected) :
    (of fun i j ↦ if j ∈ S i then (1 : R) else 0).IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_equiv_isConsecutiveOnes e fun i ↦
    ⟨e '' S i, hS i, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hmem : e.symm x ∈ S i := by
      rcases hx with ⟨j, hj, rfl⟩
      simpa using hj
    change (if e.symm x ∈ S i then (1 : R) else 0) = 1
    simp [hmem]
  · have hnot : e.symm x ∉ S i := fun hj ↦ hx ⟨e.symm x, hj, e.apply_symm_apply x⟩
    change (if e.symm x ∈ S i then (1 : R) else 0) = 0
    simp [hnot]

end FulkersonGross

/-! ### Set-covering polyhedra and Hoffman–Kruskal integrality -/

section SetCoveringPolyhedra

/-- Box-constrained set-covering polyhedron
`{x : n → ℝ | (∀ j, ℓ j ≤ x j ≤ u j) ∧ ∀ i, b i ≤ (B *ᵥ x) i}`. -/
@[expose] def setCoveringPolytope {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) : Set (n → ℝ) :=
  {x | (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, b i ≤ (B *ᵥ x) i}

/-- Definitional unfolding of `PaperLib.Matrix.setCoveringPolytope`. -/
lemma setCoveringPolytope_def {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) :
    setCoveringPolytope B b ℓ u =
      {x | (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, b i ≤ (B *ᵥ x) i} :=
  rfl

/-- Membership characterization for `PaperLib.Matrix.setCoveringPolytope`. -/
lemma mem_setCoveringPolytope_iff {m n : Type*} [Fintype n] {B : Matrix m n ℝ} {b : m → ℝ}
    {ℓ u x : n → ℝ} :
    x ∈ setCoveringPolytope B b ℓ u ↔
      (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, b i ≤ (B *ᵥ x) i :=
  Iff.rfl

/-- Lower box bound for points in `PaperLib.Matrix.setCoveringPolytope`. -/
lemma lower_le_of_mem_setCoveringPolytope {m n : Type*} [Fintype n] {B : Matrix m n ℝ} {b : m → ℝ}
    {ℓ u x : n → ℝ} (hx : x ∈ setCoveringPolytope B b ℓ u) (j : n) : ℓ j ≤ x j :=
  (hx.1 j).1

/-- Upper box bound for points in `PaperLib.Matrix.setCoveringPolytope`. -/
lemma le_upper_of_mem_setCoveringPolytope {m n : Type*} [Fintype n] {B : Matrix m n ℝ} {b : m → ℝ}
    {ℓ u x : n → ℝ} (hx : x ∈ setCoveringPolytope B b ℓ u) (j : n) : x j ≤ u j :=
  (hx.1 j).2

/-- Covering inequality for points in `PaperLib.Matrix.setCoveringPolytope`. -/
lemma le_mulVec_of_mem_setCoveringPolytope {m n : Type*} [Fintype n] {B : Matrix m n ℝ} {b : m → ℝ}
    {ℓ u x : n → ℝ} (hx : x ∈ setCoveringPolytope B b ℓ u) (i : m) : b i ≤ (B *ᵥ x) i :=
  hx.2 i

/-- Relaxing covering requirements `b' ≤ b` or widening box bounds `ℓ ≤ ℓ'` and `u' ≤ u` enlarges
`PaperLib.Matrix.setCoveringPolytope`. -/
@[gcongr]
theorem setCoveringPolytope_mono {m n : Type*} [Fintype n] {B : Matrix m n ℝ}
    {b b' : m → ℝ} {ℓ ℓ' u u' : n → ℝ}
    (hb : b' ≤ b) (hℓ : ℓ ≤ ℓ') (hu : u' ≤ u) :
    setCoveringPolytope B b ℓ' u' ⊆ setCoveringPolytope B b' ℓ u := fun _ hx ↦
  ⟨fun j ↦ ⟨le_trans (hℓ j) (hx.1 j).1, le_trans (hx.1 j).2 (hu j)⟩,
    fun i ↦ le_trans (hb i) (hx.2 i)⟩

/-- Every `PaperLib.Matrix.setCoveringPolytope` is convex in `n → ℝ`. -/
theorem convex_setCoveringPolytope {m n : Type*} [Fintype n] (B : Matrix m n ℝ) (b : m → ℝ)
    (ℓ u : n → ℝ) :
    Convex ℝ (setCoveringPolytope B b ℓ u) := by
  rintro x ⟨hbox_x, hcov_x⟩ y ⟨hbox_y, hcov_y⟩ α β hα hβ hαβ
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · calc
      ℓ j = (α + β) * ℓ j := by rw [hαβ, one_mul]
      _ = α * ℓ j + β * ℓ j := add_mul α β (ℓ j)
      _ ≤ α * x j + β * y j :=
        add_le_add (mul_le_mul_of_nonneg_left (hbox_x j).1 hα)
          (mul_le_mul_of_nonneg_left (hbox_y j).1 hβ)
  · calc
      α * x j + β * y j ≤ α * u j + β * u j :=
        add_le_add (mul_le_mul_of_nonneg_left (hbox_x j).2 hα)
          (mul_le_mul_of_nonneg_left (hbox_y j).2 hβ)
      _ = (α + β) * u j := (add_mul α β (u j)).symm
      _ = u j := by rw [hαβ, one_mul]
  · calc
      b i = (α + β) * b i := by rw [hαβ, one_mul]
      _ = α * b i + β * b i := add_mul α β (b i)
      _ ≤ α * (B *ᵥ x) i + β * (B *ᵥ y) i :=
        add_le_add (mul_le_mul_of_nonneg_left (hcov_x i) hα)
          (mul_le_mul_of_nonneg_left (hcov_y i) hβ)
      _ = (B *ᵥ (α • x + β • y)) i := by
        simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma setCoveringPolytope_eq_box_inter {m n : Type*} [Fintype n] (B : Matrix m n ℤ)
    (b : m → ℤ) (ℓ u : n → ℤ) :
    setCoveringPolytope (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
        (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) =
      {x : n → ℝ | (fun j ↦ (ℓ j : ℝ)) ≤ x ∧ x ≤ (fun j ↦ (u j : ℝ)) ∧
        (fun i ↦ ((-(∑ j : n, max (B i j * ℓ j) (B i j * u j)) : ℤ) : ℝ)) ≤
          ((-B).map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
        ((-B).map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ ((-b i : ℤ) : ℝ))} := by
  have hneg_mulVec (x : n → ℝ) :
      ((-B).map (Int.cast : ℤ → ℝ)) *ᵥ x = -((B.map (Int.cast : ℤ → ℝ)) *ᵥ x) := by
    ext i
    simp [mulVec, dotProduct]
  ext x
  simp only [mem_setCoveringPolytope_iff, Set.mem_ofPred_eq, Pi.le_def, hneg_mulVec,
    Pi.neg_apply, Int.cast_neg, neg_le_neg_iff]
  constructor
  · rintro ⟨hbox, hcov⟩
    refine ⟨fun j ↦ (hbox j).1, fun j ↦ (hbox j).2, fun i ↦ ?_, hcov⟩
    have hrow : ((B.map (Int.cast : ℤ → ℝ)) *ᵥ x) i =
        ∑ j : n, ((B i j : ℝ) * x j) := rfl
    rw [hrow, Int.cast_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : ((B i j : ℤ) : ℝ) * x j ≤
        max (((B i j : ℤ) : ℝ) * (ℓ j : ℝ)) (((B i j : ℤ) : ℝ) * (u j : ℝ)) := by
      by_cases hsign : 0 ≤ B i j
      · refine le_trans ?_ (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left (hbox j).2 (by exact_mod_cast hsign)
      · refine le_trans ?_ (le_max_left _ _)
        exact mul_le_mul_of_nonpos_left (hbox j).1 (by exact_mod_cast (not_le.mp hsign).le)
    simpa [Int.cast_max] using hle
  · rintro ⟨hℓ, hu, -, hcov⟩
    exact ⟨fun j ↦ ⟨hℓ j, hu j⟩, hcov⟩

/-- **Extreme-point integrality for totally unimodular set-covering polytopes.** If
`B : Matrix m n ℤ` is totally unimodular over finite `m` and `n`, then for all integer bounds
`b : m → ℤ` and `ℓ u : n → ℤ`, every extreme point of `setCoveringPolytope B b ℓ u` belongs to
`intPoints n`. -/
theorem IsTotallyUnimodular.extremePoints_setCoveringPolytope_subset_intPoints
    {m n : Type*} [Finite m] [Fintype n] {B : Matrix m n ℤ}
    (hB : B.IsTotallyUnimodular) (b : m → ℤ) (ℓ u : n → ℤ) :
    Set.extremePoints ℝ
      (setCoveringPolytope (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
        (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) ⊆ intPoints n := by
  rw [setCoveringPolytope_eq_box_inter]
  exact hB.neg.extremePoints_box_inter_subset_intPoints ℓ u _ _

/-- **Integer-hull exactness for totally unimodular set-covering polytopes.** If `B : Matrix m n ℤ`
is totally unimodular over finite `m` and `n`, then `integerHull (setCoveringPolytope B b ℓ u)`
coincides with `setCoveringPolytope B b ℓ u`. -/
theorem IsTotallyUnimodular.integerHull_setCoveringPolytope_eq
    {m n : Type*} [Finite m] [Fintype n] {B : Matrix m n ℤ}
    (hB : B.IsTotallyUnimodular) (b : m → ℤ) (ℓ u : n → ℤ) :
    integerHull
      (setCoveringPolytope (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
        (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) =
    setCoveringPolytope (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) := by
  rw [setCoveringPolytope_eq_box_inter]
  exact hB.neg.integerHull_box_inter_eq ℓ u _ _

/-- **Extreme-point integrality for consecutive-ones set-covering polytopes.** -/
theorem IsConsecutiveOnesMatrix.extremePoints_setCoveringPolytope_subset_intPoints
    {m n : Type*} [Finite m] [Fintype n] [LinearOrder n] {B : Matrix m n ℤ}
    (hB : IsConsecutiveOnesMatrix B) (b : m → ℤ) (ℓ u : n → ℤ) :
    Set.extremePoints ℝ
      (setCoveringPolytope (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
        (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) ⊆ intPoints n :=
  IsTotallyUnimodular.extremePoints_setCoveringPolytope_subset_intPoints
    hB.isTotallyUnimodular b ℓ u

/-- **Integer-hull exactness for consecutive-ones set-covering polytopes.** -/
theorem IsConsecutiveOnesMatrix.integerHull_setCoveringPolytope_eq
    {m n : Type*} [Finite m] [Fintype n] [LinearOrder n] {B : Matrix m n ℤ}
    (hB : IsConsecutiveOnesMatrix B) (b : m → ℤ) (ℓ u : n → ℤ) :
    integerHull
      (setCoveringPolytope (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
        (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) =
    setCoveringPolytope (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) :=
  IsTotallyUnimodular.integerHull_setCoveringPolytope_eq hB.isTotallyUnimodular b ℓ u

end SetCoveringPolyhedra

end PaperLib.Matrix

/-! ### Positive consecutive-ones witness and circular-ones sharpness on `Fin 3 → ℝ` -/

namespace PaperLib.Optimization

section Witnesses

/-- Positive `2 × 3` consecutive-ones witness matrix with rows `(1, 1, 0)` and `(0, 1, 1)`. -/
@[expose] def consecutiveOnesWitnessMatrix : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    match i, j with
    | 0, 0 | 0, 1 | 1, 1 | 1, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `PaperLib.Optimization.consecutiveOnesWitnessMatrix`. -/
lemma consecutiveOnesWitnessMatrix_def :
    consecutiveOnesWitnessMatrix = Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      match i, j with
      | 0, 0 | 0, 1 | 1, 1 | 1, 2 => 1
      | _, _ => 0 :=
  rfl

/-- `consecutiveOnesWitnessMatrix` is a row-wise consecutive-ones matrix on `Fin 3`. -/
private theorem isConsecutiveOnesMatrix_witness :
    PaperLib.Matrix.IsConsecutiveOnesMatrix consecutiveOnesWitnessMatrix := by
  intro i
  fin_cases i
  · refine ⟨{j : Fin 3 | j.val < 2}, ⟨fun x _ y hy z hz ↦ ?_⟩, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hy ⊢
      exact lt_of_le_of_lt hz.2 hy
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exfalso; simp only [Set.mem_ofPred_eq] at hj; omega
    · intro j hj
      fin_cases j
      · exact False.elim (hj (by simp))
      · exact False.elim (hj (by simp))
      · rfl
  · refine ⟨{j : Fin 3 | 1 ≤ j.val}, ⟨fun x hx y _ z hz ↦ ?_⟩, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hx ⊢
      exact le_trans hx hz.1
    · intro j hj
      fin_cases j
      · exfalso; simp only [Set.mem_ofPred_eq] at hj; omega
      · rfl
      · rfl
    · intro j hj
      fin_cases j
      · rfl
      · exact False.elim (hj (by simp))
      · exact False.elim (hj (by simp))

/-- Positive witness on `Fin 3 → ℝ`: the `2 × 3` consecutive-ones set-covering polytope
`{x ∈ [0, 1]³ | x₀ + x₁ ≥ 1, x₁ + x₂ ≥ 1}` equals its integer hull. -/
theorem integerHull_consecutiveOnesWitnessCover_eq :
    let P := PaperLib.Matrix.setCoveringPolytope
      (consecutiveOnesWitnessMatrix.map (Int.cast : ℤ → ℝ))
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    integerHull P = P ∧ (fun j : Fin 3 ↦ if j = 1 then (1 : ℝ) else 0) ∈ P ∩ intPoints (Fin 3) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using isConsecutiveOnesMatrix_witness.integerHull_setCoveringPolytope_eq
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
  · refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun i ↦ ?_⟩
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, consecutiveOnesWitnessMatrix]
  · simpa using intCast_mem_intPoints (fun j : Fin 3 ↦ if j = 1 then (1 : ℤ) else 0)

/-- Negative sharpness witness: no column permutation / linear order on `Fin 3` makes the `3 × 3`
circular-ones matrix `oddCycleSumMatrix` satisfy the consecutive-ones property. -/
theorem not_exists_linearOrder_isConsecutiveOnes_oddCycleSumMatrix :
    ¬ ∃ (ord : LinearOrder (Fin 3)),
      @PaperLib.Matrix.IsConsecutiveOnesMatrix (Fin 3) (Fin 3) ℤ
        ord.toPreorder _ _ oddCycleSumMatrix := by
  rintro ⟨ord, hcon⟩
  have htu : oddCycleSumMatrix.IsTotallyUnimodular :=
    @PaperLib.Matrix.IsConsecutiveOnesMatrix.isTotallyUnimodular (Fin 3) (Fin 3) ℤ ord _
      oddCycleSumMatrix hcon
  exact not_isTotallyUnimodular_oddCycleSumMatrix htu

/-- Circular-ones set-covering polytope
`{x ∈ [0, 1]³ | x₀ + x₁ ≥ 1 ∧ x₁ + x₂ ≥ 1 ∧ x₀ + x₂ ≥ 1}`. -/
@[expose] def circularOnesCoverPolytope : Set (Fin 3 → ℝ) :=
  PaperLib.Matrix.setCoveringPolytope (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ))
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `PaperLib.Optimization.circularOnesCoverPolytope`. -/
lemma circularOnesCoverPolytope_def :
    circularOnesCoverPolytope =
      PaperLib.Matrix.setCoveringPolytope (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ))
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Explicit inequality membership characterization for `circularOnesCoverPolytope`. -/
lemma mem_circularOnesCoverPolytope_iff {x : Fin 3 → ℝ} :
    x ∈ circularOnesCoverPolytope ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ 1 ≤ x 0 + x 1 ∧ 1 ≤ x 1 + x 2 ∧ 1 ≤ x 0 + x 2 := by
  rw [circularOnesCoverPolytope_def, PaperLib.Matrix.mem_setCoveringPolytope_iff]
  refine and_congr_right fun _ ↦ ?_
  have hrow0 : ((oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x) 0 = x 0 + x 1 := by
    rw [oddCycleSumMatrix_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrow1 : ((oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x) 1 = x 1 + x 2 := by
    rw [oddCycleSumMatrix_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrow2 : ((oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ x) 2 = x 0 + x 2 := by
    rw [oddCycleSumMatrix_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨fun h ↦ ⟨hrow0 ▸ h 0, hrow1 ▸ h 1, hrow2 ▸ h 2⟩, fun ⟨h01, h12, h02⟩ i ↦ by
    fin_cases i
    · exact hrow0.symm ▸ h01
    · exact hrow1.symm ▸ h12
    · exact hrow2.symm ▸ h02⟩

/-- Sharpness witness on `Fin 3 → ℝ`: `(1/2, 1/2, 1/2)` is an extreme point of the circular-ones
covering polytope `circularOnesCoverPolytope` outside `intPoints (Fin 3)`. -/
theorem half_mem_extremePoints_circularOnesCoverPolytope :
    (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ circularOnesCoverPolytope \ intPoints (Fin 3) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mem_circularOnesCoverPolytope_iff]
    exact ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro y hy z hz hseg
    rcases mem_circularOnesCoverPolytope_iff.mp hy with ⟨-, hy01, hy12, hy02⟩
    rcases mem_circularOnesCoverPolytope_iff.mp hz with ⟨-, hz01, hz12, hz02⟩
    rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have eq_one : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → a * u + b * v = 1 → u = 1 := by
      intro u v hu hv huv
      by_contra hne
      have hlt : 1 < u := lt_of_le_of_ne hu (Ne.symm hne)
      nlinarith
    have hy01_eq : y 0 + y 1 = 1 := eq_one _ _ hy01 hz01 (by linarith)
    have hy12_eq : y 1 + y 2 = 1 := eq_one _ _ hy12 hz12 (by linarith)
    have hy02_eq : y 0 + y 2 = 1 := eq_one _ _ hy02 hz02 (by linarith)
    have hy0 : y 0 = 1 / 2 := by linarith
    have hy1 : y 1 = 1 / 2 := by linarith
    have hy2 : y 2 = 1 / 2 := by linarith
    ext i
    fin_cases i <;> [exact hy0; exact hy1; exact hy2]
  · intro hint
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint 0
    have hfloor : (⌊(1 / 2 : ℝ)⌋ : ℝ) = 1 / 2 := by
      rw [← hz, Int.floor_intCast]
    have h0 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h0] at hfloor
    norm_num at hfloor

/-- Sharpness witness on `Fin 3 → ℝ`: replacing consecutive-ones constraints with circular-ones
covering constraints destroys integer-hull exactness (`integerHull P ≠ P`). -/
theorem integerHull_circularOnesCoverPolytope_ne :
    integerHull circularOnesCoverPolytope ≠ circularOnesCoverPolytope := by
  intro heq
  let H : Set (Fin 3 → ℝ) := {x | 2 ≤ x 0 + x 1 + x 2}
  have hH_conv : Convex ℝ H := by
    rintro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hint_sub : circularOnesCoverPolytope ∩ intPoints (Fin 3) ⊆ H := by
    rintro x ⟨hxP, hxZ⟩
    rcases mem_circularOnesCoverPolytope_iff.mp hxP with ⟨-, h01, h12, h02⟩
    obtain ⟨z0, hz0⟩ := mem_intPoints_iff.mp hxZ 0
    obtain ⟨z1, hz1⟩ := mem_intPoints_iff.mp hxZ 1
    obtain ⟨z2, hz2⟩ := mem_intPoints_iff.mp hxZ 2
    rw [← hz0, ← hz1] at h01
    rw [← hz1, ← hz2] at h12
    rw [← hz0, ← hz2] at h02
    have h01' : 1 ≤ z0 + z1 := by exact_mod_cast h01
    have h12' : 1 ≤ z1 + z2 := by exact_mod_cast h12
    have h02' : 1 ≤ z0 + z2 := by exact_mod_cast h02
    have hsum : 2 ≤ z0 + z1 + z2 := by omega
    change 2 ≤ x 0 + x 1 + x 2
    rw [← hz0, ← hz1, ← hz2]
    exact_mod_cast hsum
  have hhull_sub : integerHull circularOnesCoverPolytope ⊆ H := by
    rw [integerHull_def]
    exact convexHull_min hint_sub hH_conv
  have hhalf_mem : (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈ H := by
    apply hhull_sub
    rw [heq]
    exact extremePoints_subset half_mem_extremePoints_circularOnesCoverPolytope.1
  change (2 : ℝ) ≤ 1 / 2 + 1 / 2 + 1 / 2 at hhalf_mem
  norm_num at hhalf_mem

/-- Combined separation witness contrasting consecutive-ones set-covering total unimodularity and
integer-hull exactness with circular-ones failure on `Fin 3 → ℝ`. -/
theorem exists_nontrivial_consecutiveOnes_separation :
    (∃ (m n : Type) (_ : Fintype m) (_ : Fintype n) (_ : LinearOrder n) (A : Matrix m n ℤ),
      Nontrivial (n → ℝ) ∧ PaperLib.Matrix.IsConsecutiveOnesMatrix A ∧ A.IsTotallyUnimodular ∧
        integerHull (PaperLib.Matrix.setCoveringPolytope (A.map (Int.cast : ℤ → ℝ))
          (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)) =
        PaperLib.Matrix.setCoveringPolytope (A.map (Int.cast : ℤ → ℝ))
          (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)) ∧
    (¬ ∃ (ord : LinearOrder (Fin 3)),
      @PaperLib.Matrix.IsConsecutiveOnesMatrix (Fin 3) (Fin 3) ℤ
        ord.toPreorder _ _ oddCycleSumMatrix) ∧
    (∃ x ∈ Set.extremePoints ℝ circularOnesCoverPolytope, x ∉ intPoints (Fin 3)) ∧
    integerHull circularOnesCoverPolytope ≠ circularOnesCoverPolytope :=
  ⟨⟨Fin 2, Fin 3, inferInstance, inferInstance, inferInstance, consecutiveOnesWitnessMatrix,
    inferInstance, isConsecutiveOnesMatrix_witness,
    isConsecutiveOnesMatrix_witness.isTotallyUnimodular,
    integerHull_consecutiveOnesWitnessCover_eq.1⟩,
    not_exists_linearOrder_isConsecutiveOnes_oddCycleSumMatrix,
    ⟨fun _ ↦ 1 / 2, half_mem_extremePoints_circularOnesCoverPolytope.1,
      half_mem_extremePoints_circularOnesCoverPolytope.2⟩,
    integerHull_circularOnesCoverPolytope_ne⟩

end Witnesses

end PaperLib.Optimization
