module

public import PaperLib.Combinatorics.SetFamily.ConsecutiveIntervals
public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Interval Matrices and the Heller–Tompkins–Fulkerson–Gross Total Unimodularity Theorem

This module develops row consecutive-ones matrices (`Matrix.HasRowConsecutiveOnes`), permutable
interval matrices (`Matrix.IsIntervalMatrix`), the Heller–Tompkins (1956) and Fulkerson–Gross
(1965) total unimodularity theorem via upper-bidiagonal column differencing, Hoffman–Kruskal
integer-hull exactness for interval-matrix polyhedra, and separation witnesses against the
odd-cycle edge-sum matrix:

- **Row consecutive-ones property**: `Matrix.HasRowConsecutiveOnes A` holds when every entry of
  `A : Matrix m (Fin d) R` belongs to `{0, 1}` and every row is order-convex on `1`-entries
  (`j₁ ≤ j ≤ j₂` and `A i j₁ = A i j₂ = 1` implies `A i j = 1`), proved closed under arbitrary
  row maps and monotone column submatrices (`Matrix.HasRowConsecutiveOnes.submatrix_monotone`) and
  equivalent to each row's `1`-support being empty or a `Finset.IsConsecutiveInterval`
  (`Matrix.hasRowConsecutiveOnes_iff_isConsecutiveInterval`).
- **Interval matrices**: `Matrix.IsIntervalMatrix A` holds when `A : Matrix m n R` admits a
  column bijection `σ : n ≃ Fin d` ordering each row's `1`s consecutively, closed under row
  submatrices (`Matrix.IsIntervalMatrix.submatrix_left`) and arbitrary row maps paired with column
  equivalences (`Matrix.IsIntervalMatrix.submatrix_equiv`).
- **Heller–Tompkins–Fulkerson–Gross total unimodularity**: over any commutative ring `R`, every
  `HasRowConsecutiveOnes` matrix (`Matrix.HasRowConsecutiveOnes.isTotallyUnimodular`) and every
  `IsIntervalMatrix` (`Matrix.IsIntervalMatrix.isTotallyUnimodular`) is totally unimodular. Any
  `k × k` minor with injective columns is reordered via `Finset.orderEmbOfFin` and a column
  permutation `τ : Equiv.Perm (Fin k)` (changing the determinant by `±1`) into a consecutive-ones
  square matrix `B`, whose product `B * D` with the unit upper-bidiagonal matrix `D` (`det D = 1`)
  has difference-or-unit rows (`Matrix.isTotallyUnimodular_of_differenceOrUnitRows`).
- **Integer hulls and separation witnesses**: integer-hull exactness for bounded half-space
  polyhedra and two-sided box-and-row systems of interval matrices, together with positive
  witnesses (`Matrix.prefixIntervalThree`) and negative separation from `oddCycleSumMatrix`.

## Main declarations

- `Matrix.HasRowConsecutiveOnes`, `Matrix.hasRowConsecutiveOnes_def`,
  `Matrix.hasRowConsecutiveOnes_iff`, `Matrix.HasRowConsecutiveOnes.entry_eq_zero_or_one`,
  `Matrix.HasRowConsecutiveOnes.eq_one_of_le_of_le`,
  `Matrix.HasRowConsecutiveOnes.submatrix_monotone`,
  `Matrix.hasRowConsecutiveOnes_iff_isConsecutiveInterval`: row consecutive-ones `{0, 1}`
  matrices and characterization via `Finset.IsConsecutiveInterval`.
- `Matrix.IsIntervalMatrix`, `Matrix.isIntervalMatrix_def`, `Matrix.isIntervalMatrix_iff`,
  `Matrix.HasRowConsecutiveOnes.isIntervalMatrix`, `Matrix.IsIntervalMatrix.submatrix_left`,
  `Matrix.IsIntervalMatrix.submatrix_equiv`: column-permutable interval matrices.
- `Matrix.HasRowConsecutiveOnes.isTotallyUnimodular`,
  `Matrix.IsIntervalMatrix.isTotallyUnimodular`: Heller–Tompkins–Fulkerson–Gross total
  unimodularity theorem over arbitrary commutative rings.
- `Matrix.IsIntervalMatrix.integerHull_halfspacePolyhedron_eq`,
  `Matrix.IsIntervalMatrix.integerHull_box_inter_eq`: integer-hull exactness for interval-matrix
  systems.
- `Matrix.prefixIntervalThree`, `Matrix.prefixIntervalThree_def`,
  `Matrix.prefixIntervalThree_apply`, `Matrix.hasRowConsecutiveOnes_prefixIntervalThree`,
  `Matrix.isIntervalMatrix_prefixIntervalThree`, `Matrix.isTotallyUnimodular_prefixIntervalThree`,
  `Matrix.not_isIntervalMatrix_oddCycleSumMatrix`,
  `Matrix.exists_nontrivial_intervalMatrix_separation`: concrete positive, negative, and
  separation witnesses on `Fin 3`.
-/

public section

namespace Matrix

/-! ### Row consecutive-ones matrices -/

section RowConsecutiveOnes

/-- A matrix `A : Matrix m (Fin d) R` has the **row consecutive-ones property** if every entry is
`0` or `1` and each row's `1`-entries form an order-convex subset of `Fin d`. -/
def HasRowConsecutiveOnes {m R : Type*} {d : ℕ} [Zero R] [One R]
    (A : Matrix m (Fin d) R) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    ∀ i (j₁ j₂ j : Fin d), j₁ ≤ j → j ≤ j₂ → A i j₁ = 1 → A i j₂ = 1 → A i j = 1

/-- Definitional expansion of `Matrix.HasRowConsecutiveOnes`. -/
theorem hasRowConsecutiveOnes_def {m R : Type*} {d : ℕ} [Zero R] [One R]
    (A : Matrix m (Fin d) R) :
    A.HasRowConsecutiveOnes =
      ((∀ i j, A i j = 0 ∨ A i j = 1) ∧
        ∀ i (j₁ j₂ j : Fin d), j₁ ≤ j → j ≤ j₂ → A i j₁ = 1 → A i j₂ = 1 → A i j = 1) := by
  rfl

/-- Logical characterization of `Matrix.HasRowConsecutiveOnes`. -/
@[simp, grind =]
theorem hasRowConsecutiveOnes_iff {m R : Type*} {d : ℕ} [Zero R] [One R]
    {A : Matrix m (Fin d) R} :
    A.HasRowConsecutiveOnes ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        ∀ i (j₁ j₂ j : Fin d), j₁ ≤ j → j ≤ j₂ → A i j₁ = 1 → A i j₂ = 1 → A i j = 1 := by
  rfl

/-- Every entry of a row consecutive-ones matrix is either `0` or `1`. -/
theorem HasRowConsecutiveOnes.entry_eq_zero_or_one {m R : Type*} {d : ℕ} [Zero R] [One R]
    {A : Matrix m (Fin d) R} (hA : A.HasRowConsecutiveOnes) (i : m) (j : Fin d) :
    A i j = 0 ∨ A i j = 1 :=
  hA.1 i j

/-- Order-convexity of `1`-entries along any row of a consecutive-ones matrix. -/
theorem HasRowConsecutiveOnes.eq_one_of_le_of_le {m R : Type*} {d : ℕ} [Zero R] [One R]
    {A : Matrix m (Fin d) R} (hA : A.HasRowConsecutiveOnes) (i : m) {j₁ j₂ j : Fin d}
    (hj₁ : j₁ ≤ j) (hj₂ : j ≤ j₂) (h1 : A i j₁ = 1) (h2 : A i j₂ = 1) :
    A i j = 1 :=
  hA.2 i j₁ j₂ j hj₁ hj₂ h1 h2

/-- Pulling back a row consecutive-ones matrix along an arbitrary row map and a monotone column
map preserves the row consecutive-ones property. -/
theorem HasRowConsecutiveOnes.submatrix_monotone {m m' R : Type*} {d r : ℕ} [Zero R] [One R]
    {A : Matrix m (Fin d) R} (hA : A.HasRowConsecutiveOnes) (f : m' → m)
    {g : Fin r → Fin d} (hg : Monotone g) :
    (A.submatrix f g).HasRowConsecutiveOnes := by
  refine ⟨fun i j ↦ hA.entry_eq_zero_or_one (f i) (g j), ?_⟩
  intro i j₁ j₂ j hj₁ hj₂ h1 h2
  exact hA.eq_one_of_le_of_le (f i) (hg hj₁) (hg hj₂) h1 h2

/-- A matrix has the row consecutive-ones property if and only if every entry lies in `{0, 1}` and
the `1`-support of each row (viewed as a subset of `ℕ`) is either empty or a consecutive
interval. -/
theorem hasRowConsecutiveOnes_iff_isConsecutiveInterval {m R : Type*} {d : ℕ}
    [Zero R] [One R] [DecidableEq R] (A : Matrix m (Fin d) R) :
    A.HasRowConsecutiveOnes ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        ∀ i : m,
          let S : Finset ℕ := (Finset.univ.filter fun j : Fin d ↦ A i j = 1).image Fin.val
          S = ∅ ∨ S.IsConsecutiveInterval := by
  constructor
  · intro hA
    refine ⟨hA.entry_eq_zero_or_one, fun i ↦ ?_⟩
    set S : Finset ℕ := (Finset.univ.filter fun j : Fin d ↦ A i j = 1).image Fin.val
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact Or.inl hS
    · refine Or.inr ((Finset.isConsecutiveInterval_iff_eq_Icc_min'_max' S).mpr ⟨hS, ?_⟩)
      refine Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
      · obtain ⟨j₁, hj₁, hval₁⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
        obtain ⟨j₂, hj₂, hval₂⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
        have h1 : A i j₁ = 1 := (Finset.mem_filter.mp hj₁).2
        have h2 : A i j₂ = 1 := (Finset.mem_filter.mp hj₂).2
        rw [Finset.mem_Icc, ← hval₁, ← hval₂] at hx
        let j : Fin d := ⟨x, Nat.lt_of_le_of_lt hx.2 j₂.isLt⟩
        have hmem : A i j = 1 := hA.eq_one_of_le_of_le i hx.1 hx.2 h1 h2
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩, rfl⟩
  · rintro ⟨h01, hI⟩
    refine ⟨h01, fun i j₁ j₂ j hj₁ hj₂ h1 h2 ↦ ?_⟩
    have hj₁_mem : (j₁ : ℕ) ∈ (Finset.univ.filter fun k : Fin d ↦ A i k = 1).image Fin.val :=
      Finset.mem_image.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, h1⟩, rfl⟩
    have hj₂_mem : (j₂ : ℕ) ∈ (Finset.univ.filter fun k : Fin d ↦ A i k = 1).image Fin.val :=
      Finset.mem_image.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩, rfl⟩
    have hconsec :
        ((Finset.univ.filter fun k : Fin d ↦ A i k = 1).image Fin.val).IsConsecutiveInterval := by
      rcases hI i with hEmpty | hCI
      · exfalso
        rw [hEmpty] at hj₁_mem
        exact Finset.notMem_empty _ hj₁_mem
      · exact hCI
    have hj_mem := hconsec.mem_of_le_of_le hj₁_mem hj₂_mem hj₁ hj₂
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hj_mem
    have hjk : j = k := Fin.ext hkj.symm
    rw [hjk]
    exact (Finset.mem_filter.mp hk).2

end RowConsecutiveOnes

/-! ### Interval matrices -/

section IntervalMatrices

/-- A matrix `A : Matrix m n R` is an **interval matrix** if its columns can be ordered by a
bijection `σ : n ≃ Fin d` so that the reordered matrix `A.submatrix id σ.symm` has the row
consecutive-ones property. -/
def IsIntervalMatrix {m n R : Type*} [Zero R] [One R] (A : Matrix m n R) : Prop :=
  ∃ (d : ℕ) (σ : n ≃ Fin d), (A.submatrix id σ.symm).HasRowConsecutiveOnes

/-- Definitional expansion of `Matrix.IsIntervalMatrix`. -/
theorem isIntervalMatrix_def {m n R : Type*} [Zero R] [One R] (A : Matrix m n R) :
    A.IsIntervalMatrix =
      (∃ (d : ℕ) (σ : n ≃ Fin d), (A.submatrix id σ.symm).HasRowConsecutiveOnes) := by
  rfl

/-- Logical characterization of `Matrix.IsIntervalMatrix`. -/
@[simp, grind =]
theorem isIntervalMatrix_iff {m n R : Type*} [Zero R] [One R] {A : Matrix m n R} :
    A.IsIntervalMatrix ↔
      ∃ (d : ℕ) (σ : n ≃ Fin d), (A.submatrix id σ.symm).HasRowConsecutiveOnes := by
  rfl

/-- Every row consecutive-ones matrix is an interval matrix (witnessed by the identity column
ordering). -/
theorem HasRowConsecutiveOnes.isIntervalMatrix {m R : Type*} {d : ℕ} [Zero R] [One R]
    {A : Matrix m (Fin d) R} (hA : A.HasRowConsecutiveOnes) :
    A.IsIntervalMatrix :=
  ⟨d, Equiv.refl (Fin d), by simpa using hA⟩

/-- Selecting arbitrary rows preserves the interval-matrix property. -/
theorem IsIntervalMatrix.submatrix_left {m m' n R : Type*} [Zero R] [One R]
    {A : Matrix m n R} (hA : A.IsIntervalMatrix) (f : m' → m) :
    (A.submatrix f id).IsIntervalMatrix := by
  rcases hA with ⟨d, σ, hσ⟩
  refine ⟨d, σ, ?_⟩
  have hsub : (A.submatrix f id).submatrix id σ.symm = (A.submatrix id σ.symm).submatrix f id :=
    rfl
  rw [hsub]
  exact hσ.submatrix_monotone f monotone_id

/-- Selecting arbitrary rows and reindexing columns along an equivalence preserves the
interval-matrix property. -/
theorem IsIntervalMatrix.submatrix_equiv {m m' n n' R : Type*} [Zero R] [One R]
    {A : Matrix m n R} (hA : A.IsIntervalMatrix) (f : m' → m) (e : n' ≃ n) :
    (A.submatrix f e).IsIntervalMatrix := by
  rcases hA with ⟨d, σ, hσ⟩
  refine ⟨d, e.trans σ, ?_⟩
  have hsub :
      (A.submatrix f e).submatrix id (e.trans σ).symm =
        (A.submatrix id σ.symm).submatrix f id := by
    ext i j
    simp
  rw [hsub]
  exact hσ.submatrix_monotone f monotone_id

end IntervalMatrices

/-! ### Heller–Tompkins–Fulkerson–Gross total unimodularity -/

section TotalUnimodularity

/-- The `k × k` unit upper-bidiagonal differencing matrix with `1` on the main diagonal and `-1`
on the first superdiagonal. -/
private def upperBidiagonal (k : ℕ) (R : Type*) [Zero R] [One R] [Neg R] :
    Matrix (Fin k) (Fin k) R :=
  of fun p q : Fin k ↦ if p = q then 1 else if (p : ℕ) + 1 = (q : ℕ) then -1 else 0

private lemma isUpperTriangular_upperBidiagonal (k : ℕ) (R : Type*) [Zero R] [One R] [Neg R] :
    (upperBidiagonal k R).IsUpperTriangular := by
  intro p q hqp
  have hne : p ≠ q := ne_of_gt hqp
  have hstep : (p : ℕ) + 1 ≠ (q : ℕ) := by
    have : (q : ℕ) < (p : ℕ) := hqp
    omega
  simp [upperBidiagonal, hne, hstep]

private lemma det_upperBidiagonal (k : ℕ) (R : Type*) [CommRing R] :
    (upperBidiagonal k R).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_upperBidiagonal k R)]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  simp [upperBidiagonal]

private lemma mul_upperBidiagonal_apply {k : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin k) (Fin k) R) (p q : Fin k) :
    (B * upperBidiagonal k R) p q =
      B p q -
        if 0 < (q : ℕ) then
          B p ⟨(q : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
        else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hpos
  · let q' : Fin k := ⟨(q : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩
    have hq'_val : (q' : ℕ) = (q : ℕ) - 1 := rfl
    have hq'_ne : q' ≠ q := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [hq'_val] at hval
      omega
    have hterm : ∀ r : Fin k,
        B p r * upperBidiagonal k R r q =
          (if r = q then B p q else 0) + (if r = q' then -B p q' else 0) := by
      intro r
      by_cases hrq : r = q
      · subst hrq
        simp [upperBidiagonal, hq'_ne.symm]
      · by_cases hrq' : r = q'
        · subst hrq'
          have hstep : (q' : ℕ) + 1 = (q : ℕ) := by omega
          simp [upperBidiagonal, hrq, hstep]
        · have hne_step : (r : ℕ) + 1 ≠ (q : ℕ) := by
            intro hstep
            apply hrq'
            ext
            omega
          simp [upperBidiagonal, hrq, hrq', hne_step]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (sub_eq_add_neg _ _).symm
  · rw [sub_zero]
    have hterm : ∀ r : Fin k, B p r * upperBidiagonal k R r q = if r = q then B p q else 0 := by
      intro r
      by_cases hrq : r = q
      · subst hrq
        simp [upperBidiagonal]
      · have hne_step : (r : ℕ) + 1 ≠ (q : ℕ) := by omega
        simp [upperBidiagonal, hrq, hne_step]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma isDifferenceOrUnitRow_mul_upperBidiagonal {k : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin k) (Fin k) R} (hB : B.HasRowConsecutiveOnes) (p : Fin k) :
    IsDifferenceOrUnitRow ((B * upperBidiagonal k R) p) := by
  classical
  set S : Finset (Fin k) := Finset.univ.filter fun q : Fin k ↦ B p q = 1
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hzero : (B * upperBidiagonal k R) p = 0 := by
      ext q
      have hB_zero : ∀ r : Fin k, B p r = 0 := by
        intro r
        have hr : r ∉ S := hS ▸ Finset.notMem_empty r
        have hne1 : B p r ≠ 1 := by simpa [S] using hr
        exact (hB.entry_eq_zero_or_one p r).resolve_right hne1
      rw [mul_upperBidiagonal_apply, hB_zero q]
      split_ifs with hpos
      · rw [hB_zero _, sub_zero, Pi.zero_apply]
      · rw [sub_zero, Pi.zero_apply]
    rw [hzero]
    exact isDifferenceOrUnitRow_zero
  · set qmin : Fin k := S.min' hS
    set qmax : Fin k := S.max' hS
    have hqmin_one : B p qmin = 1 := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hqmax_one : B p qmax = 1 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hqmin_le_qmax : qmin ≤ qmax := Finset.min'_le _ _ (S.max'_mem hS)
    have hB_one : ∀ q : Fin k, qmin ≤ q → q ≤ qmax → B p q = 1 :=
      fun q h1 h2 ↦ hB.eq_one_of_le_of_le p h1 h2 hqmin_one hqmax_one
    have hB_lt : ∀ q : Fin k, q < qmin → B p q = 0 := by
      intro q hq
      have hnot : q ∉ S := fun hmem ↦ not_lt_of_ge (Finset.min'_le _ _ hmem) hq
      exact (hB.entry_eq_zero_or_one p q).resolve_right (by simpa [S] using hnot)
    have hB_gt : ∀ q : Fin k, qmax < q → B p q = 0 := by
      intro q hq
      have hnot : q ∉ S := fun hmem ↦ not_lt_of_ge (Finset.le_max' _ _ hmem) hq
      exact (hB.entry_eq_zero_or_one p q).resolve_right (by simpa [S] using hnot)
    let b : Option (Fin k) :=
      if h : (qmax : ℕ) + 1 < k then some ⟨(qmax : ℕ) + 1, h⟩ else none
    refine ⟨some qmin, b, funext fun q ↦ ?_⟩
    rw [mul_upperBidiagonal_apply]
    by_cases hq_min : q = qmin
    · have hb_ne : optionSingle b (1 : R) q = 0 := by
        dsimp only [b]
        split_ifs with hlt
        · rw [optionSingle_some, Pi.single_eq_of_ne]
          intro heq
          have hval : (q : ℕ) = (qmax : ℕ) + 1 := congrArg Fin.val heq
          have hqval : (q : ℕ) = (qmin : ℕ) := congrArg Fin.val hq_min
          have hle : (qmin : ℕ) ≤ (qmax : ℕ) := hqmin_le_qmax
          omega
        · rw [optionSingle_none, Pi.zero_apply]
      rw [Pi.sub_apply, optionSingle_some, hb_ne, hq_min, Pi.single_eq_same, sub_zero, hqmin_one]
      split_ifs with hpos
      · rw [hB_lt _ (by simp only [Fin.lt_def]; omega), sub_zero]
      · rw [sub_zero]
    · by_cases hq_next : (qmax : ℕ) + 1 = (q : ℕ)
      · have hb_val : optionSingle b (1 : R) q = 1 := by
          dsimp only [b]
          split_ifs with hlt
          · have hq_eq : q = ⟨(qmax : ℕ) + 1, hlt⟩ := Fin.ext hq_next.symm
            rw [optionSingle_some, ← hq_eq, Pi.single_eq_same]
          · omega
        have hB_q : B p q = 0 := hB_gt q (by simp only [Fin.lt_def]; omega)
        rw [Pi.sub_apply, optionSingle_some, Pi.single_eq_of_ne hq_min, hb_val, zero_sub, hB_q]
        split_ifs with hpos
        · have hprev_eq :
              (⟨(q : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩ : Fin k) = qmax := by
            ext
            dsimp
            omega
          rw [hprev_eq, hqmax_one, zero_sub]
        · omega
      · have hb_val : optionSingle b (1 : R) q = 0 := by
          dsimp only [b]
          split_ifs with hlt
          · rw [optionSingle_some, Pi.single_eq_of_ne]
            intro heq
            exact hq_next (congrArg Fin.val heq).symm
          · rw [optionSingle_none, Pi.zero_apply]
        rw [Pi.sub_apply, optionSingle_some, Pi.single_eq_of_ne hq_min, hb_val, sub_zero]
        rcases lt_trichotomy q qmin with hlt_min | rfl | hgt_min
        · rw [hB_lt q hlt_min]
          split_ifs with hpos
          · have hlt' :
                (⟨(q : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩ : Fin k) < qmin := by
              have hqlt : (q : ℕ) < (qmin : ℕ) := hlt_min
              simp only [Fin.lt_def]
              omega
            rw [hB_lt _ hlt', sub_zero]
          · rw [sub_zero]
        · exact absurd rfl hq_min
        · by_cases hle_max : q ≤ qmax
          · rw [hB_one q hgt_min.le hle_max]
            split_ifs with hpos
            · have h1 : (qmin : ℕ) < (q : ℕ) := hgt_min
              have h2 : (q : ℕ) ≤ (qmax : ℕ) := hle_max
              rw [hB_one _
                (by simp only [Fin.le_def]; omega)
                (by simp only [Fin.le_def]; omega), sub_self]
            · have : (qmin : ℕ) < (q : ℕ) := hgt_min
              omega
          · have hgt_max : qmax < q := lt_of_not_ge hle_max
            rw [hB_gt q hgt_max]
            split_ifs with hpos
            · have : (qmax : ℕ) < (q : ℕ) := hgt_max
              rw [hB_gt _ (by simp only [Fin.lt_def]; omega), sub_zero]
            · rw [sub_zero]

/-- **Heller–Tompkins–Fulkerson–Gross total unimodularity theorem (row consecutive-ones
form).** Over any commutative ring `R`, every matrix `A : Matrix m (Fin d) R` with the row
consecutive-ones property is totally unimodular. -/
theorem HasRowConsecutiveOnes.isTotallyUnimodular {m R : Type*} {d : ℕ} [CommRing R]
    {A : Matrix m (Fin d) R} (hA : A.HasRowConsecutiveOnes) :
    A.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  rcases subsingleton_or_nontrivial R with hsub | _
  · refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _
  · by_cases hg : Function.Injective g
    · let s : Finset (Fin d) := Finset.univ.image g
      have hs : s.card = k :=
        (Finset.card_image_of_injective Finset.univ hg).trans (Finset.card_fin k)
      let g' : Fin k → Fin d := s.orderEmbOfFin hs
      let toS : Fin k → s := fun j ↦ ⟨g j, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
      have htoS_inj : Function.Injective toS := fun a b hab ↦
        hg (congrArg Subtype.val hab)
      have htoS_bij : Function.Bijective toS :=
        (Fintype.bijective_iff_injective_and_card toS).mpr
          ⟨htoS_inj, by simp [hs]⟩
      let τ : Equiv.Perm (Fin k) :=
        (Equiv.ofBijective toS htoS_bij).trans (s.orderIsoOfFin hs).symm.toEquiv
      have hgτ : ∀ j : Fin k, g' (τ j) = g j := by
        intro j
        change (s.orderEmbOfFin hs) ((s.orderIsoOfFin hs).symm (toS j)) = g j
        rw [← Finset.coe_orderIsoOfFin_apply]
        simp [toS]
      let B : Matrix (Fin k) (Fin k) R := A.submatrix f g'
      have hsub_eq : A.submatrix f g = B.submatrix id τ := by
        ext p q
        simp [B, hgτ q]
      have hB : B.HasRowConsecutiveOnes :=
        hA.submatrix_monotone f (s.orderEmbOfFin hs).monotone
      have hBD_tu : (B * upperBidiagonal k R).IsTotallyUnimodular :=
        isTotallyUnimodular_of_differenceOrUnitRows
          (isDifferenceOrUnitRow_mul_upperBidiagonal hB)
      have hB_det : B.det ∈ Set.range SignType.cast := by
        have hdet := (isTotallyUnimodular_iff (B * upperBidiagonal k R)).mp hBD_tu k id id
        rw [submatrix_id_id, det_mul, det_upperBidiagonal, mul_one] at hdet
        exact hdet
      obtain ⟨s₀, hs₀⟩ := hB_det
      rw [hsub_eq, det_permute']
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ
      · exact ⟨s₀, by simp [hτ, hs₀]⟩
      · exact ⟨-s₀, by simp [hτ, hs₀]⟩
    · rw [Function.not_injective_iff] at hg
      obtain ⟨p, q, hgpq, hpq⟩ := hg
      refine ⟨0, ?_⟩
      rw [SignType.coe_zero, eq_comm]
      exact det_zero_of_column_eq hpq fun r ↦ by simp [hgpq]

/-- **Heller–Tompkins–Fulkerson–Gross total unimodularity theorem.** Over any commutative ring
`R`, every interval matrix `A : Matrix m n R` is totally unimodular. -/
theorem IsIntervalMatrix.isTotallyUnimodular {m n R : Type*} [CommRing R]
    {A : Matrix m n R} (hA : A.IsIntervalMatrix) :
    A.IsTotallyUnimodular := by
  rcases hA with ⟨d, σ, hσ⟩
  have hsub : (A.submatrix id σ.symm).IsTotallyUnimodular := hσ.isTotallyUnimodular
  have heq : A = (A.submatrix id σ.symm).submatrix id σ := by
    ext i j
    simp
  rw [heq]
  exact hsub.submatrix id σ

end TotalUnimodularity

/-! ### Integer-hull corollaries and separation witnesses -/

section IntegerHullAndWitnesses

/-- **Integer-hull exactness for bounded interval-matrix half-space polyhedra.** If
`A : Matrix m n ℤ` is an interval matrix over finite index types `m` and `n`, `b : m → ℤ`, and
`P := {x : n → ℝ | A *ᵥ x ≤ b}` is bounded, then `integerHull P = P`. -/
theorem IsIntervalMatrix.integerHull_halfspacePolyhedron_eq {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsIntervalMatrix) (b : m → ℤ)
    (hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))) :
    integerHull ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) :=
  hA.isTotallyUnimodular.integerHull_halfspacePolyhedron_eq b hbdd

/-- **Integer-hull exactness for two-sided interval-matrix systems.** If `A : Matrix m n ℤ` is an
interval matrix over finite index types `m` and `n`, then for all integer vectors `ℓ u : n → ℤ`
and `b₁ b₂ : m → ℤ`, the integer hull of `{x | ℓ ≤ x ∧ x ≤ u ∧ b₁ ≤ A *ᵥ x ∧ A *ᵥ x ≤ b₂}`
equals the polyhedron itself. -/
theorem IsIntervalMatrix.integerHull_box_inter_eq {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsIntervalMatrix) (ℓ u : n → ℤ) (b₁ b₂ : m → ℤ) :
    integerHull {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} =
    {x : n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} :=
  hA.isTotallyUnimodular.integerHull_box_inter_eq ℓ u b₁ b₂

/-- Positive `3 × 3` witness: the lower-triangular prefix-interval matrix with rows `(1, 0, 0)`,
`(1, 1, 0)`, and `(1, 1, 1)`. -/
def prefixIntervalThree : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun i j ↦ if j ≤ i then 1 else 0

/-- Definitional expansion of `Matrix.prefixIntervalThree`. -/
theorem prefixIntervalThree_def :
    prefixIntervalThree = of fun i j : Fin 3 ↦ if j ≤ i then (1 : ℤ) else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.prefixIntervalThree`. -/
@[simp, grind =]
theorem prefixIntervalThree_apply (i j : Fin 3) :
    prefixIntervalThree i j = if j ≤ i then 1 else 0 := by
  rfl

/-- `Matrix.prefixIntervalThree` satisfies the row consecutive-ones property. -/
theorem hasRowConsecutiveOnes_prefixIntervalThree :
    prefixIntervalThree.HasRowConsecutiveOnes := by
  refine ⟨fun i j ↦ by simp only [prefixIntervalThree_apply]; split_ifs <;> simp, ?_⟩
  intro i j₁ j₂ j _ hj₂ _ h2
  simp only [prefixIntervalThree_apply] at h2 ⊢
  split_ifs at h2 with hj₂i
  · split_ifs with hji
    · rfl
    · exact absurd (le_trans hj₂ hj₂i) hji
  · simp at h2

/-- `Matrix.prefixIntervalThree` is an interval matrix. -/
theorem isIntervalMatrix_prefixIntervalThree :
    prefixIntervalThree.IsIntervalMatrix :=
  hasRowConsecutiveOnes_prefixIntervalThree.isIntervalMatrix

/-- `Matrix.prefixIntervalThree` is totally unimodular. -/
theorem isTotallyUnimodular_prefixIntervalThree :
    prefixIntervalThree.IsTotallyUnimodular :=
  isIntervalMatrix_prefixIntervalThree.isTotallyUnimodular

/-- Negative `3 × 3` witness: the odd-cycle edge-sum incidence matrix `oddCycleSumMatrix` is not
an interval matrix (no column permutation can make all three rows consecutive). -/
theorem not_isIntervalMatrix_oddCycleSumMatrix :
    ¬ oddCycleSumMatrix.IsIntervalMatrix :=
  fun h ↦ not_isTotallyUnimodular_oddCycleSumMatrix h.isTotallyUnimodular

/-- Nontrivial positive and negative separation witness for `Matrix.IsIntervalMatrix` and total
unimodularity on `3 × 3` integer matrices. -/
theorem exists_nontrivial_intervalMatrix_separation :
    ∃ (n : Type) (_ : Fintype n) (A B : Matrix n n ℤ),
      Nontrivial n ∧ Nontrivial (n → ℝ) ∧
        A.IsIntervalMatrix ∧ A.IsTotallyUnimodular ∧
        ¬ B.IsIntervalMatrix ∧ ¬ B.IsTotallyUnimodular :=
  ⟨Fin 3, inferInstance, prefixIntervalThree, oddCycleSumMatrix,
    inferInstance, inferInstance,
    isIntervalMatrix_prefixIntervalThree, isTotallyUnimodular_prefixIntervalThree,
    not_isIntervalMatrix_oddCycleSumMatrix, not_isTotallyUnimodular_oddCycleSumMatrix⟩

end IntegerHullAndWitnesses

end Matrix
