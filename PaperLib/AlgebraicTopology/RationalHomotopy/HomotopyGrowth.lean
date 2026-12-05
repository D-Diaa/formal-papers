module

public import PaperLib.AlgebraicTopology.RationalHomotopy.PoincareSeries
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereProjective

import PaperLib.AlgebraicTopology.RationalHomotopy.Halperin

/-!
# Cumulative Homotopy Ranks and the Elliptic–Hyperbolic Growth Dichotomy

This module formalizes cumulative, even cumulative, and odd cumulative rank functions on
`ℕ`-indexed rank sequences `r : ℕ → ℕ`, elliptic (bounded-support) and unbounded-support
dichotomy, elliptic cumulative stabilization and graded Euler characteristic specialization,
the strict linear/exponential cumulative and pointwise growth hierarchy, explicit separation
witnesses (`squareRank`, `unitTailRank`, and `binaryExpRank`), cumulative Halperin parity
inequalities above the generator degree bound, and concrete generator-rank evaluations on the
canonical Sullivan algebras of spheres and finite/infinite complex projective spaces.

## Main declarations

* `PaperLib.cumulativeRank`, `PaperLib.evenCumulativeRank`, `PaperLib.oddCumulativeRank`:
  cumulative, even cumulative, and odd cumulative sums of a rank sequence `r : ℕ → ℕ` up to
  degree `N`, together with degree-`0` / successor recurrences, additivity, scalar multiplication,
  parity decomposition `PaperLib.evenCumulativeRank_add_oddCumulativeRank`, and monotonicity.
* `PaperLib.IsEllipticRank`, `PaperLib.IsUnboundedRank`, `PaperLib.HasLinearCumulativeGrowth`,
  `PaperLib.HasExpPointwiseGrowth`, `PaperLib.HasExpCumulativeGrowth`: elliptic support, unbounded
  support, linear cumulative growth, exponential pointwise growth, and exponential cumulative
  growth predicates on `r : ℕ → ℕ`, together with `Function.support` finiteness/infinitude
  equivalences and closure under addition and Cauchy–Künneth convolution.
* `PaperLib.forall_eq_zero_of_gt_iff_cumulativeRank_eq`,
  `PaperLib.evenCumulativeRank_finrank_eq_evenGradedDim`,
  `PaperLib.oddCumulativeRank_finrank_eq_oddGradedDim`,
  `PaperLib.gradedEulerChar_eq_evenCumulativeRank_sub_oddCumulativeRank`: elliptic stabilization
  characterizations and agreement of stabilized cumulative `finrank` sums with `evenGradedDim`,
  `oddGradedDim`, and `gradedEulerChar`.
* `PaperLib.isEllipticRank_iff_not_isUnboundedRank`,
  `PaperLib.HasExpPointwiseGrowth.hasExpCumulativeGrowth`,
  `PaperLib.HasExpCumulativeGrowth.hasLinearCumulativeGrowth`,
  `PaperLib.HasLinearCumulativeGrowth.isUnboundedRank`: elliptic–unbounded dichotomy and strict
  implication chain across growth regimes.
* `PaperLib.squareRank`, `PaperLib.unitTailRank`, `PaperLib.binaryExpRank`: explicit rank
  sequences separating elliptic, unbounded sublinear, linear cumulative, and exponential growth
  regimes, including `PaperLib.cumulativeRank_binaryExpRank_add_two` and superlinear dominance
  `PaperLib.exists_mul_lt_cumulativeRank_binaryExpRank`.
* `PaperLib.evenCumulativeRank_le_oddCumulativeRank_of_gt_eq_zero`,
  `PaperLib.evenCumulativeRank_oddSphereGrading`, `PaperLib.evenCumulativeRank_evenSphereGrading`,
  `PaperLib.evenCumulativeRank_complexProjGrading`,
  `PaperLib.oddCumulativeRank_lt_evenCumulativeRank_infiniteComplexProjGrading`: cumulative parity
  inequality above the generator bound and concrete generator-rank evaluations on `S^(2m+1)`,
  `S^(2m)`, `ℂP^n`, and `ℂP^∞`.
-/

public section

namespace PaperLib

open TauCeti

/-! ### Cumulative, even cumulative, and odd cumulative ranks -/

section CumulativeRanks

/-- The cumulative rank `R(r, N) = ∑_{n = 0}^N r(n)` of a degree-indexed rank sequence `r : ℕ → ℕ`
up to truncation bound `N`. -/
@[expose] def cumulativeRank (r : ℕ → ℕ) (N : ℕ) : ℕ := ∑ n ∈ Finset.range (N + 1), r n

/-- Definitional expansion of `PaperLib.cumulativeRank`. -/
theorem cumulativeRank_def (r : ℕ → ℕ) (N : ℕ) :
    cumulativeRank r N = ∑ n ∈ Finset.range (N + 1), r n := rfl

/-- The even cumulative rank `R_ev(r, N) = ∑_{0 ≤ n ≤ N, n even} r(n)` up to degree `N`. -/
@[expose] def evenCumulativeRank (r : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ (Finset.range (N + 1)).filter Even, r n

/-- Definitional expansion of `PaperLib.evenCumulativeRank`. -/
theorem evenCumulativeRank_def (r : ℕ → ℕ) (N : ℕ) :
    evenCumulativeRank r N = ∑ n ∈ (Finset.range (N + 1)).filter Even, r n := rfl

/-- The odd cumulative rank `R_odd(r, N) = ∑_{0 ≤ n ≤ N, n odd} r(n)` up to degree `N`. -/
@[expose] def oddCumulativeRank (r : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ (Finset.range (N + 1)).filter Odd, r n

/-- Definitional expansion of `PaperLib.oddCumulativeRank`. -/
theorem oddCumulativeRank_def (r : ℕ → ℕ) (N : ℕ) :
    oddCumulativeRank r N = ∑ n ∈ (Finset.range (N + 1)).filter Odd, r n := rfl

/-- At truncation degree `0`, `cumulativeRank r 0 = r 0`. -/
@[simp, grind =] theorem cumulativeRank_zero (r : ℕ → ℕ) : cumulativeRank r 0 = r 0 := by
  simp [cumulativeRank]

/-- Successor recurrence for `cumulativeRank`. -/
@[simp, grind =] theorem cumulativeRank_succ (r : ℕ → ℕ) (N : ℕ) :
    cumulativeRank r (N + 1) = cumulativeRank r N + r (N + 1) := by
  simp [cumulativeRank, Finset.sum_range_succ]

/-- At truncation degree `0`, `evenCumulativeRank r 0 = r 0`. -/
@[simp, grind =] theorem evenCumulativeRank_zero (r : ℕ → ℕ) : evenCumulativeRank r 0 = r 0 := by
  have h : (Finset.range 1).filter Even = {0} := by decide
  rw [evenCumulativeRank, zero_add, h, Finset.sum_singleton]

/-- Successor recurrence for `evenCumulativeRank`. -/
@[simp, grind =] theorem evenCumulativeRank_succ (r : ℕ → ℕ) (N : ℕ) :
    evenCumulativeRank r (N + 1) =
      evenCumulativeRank r N + if Even (N + 1) then r (N + 1) else 0 := by
  rw [evenCumulativeRank, evenCumulativeRank, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_comm]
  · simp

/-- At truncation degree `0`, `oddCumulativeRank r 0 = 0`. -/
@[simp, grind =] theorem oddCumulativeRank_zero (r : ℕ → ℕ) : oddCumulativeRank r 0 = 0 := by
  have h : (Finset.range 1).filter Odd = ∅ := by decide
  rw [oddCumulativeRank, zero_add, h, Finset.sum_empty]

/-- Successor recurrence for `oddCumulativeRank`. -/
@[simp, grind =] theorem oddCumulativeRank_succ (r : ℕ → ℕ) (N : ℕ) :
    oddCumulativeRank r (N + 1) =
      oddCumulativeRank r N + if Odd (N + 1) then r (N + 1) else 0 := by
  rw [oddCumulativeRank, oddCumulativeRank, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_comm]
  · simp

/-- The cumulative rank of the zero sequence is `0`. -/
@[simp, grind =] theorem cumulativeRank_zero_seq (N : ℕ) : cumulativeRank 0 N = 0 := by
  simp [cumulativeRank]

/-- The even cumulative rank of the zero sequence is `0`. -/
@[simp, grind =] theorem evenCumulativeRank_zero_seq (N : ℕ) : evenCumulativeRank 0 N = 0 := by
  simp [evenCumulativeRank]

/-- The odd cumulative rank of the zero sequence is `0`. -/
@[simp, grind =] theorem oddCumulativeRank_zero_seq (N : ℕ) : oddCumulativeRank 0 N = 0 := by
  simp [oddCumulativeRank]

/-- Pointwise addition of rank sequences adds their cumulative ranks. -/
@[simp, grind =] theorem cumulativeRank_add (r₁ r₂ : ℕ → ℕ) (N : ℕ) :
    cumulativeRank (r₁ + r₂) N = cumulativeRank r₁ N + cumulativeRank r₂ N := by
  simp [cumulativeRank, Finset.sum_add_distrib]

/-- Pointwise addition of rank sequences adds their even cumulative ranks. -/
@[simp, grind =] theorem evenCumulativeRank_add (r₁ r₂ : ℕ → ℕ) (N : ℕ) :
    evenCumulativeRank (r₁ + r₂) N = evenCumulativeRank r₁ N + evenCumulativeRank r₂ N := by
  simp [evenCumulativeRank, Finset.sum_add_distrib]

/-- Pointwise addition of rank sequences adds their odd cumulative ranks. -/
@[simp, grind =] theorem oddCumulativeRank_add (r₁ r₂ : ℕ → ℕ) (N : ℕ) :
    oddCumulativeRank (r₁ + r₂) N = oddCumulativeRank r₁ N + oddCumulativeRank r₂ N := by
  simp [oddCumulativeRank, Finset.sum_add_distrib]

/-- Scalar multiplication of a rank sequence scales its cumulative rank. -/
@[simp] theorem cumulativeRank_const_mul (c : ℕ) (r : ℕ → ℕ) (N : ℕ) :
    cumulativeRank (fun n ↦ c * r n) N = c * cumulativeRank r N := by
  rw [cumulativeRank_def, cumulativeRank_def, Finset.mul_sum]

/-- Scalar multiplication of a rank sequence scales its even cumulative rank. -/
@[simp] theorem evenCumulativeRank_const_mul (c : ℕ) (r : ℕ → ℕ) (N : ℕ) :
    evenCumulativeRank (fun n ↦ c * r n) N = c * evenCumulativeRank r N := by
  rw [evenCumulativeRank_def, evenCumulativeRank_def, Finset.mul_sum]

/-- Scalar multiplication of a rank sequence scales its odd cumulative rank. -/
@[simp] theorem oddCumulativeRank_const_mul (c : ℕ) (r : ℕ → ℕ) (N : ℕ) :
    oddCumulativeRank (fun n ↦ c * r n) N = c * oddCumulativeRank r N := by
  rw [oddCumulativeRank_def, oddCumulativeRank_def, Finset.mul_sum]

/-- Every term `r n` with `n ≤ N` is bounded above by `cumulativeRank r N`. -/
theorem apply_le_cumulativeRank (r : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    r n ≤ cumulativeRank r N := by
  rw [cumulativeRank_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-- Pointwise dominance of rank sequences implies dominance of cumulative ranks. -/
theorem cumulativeRank_mono_seq {r₁ r₂ : ℕ → ℕ} (h : ∀ n, r₁ n ≤ r₂ n) (N : ℕ) :
    cumulativeRank r₁ N ≤ cumulativeRank r₂ N :=
  Finset.sum_le_sum fun n _ ↦ h n

/-- Parity additivity of cumulative ranks: for every rank sequence `r` and truncation bound `N`,
`evenCumulativeRank r N + oddCumulativeRank r N = cumulativeRank r N`. -/
theorem evenCumulativeRank_add_oddCumulativeRank (r : ℕ → ℕ) (N : ℕ) :
    evenCumulativeRank r N + oddCumulativeRank r N = cumulativeRank r N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [evenCumulativeRank_succ, oddCumulativeRank_succ, cumulativeRank_succ]
    rcases Nat.even_or_odd (N + 1) with hev | hodd
    · simp [hev, Nat.not_odd_iff_even.mpr hev, ← ih]; omega
    · simp [hodd, Nat.not_even_iff_odd.mpr hodd, ← ih]; omega

/-- `cumulativeRank r` is monotone non-decreasing on `ℕ`. -/
theorem monotone_cumulativeRank (r : ℕ → ℕ) : Monotone (cumulativeRank r) :=
  monotone_nat_of_le_succ fun N ↦ by rw [cumulativeRank_succ]; omega

/-- `evenCumulativeRank r` is monotone non-decreasing on `ℕ`. -/
theorem monotone_evenCumulativeRank (r : ℕ → ℕ) : Monotone (evenCumulativeRank r) :=
  monotone_nat_of_le_succ fun N ↦ by rw [evenCumulativeRank_succ]; omega

/-- `oddCumulativeRank r` is monotone non-decreasing on `ℕ`. -/
theorem monotone_oddCumulativeRank (r : ℕ → ℕ) : Monotone (oddCumulativeRank r) :=
  monotone_nat_of_le_succ fun N ↦ by rw [oddCumulativeRank_succ]; omega

/-- Alternative `if`-sum representation of `evenCumulativeRank`, matching `evenGradedDim`. -/
theorem evenCumulativeRank_eq_sum_ite (r : ℕ → ℕ) (N : ℕ) :
    evenCumulativeRank r N = ∑ n ∈ Finset.range (N + 1), if Even n then r n else 0 := by
  rw [evenCumulativeRank_def, Finset.sum_filter]

/-- Alternative `if`-sum representation of `oddCumulativeRank`, matching `oddGradedDim`. -/
theorem oddCumulativeRank_eq_sum_ite (r : ℕ → ℕ) (N : ℕ) :
    oddCumulativeRank r N = ∑ n ∈ Finset.range (N + 1), if Odd n then r n else 0 := by
  rw [oddCumulativeRank_def, Finset.sum_filter]

end CumulativeRanks

/-! ### Elliptic support, unbounded support, and growth predicates -/

section GrowthPredicates

/-- A rank sequence `r : ℕ → ℕ` is *elliptic* (or of *bounded support*) if there exists a degree
bound `D` above which `r` vanishes identically. -/
@[expose] def IsEllipticRank (r : ℕ → ℕ) : Prop := ∃ D : ℕ, ∀ n : ℕ, D < n → r n = 0

/-- Definitional characterization of `PaperLib.IsEllipticRank`. -/
@[grind =] theorem isEllipticRank_iff (r : ℕ → ℕ) :
    IsEllipticRank r ↔ ∃ D : ℕ, ∀ n : ℕ, D < n → r n = 0 := Iff.rfl

/-- A rank sequence `r : ℕ → ℕ` has *unbounded support* if above every degree `D` there exists
some `n > D` with `0 < r n`. -/
@[expose] def IsUnboundedRank (r : ℕ → ℕ) : Prop := ∀ D : ℕ, ∃ n : ℕ, D < n ∧ 0 < r n

/-- Definitional characterization of `PaperLib.IsUnboundedRank`. -/
@[grind =] theorem isUnboundedRank_iff (r : ℕ → ℕ) :
    IsUnboundedRank r ↔ ∀ D : ℕ, ∃ n : ℕ, D < n ∧ 0 < r n := Iff.rfl

/-- A rank sequence `r : ℕ → ℕ` has *at least linear cumulative growth* if there exist `C ≥ 1`
and a threshold `N₀` such that `N ≤ C * cumulativeRank r N` for all `N ≥ N₀`. -/
@[expose] def HasLinearCumulativeGrowth (r : ℕ → ℕ) : Prop :=
  ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → N ≤ C * cumulativeRank r N

/-- Definitional characterization of `PaperLib.HasLinearCumulativeGrowth`. -/
@[grind =] theorem hasLinearCumulativeGrowth_iff (r : ℕ → ℕ) :
    HasLinearCumulativeGrowth r ↔
      ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → N ≤ C * cumulativeRank r N := Iff.rfl

/-- A rank sequence `r : ℕ → ℕ` has *exponential pointwise growth* if there exist a base `B ≥ 2`
and shift `n₀` such that `B ^ n ≤ r (n + n₀)` for every `n : ℕ`. -/
@[expose] def HasExpPointwiseGrowth (r : ℕ → ℕ) : Prop :=
  ∃ B n₀ : ℕ, 2 ≤ B ∧ ∀ n : ℕ, B ^ n ≤ r (n + n₀)

/-- Definitional characterization of `PaperLib.HasExpPointwiseGrowth`. -/
@[grind =] theorem hasExpPointwiseGrowth_iff (r : ℕ → ℕ) :
    HasExpPointwiseGrowth r ↔ ∃ B n₀ : ℕ, 2 ≤ B ∧ ∀ n : ℕ, B ^ n ≤ r (n + n₀) := Iff.rfl

/-- A rank sequence `r : ℕ → ℕ` has *exponential cumulative growth* if there exist a base `B ≥ 2`
and shift `N₀` such that `B ^ N ≤ cumulativeRank r (N + N₀)` for every `N : ℕ`. -/
@[expose] def HasExpCumulativeGrowth (r : ℕ → ℕ) : Prop :=
  ∃ B N₀ : ℕ, 2 ≤ B ∧ ∀ N : ℕ, B ^ N ≤ cumulativeRank r (N + N₀)

/-- Definitional characterization of `PaperLib.HasExpCumulativeGrowth`. -/
@[grind =] theorem hasExpCumulativeGrowth_iff (r : ℕ → ℕ) :
    HasExpCumulativeGrowth r ↔
      ∃ B N₀ : ℕ, 2 ≤ B ∧ ∀ N : ℕ, B ^ N ≤ cumulativeRank r (N + N₀) := Iff.rfl

/-- Elliptic–unbounded dichotomy: a rank sequence is elliptic if and only if it does not have
unbounded support. -/
theorem isEllipticRank_iff_not_isUnboundedRank {r : ℕ → ℕ} :
    IsEllipticRank r ↔ ¬ IsUnboundedRank r := by
  rw [isEllipticRank_iff, isUnboundedRank_iff]
  push Not
  refine exists_congr fun D ↦ forall_congr' fun n ↦ ?_
  omega

/-- Dual form of the elliptic–unbounded dichotomy: a rank sequence has unbounded support if and
only if it is not elliptic. -/
theorem isUnboundedRank_iff_not_isEllipticRank {r : ℕ → ℕ} :
    IsUnboundedRank r ↔ ¬ IsEllipticRank r := by
  rw [isEllipticRank_iff_not_isUnboundedRank, Classical.not_not]

/-- `IsEllipticRank r` holds if and only if `Function.support r` is finite. -/
theorem isEllipticRank_iff_finite_support {r : ℕ → ℕ} :
    IsEllipticRank r ↔ (Function.support r).Finite := by
  constructor
  · rintro ⟨D, hD⟩
    refine (Finset.range (D + 1)).finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hle
    exact hn (hD n (by omega))
  · intro hfin
    refine ⟨hfin.toFinset.sup id, fun n hn ↦ ?_⟩
    by_contra hne
    have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne)
    omega

/-- `IsUnboundedRank r` holds if and only if `Function.support r` is infinite. -/
theorem isUnboundedRank_iff_infinite_support {r : ℕ → ℕ} :
    IsUnboundedRank r ↔ (Function.support r).Infinite := by
  rw [isUnboundedRank_iff_not_isEllipticRank, isEllipticRank_iff_finite_support, Set.Infinite]

/-- Pointwise addition of elliptic rank sequences is elliptic. -/
theorem IsEllipticRank.add {r₁ r₂ : ℕ → ℕ} (h₁ : IsEllipticRank r₁) (h₂ : IsEllipticRank r₂) :
    IsEllipticRank (r₁ + r₂) := by
  rcases h₁ with ⟨D₁, hD₁⟩
  rcases h₂ with ⟨D₂, hD₂⟩
  exact ⟨max D₁ D₂, fun n hn ↦ by simp [hD₁ n (by omega), hD₂ n (by omega)]⟩

/-- Cauchy–Künneth convolution preserves elliptic rank sequences. -/
theorem IsEllipticRank.kunnethConv {r₁ r₂ : ℕ → ℕ}
    (h₁ : IsEllipticRank r₁) (h₂ : IsEllipticRank r₂) :
    IsEllipticRank (TauCeti.kunnethConv r₁ r₂) := by
  rcases h₁ with ⟨D₁, hD₁⟩
  rcases h₂ with ⟨D₂, hD₂⟩
  exact ⟨D₁ + D₂, fun n hn ↦ kunnethConv_eq_zero_of_gt hD₁ hD₂ hn⟩

/-- Upward monotonicity of `IsUnboundedRank` under pointwise dominance. -/
theorem IsUnboundedRank.mono {r₁ r₂ : ℕ → ℕ} (hle : ∀ n, r₁ n ≤ r₂ n)
    (h₁ : IsUnboundedRank r₁) : IsUnboundedRank r₂ := fun D ↦ by
  obtain ⟨n, hnD, hpos⟩ := h₁ D
  exact ⟨n, hnD, lt_of_lt_of_le hpos (hle n)⟩

end GrowthPredicates

/-! ### Elliptic cumulative stabilization and graded Euler characteristic connection -/

section EllipticStabilization

/-- If `r n = 0` for all `n > D`, then `cumulativeRank r N = cumulativeRank r D` for all `N ≥ D`. -/
theorem cumulativeRank_eq_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ}
    (hD : ∀ n : ℕ, D < n → r n = 0) {N : ℕ} (hN : D ≤ N) :
    cumulativeRank r N = cumulativeRank r D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, cumulativeRank_succ, ih (by omega), hD (D + k + 1) (by omega), add_zero]

/-- Elliptic stabilization characterization: `r` vanishes strictly above `D` if and only if
`cumulativeRank r N = cumulativeRank r D` for every `N ≥ D`. -/
theorem forall_eq_zero_of_gt_iff_cumulativeRank_eq {r : ℕ → ℕ} {D : ℕ} :
    (∀ n : ℕ, D < n → r n = 0) ↔ ∀ N : ℕ, D ≤ N → cumulativeRank r N = cumulativeRank r D := by
  refine ⟨fun hD N hN ↦ cumulativeRank_eq_of_gt_eq_zero hD hN, fun hstab n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := hstab (m + 1) (by omega)
  have h2 := hstab m (by omega)
  rw [cumulativeRank_succ, h2] at h1
  omega

/-- If `r n = 0` for all `n > D`, then `evenCumulativeRank r N = evenCumulativeRank r D` for all
`N ≥ D`. -/
theorem evenCumulativeRank_eq_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ}
    (hD : ∀ n : ℕ, D < n → r n = 0) {N : ℕ} (hN : D ≤ N) :
    evenCumulativeRank r N = evenCumulativeRank r D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, evenCumulativeRank_succ, ih (by omega), hD (D + k + 1) (by omega), ite_self,
      add_zero]

/-- If `r n = 0` for all `n > D`, then `oddCumulativeRank r N = oddCumulativeRank r D` for all
`N ≥ D`. -/
theorem oddCumulativeRank_eq_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ}
    (hD : ∀ n : ℕ, D < n → r n = 0) {N : ℕ} (hN : D ≤ N) :
    oddCumulativeRank r N = oddCumulativeRank r D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, oddCumulativeRank_succ, ih (by omega), hD (D + k + 1) (by omega), ite_self,
      add_zero]

/-- Under `∀ n > D, r n = 0`, `cumulativeRank r N ≤ cumulativeRank r D` holds for every `N : ℕ`. -/
theorem cumulativeRank_le_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ}
    (hD : ∀ n : ℕ, D < n → r n = 0) (N : ℕ) :
    cumulativeRank r N ≤ cumulativeRank r D := by
  rcases le_or_gt N D with hND | hDN
  · exact monotone_cumulativeRank r hND
  · rw [cumulativeRank_eq_of_gt_eq_zero hD hDN.le]

/-- Under `∀ n > D, r n = 0`, `evenCumulativeRank r N ≤ evenCumulativeRank r D` holds for every
`N : ℕ`. -/
theorem evenCumulativeRank_le_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ}
    (hD : ∀ n : ℕ, D < n → r n = 0) (N : ℕ) :
    evenCumulativeRank r N ≤ evenCumulativeRank r D := by
  rcases le_or_gt N D with hND | hDN
  · exact monotone_evenCumulativeRank r hND
  · rw [evenCumulativeRank_eq_of_gt_eq_zero hD hDN.le]

/-- Under `∀ n > D, r n = 0`, `oddCumulativeRank r N ≤ oddCumulativeRank r D` holds for every
`N : ℕ`. -/
theorem oddCumulativeRank_le_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ}
    (hD : ∀ n : ℕ, D < n → r n = 0) (N : ℕ) :
    oddCumulativeRank r N ≤ oddCumulativeRank r D := by
  rcases le_or_gt N D with hND | hDN
  · exact monotone_oddCumulativeRank r hND
  · rw [oddCumulativeRank_eq_of_gt_eq_zero hD hDN.le]

section GradedConnection
variable {K : Type*} [DivisionRing K] {V : ℕ → Type*}
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

/-- An `ℕ`-graded vector space `V` over a division ring `K` has `HasFiniteGradedDim K V` if and
only if every piece `V n` is finite-dimensional and `fun n ↦ Module.finrank K (V n)` is elliptic. -/
theorem hasFiniteGradedDim_iff_isEllipticRank :
    HasFiniteGradedDim K V ↔
      (∀ n, Module.Finite K (V n)) ∧ IsEllipticRank (fun n ↦ Module.finrank K (V n)) := by
  rw [hasFiniteGradedDim_def, isEllipticRank_iff_finite_support]

/-- When `Module.finrank K (V n) = 0` for all `n > D`, the even cumulative `finrank` up to any
`N ≥ D` equals `evenGradedDim K V`. -/
theorem evenCumulativeRank_finrank_eq_evenGradedDim {D : ℕ}
    (hD : ∀ n > D, Module.finrank K (V n) = 0) {N : ℕ} (hN : D ≤ N) :
    evenCumulativeRank (fun n ↦ Module.finrank K (V n)) N = evenGradedDim K V := by
  have hN0 : ∀ n > N, Module.finrank K (V n) = 0 := fun n hn ↦ hD n (by omega)
  rw [evenCumulativeRank_eq_sum_ite, evenGradedDim_eq_sum_range hN0]

/-- When `Module.finrank K (V n) = 0` for all `n > D`, the odd cumulative `finrank` up to any
`N ≥ D` equals `oddGradedDim K V`. -/
theorem oddCumulativeRank_finrank_eq_oddGradedDim {D : ℕ}
    (hD : ∀ n > D, Module.finrank K (V n) = 0) {N : ℕ} (hN : D ≤ N) :
    oddCumulativeRank (fun n ↦ Module.finrank K (V n)) N = oddGradedDim K V := by
  have hN0 : ∀ n > N, Module.finrank K (V n) = 0 := fun n hn ↦ hD n (by omega)
  rw [oddCumulativeRank_eq_sum_ite, oddGradedDim_eq_sum_range hN0]

/-- When `V` has finite graded dimension over `K` and `Module.finrank K (V n) = 0` for `n > D`,
`gradedEulerChar K V` equals the stabilized difference of even and odd cumulative `finrank`s for
every `N ≥ D`. -/
theorem gradedEulerChar_eq_evenCumulativeRank_sub_oddCumulativeRank
    (hV : HasFiniteGradedDim K V) {D : ℕ} (hD : ∀ n > D, Module.finrank K (V n) = 0)
    {N : ℕ} (hN : D ≤ N) :
    gradedEulerChar K V =
      (evenCumulativeRank (fun n ↦ Module.finrank K (V n)) N : ℤ) -
        (oddCumulativeRank (fun n ↦ Module.finrank K (V n)) N : ℤ) := by
  rw [gradedEulerChar_eq_evenGradedDim_sub_oddGradedDim hV,
    evenCumulativeRank_finrank_eq_evenGradedDim hD hN,
    oddCumulativeRank_finrank_eq_oddGradedDim hD hN]

end GradedConnection
end EllipticStabilization

/-! ### Strict growth hierarchy -/

section GrowthHierarchy
private theorem two_mul_le_two_pow_of_two_le {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt 2 m with hm | hm
    · have ihm := ih hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    · have hm1 : m = 1 := by omega
      subst hm1; norm_num

/-- Every rank sequence with exponential pointwise growth has exponential cumulative growth. -/
theorem HasExpPointwiseGrowth.hasExpCumulativeGrowth {r : ℕ → ℕ} (h : HasExpPointwiseGrowth r) :
    HasExpCumulativeGrowth r := by
  rcases h with ⟨B, n₀, hB, hr⟩
  exact ⟨B, n₀, hB, fun N ↦ (hr N).trans (apply_le_cumulativeRank r (le_refl (N + n₀)))⟩

/-- Every rank sequence with exponential cumulative growth has at least linear cumulative growth. -/
theorem HasExpCumulativeGrowth.hasLinearCumulativeGrowth {r : ℕ → ℕ}
    (h : HasExpCumulativeGrowth r) : HasLinearCumulativeGrowth r := by
  rcases h with ⟨B, N₀, hB, hcum⟩
  refine ⟨1, 2 * N₀ + 2, le_refl 1, fun N hN ↦ ?_⟩
  let m : ℕ := N - N₀
  have hm2 : 2 ≤ m := by omega
  have hNm : N = m + N₀ := by omega
  have hlin : 2 * m ≤ 2 ^ m := two_mul_le_two_pow_of_two_le hm2
  have hpow : 2 ^ m ≤ B ^ m := Nat.pow_le_pow_left hB m
  have hstep : B ^ m ≤ cumulativeRank r N := by rw [hNm]; exact hcum m
  omega

/-- Every rank sequence with at least linear cumulative growth is not elliptic. -/
theorem HasLinearCumulativeGrowth.not_isEllipticRank {r : ℕ → ℕ}
    (h : HasLinearCumulativeGrowth r) : ¬ IsEllipticRank r := by
  rcases h with ⟨C, N₀, _, hlin⟩
  rintro ⟨D, hD⟩
  let N : ℕ := max N₀ (max D (C * cumulativeRank r D + 1))
  have hstab : cumulativeRank r N = cumulativeRank r D :=
    cumulativeRank_eq_of_gt_eq_zero hD (le_trans (le_max_left D _) (le_max_right N₀ _))
  have hlow : N ≤ C * cumulativeRank r N := hlin N (le_max_left N₀ _)
  rw [hstab] at hlow
  have hgt : C * cumulativeRank r D + 1 ≤ N :=
    le_trans (le_max_right D _) (le_max_right N₀ _)
  omega

/-- Every rank sequence with at least linear cumulative growth has unbounded support. -/
theorem HasLinearCumulativeGrowth.isUnboundedRank {r : ℕ → ℕ}
    (h : HasLinearCumulativeGrowth r) : IsUnboundedRank r :=
  isUnboundedRank_iff_not_isEllipticRank.mpr h.not_isEllipticRank

end GrowthHierarchy

/-! ### Explicit separation witnesses (`squareRank`, `unitTailRank`, `binaryExpRank`) -/

section SeparationWitnesses

/-- Positive non-vacuity witness for `IsEllipticRank`: `kunnethUnit` is elliptic (supported in
degree `0`). -/
theorem isEllipticRank_kunnethUnit : IsEllipticRank kunnethUnit :=
  ⟨0, fun n hn ↦ kunnethUnit_eq_zero_of_ne_zero (by omega)⟩

/-- Negative witness for `IsUnboundedRank`: `kunnethUnit` does not have unbounded support. -/
theorem not_isUnboundedRank_kunnethUnit : ¬ IsUnboundedRank kunnethUnit :=
  isEllipticRank_iff_not_isUnboundedRank.mp isEllipticRank_kunnethUnit

/-- Negative witness for `HasLinearCumulativeGrowth`: the elliptic rank sequence `kunnethUnit`
does not have linear cumulative growth. -/
theorem not_hasLinearCumulativeGrowth_kunnethUnit : ¬ HasLinearCumulativeGrowth kunnethUnit :=
  fun h ↦ h.not_isEllipticRank isEllipticRank_kunnethUnit

/-- The square-indicator rank sequence `r_sq(n) = 1` if `n` is a perfect square and `0`
otherwise, separating `IsUnboundedRank` from `HasLinearCumulativeGrowth`. -/
@[expose] def squareRank (n : ℕ) : ℕ := if Nat.sqrt n * Nat.sqrt n = n then 1 else 0

/-- Definitional expansion of `PaperLib.squareRank`. -/
theorem squareRank_def (n : ℕ) :
    squareRank n = if Nat.sqrt n * Nat.sqrt n = n then 1 else 0 := rfl

/-- At every square degree `k * k`, `squareRank (k * k) = 1`. -/
@[simp, grind =] theorem squareRank_mul_self (k : ℕ) : squareRank (k * k) = 1 := by
  simp [squareRank, Nat.sqrt_eq]

/-- `squareRank` has unbounded support. -/
theorem isUnboundedRank_squareRank : IsUnboundedRank squareRank := fun D ↦
  ⟨(D + 1) * (D + 1), by nlinarith, by simp⟩

/-- `squareRank` is not elliptic. -/
theorem not_isEllipticRank_squareRank : ¬ IsEllipticRank squareRank :=
  isUnboundedRank_iff_not_isEllipticRank.mp isUnboundedRank_squareRank

/-- Upper bound `cumulativeRank squareRank N ≤ Nat.sqrt N + 1` for every `N : ℕ`. -/
theorem cumulativeRank_squareRank_le (N : ℕ) :
    cumulativeRank squareRank N ≤ Nat.sqrt N + 1 := by
  rw [cumulativeRank_def]
  have hsum : ∑ n ∈ Finset.range (N + 1), squareRank n =
      ((Finset.range (N + 1)).filter fun n ↦ Nat.sqrt n * Nat.sqrt n = n).card := by
    rw [Finset.card_filter]
    rfl
  rw [hsum]
  have hinj :
      ((Finset.range (N + 1)).filter fun n ↦ Nat.sqrt n * Nat.sqrt n = n).card ≤
        (Finset.range (Nat.sqrt N + 1)).card := by
    refine Finset.card_le_card_of_injOn Nat.sqrt (fun n hn ↦ ?_) (fun m hm n hn heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (Nat.lt_succ_iff.mp hn.1))
    · rw [Finset.mem_coe, Finset.mem_filter] at hm hn
      rw [← hm.2, ← hn.2, heq]
  simpa [Finset.card_range] using hinj

/-- For every `m : ℕ`, `cumulativeRank squareRank (m * m) ≤ m + 1`. -/
theorem cumulativeRank_squareRank_mul_self_le (m : ℕ) :
    cumulativeRank squareRank (m * m) ≤ m + 1 := by
  simpa [Nat.sqrt_eq] using cumulativeRank_squareRank_le (m * m)

/-- Negative witness separating `IsUnboundedRank` from `HasLinearCumulativeGrowth`: `squareRank`
has unbounded support, yet grows sublinearly (`cumulativeRank squareRank N ≤ Nat.sqrt N + 1`) and
therefore fails `HasLinearCumulativeGrowth`. -/
theorem not_hasLinearCumulativeGrowth_squareRank : ¬ HasLinearCumulativeGrowth squareRank := by
  rintro ⟨C, N₀, hC, hlin⟩
  let m : ℕ := max N₀ (C + 2)
  have hm_N₀ : N₀ ≤ m * m := le_trans (le_max_left _ _) (Nat.le_mul_self m)
  have h1 : m * m ≤ C * cumulativeRank squareRank (m * m) := hlin (m * m) hm_N₀
  have h2 : cumulativeRank squareRank (m * m) ≤ m + 1 :=
    cumulativeRank_squareRank_mul_self_le m
  have hm_C : C + 2 ≤ m := le_max_right _ _
  nlinarith

/-- The unit-tail rank sequence `r_lin(n) = 1` for `n ≥ 2` and `0` for `n < 2`. -/
@[expose] def unitTailRank (n : ℕ) : ℕ := if 2 ≤ n then 1 else 0

/-- Definitional expansion of `PaperLib.unitTailRank`. -/
theorem unitTailRank_def (n : ℕ) : unitTailRank n = if 2 ≤ n then 1 else 0 := rfl

/-- At degree `0`, `unitTailRank 0 = 0`. -/
@[simp, grind =] theorem unitTailRank_zero : unitTailRank 0 = 0 := rfl

/-- At degree `1`, `unitTailRank 1 = 0`. -/
@[simp, grind =] theorem unitTailRank_one : unitTailRank 1 = 0 := rfl

/-- At every degree `n + 2`, `unitTailRank (n + 2) = 1`. -/
@[simp, grind =] theorem unitTailRank_add_two (n : ℕ) : unitTailRank (n + 2) = 1 := by
  simp [unitTailRank]

/-- At truncation degree `0`, `cumulativeRank unitTailRank 0 = 0`. -/
theorem cumulativeRank_unitTailRank_zero : cumulativeRank unitTailRank 0 = 0 := by simp

/-- For every `N ≥ 1`, `cumulativeRank unitTailRank N = N - 1`. -/
theorem cumulativeRank_unitTailRank_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    cumulativeRank unitTailRank N = N - 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · rw [cumulativeRank_succ, ih (by omega)]
      have h2 : 2 ≤ N + 1 := by omega
      simp [unitTailRank, h2]; omega

/-- For every `N ≥ 2`, `N ≤ 2 * cumulativeRank unitTailRank N`. -/
theorem le_two_mul_cumulativeRank_unitTailRank {N : ℕ} (hN : 2 ≤ N) :
    N ≤ 2 * cumulativeRank unitTailRank N := by
  rw [cumulativeRank_unitTailRank_of_one_le (by omega)]
  omega

/-- `unitTailRank` has unbounded support. -/
theorem isUnboundedRank_unitTailRank : IsUnboundedRank unitTailRank := fun D ↦
  ⟨D + 2, by omega, by simp⟩

/-- `unitTailRank` is not elliptic. -/
theorem not_isEllipticRank_unitTailRank : ¬ IsEllipticRank unitTailRank :=
  isUnboundedRank_iff_not_isEllipticRank.mp isUnboundedRank_unitTailRank

/-- `unitTailRank` has at least linear cumulative growth (with `C = 2` and `N₀ = 2`), separating
`HasLinearCumulativeGrowth` from `HasExpCumulativeGrowth`. -/
theorem hasLinearCumulativeGrowth_unitTailRank : HasLinearCumulativeGrowth unitTailRank :=
  ⟨2, 2, by omega, fun _ hN ↦ le_two_mul_cumulativeRank_unitTailRank hN⟩

/-- `unitTailRank` does not have exponential cumulative growth. -/
theorem not_hasExpCumulativeGrowth_unitTailRank : ¬ HasExpCumulativeGrowth unitTailRank := by
  rintro ⟨B, N₀, hB, hcum⟩
  have h1 : B ^ (N₀ + 2) ≤ cumulativeRank unitTailRank (N₀ + 2 + N₀) := hcum (N₀ + 2)
  rw [cumulativeRank_unitTailRank_of_one_le (by omega)] at h1
  have h2 : 2 * (N₀ + 2) ≤ 2 ^ (N₀ + 2) := two_mul_le_two_pow_of_two_le (by omega)
  have h3 : 2 ^ (N₀ + 2) ≤ B ^ (N₀ + 2) := Nat.pow_le_pow_left hB (N₀ + 2)
  omega

/-- `unitTailRank` does not have exponential pointwise growth. -/
theorem not_hasExpPointwiseGrowth_unitTailRank : ¬ HasExpPointwiseGrowth unitTailRank :=
  fun h ↦ not_hasExpCumulativeGrowth_unitTailRank h.hasExpCumulativeGrowth

/-- The binary-power rank sequence `r_exp(n) = 2 ^ (n - 2)` for `n ≥ 2` and `0` for `n < 2`. -/
@[expose] def binaryExpRank (n : ℕ) : ℕ := if 2 ≤ n then 2 ^ (n - 2) else 0

/-- Definitional expansion of `PaperLib.binaryExpRank`. -/
theorem binaryExpRank_def (n : ℕ) : binaryExpRank n = if 2 ≤ n then 2 ^ (n - 2) else 0 := rfl

/-- At degree `0`, `binaryExpRank 0 = 0`. -/
@[simp, grind =] theorem binaryExpRank_zero : binaryExpRank 0 = 0 := rfl

/-- At degree `1`, `binaryExpRank 1 = 0`. -/
@[simp, grind =] theorem binaryExpRank_one : binaryExpRank 1 = 0 := rfl

/-- At every degree `n + 2`, `binaryExpRank (n + 2) = 2 ^ n`. -/
@[simp, grind =] theorem binaryExpRank_add_two (n : ℕ) : binaryExpRank (n + 2) = 2 ^ n := by
  simp [binaryExpRank]

/-- `binaryExpRank` has exponential pointwise growth (with `B = 2` and shift `n₀ = 2`). -/
theorem hasExpPointwiseGrowth_binaryExpRank : HasExpPointwiseGrowth binaryExpRank :=
  ⟨2, 2, le_refl 2, fun n ↦ by simp⟩

/-- `binaryExpRank` has exponential cumulative growth. -/
theorem hasExpCumulativeGrowth_binaryExpRank : HasExpCumulativeGrowth binaryExpRank :=
  hasExpPointwiseGrowth_binaryExpRank.hasExpCumulativeGrowth

/-- `binaryExpRank` has at least linear cumulative growth. -/
theorem hasLinearCumulativeGrowth_binaryExpRank : HasLinearCumulativeGrowth binaryExpRank :=
  hasExpCumulativeGrowth_binaryExpRank.hasLinearCumulativeGrowth

/-- `binaryExpRank` has unbounded support. -/
theorem isUnboundedRank_binaryExpRank : IsUnboundedRank binaryExpRank :=
  hasLinearCumulativeGrowth_binaryExpRank.isUnboundedRank

/-- `binaryExpRank` is not elliptic. -/
theorem not_isEllipticRank_binaryExpRank : ¬ IsEllipticRank binaryExpRank :=
  hasLinearCumulativeGrowth_binaryExpRank.not_isEllipticRank

/-- Exact geometric-sum formula: `cumulativeRank binaryExpRank (N + 2) = 2 ^ (N + 1) - 1` for
every `N : ℕ`. -/
theorem cumulativeRank_binaryExpRank_add_two (N : ℕ) :
    cumulativeRank binaryExpRank (N + 2) = 2 ^ (N + 1) - 1 := by
  induction N with
  | zero => simp [cumulativeRank_succ]
  | succ N ih =>
    have hstep : cumulativeRank binaryExpRank (N + 1 + 2) =
        cumulativeRank binaryExpRank (N + 2) + binaryExpRank (N + 1 + 2) :=
      cumulativeRank_succ binaryExpRank (N + 2)
    rw [hstep, ih, binaryExpRank_add_two]
    have hpos : 1 ≤ 2 ^ (N + 1) := Nat.one_le_pow (N + 1) 2 (by omega)
    have hpow : 2 ^ (N + 1 + 1) = 2 ^ (N + 1) + 2 ^ (N + 1) := by ring
    omega

private theorem mul_lt_two_pow_sub_one (C m : ℕ) :
    C * (2 * C + m + 4) < 2 ^ (2 * C + m + 3) - 1 := by
  induction m with
  | zero =>
    simp only [add_zero]
    have hC1 : C + 1 ≤ 2 ^ C := Nat.lt_two_pow_self
    have hprod : (C + 1) * (2 * C + 4) ≤ 2 ^ C * (8 * 2 ^ C) := Nat.mul_le_mul hC1 (by omega)
    have hpow : 2 ^ C * (8 * 2 ^ C) = 2 ^ (2 * C + 3) := by
      have heq : 2 * C + 3 = C + (3 + C) := by omega
      rw [heq, pow_add, pow_add]; ring
    have hexpand : (C + 1) * (2 * C + 4) = C * (2 * C + 4) + 2 * C + 4 := by ring
    omega
  | succ m ih =>
    have hC1 : C + 1 ≤ 2 ^ (2 * C + m + 3) :=
      Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow : 2 ^ (2 * C + (m + 1) + 3) = 2 ^ (2 * C + m + 3) + 2 ^ (2 * C + m + 3) := by
      have heq : 2 * C + (m + 1) + 3 = (2 * C + m + 3) + 1 := by omega
      rw [heq]; ring
    have hmul : C * (2 * C + (m + 1) + 4) = C * (2 * C + m + 4) + C := by ring
    omega

/-- Superlinear dominance of `binaryExpRank`: for every linear multiplier `C : ℕ`, there exists a
threshold `N₀` such that `C * N < cumulativeRank binaryExpRank N` for all `N ≥ N₀`. -/
theorem exists_mul_lt_cumulativeRank_binaryExpRank (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * N < cumulativeRank binaryExpRank N := by
  refine ⟨2 * C + 4, fun N hN ↦ ?_⟩
  let m : ℕ := N - (2 * C + 4)
  have hN_eq : N = (2 * C + m + 2) + 2 := by omega
  rw [hN_eq, cumulativeRank_binaryExpRank_add_two]
  simpa only [show 2 * C + m + 2 + 2 = 2 * C + m + 4 by omega,
    show 2 * C + m + 2 + 1 = 2 * C + m + 3 by omega] using mul_lt_two_pow_sub_one C m

end SeparationWitnesses

/-! ### Cumulative Halperin parity inequality and standard Sullivan generator-rank examples -/

section CumulativeParityAndStandardExamples

/-- Cumulative parity bound above an elliptic generator degree bound `D`: if `r n = 0` for all
`n > D` and `evenCumulativeRank r D ≤ oddCumulativeRank r D`, then
`evenCumulativeRank r N ≤ oddCumulativeRank r N` for every `N ≥ D`. -/
theorem evenCumulativeRank_le_oddCumulativeRank_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ}
    (hD : ∀ n > D, r n = 0) (hle : evenCumulativeRank r D ≤ oddCumulativeRank r D)
    {N : ℕ} (hN : D ≤ N) :
    evenCumulativeRank r N ≤ oddCumulativeRank r N := by
  rw [evenCumulativeRank_eq_of_gt_eq_zero hD hN, oddCumulativeRank_eq_of_gt_eq_zero hD hN]
  exact hle

/-- Cumulative Euler-positivity equality criterion above an elliptic generator degree bound `D`:
if `r n = 0` for all `n > D` and `evenCumulativeRank r D = oddCumulativeRank r D ↔ 0 < χ`, then
`evenCumulativeRank r N = oddCumulativeRank r N ↔ 0 < χ` for every `N ≥ D`. -/
theorem evenCumulativeRank_eq_oddCumulativeRank_iff_of_gt_eq_zero {r : ℕ → ℕ} {D : ℕ} {χ : ℤ}
    (hD : ∀ n > D, r n = 0) (heq : evenCumulativeRank r D = oddCumulativeRank r D ↔ 0 < χ)
    {N : ℕ} (hN : D ≤ N) :
    evenCumulativeRank r N = oddCumulativeRank r N ↔ 0 < χ := by
  rw [evenCumulativeRank_eq_of_gt_eq_zero hD hN, oddCumulativeRank_eq_of_gt_eq_zero hD hN]
  exact heq

/-- **Halperin cumulative parity bound (`thm:homotopy_growth_dichotomy`(6)).** For any rank sequence
`r_seq : ℕ → ℕ` supported in degrees `≤ D` with `evenCumulativeRank r_seq D = p` and
`oddCumulativeRank r_seq D = r + k` governed by a pure elliptic Halperin polynomial relation
`P₀ * ∏ i, (1 - X ^ (2 * a i)) = ∏ j, (1 - X ^ (2 * b j))`, `evenCumulativeRank r_seq N ≤
oddCumulativeRank r_seq N` holds for every `N ≥ D`. -/
theorem halperin_evenCumulativeRank_le_oddCumulativeRank {P₀ : Polynomial ℤ} {p r k D : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} {r_seq : ℕ → ℕ}
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j)))
    (hD : ∀ n > D, r_seq n = 0)
    (hev : evenCumulativeRank r_seq D = p)
    (hodd : oddCumulativeRank r_seq D = r + k)
    {N : ℕ} (hN : D ≤ N) :
    evenCumulativeRank r_seq N ≤ oddCumulativeRank r_seq N := by
  have hpq := (halperin_parity_and_euler_inequalities (fun _ : Fin k ↦ 0)
    hnonneg h0 ha hb hrel).1
  exact evenCumulativeRank_le_oddCumulativeRank_of_gt_eq_zero hD (by omega) hN

/-- **Halperin cumulative parity equality criterion (`thm:homotopy_growth_dichotomy`(6)).** Under
the hypotheses of `halperin_evenCumulativeRank_le_oddCumulativeRank`, equality
`evenCumulativeRank r_seq N = oddCumulativeRank r_seq N` holds for `N ≥ D` if and only if the
cohomological Euler characteristic `(P₀ * ∏ l, (1 + X ^ (2 * c l + 1))).eval (-1)` is strictly
positive. -/
theorem halperin_evenCumulativeRank_eq_oddCumulativeRank_iff {P₀ : Polynomial ℤ} {p r k D : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} (c : Fin k → ℕ) {r_seq : ℕ → ℕ}
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j)))
    (hD : ∀ n > D, r_seq n = 0)
    (hev : evenCumulativeRank r_seq D = p)
    (hodd : oddCumulativeRank r_seq D = r + k)
    {N : ℕ} (hN : D ≤ N) :
    evenCumulativeRank r_seq N = oddCumulativeRank r_seq N ↔
      0 < (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) := by
  have htfae := halperin_pos_euler_tfae c hnonneg h0 ha hb hrel
  have heq : evenCumulativeRank r_seq D = oddCumulativeRank r_seq D ↔
      0 < (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1) := by
    rw [hev, hodd]
    exact htfae.out 4 1
  exact evenCumulativeRank_eq_oddCumulativeRank_iff_of_gt_eq_zero hD heq hN

private theorem sum_range_card_filter_eq {α : Type*} [Fintype α] {D : ℕ} (g : α → ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ x, P (g x)) (hg : ∀ x, g x ≤ D) :
    ∑ n ∈ (Finset.range (D + 1)).filter P,
      (Finset.univ.filter fun x : α ↦ g x = n).card = Fintype.card α := by
  classical
  have hdisj : ((Finset.range (D + 1)).filter P : Set ℕ).PairwiseDisjoint
      (fun n ↦ Finset.univ.filter fun x : α ↦ g x = n) := by
    intro m _ n _ hmn
    refine Finset.disjoint_left.mpr fun x hxm hxn ↦ hmn ?_
    rw [← (Finset.mem_filter.mp hxm).2, ← (Finset.mem_filter.mp hxn).2]
  rw [← Finset.card_biUnion hdisj]
  have huniv : ((Finset.range (D + 1)).filter P).biUnion
      (fun n ↦ Finset.univ.filter fun x : α ↦ g x = n) = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g x, ⟨Nat.lt_succ_of_le (hg x), hP x⟩, rfl⟩⟩
  rw [huniv, Finset.card_univ]

/-- **Concrete generator-space Halperin cumulative parity theorem**
(`thm:homotopy_growth_dichotomy`(6)).
For the graded generating space `InternalGrading.finsupp K deg` over a division ring `K` on `p` even
generators of degrees `2 * a i ≤ D`, `r` odd relation generators of degrees `2 * d_odd j + 1 ≤ D`,
and `k` closed odd exterior generators of degrees `2 * c l + 1 ≤ D` governed by Halperin's base
polynomial relation, its degreewise `finrank` sequence satisfies `evenCumulativeRank = p ≤ r + k =
oddCumulativeRank` for all `N ≥ D`, with equality iff the Euler characteristic is positive. -/
theorem halperin_finsupp_evenCumulativeRank_le_and_eq_iff (K : Type*) [DivisionRing K]
    {P₀ : Polynomial ℤ} {p r k D : ℕ}
    {a : Fin p → ℕ} {b : Fin r → ℕ} {d_odd : Fin r → ℕ} (c : Fin k → ℕ)
    (hnonneg : ∀ n, 0 ≤ P₀.coeff n) (h0 : P₀.coeff 0 = 1)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hrel : P₀ * ∏ i : Fin p, (1 - Polynomial.X ^ (2 * a i)) =
      ∏ j : Fin r, (1 - Polynomial.X ^ (2 * b j)))
    (haD : ∀ i, 2 * a i ≤ D) (hdD : ∀ j, 2 * d_odd j + 1 ≤ D) (hcD : ∀ l, 2 * c l + 1 ≤ D)
    {N : ℕ} (hN : D ≤ N) :
    let deg : Fin p ⊕ Fin r ⊕ Fin k → ℤ :=
      Sum.elim (fun i ↦ (2 * (a i : ℤ)))
        (Sum.elim (fun j ↦ (2 * (d_odd j : ℤ) + 1)) (fun l ↦ (2 * (c l : ℤ) + 1)))
    let r_seq : ℕ → ℕ := fun n ↦ Module.finrank K ((InternalGrading.finsupp K deg).piece (n : ℤ))
    evenCumulativeRank r_seq N = p ∧
      oddCumulativeRank r_seq N = r + k ∧
      evenCumulativeRank r_seq N ≤ oddCumulativeRank r_seq N ∧
      (evenCumulativeRank r_seq N = oddCumulativeRank r_seq N ↔
        0 < (P₀ * ∏ l : Fin k, (1 + Polynomial.X ^ (2 * c l + 1))).eval (-1)) := by
  intro deg r_seq
  classical
  let g_nat : Fin p ⊕ Fin r ⊕ Fin k → ℕ :=
    Sum.elim (fun i ↦ 2 * a i) (Sum.elim (fun j ↦ 2 * d_odd j + 1) (fun l ↦ 2 * c l + 1))
  have hdeg_eq : ∀ x, deg x = (g_nat x : ℤ) := by
    rintro (i | j | l) <;> simp [deg, g_nat]
  have hr_eq : ∀ n : ℕ, r_seq n = (Finset.univ.filter fun x ↦ g_nat x = n).card := by
    intro n
    dsimp only [r_seq]
    rw [Module.finrank_eq_nat_card_basis (InternalGrading.finsuppPieceBasis K deg (n : ℤ))]
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp [hdeg_eq x]
  have hgD : ∀ x, g_nat x ≤ D := by
    rintro (i | j | l)
    · exact haD i
    · exact hdD j
    · exact hcD l
  have hD : ∀ n > D, r_seq n = 0 := by
    intro n hn
    rw [hr_eq n, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hgx
    have := hgD x
    omega
  have hevD : evenCumulativeRank r_seq D = p := by
    rw [evenCumulativeRank_def]
    have hcard : ∀ n ∈ (Finset.range (D + 1)).filter Even,
        r_seq n = (Finset.univ.filter fun i : Fin p ↦ 2 * a i = n).card := by
      intro n hn
      have hev_n : Even n := (Finset.mem_filter.mp hn).2
      rw [hr_eq n]
      refine Finset.card_bij (fun x hx ↦ match x with
        | Sum.inl i => i
        | Sum.inr (Sum.inl j) =>
          absurd (by simpa [g_nat] using (Finset.mem_filter.mp hx).2 : 2 * d_odd j + 1 = n)
            (fun h ↦ Nat.not_even_iff_odd.mpr ⟨d_odd j, rfl⟩ (h ▸ hev_n))
        | Sum.inr (Sum.inr l) =>
          absurd (by simpa [g_nat] using (Finset.mem_filter.mp hx).2 : 2 * c l + 1 = n)
            (fun h ↦ Nat.not_even_iff_odd.mpr ⟨c l, rfl⟩ (h ▸ hev_n)))
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun i hi ↦ ?_)
      · rcases x with i | j | l
        · simpa [g_nat] using hx
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨d_odd j, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx).2 : 2 * d_odd j + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨c l, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx).2 : 2 * c l + 1 = n) ▸ hev_n)
      · rcases x₁ with i₁ | j₁ | l₁ <;> rcases x₂ with i₂ | j₂ | l₂
        · exact congrArg Sum.inl h
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨d_odd j₂, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₂).2 : 2 * d_odd j₂ + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨c l₂, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₂).2 : 2 * c l₂ + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨d_odd j₁, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₁).2 : 2 * d_odd j₁ + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨d_odd j₁, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₁).2 : 2 * d_odd j₁ + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨d_odd j₁, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₁).2 : 2 * d_odd j₁ + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨c l₁, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₁).2 : 2 * c l₁ + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨c l₁, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₁).2 : 2 * c l₁ + 1 = n) ▸ hev_n)
        · exfalso
          exact Nat.not_even_iff_odd.mpr ⟨c l₁, rfl⟩
            ((by simpa [g_nat] using (Finset.mem_filter.mp hx₁).2 : 2 * c l₁ + 1 = n) ▸ hev_n)
      · exact ⟨Sum.inl i, by simpa [g_nat] using hi, rfl⟩
    rw [Finset.sum_congr rfl hcard,
      sum_range_card_filter_eq (fun i : Fin p ↦ 2 * a i) Even (fun i ↦ ⟨a i, by ring⟩) haD,
      Fintype.card_fin]
  have hoddD : oddCumulativeRank r_seq D = r + k := by
    have htot : cumulativeRank r_seq D = p + (r + k) := by
      rw [cumulativeRank_def]
      have hfilt : Finset.range (D + 1) = (Finset.range (D + 1)).filter (fun _ ↦ True) := by simp
      rw [hfilt]
      simp_rw [hr_eq]
      rw [sum_range_card_filter_eq g_nat (fun _ ↦ True) (fun _ ↦ trivial) hgD]
      simp [Fintype.card_sum]
    have hadd := evenCumulativeRank_add_oddCumulativeRank r_seq D
    omega
  have hevN : evenCumulativeRank r_seq N = p :=
    (evenCumulativeRank_eq_of_gt_eq_zero hD hN).trans hevD
  have hoddN : oddCumulativeRank r_seq N = r + k :=
    (oddCumulativeRank_eq_of_gt_eq_zero hD hN).trans hoddD
  exact ⟨hevN, hoddN,
    halperin_evenCumulativeRank_le_oddCumulativeRank hnonneg h0 ha hb hrel hD hevD hoddD hN,
    halperin_evenCumulativeRank_eq_oddCumulativeRank_iff c hnonneg h0 ha hb hrel hD hevD hoddD hN⟩

private theorem finrank_finsupp_unit_nat (R : Type*) [CommRing R] [Nontrivial R] (d n : ℕ) :
    Module.finrank R ((InternalGrading.finsupp R (fun _ : Unit ↦ (d : ℤ))).piece (n : ℤ)) =
      if n = d then 1 else 0 := by
  rw [Module.finrank_eq_nat_card_basis
    (InternalGrading.finsuppPieceBasis R (fun _ : Unit ↦ (d : ℤ)) (n : ℤ))]
  split_ifs with h
  · subst h
    have : Unique { i : Unit // (n : ℤ) = (n : ℤ) } :=
      { default := ⟨(), rfl⟩, uniq := fun ⟨u, _⟩ ↦ by cases u; rfl }
    simp
  · have : IsEmpty { i : Unit // (d : ℤ) = (n : ℤ) } := ⟨fun ⟨_, hp⟩ ↦ h (by omega)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem finrank_prod_finsupp_unit_nat (R : Type*) [CommRing R] [Nontrivial R]
    (d₁ d₂ : ℤ) {a b : ℕ} (ha : d₁ = (a : ℤ)) (hb : d₂ = (b : ℤ)) (n : ℕ) :
    Module.finrank R
      (((InternalGrading.finsupp R (fun _ : Unit ↦ d₁)).prod
        (InternalGrading.finsupp R (fun _ : Unit ↦ d₂))).piece (n : ℤ)) =
      (if n = a then 1 else 0) + (if n = b then 1 else 0) := by
  subst ha hb
  have : Module.Free R ((InternalGrading.finsupp R (fun _ : Unit ↦ (a : ℤ))).piece (n : ℤ)) :=
    Module.Free.of_basis (InternalGrading.finsuppPieceBasis R (fun _ : Unit ↦ (a : ℤ)) (n : ℤ))
  have : Module.Finite R ((InternalGrading.finsupp R (fun _ : Unit ↦ (a : ℤ))).piece (n : ℤ)) :=
    Module.Finite.of_basis (InternalGrading.finsuppPieceBasis R (fun _ : Unit ↦ (a : ℤ)) (n : ℤ))
  have : Module.Free R ((InternalGrading.finsupp R (fun _ : Unit ↦ (b : ℤ))).piece (n : ℤ)) :=
    Module.Free.of_basis (InternalGrading.finsuppPieceBasis R (fun _ : Unit ↦ (b : ℤ)) (n : ℤ))
  have : Module.Finite R ((InternalGrading.finsupp R (fun _ : Unit ↦ (b : ℤ))).piece (n : ℤ)) :=
    Module.Finite.of_basis (InternalGrading.finsuppPieceBasis R (fun _ : Unit ↦ (b : ℤ)) (n : ℤ))
  rw [InternalGrading.prod_piece, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    finrank_finsupp_unit_nat, finrank_finsupp_unit_nat]

private theorem evenCumulativeRank_ite_single {d N : ℕ} (hd : d ≤ N) :
    evenCumulativeRank (fun n ↦ if n = d then 1 else 0) N = if Even d then 1 else 0 := by
  rw [evenCumulativeRank_def]
  by_cases hev : Even d
  · rw [Finset.sum_eq_single d]
    · simp [hev]
    · intro n _ hnd; simp [hnd]
    · intro hd_not_mem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hev⟩) hd_not_mem
  · rw [Finset.sum_eq_zero]
    · simp [hev]
    · intro n hn
      have hne : n ≠ d := fun h ↦ hev (h ▸ (Finset.mem_filter.mp hn).2)
      simp [hne]

private theorem oddCumulativeRank_ite_single {d N : ℕ} (hd : d ≤ N) :
    oddCumulativeRank (fun n ↦ if n = d then 1 else 0) N = if Odd d then 1 else 0 := by
  rw [oddCumulativeRank_def]
  by_cases hodd : Odd d
  · rw [Finset.sum_eq_single d]
    · simp [hodd]
    · intro n _ hnd; simp [hnd]
    · intro hd_not_mem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd⟩) hd_not_mem
  · rw [Finset.sum_eq_zero]
    · simp [hodd]
    · intro n hn
      have hne : n ≠ d := fun h ↦ hodd (h ▸ (Finset.mem_filter.mp hn).2)
      simp [hne]

section StandardGradingRanks
variable (R : Type*) [CommRing R] [Nontrivial R]
private theorem finrank_oddSphereGrading_eq (m : ℕ) :
    (fun n : ℕ ↦ Module.finrank R ((SignedSym.oddSphereGrading R m).piece (n : ℤ))) =
      fun n ↦ if n = 2 * m + 1 then 1 else 0 := by
  ext n
  rw [SignedSym.oddSphereGrading_def]
  exact (show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by omega) ▸
    finrank_finsupp_unit_nat R (2 * m + 1) n

private theorem finrank_evenSphereGrading_eq {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦ Module.finrank R
        (((SignedSym.evenSphereEvenGrading R m).prod
          (SignedSym.evenSphereOddGrading R m)).piece (n : ℤ))) =
      (fun n ↦ if n = 2 * m then 1 else 0) + (fun n ↦ if n = 4 * m - 1 then 1 else 0) :=
  funext fun n ↦
    finrank_prod_finsupp_unit_nat R (2 * (m : ℤ)) (4 * (m : ℤ) - 1) (by omega) (by omega) n

private theorem finrank_complexProjGrading_eq (n : ℕ) :
    (fun k : ℕ ↦ Module.finrank R
        (((SignedSym.complexProjEvenGrading R).prod
          (SignedSym.complexProjOddGrading R n)).piece (k : ℤ))) =
      (fun k ↦ if k = 2 then 1 else 0) + (fun k ↦ if k = 2 * n + 1 then 1 else 0) :=
  funext fun k ↦
    finrank_prod_finsupp_unit_nat R 2 (2 * (n : ℤ) + 1) (by omega) (by omega) k

private theorem finrank_infiniteComplexProjGrading_eq :
    (fun n : ℕ ↦ Module.finrank R ((SignedSym.infiniteComplexProjGrading R).piece (n : ℤ))) =
      fun n ↦ if n = 2 then 1 else 0 := by
  ext n
  rw [SignedSym.infiniteComplexProjGrading_def]
  exact finrank_finsupp_unit_nat R 2 n

/-- Generator-rank sequence of `oddSphereGrading R m` over a nontrivial commutative ring `R`:
even cumulative rank vanishes for all `N ≥ 2 * m + 1`. -/
theorem evenCumulativeRank_oddSphereGrading {m N : ℕ} (hN : 2 * m + 1 ≤ N) :
    evenCumulativeRank
      (fun n ↦ Module.finrank R ((SignedSym.oddSphereGrading R m).piece (n : ℤ))) N = 0 := by
  rw [finrank_oddSphereGrading_eq R m, evenCumulativeRank_ite_single hN]
  simp [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩]

/-- Generator-rank sequence of `oddSphereGrading R m`: odd cumulative rank equals `1` for all
`N ≥ 2 * m + 1`. -/
theorem oddCumulativeRank_oddSphereGrading {m N : ℕ} (hN : 2 * m + 1 ≤ N) :
    oddCumulativeRank
      (fun n ↦ Module.finrank R ((SignedSym.oddSphereGrading R m).piece (n : ℤ))) N = 1 := by
  rw [finrank_oddSphereGrading_eq R m, oddCumulativeRank_ite_single hN]
  simp [show Odd (2 * m + 1) from ⟨m, rfl⟩]

/-- Strict cumulative parity inequality `0 < 1` on `oddSphereGrading R m` (where `χ(S^(2m+1)) = 0`)
for every `N ≥ 2 * m + 1`. -/
theorem evenCumulativeRank_lt_oddCumulativeRank_oddSphereGrading {m N : ℕ} (hN : 2 * m + 1 ≤ N) :
    evenCumulativeRank
      (fun n ↦ Module.finrank R ((SignedSym.oddSphereGrading R m).piece (n : ℤ))) N <
      oddCumulativeRank
        (fun n ↦ Module.finrank R ((SignedSym.oddSphereGrading R m).piece (n : ℤ))) N := by
  rw [evenCumulativeRank_oddSphereGrading R hN, oddCumulativeRank_oddSphereGrading R hN]
  exact Nat.zero_lt_one

/-- Generator-rank sequence of the even-sphere minimal Sullivan model (`1 ≤ m`): even cumulative
rank equals `1` for all `N ≥ 4 * m - 1`. -/
theorem evenCumulativeRank_evenSphereGrading {m N : ℕ} (hm : 1 ≤ m) (hN : 4 * m - 1 ≤ N) :
    evenCumulativeRank
      (fun n ↦ Module.finrank R
        (((SignedSym.evenSphereEvenGrading R m).prod
          (SignedSym.evenSphereOddGrading R m)).piece (n : ℤ))) N = 1 := by
  rw [finrank_evenSphereGrading_eq R hm, evenCumulativeRank_add,
    evenCumulativeRank_ite_single (by omega), evenCumulativeRank_ite_single hN]
  simp [show Even (2 * m) from ⟨m, by ring⟩,
    Nat.not_even_iff_odd.mpr (⟨2 * m - 1, by omega⟩ : Odd (4 * m - 1))]

/-- Generator-rank sequence of the even-sphere minimal Sullivan model (`1 ≤ m`): odd cumulative
rank equals `1` for all `N ≥ 4 * m - 1`. -/
theorem oddCumulativeRank_evenSphereGrading {m N : ℕ} (hm : 1 ≤ m) (hN : 4 * m - 1 ≤ N) :
    oddCumulativeRank
      (fun n ↦ Module.finrank R
        (((SignedSym.evenSphereEvenGrading R m).prod
          (SignedSym.evenSphereOddGrading R m)).piece (n : ℤ))) N = 1 := by
  rw [finrank_evenSphereGrading_eq R hm, oddCumulativeRank_add,
    oddCumulativeRank_ite_single (by omega), oddCumulativeRank_ite_single hN]
  simp [Nat.not_odd_iff_even.mpr (⟨m, by ring⟩ : Even (2 * m)),
    show Odd (4 * m - 1) from ⟨2 * m - 1, by omega⟩]

/-- Cumulative parity equality `1 = 1` on `S^(2m)` (`1 ≤ m`, where `χ(S^(2m)) = 2 > 0`) for every
`N ≥ 4 * m - 1`. -/
theorem evenCumulativeRank_eq_oddCumulativeRank_evenSphereGrading {m N : ℕ}
    (hm : 1 ≤ m) (hN : 4 * m - 1 ≤ N) :
    evenCumulativeRank
      (fun n ↦ Module.finrank R
        (((SignedSym.evenSphereEvenGrading R m).prod
          (SignedSym.evenSphereOddGrading R m)).piece (n : ℤ))) N =
      oddCumulativeRank
        (fun n ↦ Module.finrank R
          (((SignedSym.evenSphereEvenGrading R m).prod
            (SignedSym.evenSphereOddGrading R m)).piece (n : ℤ))) N := by
  rw [evenCumulativeRank_evenSphereGrading R hm hN, oddCumulativeRank_evenSphereGrading R hm hN]

/-- Generator-rank sequence of the `ℂP^n` minimal Sullivan model (`1 ≤ n`): even cumulative rank
equals `1` for all `N ≥ 2 * n + 1`. -/
theorem evenCumulativeRank_complexProjGrading {n N : ℕ} (hn : 1 ≤ n) (hN : 2 * n + 1 ≤ N) :
    evenCumulativeRank
      (fun k ↦ Module.finrank R
        (((SignedSym.complexProjEvenGrading R).prod
          (SignedSym.complexProjOddGrading R n)).piece (k : ℤ))) N = 1 := by
  rw [finrank_complexProjGrading_eq R n, evenCumulativeRank_add,
    evenCumulativeRank_ite_single (by omega), evenCumulativeRank_ite_single hN]
  simp [show Even 2 from ⟨1, rfl⟩, Nat.not_even_iff_odd.mpr (⟨n, rfl⟩ : Odd (2 * n + 1))]

/-- Generator-rank sequence of the `ℂP^n` minimal Sullivan model (`1 ≤ n`): odd cumulative rank
equals `1` for all `N ≥ 2 * n + 1`. -/
theorem oddCumulativeRank_complexProjGrading {n N : ℕ} (hn : 1 ≤ n) (hN : 2 * n + 1 ≤ N) :
    oddCumulativeRank
      (fun k ↦ Module.finrank R
        (((SignedSym.complexProjEvenGrading R).prod
          (SignedSym.complexProjOddGrading R n)).piece (k : ℤ))) N = 1 := by
  rw [finrank_complexProjGrading_eq R n, oddCumulativeRank_add,
    oddCumulativeRank_ite_single (by omega), oddCumulativeRank_ite_single hN]
  simp [show ¬ Odd 2 by decide, show Odd (2 * n + 1) from ⟨n, rfl⟩]

/-- Cumulative parity equality `1 = 1` on `ℂP^n` (`1 ≤ n`, where `χ(ℂP^n) = n + 1 > 0`) for every
`N ≥ 2 * n + 1`. -/
theorem evenCumulativeRank_eq_oddCumulativeRank_complexProjGrading {n N : ℕ}
    (hn : 1 ≤ n) (hN : 2 * n + 1 ≤ N) :
    evenCumulativeRank
      (fun k ↦ Module.finrank R
        (((SignedSym.complexProjEvenGrading R).prod
          (SignedSym.complexProjOddGrading R n)).piece (k : ℤ))) N =
      oddCumulativeRank
        (fun k ↦ Module.finrank R
          (((SignedSym.complexProjEvenGrading R).prod
            (SignedSym.complexProjOddGrading R n)).piece (k : ℤ))) N := by
  rw [evenCumulativeRank_complexProjGrading R hn hN, oddCumulativeRank_complexProjGrading R hn hN]

/-- Contrast on `ℂP^∞` (`infiniteComplexProjGrading R`, whose cohomology `R[x_2]` is
infinite-dimensional): for every `N ≥ 2`, `evenCumulativeRank = 1`. -/
theorem evenCumulativeRank_infiniteComplexProjGrading {N : ℕ} (hN : 2 ≤ N) :
    evenCumulativeRank
      (fun n ↦ Module.finrank R ((SignedSym.infiniteComplexProjGrading R).piece (n : ℤ))) N =
      1 := by
  rw [finrank_infiniteComplexProjGrading_eq R, evenCumulativeRank_ite_single hN]
  simp [show Even 2 from ⟨1, rfl⟩]

/-- Contrast on `ℂP^∞` (`infiniteComplexProjGrading R`): for every `N : ℕ`,
`oddCumulativeRank = 0`. -/
@[simp] theorem oddCumulativeRank_infiniteComplexProjGrading (N : ℕ) :
    oddCumulativeRank
      (fun n ↦ Module.finrank R ((SignedSym.infiniteComplexProjGrading R).piece (n : ℤ))) N =
      0 := by
  rw [finrank_infiniteComplexProjGrading_eq R, oddCumulativeRank_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hne : n ≠ 2 := fun h ↦ absurd (h ▸ (Finset.mem_filter.mp hn).2 : Odd 2) (by decide)
  simp [hne]

/-- Sharpness of finite-dimensionality of cohomology for the Halperin parity inequality: on
`infiniteComplexProjGrading R` (`ℂP^∞`), `oddCumulativeRank < evenCumulativeRank` (`0 < 1`) for
every `N ≥ 2`. -/
theorem oddCumulativeRank_lt_evenCumulativeRank_infiniteComplexProjGrading {N : ℕ} (hN : 2 ≤ N) :
    oddCumulativeRank
      (fun n ↦ Module.finrank R ((SignedSym.infiniteComplexProjGrading R).piece (n : ℤ))) N <
      evenCumulativeRank
        (fun n ↦ Module.finrank R ((SignedSym.infiniteComplexProjGrading R).piece (n : ℤ))) N := by
  rw [oddCumulativeRank_infiniteComplexProjGrading R N,
    evenCumulativeRank_infiniteComplexProjGrading R hN]
  exact Nat.zero_lt_one

end StandardGradingRanks
end CumulativeParityAndStandardExamples

end PaperLib
