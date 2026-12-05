module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Knot Vectors, Knot Regularity, and B-Spline Derivative-Jump Support

Reusable theory of univariate B-spline knot vectors with multiplicities, active span indices,
piecewise polynomial Cox–de Boor representations on knot-free open spans, sharp endpoint root
multiplicities, and exact active support of derivative jumps at interior knots:

1. **Knot vectors (`BSpline.KnotVector`)**: breakpoints with multiplicities, admissibility
   (`IsAdmissible`), open/clamped regularity (`IsOpen`), total knots, basis count, regularity
   `α_i = k - r_i`, cumulative/preceding multiplicities, canonical expansion `expandedKnot`,
   and knot-span partition of `paramInterval`.
2. **Active span indices (`BSpline.activeSpanIndices`)**: localization of nonvanishing degree-`p`
   Cox–de Boor B-splines on `[τ q, τ (q + 1))` to `Finset.Icc (q - p) q`.
3. **Piecewise polynomial representation & divisibility (`BSpline.basisPoly`)**: polynomial
   Cox–de Boor recursion agreeing with `BSpline.basis` on knot-free `(a, b)`, degree bound `≤ p`,
   sharp endpoint divisibility via `knotCountIn`, and analytic derivative vanishing.
4. **Active derivative-jump support (`BSpline.KnotVector.activeJumpIndices`)**: one-sided `m`-th
   derivatives `leftDerivAt`, `rightDerivAt`, jump `derivJumpAt`, cardinality/bandwidth `α_i + 2`,
   and vanishing of derivatives and jumps of order `m ≤ α_i + 1` outside `activeJumpIndices`.
5. **Non-vacuity & sharpness witnesses**: two-span cubic (`k = 3`) open knot vectors for
   `α = 0, 1, 2`, nonzero extremal jumps proving bandwidth sharpness, and negative witnesses.

## Main declarations
* `BSpline.KnotVector`, `IsAdmissible`, `IsOpen`, `totalKnots`, `numBasis`, `knotRegularity`,
  `cumMult`, `prevCumMult`, `expandedKnot`, `expandedKnot_monotone`, `expandedKnot_eq_knot_iff`,
  `expandedKnot_le_knot_iff`, `knot_le_expandedKnot_iff`, `iUnion_knotSpan_eq_paramInterval`
* `BSpline.activeSpanIndices`, `BSpline.mem_activeSpanIndices_of_basis_ne_zero`
* `BSpline.basisPoly`, `BSpline.basis_eq_eval_basisPoly`, `BSpline.basisPoly_eq_zero_of_le_left`,
  `BSpline.basisPoly_eq_zero_of_right_le`, `BSpline.natDegree_basisPoly_le`, `BSpline.knotCountIn`,
  `BSpline.X_sub_C_pow_dvd_basisPoly_right`, `BSpline.X_sub_C_pow_dvd_basisPoly_left`,
  `BSpline.iteratedDeriv_eval_eq_zero_of_X_sub_C_pow_dvd`
* `BSpline.KnotVector.activeJumpIndices`, `card_activeJumpIndices_le`, `card_activeJumpIndices`,
  `natAbs_sub_le_of_mem_activeJumpIndices`, `leftDerivAt`, `rightDerivAt`, `derivJumpAt`,
  `leftDerivAt_eq_zero_of_notMem_activeJumpIndices`,
  `rightDerivAt_eq_zero_of_notMem_activeJumpIndices`,
  `derivJumpAt_eq_zero_of_notMem_activeJumpIndices`
* `cubicTwoSpan`, `isOpen_cubicTwoSpan`, `activeJumpIndices_cubicTwoSpan`,
  `exists_cubic_c2_jump_sharpness`, `exists_cubic_c0_jump_sharpness`,
  `not_isAdmissible_cubicTwoSpan_zero`, `isAdmissible_and_not_isOpen_cubicTwoSpan_four`
-/

@[expose] public section

namespace BSpline

/-! ### 1. Knot Vectors with Breakpoints, Multiplicities, and Canonical Expansion -/

/-- A univariate B-spline knot vector specified by `numIntervals + 1` breakpoints `knot`,
corresponding knot multiplicities `mult`, and polynomial degree `degree`. -/
structure KnotVector where
  /-- Number of knot intervals `m` between the `m + 1` breakpoints. -/
  numIntervals : ℕ
  /-- Breakpoint coordinates `t_0, ..., t_m`. -/
  knot : Fin (numIntervals + 1) → ℝ
  /-- Multiplicity `r_i` of each breakpoint `t_i`. -/
  mult : Fin (numIntervals + 1) → ℕ
  /-- Polynomial degree `p` of the associated B-spline basis. -/
  degree : ℕ

namespace KnotVector

/-- Admissibility of a knot vector: at least one knot interval, strictly increasing breakpoints,
and multiplicities `1 ≤ r_i ≤ degree + 1`. -/
def IsAdmissible (Ξ : KnotVector) : Prop :=
  0 < Ξ.numIntervals ∧ StrictMono Ξ.knot ∧ (∀ i, 0 < Ξ.mult i) ∧
    (∀ i, Ξ.mult i ≤ Ξ.degree + 1)

theorem isAdmissible_def (Ξ : KnotVector) :
    Ξ.IsAdmissible = (0 < Ξ.numIntervals ∧ StrictMono Ξ.knot ∧ (∀ i, 0 < Ξ.mult i) ∧
      (∀ i, Ξ.mult i ≤ Ξ.degree + 1)) := rfl

@[simp, grind =] theorem isAdmissible_iff (Ξ : KnotVector) :
    Ξ.IsAdmissible ↔ 0 < Ξ.numIntervals ∧ StrictMono Ξ.knot ∧ (∀ i, 0 < Ξ.mult i) ∧
      (∀ i, Ξ.mult i ≤ Ξ.degree + 1) := Iff.rfl

theorem IsAdmissible.numIntervals_pos {Ξ : KnotVector} (h : Ξ.IsAdmissible) :
    0 < Ξ.numIntervals := h.1

theorem IsAdmissible.strictMono_knot {Ξ : KnotVector} (h : Ξ.IsAdmissible) :
    StrictMono Ξ.knot := h.2.1

theorem IsAdmissible.mult_pos {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    (i : Fin (Ξ.numIntervals + 1)) : 0 < Ξ.mult i := h.2.2.1 i

theorem IsAdmissible.mult_le {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    (i : Fin (Ξ.numIntervals + 1)) : Ξ.mult i ≤ Ξ.degree + 1 := h.2.2.2 i

/-- An open (clamped) knot vector is admissible with boundary multiplicities `degree + 1` and
interior multiplicities at most `degree`. -/
def IsOpen (Ξ : KnotVector) : Prop :=
  Ξ.IsAdmissible ∧ Ξ.mult 0 = Ξ.degree + 1 ∧
    Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1 ∧
    (∀ i : Fin (Ξ.numIntervals + 1), 0 < i.val → i.val < Ξ.numIntervals → Ξ.mult i ≤ Ξ.degree)

theorem isOpen_def (Ξ : KnotVector) :
    Ξ.IsOpen = (Ξ.IsAdmissible ∧ Ξ.mult 0 = Ξ.degree + 1 ∧
      Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1 ∧
      (∀ i : Fin (Ξ.numIntervals + 1), 0 < i.val → i.val < Ξ.numIntervals →
        Ξ.mult i ≤ Ξ.degree)) := rfl

@[grind =] theorem isOpen_iff (Ξ : KnotVector) :
    Ξ.IsOpen ↔ Ξ.IsAdmissible ∧ Ξ.mult 0 = Ξ.degree + 1 ∧
      Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1 ∧
      (∀ i : Fin (Ξ.numIntervals + 1), 0 < i.val → i.val < Ξ.numIntervals →
        Ξ.mult i ≤ Ξ.degree) := Iff.rfl

theorem IsOpen.isAdmissible {Ξ : KnotVector} (h : Ξ.IsOpen) : Ξ.IsAdmissible := h.1

theorem IsOpen.mult_zero {Ξ : KnotVector} (h : Ξ.IsOpen) : Ξ.mult 0 = Ξ.degree + 1 := h.2.1

theorem IsOpen.mult_last {Ξ : KnotVector} (h : Ξ.IsOpen) :
    Ξ.mult (Fin.last Ξ.numIntervals) = Ξ.degree + 1 := h.2.2.1

theorem IsOpen.mult_interior_le {Ξ : KnotVector} (h : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals) :
    Ξ.mult i ≤ Ξ.degree := h.2.2.2 i hi_pos hi_lt

/-- Total number of knots counted with multiplicity: `∑ i, Ξ.mult i`. -/
def totalKnots (Ξ : KnotVector) : ℕ := ∑ i, Ξ.mult i

theorem totalKnots_def (Ξ : KnotVector) : Ξ.totalKnots = ∑ i, Ξ.mult i := rfl

/-- Number of univariate B-spline basis functions: `Ξ.totalKnots - Ξ.degree - 1`. -/
def numBasis (Ξ : KnotVector) : ℕ := Ξ.totalKnots - Ξ.degree - 1

theorem numBasis_def (Ξ : KnotVector) : Ξ.numBasis = Ξ.totalKnots - Ξ.degree - 1 := rfl

/-- Continuity regularity order `α_i = degree - mult i` at breakpoint `i`. -/
def knotRegularity (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) : ℕ := Ξ.degree - Ξ.mult i

theorem knotRegularity_def (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.knotRegularity i = Ξ.degree - Ξ.mult i := rfl

/-- Cumulative multiplicity `S_i = ∑_{j ≤ i} mult j` up to and including breakpoint `i`. -/
def cumMult (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ j ≤ i), Ξ.mult j

theorem cumMult_def (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.cumMult i = ∑ j ∈ Finset.univ.filter (fun j ↦ j ≤ i), Ξ.mult j := rfl

/-- Preceding cumulative multiplicity `S_{i-1} = S_i - mult i`, the 0-based start index of
breakpoint `i`'s multiplicity block in `expandedKnot`. -/
def prevCumMult (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) : ℕ := Ξ.cumMult i - Ξ.mult i

theorem prevCumMult_def (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.prevCumMult i = Ξ.cumMult i - Ξ.mult i := rfl

/-- Left endpoint `t_0` of the parameter domain. -/
def firstKnot (Ξ : KnotVector) : ℝ := Ξ.knot 0

theorem firstKnot_def (Ξ : KnotVector) : Ξ.firstKnot = Ξ.knot 0 := rfl

/-- Right endpoint `t_m` of the parameter domain. -/
def lastKnot (Ξ : KnotVector) : ℝ := Ξ.knot (Fin.last Ξ.numIntervals)

theorem lastKnot_def (Ξ : KnotVector) : Ξ.lastKnot = Ξ.knot (Fin.last Ξ.numIntervals) := rfl

/-- Closed parameter interval `[t_0, t_m]`. -/
def paramInterval (Ξ : KnotVector) : Set ℝ := Set.Icc Ξ.firstKnot Ξ.lastKnot

theorem paramInterval_def (Ξ : KnotVector) :
    Ξ.paramInterval = Set.Icc Ξ.firstKnot Ξ.lastKnot := rfl

/-- Closed `e`-th knot span `[t_e, t_{e+1}]`. -/
def knotSpan (Ξ : KnotVector) (e : Fin Ξ.numIntervals) : Set ℝ :=
  Set.Icc (Ξ.knot e.castSucc) (Ξ.knot e.succ)

theorem knotSpan_def (Ξ : KnotVector) (e : Fin Ξ.numIntervals) :
    Ξ.knotSpan e = Set.Icc (Ξ.knot e.castSucc) (Ξ.knot e.succ) := rfl

@[simp, grind =] theorem cumMult_zero (Ξ : KnotVector) : Ξ.cumMult 0 = Ξ.mult 0 := by
  rw [cumMult_def, show Finset.univ.filter (fun j : Fin (Ξ.numIntervals + 1) ↦ j ≤ 0) = {0} by
    ext j; simp, Finset.sum_singleton]

@[simp, grind =] theorem prevCumMult_zero (Ξ : KnotVector) : Ξ.prevCumMult 0 = 0 := by
  rw [prevCumMult_def, cumMult_zero, Nat.sub_self]

@[simp, grind =] theorem cumMult_last (Ξ : KnotVector) :
    Ξ.cumMult (Fin.last Ξ.numIntervals) = Ξ.totalKnots := by
  rw [cumMult_def, totalKnots_def]; congr 1; ext j; simp [Fin.le_last]

private lemma filter_le_eq_insert_lt {n : ℕ} (i : Fin (n + 1)) :
    Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≤ i) =
      insert i (Finset.univ.filter (fun j ↦ j < i)) := by ext j; simp [le_iff_eq_or_lt]

/-- Preceding cumulative multiplicity equals the strict prefix sum `∑_{j < i} mult j`. -/
theorem prevCumMult_eq_sum_lt (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.prevCumMult i = ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), Ξ.mult j := by
  rw [prevCumMult_def, cumMult_def, filter_le_eq_insert_lt, Finset.sum_insert (by simp),
    Nat.add_sub_cancel_left]

@[simp] theorem prevCumMult_add_mult (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.prevCumMult i + Ξ.mult i = Ξ.cumMult i := by
  rw [prevCumMult_eq_sum_lt, cumMult_def, filter_le_eq_insert_lt, Finset.sum_insert (by simp),
    Nat.add_comm]

theorem prevCumMult_le_cumMult (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.prevCumMult i ≤ Ξ.cumMult i := by rw [← prevCumMult_add_mult Ξ i]; exact Nat.le_add_right _ _

theorem prevCumMult_lt_cumMult {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    (i : Fin (Ξ.numIntervals + 1)) : Ξ.prevCumMult i < Ξ.cumMult i := by
  rw [← prevCumMult_add_mult Ξ i]; exact Nat.lt_add_of_pos_right (h.mult_pos i)

/-- Step recurrence `cumMult e.succ = cumMult e.castSucc + mult e.succ`. -/
theorem cumMult_succ (Ξ : KnotVector) (e : Fin Ξ.numIntervals) :
    Ξ.cumMult e.succ = Ξ.cumMult e.castSucc + Ξ.mult e.succ := by
  have hsplit : Finset.univ.filter (fun j : Fin (Ξ.numIntervals + 1) ↦ j ≤ e.succ) =
      insert e.succ (Finset.univ.filter (fun j ↦ j ≤ e.castSucc)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [cumMult_def, cumMult_def, hsplit, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]),
    Nat.add_comm]

@[simp, grind =] theorem prevCumMult_succ (Ξ : KnotVector) (e : Fin Ξ.numIntervals) :
    Ξ.prevCumMult e.succ = Ξ.cumMult e.castSucc := by rw [prevCumMult_def, cumMult_succ]; omega

/-- For `i < j`, `cumMult i ≤ prevCumMult j`. -/
theorem cumMult_le_prevCumMult_of_lt (Ξ : KnotVector) {i j : Fin (Ξ.numIntervals + 1)}
    (hij : i < j) : Ξ.cumMult i ≤ Ξ.prevCumMult j := by
  rw [cumMult_def, prevCumMult_eq_sum_lt]
  exact Finset.sum_le_sum_of_subset fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hij⟩

/-- Cumulative multiplicity is monotone in the breakpoint index. -/
theorem cumMult_mono (Ξ : KnotVector) : Monotone Ξ.cumMult := fun _ _ hij ↦ by
  rw [cumMult_def, cumMult_def]
  exact Finset.sum_le_sum_of_subset fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hij⟩

/-- On an admissible knot vector, `cumMult` and `prevCumMult` are strictly increasing. -/
theorem cumMult_strictMono {Ξ : KnotVector} (h : Ξ.IsAdmissible) : StrictMono Ξ.cumMult :=
  fun _ j hij ↦ (Ξ.cumMult_le_prevCumMult_of_lt hij).trans_lt (prevCumMult_lt_cumMult h j)

theorem prevCumMult_strictMono {Ξ : KnotVector} (h : Ξ.IsAdmissible) : StrictMono Ξ.prevCumMult :=
  fun i _ hij ↦ (prevCumMult_lt_cumMult h i).trans_le (Ξ.cumMult_le_prevCumMult_of_lt hij)

/-- An open knot vector has at least `2 * (degree + 1)` total knots. -/
theorem IsOpen.two_mul_degree_add_one_le_totalKnots {Ξ : KnotVector} (h : Ξ.IsOpen) :
    2 * (Ξ.degree + 1) ≤ Ξ.totalKnots := by
  have hne : (0 : Fin (Ξ.numIntervals + 1)) ≠ Fin.last Ξ.numIntervals := fun heq ↦ by
    have := congrArg Fin.val heq; simp only [Fin.val_zero, Fin.val_last] at this
    have := h.isAdmissible.numIntervals_pos; omega
  have hle : ∑ i ∈ ({0, Fin.last Ξ.numIntervals} : Finset _), Ξ.mult i ≤ Ξ.totalKnots :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne, h.mult_zero, h.mult_last] at hle; omega

/-- Basic cardinality and regularity identities for an open knot vector. -/
theorem IsOpen.degree_add_one_le_totalKnots {Ξ : KnotVector} (h : Ξ.IsOpen) :
    Ξ.degree + 1 ≤ Ξ.totalKnots := by have := h.two_mul_degree_add_one_le_totalKnots; omega

theorem IsOpen.totalKnots_eq_numBasis_add {Ξ : KnotVector} (h : Ξ.IsOpen) :
    Ξ.totalKnots = Ξ.numBasis + Ξ.degree + 1 := by
  have := h.degree_add_one_le_totalKnots; rw [numBasis_def]; omega

theorem IsOpen.degree_add_one_le_prevCumMult {Ξ : KnotVector} (h : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) : Ξ.degree + 1 ≤ Ξ.prevCumMult i := by
  calc Ξ.degree + 1 = Ξ.cumMult 0 := by rw [cumMult_zero, h.mult_zero]
    _ ≤ Ξ.prevCumMult i := Ξ.cumMult_le_prevCumMult_of_lt (show (0 : Fin _) < i from hi_pos)

theorem IsOpen.knotRegularity_add_mult {Ξ : KnotVector} (h : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals) :
    Ξ.knotRegularity i + Ξ.mult i = Ξ.degree := Nat.sub_add_cancel (h.mult_interior_le hi_pos hi_lt)

theorem IsOpen.knotRegularity_add_two_le_prevCumMult {Ξ : KnotVector} (h : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals) :
    Ξ.knotRegularity i + 2 ≤ Ξ.prevCumMult i := by
  have := h.degree_add_one_le_prevCumMult hi_pos; have := h.isAdmissible.mult_pos i
  have := h.mult_interior_le hi_pos hi_lt; rw [knotRegularity_def]; omega

/-- The union of the closed knot spans `[t_e, t_{e+1}]` equals `[t_0, t_m]` for every admissible
knot vector. -/
theorem iUnion_knotSpan_eq_paramInterval {Ξ : KnotVector} (h : Ξ.IsAdmissible) :
    ⋃ e : Fin Ξ.numIntervals, Ξ.knotSpan e = Ξ.paramInterval := by
  ext x
  simp only [Set.mem_iUnion, knotSpan_def, paramInterval_def, firstKnot_def, lastKnot_def,
    Set.mem_Icc]
  refine ⟨fun ⟨e, hx1, hx2⟩ ↦ ⟨(h.strictMono_knot.monotone (Fin.zero_le _)).trans hx1,
      hx2.trans (h.strictMono_knot.monotone (Fin.le_last _))⟩, fun ⟨hx0, hxm⟩ ↦ ?_⟩
  let T : Finset (Fin Ξ.numIntervals) := Finset.univ.filter fun e ↦ x ≤ Ξ.knot e.succ
  have hT : T.Nonempty := ⟨⟨Ξ.numIntervals - 1, Nat.sub_lt h.numIntervals_pos Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      convert hxm using 2; ext; simp only [Fin.val_succ, Fin.val_last]
      have := h.numIntervals_pos; omega⟩⟩
  let e : Fin Ξ.numIntervals := T.min' hT
  refine ⟨e, ?_, (Finset.mem_filter.mp (Finset.min'_mem T hT)).2⟩
  by_cases he0 : e.val = 0
  · rwa [show e.castSucc = 0 from Fin.ext he0]
  · let e' : Fin Ξ.numIntervals := ⟨e.val - 1, by omega⟩
    have he'_not : e' ∉ T := fun hmem ↦
      not_le_of_gt (show e' < e from by change e.val - 1 < e.val; omega) (Finset.min'_le T _ hmem)
    rw [← show e'.succ = e.castSucc from by ext; simp [e']; omega]
    exact (lt_of_not_ge fun hle ↦ he'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).le

/-- Canonical expansion of a knot vector `Ξ` to a sequence `ℕ → ℝ` repeating each breakpoint
`Ξ.knot i` according to its multiplicity `Ξ.mult i` on `[prevCumMult i, cumMult i)`, clamped to
`Ξ.knot (Fin.last Ξ.numIntervals)` for `idx ≥ Ξ.totalKnots`. -/
def expandedKnot (Ξ : KnotVector) (idx : ℕ) : ℝ :=
  let S := Finset.univ.filter (fun i : Fin (Ξ.numIntervals + 1) ↦ idx < Ξ.cumMult i)
  if h : S.Nonempty then Ξ.knot (S.min' h) else Ξ.knot (Fin.last Ξ.numIntervals)

theorem expandedKnot_def (Ξ : KnotVector) (idx : ℕ) :
    Ξ.expandedKnot idx =
      let S := Finset.univ.filter (fun i : Fin (Ξ.numIntervals + 1) ↦ idx < Ξ.cumMult i)
      if h : S.Nonempty then Ξ.knot (S.min' h) else Ξ.knot (Fin.last Ξ.numIntervals) := rfl

private abbrev aboveSet (Ξ : KnotVector) (idx : ℕ) : Finset (Fin (Ξ.numIntervals + 1)) :=
  Finset.univ.filter (fun i ↦ idx < Ξ.cumMult i)

private theorem expandedKnot_of_nonempty (Ξ : KnotVector) {idx : ℕ}
    (h : (aboveSet Ξ idx).Nonempty) : Ξ.expandedKnot idx = Ξ.knot ((aboveSet Ξ idx).min' h) :=
  dite_eq_left h

private theorem expandedKnot_of_not_nonempty (Ξ : KnotVector) {idx : ℕ}
    (h : ¬ (aboveSet Ξ idx).Nonempty) :
    Ξ.expandedKnot idx = Ξ.knot (Fin.last Ξ.numIntervals) :=
  dite_eq_right h

private theorem min'_aboveSet_mem_block {Ξ : KnotVector} {idx : ℕ}
    (hS : (aboveSet Ξ idx).Nonempty) :
    Ξ.prevCumMult ((aboveSet Ξ idx).min' hS) ≤ idx ∧
      idx < Ξ.cumMult ((aboveSet Ξ idx).min' hS) := by
  set i := (aboveSet Ξ idx).min' hS
  refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2⟩
  by_cases hi0 : i.val = 0
  · rw [show i = 0 from Fin.ext hi0, prevCumMult_zero]; exact Nat.zero_le idx
  · let e : Fin Ξ.numIntervals := ⟨i.val - 1, by omega⟩
    have he_succ : e.succ = i := by ext; simp [e]; omega
    have he_lt : e.castSucc < i := he_succ ▸ Fin.castSucc_lt_succ
    have he_not : e.castSucc ∉ aboveSet Ξ idx := fun hmem ↦
      not_le_of_gt he_lt (Finset.min'_le _ _ hmem)
    rw [← he_succ, prevCumMult_succ]
    exact Nat.le_of_not_lt fun hlt ↦ he_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)

/-- Exact value of `expandedKnot` on breakpoint `i`'s multiplicity block
`[prevCumMult i, cumMult i)`. -/
theorem expandedKnot_eq_of_mem_block (Ξ : KnotVector) {i : Fin (Ξ.numIntervals + 1)} {idx : ℕ}
    (hlo : Ξ.prevCumMult i ≤ idx) (hhi : idx < Ξ.cumMult i) :
    Ξ.expandedKnot idx = Ξ.knot i := by
  have hiS : i ∈ aboveSet Ξ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhi⟩
  have hmin : (aboveSet Ξ idx).min' ⟨i, hiS⟩ = i :=
    le_antisymm (Finset.min'_le _ i hiS) (Finset.le_min' _ ⟨i, hiS⟩ i fun j hj ↦ not_lt.mp fun hlt ↦
      not_lt_of_ge ((Ξ.cumMult_le_prevCumMult_of_lt hlt).trans hlo) (Finset.mem_filter.mp hj).2)
  rw [expandedKnot_of_nonempty Ξ ⟨i, hiS⟩, hmin]

/-- Clamping of `expandedKnot` to the last breakpoint for `idx ≥ totalKnots`. -/
theorem expandedKnot_eq_last_of_ge (Ξ : KnotVector) {idx : ℕ} (hidx : Ξ.totalKnots ≤ idx) :
    Ξ.expandedKnot idx = Ξ.knot (Fin.last Ξ.numIntervals) :=
  expandedKnot_of_not_nonempty Ξ fun ⟨j, hj⟩ ↦ by
    have := (Finset.mem_filter.mp hj).2
    have hle : Ξ.cumMult j ≤ Ξ.totalKnots := by
      rw [← cumMult_last]; exact Ξ.cumMult_mono (Fin.le_last j)
    omega

/-- Monotonicity of `expandedKnot` for every admissible knot vector. -/
theorem expandedKnot_monotone {Ξ : KnotVector} (h : Ξ.IsAdmissible) : Monotone Ξ.expandedKnot := by
  intro a b hab
  by_cases hb : (aboveSet Ξ b).Nonempty
  · have hsub : aboveSet Ξ b ⊆ aboveSet Ξ a := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_lt hab (Finset.mem_filter.mp hj).2⟩
    rw [expandedKnot_of_nonempty Ξ (hb.mono hsub), expandedKnot_of_nonempty Ξ hb]
    exact h.strictMono_knot.monotone (Finset.min'_le _ _ (hsub (Finset.min'_mem _ hb)))
  · rw [expandedKnot_of_not_nonempty Ξ hb]
    by_cases ha : (aboveSet Ξ a).Nonempty
    · rw [expandedKnot_of_nonempty Ξ ha]; exact h.strictMono_knot.monotone (Fin.le_last _)
    · rw [expandedKnot_of_not_nonempty Ξ ha]

/-- Exact characterization of `expandedKnot Ξ idx = Ξ.knot i` for every non-terminal breakpoint
`i < Fin.last Ξ.numIntervals` of an admissible knot vector. -/
theorem expandedKnot_eq_knot_iff {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi : i < Fin.last Ξ.numIntervals) (idx : ℕ) :
    Ξ.expandedKnot idx = Ξ.knot i ↔ Ξ.prevCumMult i ≤ idx ∧ idx < Ξ.cumMult i := by
  refine ⟨fun heq ↦ ?_, fun ⟨hlo, hhi⟩ ↦ Ξ.expandedKnot_eq_of_mem_block hlo hhi⟩
  by_cases hS : (aboveSet Ξ idx).Nonempty
  · have hmin_eq : (aboveSet Ξ idx).min' hS = i :=
      h.strictMono_knot.injective ((expandedKnot_of_nonempty Ξ hS).symm.trans heq)
    have hblk := min'_aboveSet_mem_block (Ξ := Ξ) hS; rwa [hmin_eq] at hblk
  · exact absurd ((expandedKnot_of_not_nonempty Ξ hS).symm.trans heq) (h.strictMono_knot hi).ne'

/-- Exact characterization of `expandedKnot Ξ idx ≤ Ξ.knot i` for every non-terminal breakpoint
`i < Fin.last Ξ.numIntervals` of an admissible knot vector. -/
theorem expandedKnot_le_knot_iff {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi : i < Fin.last Ξ.numIntervals) (idx : ℕ) :
    Ξ.expandedKnot idx ≤ Ξ.knot i ↔ idx < Ξ.cumMult i := by
  constructor
  · intro hle; by_contra hnot; have hge : Ξ.cumMult i ≤ idx := Nat.le_of_not_lt hnot
    by_cases hS : (aboveSet Ξ idx).Nonempty
    · have hlt_cum : Ξ.cumMult i < Ξ.cumMult ((aboveSet Ξ idx).min' hS) :=
        lt_of_le_of_lt hge (min'_aboveSet_mem_block (Ξ := Ξ) hS).2
      have hlt_idx : i < (aboveSet Ξ idx).min' hS :=
        lt_of_not_ge fun hle' ↦ not_le_of_gt hlt_cum (Ξ.cumMult_mono hle')
      exact not_lt_of_ge ((expandedKnot_of_nonempty Ξ hS) ▸ hle) (h.strictMono_knot hlt_idx)
    · exact not_lt_of_ge ((expandedKnot_of_not_nonempty Ξ hS) ▸ hle) (h.strictMono_knot hi)
  · intro hlt
    have hiS : i ∈ aboveSet Ξ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    rw [expandedKnot_of_nonempty Ξ ⟨i, hiS⟩]
    exact h.strictMono_knot.monotone (Finset.min'_le _ i hiS)

/-- Exact characterization of `Ξ.knot i ≤ expandedKnot Ξ idx` for every breakpoint `i` of an
admissible knot vector. -/
theorem knot_le_expandedKnot_iff {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    (i : Fin (Ξ.numIntervals + 1)) (idx : ℕ) :
    Ξ.knot i ≤ Ξ.expandedKnot idx ↔ Ξ.prevCumMult i ≤ idx := by
  constructor
  · intro hle; by_contra hnot; have hlt : idx < Ξ.prevCumMult i := Nat.lt_of_not_ge hnot
    have hi_ne : i.val ≠ 0 := fun h0 ↦ by
      rw [show i = 0 from Fin.ext h0, prevCumMult_zero] at hlt; exact Nat.not_lt_zero _ hlt
    let e : Fin Ξ.numIntervals := ⟨i.val - 1, by omega⟩
    have he_succ : e.succ = i := by ext; simp [e]; omega
    have heS : e.castSucc ∈ aboveSet Ξ idx := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rwa [← prevCumMult_succ, he_succ]⟩
    have hmin_lt : (aboveSet Ξ idx).min' ⟨e.castSucc, heS⟩ < i :=
      lt_of_le_of_lt (Finset.min'_le _ e.castSucc heS) (he_succ ▸ Fin.castSucc_lt_succ)
    exact not_lt_of_ge ((expandedKnot_of_nonempty Ξ ⟨e.castSucc, heS⟩) ▸ hle)
      (h.strictMono_knot hmin_lt)
  · intro hge
    by_cases hS : (aboveSet Ξ idx).Nonempty
    · rw [expandedKnot_of_nonempty Ξ hS]
      exact h.strictMono_knot.monotone (not_lt.mp fun hlt ↦
        not_lt_of_ge ((Ξ.cumMult_le_prevCumMult_of_lt hlt).trans hge)
          (min'_aboveSet_mem_block (Ξ := Ξ) hS).2)
    · rw [expandedKnot_of_not_nonempty Ξ hS]; exact h.strictMono_knot.monotone (Fin.le_last i)

/-- Every open knot span `(t_e, t_{e+1})` of an admissible knot vector is free of expanded knots. -/
theorem expandedKnot_le_or_ge_knotSpan {Ξ : KnotVector} (h : Ξ.IsAdmissible)
    (e : Fin Ξ.numIntervals) (j : ℕ) :
    Ξ.expandedKnot j ≤ Ξ.knot e.castSucc ∨ Ξ.knot e.succ ≤ Ξ.expandedKnot j := by
  rcases lt_or_ge j (Ξ.cumMult e.castSucc) with hlt | hge
  · exact Or.inl ((Ξ.expandedKnot_le_knot_iff h (Fin.castSucc_lt_last e) j).mpr hlt)
  · exact Or.inr ((Ξ.knot_le_expandedKnot_iff h e.succ j).mpr (by rwa [prevCumMult_succ]))

end KnotVector

/-! ### 2. Active Basis Indices on a Knot Span -/

/-- Indices of degree-`p` Cox–de Boor B-splines potentially active on knot span `[τ q, τ (q + 1))`:
`Finset.Icc (q - p) q`. -/
def activeSpanIndices (p q : ℕ) : Finset ℕ := Finset.Icc (q - p) q

theorem activeSpanIndices_def (p q : ℕ) : activeSpanIndices p q = Finset.Icc (q - p) q := rfl

@[simp, grind =]
theorem mem_activeSpanIndices {p q I : ℕ} : I ∈ activeSpanIndices p q ↔ q - p ≤ I ∧ I ≤ q :=
  Finset.mem_Icc

/-- At most `p + 1` degree-`p` B-splines are active on any knot span. -/
theorem card_activeSpanIndices_le (p q : ℕ) : (activeSpanIndices p q).card ≤ p + 1 := by
  rw [activeSpanIndices_def, Nat.card_Icc]; omega

/-- When `p ≤ q`, `activeSpanIndices p q` has exact cardinality `p + 1`. -/
theorem card_activeSpanIndices {p q : ℕ} (hpq : p ≤ q) : (activeSpanIndices p q).card = p + 1 := by
  rw [activeSpanIndices_def, Nat.card_Icc]; omega

/-- On a monotone knot sequence `τ`, any degree-`p` Cox–de Boor B-spline nonvanishing at
`x ∈ Set.Ico (τ q) (τ (q + 1))` has index `I ∈ activeSpanIndices p q`. -/
theorem mem_activeSpanIndices_of_basis_ne_zero {τ : ℕ → ℝ} (hτ : Monotone τ) {p q I : ℕ}
    {x : ℝ} (hx : x ∈ Set.Ico (τ q) (τ (q + 1))) (hne : basis τ p I x ≠ 0) :
    I ∈ activeSpanIndices p q := by
  have hmem := mem_Ico_of_basis_ne_zero hτ hne
  have hI_lt : I < q + 1 := lt_of_not_ge fun hge ↦ not_lt_of_ge (hτ hge) (hmem.1.trans_lt hx.2)
  have hq_lt : q < I + p + 1 := lt_of_not_ge fun hge ↦ not_lt_of_ge ((hτ hge).trans hx.1) hmem.2
  rw [mem_activeSpanIndices]; omega

/-! ### 3. Piecewise Polynomial Representation and Sharp Endpoint Divisibility -/

/-- Recursive Cox–de Boor polynomial representing `BSpline.basis τ p I` on a knot-free open
interval `(a, b)`. -/
noncomputable def basisPoly (τ : ℕ → ℝ) (a b : ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, I => if τ I ≤ a ∧ b ≤ τ (I + 1) then 1 else 0
  | p + 1, I =>
      (if τ (I + p + 1) = τ I then 0 else
        Polynomial.C (1 / (τ (I + p + 1) - τ I)) * (Polynomial.X - Polynomial.C (τ I)) *
          basisPoly τ a b p I) +
      (if τ (I + p + 2) = τ (I + 1) then 0 else
        Polynomial.C (1 / (τ (I + p + 2) - τ (I + 1))) *
          (Polynomial.C (τ (I + p + 2)) - Polynomial.X) * basisPoly τ a b p (I + 1))

@[simp, grind =]
theorem basisPoly_zero (τ : ℕ → ℝ) (a b : ℝ) (I : ℕ) :
    basisPoly τ a b 0 I = if τ I ≤ a ∧ b ≤ τ (I + 1) then 1 else 0 := rfl

theorem basisPoly_succ (τ : ℕ → ℝ) (a b : ℝ) (p I : ℕ) :
    basisPoly τ a b (p + 1) I =
      (if τ (I + p + 1) = τ I then 0 else
        Polynomial.C (1 / (τ (I + p + 1) - τ I)) * (Polynomial.X - Polynomial.C (τ I)) *
          basisPoly τ a b p I) +
      (if τ (I + p + 2) = τ (I + 1) then 0 else
        Polynomial.C (1 / (τ (I + p + 2) - τ (I + 1))) *
          (Polynomial.C (τ (I + p + 2)) - Polynomial.X) * basisPoly τ a b p (I + 1)) := rfl

/-- On any knot-free open interval `(a, b)`, `BSpline.basis τ p I` agrees pointwise with
the polynomial `basisPoly τ a b p I`. -/
theorem basis_eq_eval_basisPoly {τ : ℕ → ℝ} {a b : ℝ}
    (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) (p I : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    basis τ p I x = (basisPoly τ a b p I).eval x := by
  induction p generalizing I with
  | zero =>
    rw [basis_zero_apply, basisPoly_zero]
    have h1 : τ I ≤ x ↔ τ I ≤ a :=
      ⟨fun _ ↦ (hfree I).resolve_right (by linarith [hx.2]), fun _ ↦ by linarith [hx.1]⟩
    have h2 : x < τ (I + 1) ↔ b ≤ τ (I + 1) :=
      ⟨fun _ ↦ (hfree (I + 1)).resolve_left (by linarith [hx.1]), fun _ ↦ by linarith [hx.2]⟩
    by_cases hc : τ I ≤ a ∧ b ≤ τ (I + 1)
    · rw [ite_eq_left ⟨h1.mpr hc.1, h2.mpr hc.2⟩, ite_eq_left hc, Polynomial.eval_one]
    · rw [ite_eq_right fun h ↦ hc ⟨h1.mp h.1, h2.mp h.2⟩, ite_eq_right hc, Polynomial.eval_zero]
  | succ p ih =>
    rw [basis_succ_apply, basisPoly_succ, Polynomial.eval_add]; congr 1
    · split_ifs
      · simp
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          ih I]; ring
    · split_ifs
      · simp
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          ih (I + 1)]; ring

/-- Vanishing of `basisPoly τ a b p I` when the support ends at or before `a`. -/
theorem basisPoly_eq_zero_of_le_left {τ : ℕ → ℝ} (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    {p I : ℕ} (h : τ (I + p + 1) ≤ a) : basisPoly τ a b p I = 0 := by
  induction p generalizing I with
  | zero => rw [basisPoly_zero, ite_eq_right]; rintro ⟨_, _⟩; linarith
  | succ p ih =>
    rw [basisPoly_succ, ih (le_trans (hτ (by omega)) h),
      ih (by simpa [Nat.add_assoc, Nat.add_left_comm] using h)]; simp

/-- Vanishing of `basisPoly τ a b p I` when the support starts at or after `b`. -/
theorem basisPoly_eq_zero_of_right_le {τ : ℕ → ℝ} (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    {p I : ℕ} (h : b ≤ τ I) : basisPoly τ a b p I = 0 := by
  induction p generalizing I with
  | zero => rw [basisPoly_zero, ite_eq_right]; rintro ⟨_, _⟩; linarith
  | succ p ih => rw [basisPoly_succ, ih h, ih (h.trans (hτ (Nat.le_succ I)))]; simp

/-- Degree upper bound `(basisPoly τ a b p I).natDegree ≤ p`. -/
theorem natDegree_basisPoly_le (τ : ℕ → ℝ) (a b : ℝ) (p I : ℕ) :
    (basisPoly τ a b p I).natDegree ≤ p := by
  induction p generalizing I with
  | zero => rw [basisPoly_zero]; split_ifs <;> simp
  | succ p ih =>
    rw [basisPoly_succ]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · simp
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (1 / (τ (I + p + 1) - τ I)))
          (q := Polynomial.X - Polynomial.C (τ I))
        have h2 := ih I; simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C] at h1
        exact Polynomial.natDegree_mul_le.trans (by omega)
    · split_ifs
      · simp
      · have hdeg : (Polynomial.C (τ (I + p + 2)) - Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (1 / (τ (I + p + 2) - τ (I + 1))))
          (q := Polynomial.C (τ (I + p + 2)) - Polynomial.X)
        have h2 := ih (I + 1); simp only [Polynomial.natDegree_C] at h1
        exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Number of knot indices in `Finset.Icc I (I + p + 1)` at which `τ` takes value `c`. -/
noncomputable def knotCountIn (τ : ℕ → ℝ) (I p : ℕ) (c : ℝ) : ℕ :=
  ((Finset.Icc I (I + p + 1)).filter (fun j ↦ τ j = c)).card

theorem knotCountIn_def (τ : ℕ → ℝ) (I p : ℕ) (c : ℝ) :
    knotCountIn τ I p c = ((Finset.Icc I (I + p + 1)).filter (fun j ↦ τ j = c)).card := rfl

private lemma knotCountIn_succ_right (τ : ℕ → ℝ) (I p : ℕ) (c : ℝ) :
    knotCountIn τ I (p + 1) c = knotCountIn τ I p c + if τ (I + p + 2) = c then 1 else 0 := by
  have hIcc : Finset.Icc I (I + (p + 1) + 1) = insert (I + p + 2) (Finset.Icc I (I + p + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [knotCountIn_def, knotCountIn_def, hIcc, Finset.filter_insert]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (fun h ↦ by simp at h)]; simp]

private lemma knotCountIn_succ_left (τ : ℕ → ℝ) (I p : ℕ) (c : ℝ) :
    knotCountIn τ I (p + 1) c = knotCountIn τ (I + 1) p c + if τ I = c then 1 else 0 := by
  have hIcc : Finset.Icc I (I + (p + 1) + 1) = insert I (Finset.Icc (I + 1) (I + 1 + p + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [knotCountIn_def, knotCountIn_def, hIcc, Finset.filter_insert]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (fun h ↦ by simp at h)]; simp]

private lemma knotCountIn_le_of_not_eq_left {τ : ℕ → ℝ} {I p : ℕ} {c : ℝ} (hne : τ I ≠ c) :
    knotCountIn τ I p c ≤ p + 1 := by
  rw [knotCountIn_def]
  refine (Finset.card_le_card (t := Finset.Icc (I + 1) (I + p + 1)) fun j hj ↦ ?_).trans
    (by rw [Nat.card_Icc]; omega)
  rw [Finset.mem_filter, Finset.mem_Icc] at hj; rw [Finset.mem_Icc]
  have : j ≠ I := fun h ↦ hne (h ▸ hj.2); omega

private lemma knotCountIn_le_of_not_eq_right {τ : ℕ → ℝ} {I p : ℕ} {c : ℝ}
    (hne : τ (I + p + 1) ≠ c) : knotCountIn τ I p c ≤ p + 1 := by
  rw [knotCountIn_def]
  refine (Finset.card_le_card (t := Finset.Icc I (I + p)) fun j hj ↦ ?_).trans
    (by rw [Nat.card_Icc]; omega)
  rw [Finset.mem_filter, Finset.mem_Icc] at hj; rw [Finset.mem_Icc]
  have : j ≠ I + p + 1 := fun h ↦ hne (h ▸ hj.2); omega

/-- **Sharp right-endpoint divisibility**: if `(a, b)` is knot-free and `τ (I + p + 1) ≤ b`,
then `(X - C b) ^ (p + 1 - knotCountIn τ I p b)` divides `basisPoly τ a b p I`. -/
theorem X_sub_C_pow_dvd_basisPoly_right {τ : ℕ → ℝ} (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) {p I : ℕ} (h : τ (I + p + 1) ≤ b) :
    (Polynomial.X - Polynomial.C b) ^ (p + 1 - knotCountIn τ I p b) ∣ basisPoly τ a b p I := by
  induction p generalizing I with
  | zero =>
    by_cases hla : τ (I + 1) ≤ a
    · rw [basisPoly_eq_zero_of_le_left hτ hab (p := 0) hla]; exact dvd_zero _
    · have hb : τ (I + 1) = b := le_antisymm h ((hfree (I + 1)).resolve_left hla)
      have : 1 ≤ knotCountIn τ I 0 b :=
        Finset.card_pos.mpr ⟨I + 1, Finset.mem_filter.mpr ⟨by simp, hb⟩⟩
      rw [show 0 + 1 - knotCountIn τ I 0 b = 0 by omega, pow_zero]; exact one_dvd _
  | succ p ih =>
    by_cases hla : τ (I + (p + 1) + 1) ≤ a
    · rw [basisPoly_eq_zero_of_le_left hτ hab hla]; exact dvd_zero _
    · have hb : τ (I + p + 2) = b := le_antisymm (by simpa [Nat.add_assoc] using h)
        ((hfree (I + p + 2)).resolve_left (by simpa [Nat.add_assoc] using hla))
      rw [basisPoly_succ]; refine dvd_add ?_ ?_
      · split_ifs
        · exact dvd_zero _
        · have : knotCountIn τ I (p + 1) b = knotCountIn τ I p b + 1 := by
            rw [knotCountIn_succ_right, ite_eq_left hb]
          rw [show p + 1 + 1 - knotCountIn τ I (p + 1) b = p + 1 - knotCountIn τ I p b by omega]
          exact dvd_mul_of_dvd_right (ih (le_trans (hτ (by omega)) h)) _
      · split_ifs with heq
        · exact dvd_zero _
        · have hne1 : τ (I + 1) ≠ b := fun h1 ↦ heq (hb.trans h1.symm)
          have hne0 : τ I ≠ b := fun h0 ↦
            hne1 (le_antisymm (le_trans (hτ (by omega)) h) (h0 ▸ hτ (Nat.le_succ I)))
          have : knotCountIn τ I (p + 1) b = knotCountIn τ (I + 1) p b := by
            rw [knotCountIn_succ_left, ite_eq_right hne0, add_zero]
          have := knotCountIn_le_of_not_eq_left (p := p) hne1
          rw [show p + 1 + 1 - knotCountIn τ I (p + 1) b =
            (p + 1 - knotCountIn τ (I + 1) p b) + 1 by omega, pow_succ', hb]
          exact mul_dvd_mul ⟨-Polynomial.C (1 / (b - τ (I + 1))), by ring⟩
            (ih (I := I + 1) (by simpa [Nat.add_assoc, Nat.add_left_comm] using h))

/-- **Sharp left-endpoint divisibility**: if `(a, b)` is knot-free and `a ≤ τ I`, then
`(X - C a) ^ (p + 1 - knotCountIn τ I p a)` divides `basisPoly τ a b p I`. -/
theorem X_sub_C_pow_dvd_basisPoly_left {τ : ℕ → ℝ} (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) {p I : ℕ} (h : a ≤ τ I) :
    (Polynomial.X - Polynomial.C a) ^ (p + 1 - knotCountIn τ I p a) ∣ basisPoly τ a b p I := by
  induction p generalizing I with
  | zero =>
    by_cases hgb : b ≤ τ I
    · rw [basisPoly_eq_zero_of_right_le hτ hab hgb]; exact dvd_zero _
    · have ha : τ I = a := le_antisymm ((hfree I).resolve_right hgb) h
      have : 1 ≤ knotCountIn τ I 0 a := Finset.card_pos.mpr ⟨I, Finset.mem_filter.mpr ⟨by simp, ha⟩⟩
      rw [show 0 + 1 - knotCountIn τ I 0 a = 0 by omega, pow_zero]; exact one_dvd _
  | succ p ih =>
    by_cases hgb : b ≤ τ I
    · rw [basisPoly_eq_zero_of_right_le hτ hab hgb]; exact dvd_zero _
    · have ha : τ I = a := le_antisymm ((hfree I).resolve_right hgb) h
      rw [basisPoly_succ]; refine dvd_add ?_ ?_
      · split_ifs with heq
        · exact dvd_zero _
        · have hne1 : τ (I + p + 1) ≠ a := fun h1 ↦ heq (h1.trans ha.symm)
          have hne2 : τ (I + p + 2) ≠ a := fun h2 ↦
            hne1 (le_antisymm (h2 ▸ hτ (by omega)) (h.trans (hτ (by omega))))
          have : knotCountIn τ I (p + 1) a = knotCountIn τ I p a := by
            rw [knotCountIn_succ_right, ite_eq_right hne2, add_zero]
          have := knotCountIn_le_of_not_eq_right hne1
          rw [show p + 1 + 1 - knotCountIn τ I (p + 1) a =
            (p + 1 - knotCountIn τ I p a) + 1 by omega, pow_succ', ha]
          exact mul_dvd_mul (dvd_mul_left _ _) (ih h)
      · split_ifs
        · exact dvd_zero _
        · have : knotCountIn τ I (p + 1) a = knotCountIn τ (I + 1) p a + 1 := by
            rw [knotCountIn_succ_left, ite_eq_left ha]
          rw [show p + 1 + 1 - knotCountIn τ I (p + 1) a =
            p + 1 - knotCountIn τ (I + 1) p a by omega]
          exact dvd_mul_of_dvd_right (ih (h.trans (hτ (Nat.le_succ I)))) _

/-- If `(X - C c) ^ r` divides a real polynomial `P`, then every iterated derivative of
`x ↦ P.eval x` of order `m < r` vanishes at `c`. -/
theorem iteratedDeriv_eval_eq_zero_of_X_sub_C_pow_dvd {P : Polynomial ℝ} {c : ℝ} {r m : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C c) ^ r ∣ P) (hm : m < r) :
    iteratedDeriv m (fun x ↦ P.eval x) c = 0 := by
  rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
    (Polynomial.X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero.mp hdvd) m hm, mul_zero]

/-! ### 4. Exact Active Derivative-Jump Support at an Interior Knot -/

namespace KnotVector

/-- Active basis index set at breakpoint `i` for the `(knotRegularity i + 1)`-th derivative jump:
`Finset.Icc (Ξ.prevCumMult i - (Ξ.knotRegularity i + 2)) (Ξ.prevCumMult i)`. -/
def activeJumpIndices (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) : Finset ℕ :=
  Finset.Icc (Ξ.prevCumMult i - (Ξ.knotRegularity i + 2)) (Ξ.prevCumMult i)

theorem activeJumpIndices_def (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    Ξ.activeJumpIndices i =
      Finset.Icc (Ξ.prevCumMult i - (Ξ.knotRegularity i + 2)) (Ξ.prevCumMult i) := rfl

@[simp, grind =]
theorem mem_activeJumpIndices {Ξ : KnotVector} {i : Fin (Ξ.numIntervals + 1)} {I : ℕ} :
    I ∈ Ξ.activeJumpIndices i ↔
      Ξ.prevCumMult i - (Ξ.knotRegularity i + 2) ≤ I ∧ I ≤ Ξ.prevCumMult i := Finset.mem_Icc

/-- Cardinality upper bound for `activeJumpIndices`. -/
theorem card_activeJumpIndices_le (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1)) :
    (Ξ.activeJumpIndices i).card ≤ Ξ.knotRegularity i + 3 := by
  rw [activeJumpIndices_def, Nat.card_Icc]; omega

/-- Exact cardinality `knotRegularity i + 3` for `activeJumpIndices` when
`knotRegularity i + 2 ≤ prevCumMult i`. -/
theorem card_activeJumpIndices {Ξ : KnotVector} {i : Fin (Ξ.numIntervals + 1)}
    (h : Ξ.knotRegularity i + 2 ≤ Ξ.prevCumMult i) :
    (Ξ.activeJumpIndices i).card = Ξ.knotRegularity i + 3 := by
  rw [activeJumpIndices_def, Nat.card_Icc]; omega

/-- Bandwidth bound: any two indices in `activeJumpIndices Ξ i` differ by at most
`knotRegularity i + 2`. -/
theorem natAbs_sub_le_of_mem_activeJumpIndices {Ξ : KnotVector} {i : Fin (Ξ.numIntervals + 1)}
    {I J : ℕ} (hI : I ∈ Ξ.activeJumpIndices i) (hJ : J ∈ Ξ.activeJumpIndices i) :
    Int.natAbs ((I : ℤ) - (J : ℤ)) ≤ Ξ.knotRegularity i + 2 := by
  rw [mem_activeJumpIndices] at hI hJ; omega

/-- Left-hand `m`-th derivative of the `I`-th B-spline polynomial on `(t_{i-1}, t_i)` at `t_i`. -/
noncomputable def leftDerivAt (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1))
    (hi_pos : 0 < i.val) (m I : ℕ) : ℝ :=
  iteratedDeriv m (fun x ↦
    (basisPoly Ξ.expandedKnot (Ξ.knot ⟨i.val - 1, by omega⟩) (Ξ.knot i) Ξ.degree I).eval x)
    (Ξ.knot i)

theorem leftDerivAt_def (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1))
    (hi_pos : 0 < i.val) (m I : ℕ) :
    Ξ.leftDerivAt i hi_pos m I = iteratedDeriv m (fun x ↦
      (basisPoly Ξ.expandedKnot (Ξ.knot ⟨i.val - 1, by omega⟩) (Ξ.knot i) Ξ.degree I).eval x)
      (Ξ.knot i) := rfl

/-- Right-hand `m`-th derivative of the `I`-th B-spline polynomial on `(t_i, t_{i+1})` at `t_i`. -/
noncomputable def rightDerivAt (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1))
    (hi_lt : i.val < Ξ.numIntervals) (m I : ℕ) : ℝ :=
  iteratedDeriv m (fun x ↦
    (basisPoly Ξ.expandedKnot (Ξ.knot i) (Ξ.knot ⟨i.val + 1, by omega⟩) Ξ.degree I).eval x)
    (Ξ.knot i)

theorem rightDerivAt_def (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1))
    (hi_lt : i.val < Ξ.numIntervals) (m I : ℕ) :
    Ξ.rightDerivAt i hi_lt m I = iteratedDeriv m (fun x ↦
      (basisPoly Ξ.expandedKnot (Ξ.knot i) (Ξ.knot ⟨i.val + 1, by omega⟩) Ξ.degree I).eval x)
      (Ξ.knot i) := rfl

/-- Jump `D^m_+ B_I(t_i) - D^m_- B_I(t_i)` of the `m`-th derivative of the `I`-th B-spline across
interior knot `t_i`. -/
noncomputable def derivJumpAt (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1))
    (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals) (m I : ℕ) : ℝ :=
  Ξ.rightDerivAt i hi_lt m I - Ξ.leftDerivAt i hi_pos m I

theorem derivJumpAt_def (Ξ : KnotVector) (i : Fin (Ξ.numIntervals + 1))
    (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals) (m I : ℕ) :
    Ξ.derivJumpAt i hi_pos hi_lt m I =
      Ξ.rightDerivAt i hi_lt m I - Ξ.leftDerivAt i hi_pos m I := rfl

private lemma knotCountIn_expandedKnot_le_of_sub_Ico {Ξ : KnotVector} (hadm : Ξ.IsAdmissible)
    {i : Fin (Ξ.numIntervals + 1)} (hi_lt : i.val < Ξ.numIntervals) {I a b : ℕ}
    (hsub : ∀ j, I ≤ j → j ≤ I + Ξ.degree + 1 → Ξ.prevCumMult i ≤ j → j < Ξ.cumMult i →
      a ≤ j ∧ j < b) :
    knotCountIn Ξ.expandedKnot I Ξ.degree (Ξ.knot i) ≤ b - a := by
  rw [knotCountIn_def]
  refine (Finset.card_le_card (t := Finset.Ico a b) fun j hj ↦ ?_).trans (by rw [Nat.card_Ico])
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  have hblk := (Ξ.expandedKnot_eq_knot_iff hadm hi_lt j).mp hj.2
  exact Finset.mem_Ico.mpr (hsub j hj.1.1 hj.1.2 hblk.1 hblk.2)

/-- Vanishing of the left-hand derivative `leftDerivAt` at an interior knot of an open knot vector
for every order `m ≤ knotRegularity i + 1` and every basis index `I ∉ activeJumpIndices Ξ i`. -/
theorem leftDerivAt_eq_zero_of_notMem_activeJumpIndices {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    {m I : ℕ} (hm : m ≤ Ξ.knotRegularity i + 1) (hI : I ∉ Ξ.activeJumpIndices i) :
    Ξ.leftDerivAt i hi_pos m I = 0 := by
  have hadm := hΞ.isAdmissible; have hmono := expandedKnot_monotone hadm
  let eL : Fin Ξ.numIntervals := ⟨i.val - 1, by omega⟩
  have heL_cast : eL.castSucc = ⟨i.val - 1, by omega⟩ := by ext; rfl
  have heL_succ : eL.succ = i := by ext; simp [eL]; omega
  have hab : Ξ.knot ⟨i.val - 1, by omega⟩ < Ξ.knot i :=
    hadm.strictMono_knot (by change i.val - 1 < i.val; omega)
  have hfree : ∀ j, Ξ.expandedKnot j ≤ Ξ.knot ⟨i.val - 1, by omega⟩ ∨
      Ξ.knot i ≤ Ξ.expandedKnot j := fun j ↦ by
    simpa [heL_cast, heL_succ] using expandedKnot_le_or_ge_knotSpan hadm eL j
  rw [leftDerivAt_def]; rw [mem_activeJumpIndices] at hI
  by_cases hgt : Ξ.prevCumMult i < I
  · rw [basisPoly_eq_zero_of_right_le hmono hab ((Ξ.knot_le_expandedKnot_iff hadm i I).mpr hgt.le)]
    simp
  · have := hΞ.knotRegularity_add_two_le_prevCumMult hi_pos hi_lt
    have := hΞ.knotRegularity_add_mult hi_pos hi_lt
    have := Ξ.prevCumMult_add_mult i; have := hadm.mult_pos i
    have hdvd := X_sub_C_pow_dvd_basisPoly_right hmono hab hfree
      ((Ξ.expandedKnot_le_knot_iff hadm hi_lt _).mpr (by omega : I + Ξ.degree + 1 < Ξ.cumMult i))
    have hcnt := knotCountIn_expandedKnot_le_of_sub_Ico hadm hi_lt (I := I)
      (a := Ξ.prevCumMult i) (b := Ξ.cumMult i - 1) (fun j _ _ _ _ ↦ by omega)
    exact iteratedDeriv_eval_eq_zero_of_X_sub_C_pow_dvd hdvd (by omega)

/-- Vanishing of the right-hand derivative `rightDerivAt` at an interior knot of an open knot
vector for every order `m ≤ knotRegularity i + 1` and every `I ∉ activeJumpIndices Ξ i`. -/
theorem rightDerivAt_eq_zero_of_notMem_activeJumpIndices {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    {m I : ℕ} (hm : m ≤ Ξ.knotRegularity i + 1) (hI : I ∉ Ξ.activeJumpIndices i) :
    Ξ.rightDerivAt i hi_lt m I = 0 := by
  have hadm := hΞ.isAdmissible; have hmono := expandedKnot_monotone hadm
  let eR : Fin Ξ.numIntervals := ⟨i.val, hi_lt⟩
  have heR_cast : eR.castSucc = i := by ext; rfl
  have heR_succ : eR.succ = ⟨i.val + 1, by omega⟩ := by ext; rfl
  have hab : Ξ.knot i < Ξ.knot ⟨i.val + 1, by omega⟩ :=
    hadm.strictMono_knot (by change i.val < i.val + 1; omega)
  have hfree : ∀ j, Ξ.expandedKnot j ≤ Ξ.knot i ∨
      Ξ.knot ⟨i.val + 1, by omega⟩ ≤ Ξ.expandedKnot j := fun j ↦ by
    simpa [heR_cast, heR_succ] using expandedKnot_le_or_ge_knotSpan hadm eR j
  rw [rightDerivAt_def]; rw [mem_activeJumpIndices] at hI
  have := hΞ.knotRegularity_add_mult hi_pos hi_lt
  have := Ξ.prevCumMult_add_mult i; have := hadm.mult_pos i
  by_cases hgt : Ξ.prevCumMult i < I
  · have hdvd := X_sub_C_pow_dvd_basisPoly_left hmono hab hfree (p := Ξ.degree)
      ((Ξ.knot_le_expandedKnot_iff hadm i I).mpr hgt.le)
    have hcnt := knotCountIn_expandedKnot_le_of_sub_Ico hadm hi_lt (I := I)
      (a := Ξ.prevCumMult i + 1) (b := Ξ.cumMult i) (fun j _ _ _ _ ↦ by omega)
    exact iteratedDeriv_eval_eq_zero_of_X_sub_C_pow_dvd hdvd (by omega)
  · have := hΞ.knotRegularity_add_two_le_prevCumMult hi_pos hi_lt
    rw [basisPoly_eq_zero_of_le_left hmono hab
      ((Ξ.expandedKnot_le_knot_iff hadm hi_lt _).mpr (by omega : I + Ξ.degree + 1 < Ξ.cumMult i))]
    simp

/-- Vanishing of the `m`-th derivative jump `derivJumpAt` at an interior knot of an open knot
vector for every order `m ≤ knotRegularity i + 1` and every `I ∉ activeJumpIndices Ξ i`. -/
theorem derivJumpAt_eq_zero_of_notMem_activeJumpIndices_of_le {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    {m I : ℕ} (hm : m ≤ Ξ.knotRegularity i + 1) (hI : I ∉ Ξ.activeJumpIndices i) :
    Ξ.derivJumpAt i hi_pos hi_lt m I = 0 := by
  rw [derivJumpAt_def, leftDerivAt_eq_zero_of_notMem_activeJumpIndices hΞ hi_pos hi_lt hm hI,
    rightDerivAt_eq_zero_of_notMem_activeJumpIndices hΞ hi_pos hi_lt hm hI, sub_self]

/-- **Exact active derivative-jump support theorem**: at an interior knot `i` of an open knot
vector `Ξ`, the `(knotRegularity i + 1)`-th derivative jump of every B-spline with index
`I ∉ activeJumpIndices Ξ i` vanishes identically. -/
theorem derivJumpAt_eq_zero_of_notMem_activeJumpIndices {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    {i : Fin (Ξ.numIntervals + 1)} (hi_pos : 0 < i.val) (hi_lt : i.val < Ξ.numIntervals)
    {I : ℕ} (hI : I ∉ Ξ.activeJumpIndices i) :
    Ξ.derivJumpAt i hi_pos hi_lt (Ξ.knotRegularity i + 1) I = 0 :=
  derivJumpAt_eq_zero_of_notMem_activeJumpIndices_of_le hΞ hi_pos hi_lt le_rfl hI

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Concrete two-span cubic (`degree = 3`) knot vector on `[0, 2]` with breakpoints `0, 1, 2`,
clamped boundary multiplicities `4`, and interior multiplicity `r` at breakpoint `1`. -/
def cubicTwoSpan (r : ℕ) : KnotVector where
  numIntervals := 2
  knot := fun i ↦ (i.val : ℝ)
  mult := fun i ↦ if i.val = 1 then r else 4
  degree := 3

theorem cubicTwoSpan_def (r : ℕ) :
    cubicTwoSpan r = ⟨2, fun i ↦ (i.val : ℝ), fun i ↦ if i.val = 1 then r else 4, 3⟩ := rfl

/-- `cubicTwoSpan r` is an open cubic knot vector for every interior multiplicity `1 ≤ r ≤ 3`. -/
theorem isOpen_cubicTwoSpan {r : ℕ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) : (cubicTwoSpan r).IsOpen := by
  refine ⟨⟨Nat.zero_lt_two, fun _ _ hij ↦ Nat.cast_lt.mpr hij, fun i ↦ ?_, fun i ↦ ?_⟩,
    by simp [cubicTwoSpan], by simp [cubicTwoSpan], fun i hi_pos hi_lt ↦ ?_⟩
  · dsimp only [cubicTwoSpan]; split_ifs <;> omega
  · dsimp only [cubicTwoSpan]; split_ifs <;> omega
  · have hi1 : i.val = 1 := by change i.val < 2 at hi_lt; omega
    simp [cubicTwoSpan, hi1, hr3]

private abbrev cubicMid (r : ℕ) : Fin ((cubicTwoSpan r).numIntervals + 1) :=
  ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩

private lemma cubicTwoSpan_cumMult (r : ℕ) :
    (cubicTwoSpan r).prevCumMult 0 = 0 ∧ (cubicTwoSpan r).cumMult 0 = 4 ∧
      (cubicTwoSpan r).prevCumMult (cubicMid r) = 4 ∧
      (cubicTwoSpan r).cumMult (cubicMid r) = 4 + r ∧
      (cubicTwoSpan r).prevCumMult ⟨2, Nat.lt_succ_self 2⟩ = 4 + r ∧
      (cubicTwoSpan r).cumMult ⟨2, Nat.lt_succ_self 2⟩ = 8 + r := by
  have hc0 : (cubicTwoSpan r).cumMult 0 = 4 := by rw [cumMult_zero]; simp [cubicTwoSpan]
  have hp1 : (cubicTwoSpan r).prevCumMult (cubicMid r) = 4 :=
    ((cubicTwoSpan r).prevCumMult_succ ⟨0, Nat.zero_lt_two⟩).trans hc0
  have hc1 : (cubicTwoSpan r).cumMult (cubicMid r) = 4 + r := by
    rw [← (cubicTwoSpan r).prevCumMult_add_mult (cubicMid r), hp1]; simp [cubicTwoSpan]
  have hp2 : (cubicTwoSpan r).prevCumMult ⟨2, Nat.lt_succ_self 2⟩ = 4 + r :=
    ((cubicTwoSpan r).prevCumMult_succ ⟨1, Nat.lt_succ_self 1⟩).trans hc1
  have hc2 : (cubicTwoSpan r).cumMult ⟨2, Nat.lt_succ_self 2⟩ = 8 + r := by
    rw [← (cubicTwoSpan r).prevCumMult_add_mult ⟨2, Nat.lt_succ_self 2⟩, hp2]
    simp [cubicTwoSpan]; omega
  exact ⟨prevCumMult_zero _, hc0, hp1, hc1, hp2, hc2⟩

private lemma cubicTwoSpan_expanded_eq (r idx : ℕ) :
    (cubicTwoSpan r).expandedKnot idx = if idx < 4 then 0 else if idx < 4 + r then 1 else 2 := by
  have hc := cubicTwoSpan_cumMult r
  split_ifs with h1 h2
  · simpa [cubicTwoSpan] using (cubicTwoSpan r).expandedKnot_eq_of_mem_block (i := 0) (by omega)
      (by omega)
  · simpa [cubicTwoSpan] using (cubicTwoSpan r).expandedKnot_eq_of_mem_block (i := cubicMid r)
      (by omega) (by omega)
  · by_cases h3 : idx < 8 + r
    · simpa [cubicTwoSpan] using (cubicTwoSpan r).expandedKnot_eq_of_mem_block
        (i := ⟨2, Nat.lt_succ_self 2⟩) (by omega) (by omega)
    · have : (cubicTwoSpan r).totalKnots = 8 + r := by rw [← cumMult_last]; exact hc.2.2.2.2.2
      simpa [cubicTwoSpan] using (cubicTwoSpan r).expandedKnot_eq_last_of_ge (by omega)

/-- Exact active jump index sets for `cubicTwoSpan` at interior knot `1` across all three interior
regularities `α = 0` (`r = 3`), `α = 1` (`r = 2`), and `α = 2` (`r = 1`). -/
theorem activeJumpIndices_cubicTwoSpan :
    (cubicTwoSpan 3).activeJumpIndices ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩ = {2, 3, 4} ∧
      (cubicTwoSpan 2).activeJumpIndices ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩ = {1, 2, 3, 4} ∧
      (cubicTwoSpan 1).activeJumpIndices ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩ =
        {0, 1, 2, 3, 4} := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [activeJumpIndices_def, (cubicTwoSpan_cumMult _).2.2.1, knotRegularity_def]
    simp only [cubicTwoSpan]; decide

private lemma cubicTwoSpan_derivJumpAt (r m I : ℕ) :
    (cubicTwoSpan r).derivJumpAt (cubicMid r) Nat.zero_lt_one (Nat.lt_succ_self 1) m I =
      iteratedDeriv m (fun x ↦ (basisPoly (cubicTwoSpan r).expandedKnot 1 2 3 I).eval x) 1 -
      iteratedDeriv m (fun x ↦ (basisPoly (cubicTwoSpan r).expandedKnot 0 1 3 I).eval x) 1 := by
  simp only [derivJumpAt, rightDerivAt, leftDerivAt, cubicTwoSpan]; norm_num

/-- **Sharpness witness (`C^2` cubic, `α = 2`, bandwidth `4`)**: for `cubicTwoSpan 1`, both
extremal active indices `I = 0` and `I = 4` have nonzero third-derivative jump `6` at knot `1`. -/
theorem exists_cubic_c2_jump_sharpness :
    let i : Fin ((cubicTwoSpan 1).numIntervals + 1) := ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩
    (cubicTwoSpan 1).IsOpen ∧ (cubicTwoSpan 1).knotRegularity i = 2 ∧
      (cubicTwoSpan 1).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 3 0 = 6 ∧
      (cubicTwoSpan 1).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 3 4 = 6 ∧
      (cubicTwoSpan 1).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 3 0 ≠ 0 ∧
      (cubicTwoSpan 1).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 3 4 ≠ 0 := by
  intro i
  have hopen := isOpen_cubicTwoSpan (r := 1) (by omega) (by omega)
  have hmono := expandedKnot_monotone hopen.isAdmissible
  have hL0 : basisPoly (cubicTwoSpan 1).expandedKnot 0 1 3 0 =
      -((Polynomial.X - Polynomial.C (1 : ℝ)) ^ 3) := by
    simp only [basisPoly_succ, basisPoly_zero, cubicTwoSpan_expanded_eq]; norm_num; ring
  have hR4 : basisPoly (cubicTwoSpan 1).expandedKnot 1 2 3 4 =
      (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 3 := by
    simp only [basisPoly_succ, basisPoly_zero, cubicTwoSpan_expanded_eq]; norm_num; ring
  have hJ0 : (cubicTwoSpan 1).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 3 0 = 6 := by
    rw [cubicTwoSpan_derivJumpAt,
      basisPoly_eq_zero_of_le_left hmono (by norm_num) (by simp [cubicTwoSpan_expanded_eq]),
      hL0, Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
      Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, map_zero, map_neg,
      Polynomial.eval_zero, Polynomial.eval_neg, Polynomial.eval_hasseDeriv_X_sub_C_pow]
    simp [Nat.factorial]
  have hJ4 : (cubicTwoSpan 1).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 3 4 = 6 := by
    rw [cubicTwoSpan_derivJumpAt, hR4,
      basisPoly_eq_zero_of_right_le hmono (by norm_num) (by simp [cubicTwoSpan_expanded_eq]),
      Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
      Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, map_zero,
      Polynomial.eval_zero, Polynomial.eval_hasseDeriv_X_sub_C_pow]
    simp [Nat.factorial]
  exact ⟨hopen, by simp [i, knotRegularity, cubicTwoSpan], hJ0, hJ4, by rw [hJ0]; norm_num,
    by rw [hJ4]; norm_num⟩

/-- **Sharpness witness (`C^0` cubic, `α = 0`, bandwidth `2`)**: for `cubicTwoSpan 3`, both
extremal active indices `I = 2` and `I = 4` have nonzero first-derivative jump `3` at knot `1`. -/
theorem exists_cubic_c0_jump_sharpness :
    let i : Fin ((cubicTwoSpan 3).numIntervals + 1) := ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩
    (cubicTwoSpan 3).IsOpen ∧ (cubicTwoSpan 3).knotRegularity i = 0 ∧
      (cubicTwoSpan 3).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 1 2 = 3 ∧
      (cubicTwoSpan 3).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 1 4 = 3 ∧
      (cubicTwoSpan 3).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 1 2 ≠ 0 ∧
      (cubicTwoSpan 3).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 1 4 ≠ 0 := by
  intro i
  have hopen := isOpen_cubicTwoSpan (r := 3) (by omega) (by omega)
  have hmono := expandedKnot_monotone hopen.isAdmissible
  have hL2 : basisPoly (cubicTwoSpan 3).expandedKnot 0 1 3 2 =
      3 * Polynomial.X ^ 2 * (1 - Polynomial.X) := by
    simp only [basisPoly_succ, basisPoly_zero, cubicTwoSpan_expanded_eq]; norm_num; ring
  have hR4 : basisPoly (cubicTwoSpan 3).expandedKnot 1 2 3 4 =
      3 * (Polynomial.X - 1) * (Polynomial.C 2 - Polynomial.X) ^ 2 := by
    simp only [basisPoly_succ, basisPoly_zero, cubicTwoSpan_expanded_eq]; norm_num; ring
  have hJ2 : (cubicTwoSpan 3).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 1 2 = 3 := by
    rw [cubicTwoSpan_derivJumpAt,
      basisPoly_eq_zero_of_le_left hmono (by norm_num) (by simp [cubicTwoSpan_expanded_eq]),
      hL2, Polynomial.iteratedDeriv, Polynomial.iteratedDeriv]
    simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow]
  have hJ4 : (cubicTwoSpan 3).derivJumpAt i Nat.zero_lt_one (Nat.lt_succ_self 1) 1 4 = 3 := by
    rw [cubicTwoSpan_derivJumpAt, hR4,
      basisPoly_eq_zero_of_right_le hmono (by norm_num) (by simp [cubicTwoSpan_expanded_eq]),
      Polynomial.iteratedDeriv, Polynomial.iteratedDeriv]
    simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow]; norm_num
  exact ⟨hopen, by simp [i, knotRegularity, cubicTwoSpan], hJ2, hJ4, by rw [hJ2]; norm_num,
    by rw [hJ4]; norm_num⟩

/-- Negative witness: `cubicTwoSpan 0` fails admissibility (zero interior multiplicity) and is
therefore not open. -/
theorem not_isAdmissible_cubicTwoSpan_zero :
    ¬ (cubicTwoSpan 0).IsAdmissible ∧ ¬ (cubicTwoSpan 0).IsOpen := by
  have hnot : ¬ (cubicTwoSpan 0).IsAdmissible := fun h ↦ by
    have hpos := h.mult_pos (cubicMid 0); simp [cubicTwoSpan] at hpos
  exact ⟨hnot, fun h ↦ hnot h.isAdmissible⟩

/-- Separation witness: `cubicTwoSpan 4` is admissible (`mult i ≤ degree + 1`) yet not open
(interior multiplicity `4 > degree = 3`). -/
theorem isAdmissible_and_not_isOpen_cubicTwoSpan_four :
    (cubicTwoSpan 4).IsAdmissible ∧ ¬ (cubicTwoSpan 4).IsOpen := by
  refine ⟨⟨Nat.zero_lt_two, fun _ _ hij ↦ Nat.cast_lt.mpr hij, fun i ↦ ?_, fun i ↦ ?_⟩, fun h ↦ ?_⟩
  · dsimp only [cubicTwoSpan]; split_ifs <;> omega
  · dsimp only [cubicTwoSpan]; split_ifs <;> omega
  · have hle := h.mult_interior_le (i := cubicMid 4) Nat.zero_lt_one (Nat.lt_succ_self 1)
    simp [cubicTwoSpan] at hle

end KnotVector

end BSpline
