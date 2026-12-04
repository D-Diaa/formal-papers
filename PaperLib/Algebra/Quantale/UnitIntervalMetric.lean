module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Lawvere Unit-Interval Quantale and Quantitative Non-Expansiveness

This module develops the truncated-arithmetic truth-value algebra on the closed unit interval
`[0, 1]` (`unitInterval`), its opposite-ordered commutative integral unital quantale structure
`Quantale.UnitIntervalQuantale` (Lawvere's `[0, 1]`-enriched metric truth-value quantale), and
quantitative non-expansiveness inequalities for the quantale connectives, `ℝ≥0∞`-scaling,
lattice operations, infima/suprema, and 1-bounded pseudometrics.

All proofs use standard Lean axioms only.

## Main declarations

- Truth-value connectives on `unitInterval`:
  `Quantale.qAdd`, `Quantale.qImp`, `Quantale.qNeg`, `Quantale.qScale`,
  `Quantale.qAnd`, `Quantale.qOr`.
- Algebraic, residuation, negation, and scaling laws:
  `Quantale.qAdd_comm`, `Quantale.qAdd_assoc`, `Quantale.qAdd_mono`,
  `Quantale.le_qAdd_iff_qImp_le`, `Quantale.qImp_one`, `Quantale.qImp_eq_qNeg_iff`,
  `Quantale.qScale_qAdd_le`, `Quantale.qScale_add_le`, `Quantale.qScale_mul_le`,
  `Quantale.qScale_mul_eq_of_le_one_or_one_le`, `Quantale.qScale_sInf`, `Quantale.qScale_sSup`.
- Lawvere quantale carrier:
  `Quantale.UnitIntervalQuantale`, `Quantale.UnitIntervalQuantale.instLinearOrder`,
  `Quantale.UnitIntervalQuantale.instCompleteLattice`,
  `Quantale.UnitIntervalQuantale.instCommMonoid`,
  `Quantale.UnitIntervalQuantale.instIsQuantale`,
  `Quantale.UnitIntervalQuantale.qImpObj`,
  `Quantale.UnitIntervalQuantale.mul_le_iff_le_qImpObj`.
- Non-expansiveness inequalities:
  `Quantale.dist_qAdd_le`, `Quantale.dist_qImp_le`, `Quantale.dist_qNeg_eq`,
  `Quantale.dist_qScale_le`, `Quantale.dist_max_le`, `Quantale.dist_min_le`,
  `Quantale.dist_iSup_le`, `Quantale.dist_iInf_le`, `Quantale.dist_metric_le_tensor`.
- Explicit witnesses:
  `Quantale.qAdd_half_three_quarters`, `Quantale.qImp_quarter_three_quarters`,
  `Quantale.exists_not_idempotent_unitIntervalQuantale`, `Quantale.exists_qScale_mul_ne`.
-/

public section

open scoped ENNReal

namespace Quantale

/-! ### Private real-interval helpers -/

private lemma unitInterval_bddBelow (s : Set unitInterval) :
    BddBelow ((Subtype.val : unitInterval → ℝ) '' s) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.2.1⟩

private lemma unitInterval_bddAbove (s : Set unitInterval) :
    BddAbove ((Subtype.val : unitInterval → ℝ) '' s) :=
  ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩

private lemma unitInterval_sInf_mem {s : Set unitInterval} (hs : s.Nonempty) :
    sInf ((Subtype.val : unitInterval → ℝ) '' s) ∈ unitInterval := by
  refine ⟨le_csInf (hs.image Subtype.val) ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2.1
  · obtain ⟨x, hx⟩ := hs
    exact le_trans (csInf_le (unitInterval_bddBelow s) ⟨x, hx, rfl⟩) x.2.2

private lemma unitInterval_sSup_mem {s : Set unitInterval} (hs : s.Nonempty) :
    sSup ((Subtype.val : unitInterval → ℝ) '' s) ∈ unitInterval := by
  refine ⟨?_, csSup_le (hs.image Subtype.val) ?_⟩
  · obtain ⟨x, hx⟩ := hs
    exact le_trans x.2.1 (le_csSup (unitInterval_bddAbove s) ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, _, rfl⟩; exact x.2.2

private lemma coe_unitInterval_sInf {s : Set unitInterval} (hs : s.Nonempty) :
    ((sInf s : unitInterval) : ℝ) = sInf ((Subtype.val : unitInterval → ℝ) '' s) := by
  apply le_antisymm
  · refine le_csInf (hs.image Subtype.val) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact csInf_le ⟨(0 : unitInterval), fun y _ ↦ y.2.1⟩ hx
  · change (⟨sInf ((Subtype.val : unitInterval → ℝ) '' s), unitInterval_sInf_mem hs⟩ :
      unitInterval) ≤ sInf s
    exact le_csInf hs fun x hx ↦ csInf_le (unitInterval_bddBelow s) ⟨x, hx, rfl⟩

private lemma coe_unitInterval_sSup {s : Set unitInterval} (hs : s.Nonempty) :
    ((sSup s : unitInterval) : ℝ) = sSup ((Subtype.val : unitInterval → ℝ) '' s) := by
  apply le_antisymm
  · change sSup s ≤
      (⟨sSup ((Subtype.val : unitInterval → ℝ) '' s), unitInterval_sSup_mem hs⟩ : unitInterval)
    exact csSup_le hs fun x hx ↦ le_csSup (unitInterval_bddAbove s) ⟨x, hx, rfl⟩
  · refine csSup_le (hs.image Subtype.val) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_csSup ⟨(1 : unitInterval), fun y _ ↦ y.2.2⟩ hx

private lemma coe_unitInterval_iInf {ι : Sort*} [Nonempty ι] (f : ι → unitInterval) :
    ((⨅ i, f i : unitInterval) : ℝ) = ⨅ i, (f i : ℝ) := by
  rw [iInf, coe_unitInterval_sInf (Set.range_nonempty f), iInf, ← Set.range_comp]; rfl

private lemma coe_unitInterval_iSup {ι : Sort*} [Nonempty ι] (f : ι → unitInterval) :
    ((⨆ i, f i : unitInterval) : ℝ) = ⨆ i, (f i : ℝ) := by
  rw [iSup, coe_unitInterval_sSup (Set.range_nonempty f), iSup, ← Set.range_comp]; rfl

/-! ### Truth-value operations on the unit interval -/

/-- Truncated sum `x ⊕ y = min (x + y) 1` on `unitInterval`. -/
def qAdd (x y : unitInterval) : unitInterval :=
  ⟨min ((x : ℝ) + (y : ℝ)) 1,
    le_min (add_nonneg x.2.1 y.2.1) zero_le_one,
    min_le_right _ _⟩

/-- Definitional formula for `Quantale.qAdd`. -/
theorem qAdd_def (x y : unitInterval) :
    qAdd x y = ⟨min ((x : ℝ) + (y : ℝ)) 1,
      le_min (add_nonneg x.2.1 y.2.1) zero_le_one, min_le_right _ _⟩ := by
  rfl

/-- Real value of `Quantale.qAdd`. -/
@[simp, grind =]
theorem coe_qAdd (x y : unitInterval) :
    (qAdd x y : ℝ) = min ((x : ℝ) + (y : ℝ)) 1 := by
  rfl

/-- Truncated reversed subtraction `x ⊸ y = max (y - x) 0` on `unitInterval`. -/
def qImp (x y : unitInterval) : unitInterval :=
  ⟨max ((y : ℝ) - (x : ℝ)) 0,
    le_max_right _ _,
    max_le (by linarith [x.2.1, y.2.2]) zero_le_one⟩

/-- Definitional formula for `Quantale.qImp`. -/
theorem qImp_def (x y : unitInterval) :
    qImp x y = ⟨max ((y : ℝ) - (x : ℝ)) 0,
      le_max_right _ _, max_le (by linarith [x.2.1, y.2.2]) zero_le_one⟩ := by
  rfl

/-- Real value of `Quantale.qImp`. -/
@[simp, grind =]
theorem coe_qImp (x y : unitInterval) :
    (qImp x y : ℝ) = max ((y : ℝ) - (x : ℝ)) 0 := by
  rfl

/-- Involutive Łukasiewicz negation `¬ x = 1 - x` on `unitInterval`. -/
def qNeg (x : unitInterval) : unitInterval :=
  unitInterval.symm x

/-- Definitional formula for `Quantale.qNeg`. -/
theorem qNeg_def (x : unitInterval) : qNeg x = unitInterval.symm x := by
  rfl

/-- Real value of `Quantale.qNeg`. -/
@[simp, grind =]
theorem coe_qNeg (x : unitInterval) : (qNeg x : ℝ) = 1 - (x : ℝ) := by
  exact unitInterval.coe_symm_eq x

/-- Extended nonnegative scalar multiplication on `unitInterval`, truncating at `1` and sending
`⊤` to `0` on `0` and `1` on positive values. -/
noncomputable def qScale (r : ℝ≥0∞) (x : unitInterval) : unitInterval :=
  if r = 0 then 0
  else if r = ⊤ then
    if (x : ℝ) = 0 then 0 else 1
  else
    ⟨min (r.toReal * (x : ℝ)) 1,
      le_min (mul_nonneg ENNReal.toReal_nonneg x.2.1) zero_le_one,
      min_le_right _ _⟩

/-- Definitional formula for `Quantale.qScale`. -/
theorem qScale_def (r : ℝ≥0∞) (x : unitInterval) :
    qScale r x =
      if r = 0 then 0
      else if r = ⊤ then
        if (x : ℝ) = 0 then 0 else 1
      else
        ⟨min (r.toReal * (x : ℝ)) 1,
          le_min (mul_nonneg ENNReal.toReal_nonneg x.2.1) zero_le_one,
          min_le_right _ _⟩ := by
  rfl

/-- Scaling by `0` yields `0`. -/
@[simp, grind =]
theorem qScale_zero (x : unitInterval) : qScale 0 x = 0 := by
  simp [qScale_def]

/-- Scaling `0` by any extended nonnegative scalar yields `0`. -/
@[simp, grind =]
theorem qScale_zero_right (r : ℝ≥0∞) : qScale r 0 = 0 := by
  rw [qScale_def]
  split_ifs
  · rfl
  · rfl
  · simp_all
  · ext; simp

/-- Scaling by `⊤` acts as the indicator of positivity. -/
@[simp, grind =]
theorem qScale_top (x : unitInterval) :
    qScale ⊤ x = if (x : ℝ) = 0 then 0 else 1 := by
  rw [qScale_def]; simp

/-- Real value of `Quantale.qScale` for a finite scalar `r ≠ ⊤`. -/
@[simp, grind =]
theorem coe_qScale_of_ne_top {r : ℝ≥0∞} (hr : r ≠ ⊤) (x : unitInterval) :
    (qScale r x : ℝ) = min (r.toReal * (x : ℝ)) 1 := by
  rw [qScale_def]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]

/-- Scaling by `1` is the identity. -/
@[simp, grind =]
theorem qScale_one (x : unitInterval) : qScale 1 x = x := by
  ext
  rw [coe_qScale_of_ne_top ENNReal.one_ne_top]
  simp [x.2.2]

/-- Conjunction on `unitInterval` (lattice meet in the reverse quantale order). -/
def qAnd (x y : unitInterval) : unitInterval :=
  max x y

/-- Definitional formula for `Quantale.qAnd`. -/
theorem qAnd_def (x y : unitInterval) : qAnd x y = max x y := by
  rfl

/-- Real value of `Quantale.qAnd`. -/
@[simp, grind =]
theorem coe_qAnd (x y : unitInterval) : (qAnd x y : ℝ) = max (x : ℝ) (y : ℝ) := by
  rfl

/-- Disjunction on `unitInterval` (lattice join in the reverse quantale order). -/
def qOr (x y : unitInterval) : unitInterval :=
  min x y

/-- Definitional formula for `Quantale.qOr`. -/
theorem qOr_def (x y : unitInterval) : qOr x y = min x y := by
  rfl

/-- Real value of `Quantale.qOr`. -/
@[simp, grind =]
theorem coe_qOr (x y : unitInterval) : (qOr x y : ℝ) = min (x : ℝ) (y : ℝ) := by
  rfl

/-! ### Algebraic, order, residuation, and negation laws -/

/-- Commutativity of truncated addition `qAdd`. -/
theorem qAdd_comm (x y : unitInterval) : qAdd x y = qAdd y x := by
  ext; simp [add_comm]

/-- Associativity of truncated addition `qAdd`. -/
theorem qAdd_assoc (x y z : unitInterval) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  ext
  simp only [coe_qAdd]
  have hx := x.2.1; have hy := y.2.1; have hz := z.2.1
  rcases le_total ((x : ℝ) + (y : ℝ)) 1 with hxy | hxy <;>
    rcases le_total ((y : ℝ) + (z : ℝ)) 1 with hyz | hyz
  · rw [min_eq_left hxy, min_eq_left hyz, add_assoc]
  · rw [min_eq_left hxy, min_eq_right hyz, min_eq_right (by linarith),
      min_eq_right (by linarith)]
  · rw [min_eq_right hxy, min_eq_left hyz, min_eq_right (by linarith),
      min_eq_right (by linarith)]
  · rw [min_eq_right hxy, min_eq_right hyz, min_eq_right (by linarith),
      min_eq_right (by linarith)]

/-- Right identity for `qAdd`. -/
@[simp, grind =]
theorem qAdd_zero (x : unitInterval) : qAdd x 0 = x := by
  ext; simp [x.2.2]

/-- Left identity for `qAdd`. -/
@[simp, grind =]
theorem zero_qAdd (x : unitInterval) : qAdd 0 x = x := by
  ext; simp [x.2.2]

/-- Right absorbing element `1` for `qAdd`. -/
@[simp, grind =]
theorem qAdd_one (x : unitInterval) : qAdd x 1 = 1 := by
  ext
  simp only [coe_qAdd, Set.Icc.coe_one, min_eq_right_iff]
  linarith [x.2.1]

/-- Left absorbing element `1` for `qAdd`. -/
@[simp, grind =]
theorem one_qAdd (x : unitInterval) : qAdd 1 x = 1 := by
  rw [qAdd_comm, qAdd_one]

/-- Monotonicity of `qAdd` in both arguments. -/
theorem qAdd_mono {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    qAdd x₁ y₁ ≤ qAdd x₂ y₂ := by
  change (qAdd x₁ y₁ : ℝ) ≤ (qAdd x₂ y₂ : ℝ)
  simp only [coe_qAdd]
  exact min_le_min_right 1 (add_le_add hx hy)

/-- Residuation (Galois connection in the opposite order): `z ≤ x ⊕ y ↔ y ⊸ z ≤ x`. -/
theorem le_qAdd_iff_qImp_le (x y z : unitInterval) :
    z ≤ qAdd x y ↔ qImp y z ≤ x := by
  change (z : ℝ) ≤ min ((x : ℝ) + (y : ℝ)) 1 ↔ max ((z : ℝ) - (y : ℝ)) 0 ≤ (x : ℝ)
  constructor
  · intro h
    exact max_le (by linarith [h.trans (min_le_left _ _)]) x.2.1
  · intro h
    exact le_min (by linarith [(le_max_left _ _).trans h]) z.2.2

/-- Antitonicity of `qImp` in its first argument. -/
theorem qImp_anti_left {x₁ x₂ : unitInterval} (hx : x₁ ≤ x₂) (y : unitInterval) :
    qImp x₂ y ≤ qImp x₁ y := by
  change max ((y : ℝ) - (x₂ : ℝ)) 0 ≤ max ((y : ℝ) - (x₁ : ℝ)) 0
  exact max_le_max_right 0 (sub_le_sub_left (Subtype.coe_le_coe.mpr hx) (y : ℝ))

/-- Monotonicity of `qImp` in its second argument. -/
theorem qImp_mono_right (x : unitInterval) {y₁ y₂ : unitInterval} (hy : y₁ ≤ y₂) :
    qImp x y₁ ≤ qImp x y₂ := by
  change max ((y₁ : ℝ) - (x : ℝ)) 0 ≤ max ((y₂ : ℝ) - (x : ℝ)) 0
  exact max_le_max_right 0 (sub_le_sub_right (Subtype.coe_le_coe.mpr hy) (x : ℝ))

/-- Implication into `1` is Łukasiewicz negation. -/
@[simp, grind =]
theorem qImp_one (x : unitInterval) : qImp x 1 = qNeg x := by
  ext
  simp only [coe_qImp, Set.Icc.coe_one, coe_qNeg, max_eq_left_iff]
  linarith [x.2.2]

/-- Implication from `0` is the identity. -/
@[simp, grind =]
theorem qImp_zero_left (y : unitInterval) : qImp 0 y = y := by
  ext; simp [y.2.1]

/-- Implication into `0` is `0`. -/
@[simp, grind =]
theorem qImp_zero_right (x : unitInterval) : qImp x 0 = 0 := by
  ext
  simp only [coe_qImp, Set.Icc.coe_zero, zero_sub, max_eq_right_iff]
  linarith [x.2.1]

/-- Implication from `1` is `0`. -/
@[simp, grind =]
theorem qImp_one_left (y : unitInterval) : qImp 1 y = 0 := by
  ext
  simp only [coe_qImp, Set.Icc.coe_one, Set.Icc.coe_zero, max_eq_right_iff]
  linarith [y.2.2]

/-- Self-implication vanishes. -/
@[simp, grind =]
theorem qImp_self (x : unitInterval) : qImp x x = 0 := by
  ext; simp

/-- Characterization of vanishing implication. -/
theorem qImp_eq_zero_iff (x y : unitInterval) : qImp x y = 0 ↔ y ≤ x := by
  rw [Subtype.ext_iff, coe_qImp, Set.Icc.coe_zero, max_eq_right_iff, sub_nonpos]
  rfl

/-- Double negation law for `qNeg`. -/
@[simp, grind =]
theorem qNeg_qNeg (x : unitInterval) : qNeg (qNeg x) = x := by
  exact unitInterval.symm_symm x

/-- Negation of `0` is `1`. -/
@[simp, grind =]
theorem qNeg_zero : qNeg 0 = 1 := by
  exact unitInterval.symm_zero

/-- Negation of `1` is `0`. -/
@[simp, grind =]
theorem qNeg_one : qNeg 1 = 0 := by
  exact unitInterval.symm_one

/-- Characterization of when `qImp x y` equals `qNeg x`. -/
theorem qImp_eq_qNeg_iff (x y : unitInterval) : qImp x y = qNeg x ↔ x = 1 ∨ y = 1 := by
  constructor
  · intro h
    by_cases hx : x = 1
    · exact Or.inl hx
    · right
      have hlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun h1 ↦ hx (Subtype.ext h1))
      have hval : max ((y : ℝ) - (x : ℝ)) 0 = 1 - (x : ℝ) := congrArg Subtype.val h
      have hyx : (y : ℝ) - (x : ℝ) = 1 - (x : ℝ) := by
        rcases le_total ((y : ℝ) - (x : ℝ)) 0 with hle | hge
        · rw [max_eq_right hle] at hval; linarith
        · rwa [max_eq_left hge] at hval
      ext
      rw [Set.Icc.coe_one]
      linarith
  · rintro (rfl | rfl) <;> simp

/-- Law of excluded middle in truncated arithmetic: `x ⊕ ¬ x = 1`. -/
@[simp]
theorem qAdd_qNeg_self (x : unitInterval) : qAdd x (qNeg x) = 1 := by
  ext; simp

/-- Order-reversing property of `qNeg`. -/
theorem qNeg_le_qNeg_iff (x y : unitInterval) : qNeg x ≤ qNeg y ↔ y ≤ x := by
  exact unitInterval.symm_le_symm

/-! ### Scaling laws -/

private lemma qScale_top_eq_one_of_ne_zero {x : unitInterval} (hx : (x : ℝ) ≠ 0) :
    qScale ⊤ x = 1 := by
  rw [qScale_top]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx)

/-- Monotonicity of `qScale` in the scalar argument. -/
theorem qScale_mono_left {r s : ℝ≥0∞} (h : r ≤ s) (x : unitInterval) :
    qScale r x ≤ qScale s x := by
  by_cases hs : s = ⊤
  · subst hs
    rw [qScale_top]
    split_ifs with hx
    · have hx0 : x = 0 := Subtype.ext hx
      subst hx0; simp
    · exact unitInterval.le_one'
  · have hr : r ≠ ⊤ := ne_top_of_le_ne_top hs h
    change (qScale r x : ℝ) ≤ (qScale s x : ℝ)
    rw [coe_qScale_of_ne_top hr, coe_qScale_of_ne_top hs]
    exact min_le_min_right 1
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hs h) x.2.1)

/-- Monotonicity of `qScale` in the truth-value argument. -/
theorem qScale_mono_right (r : ℝ≥0∞) {x y : unitInterval} (h : x ≤ y) :
    qScale r x ≤ qScale r y := by
  by_cases hr : r = ⊤
  · subst hr
    by_cases hx : (x : ℝ) = 0
    · have hx0 : x = 0 := Subtype.ext hx
      subst hx0; simp
    · have hy : (y : ℝ) ≠ 0 := fun h0 ↦ hx (le_antisymm (h0 ▸ (h : (x : ℝ) ≤ (y : ℝ))) x.2.1)
      rw [qScale_top_eq_one_of_ne_zero hx, qScale_top_eq_one_of_ne_zero hy]
  · change (qScale r x : ℝ) ≤ (qScale r y : ℝ)
    rw [coe_qScale_of_ne_top hr, coe_qScale_of_ne_top hr]
    exact min_le_min_right 1 (mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg)

private lemma min_add_le_min_min_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a + b) :
    min c 1 ≤ min (min a 1 + min b 1) 1 := by
  rcases le_total a 1 with ha1 | ha1
  · rcases le_total b 1 with hb1 | hb1
    · rw [min_eq_left ha1, min_eq_left hb1]
      exact min_le_min_right 1 hc
    · have hR : min (min a 1 + min b 1) 1 = 1 :=
        min_eq_right (by linarith [le_min ha zero_le_one, min_eq_right hb1])
      rw [hR]
      exact min_le_right _ _
  · have hR : min (min a 1 + min b 1) 1 = 1 :=
      min_eq_right (by linarith [le_min hb zero_le_one, min_eq_right ha1])
    rw [hR]
    exact min_le_right _ _

/-- Subadditivity of `qScale` over `qAdd`. -/
theorem qScale_qAdd_le (r : ℝ≥0∞) (x y : unitInterval) :
    qScale r (qAdd x y) ≤ qAdd (qScale r x) (qScale r y) := by
  by_cases hr : r = ⊤
  · subst hr
    by_cases hx : (x : ℝ) = 0
    · have hx0 : x = 0 := Subtype.ext hx
      subst hx0; simp
    · rw [qScale_top_eq_one_of_ne_zero hx, one_qAdd]
      exact unitInterval.le_one'
  · change (qScale r (qAdd x y) : ℝ) ≤ (qAdd (qScale r x) (qScale r y) : ℝ)
    rw [coe_qScale_of_ne_top hr, coe_qAdd, coe_qAdd,
      coe_qScale_of_ne_top hr, coe_qScale_of_ne_top hr]
    refine min_add_le_min_min_add _ _ _
      (mul_nonneg ENNReal.toReal_nonneg x.2.1)
      (mul_nonneg ENNReal.toReal_nonneg y.2.1) ?_
    calc r.toReal * min ((x : ℝ) + (y : ℝ)) 1
        ≤ r.toReal * ((x : ℝ) + (y : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg
      _ = r.toReal * (x : ℝ) + r.toReal * (y : ℝ) := mul_add _ _ _

/-- Subadditivity of `qScale` in the scalar argument. -/
theorem qScale_add_le (r s : ℝ≥0∞) (x : unitInterval) :
    qScale (r + s) x ≤ qAdd (qScale r x) (qScale s x) := by
  by_cases hx : (x : ℝ) = 0
  · have hx0 : x = 0 := Subtype.ext hx
    subst hx0; simp
  · by_cases hr : r = ⊤
    · subst hr
      rw [qScale_top_eq_one_of_ne_zero hx, one_qAdd]
      exact unitInterval.le_one'
    · by_cases hs : s = ⊤
      · subst hs
        rw [qScale_top_eq_one_of_ne_zero hx, qAdd_one]
        exact unitInterval.le_one'
      · have hrs : r + s ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hr, hs⟩
        change (qScale (r + s) x : ℝ) ≤ (qAdd (qScale r x) (qScale s x) : ℝ)
        rw [coe_qScale_of_ne_top hrs, coe_qAdd,
          coe_qScale_of_ne_top hr, coe_qScale_of_ne_top hs,
          ENNReal.toReal_add hr hs, add_mul]
        exact min_add_le_min_min_add _ _ _
          (mul_nonneg ENNReal.toReal_nonneg x.2.1)
          (mul_nonneg ENNReal.toReal_nonneg x.2.1) le_rfl

/-- Sub-associativity of `qScale`: `r · (s · x) ≤ (r * s) · x`. -/
theorem qScale_mul_le (r s : ℝ≥0∞) (x : unitInterval) :
    qScale r (qScale s x) ≤ qScale (r * s) x := by
  by_cases hx : (x : ℝ) = 0
  · have hx0 : x = 0 := Subtype.ext hx
    subst hx0; simp
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hs0 : s = 0
      · subst hs0; simp
      · by_cases hr : r = ⊤
        · subst hr
          rw [ENNReal.top_mul hs0, qScale_top_eq_one_of_ne_zero hx]
          exact unitInterval.le_one'
        · by_cases hs : s = ⊤
          · subst hs
            rw [ENNReal.mul_top hr0, qScale_top_eq_one_of_ne_zero hx]
            exact unitInterval.le_one'
          · have hrs : r * s ≠ ⊤ := ENNReal.mul_ne_top hr hs
            change (qScale r (qScale s x) : ℝ) ≤ (qScale (r * s) x : ℝ)
            rw [coe_qScale_of_ne_top hr, coe_qScale_of_ne_top hs, coe_qScale_of_ne_top hrs,
              ENNReal.toReal_mul, mul_assoc]
            exact min_le_min_right 1
              (mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg)

/-- Associativity of `qScale` whenever the inner scalar is `≤ 1` or the outer scalar is `≥ 1`. -/
theorem qScale_mul_eq_of_le_one_or_one_le {r s : ℝ≥0∞} (h : s ≤ 1 ∨ 1 ≤ r) (x : unitInterval) :
    qScale r (qScale s x) = qScale (r * s) x := by
  by_cases hx : (x : ℝ) = 0
  · have hx0 : x = 0 := Subtype.ext hx
    subst hx0; simp
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hs0 : s = 0
      · subst hs0; simp
      · by_cases hr : r = ⊤
        · subst hr
          have hsx_ne : (qScale s x : ℝ) ≠ 0 := by
            by_cases hs : s = ⊤
            · subst hs
              rw [qScale_top_eq_one_of_ne_zero hx]; norm_num
            · rw [coe_qScale_of_ne_top hs]
              have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx)
              exact ne_of_gt (lt_min (mul_pos (ENNReal.toReal_pos hs0 hs) hx_pos) zero_lt_one)
          rw [ENNReal.top_mul hs0, qScale_top_eq_one_of_ne_zero hx,
            qScale_top_eq_one_of_ne_zero hsx_ne]
        · by_cases hs : s = ⊤
          · subst hs
            have h1r : 1 ≤ r := h.resolve_left (by simp)
            rw [ENNReal.mul_top hr0, qScale_top_eq_one_of_ne_zero hx]
            ext
            rw [coe_qScale_of_ne_top hr, Set.Icc.coe_one, mul_one, min_eq_right_iff]
            have := ENNReal.toReal_mono hr h1r
            simpa using this
          · have hrs : r * s ≠ ⊤ := ENNReal.mul_ne_top hr hs
            ext
            rw [coe_qScale_of_ne_top hr, coe_qScale_of_ne_top hs, coe_qScale_of_ne_top hrs,
              ENNReal.toReal_mul, mul_assoc]
            rcases h with hs1 | h1r
            · have hs_le : s.toReal ≤ 1 := by
                have := ENNReal.toReal_mono ENNReal.one_ne_top hs1
                simpa using this
              have hsx_le : s.toReal * (x : ℝ) ≤ 1 :=
                (mul_le_mul hs_le x.2.2 x.2.1 zero_le_one).trans (by norm_num)
              rw [min_eq_left hsx_le]
            · have hr_ge : 1 ≤ r.toReal := by
                have := ENNReal.toReal_mono hr h1r
                simpa using this
              rcases le_total (s.toReal * (x : ℝ)) 1 with hle | hge
              · rw [min_eq_left hle]
              · rw [min_eq_right hge, mul_one, min_eq_right hr_ge,
                  min_eq_right (by nlinarith)]

/-- Finite scalar multiplication preserves nonempty infima on `unitInterval`. -/
theorem qScale_sInf {r : ℝ≥0∞} (hr : r ≠ ⊤) {s : Set unitInterval} (hs : s.Nonempty) :
    qScale r (sInf s) = sInf (qScale r '' s) := by
  by_cases hr0 : r = 0
  · subst hr0
    have himg : qScale 0 '' s = {0} := by
      ext y; simp only [Set.mem_image, qScale_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by obtain ⟨x, hx⟩ := hs; exact ⟨x, hx, h.symm⟩⟩
    rw [qScale_zero, himg, csInf_singleton]
  · apply le_antisymm
    · refine le_csInf (hs.image (qScale r)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact qScale_mono_right r (csInf_le ⟨0, fun y _ ↦ y.2.1⟩ hx)
    · change ((sInf (qScale r '' s) : unitInterval) : ℝ) ≤ (qScale r (sInf s) : ℝ)
      rw [coe_qScale_of_ne_top hr, coe_unitInterval_sInf hs,
        coe_unitInterval_sInf (hs.image (qScale r))]
      have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
      refine le_min ?_ ?_
      · rw [← div_le_iff₀' hrpos]
        refine le_csInf (hs.image Subtype.val) ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [div_le_iff₀' hrpos]
        have hle := csInf_le (unitInterval_bddBelow (qScale r '' s))
          ⟨qScale r x, ⟨x, hx, rfl⟩, rfl⟩
        rw [coe_qScale_of_ne_top hr] at hle
        exact hle.trans (min_le_left _ _)
      · obtain ⟨x, hx⟩ := hs
        exact (csInf_le (unitInterval_bddBelow (qScale r '' s))
          ⟨qScale r x, ⟨x, hx, rfl⟩, rfl⟩).trans (qScale r x).2.2

/-- Scalar multiplication preserves nonempty suprema on `unitInterval` for every `r : ℝ≥0∞`. -/
theorem qScale_sSup (r : ℝ≥0∞) {s : Set unitInterval} (hs : s.Nonempty) :
    qScale r (sSup s) = sSup (qScale r '' s) := by
  by_cases hr0 : r = 0
  · subst hr0
    have himg : qScale 0 '' s = {0} := by
      ext y; simp only [Set.mem_image, qScale_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by obtain ⟨x, hx⟩ := hs; exact ⟨x, hx, h.symm⟩⟩
    rw [qScale_zero, himg, csSup_singleton]
  · apply le_antisymm
    · by_cases hrt : r = ⊤
      · subst hrt
        rw [qScale_top]
        split_ifs with hsup
        · exact unitInterval.nonneg'
        · have hex : ∃ x ∈ s, (x : ℝ) ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hsup
            rw [coe_unitInterval_sSup hs]
            refine le_antisymm (csSup_le (hs.image Subtype.val) ?_) ?_
            · rintro _ ⟨x, hx, rfl⟩; exact le_of_eq (hall x hx)
            · obtain ⟨x, hx⟩ := hs
              exact x.2.1.trans (le_csSup (unitInterval_bddAbove s) ⟨x, hx, rfl⟩)
          obtain ⟨x, hx, hxne⟩ := hex
          exact le_csSup ⟨1, fun y _ ↦ y.2.2⟩
            ⟨x, hx, qScale_top_eq_one_of_ne_zero hxne⟩
      · change (qScale r (sSup s) : ℝ) ≤ ((sSup (qScale r '' s) : unitInterval) : ℝ)
        rw [coe_qScale_of_ne_top hrt, coe_unitInterval_sSup hs,
          coe_unitInterval_sSup (hs.image (qScale r))]
        set M : ℝ := sSup (Subtype.val '' (qScale r '' s))
        by_contra hlt
        push Not at hlt
        have hM1 : M < 1 := hlt.trans_le (min_le_right _ _)
        have hMrs : M < r.toReal * sSup (Subtype.val '' s) := hlt.trans_le (min_le_left _ _)
        have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
        have hbound : sSup (Subtype.val '' s) ≤ M / r.toReal := by
          refine csSup_le (hs.image Subtype.val) ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [le_div_iff₀' hrpos]
          have hle : min (r.toReal * (x : ℝ)) 1 ≤ M := by
            rw [← coe_qScale_of_ne_top hrt]
            exact le_csSup (unitInterval_bddAbove (qScale r '' s))
              ⟨qScale r x, ⟨x, hx, rfl⟩, rfl⟩
          have hlt1 : r.toReal * (x : ℝ) < 1 := by
            by_contra hge; push Not at hge
            rw [min_eq_right hge] at hle; linarith
          rwa [min_eq_left hlt1.le] at hle
        rw [le_div_iff₀' hrpos] at hbound
        linarith
    · refine csSup_le (hs.image (qScale r)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact qScale_mono_right r (le_csSup ⟨1, fun y _ ↦ y.2.2⟩ hx)

/-- Finite scalar multiplication distributes over nonempty indexed infima on `unitInterval`. -/
theorem qScale_iInf {ι : Sort*} [Nonempty ι] {r : ℝ≥0∞} (hr : r ≠ ⊤) (f : ι → unitInterval) :
    qScale r (⨅ i, f i) = ⨅ i, qScale r (f i) := by
  rw [iInf, qScale_sInf hr (Set.range_nonempty f), iInf, ← Set.range_comp]; rfl

/-- Scalar multiplication distributes over nonempty indexed suprema on `unitInterval`. -/
theorem qScale_iSup {ι : Sort*} [Nonempty ι] (r : ℝ≥0∞) (f : ι → unitInterval) :
    qScale r (⨆ i, f i) = ⨆ i, qScale r (f i) := by
  rw [iSup, qScale_sSup r (Set.range_nonempty f), iSup, ← Set.range_comp]; rfl

/-! ### The Lawvere unit-interval quantale -/

/-- The Lawvere unit-interval quantale `[0, 1]ᵒᵖ` equipped with the opposite order
(`a ≤ b ↔ b.val ≤ a.val`), top `⊤ = 0`, bottom `⊥ = 1`, and multiplication `qAdd`. -/
@[ext]
structure UnitIntervalQuantale where
  /-- The underlying truth value in `[0, 1]`, ordered oppositely to the quantale order. -/
  val : unitInterval

namespace UnitIntervalQuantale

/-- Linear order on `UnitIntervalQuantale`, opposite to the standard order on `unitInterval`. -/
noncomputable instance instLinearOrder : LinearOrder UnitIntervalQuantale where
  le a b := b.val ≤ a.val
  lt a b := b.val < a.val
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := le_trans hbc hab
  le_antisymm _ _ hab hba := UnitIntervalQuantale.ext (le_antisymm hba hab)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_total a b := le_total b.val a.val
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _
  max a b := ⟨min a.val b.val⟩
  min a b := ⟨max a.val b.val⟩
  max_def a b := by
    apply UnitIntervalQuantale.ext
    dsimp only
    split_ifs with h
    · exact min_eq_right h
    · exact min_eq_left (le_of_not_ge h)
  min_def a b := by
    apply UnitIntervalQuantale.ext
    dsimp only
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (le_of_not_ge h)

/-- Order characterization on `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem le_iff (a b : UnitIntervalQuantale) : a ≤ b ↔ b.val ≤ a.val := by
  rfl

/-- Strict order characterization on `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem lt_iff (a b : UnitIntervalQuantale) : a < b ↔ b.val < a.val := by
  rfl

/-- Underlying value of a binary join in `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem val_sup (a b : UnitIntervalQuantale) : (a ⊔ b).val = min a.val b.val := by
  rfl

/-- Underlying value of a binary meet in `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem val_inf (a b : UnitIntervalQuantale) : (a ⊓ b).val = max a.val b.val := by
  rfl

/-- Complete lattice structure on `UnitIntervalQuantale`, with `⊤ = ⟨0⟩`, `⊥ = ⟨1⟩`,
`sSup S = ⟨sInf (val '' S)⟩` for nonempty `S`, and `sSup ∅ = ⟨1⟩`. -/
noncomputable instance instCompleteLattice : CompleteLattice UnitIntervalQuantale where
  __ := (inferInstance : Lattice UnitIntervalQuantale)
  top := ⟨0⟩
  bot := ⟨1⟩
  le_top a := a.val.2.1
  bot_le a := a.val.2.2
  sSup S := @ite _ S.Nonempty (Classical.propDecidable _) ⟨sInf (val '' S)⟩ ⟨1⟩
  isLUB_sSup S := by
    classical
    split_ifs with hS
    · refine ⟨fun a ha ↦ csInf_le ⟨(0 : unitInterval), fun x _ ↦ x.2.1⟩ ⟨a, ha, rfl⟩, ?_⟩
      intro b hb
      refine le_csInf (hS.image val) ?_
      rintro _ ⟨a, ha, rfl⟩; exact hb ha
    · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      subst hEmpty
      exact ⟨fun _ h ↦ False.elim h, fun b _ ↦ b.val.2.2⟩
  sInf S := @ite _ S.Nonempty (Classical.propDecidable _) ⟨sSup (val '' S)⟩ ⟨0⟩
  isGLB_sInf S := by
    classical
    split_ifs with hS
    · refine ⟨fun a ha ↦ le_csSup ⟨(1 : unitInterval), fun x _ ↦ x.2.2⟩ ⟨a, ha, rfl⟩, ?_⟩
      intro b hb
      refine csSup_le (hS.image val) ?_
      rintro _ ⟨a, ha, rfl⟩; exact hb ha
    · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      subst hEmpty
      exact ⟨fun _ h ↦ False.elim h, fun b _ ↦ b.val.2.1⟩

/-- Underlying value of `⊤` in `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem val_top : (⊤ : UnitIntervalQuantale).val = 0 := by
  rfl

/-- Underlying value of `⊥` in `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem val_bot : (⊥ : UnitIntervalQuantale).val = 1 := by
  rfl

/-- Underlying value of a nonempty supremum in `UnitIntervalQuantale`. -/
@[simp]
theorem val_sSup_of_nonempty {S : Set UnitIntervalQuantale} (hS : S.Nonempty) :
    (sSup S).val = sInf (val '' S) := by
  classical
  change (@ite _ S.Nonempty (Classical.propDecidable _)
    (⟨sInf (val '' S)⟩ : UnitIntervalQuantale) ⟨1⟩).val = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]

/-- Underlying value of a nonempty infimum in `UnitIntervalQuantale`. -/
@[simp]
theorem val_sInf_of_nonempty {S : Set UnitIntervalQuantale} (hS : S.Nonempty) :
    (sInf S).val = sSup (val '' S) := by
  classical
  change (@ite _ S.Nonempty (Classical.propDecidable _)
    (⟨sSup (val '' S)⟩ : UnitIntervalQuantale) ⟨0⟩).val = _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]

/-- Commutative monoid structure on `UnitIntervalQuantale` with multiplication `qAdd`
and identity `1 = ⟨0⟩`. -/
instance instCommMonoid : CommMonoid UnitIntervalQuantale where
  one := ⟨0⟩
  mul a b := ⟨qAdd a.val b.val⟩
  mul_assoc a b c := UnitIntervalQuantale.ext (qAdd_assoc a.val b.val c.val)
  one_mul a := UnitIntervalQuantale.ext (zero_qAdd a.val)
  mul_one a := UnitIntervalQuantale.ext (qAdd_zero a.val)
  mul_comm a b := UnitIntervalQuantale.ext (qAdd_comm a.val b.val)

/-- Underlying value of `1` in `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem val_one : (1 : UnitIntervalQuantale).val = 0 := by
  rfl

/-- Underlying value of `a * b` in `UnitIntervalQuantale`. -/
@[simp, grind =]
theorem val_mul (a b : UnitIntervalQuantale) : (a * b).val = qAdd a.val b.val := by
  rfl

/-- Integrality: the multiplicative unit equals the top element. -/
theorem one_eq_top : (1 : UnitIntervalQuantale) = ⊤ := by
  rfl

private lemma mul_sSup_distrib_aux (x : UnitIntervalQuantale) (s : Set UnitIntervalQuantale) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  by_cases hs : s.Nonempty
  · apply le_antisymm
    · rw [le_iff, val_mul, val_sSup_of_nonempty hs]
      change ((⨆ y ∈ s, x * y : UnitIntervalQuantale).val : ℝ) ≤
        (qAdd x.val (sInf (val '' s)) : ℝ)
      rw [coe_qAdd, coe_unitInterval_sInf (hs.image val)]
      refine le_min ?_ (⨆ y ∈ s, x * y).val.2.2
      rw [← sub_le_iff_le_add']
      refine le_csInf ((hs.image val).image Subtype.val) ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [sub_le_iff_le_add']
      have hle : x * y ≤ ⨆ z ∈ s, x * z := le_biSup (fun z ↦ x * z) hy
      have hval : ((⨆ z ∈ s, x * z : UnitIntervalQuantale).val : ℝ) ≤
          (qAdd x.val y.val : ℝ) := hle
      rw [coe_qAdd] at hval
      exact hval.trans (min_le_left _ _)
    · refine iSup₂_le fun y hy ↦ ?_
      rw [le_iff, val_mul, val_mul]
      exact qAdd_mono le_rfl (le_sSup hy)
  · have hEmpty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    subst hEmpty
    simp only [sSup_empty, Set.mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
    ext
    simp [val_mul, val_bot]

/-- Quantale instance on `UnitIntervalQuantale`. -/
instance instIsQuantale : IsQuantale UnitIntervalQuantale where
  mul_sSup_distrib := mul_sSup_distrib_aux
  sSup_mul_distrib s y := by
    rw [mul_comm, mul_sSup_distrib_aux]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

/-- Internal hom (implication / residual) on `UnitIntervalQuantale`. -/
def qImpObj (b c : UnitIntervalQuantale) : UnitIntervalQuantale :=
  ⟨qImp b.val c.val⟩

/-- Definitional formula for `UnitIntervalQuantale.qImpObj`. -/
theorem qImpObj_def (b c : UnitIntervalQuantale) : qImpObj b c = ⟨qImp b.val c.val⟩ := by
  rfl

/-- Underlying value of `UnitIntervalQuantale.qImpObj`. -/
@[simp, grind =]
theorem val_qImpObj (b c : UnitIntervalQuantale) : (qImpObj b c).val = qImp b.val c.val := by
  rfl

/-- Residuation law in `UnitIntervalQuantale`: `a * b ≤ c ↔ a ≤ qImpObj b c`. -/
theorem mul_le_iff_le_qImpObj (a b c : UnitIntervalQuantale) :
    a * b ≤ c ↔ a ≤ qImpObj b c := by
  simp only [le_iff, val_mul, val_qImpObj]
  exact le_qAdd_iff_qImp_le a.val b.val c.val

/-- `qImpObj` coincides with Mathlib's `Quantale.leftMulResiduation`. -/
theorem qImpObj_eq_leftMulResiduation (b c : UnitIntervalQuantale) :
    qImpObj b c = leftMulResiduation b c := by
  apply le_antisymm
  · rw [leftMulResiduation_le_iff_mul_le, mul_le_iff_le_qImpObj]
  · rw [← mul_le_iff_le_qImpObj, ← leftMulResiduation_le_iff_mul_le]

/-- `qImpObj` coincides with Mathlib's `Quantale.rightMulResiduation`. -/
theorem qImpObj_eq_rightMulResiduation (b c : UnitIntervalQuantale) :
    qImpObj b c = rightMulResiduation b c := by
  apply le_antisymm
  · rw [rightMulResiduation_le_iff_mul_le, mul_comm, mul_le_iff_le_qImpObj]
  · rw [← mul_le_iff_le_qImpObj, mul_comm, ← rightMulResiduation_le_iff_mul_le]

end UnitIntervalQuantale

/-! ### Quantitative non-expansiveness inequalities -/

/-- The distance between any two points of `unitInterval` is at most `1`. -/
theorem dist_unitInterval_le_one (x y : unitInterval) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]

private lemma abs_min_sub_min_right (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · rw [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right hcb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hca, min_eq_left hbc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hca, min_eq_right hcb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_max_sub_max_right (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · rw [max_eq_right hac, max_eq_right hbc, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right hac, max_eq_left hcb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hca, max_eq_right hbc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hca, max_eq_left hcb]

/-- Quantitative non-expansiveness of truncated addition `qAdd`. -/
theorem dist_qAdd_le (x y x' y' : unitInterval) :
    dist (qAdd x y) (qAdd x' y') ≤ min (dist x x' + dist y y') 1 := by
  refine le_min ?_ (dist_unitInterval_le_one _ _)
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq, coe_qAdd, coe_qAdd]
  calc |min ((x : ℝ) + (y : ℝ)) 1 - min ((x' : ℝ) + (y' : ℝ)) 1|
      ≤ |((x : ℝ) + (y : ℝ)) - ((x' : ℝ) + (y' : ℝ))| := abs_min_sub_min_right _ _ _
    _ = |((x : ℝ) - (x' : ℝ)) + ((y : ℝ) - (y' : ℝ))| := by ring_nf
    _ ≤ |(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)| := abs_add_le _ _

/-- Quantitative non-expansiveness of truncated reversed subtraction `qImp`. -/
theorem dist_qImp_le (x y x' y' : unitInterval) :
    dist (qImp x y) (qImp x' y') ≤ min (dist x x' + dist y y') 1 := by
  refine le_min ?_ (dist_unitInterval_le_one _ _)
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq, coe_qImp, coe_qImp]
  calc |max ((y : ℝ) - (x : ℝ)) 0 - max ((y' : ℝ) - (x' : ℝ)) 0|
      ≤ |((y : ℝ) - (x : ℝ)) - ((y' : ℝ) - (x' : ℝ))| := abs_max_sub_max_right _ _ _
    _ = |((y : ℝ) - (y' : ℝ)) - ((x : ℝ) - (x' : ℝ))| := by ring_nf
    _ ≤ |(y : ℝ) - (y' : ℝ)| + |(x : ℝ) - (x' : ℝ)| := abs_sub _ _
    _ = |(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)| := add_comm _ _

/-- Negation `qNeg` is an isometry on `unitInterval`. -/
@[simp]
theorem dist_qNeg_eq (x y : unitInterval) : dist (qNeg x) (qNeg y) = dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_qNeg, coe_qNeg]
  have h : (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) := by ring
  rw [h, abs_neg]

/-- Quantitative Lipschitz bound for finite scalar multiplication `qScale r` (`r ≠ ⊤`). -/
theorem dist_qScale_le {r : ℝ≥0∞} (hr : r ≠ ⊤) (x y : unitInterval) :
    dist (qScale r x) (qScale r y) ≤ min (r.toReal * dist x y) 1 := by
  refine le_min ?_ (dist_unitInterval_le_one _ _)
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    coe_qScale_of_ne_top hr, coe_qScale_of_ne_top hr]
  calc |min (r.toReal * (x : ℝ)) 1 - min (r.toReal * (y : ℝ)) 1|
      ≤ |r.toReal * (x : ℝ) - r.toReal * (y : ℝ)| := abs_min_sub_min_right _ _ _
    _ = |r.toReal * ((x : ℝ) - (y : ℝ))| := by rw [mul_sub]
    _ = |r.toReal| * |(x : ℝ) - (y : ℝ)| := abs_mul _ _
    _ = r.toReal * |(x : ℝ) - (y : ℝ)| := by rw [abs_of_nonneg ENNReal.toReal_nonneg]

/-- Scaling by `0` has zero distance variation. -/
theorem dist_qScale_zero (x y : unitInterval) : dist (qScale 0 x) (qScale 0 y) = 0 := by
  simp

/-- Scaling by `⊤` has distance variation bounded by `1`. -/
theorem dist_qScale_top_le (x y : unitInterval) : dist (qScale ⊤ x) (qScale ⊤ y) ≤ 1 :=
  dist_unitInterval_le_one _ _

/-- Non-expansiveness of `max` on `unitInterval`. -/
theorem dist_max_le (x y x' y' : unitInterval) :
    dist (max x y) (max x' y') ≤ max (dist x x') (dist y y') := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change |max (x : ℝ) (y : ℝ) - max (x' : ℝ) (y' : ℝ)| ≤
    max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)|
  rw [abs_le]
  have hx1 : (x : ℝ) - (x' : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (le_abs_self _).trans (le_max_left _ _)
  have hx2 : (x' : ℝ) - (x : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (by rw [← neg_sub]; exact neg_le_abs _ : (x' : ℝ) - (x : ℝ) ≤ _).trans (le_max_left _ _)
  have hy1 : (y : ℝ) - (y' : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (le_abs_self _).trans (le_max_right _ _)
  have hy2 : (y' : ℝ) - (y : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (by rw [← neg_sub]; exact neg_le_abs _ : (y' : ℝ) - (y : ℝ) ≤ _).trans (le_max_right _ _)
  have h1 : max (x : ℝ) (y : ℝ) ≤ max (x' : ℝ) (y' : ℝ) +
      max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    max_le (by linarith [le_max_left (x' : ℝ) (y' : ℝ)])
      (by linarith [le_max_right (x' : ℝ) (y' : ℝ)])
  have h2 : max (x' : ℝ) (y' : ℝ) ≤ max (x : ℝ) (y : ℝ) +
      max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    max_le (by linarith [le_max_left (x : ℝ) (y : ℝ)])
      (by linarith [le_max_right (x : ℝ) (y : ℝ)])
  constructor <;> linarith

/-- Non-expansiveness of `min` on `unitInterval`. -/
theorem dist_min_le (x y x' y' : unitInterval) :
    dist (min x y) (min x' y') ≤ max (dist x x') (dist y y') := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change |min (x : ℝ) (y : ℝ) - min (x' : ℝ) (y' : ℝ)| ≤
    max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)|
  rw [abs_le]
  have hx1 : (x : ℝ) - (x' : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (le_abs_self _).trans (le_max_left _ _)
  have hx2 : (x' : ℝ) - (x : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (by rw [← neg_sub]; exact neg_le_abs _ : (x' : ℝ) - (x : ℝ) ≤ _).trans (le_max_left _ _)
  have hy1 : (y : ℝ) - (y' : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (le_abs_self _).trans (le_max_right _ _)
  have hy2 : (y' : ℝ) - (y : ℝ) ≤ max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| :=
    (by rw [← neg_sub]; exact neg_le_abs _ : (y' : ℝ) - (y : ℝ) ≤ _).trans (le_max_right _ _)
  have h1 : min (x : ℝ) (y : ℝ) - max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| ≤
      min (x' : ℝ) (y' : ℝ) :=
    le_min (by linarith [min_le_left (x : ℝ) (y : ℝ)])
      (by linarith [min_le_right (x : ℝ) (y : ℝ)])
  have h2 : min (x' : ℝ) (y' : ℝ) - max |(x : ℝ) - (x' : ℝ)| |(y : ℝ) - (y' : ℝ)| ≤
      min (x : ℝ) (y : ℝ) :=
    le_min (by linarith [min_le_left (x' : ℝ) (y' : ℝ)])
      (by linarith [min_le_right (x' : ℝ) (y' : ℝ)])
  constructor <;> linarith

/-- Non-expansiveness of conjunction `qAnd`. -/
theorem dist_qAnd_le (x y x' y' : unitInterval) :
    dist (qAnd x y) (qAnd x' y') ≤ max (dist x x') (dist y y') :=
  dist_max_le x y x' y'

/-- Non-expansiveness of disjunction `qOr`. -/
theorem dist_qOr_le (x y x' y' : unitInterval) :
    dist (qOr x y) (qOr x' y') ≤ max (dist x x') (dist y y') :=
  dist_min_le x y x' y'

private lemma bddAbove_range_dist {X : Type*} (f g : X → unitInterval) :
    BddAbove (Set.range (fun x ↦ dist (f x) (g x))) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact dist_unitInterval_le_one _ _⟩

private lemma bddAbove_range_coe {X : Type*} (f : X → unitInterval) :
    BddAbove (Set.range (fun x ↦ (f x : ℝ))) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact (f x).2.2⟩

private lemma bddBelow_range_coe {X : Type*} (f : X → unitInterval) :
    BddBelow (Set.range (fun x ↦ (f x : ℝ))) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact (f x).2.1⟩

/-- Non-expansiveness of indexed suprema on `unitInterval`. -/
theorem dist_iSup_le {X : Type*} [Nonempty X] (f g : X → unitInterval) :
    dist (⨆ x, f x) (⨆ x, g x) ≤ ⨆ x, dist (f x) (g x) := by
  rw [Subtype.dist_eq, Real.dist_eq, coe_unitInterval_iSup f, coe_unitInterval_iSup g, abs_le]
  have hstep : ∀ (u v : X → unitInterval),
      (⨆ x, (u x : ℝ)) - (⨆ x, (v x : ℝ)) ≤ ⨆ x, dist (u x) (v x) := by
    intro u v
    rw [sub_le_iff_le_add]
    refine ciSup_le fun x ↦ ?_
    have hv : (v x : ℝ) ≤ ⨆ y, (v y : ℝ) := le_ciSup (bddAbove_range_coe v) x
    have hd : dist (u x) (v x) ≤ ⨆ y, dist (u y) (v y) :=
      le_ciSup (bddAbove_range_dist u v) x
    have huv : (u x : ℝ) - (v x : ℝ) ≤ dist (u x) (v x) := by
      rw [Subtype.dist_eq, Real.dist_eq]; exact le_abs_self _
    linarith
  have hsym : (⨆ x, dist (g x) (f x)) = ⨆ x, dist (f x) (g x) :=
    iSup_congr fun x ↦ dist_comm (g x) (f x)
  constructor
  · have h2 := hstep g f; rw [hsym] at h2; linarith
  · exact hstep f g

/-- Non-expansiveness of indexed infima on `unitInterval`. -/
theorem dist_iInf_le {X : Type*} [Nonempty X] (f g : X → unitInterval) :
    dist (⨅ x, f x) (⨅ x, g x) ≤ ⨆ x, dist (f x) (g x) := by
  rw [Subtype.dist_eq, Real.dist_eq, coe_unitInterval_iInf f, coe_unitInterval_iInf g, abs_le]
  have hstep : ∀ (u v : X → unitInterval),
      (⨅ x, (v x : ℝ)) - (⨅ x, (u x : ℝ)) ≤ ⨆ x, dist (u x) (v x) := by
    intro u v
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_ciInf fun x ↦ ?_
    have hv : (⨅ y, (v y : ℝ)) ≤ (v x : ℝ) := ciInf_le (bddBelow_range_coe v) x
    have hd : dist (u x) (v x) ≤ ⨆ y, dist (u y) (v y) :=
      le_ciSup (bddAbove_range_dist u v) x
    have hvu : (v x : ℝ) - (u x : ℝ) ≤ dist (u x) (v x) := by
      rw [Subtype.dist_eq, Real.dist_eq, ← neg_sub]; exact neg_le_abs _
    linarith
  have hsym : (⨆ x, dist (g x) (f x)) = ⨆ x, dist (f x) (g x) :=
    iSup_congr fun x ↦ dist_comm (g x) (f x)
  constructor
  · linarith [hstep f g]
  · have h2 := hstep g f; rw [hsym] at h2; linarith

/-- Tensor non-expansiveness of any `1`-bounded pseudometric. -/
theorem dist_metric_le_tensor {X : Type*} [PseudoMetricSpace X]
    (hbound : ∀ a b : X, dist a b ≤ 1) (x y x' y' : X) :
    |dist x y - dist x' y'| ≤ min (dist x x' + dist y y') 1 := by
  refine le_min ?_ ?_
  · rw [abs_le]
    have h1 := dist_triangle4_right x y x' y'
    have h2 := dist_triangle4_left x y x' y'
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x') (y := y'),
      hbound x y, hbound x' y']

/-! ### Positive and negative witnesses -/

/-- Explicit truncated addition evaluation `1/2 ⊕ 3/4 = 1`. -/
theorem qAdd_half_three_quarters :
    qAdd ⟨1 / 2, by norm_num⟩ ⟨3 / 4, by norm_num⟩ = 1 := by
  ext; norm_num

/-- Explicit truncated implication evaluation `1/4 ⊸ 3/4 = 1/2`. -/
theorem qImp_quarter_three_quarters :
    qImp ⟨1 / 4, by norm_num⟩ ⟨3 / 4, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ := by
  ext; norm_num

/-- Non-idempotence witness: `UnitIntervalQuantale` is not idempotent (hence not Heyting). -/
theorem exists_not_idempotent_unitIntervalQuantale :
    ∃ x : UnitIntervalQuantale, x * x ≠ x := by
  refine ⟨⟨⟨1 / 2, by norm_num⟩⟩, ?_⟩
  intro h
  have hv : (qAdd ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ : ℝ) = 1 / 2 :=
    congrArg (fun a : UnitIntervalQuantale ↦ (a.val : ℝ)) h
  norm_num at hv

/-- Non-associativity witness for unrestricted `qScale`: `1/2 · (2 · 1) ≠ ((1/2) * 2) · 1`. -/
theorem exists_qScale_mul_ne :
    ∃ (r s : ℝ≥0∞) (x : unitInterval), qScale r (qScale s x) ≠ qScale (r * s) x := by
  refine ⟨ENNReal.ofReal (1 / 2), 2, 1, ?_⟩
  intro h
  have hv := congrArg Subtype.val h
  have h12 : ENNReal.ofReal (1 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hprod : ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top h12 h2
  rw [coe_qScale_of_ne_top h12, coe_qScale_of_ne_top h2, coe_qScale_of_ne_top hprod,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hv
  norm_num at hv

end Quantale
