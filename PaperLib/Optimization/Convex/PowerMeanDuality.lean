module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Extended-Order Weighted Power Mean Duality and Convex Reparametrization

This module develops the variational supporting-hyperplane duality and convex reparametrization
theory of extended-order weighted power means `M_p(w, y)` for exponents `p ≤ 1` in
`namespace PaperLib.Optimization`; all results are proved under standard Lean axioms:

1. **Extended-order weighted power means**: `extWeightedPowerMean` over finite nonempty index types
   for `p : EReal`, covering `p = ⊥` (minimum), `p < 0` (with zero-entry convention `0`), `p = 0`
   (weighted geometric mean), `0 < p < ⊤` (weighted `L^p` mean), and `p = ⊤` (maximum), together
   with nonnegativity, zero-vector, constant, positive-homogeneity, coordinatewise-monotonicity,
   and weighted-arithmetic-mean comparison (`extWeightedPowerMean_le_arith`) APIs.
2. **Conjugate exponents and admissible multiplier sets**: `conjugatePower` mapping `p < 1`
   monotonically into `(-∞, 1]`, `admissibleMultiplierSet`, regime simplification
   `mem_admissibleMultiplierSet_iff_of_nonneg`, and unit membership
   `ones_mem_admissibleMultiplierSet`.
3. **Supporting-hyperplane inequality and variational characterization**: Hölder and weighted AM-GM
   upper-envelope bounds `extWeightedPowerMean_le_sum_mul`, lower-boundedness
   `bddBelow_range_sum_mul_admissibleMultiplierSet`, and exact variational infimum representation
   `extWeightedPowerMean_eq_iInf_sum_mul` for all `p < 1` and `y ≥ 0` (including boundary vectors
   with zero coordinates via perturbation).
4. **Convex exponential/power reparametrization**: `reparamDomain` and `reparamMap` giving an
   explicit bijection `bijOn_reparamMap` onto `admissibleMultiplierSet p w` for all `p < 1` with
   globally convex and continuous coordinates (`convexOn_reparamMap_coord`,
   `continuousOn_reparamMap_coord`).
5. **Concrete `Fin 2` witnesses**: strict harmonic/geometric/half-power/arithmetic/quadratic/max
   ordering chain, rational variational attainment at `p = 1 / 2`, and `p = 2 > 1` sharpness
   counterexamples showing failure of the supporting-hyperplane bound, variational infimum
   duality, concavity of `extWeightedPowerMean`, and coordinate convexity of `reparamMap`.

## Main declarations

- `PaperLib.Optimization.extWeightedPowerMean`, `PaperLib.Optimization.extWeightedPowerMean_def`,
  `PaperLib.Optimization.extWeightedPowerMean_bot`,
  `PaperLib.Optimization.extWeightedPowerMean_top`,
  `PaperLib.Optimization.extWeightedPowerMean_zero`,
  `PaperLib.Optimization.extWeightedPowerMean_of_neg_of_exists_zero`,
  `PaperLib.Optimization.extWeightedPowerMean_of_ne_zero`,
  `PaperLib.Optimization.extWeightedPowerMean_nonneg`,
  `PaperLib.Optimization.extWeightedPowerMean_zero_vec`,
  `PaperLib.Optimization.extWeightedPowerMean_const`,
  `PaperLib.Optimization.extWeightedPowerMean_smul`,
  `PaperLib.Optimization.extWeightedPowerMean_mono`,
  `PaperLib.Optimization.extWeightedPowerMean_le_arith`.
- `PaperLib.Optimization.conjugatePower`, `PaperLib.Optimization.conjugatePower_def`,
  `PaperLib.Optimization.conjugatePower_bot`, `PaperLib.Optimization.conjugatePower_top`,
  `PaperLib.Optimization.conjugatePower_zero`, `PaperLib.Optimization.conjugatePower_coe`,
  `PaperLib.Optimization.admissibleMultiplierSet`,
  `PaperLib.Optimization.admissibleMultiplierSet_def`,
  `PaperLib.Optimization.mem_admissibleMultiplierSet_iff`,
  `PaperLib.Optimization.mem_admissibleMultiplierSet_iff_of_nonneg`,
  `PaperLib.Optimization.ones_mem_admissibleMultiplierSet`.
- `PaperLib.Optimization.extWeightedPowerMean_le_sum_mul`,
  `PaperLib.Optimization.bddBelow_range_sum_mul_admissibleMultiplierSet`,
  `PaperLib.Optimization.extWeightedPowerMean_eq_iInf_sum_mul`.
- `PaperLib.Optimization.reparamDomain`, `PaperLib.Optimization.reparamDomain_def`,
  `PaperLib.Optimization.mem_reparamDomain_iff`, `PaperLib.Optimization.reparamMap`,
  `PaperLib.Optimization.reparamMap_def`, `PaperLib.Optimization.reparamMap_apply`,
  `PaperLib.Optimization.convex_reparamDomain`, `PaperLib.Optimization.nonempty_reparamDomain`,
  `PaperLib.Optimization.bijOn_reparamMap`, `PaperLib.Optimization.convexOn_reparamMap_coord`,
  `PaperLib.Optimization.continuousOn_reparamMap_coord`.

## References

- P. S. Bullen, *Handbook of Means and Their Inequalities*, 2003 (10.1007/978-94-017-0399-4).
- E. F. Beckenbach, R. Bellman, *Inequalities*, Springer, 1961 (10.1007/978-3-642-64971-4).
- R. T. Rockafellar, *Convex Analysis*, Princeton, 1970 (10.1515/9781400873173).
-/

public section

namespace PaperLib.Optimization

/-! ### Extended-order weighted power means -/

section PowerMean

/-- Extended-order weighted power mean `M_p(w, y)` of a real family `y : ι → ℝ` with weights
`w : ι → ℝ` and extended real exponent `p : EReal`. Returns `inf y` at `p = ⊥`, `sup y` at
`p = ⊤`, the weighted geometric mean `∏ i, y i ^ w i` at `p = 0`, `0` when `p < 0` and some
`y i = 0`, and `(∑ i, w i * y i ^ p.toReal) ^ (1 / p.toReal)` otherwise. -/
noncomputable def extWeightedPowerMean {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) (w y : ι → ℝ) : ℝ :=
  if p = ⊥ then Finset.univ.inf' Finset.univ_nonempty y
  else if p = ⊤ then Finset.univ.sup' Finset.univ_nonempty y
  else
    let r := p.toReal
    if r = 0 then ∏ i : ι, (y i) ^ (w i)
    else if r < 0 ∧ ∃ i : ι, y i = 0 then 0
    else (∑ i : ι, w i * (y i) ^ r) ^ (1 / r)

/-- Definitional unfolding of `extWeightedPowerMean`. -/
theorem extWeightedPowerMean_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) (w y : ι → ℝ) :
    extWeightedPowerMean p w y =
      if p = ⊥ then Finset.univ.inf' Finset.univ_nonempty y
      else if p = ⊤ then Finset.univ.sup' Finset.univ_nonempty y
      else
        let r := p.toReal
        if r = 0 then ∏ i : ι, (y i) ^ (w i)
        else if r < 0 ∧ ∃ i : ι, y i = 0 then 0
        else (∑ i : ι, w i * (y i) ^ r) ^ (1 / r) := by rfl

/-- Evaluation of `extWeightedPowerMean` at `p = ⊥` as the coordinate minimum. -/
@[simp, grind =]
lemma extWeightedPowerMean_bot {ι : Type*} [Fintype ι] [Nonempty ι] (w y : ι → ℝ) :
    extWeightedPowerMean ⊥ w y = Finset.univ.inf' Finset.univ_nonempty y := by
  simp [extWeightedPowerMean]

/-- Evaluation of `extWeightedPowerMean` at `p = ⊤` as the coordinate maximum. -/
@[simp, grind =]
lemma extWeightedPowerMean_top {ι : Type*} [Fintype ι] [Nonempty ι] (w y : ι → ℝ) :
    extWeightedPowerMean ⊤ w y = Finset.univ.sup' Finset.univ_nonempty y := by
  simp [extWeightedPowerMean]

/-- Evaluation of `extWeightedPowerMean` at `p = 0` as the weighted geometric mean. -/
@[simp, grind =]
lemma extWeightedPowerMean_zero {ι : Type*} [Fintype ι] [Nonempty ι] (w y : ι → ℝ) :
    extWeightedPowerMean 0 w y = ∏ i : ι, (y i) ^ (w i) := by
  simp [extWeightedPowerMean]

/-- Evaluation of `extWeightedPowerMean` at `p = 1` as the weighted arithmetic sum. -/
@[simp, grind =]
lemma extWeightedPowerMean_one {ι : Type*} [Fintype ι] [Nonempty ι] (w y : ι → ℝ) :
    extWeightedPowerMean 1 w y = ∑ i : ι, w i * y i := by
  simp only [extWeightedPowerMean, show (1 : EReal) ≠ ⊥ by decide, ↓reduceIte,
    show (1 : EReal) ≠ ⊤ by decide, EReal.toReal_one, one_ne_zero, Real.rpow_one,
    ne_eq, not_false_eq_true, div_self]
  split_ifs with h
  · exfalso; linarith [h.1]
  · rfl

/-- Evaluation of `extWeightedPowerMean` on a real-coerced exponent `(r : EReal)`. -/
lemma extWeightedPowerMean_coe {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ℝ) (w y : ι → ℝ) :
    extWeightedPowerMean (r : EReal) w y =
      if r = 0 then ∏ i : ι, (y i) ^ (w i)
      else if r < 0 ∧ ∃ i : ι, y i = 0 then 0
      else (∑ i : ι, w i * (y i) ^ r) ^ (1 / r) := by simp [extWeightedPowerMean]

/-- When `p < 0` is finite (`p ≠ ⊥`) and `y` vanishes at some coordinate,
`extWeightedPowerMean p w y = 0`. -/
lemma extWeightedPowerMean_of_neg_of_exists_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp_bot : p ≠ ⊥) (hp_neg : p < 0) (w y : ι → ℝ) (hy : ∃ i : ι, y i = 0) :
    extWeightedPowerMean p w y = 0 := by
  have hr : p.toReal < 0 := EReal.toReal_neg hp_neg hp_bot
  simp [extWeightedPowerMean, hp_bot, ne_top_of_lt hp_neg, hr.ne, hr, hy]

/-- Evaluation of `extWeightedPowerMean` for finite nonzero `p` outside the negative-zero
degenerate branch. -/
lemma extWeightedPowerMean_of_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp_bot : p ≠ ⊥) (hp_top : p ≠ ⊤) (hp_zero : p ≠ 0)
    (w y : ι → ℝ) (hy : ¬ (p.toReal < 0 ∧ ∃ i : ι, y i = 0)) :
    extWeightedPowerMean p w y = (∑ i : ι, w i * (y i) ^ p.toReal) ^ (1 / p.toReal) := by
  have hr : p.toReal ≠ 0 := EReal.toReal_ne_zero_iff.mpr ⟨hp_zero, hp_top, hp_bot⟩
  simp [extWeightedPowerMean, hp_bot, hp_top, hr, hy]

/-- Evaluation of `extWeightedPowerMean` for finite positive exponent `0 < p < ⊤`. -/
lemma extWeightedPowerMean_of_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp_pos : 0 < p) (hp_top : p ≠ ⊤) (w y : ι → ℝ) :
    extWeightedPowerMean p w y = (∑ i : ι, w i * (y i) ^ p.toReal) ^ (1 / p.toReal) :=
  extWeightedPowerMean_of_ne_zero (ne_bot_of_gt hp_pos) hp_top hp_pos.ne' w y
    (fun h ↦ not_lt_of_gt (EReal.toReal_pos hp_pos hp_top) h.1)

/-- Evaluation of `extWeightedPowerMean` for finite negative exponent `⊥ < p < 0` when all
coordinates of `y` are nonzero. -/
lemma extWeightedPowerMean_of_neg_of_forall_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp_bot : p ≠ ⊥) (hp_neg : p < 0) (w y : ι → ℝ) (hy : ∀ i : ι, y i ≠ 0) :
    extWeightedPowerMean p w y = (∑ i : ι, w i * (y i) ^ p.toReal) ^ (1 / p.toReal) :=
  extWeightedPowerMean_of_ne_zero hp_bot (ne_top_of_lt hp_neg) hp_neg.ne w y
    (fun h ↦ by obtain ⟨i, hi⟩ := h.2; exact hy i hi)

private lemma exists_ne_zero_of_sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∑ i : ι, w i = 1) : ∃ i : ι, w i ≠ 0 := by
  by_contra! hw0
  have hsum0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hw0 i
  linarith

private lemma neg_of_toReal_neg {p : EReal} (hbot : p ≠ ⊥) (htop : p ≠ ⊤)
    (hr : p.toReal < 0) : p < 0 := by
  rw [← EReal.coe_toReal htop hbot]; exact EReal.coe_neg'.mpr hr

private lemma pos_of_toReal_pos {p : EReal} (hbot : p ≠ ⊥) (htop : p ≠ ⊤)
    (hr : 0 < p.toReal) : 0 < p := by
  rw [← EReal.coe_toReal htop hbot]; exact EReal.coe_pos.mpr hr

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Nonnegativity of `extWeightedPowerMean p w y` for nonnegative weights `w` and vector `y`. -/
lemma extWeightedPowerMean_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w y : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ extWeightedPowerMean p w y := by
  rw [extWeightedPowerMean_def]; dsimp only
  split_ifs
  · exact Finset.le_inf' Finset.univ_nonempty y fun i _ ↦ hy i
  · exact le_trans (hy (Classical.arbitrary ι)) (Finset.le_sup' y (Finset.mem_univ _))
  · exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) (w i)
  · exact le_rfl
  · exact Real.rpow_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (hy i) p.toReal)) _

/-- Positivity of `extWeightedPowerMean p w y` when all weights `w` and entries `y` are strictly
positive. -/
lemma extWeightedPowerMean_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w y : ι → ℝ} (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) :
    0 < extWeightedPowerMean p w y := by
  rw [extWeightedPowerMean_def]; dsimp only
  split_ifs with _ _ _ hneg
  · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hy i
  · exact lt_of_lt_of_le (hy (Classical.arbitrary ι)) (Finset.le_sup' y (Finset.mem_univ _))
  · exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hy i) (w i)
  · exfalso; obtain ⟨i, hi⟩ := hneg.2; exact (hy i).ne' hi
  · refine Real.rpow_pos_of_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty) _
    exact mul_pos (hw i) (Real.rpow_pos_of_pos (hy i) p.toReal)

/-- Evaluating `extWeightedPowerMean` at the zero vector yields `0` whenever `w` has at least one
nonzero entry. -/
lemma extWeightedPowerMean_zero_vec {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w : ι → ℝ} (hw : ∃ i : ι, w i ≠ 0) :
    extWeightedPowerMean p w 0 = 0 := by
  rw [extWeightedPowerMean_def]; dsimp only
  split_ifs with _ _ hr hneg
  · exact Finset.inf'_const Finset.univ_nonempty (0 : ℝ)
  · exact Finset.sup'_const Finset.univ_nonempty (0 : ℝ)
  · obtain ⟨i₀, hi₀⟩ := hw
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Real.zero_rpow hi₀])
  · rfl
  · have hr_pos : 0 < p.toReal := by
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · exfalso; exact hneg ⟨hlt, ⟨Classical.arbitrary ι, rfl⟩⟩
      · exact hgt
    simp [one_div, Real.zero_rpow hr_pos.ne', Real.zero_rpow (inv_ne_zero hr_pos.ne')]

/-- Evaluating `extWeightedPowerMean` on a constant nonnegative vector `fun _ ↦ c` returns `c`
when `∑ i, w i = 1`. -/
lemma extWeightedPowerMean_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w : ι → ℝ} (hw : ∑ i : ι, w i = 1) {c : ℝ} (hc : 0 ≤ c) :
    extWeightedPowerMean p w (fun _ ↦ c) = c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact extWeightedPowerMean_zero_vec p (exists_ne_zero_of_sum_eq_one hw)
  · rw [extWeightedPowerMean_def]; dsimp only
    split_ifs with _ _ hr hneg
    · exact Finset.inf'_const Finset.univ_nonempty c
    · exact Finset.sup'_const Finset.univ_nonempty c
    · rw [← Real.rpow_sum_of_pos hc_pos, hw, Real.rpow_one]
    · exfalso; obtain ⟨_, hi⟩ := hneg.2; exact hc_pos.ne' hi
    · rw [← Finset.sum_mul, hw, one_mul, one_div, Real.rpow_rpow_inv hc_pos.le hr]

/-- Positive homogeneity `extWeightedPowerMean p w (c • y) = c * extWeightedPowerMean p w y` for
`0 ≤ c`, nonnegative normalized weights `w`, and nonnegative `y`. -/
lemma extWeightedPowerMean_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w y : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (hy : ∀ i, 0 ≤ y i) {c : ℝ} (hc : 0 ≤ c) :
    extWeightedPowerMean p w (c • y) = c * extWeightedPowerMean p w y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul ℝ y, extWeightedPowerMean_zero_vec p (exists_ne_zero_of_sum_eq_one hw_sum),
      zero_mul]
  · have hex : (∃ i : ι, (c • y) i = 0) ↔ (∃ i : ι, y i = 0) :=
      exists_congr fun i ↦ by simp [hc_pos.ne']
    by_cases hbot : p = ⊥
    · subst hbot; simp only [extWeightedPowerMean_bot]
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty (c • y) fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le y hi) hc)
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
      rw [hmin]; exact Finset.inf'_le (c • y) hi₀
    by_cases htop : p = ⊤
    · subst htop; simp only [extWeightedPowerMean_top]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty (c • y) fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' y hi) hc) ?_
      obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
      rw [hmax]; exact Finset.le_sup' (c • y) hi₀
    by_cases hp0 : p = 0
    · subst hp0; simp only [extWeightedPowerMean_zero]
      have hprod : (∏ i : ι, ((c • y) i) ^ (w i)) =
          (∏ i : ι, c ^ (w i)) * ∏ i : ι, (y i) ^ (w i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ Real.mul_rpow hc (hy i)
      rw [hprod, ← Real.rpow_sum_of_pos hc_pos, hw_sum, Real.rpow_one]
    have hr_ne : p.toReal ≠ 0 := EReal.toReal_ne_zero_iff.mpr ⟨hp0, htop, hbot⟩
    by_cases hneg : p.toReal < 0 ∧ ∃ i : ι, y i = 0
    · have hneg' : p.toReal < 0 ∧ ∃ i : ι, (c • y) i = 0 := ⟨hneg.1, hex.mpr hneg.2⟩
      have hite_pos : ∀ {P : Prop} [Decidable P] {a b : ℝ}, P → (if P then a else b) = a :=
        fun h ↦ by split_ifs; rfl
      have hite_neg : ∀ {P : Prop} [Decidable P] {a b : ℝ}, ¬P → (if P then a else b) = b :=
        fun h ↦ by split_ifs; rfl
      rw [extWeightedPowerMean_def, extWeightedPowerMean_def]; dsimp only
      rw [hite_neg hbot, hite_neg htop, hite_neg hr_ne, hite_pos hneg',
        hite_neg hbot, hite_neg htop, hite_neg hr_ne, hite_pos hneg, mul_zero]
    · have hneg' : ¬ (p.toReal < 0 ∧ ∃ i : ι, (c • y) i = 0) := fun h ↦ hneg ⟨h.1, hex.mp h.2⟩
      rw [extWeightedPowerMean_of_ne_zero hbot htop hp0 w (c • y) hneg',
        extWeightedPowerMean_of_ne_zero hbot htop hp0 w y hneg]
      have hsum_eq : (∑ i : ι, w i * ((c • y) i) ^ p.toReal) =
          c ^ p.toReal * ∑ i : ι, w i * (y i) ^ p.toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change w i * (c * y i) ^ p.toReal = c ^ p.toReal * (w i * (y i) ^ p.toReal)
        rw [Real.mul_rpow hc (hy i)]; ring
      have hsum_nonneg : 0 ≤ ∑ i : ι, w i * (y i) ^ p.toReal :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (hy i) p.toReal)
      rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg hc p.toReal) hsum_nonneg,
        one_div, Real.rpow_rpow_inv hc hr_ne]

/-- Coordinatewise monotonicity of `extWeightedPowerMean p w` on the nonnegative orthant when
weights `w` are nonnegative. -/
lemma extWeightedPowerMean_mono {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w y₁ y₂ : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hy₁ : ∀ i, 0 ≤ y₁ i) (hy₁₂ : ∀ i, y₁ i ≤ y₂ i) :
    extWeightedPowerMean p w y₁ ≤ extWeightedPowerMean p w y₂ := by
  have hy₂ : ∀ i, 0 ≤ y₂ i := fun i ↦ le_trans (hy₁ i) (hy₁₂ i)
  by_cases hbot : p = ⊥
  · subst hbot; simp only [extWeightedPowerMean_bot]
    exact Finset.le_inf' Finset.univ_nonempty y₂ fun i hi ↦ le_trans (Finset.inf'_le y₁ hi) (hy₁₂ i)
  by_cases htop : p = ⊤
  · subst htop; simp only [extWeightedPowerMean_top]
    exact Finset.sup'_le Finset.univ_nonempty y₁ fun i hi ↦ le_trans (hy₁₂ i) (Finset.le_sup' y₂ hi)
  by_cases hp0 : p = 0
  · subst hp0; simp only [extWeightedPowerMean_zero]
    exact prod_le_prod_of_nonneg Finset.univ (fun i _ ↦ Real.rpow_nonneg (hy₁ i) (w i))
      fun i _ ↦ Real.rpow_le_rpow (hy₁ i) (hy₁₂ i) (hw i)
  have hr_ne : p.toReal ≠ 0 := EReal.toReal_ne_zero_iff.mpr ⟨hp0, htop, hbot⟩
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · by_cases hex₁ : ∃ i : ι, y₁ i = 0
    · rw [extWeightedPowerMean_of_neg_of_exists_zero hbot
        (neg_of_toReal_neg hbot htop hr_neg) w y₁ hex₁]
      exact extWeightedPowerMean_nonneg p hw hy₂
    · push Not at hex₁
      have hy₁_pos : ∀ i, 0 < y₁ i := fun i ↦ lt_of_le_of_ne (hy₁ i) (Ne.symm (hex₁ i))
      have hy₂_pos : ∀ i, 0 < y₂ i := fun i ↦ lt_of_lt_of_le (hy₁_pos i) (hy₁₂ i)
      rw [extWeightedPowerMean_of_ne_zero hbot htop hp0 w y₁
            (fun h ↦ by obtain ⟨i, hi⟩ := h.2; exact hex₁ i hi),
          extWeightedPowerMean_of_ne_zero hbot htop hp0 w y₂
            (fun h ↦ by obtain ⟨i, hi⟩ := h.2; exact (hy₂_pos i).ne' hi)]
      have hsum_le : ∑ i : ι, w i * (y₂ i) ^ p.toReal ≤ ∑ i : ι, w i * (y₁ i) ^ p.toReal :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hy₁_pos i) (hy₁₂ i) hr_neg.le) (hw i)
      by_cases hw_zero : ∀ i, w i = 0
      · simp [hw_zero]
      · push Not at hw_zero; obtain ⟨i₀, hi₀⟩ := hw_zero
        have hsum₂_pos : 0 < ∑ i : ι, w i * (y₂ i) ^ p.toReal := lt_of_lt_of_le
          (mul_pos (lt_of_le_of_ne (hw i₀) (Ne.symm hi₀))
            (Real.rpow_pos_of_pos (hy₂_pos i₀) p.toReal))
          (Finset.single_le_sum (fun i _ ↦
            mul_nonneg (hw i) (Real.rpow_nonneg (hy₂ i) p.toReal)) (Finset.mem_univ i₀))
        exact Real.rpow_le_rpow_of_nonpos hsum₂_pos hsum_le (one_div_neg.mpr hr_neg).le
  · rw [extWeightedPowerMean_of_ne_zero hbot htop hp0 w y₁ (fun h ↦ not_lt_of_gt hr_pos h.1),
        extWeightedPowerMean_of_ne_zero hbot htop hp0 w y₂ (fun h ↦ not_lt_of_gt hr_pos h.1)]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (hy₁ i) p.toReal))
      (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy₁ i) (hy₁₂ i) hr_pos.le) (hw i))
      (one_div_nonneg.mpr hr_pos.le)

/-- Power-mean vs. arithmetic-mean inequality: for `p ≤ 1`, nonnegative normalized weights `w`,
and nonnegative vector `y`, `extWeightedPowerMean p w y ≤ ∑ i, w i * y i`. -/
theorem extWeightedPowerMean_le_arith {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp : p ≤ 1) {w y : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1) (hy : ∀ i, 0 ≤ y i) :
    extWeightedPowerMean p w y ≤ ∑ i : ι, w i * y i := by
  by_cases hbot : p = ⊥
  · subst hbot; rw [extWeightedPowerMean_bot]
    set m := Finset.univ.inf' Finset.univ_nonempty y
    calc m = (∑ i : ι, w i) * m := by rw [hw_sum, one_mul]
      _ = ∑ i : ι, w i * m := Finset.sum_mul Finset.univ w m
      _ ≤ ∑ i : ι, w i * y i := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le y hi) (hw i)
  have htop : p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 1) hp
  by_cases hp0 : p = 0
  · subst hp0; rw [extWeightedPowerMean_zero]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ w y
      (fun i _ ↦ hw i) hw_sum (fun i _ ↦ hy i)
  have hr_ne : p.toReal ≠ 0 := EReal.toReal_ne_zero_iff.mpr ⟨hp0, htop, hbot⟩
  have hr_le_one : p.toReal ≤ 1 := by
    simpa using EReal.toReal_le_toReal hp hbot (EReal.coe_ne_top 1)
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · have hp_neg : p < 0 := neg_of_toReal_neg hbot htop hr_neg
    by_cases hex : ∃ i : ι, y i = 0
    · rw [extWeightedPowerMean_of_neg_of_exists_zero hbot hp_neg w y hex]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hy i)
    · push Not at hex
      have hy_pos : ∀ i, 0 < y i := fun i ↦ lt_of_le_of_ne (hy i) (Ne.symm (hex i))
      rw [extWeightedPowerMean_of_neg_of_forall_ne_zero hbot hp_neg w y hex]
      set G := ∏ i : ι, (y i) ^ (w i)
      have hG_pos : 0 < G := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hy_pos i) (w i)
      have hG_rpow : G ^ p.toReal = ∏ i : ι, ((y i) ^ p.toReal) ^ (w i) :=
        (Real.finsetProd_rpow Finset.univ (fun i ↦ (y i) ^ (w i))
          (fun i _ ↦ Real.rpow_nonneg (hy i) (w i)) p.toReal).symm.trans
          (Finset.prod_congr rfl fun i _ ↦ by
            rw [← Real.rpow_mul (hy i), mul_comm, Real.rpow_mul (hy i)])
      have hG_le_sum : G ^ p.toReal ≤ ∑ i : ι, w i * (y i) ^ p.toReal :=
        hG_rpow ▸ Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ (y i) ^ p.toReal)
          (fun i _ ↦ hw i) hw_sum (fun i _ ↦ Real.rpow_nonneg (hy i) p.toReal)
      have hpow_le : (∑ i : ι, w i * (y i) ^ p.toReal) ^ (1 / p.toReal) ≤ G :=
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hG_pos p.toReal) hG_le_sum
          (one_div_neg.mpr hr_neg).le).trans_eq
          (by rw [one_div, Real.rpow_rpow_inv hG_pos.le hr_neg.ne])
      exact le_trans hpow_le (Real.geom_mean_le_arith_mean_weighted Finset.univ w y
        (fun i _ ↦ hw i) hw_sum (fun i _ ↦ hy i))
  · rw [extWeightedPowerMean_of_pos (pos_of_toReal_pos hbot htop hr_pos) htop w y]
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w
      (fun i ↦ (y i) ^ p.toReal) (fun i _ ↦ hw i) hw_sum
      (fun i _ ↦ Real.rpow_nonneg (hy i) p.toReal) (one_le_one_div hr_pos hr_le_one)
    refine le_trans hjensen (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [one_div, Real.rpow_rpow_inv (hy i) hr_pos.ne']

end PowerMean

/-! ### Conjugate exponents and admissible multiplier sets -/

section ConjugateMultiplier

/-- Extended conjugate exponent `q = p / (p - 1)` for finite `p` and `q = 1` for `p ∈ {⊥, ⊤}`. -/
noncomputable def conjugatePower (p : EReal) : ℝ :=
  if p = ⊥ ∨ p = ⊤ then 1 else p.toReal / (p.toReal - 1)

/-- Definitional unfolding of `conjugatePower`. -/
theorem conjugatePower_def (p : EReal) :
    conjugatePower p = if p = ⊥ ∨ p = ⊤ then 1 else p.toReal / (p.toReal - 1) := by rfl

/-- Evaluation of `conjugatePower` at `p = ⊥`. -/
@[simp, grind =]
lemma conjugatePower_bot : conjugatePower ⊥ = 1 := by simp [conjugatePower]

/-- Evaluation of `conjugatePower` at `p = ⊤`. -/
@[simp, grind =]
lemma conjugatePower_top : conjugatePower ⊤ = 1 := by simp [conjugatePower]

/-- Evaluation of `conjugatePower` at `p = 0`. -/
@[simp, grind =]
lemma conjugatePower_zero : conjugatePower 0 = 0 := by simp [conjugatePower]

/-- Evaluation of `conjugatePower` on a real-coerced exponent `(r : EReal)`. -/
@[simp, grind =]
lemma conjugatePower_coe (r : ℝ) : conjugatePower (r : EReal) = r / (r - 1) := by
  simp [conjugatePower]

private lemma toReal_lt_one_of_ne_bot_of_lt_one {p : EReal} (hp_bot : p ≠ ⊥) (hp : p < 1) :
    p.toReal < 1 := by
  rw [← EReal.coe_toReal (ne_top_of_lt hp) hp_bot] at hp
  exact EReal.coe_lt_coe_iff.mp hp

/-- For finite negative `p`, `0 < conjugatePower p < 1`. -/
lemma conjugatePower_pos_and_lt_one_of_neg {p : EReal} (hp_bot : p ≠ ⊥) (hp_neg : p < 0) :
    0 < conjugatePower p ∧ conjugatePower p < 1 := by
  have hr : p.toReal < 0 := EReal.toReal_neg hp_neg hp_bot
  rw [← EReal.coe_toReal (ne_top_of_lt hp_neg) hp_bot, conjugatePower_coe]
  have hden : p.toReal - 1 < 0 := by linarith
  exact ⟨div_pos_of_neg_of_neg hr hden, (div_lt_one_of_neg hden).mpr (by linarith)⟩

/-- For `0 < p < 1`, `conjugatePower p < 0`. -/
lemma conjugatePower_neg_of_pos_of_lt_one {p : EReal} (hp_pos : 0 < p) (hp_lt : p < 1) :
    conjugatePower p < 0 := by
  have hp_bot : p ≠ ⊥ := ne_bot_of_gt hp_pos
  have hp_top : p ≠ ⊤ := ne_top_of_lt hp_lt
  have hr_pos : 0 < p.toReal := EReal.toReal_pos hp_pos hp_top
  have hr_lt : p.toReal < 1 := toReal_lt_one_of_ne_bot_of_lt_one hp_bot hp_lt
  rw [← EReal.coe_toReal hp_top hp_bot, conjugatePower_coe]
  exact div_neg_of_pos_of_neg hr_pos (by linarith)

/-- Admissible dual multiplier set for exponent `p : EReal` and weights `w : ι → ℝ`:
nonnegative vectors `α` (strictly positive when `0 ≤ p`) with unit conjugate power mean
`extWeightedPowerMean (conjugatePower p : EReal) w α = 1`. -/
def admissibleMultiplierSet {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) (w : ι → ℝ) : Set (ι → ℝ) :=
  {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ (0 ≤ p → ∀ i, 0 < α i) ∧
    extWeightedPowerMean (conjugatePower p : EReal) w α = 1}

/-- Definitional unfolding of `admissibleMultiplierSet`. -/
theorem admissibleMultiplierSet_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) (w : ι → ℝ) :
    admissibleMultiplierSet p w =
      {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ (0 ≤ p → ∀ i, 0 < α i) ∧
        extWeightedPowerMean (conjugatePower p : EReal) w α = 1} := by rfl

/-- Membership characterization for `admissibleMultiplierSet`. -/
@[grind =]
lemma mem_admissibleMultiplierSet_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} {w α : ι → ℝ} :
    α ∈ admissibleMultiplierSet p w ↔
      (∀ i, 0 ≤ α i) ∧ (0 ≤ p → ∀ i, 0 < α i) ∧
        extWeightedPowerMean (conjugatePower p : EReal) w α = 1 := Iff.rfl

/-- For `p < 1` and strictly positive weights `w`, strict positivity of `α` when `0 ≤ p` is
automatic from nonnegativity and unit conjugate power mean. -/
lemma mem_admissibleMultiplierSet_iff_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp : p < 1) {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) {α : ι → ℝ} :
    (∀ i, 0 ≤ α i) ∧ extWeightedPowerMean (conjugatePower p : EReal) w α = 1 ↔
      α ∈ admissibleMultiplierSet p w := by
  refine ⟨fun ⟨hnonneg, hmean⟩ ↦ ⟨hnonneg, fun hp0 i ↦ ?_, hmean⟩,
    fun ⟨hnonneg, _, hmean⟩ ↦ ⟨hnonneg, hmean⟩⟩
  refine lt_of_le_of_ne (hnonneg i) (fun hzero ↦ ?_)
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [conjugatePower_zero, EReal.coe_zero, extWeightedPowerMean_zero] at hmean
    have hprod0 : ∏ j : ι, (α j) ^ (w j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← hzero, Real.zero_rpow (hw_pos i).ne'])
    linarith
  · have hq_neg : conjugatePower p < 0 := conjugatePower_neg_of_pos_of_lt_one hp_pos hp
    have hmean0 : extWeightedPowerMean (conjugatePower p : EReal) w α = 0 :=
      extWeightedPowerMean_of_neg_of_exists_zero (EReal.coe_ne_bot _)
        (EReal.coe_neg'.mpr hq_neg) w α ⟨i, hzero.symm⟩
    linarith

/-- The constant vector `1` belongs to `admissibleMultiplierSet p w` whenever `∑ i, w i = 1`. -/
lemma ones_mem_admissibleMultiplierSet {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w : ι → ℝ} (hw_sum : ∑ i : ι, w i = 1) :
    (1 : ι → ℝ) ∈ admissibleMultiplierSet p w :=
  ⟨fun _ ↦ zero_le_one, fun _ _ ↦ zero_lt_one,
    extWeightedPowerMean_const (conjugatePower p : EReal) hw_sum zero_le_one⟩

end ConjugateMultiplier

/-! ### Supporting-hyperplane inequality and variational characterization -/

section VariationalCharacterization

private lemma sum_weighted_rpow_eq_one_of_mem {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp_bot : p ≠ ⊥) (hp0 : p ≠ 0) (hp1 : p < 1) {w α : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hα : α ∈ admissibleMultiplierSet p w) :
    ∑ i : ι, w i * (α i) ^ (conjugatePower p) = 1 := by
  rcases hα with ⟨hnonneg, hpos_of, hmean⟩
  have hsum_nn : 0 ≤ ∑ i : ι, w i * (α i) ^ conjugatePower p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (hnonneg i) _)
  rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
  · obtain ⟨hq_pos, _⟩ := conjugatePower_pos_and_lt_one_of_neg hp_bot hp_neg
    rw [extWeightedPowerMean_of_pos (EReal.coe_pos.mpr hq_pos) (EReal.coe_ne_top _) w α,
      EReal.toReal_coe] at hmean
    have h1 : ((∑ i : ι, w i * (α i) ^ conjugatePower p) ^ (1 / conjugatePower p)) ^
        conjugatePower p = (1 : ℝ) ^ conjugatePower p := by rw [hmean]
    simpa only [one_div, Real.rpow_inv_rpow hsum_nn hq_pos.ne', Real.one_rpow] using h1
  · have hq_neg : conjugatePower p < 0 := conjugatePower_neg_of_pos_of_lt_one hp_pos hp1
    rw [extWeightedPowerMean_of_neg_of_forall_ne_zero (EReal.coe_ne_bot _)
      (EReal.coe_neg'.mpr hq_neg) w α (fun i ↦ (hpos_of hp_pos.le i).ne'),
      EReal.toReal_coe] at hmean
    have h1 : ((∑ i : ι, w i * (α i) ^ conjugatePower p) ^ (1 / conjugatePower p)) ^
        conjugatePower p = (1 : ℝ) ^ conjugatePower p := by rw [hmean]
    simpa only [one_div, Real.rpow_inv_rpow hsum_nn hq_neg.ne, Real.one_rpow] using h1

private lemma sum_rpow_inv_cancel {ι : Type*} [Fintype ι] (f : ι → ℝ) {a : ℝ}
    (hf : ∀ i, 0 ≤ f i) (ha : a ≠ 0) :
    ∑ i : ι, ((f i) ^ a) ^ a⁻¹ = ∑ i : ι, f i :=
  Finset.sum_congr rfl fun i _ ↦ Real.rpow_rpow_inv (hf i) ha

/-- Supporting-hyperplane inequality for extended-order weighted power means:
for `p < 1`, positive normalized weights `w`, nonnegative vector `y`, and any admissible
multiplier `α ∈ admissibleMultiplierSet p w`,
`extWeightedPowerMean p w y ≤ ∑ i, α i * w i * y i`. -/
theorem extWeightedPowerMean_le_sum_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp : p < 1) {w y α : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i : ι, w i = 1) (hy : ∀ i, 0 ≤ y i)
    (hα : α ∈ admissibleMultiplierSet p w) :
    extWeightedPowerMean p w y ≤ ∑ i : ι, α i * w i * y i := by
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hα_nn : ∀ i, 0 ≤ α i := hα.1
  by_cases hbot : p = ⊥
  · subst hbot
    have hmean : ∑ i : ι, w i * α i = 1 := by
      have hm := hα.2.2
      simpa only [conjugatePower_bot, EReal.coe_one, extWeightedPowerMean_one] using hm
    rw [extWeightedPowerMean_bot]
    set m := Finset.univ.inf' Finset.univ_nonempty y
    calc m = (∑ i : ι, w i * α i) * m := by rw [hmean, one_mul]
      _ = ∑ i : ι, α i * w i * m := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : ι, α i * w i * y i := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le y hi) (mul_nonneg (hα_nn i) (hw_nn i))
  by_cases hp0 : p = 0
  · subst hp0
    have hmean : ∏ i : ι, (α i) ^ (w i) = 1 := by
      have hm := hα.2.2
      simpa only [conjugatePower_zero, EReal.coe_zero, extWeightedPowerMean_zero] using hm
    rw [extWeightedPowerMean_zero]
    calc ∏ i : ι, (y i) ^ (w i)
      _ = (∏ i : ι, (y i) ^ (w i)) * ∏ i : ι, (α i) ^ (w i) := by rw [hmean, mul_one]
      _ = ∏ i : ι, (y i * α i) ^ (w i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ (Real.mul_rpow (hy i) (hα_nn i)).symm
      _ ≤ ∑ i : ι, w i * (y i * α i) :=
          Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ y i * α i)
            (fun i _ ↦ hw_nn i) hw_sum (fun i _ ↦ mul_nonneg (hy i) (hα_nn i))
      _ = ∑ i : ι, α i * w i * y i := Finset.sum_congr rfl fun i _ ↦ by ring
  have htop : p ≠ ⊤ := ne_top_of_lt hp
  have hsum_q : ∑ i : ι, w i * (α i) ^ conjugatePower p = 1 :=
    sum_weighted_rpow_eq_one_of_mem hbot hp0 hp hw_nn hα
  rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
  · by_cases hex : ∃ i : ι, y i = 0
    · rw [extWeightedPowerMean_of_neg_of_exists_zero hbot hp_neg w y hex]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hα_nn i) (hw_nn i)) (hy i)
    · push Not at hex
      have hy_pos : ∀ i, 0 < y i := fun i ↦ lt_of_le_of_ne (hy i) (Ne.symm (hex i))
      rw [extWeightedPowerMean_of_neg_of_forall_ne_zero hbot hp_neg w y hex]
      set r := p.toReal
      have hr_neg : r < 0 := EReal.toReal_neg hp_neg hbot
      obtain ⟨hq_pos, hq_lt⟩ := conjugatePower_pos_and_lt_one_of_neg hbot hp_neg
      set q := conjugatePower p
      have hq_eq : q = r / (r - 1) := by
        dsimp [q]; rw [← EReal.coe_toReal htop hbot, conjugatePower_coe]
      have hpq : Real.HolderConjugate q⁻¹ (1 - q)⁻¹ :=
        ⟨by simp, inv_pos.mpr hq_pos, inv_pos.mpr (sub_pos.mpr hq_lt)⟩
      let f : ι → ℝ := fun i ↦ (w i * α i * y i) ^ q
      let g : ι → ℝ := fun i ↦ (w i * (y i) ^ r) ^ (1 - q)
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
        (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (mul_nonneg (hw_nn i) (hα_nn i)) (hy i)) q)
        (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hw_nn i) (Real.rpow_nonneg (hy i) r)) (1 - q))
      have hfg_sum : ∑ i : ι, f i * g i = 1 := by
        rw [← hsum_q]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hq_exp : q + r * (1 - q) = 0 := by
          rw [hq_eq]; have hr1 : r - 1 ≠ 0 := by linarith
          field_simp; ring
        calc f i * g i
          _ = ((w i * α i) ^ q * (y i) ^ q) * ((w i) ^ (1 - q) * ((y i) ^ r) ^ (1 - q)) := by
              dsimp [f, g]
              rw [Real.mul_rpow (mul_nonneg (hw_nn i) (hα_nn i)) (hy i),
                Real.mul_rpow (hw_nn i) (Real.rpow_nonneg (hy i) r)]
          _ = ((w i) ^ q * (w i) ^ (1 - q)) * (α i) ^ q *
                ((y i) ^ q * (y i) ^ (r * (1 - q))) := by
              rw [Real.mul_rpow (hw_nn i) (hα_nn i), ← Real.rpow_mul (hy i)]; ring
          _ = w i * (α i) ^ q := by
              rw [← Real.rpow_add (hw_pos i), add_sub_cancel, Real.rpow_one,
                ← Real.rpow_add (hy_pos i), hq_exp, Real.rpow_zero, mul_one]
      have hf_lp : ∑ i : ι, f i ^ q⁻¹ = ∑ i : ι, α i * w i * y i :=
        (sum_rpow_inv_cancel (fun i ↦ w i * α i * y i)
          (fun i ↦ mul_nonneg (mul_nonneg (hw_nn i) (hα_nn i)) (hy i)) hq_pos.ne').trans
          (Finset.sum_congr rfl fun i _ ↦ by ring)
      set S_y := ∑ i : ι, w i * (y i) ^ r
      have hSy_pos : 0 < S_y := Finset.sum_pos
        (fun i _ ↦ mul_pos (hw_pos i) (Real.rpow_pos_of_pos (hy_pos i) r)) Finset.univ_nonempty
      have hg_lq : ∑ i : ι, g i ^ (1 - q)⁻¹ = S_y :=
        sum_rpow_inv_cancel (fun i ↦ w i * (y i) ^ r)
          (fun i ↦ mul_nonneg (hw_nn i) (Real.rpow_nonneg (hy i) r)) (sub_pos.mpr hq_lt).ne'
      set A := ∑ i : ι, α i * w i * y i
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (hα_nn i) (hw_nn i)) (hy i)
      simp only [one_div, inv_inv] at hholder
      rw [hfg_sum, hf_lp, hg_lq] at hholder
      have hSy_mul : S_y ^ (q - 1) ≤ A ^ q := by
        calc S_y ^ (q - 1)
          _ ≤ (A ^ q * S_y ^ (1 - q)) * S_y ^ (q - 1) := by
              simpa only [one_mul] using
                mul_le_mul_of_nonneg_right hholder (Real.rpow_nonneg hSy_pos.le _)
          _ = A ^ q := by
              rw [mul_assoc, ← Real.rpow_add hSy_pos, show (1 - q) + (q - 1) = 0 by ring,
                Real.rpow_zero, mul_one]
      have hexp_inv : (q - 1) * q⁻¹ = 1 / r := by
        rw [hq_eq]; have hr1 : r - 1 ≠ 0 := by linarith
        have hr0 : r ≠ 0 := hr_neg.ne
        field_simp; ring
      calc S_y ^ (1 / r)
        _ = (S_y ^ (q - 1)) ^ q⁻¹ := by rw [← Real.rpow_mul hSy_pos.le, hexp_inv]
        _ ≤ (A ^ q) ^ q⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg hSy_pos.le _) hSy_mul (inv_pos.mpr hq_pos).le
        _ = A := Real.rpow_rpow_inv hA_nn hq_pos.ne'
  · rw [extWeightedPowerMean_of_pos hp_pos htop w y]
    set r := p.toReal
    have hr_pos : 0 < r := EReal.toReal_pos hp_pos htop
    have hr_lt : r < 1 := toReal_lt_one_of_ne_bot_of_lt_one hbot hp
    have hα_pos : ∀ i, 0 < α i := hα.2.1 hp_pos.le
    set q := conjugatePower p
    have hq_eq : q = r / (r - 1) := by
      dsimp [q]; rw [← EReal.coe_toReal htop hbot, conjugatePower_coe]
    have hpq : Real.HolderConjugate r⁻¹ (1 - r)⁻¹ :=
      ⟨by simp, inv_pos.mpr hr_pos, inv_pos.mpr (sub_pos.mpr hr_lt)⟩
    let f : ι → ℝ := fun i ↦ (w i * α i * y i) ^ r
    let g : ι → ℝ := fun i ↦ (w i * (α i) ^ q) ^ (1 - r)
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
      (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (mul_nonneg (hw_nn i) (hα_nn i)) (hy i)) r)
      (fun i _ ↦ Real.rpow_nonneg (mul_nonneg (hw_nn i) (Real.rpow_nonneg (hα_nn i) q)) (1 - r))
    have hfg_sum : ∑ i : ι, f i * g i = ∑ i : ι, w i * (y i) ^ r := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hr_exp : r + q * (1 - r) = 0 := by
        rw [hq_eq]; have hr1 : r - 1 ≠ 0 := by linarith
        field_simp; ring
      calc f i * g i
        _ = ((w i * α i) ^ r * (y i) ^ r) * ((w i) ^ (1 - r) * ((α i) ^ q) ^ (1 - r)) := by
            dsimp [f, g]
            rw [Real.mul_rpow (mul_nonneg (hw_nn i) (hα_nn i)) (hy i),
              Real.mul_rpow (hw_nn i) (Real.rpow_nonneg (hα_nn i) q)]
        _ = ((w i) ^ r * (w i) ^ (1 - r)) * ((α i) ^ r * (α i) ^ (q * (1 - r))) * (y i) ^ r := by
            rw [Real.mul_rpow (hw_nn i) (hα_nn i), ← Real.rpow_mul (hα_nn i)]; ring
        _ = w i * (y i) ^ r := by
            rw [← Real.rpow_add (hw_pos i), add_sub_cancel, Real.rpow_one,
              ← Real.rpow_add (hα_pos i), hr_exp, Real.rpow_zero, mul_one]
    have hf_lp : ∑ i : ι, f i ^ r⁻¹ = ∑ i : ι, α i * w i * y i :=
      (sum_rpow_inv_cancel (fun i ↦ w i * α i * y i)
        (fun i ↦ mul_nonneg (mul_nonneg (hw_nn i) (hα_nn i)) (hy i)) hr_pos.ne').trans
        (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hg_lq : ∑ i : ι, g i ^ (1 - r)⁻¹ = 1 :=
      (sum_rpow_inv_cancel (fun i ↦ w i * (α i) ^ q)
        (fun i ↦ mul_nonneg (hw_nn i) (Real.rpow_nonneg (hα_nn i) q)) (sub_pos.mpr hr_lt).ne').trans
        hsum_q
    simp only [one_div, inv_inv] at hholder
    rw [hfg_sum, hf_lp, hg_lq, Real.one_rpow, mul_one] at hholder
    have hsum_y_nn : 0 ≤ ∑ i : ι, w i * (y i) ^ r :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (Real.rpow_nonneg (hy i) r)
    set A := ∑ i : ι, α i * w i * y i
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hα_nn i) (hw_nn i)) (hy i)
    calc (∑ i : ι, w i * (y i) ^ r) ^ (1 / r)
      _ = (∑ i : ι, w i * (y i) ^ r) ^ r⁻¹ := by rw [one_div]
      _ ≤ (A ^ r) ^ r⁻¹ := Real.rpow_le_rpow hsum_y_nn hholder (inv_pos.mpr hr_pos).le
      _ = A := Real.rpow_rpow_inv hA_nn hr_pos.ne'

/-- Lower boundedness of the dual objective range
`{∑ i, α i * w i * y i | α ∈ admissibleMultiplierSet p w}` for nonnegative `w` and `y`. -/
lemma bddBelow_range_sum_mul_admissibleMultiplierSet {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) {w y : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i) :
    BddBelow (Set.range fun α : admissibleMultiplierSet p w ↦ ∑ i : ι, α.1 i * w i * y i) := by
  refine ⟨0, Set.forall_mem_range.mpr fun α ↦ Finset.sum_nonneg fun i _ ↦ ?_⟩
  exact mul_nonneg (mul_nonneg (α.2.1 i) (hw i)) (hy i)

private lemma sum_w_mul_rpow_eq_mean_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp_bot : p ≠ ⊥) (hp_top : p ≠ ⊤) (hp0 : p ≠ 0) {w y : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hy_pos : ∀ i, 0 < y i) :
    ∑ i : ι, w i * (y i) ^ p.toReal = (extWeightedPowerMean p w y) ^ p.toReal := by
  have hr_ne : p.toReal ≠ 0 := EReal.toReal_ne_zero_iff.mpr ⟨hp0, hp_top, hp_bot⟩
  have hM_def := extWeightedPowerMean_of_ne_zero hp_bot hp_top hp0 w y (fun h ↦ by
    obtain ⟨i, hi⟩ := h.2; exact (hy_pos i).ne' hi)
  have hsum_nn : 0 ≤ ∑ i : ι, w i * (y i) ^ p.toReal :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (hy_pos i).le p.toReal)
  have h1 : (extWeightedPowerMean p w y) ^ p.toReal =
      ((∑ i : ι, w i * (y i) ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by rw [← hM_def]
  rw [one_div, Real.rpow_inv_rpow hsum_nn hr_ne] at h1
  exact h1.symm

private lemma exists_mem_admissibleMultiplierSet_sum_mul_eq_of_pos {ι : Type*} [Fintype ι]
    [Nonempty ι] {p : EReal} (hp_bot : p ≠ ⊥) (hp1 : p < 1) {w y : ι → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : ι, w i = 1) (hy_pos : ∀ i, 0 < y i) :
    ∃ α ∈ admissibleMultiplierSet p w,
      ∑ i : ι, α i * w i * y i = extWeightedPowerMean p w y := by
  have htop : p ≠ ⊤ := ne_top_of_lt hp1
  set M := extWeightedPowerMean p w y
  have hM_pos : 0 < M := extWeightedPowerMean_pos p hw_pos hy_pos
  set r := p.toReal
  set α : ι → ℝ := fun i ↦ (y i / M) ^ (r - 1)
  have hα_pos : ∀ i, 0 < α i := fun i ↦
    Real.rpow_pos_of_pos (div_pos (hy_pos i) hM_pos) (r - 1)
  refine ⟨α, ?_, ?_⟩
  · rw [← mem_admissibleMultiplierSet_iff_of_nonneg hp1 hw_pos]
    refine ⟨fun i ↦ (hα_pos i).le, ?_⟩
    by_cases hp0 : p = 0
    · subst hp0
      have hr0 : r = 0 := EReal.toReal_zero
      simp only [conjugatePower_zero, EReal.coe_zero, extWeightedPowerMean_zero]
      have hM_prod : ∏ i : ι, (y i) ^ (w i) = M := (extWeightedPowerMean_zero w y).symm
      have hprod_eq : ∏ i : ι, (α i) ^ (w i) =
          (∏ i : ι, M ^ (w i)) / ∏ i : ι, (y i) ^ (w i) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [α]
        rw [hr0, zero_sub, Real.rpow_neg_one, inv_div, Real.div_rpow hM_pos.le (hy_pos i).le]
      rw [hprod_eq, ← Real.rpow_sum_of_pos hM_pos, hw_sum, Real.rpow_one, hM_prod,
        div_self hM_pos.ne']
    · have hr_ne : r ≠ 0 := EReal.toReal_ne_zero_iff.mpr ⟨hp0, htop, hp_bot⟩
      have hr_lt : r < 1 := toReal_lt_one_of_ne_bot_of_lt_one hp_bot hp1
      have hr1_ne : r - 1 ≠ 0 := by linarith
      set q := conjugatePower p
      have hq_eq : q = r / (r - 1) := by
        dsimp [q]; rw [← EReal.coe_toReal htop hp_bot, conjugatePower_coe]
      have hq_ne : conjugatePower p ≠ 0 := by
        change q ≠ 0; rw [hq_eq]; exact div_ne_zero hr_ne hr1_ne
      rw [extWeightedPowerMean_of_ne_zero (EReal.coe_ne_bot q) (EReal.coe_ne_top q)
        (EReal.coe_ne_zero.mpr hq_ne) w α (fun h ↦ by
          obtain ⟨i, hi⟩ := h.2; exact (hα_pos i).ne' hi), EReal.toReal_coe]
      have hM_rpow : ∑ i : ι, w i * (y i) ^ r = M ^ r :=
        sum_w_mul_rpow_eq_mean_rpow hp_bot htop hp0 (fun i ↦ (hw_pos i).le) hy_pos
      have hsum_alpha : ∑ i : ι, w i * (α i) ^ q = 1 := by
        have hpow_eq : ∀ i, (α i) ^ q = (y i) ^ r / M ^ r := fun i ↦ by
          dsimp [α]
          rw [← Real.rpow_mul (div_pos (hy_pos i) hM_pos).le, hq_eq,
            mul_div_cancel₀ r hr1_ne, Real.div_rpow (hy_pos i).le hM_pos.le]
        simp_rw [hpow_eq, mul_div_assoc', ← Finset.sum_div, hM_rpow,
          div_self (Real.rpow_pos_of_pos hM_pos r).ne']
      rw [hsum_alpha, Real.one_rpow]
  · have hterm : ∀ i, α i * w i * y i = w i * ((y i) ^ r / M ^ (r - 1)) := fun i ↦ by
      dsimp [α]; rw [Real.div_rpow (hy_pos i).le hM_pos.le]
      have hyr : (y i) ^ (r - 1) * y i = (y i) ^ r := by
        rw [← Real.rpow_add_one (hy_pos i).ne', sub_add_cancel]
      calc ((y i) ^ (r - 1) / M ^ (r - 1)) * w i * y i
        _ = w i * (((y i) ^ (r - 1) * y i) / M ^ (r - 1)) := by ring
        _ = w i * ((y i) ^ r / M ^ (r - 1)) := by rw [hyr]
    simp_rw [hterm, mul_div_assoc', ← Finset.sum_div]
    by_cases hp0 : p = 0
    · subst hp0; have hr0 : r = 0 := EReal.toReal_zero
      simp [hr0, hw_sum, Real.rpow_neg_one]
    · have hM_rpow : ∑ i : ι, w i * (y i) ^ r = M ^ r :=
        sum_w_mul_rpow_eq_mean_rpow hp_bot htop hp0 (fun i ↦ (hw_pos i).le) hy_pos
      rw [hM_rpow, ← Real.rpow_sub hM_pos, sub_sub_cancel, Real.rpow_one]

private lemma continuous_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_pos_lt_add_of_continuous_zero {M L δ : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = M)
    (hperturb : ∀ ε : ℝ, 0 < ε → L ≤ g ε) : L ≤ M + δ := by
  have hcont : ContinuousAt g 0 := hg.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont δ hδ
  have hε_pos : 0 < η / 2 := half_pos hη_pos
  have hdist : dist (g (η / 2)) (g 0) < δ := by
    apply hη; rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hη_pos
  rw [hg0, Real.dist_eq, abs_lt] at hdist
  exact le_trans (hperturb (η / 2) hε_pos) (by linarith)

/-- Variational supporting-hyperplane characterization of `extWeightedPowerMean`:
for `p < 1`, positive normalized weights `w`, and nonnegative `y`,
`extWeightedPowerMean p w y = ⨅ α : admissibleMultiplierSet p w, ∑ i, α.1 i * w i * y i`. -/
theorem extWeightedPowerMean_eq_iInf_sum_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp : p < 1) {w y : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i : ι, w i = 1) (hy : ∀ i, 0 ≤ y i) :
    extWeightedPowerMean p w y =
      ⨅ α : admissibleMultiplierSet p w, ∑ i : ι, α.1 i * w i * y i := by
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hne : Nonempty (admissibleMultiplierSet p w) :=
    ⟨⟨1, ones_mem_admissibleMultiplierSet p hw_sum⟩⟩
  have hbdd := bddBelow_range_sum_mul_admissibleMultiplierSet p hw_nn hy
  refine le_antisymm (le_ciInf fun α ↦ extWeightedPowerMean_le_sum_mul hp hw_pos hw_sum hy α.2) ?_
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hbot : p = ⊥
  · subst hbot; obtain ⟨i₀, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty y
    classical
    set α : ι → ℝ := fun i ↦ if i = i₀ then (w i₀)⁻¹ else 0
    have hα_mem : α ∈ admissibleMultiplierSet ⊥ w := by
      refine ⟨fun i ↦ ?_, by simp, ?_⟩
      · dsimp [α]; split_ifs
        · exact inv_nonneg.mpr (hw_pos i₀).le
        · exact le_rfl
      · simp only [conjugatePower_bot, EReal.coe_one, extWeightedPowerMean_one]
        have hterm : ∀ i : ι, w i * α i = if i = i₀ then 1 else 0 := fun i ↦ by
          dsimp [α]; split_ifs with hi
          · rw [hi, mul_inv_cancel₀ (hw_pos i₀).ne']
          · rw [mul_zero]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hval : ∑ i : ι, α i * w i * y i = extWeightedPowerMean ⊥ w y := by
      have hterm : ∀ i : ι, α i * w i * y i = if i = i₀ then y i₀ else 0 := fun i ↦ by
        dsimp [α]; split_ifs with hi
        · rw [hi, inv_mul_cancel₀ (hw_pos i₀).ne', one_mul]
        · rw [zero_mul, zero_mul]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, extWeightedPowerMean_bot,
        hmin]
    exact le_trans (ciInf_le hbdd ⟨α, hα_mem⟩) (hval ▸ le_add_of_nonneg_right hδ.le)
  by_cases hy_pos : ∀ i, 0 < y i
  · obtain ⟨α, hα_mem, hval⟩ :=
      exists_mem_admissibleMultiplierSet_sum_mul_eq_of_pos hbot hp hw_pos hw_sum hy_pos
    exact le_trans (ciInf_le hbdd ⟨α, hα_mem⟩) (hval ▸ le_add_of_nonneg_right hδ.le)
  push Not at hy_pos; obtain ⟨i₀, hi₀⟩ := hy_pos
  have hy₀ : y i₀ = 0 := le_antisymm hi₀ (hy i₀)
  have hperturb : ∀ ε : ℝ, 0 < ε →
      (⨅ α' : admissibleMultiplierSet p w, ∑ i : ι, α'.1 i * w i * y i) ≤
        extWeightedPowerMean p w (fun i ↦ y i + ε) := by
    intro ε hε
    obtain ⟨α, hα_mem, hval⟩ := exists_mem_admissibleMultiplierSet_sum_mul_eq_of_pos
      hbot hp hw_pos hw_sum (fun i ↦ add_pos_of_nonneg_of_pos (hy i) hε)
    calc ⨅ α' : admissibleMultiplierSet p w, ∑ i : ι, α'.1 i * w i * y i
      _ ≤ ∑ i : ι, α i * w i * y i := ciInf_le hbdd ⟨α, hα_mem⟩
      _ ≤ ∑ i : ι, α i * w i * (y i + ε) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
            (mul_nonneg (hα_mem.1 i) (hw_nn i))
      _ = extWeightedPowerMean p w (fun i ↦ y i + ε) := hval
  have htop : p ≠ ⊤ := ne_top_of_lt hp
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · rw [extWeightedPowerMean_of_neg_of_exists_zero hbot hp_neg w y ⟨i₀, hy₀⟩, zero_add]
    have hr_neg : p.toReal < 0 := EReal.toReal_neg hp_neg hbot
    set C := (w i₀) ^ (1 / p.toReal)
    have hC_pos : 0 < C := Real.rpow_pos_of_pos (hw_pos i₀) (1 / p.toReal)
    set ε := δ / (C + 1)
    have hε_pos : 0 < ε := div_pos hδ (by linarith)
    have hbound : extWeightedPowerMean p w (fun i ↦ y i + ε) ≤ C * ε := by
      have hyε_pos : ∀ i, 0 < y i + ε := fun i ↦ add_pos_of_nonneg_of_pos (hy i) hε_pos
      rw [extWeightedPowerMean_of_neg_of_forall_ne_zero hbot hp_neg w _ (fun i ↦ (hyε_pos i).ne')]
      have hterm_pos : 0 < w i₀ * ε ^ p.toReal :=
        mul_pos (hw_pos i₀) (Real.rpow_pos_of_pos hε_pos p.toReal)
      have hle_sum : w i₀ * ε ^ p.toReal ≤ ∑ i : ι, w i * (y i + ε) ^ p.toReal :=
        (by rw [hy₀, zero_add] : w i₀ * ε ^ p.toReal = w i₀ * (y i₀ + ε) ^ p.toReal) ▸
          Finset.single_le_sum (fun i _ ↦
            mul_nonneg (hw_nn i) (Real.rpow_nonneg (hyε_pos i).le p.toReal)) (Finset.mem_univ i₀)
      calc (∑ i : ι, w i * (y i + ε) ^ p.toReal) ^ (1 / p.toReal)
        _ ≤ (w i₀ * ε ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow_of_nonpos hterm_pos hle_sum (one_div_neg.mpr hr_neg).le
        _ = C * ε := by
            rw [Real.mul_rpow (hw_nn i₀) (Real.rpow_nonneg hε_pos.le p.toReal),
              one_div, Real.rpow_rpow_inv hε_pos.le hr_neg.ne]
            dsimp [C]; rw [one_div]
    calc ⨅ α' : admissibleMultiplierSet p w, ∑ i : ι, α'.1 i * w i * y i
      _ ≤ extWeightedPowerMean p w (fun i ↦ y i + ε) := hperturb ε hε_pos
      _ ≤ C * ε := hbound
      _ = δ * (C / (C + 1)) := by dsimp [ε]; ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) hδ.le
      _ = δ := mul_one δ
  · refine exists_pos_lt_add_of_continuous_zero hδ (g := fun ε ↦ ∏ i : ι, (y i + ε) ^ (w i))
      (continuous_finset_prod' Finset.univ fun i _ ↦
        (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (hw_nn i))
      (by simp) (fun ε hε ↦ by simpa [extWeightedPowerMean_zero] using hperturb ε hε)
  · have hr_pos : 0 < p.toReal := EReal.toReal_pos hp_pos htop
    refine exists_pos_lt_add_of_continuous_zero hδ
      (g := fun ε ↦ (∑ i : ι, w i * (y i + ε) ^ p.toReal) ^ (1 / p.toReal))
      ((continuous_finset_sum' Finset.univ fun i _ ↦ continuous_const.mul
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hr_pos.le)).rpow_const
        fun _ ↦ Or.inr (one_div_nonneg.mpr hr_pos.le))
      (by simp [extWeightedPowerMean_of_pos hp_pos htop])
      (fun ε hε ↦ by
        have hp_eq := extWeightedPowerMean_of_pos hp_pos htop w (fun i ↦ y i + ε)
        exact hp_eq ▸ hperturb ε hε)

end VariationalCharacterization

/-! ### Exponential and power convex reparametrization -/

section Reparametrization

/-- Reparametrization domain `reparamDomain p w` in `ι → ℝ`:
the `w`-orthogonal hyperplane `{β | ∑ i, w i * β i = 0}` for `p = 0`,
the closed probability simplex `{β | (∀ i, 0 ≤ β i) ∧ ∑ i, β i = 1}` for `p < 0`,
and the open probability simplex `{β | (∀ i, 0 < β i) ∧ ∑ i, β i = 1}` for `0 < p`. -/
noncomputable def reparamDomain {ι : Type*} [Fintype ι] (p : EReal) (w : ι → ℝ) :
    Set (ι → ℝ) :=
  if p = 0 then {β | ∑ i : ι, w i * β i = 0}
  else if p < 0 then {β | (∀ i, 0 ≤ β i) ∧ ∑ i : ι, β i = 1}
  else {β | (∀ i, 0 < β i) ∧ ∑ i : ι, β i = 1}

/-- Definitional unfolding of `reparamDomain`. -/
theorem reparamDomain_def {ι : Type*} [Fintype ι] (p : EReal) (w : ι → ℝ) :
    reparamDomain p w =
      if p = 0 then {β | ∑ i : ι, w i * β i = 0}
      else if p < 0 then {β | (∀ i, 0 ≤ β i) ∧ ∑ i : ι, β i = 1}
      else {β | (∀ i, 0 < β i) ∧ ∑ i : ι, β i = 1} := by rfl

/-- Trichotomy membership characterization for `reparamDomain`. -/
@[grind =]
lemma mem_reparamDomain_iff {ι : Type*} [Fintype ι] {p : EReal} {w β : ι → ℝ} :
    β ∈ reparamDomain p w ↔
      (p = 0 ∧ ∑ i : ι, w i * β i = 0) ∨
      (p < 0 ∧ (∀ i, 0 ≤ β i) ∧ ∑ i : ι, β i = 1) ∨
      (0 < p ∧ (∀ i, 0 < β i) ∧ ∑ i : ι, β i = 1) := by
  rw [reparamDomain_def]
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · simp [hp_neg, hp_neg.ne, hp_neg.not_gt]
  · simp
  · simp [hp_pos, hp_pos.ne', hp_pos.not_gt]

/-- Reparametrization map sending `β : ι → ℝ` to `exp (β i)` when `p = 0` and to
`(β i / w i) ^ (1 / conjugatePower p)` when `p ≠ 0`. -/
noncomputable def reparamMap {ι : Type*}
    (p : EReal) (w : ι → ℝ) (β : ι → ℝ) (i : ι) : ℝ :=
  if p = 0 then Real.exp (β i)
  else (β i / w i) ^ (1 / conjugatePower p)

/-- Definitional unfolding of `reparamMap`. -/
theorem reparamMap_def {ι : Type*} (p : EReal) (w : ι → ℝ) :
    reparamMap p w = fun β i ↦
      if p = 0 then Real.exp (β i)
      else (β i / w i) ^ (1 / conjugatePower p) := by rfl

/-- Coordinatewise evaluation of `reparamMap`. -/
@[grind =]
lemma reparamMap_apply {ι : Type*} (p : EReal) (w β : ι → ℝ) (i : ι) :
    reparamMap p w β i =
      if p = 0 then Real.exp (β i)
      else (β i / w i) ^ (1 / conjugatePower p) := by rfl

private lemma sum_smul_add_smul_eq_one {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : ∑ i : ι, x i = 1) (hy : ∑ i : ι, y i = 1) {a b : ℝ} (hab : a + b = 1) :
    ∑ i : ι, (a * x i + b * y i) = 1 := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_one, hab]

/-- Convexity of `reparamDomain p w` for every exponent `p : EReal` and weight vector `w`. -/
theorem convex_reparamDomain {ι : Type*} [Fintype ι] (p : EReal) (w : ι → ℝ) :
    Convex ℝ (reparamDomain p w) := by
  rw [reparamDomain_def]
  split_ifs with hp0 hp_neg
  · intro x hx y hy a b _ _ _
    change ∑ i : ι, w i * (a • x + b • y) i = 0
    have hx' : ∑ i : ι, w i * x i = 0 := hx
    have hy' : ∑ i : ι, w i * y i = 0 := hy
    calc ∑ i : ι, w i * (a * x i + b * y i)
      _ = a * (∑ i : ι, w i * x i) + b * (∑ i : ι, w i * y i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
            (Finset.sum_congr rfl fun i _ ↦ by ring)
      _ = 0 := by rw [hx', hy', mul_zero, mul_zero, add_zero]
  · intro x hx y hy a b ha hb hab
    exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
      sum_smul_add_smul_eq_one hx.2 hy.2 hab⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ ?_, sum_smul_add_smul_eq_one hx.2 hy.2 hab⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      simpa using mul_pos hb_pos (hy.1 i)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 i)) (mul_nonneg hb (hy.1 i).le)

/-- Nonemptiness of `reparamDomain p w` for every exponent `p : EReal` and weight vector `w`. -/
theorem nonempty_reparamDomain {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : EReal) (w : ι → ℝ) :
    (reparamDomain p w).Nonempty := by
  classical
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · refine ⟨Pi.single (Classical.arbitrary ι) 1, ?_⟩
    simp only [mem_reparamDomain_iff, hp_neg, true_and]
    refine Or.inr (Or.inl ⟨fun i ↦ ?_, by simp⟩)
    by_cases hi : i = Classical.arbitrary ι
    · subst hi; simp
    · simp [hi]
  · refine ⟨0, ?_⟩; simp [mem_reparamDomain_iff]
  · refine ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, ?_⟩
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    simp [mem_reparamDomain_iff, hp_pos, inv_pos.mpr hcard_pos, hcard_pos.ne']

private lemma mem_reparamDomain_of_neg {ι : Type*} [Fintype ι] {p : EReal} (hp : p < 0)
    {w β : ι → ℝ} (hβ : β ∈ reparamDomain p w) :
    (∀ i, 0 ≤ β i) ∧ ∑ i : ι, β i = 1 := by
  simpa [mem_reparamDomain_iff, hp, hp.ne, hp.not_gt] using hβ

private lemma mem_reparamDomain_of_pos {ι : Type*} [Fintype ι] {p : EReal} (hp : 0 < p)
    {w β : ι → ℝ} (hβ : β ∈ reparamDomain p w) :
    (∀ i, 0 < β i) ∧ ∑ i : ι, β i = 1 := by
  simpa [mem_reparamDomain_iff, hp, hp.ne', hp.not_gt] using hβ

private lemma sum_w_mul_reparamMap_rpow {ι : Type*} [Fintype ι]
    {p : EReal} (hp0 : p ≠ 0) {w β : ι → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hβ_nn : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i : ι, β i = 1) (hq_ne : conjugatePower p ≠ 0) :
    ∑ i : ι, w i * (reparamMap p w β i) ^ conjugatePower p = 1 := by
  calc ∑ i : ι, w i * (reparamMap p w β i) ^ conjugatePower p
    _ = ∑ i : ι, w i * (β i / w i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [reparamMap_apply, hp0, ↓reduceIte, one_div]
        rw [Real.rpow_inv_rpow (div_nonneg (hβ_nn i) (hw_pos i).le) hq_ne]
    _ = ∑ i : ι, β i := Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ _ (hw_pos i).ne'
    _ = 1 := hβ_sum

private lemma reparamMap_inj_of_ne_zero {ι : Type*}
    {p : EReal} (hp0 : p ≠ 0) (hq_ne : conjugatePower p ≠ 0) {w β₁ β₂ : ι → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hβ₁ : ∀ i, 0 ≤ β₁ i) (hβ₂ : ∀ i, 0 ≤ β₂ i)
    (hfun : reparamMap p w β₁ = reparamMap p w β₂) : β₁ = β₂ := by
  ext i
  have hi := congrFun hfun i
  simp only [reparamMap_apply, hp0, ↓reduceIte, one_div] at hi
  have hpow : ((β₁ i / w i) ^ (conjugatePower p)⁻¹) ^ conjugatePower p =
      ((β₂ i / w i) ^ (conjugatePower p)⁻¹) ^ conjugatePower p := by rw [hi]
  rw [Real.rpow_inv_rpow (div_nonneg (hβ₁ i) (hw_pos i).le) hq_ne,
    Real.rpow_inv_rpow (div_nonneg (hβ₂ i) (hw_pos i).le) hq_ne] at hpow
  exact (div_left_inj₀ (hw_pos i).ne').mp hpow

/-- Bijection between `reparamDomain p w` and `admissibleMultiplierSet p w` under `reparamMap p w`
for all `p < 1` and positive weights `w`. -/
theorem bijOn_reparamMap {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : EReal} (hp : p < 1) {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) :
    Set.BijOn (reparamMap p w) (reparamDomain p w) (admissibleMultiplierSet p w) := by
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    rw [← mem_admissibleMultiplierSet_iff_of_nonneg hp hw_pos]
    rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · obtain ⟨hβ_nn, hβ_sum⟩ := mem_reparamDomain_of_neg hp_neg hβ
      by_cases hbot : p = ⊥
      · subst hbot
        refine ⟨fun i ↦ ?_, ?_⟩
        · simp [reparamMap_apply, div_nonneg (hβ_nn i) (hw_nn i)]
        · simp only [conjugatePower_bot, EReal.coe_one, extWeightedPowerMean_one,
            reparamMap_apply, EReal.bot_ne_zero, ↓reduceIte, div_one, Real.rpow_one]
          exact (Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ _ (hw_pos i).ne').trans hβ_sum
      · obtain ⟨hq_pos, _⟩ := conjugatePower_pos_and_lt_one_of_neg hbot hp_neg
        set q := conjugatePower p
        refine ⟨fun i ↦ ?_, ?_⟩
        · simp only [reparamMap_apply, hp_neg.ne, ↓reduceIte]
          exact Real.rpow_nonneg (div_nonneg (hβ_nn i) (hw_nn i)) (1 / q)
        · rw [extWeightedPowerMean_of_pos (EReal.coe_pos.mpr hq_pos) (EReal.coe_ne_top q),
            EReal.toReal_coe,
            sum_w_mul_reparamMap_rpow hp_neg.ne hw_pos hβ_nn hβ_sum hq_pos.ne', Real.one_rpow]
    · have hβ' : ∑ i : ι, w i * β i = 0 := by simpa [mem_reparamDomain_iff] using hβ
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp [reparamMap_apply, Real.exp_nonneg]
      · simp only [conjugatePower_zero, EReal.coe_zero, extWeightedPowerMean_zero,
          reparamMap_apply, ↓reduceIte]
        have hprod : ∏ i : ι, (Real.exp (β i)) ^ (w i) = Real.exp (∑ i : ι, w i * β i) := by
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun i _ ↦ by
            rw [Real.rpow_def_of_pos (Real.exp_pos (β i)), Real.log_exp, mul_comm]
        rw [hprod, hβ', Real.exp_zero]
    · obtain ⟨hβ_pos, hβ_sum⟩ := mem_reparamDomain_of_pos hp_pos hβ
      have hq_neg : conjugatePower p < 0 := conjugatePower_neg_of_pos_of_lt_one hp_pos hp
      set q := conjugatePower p
      have hα_pos : ∀ i, 0 < reparamMap p w β i := fun i ↦ by
        simp only [reparamMap_apply, hp_pos.ne', ↓reduceIte]
        exact Real.rpow_pos_of_pos (div_pos (hβ_pos i) (hw_pos i)) (1 / q)
      refine ⟨fun i ↦ (hα_pos i).le, ?_⟩
      rw [extWeightedPowerMean_of_neg_of_forall_ne_zero (EReal.coe_ne_bot q)
        (EReal.coe_neg'.mpr hq_neg) w _ (fun i ↦ (hα_pos i).ne'), EReal.toReal_coe,
        sum_w_mul_reparamMap_rpow hp_pos.ne' hw_pos (fun i ↦ (hβ_pos i).le) hβ_sum hq_neg.ne,
        Real.one_rpow]
  · intro β₁ hβ₁ β₂ hβ₂ hfun
    rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · have hq_ne : conjugatePower p ≠ 0 := by
        by_cases hbot : p = ⊥
        · subst hbot; simp
        · exact (conjugatePower_pos_and_lt_one_of_neg hbot hp_neg).1.ne'
      exact reparamMap_inj_of_ne_zero hp_neg.ne hq_ne hw_pos
        (mem_reparamDomain_of_neg hp_neg hβ₁).1 (mem_reparamDomain_of_neg hp_neg hβ₂).1 hfun
    · ext i; have hi := congrFun hfun i
      simp only [reparamMap_apply, ↓reduceIte] at hi; exact Real.exp_injective hi
    · exact reparamMap_inj_of_ne_zero hp_pos.ne'
        (conjugatePower_neg_of_pos_of_lt_one hp_pos hp).ne hw_pos
        (fun j ↦ ((mem_reparamDomain_of_pos hp_pos hβ₁).1 j).le)
        (fun j ↦ ((mem_reparamDomain_of_pos hp_pos hβ₂).1 j).le) hfun
  · intro α hα
    rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · by_cases hbot : p = ⊥
      · subst hbot
        have hmean : ∑ i : ι, w i * α i = 1 := by
          have hm := hα.2.2
          simpa only [conjugatePower_bot, EReal.coe_one, extWeightedPowerMean_one] using hm
        refine ⟨fun i ↦ w i * α i, ?_, funext fun i ↦ ?_⟩
        · simp only [mem_reparamDomain_iff, EReal.bot_lt_zero, true_and]
          exact Or.inr (Or.inl ⟨fun i ↦ mul_nonneg (hw_nn i) (hα.1 i), hmean⟩)
        · simp [reparamMap_apply, mul_div_cancel_left₀ _ (hw_pos i).ne']
      · have hsum_q : ∑ i : ι, w i * (α i) ^ conjugatePower p = 1 :=
          sum_weighted_rpow_eq_one_of_mem hbot hp_neg.ne hp hw_nn hα
        have hq_ne : conjugatePower p ≠ 0 :=
          (conjugatePower_pos_and_lt_one_of_neg hbot hp_neg).1.ne'
        refine ⟨fun i ↦ w i * (α i) ^ conjugatePower p, ?_, funext fun i ↦ ?_⟩
        · simp only [mem_reparamDomain_iff, hp_neg, true_and]
          exact Or.inr (Or.inl ⟨fun i ↦
            mul_nonneg (hw_nn i) (Real.rpow_nonneg (hα.1 i) _), hsum_q⟩)
        · simp only [reparamMap_apply, hp_neg.ne, ↓reduceIte, one_div]
          rw [mul_div_cancel_left₀ _ (hw_pos i).ne', Real.rpow_rpow_inv (hα.1 i) hq_ne]
    · have hα_pos : ∀ i, 0 < α i := hα.2.1 le_rfl
      have hprod : ∏ i : ι, (α i) ^ (w i) = 1 := by
        have hm := hα.2.2
        simpa only [conjugatePower_zero, EReal.coe_zero, extWeightedPowerMean_zero] using hm
      refine ⟨fun i ↦ Real.log (α i), ?_, funext fun i ↦ ?_⟩
      · simp only [mem_reparamDomain_iff, true_and, lt_self_iff_false, false_and, or_false]
        apply Real.exp_injective
        rw [Real.exp_zero, Real.exp_sum, ← hprod]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Real.rpow_def_of_pos (hα_pos i), mul_comm]
      · simp [reparamMap_apply, Real.exp_log (hα_pos i)]
    · have hα_pos : ∀ i, 0 < α i := hα.2.1 hp_pos.le
      have hsum_q : ∑ i : ι, w i * (α i) ^ conjugatePower p = 1 :=
        sum_weighted_rpow_eq_one_of_mem (ne_bot_of_gt hp_pos) hp_pos.ne' hp hw_nn hα
      have hq_ne : conjugatePower p ≠ 0 := (conjugatePower_neg_of_pos_of_lt_one hp_pos hp).ne
      refine ⟨fun i ↦ w i * (α i) ^ conjugatePower p, ?_, funext fun i ↦ ?_⟩
      · simp only [mem_reparamDomain_iff, hp_pos, true_and]
        exact Or.inr (Or.inr ⟨fun i ↦
          mul_pos (hw_pos i) (Real.rpow_pos_of_pos (hα_pos i) _), hsum_q⟩)
      · simp only [reparamMap_apply, hp_pos.ne', ↓reduceIte, one_div]
        rw [mul_div_cancel_left₀ _ (hw_pos i).ne', Real.rpow_rpow_inv (hα.1 i) hq_ne]

private lemma convexOn_rpow_Ioi_of_neg {s : ℝ} (hs : s < 0) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ s) := by
  refine StrictConvexOn.convexOn (StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) ?_ ?_)
  · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)
  · rw [interior_Ioi]
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    have hdx : deriv (fun t : ℝ ↦ t ^ s) x = s * x ^ (s - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv
    have hdy : deriv (fun t : ℝ ↦ t ^ s) y = s * y ^ (s - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    rw [hdx, hdy]
    exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) hs

private lemma reparamMap_eq_rpow_of_ne_zero {ι : Type*}
    {p : EReal} (hp0 : p ≠ 0) (w : ι → ℝ) (i : ι) :
    (fun β ↦ reparamMap p w β i) = fun β ↦ (β i / w i) ^ (1 / conjugatePower p) :=
  funext fun β ↦ by simp [reparamMap_apply, hp0]

/-- Coordinatewise convexity of `reparamMap p w` on `reparamDomain p w` for all `p < 1` and
positive weights `w`. -/
theorem convexOn_reparamMap_coord {ι : Type*} [Fintype ι]
    {p : EReal} (hp : p < 1) {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) :
    ∀ i, ConvexOn ℝ (reparamDomain p w) (fun β ↦ reparamMap p w β i) := by
  intro i
  set L : (ι → ℝ) →ₗ[ℝ] ℝ := (w i)⁻¹ • LinearMap.proj i
  have hL : ∀ β : ι → ℝ, L β = β i / w i := fun β ↦ by simp [L, div_eq_inv_mul]
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · have hq_ge_one : 1 ≤ 1 / conjugatePower p := by
      by_cases hbot : p = ⊥
      · subst hbot; simp
      · obtain ⟨hq_pos, hq_lt⟩ := conjugatePower_pos_and_lt_one_of_neg hbot hp_neg
        exact one_le_one_div hq_pos hq_lt.le
    have hcomp : ConvexOn ℝ (L ⁻¹' Set.Ici 0) (fun β ↦ (β i / w i) ^ (1 / conjugatePower p)) := by
      simpa [Function.comp_def, hL] using (convexOn_rpow hq_ge_one).comp_linearMap L
    rw [reparamMap_eq_rpow_of_ne_zero hp_neg.ne w i]
    refine hcomp.subset (fun β hβ ↦ ?_) (convex_reparamDomain p w)
    simp only [Set.mem_preimage, Set.mem_Ici, hL]
    exact div_nonneg ((mem_reparamDomain_of_neg hp_neg hβ).1 i) (hw_pos i).le
  · set P : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have hcomp : ConvexOn ℝ (P ⁻¹' Set.univ) (fun β ↦ Real.exp (β i)) := by
      simpa [Function.comp_def, P] using convexOn_exp.comp_linearMap P
    rw [show (fun β ↦ reparamMap 0 w β i) = fun β ↦ Real.exp (β i) from
      funext fun β ↦ by simp [reparamMap_apply]]
    exact hcomp.subset (fun _ _ ↦ Set.mem_univ _) (convex_reparamDomain 0 w)
  · have hinv_neg : 1 / conjugatePower p < 0 :=
      one_div_neg.mpr (conjugatePower_neg_of_pos_of_lt_one hp_pos hp)
    have hcomp : ConvexOn ℝ (L ⁻¹' Set.Ioi 0) (fun β ↦ (β i / w i) ^ (1 / conjugatePower p)) := by
      simpa [Function.comp_def, hL] using (convexOn_rpow_Ioi_of_neg hinv_neg).comp_linearMap L
    rw [reparamMap_eq_rpow_of_ne_zero hp_pos.ne' w i]
    refine hcomp.subset (fun β hβ ↦ ?_) (convex_reparamDomain p w)
    simp only [Set.mem_preimage, Set.mem_Ioi, hL]
    exact div_pos ((mem_reparamDomain_of_pos hp_pos hβ).1 i) (hw_pos i)

/-- Coordinatewise continuity of `reparamMap p w` on `reparamDomain p w` for all `p < 1` and
positive weights `w`. -/
theorem continuousOn_reparamMap_coord {ι : Type*} [Fintype ι]
    {p : EReal} (hp : p < 1) {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) :
    ∀ i, ContinuousOn (fun β ↦ reparamMap p w β i) (reparamDomain p w) := by
  intro i
  have hdiv : Continuous (fun β : ι → ℝ ↦ β i / w i) :=
    (continuous_apply (A := fun _ : ι ↦ ℝ) i).div_const (w i)
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · have hinv_nn : 0 ≤ 1 / conjugatePower p := by
      by_cases hbot : p = ⊥
      · subst hbot; simp
      · exact one_div_nonneg.mpr (conjugatePower_pos_and_lt_one_of_neg hbot hp_neg).1.le
    rw [reparamMap_eq_rpow_of_ne_zero hp_neg.ne w i]
    exact hdiv.continuousOn.rpow_const fun _ _ ↦ Or.inr hinv_nn
  · rw [show (fun β ↦ reparamMap 0 w β i) = fun β ↦ Real.exp (β i) from
      funext fun β ↦ by simp [reparamMap_apply]]
    exact (Real.continuous_exp.comp (continuous_apply (A := fun _ : ι ↦ ℝ) i)).continuousOn
  · rw [reparamMap_eq_rpow_of_ne_zero hp_pos.ne' w i]
    exact hdiv.continuousOn.rpow_const fun β hβ ↦
      Or.inl (div_pos ((mem_reparamDomain_of_pos hp_pos hβ).1 i) (hw_pos i)).ne'

end Reparametrization

/-! ### Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Fin2Witnesses

private lemma lt_rpow_half_of_sq_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 < b) :
    a < b ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_lt_rpow_iff ha (Real.rpow_nonneg hb _) (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul hb, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  simpa using hab

private lemma rpow_half_lt_of_lt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a < b ^ 2) :
    a ^ (1 / 2 : ℝ) < b := by
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha _) hb (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul ha, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  simpa using hab

private lemma rpow_half_sq {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

/-- Concrete `Fin 2` harmonic mean witness (`p = -1`): `M_{-1}([1/2, 1/2], [1, 4]) = 8 / 5`. -/
lemma extWeightedPowerMean_fin2_neg_one :
    extWeightedPowerMean (-1) ![1 / 2, 1 / 2] ![1, 4] = 8 / 5 := by
  rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl,
    extWeightedPowerMean_of_neg_of_forall_ne_zero (EReal.coe_ne_bot _)
      (EReal.coe_neg'.mpr (by norm_num)) _ _ (fun i ↦ by fin_cases i <;> norm_num)]
  simp only [EReal.toReal_coe, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; norm_num

/-- Concrete `Fin 2` geometric mean witness (`p = 0`): `M_0([1/2, 1/2], [1, 4]) = 2`. -/
lemma extWeightedPowerMean_fin2_zero :
    extWeightedPowerMean 0 ![1 / 2, 1 / 2] ![1, 4] = 2 := by
  rw [extWeightedPowerMean_zero, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow,
    one_mul]
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Concrete `Fin 2` half-power mean witness (`p = 1/2`): `M_{1/2}([1/2, 1/2], [1, 4]) = 9 / 4`. -/
lemma extWeightedPowerMean_fin2_half :
    extWeightedPowerMean ((1 / 2 : ℝ) : EReal) ![1 / 2, 1 / 2] ![1, 4] = 9 / 4 := by
  rw [extWeightedPowerMean_of_pos (EReal.coe_pos.mpr (by norm_num)) (EReal.coe_ne_top _),
    EReal.toReal_coe, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow]
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Concrete `Fin 2` arithmetic mean witness (`p = 1`): `M_1([1/2, 1/2], [1, 4]) = 5 / 2`. -/
lemma extWeightedPowerMean_fin2_one :
    extWeightedPowerMean 1 ![1 / 2, 1 / 2] ![1, 4] = 5 / 2 := by
  rw [extWeightedPowerMean_one, Fin.sum_univ_two]; norm_num

/-- Concrete `Fin 2` quadratic mean witness (`p = 2`):
`M_2([1/2, 1/2], [1, 4]) = (17 / 2) ^ (1 / 2)`. -/
lemma extWeightedPowerMean_fin2_two :
    extWeightedPowerMean 2 ![1 / 2, 1 / 2] ![1, 4] = (17 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
    extWeightedPowerMean_of_pos (EReal.coe_pos.mpr (by norm_num)) (EReal.coe_ne_top _)]
  simp only [EReal.toReal_coe, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; norm_num

/-- Strict `Fin 2` power-mean ordering chain across `⊥ < -1 < 0 < 1/2 < 1 < 2 < ⊤` on
`w = ![1 / 2, 1 / 2]` and `y = ![1, 4]`. -/
theorem extWeightedPowerMean_fin2_chain :
    extWeightedPowerMean ⊥ ![1 / 2, 1 / 2] ![1, 4] <
      extWeightedPowerMean (-1) ![1 / 2, 1 / 2] ![1, 4] ∧
    extWeightedPowerMean (-1) ![1 / 2, 1 / 2] ![1, 4] <
      extWeightedPowerMean 0 ![1 / 2, 1 / 2] ![1, 4] ∧
    extWeightedPowerMean 0 ![1 / 2, 1 / 2] ![1, 4] <
      extWeightedPowerMean ((1 / 2 : ℝ) : EReal) ![1 / 2, 1 / 2] ![1, 4] ∧
    extWeightedPowerMean ((1 / 2 : ℝ) : EReal) ![1 / 2, 1 / 2] ![1, 4] <
      extWeightedPowerMean 1 ![1 / 2, 1 / 2] ![1, 4] ∧
    extWeightedPowerMean 1 ![1 / 2, 1 / 2] ![1, 4] <
      extWeightedPowerMean 2 ![1 / 2, 1 / 2] ![1, 4] ∧
    extWeightedPowerMean 2 ![1 / 2, 1 / 2] ![1, 4] <
      extWeightedPowerMean ⊤ ![1 / 2, 1 / 2] ![1, 4] := by
  have hbot : extWeightedPowerMean ⊥ ![1 / 2, 1 / 2] ![1, 4] = 1 := by
    rw [extWeightedPowerMean_bot]
    exact le_antisymm (Finset.inf'_le (![1, 4] : Fin 2 → ℝ) (Finset.mem_univ 0))
      (Finset.le_inf' Finset.univ_nonempty (![1, 4] : Fin 2 → ℝ) fun i _ ↦ by
        fin_cases i <;> norm_num)
  have htop : extWeightedPowerMean ⊤ ![1 / 2, 1 / 2] ![1, 4] = 4 := by
    rw [extWeightedPowerMean_top]
    exact le_antisymm
      (Finset.sup'_le Finset.univ_nonempty (![1, 4] : Fin 2 → ℝ) fun i _ ↦ by
        fin_cases i <;> norm_num)
      (Finset.le_sup' (![1, 4] : Fin 2 → ℝ) (Finset.mem_univ 1))
  rw [hbot, extWeightedPowerMean_fin2_neg_one, extWeightedPowerMean_fin2_zero,
    extWeightedPowerMean_fin2_half, extWeightedPowerMean_fin2_one,
    extWeightedPowerMean_fin2_two, htop]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    lt_rpow_half_of_sq_lt (by norm_num) (by norm_num) (by norm_num),
    rpow_half_lt_of_lt_sq (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete `Fin 2` rational variational attainment and reparametrization witness at `p = 1 / 2`:
`β = ![1 / 3, 2 / 3]` maps under `reparamMap (1 / 2) ![1 / 2, 1 / 2]` to
`α = ![3 / 2, 3 / 4] ∈ admissibleMultiplierSet (1 / 2) ![1 / 2, 1 / 2]`, attaining
`∑ i, α i * w i * y i = 9 / 4 = extWeightedPowerMean (1 / 2) ![1 / 2, 1 / 2] ![1, 4]`. -/
private theorem fin2_half_duality_witness :
    let p : EReal := ((1 / 2 : ℝ) : EReal)
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y : Fin 2 → ℝ := ![1, 4]
    let β : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let α : Fin 2 → ℝ := ![3 / 2, 3 / 4]
    β ∈ reparamDomain p w ∧ reparamMap p w β = α ∧ α ∈ admissibleMultiplierSet p w ∧
    ∑ i : Fin 2, α i * w i * y i = extWeightedPowerMean p w y := by
  intro p w y β α
  have hp_pos : 0 < p := EReal.coe_pos.mpr (by norm_num)
  have hq : conjugatePower p = -1 := by dsimp [p]; rw [conjugatePower_coe]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_reparamDomain_iff, hp_pos, true_and, Fin.sum_univ_two]
    exact Or.inr (Or.inr ⟨fun i ↦ by fin_cases i <;> norm_num [β], by norm_num [β]⟩)
  · ext i; simp only [reparamMap_apply, hp_pos.ne', ↓reduceIte, hq]
    fin_cases i <;> norm_num [β, α, w]
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num [α],
      fun _ i ↦ by fin_cases i <;> norm_num [α], ?_⟩
    rw [hq, extWeightedPowerMean_of_neg_of_forall_ne_zero (EReal.coe_ne_bot _)
      (EReal.coe_neg'.mpr (by norm_num)) w α (fun i ↦ by fin_cases i <;> norm_num [α])]
    simp only [EReal.toReal_coe, Fin.sum_univ_two]; norm_num [w, α]
  · rw [extWeightedPowerMean_fin2_half, Fin.sum_univ_two]; norm_num [α, w, y]

/-- Sharpness counterexample for `p = 2 > 1`: the supporting-hyperplane inequality
`extWeightedPowerMean p w y ≤ ∑ i, α i * w i * y i` fails on `Fin 2` at `p = 2`,
`w = ![1 / 2, 1 / 2]`, `y = ![1, 4]`, and `α = ![7 / 5, 1 / 5]`. -/
theorem exists_not_le_sum_mul_of_gt_one :
    ∃ (w y α : Fin 2 → ℝ), (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, 0 ≤ y i) ∧
      α ∈ admissibleMultiplierSet (2 : EReal) w ∧
      ∑ i : Fin 2, α i * w i * y i < extWeightedPowerMean (2 : EReal) w y := by
  refine ⟨![1 / 2, 1 / 2], ![1, 4], ![7 / 5, 1 / 5],
    fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun _ i ↦ by fin_cases i <;> norm_num, ?_⟩
    have hq : conjugatePower (2 : EReal) = 2 := by
      rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, conjugatePower_coe]; norm_num
    rw [hq, extWeightedPowerMean_of_pos (EReal.coe_pos.mpr (by norm_num)) (EReal.coe_ne_top _)]
    simp only [EReal.toReal_coe, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num
  · rw [extWeightedPowerMean_fin2_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (7 / 5 : ℝ) * (1 / 2) * 1 + 1 / 5 * (1 / 2) * 4 = 11 / 10 by norm_num]
    exact lt_rpow_half_of_sq_lt (by norm_num) (by norm_num) (by norm_num)

/-- Sharpness counterexample for `p = 2 > 1`: the variational infimum representation
`extWeightedPowerMean p w y = ⨅ α : admissibleMultiplierSet p w, ∑ i, α.1 i * w i * y i`
fails strictly on `Fin 2`. -/
theorem not_eq_iInf_sum_mul_of_gt_one :
    ∃ (w y : Fin 2 → ℝ), (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, 0 ≤ y i) ∧
      (⨅ α : admissibleMultiplierSet (2 : EReal) w, ∑ i : Fin 2, α.1 i * w i * y i) <
        extWeightedPowerMean (2 : EReal) w y := by
  obtain ⟨w, y, α, hw_pos, hw_sum, hy, hα, hlt⟩ := exists_not_le_sum_mul_of_gt_one
  exact ⟨w, y, hw_pos, hw_sum, hy, lt_of_le_of_lt
    (ciInf_le (bddBelow_range_sum_mul_admissibleMultiplierSet (2 : EReal)
      (fun i ↦ (hw_pos i).le) hy) ⟨α, hα⟩) hlt⟩

/-- Sharpness counterexample for `p = 2 > 1`: `y ↦ extWeightedPowerMean 2 ![1/2, 1/2] y` fails
to be concave on the nonnegative orthant `{y : Fin 2 → ℝ | ∀ i, 0 ≤ y i}`. -/
theorem not_concaveOn_extWeightedPowerMean_two :
    ¬ ConcaveOn ℝ {y : Fin 2 → ℝ | ∀ i, 0 ≤ y i}
      (extWeightedPowerMean (2 : EReal) ![1 / 2, 1 / 2]) := by
  intro hconc
  set w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set y₁ : Fin 2 → ℝ := ![1, 0]
  set y₂ : Fin 2 → ℝ := ![0, 1]
  have hy₁ : y₁ ∈ {y : Fin 2 → ℝ | ∀ i, 0 ≤ y i} := fun i ↦ by fin_cases i <;> norm_num [y₁]
  have hy₂ : y₂ ∈ {y : Fin 2 → ℝ | ∀ i, 0 ≤ y i} := fun i ↦ by fin_cases i <;> norm_num [y₂]
  have hineq := hconc.2 hy₁ hy₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = fun _ ↦ 1 / 2 := by
    ext i; fin_cases i <;> simp [y₁, y₂]
  have hmid_val : extWeightedPowerMean (2 : EReal) w ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) =
      1 / 2 :=
    hmid_eq ▸ extWeightedPowerMean_const (2 : EReal) (by simp [w]; norm_num) (by norm_num)
  have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  have hy₁_val : extWeightedPowerMean (2 : EReal) w y₁ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [h2, extWeightedPowerMean_of_pos (EReal.coe_pos.mpr (by norm_num)) (EReal.coe_ne_top _)]
    simp [w, y₁]
  have hy₂_val : extWeightedPowerMean (2 : EReal) w y₂ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [h2, extWeightedPowerMean_of_pos (EReal.coe_pos.mpr (by norm_num)) (EReal.coe_ne_top _)]
    simp [w, y₂]
  change (1 / 2 : ℝ) * extWeightedPowerMean (2 : EReal) w y₁ +
      (1 / 2 : ℝ) * extWeightedPowerMean (2 : EReal) w y₂ ≤
    extWeightedPowerMean (2 : EReal) w ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) at hineq
  rw [hy₁_val, hy₂_val, hmid_val] at hineq
  have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 2 := rpow_half_sq (by norm_num)
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2)]

/-- Sharpness counterexample for `p = 2 > 1`: coordinate `0` of `reparamMap 2 ![1/2, 1/2]` fails
to be convex on `reparamDomain 2 ![1/2, 1/2]`. -/
theorem not_convexOn_reparamMap_two :
    ¬ ConvexOn ℝ (reparamDomain (2 : EReal) ![1 / 2, 1 / 2])
      (fun β ↦ reparamMap (2 : EReal) ![1 / 2, 1 / 2] β 0) := by
  intro hconv
  set w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set β₁ : Fin 2 → ℝ := ![1 / 5, 4 / 5]
  set β₂ : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  have hp_pos : (0 : EReal) < 2 := by norm_num
  have hβ₁ : β₁ ∈ reparamDomain (2 : EReal) w := by
    simp only [mem_reparamDomain_iff, hp_pos, true_and, Fin.sum_univ_two]
    exact Or.inr (Or.inr ⟨fun i ↦ by fin_cases i <;> norm_num [β₁], by norm_num [β₁]⟩)
  have hβ₂ : β₂ ∈ reparamDomain (2 : EReal) w := by
    simp only [mem_reparamDomain_iff, hp_pos, true_and, Fin.sum_univ_two]
    exact Or.inr (Or.inr ⟨fun i ↦ by fin_cases i <;> norm_num [β₂], by norm_num [β₂]⟩)
  have hineq := hconv.2 hβ₁ hβ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hq : conjugatePower (2 : EReal) = 2 := by
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, conjugatePower_coe]; norm_num
  have hmid : reparamMap (2 : EReal) w ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) 0 = 1 := by
    simp [reparamMap_apply, hq, β₁, β₂, w]; norm_num
  have hv₁ : reparamMap (2 : EReal) w β₁ 0 = (2 / 5 : ℝ) ^ (1 / 2 : ℝ) := by
    simp [reparamMap_apply, hq, β₁, w]; norm_num
  have hv₂ : reparamMap (2 : EReal) w β₂ 0 = (8 / 5 : ℝ) ^ (1 / 2 : ℝ) := by
    simp [reparamMap_apply, hq, β₂, w]; norm_num
  change reparamMap (2 : EReal) w ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) 0 ≤
      (1 / 2 : ℝ) * reparamMap (2 : EReal) w β₁ 0 +
      (1 / 2 : ℝ) * reparamMap (2 : EReal) w β₂ 0 at hineq
  rw [hmid, hv₁, hv₂] at hineq
  have hprod : (2 / 5 : ℝ) ^ (1 / 2 : ℝ) * (8 / 5 : ℝ) ^ (1 / 2 : ℝ) = 4 / 5 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num),
      show (2 / 5 : ℝ) * (8 / 5) = (4 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hsq : ((1 / 2 : ℝ) * (2 / 5 : ℝ) ^ (1 / 2 : ℝ) +
      (1 / 2 : ℝ) * (8 / 5 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < 1 := by
    have h1 := rpow_half_sq (a := 2 / 5) (by norm_num)
    have h2 := rpow_half_sq (a := 8 / 5) (by norm_num)
    nlinarith
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) (1 / 2),
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) (1 / 2)]

end Fin2Witnesses

end PaperLib.Optimization
