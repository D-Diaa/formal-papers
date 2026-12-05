module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.PSeries

/-!
# Open-Interval Continued-Fraction Digit Cylinders, Limsup Growth, and `1 / 2` Dimension Bounds

Develops the combinatorial, metric, probabilistic, and fractal-geometric foundations for regular
continued-fraction partial quotients `cfDigit x n` on the open unit interval `(0, 1)`:

1. **Bounded non-decreasing positive integer tuples (`PaperLib.Nat.nondecPosTuples`)**: finite set
   of tuples `a : Fin n → ℕ` satisfying `1 ≤ a₀ ≤ ⋯ ≤ a_{n-1} ≤ ℓ`, together with the
   stars-and-bars cardinality identities
   `#D(ℓ, n) = (n + ℓ - 1).choose n = (n + ℓ - 1)! / (n! (ℓ - 1)!)` (`1 ≤ ℓ`) proved via the
   strict-monotone index-shift bijection `i ↦ a i + i.1 - 1` onto
   `Finset.powersetCard n (Finset.range (n + ℓ - 1))`.
2. **Open-unit-interval digit cylinders (`PaperLib.GenContFract.digitCylinder`)**: level sets
   `I_n(a_1, …, a_n) = {x ∈ (0, 1) | ∀ k ∈ [1, n], cfDigit x k = a k}`, exact comparisons with
   `openCylinder`, `cylinder`, and `closedCylinder`, sharp endpoint characterizations (`a n ≥ 2`
   gives `cylinder a n`; `a n = 1` gives `openCylinder a n`), closure, measurability, Lebesgue
   volume, metric diameter `1 / (q_n (q_n + q_{n-1}))`, pairwise disjointness, Binet Fibonacci
   denominator lower bounds, golden-ratio exponential diameter decay, and two-sided continuant
   product enclosures `(2^n ∏ a_k)^{-2} ≤ diam ≤ (∏ a_k)^{-2}`.
3. **Almost-everywhere logarithmic limsup law**: deduces from the Borel–Bernstein zero–one law that
   `limsup_{n → ∞} (log (cfDigit x n) / log n) = 1` for Lebesgue-almost every `x ∈ (0, 1)`.
4. **Good's and Ramharter's `1 / 2` Hausdorff dimension upper bounds**: proves
   `dimH divergingDigitSet ≤ 1 / 2` for `{x ∈ (0, 1) | cfDigit x n → ∞}` (Good 1941) and
   `dimH nondecDigitSet ≤ 1 / 2` for `Λ = {x ∈ (0, 1) | ∀ n ≥ 1, cfDigit x n ≤ cfDigit x (n + 1)}`
   (Ramharter 1985) via leading-ones Khintchine splitting and Euler-product multiplicity bounds.

## Main declarations

- **Combinatorics (`namespace PaperLib.Nat`)**: `PaperLib.Nat.nondecPosTuples`,
  `PaperLib.Nat.nondecPosTuples_def`, `PaperLib.Nat.mem_nondecPosTuples_iff`,
  `PaperLib.Nat.nondecPosTuples_zero_right`, `PaperLib.Nat.nondecPosTuples_zero_left_of_pos`,
  `PaperLib.Nat.nondecPosTuples_one_left`, `PaperLib.Nat.nondecPosTuples_mono_left`,
  `PaperLib.Nat.card_nondecPosTuples`, `PaperLib.Nat.card_nondecPosTuples_mul_factorial`,
  `PaperLib.Nat.card_nondecPosTuples_eq_div`, `PaperLib.Nat.card_nondecPosTuples_two_two`,
  `PaperLib.Nat.exists_mem_and_not_mem_nondecPosTuples`,
  `PaperLib.Nat.card_nondecPosTuples_factorial_zero_sharp`.
- **Digit cylinders & bounds (`namespace PaperLib.GenContFract`)**:
  `PaperLib.GenContFract.digitCylinder`, `PaperLib.GenContFract.digitCylinder_def`,
  `PaperLib.GenContFract.mem_digitCylinder_iff`, `PaperLib.GenContFract.digitCylinder_zero`,
  `PaperLib.GenContFract.digitCylinder_subset_Ioo`, `PaperLib.GenContFract.digitCylinder_congr`,
  `PaperLib.GenContFract.digitCylinder_mono_subset`,
  `PaperLib.GenContFract.openCylinder_subset_digitCylinder`,
  `PaperLib.GenContFract.digitCylinder_subset_cylinder`,
  `PaperLib.GenContFract.digitCylinder_subset_closedCylinder`,
  `PaperLib.GenContFract.digitCylinder_nonempty`,
  `PaperLib.GenContFract.digitCylinder_eq_cylinder_of_two_le`,
  `PaperLib.GenContFract.digitCylinder_eq_openCylinder_of_eq_one`,
  `PaperLib.GenContFract.closure_digitCylinder`, `PaperLib.GenContFract.interior_digitCylinder`,
  `PaperLib.GenContFract.measurableSet_digitCylinder`, `PaperLib.GenContFract.volume_digitCylinder`,
  `PaperLib.GenContFract.volume_digitCylinder_of_pos`,
  `PaperLib.GenContFract.toReal_volume_digitCylinder`, `PaperLib.GenContFract.ediam_digitCylinder`,
  `PaperLib.GenContFract.diam_digitCylinder`, `PaperLib.GenContFract.diam_digitCylinder_of_pos`,
  `PaperLib.GenContFract.disjoint_digitCylinder_of_exists_ne`,
  `PaperLib.GenContFract.binet_le_cfDenSeq`, `PaperLib.GenContFract.golden_pow_div_le_binet`,
  `PaperLib.GenContFract.golden_pow_div_le_cfDenSeq`,
  `PaperLib.GenContFract.diam_digitCylinder_le_one_div_sq`,
  `PaperLib.GenContFract.one_div_cfDenSeq_sq_le_twenty_mul_golden_rpow`,
  `PaperLib.GenContFract.diam_digitCylinder_le_twenty_mul_golden_rpow`,
  `PaperLib.GenContFract.prod_Icc_le_cfDenSeq`,
  `PaperLib.GenContFract.cfDenSeq_add_cfDenPrev_le_two_pow_mul_prod`,
  `PaperLib.GenContFract.cfDenSeq_add_pred_le_two_pow_mul_prod`,
  `PaperLib.GenContFract.two_pow_mul_prod_rpow_neg_two_le_diam_digitCylinder`,
  `PaperLib.GenContFract.diam_digitCylinder_le_prod_rpow_neg_two`.
- **Logarithmic limsup & `1 / 2` dimension bounds (`namespace PaperLib.GenContFract`)**:
  `PaperLib.GenContFract.ae_limsup_log_cfDigit_div_log_eq_one`,
  `PaperLib.GenContFract.divergingDigitSet`, `PaperLib.GenContFract.divergingDigitSet_def`,
  `PaperLib.GenContFract.mem_divergingDigitSet_iff`,
  `PaperLib.GenContFract.irrational_of_mem_divergingDigitSet`,
  `PaperLib.GenContFract.dimH_divergingDigitSet_le`, `PaperLib.GenContFract.nondecDigitSet`,
  `PaperLib.GenContFract.nondecDigitSet_def`, `PaperLib.GenContFract.mem_nondecDigitSet_iff`,
  `PaperLib.GenContFract.one_le_cfDigit_of_mem_nondecDigitSet`,
  `PaperLib.GenContFract.irrational_of_mem_nondecDigitSet`,
  `PaperLib.GenContFract.cfDigit_mono_of_mem_nondecDigitSet`,
  `PaperLib.GenContFract.dimH_nondecDigitSet_le`,
  `PaperLib.GenContFract.golden_conj_mem_nondecDigitSet`,
  `PaperLib.GenContFract.not_mem_nondecDigitSet_half`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Bounded Non-Decreasing Positive Integer Tuples -/

namespace PaperLib.Nat

/-- The finite set of length-`n` non-decreasing positive integer tuples bounded above by `ℓ`:
`{a : Fin n → ℕ | (∀ i, 1 ≤ a i ∧ a i ≤ ℓ) ∧ Monotone a}`. -/
def nondecPosTuples (ℓ n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 ℓ).filter fun a ↦ ∀ i j : Fin n, i ≤ j → a i ≤ a j

/-- Definitional unfolding of `PaperLib.Nat.nondecPosTuples`. -/
theorem nondecPosTuples_def (ℓ n : ℕ) :
    nondecPosTuples ℓ n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 ℓ).filter
        fun a ↦ ∀ i j : Fin n, i ≤ j → a i ≤ a j := by rfl

@[grind =]
theorem mem_nondecPosTuples_iff {ℓ n : ℕ} {a : Fin n → ℕ} :
    a ∈ nondecPosTuples ℓ n ↔ (∀ i, 1 ≤ a i ∧ a i ≤ ℓ) ∧ Monotone a := by
  simp only [nondecPosTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ h2 i j hij⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hij ↦ h2 hij⟩⟩

@[simp, grind =]
theorem nondecPosTuples_zero_right (ℓ : ℕ) : nondecPosTuples ℓ 0 = {Fin.elim0} := by
  ext a; simp only [mem_nondecPosTuples_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i,
    fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

/-- When `1 ≤ n`, no length-`n` positive tuple has entries bounded by `0`. -/
theorem nondecPosTuples_zero_left_of_pos {n : ℕ} (hn : 1 ≤ n) : nondecPosTuples 0 n = ∅ := by
  ext a; simp only [mem_nondecPosTuples_iff, Finset.notMem_empty, iff_false, not_and]
  intro h _; have := h ⟨0, hn⟩; omega

/-- When `ℓ = 1`, the unique bounded non-decreasing positive tuple is `fun _ ↦ 1`. -/
theorem nondecPosTuples_one_left (n : ℕ) : nondecPosTuples 1 n = {fun _ ↦ 1} := by
  ext a; simp only [mem_nondecPosTuples_iff, Finset.mem_singleton]
  refine ⟨fun ⟨h, _⟩ ↦ funext fun i ↦ by have := h i; omega,
    fun ha ↦ by subst ha; exact ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, monotone_const⟩⟩

/-- `PaperLib.Nat.nondecPosTuples` is monotone in the upper bound `ℓ`. -/
theorem nondecPosTuples_mono_left {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (n : ℕ) :
    nondecPosTuples ℓ₁ n ⊆ nondecPosTuples ℓ₂ n := fun _ ha ↦ by
  rw [mem_nondecPosTuples_iff] at ha ⊢
  exact ⟨fun i ↦ ⟨(ha.1 i).1, (ha.1 i).2.trans hℓ⟩, ha.2⟩

private lemma strictMono_shift_of_monotone {n : ℕ} {a : Fin n → ℕ}
    (hpos : ∀ i, 1 ≤ a i) (hmono : Monotone a) :
    StrictMono fun i : Fin n ↦ a i + i.1 - 1 := fun i j hij ↦ by
  have hle : a i ≤ a j := hmono hij.le
  have hi : 1 ≤ a i := hpos i
  have _hlt : i.1 < j.1 := Fin.lt_def.mp hij
  dsimp only; omega

private lemma strictMono_fin_eq_of_image_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hle : ∀ (f' g' : Fin n → ℕ), StrictMono f' → StrictMono g' →
      Finset.univ.image f' ⊆ Finset.univ.image g' →
      ∀ (k : ℕ) (hk : k < n), g' ⟨k, hk⟩ ≤ f' ⟨k, hk⟩ := by
    intro f' g' hf' hg' hsub k
    induction k with
    | zero =>
      intro hk
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
        (hsub (Finset.mem_image_of_mem f' (Finset.mem_univ ⟨0, hk⟩)))
      exact hj ▸ hg'.monotone (Fin.le_def.mpr (Nat.zero_le j.1))
    | succ m ih =>
      intro hk
      have hm : m < n := Nat.lt_of_succ_lt hk
      have hlt : g' ⟨m, hm⟩ < f' ⟨m + 1, hk⟩ :=
        (ih hm).trans_lt (hf' (Fin.lt_def.mpr (Nat.lt_succ_self m)))
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
        (hsub (Finset.mem_image_of_mem f' (Finset.mem_univ ⟨m + 1, hk⟩)))
      rw [← hj] at hlt ⊢
      have hmj : m < j.1 := by
        by_contra hnot
        exact not_le_of_gt hlt (hg'.monotone (Fin.le_def.mpr (Nat.le_of_not_lt hnot)))
      exact hg'.monotone (Fin.le_def.mpr hmj)
  ext ⟨k, hk⟩
  exact le_antisymm (hle g f hg hf him.symm.subset k hk) (hle f g hf hg him.subset k hk)

private lemma strictMono_fin_sub_le {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) :
    ∀ {i j : Fin n}, i ≤ j → j.1 - i.1 ≤ e j - e i := by
  have haux : ∀ (a d : ℕ) (hd : a + d < n), d ≤ e ⟨a + d, hd⟩ - e ⟨a, by omega⟩ := by
    intro a d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hd' : a + d < n := by omega
      have hstep := ih hd'
      have hlt : e ⟨a + d, hd'⟩ < e ⟨a + (d + 1), hd⟩ := he (Fin.lt_def.mpr (by dsimp; omega))
      have hge : e ⟨a, by omega⟩ ≤ e ⟨a + d, hd'⟩ := he.monotone (Fin.le_def.mpr (by dsimp; omega))
      omega
  intro ⟨a, ha⟩ ⟨b, hb⟩ hij
  have hab : a ≤ b := Fin.le_def.mp hij
  simpa [Nat.add_sub_of_le hab] using haux a (b - a) (by omega)

/-- **Stars-and-bars cardinality formula for bounded non-decreasing positive tuples**: for `1 ≤ ℓ`
and every `n : ℕ`, `(nondecPosTuples ℓ n).card = (n + ℓ - 1).choose n`. -/
theorem card_nondecPosTuples {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (nondecPosTuples ℓ n).card = (n + ℓ - 1).choose n := by
  have hm_eq : n + ℓ - 1 = n + (ℓ - 1) := by omega
  rw [hm_eq, ← Finset.card_range (n + (ℓ - 1)), ← Finset.card_powersetCard]
  refine Finset.card_bij (fun a _ ↦ Finset.univ.image fun i : Fin n ↦ a i + i.1 - 1) ?_ ?_ ?_
  · intro a ha
    rw [mem_nondecPosTuples_iff] at ha
    have hsm := strictMono_shift_of_monotone (fun i ↦ (ha.1 i).1) ha.2
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hi1 := (ha.1 i).1; have hi2 := (ha.1 i).2; have hilt := i.2
      rw [Finset.mem_range]; omega
    · rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [mem_nondecPosTuples_iff] at ha₁ ha₂
    have hfg := strictMono_fin_eq_of_image_eq
      (strictMono_shift_of_monotone (fun i ↦ (ha₁.1 i).1) ha₁.2)
      (strictMono_shift_of_monotone (fun i ↦ (ha₂.1 i).1) ha₂.2) heq
    ext i
    have hpt : a₁ i + i.1 - 1 = a₂ i + i.1 - 1 := congrFun hfg i
    have h1 := (ha₁.1 i).1; have h2 := (ha₂.1 i).1
    omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    let e := s.orderEmbOfFin hs.2
    have he : StrictMono e := e.strictMono
    let a : Fin n → ℕ := fun i ↦ e i + 1 - i.1
    have hge : ∀ i : Fin n, i.1 ≤ e i := fun ⟨k, hk⟩ ↦ by
      have h0 := strictMono_fin_sub_le he (i := ⟨0, by omega⟩) (j := ⟨k, hk⟩)
        (Fin.le_def.mpr (Nat.zero_le k))
      have hk_val : (⟨k, hk⟩ : Fin n).1 = k := rfl
      have h0_val : (⟨0, by omega⟩ : Fin n).1 = 0 := rfl
      omega
    refine ⟨a, ?_, ?_⟩
    · rw [mem_nondecPosTuples_iff]
      refine ⟨fun i ↦ ⟨by have := hge i; dsimp [a]; omega, ?_⟩, fun i j hij ↦ ?_⟩
      · let last : Fin n := ⟨n - 1, by have := i.2; omega⟩
        have hil : i ≤ last := Fin.le_def.mpr (by dsimp [last]; omega)
        have hstep := strictMono_fin_sub_le he hil
        have hmem : e last < n + (ℓ - 1) :=
          Finset.mem_range.mp (hs.1 (Finset.orderEmbOfFin_mem s hs.2 last))
        have hi_le : e i ≤ e last := he.monotone hil
        have hi_ge := hge i
        have hlast_val : last.1 = n - 1 := rfl
        dsimp [a]; omega
      · have hstep := strictMono_fin_sub_le he hij
        have hi_le : e i ≤ e j := he.monotone hij
        have hi_ge := hge i; have hj_ge := hge j
        dsimp [a]; omega
    · have hfun : (fun i : Fin n ↦ a i + i.1 - 1) = fun i : Fin n ↦ e i := by
        ext i; have := hge i; dsimp [a]; omega
      rw [hfun]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem s hs.2 i, fun hx ↦ by
        have hxr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin s hs.2]; exact hx
        exact hxr⟩

/-- Multiplication-form factorial identity for `PaperLib.Nat.nondecPosTuples`:
`(nondecPosTuples ℓ n).card * (n.factorial * (ℓ - 1).factorial) = (n + ℓ - 1).factorial`
for `1 ≤ ℓ`. -/
theorem card_nondecPosTuples_mul_factorial {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (nondecPosTuples ℓ n).card * (n.factorial * (ℓ - 1).factorial) = (n + ℓ - 1).factorial := by
  rw [card_nondecPosTuples hℓ n, ← mul_assoc]
  have hle : n ≤ n + ℓ - 1 := by omega
  have hsub : n + ℓ - 1 - n = ℓ - 1 := by omega
  simpa only [hsub] using Nat.choose_mul_factorial_mul_factorial hle

/-- Division-form factorial identity for `PaperLib.Nat.nondecPosTuples`:
`(nondecPosTuples ℓ n).card = (n + ℓ - 1).factorial / (n.factorial * (ℓ - 1).factorial)`
for `1 ≤ ℓ`. -/
theorem card_nondecPosTuples_eq_div {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (nondecPosTuples ℓ n).card = (n + ℓ - 1).factorial / (n.factorial * (ℓ - 1).factorial) := by
  rw [← card_nondecPosTuples_mul_factorial hℓ n,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (ℓ - 1)))]

/-- Concrete cardinality witness: `#D(2, 2) = 3` (`(1, 1)`, `(1, 2)`, `(2, 2)`). -/
theorem card_nondecPosTuples_two_two : (nondecPosTuples 2 2).card = 3 := by
  rw [card_nondecPosTuples (by omega) 2]; decide

/-- Concrete positive and negative membership witnesses for `PaperLib.Nat.nondecPosTuples 2 2`. -/
theorem exists_mem_and_not_mem_nondecPosTuples :
    (fun i : Fin 2 ↦ i.1 + 1) ∈ nondecPosTuples 2 2 ∧
      (fun i : Fin 2 ↦ 2 - i.1) ∉ nondecPosTuples 2 2 ∧
      (fun _ : Fin 2 ↦ 0) ∉ nondecPosTuples 2 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_nondecPosTuples_iff]
    exact ⟨fun i ↦ ⟨by omega, by have := i.2; omega⟩, fun i j hij ↦ by
      have : i.1 ≤ j.1 := Fin.le_def.mp hij; dsimp only; omega⟩
  · rw [mem_nondecPosTuples_iff]; rintro ⟨_, hmono⟩
    have hle := hmono (by decide : (0 : Fin 2) ≤ 1)
    norm_num at hle
  · rw [mem_nondecPosTuples_iff]; rintro ⟨h, _⟩; have := (h 0).1; omega

/-- Sharpness of `1 ≤ ℓ` in `PaperLib.Nat.card_nondecPosTuples_mul_factorial`: at `ℓ = 0, n = 1`,
`(nondecPosTuples 0 1).card * (1! * (0 - 1)!) = 0 ≠ 1 = (1 + 0 - 1)!`. -/
theorem card_nondecPosTuples_factorial_zero_sharp :
    (nondecPosTuples 0 1).card * (Nat.factorial 1 * Nat.factorial (0 - 1)) ≠
      Nat.factorial (1 + 0 - 1) := by
  rw [nondecPosTuples_zero_left_of_pos le_rfl]; decide

end PaperLib.Nat

/-! ### 2. Open-Unit-Interval Digit Cylinders and Metric Bounds -/

namespace PaperLib.GenContFract

open _root_.GenContFract

section DigitCylinderDefs

/-- The order-`n` open-unit-interval continued-fraction digit cylinder
`I_n(a_1, …, a_n) = {x ∈ (0, 1) | ∀ k ∈ [1, n], cfDigit x k = a k}`. -/
noncomputable def digitCylinder (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k}

/-- Definitional unfolding of `PaperLib.GenContFract.digitCylinder`. -/
theorem digitCylinder_def (a : ℕ → ℕ) (n : ℕ) :
    digitCylinder a n = {x ∈ Ioo (0 : ℝ) 1 | ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k} := by rfl

@[grind =]
theorem mem_digitCylinder_iff {a : ℕ → ℕ} {n : ℕ} {x : ℝ} :
    x ∈ digitCylinder a n ↔ x ∈ Ioo (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k := Iff.rfl

@[simp, grind =]
theorem digitCylinder_zero (a : ℕ → ℕ) : digitCylinder a 0 = Ioo (0 : ℝ) 1 := by
  ext x; simp only [mem_digitCylinder_iff, and_iff_left_iff_imp]; omega

/-- Every digit cylinder is contained in `(0, 1)`. -/
theorem digitCylinder_subset_Ioo (a : ℕ → ℕ) (n : ℕ) :
    digitCylinder a n ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- `digitCylinder a n` depends only on `a 1, …, a n`. -/
theorem digitCylinder_congr {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ n → a k = b k) : digitCylinder a n = digitCylinder b n := by
  ext x; simp only [mem_digitCylinder_iff]
  exact ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, fun k h1 h2 ↦ (hd k h1 h2).trans (h k h1 h2)⟩,
    fun ⟨hx, hd⟩ ↦ ⟨hx, fun k h1 h2 ↦ (hd k h1 h2).trans (h k h1 h2).symm⟩⟩

/-- Unconditional nesting of digit cylinders `digitCylinder a n ⊆ digitCylinder a m` for `m ≤ n`. -/
theorem digitCylinder_mono_subset {a : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    digitCylinder a n ⊆ digitCylinder a m := fun _ ⟨hx, hd⟩ ↦
  ⟨hx, fun k hk1 hkm ↦ hd k hk1 (hkm.trans hmn)⟩

/-- Global Borel measurability of `digitCylinder a n` for every word `a` and order `n`. -/
theorem measurableSet_digitCylinder (a : ℕ → ℕ) (n : ℕ) : MeasurableSet (digitCylinder a n) := by
  have heq : digitCylinder a n =
      Ioo (0 : ℝ) 1 ∩ ⋂ k ∈ Finset.Icc 1 n, (fun x : ℝ ↦ cfDigit x k) ⁻¹' {a k} := by
    ext x; simp only [mem_digitCylinder_iff, mem_inter_iff, mem_iInter, Finset.mem_Icc,
      mem_preimage, mem_singleton_iff, and_imp]
  rw [heq]
  exact measurableSet_Ioo.inter (Finset.measurableSet_biInter _ fun k _ ↦
    measurable_cfDigit k (measurableSet_singleton (a k)))

/-- Unconditional pairwise disjointness of `digitCylinder` when two words differ on `[1, n]`. -/
theorem disjoint_digitCylinder_of_exists_ne {a b : ℕ → ℕ} {n : ℕ}
    (hne : ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k ≠ b k) :
    Disjoint (digitCylinder a n) (digitCylinder b n) := by
  obtain ⟨k, hk1, hkn, hab⟩ := hne
  exact disjoint_left.mpr fun _ hxa hxb ↦ hab ((hxa.2 k hk1 hkn).symm.trans (hxb.2 k hk1 hkn))

end DigitCylinderDefs

section DigitCylinderEnclosures

variable {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k)
include ha

/-- Every open fundamental cylinder `openCylinder a n` lies inside `digitCylinder a n`. -/
theorem openCylinder_subset_digitCylinder : openCylinder a n ⊆ digitCylinder a n := fun _ hx ↦
  ⟨openCylinder_subset_Ioo_zero_one ha hx, (cfDigit_eq_of_mem_openCylinder ha hx).2⟩

/-- Every digit cylinder `digitCylinder a n` lies inside the half-open fundamental cylinder
`cylinder a n`. -/
theorem digitCylinder_subset_cylinder : digitCylinder a n ⊆ cylinder a n := fun _ ⟨hx, hd⟩ ↦
  mem_cylinder_of_cfDigit_eq (Ioo_subset_Ico_self hx) ha hd

/-- Every digit cylinder `digitCylinder a n` lies inside `closedCylinder a n`. -/
theorem digitCylinder_subset_closedCylinder : digitCylinder a n ⊆ closedCylinder a n :=
  (digitCylinder_subset_cylinder ha).trans (cylinder_subset_closedCylinder a n)

/-- Every digit cylinder with positive digits is nonempty. -/
theorem digitCylinder_nonempty : (digitCylinder a n).Nonempty :=
  (openCylinder_nonempty ha).mono (openCylinder_subset_digitCylinder ha)

/-- Closure of `digitCylinder a n` equals `closedCylinder a n`
(`Set.Icc (cylinderLeft a n) (cylinderRight a n)`, with endpoints `p_n / q_n` and
`(p_n + p_{n-1}) / (q_n + q_{n-1})`). -/
theorem closure_digitCylinder : closure (digitCylinder a n) = closedCylinder a n :=
  Subset.antisymm
    ((closure_mono (digitCylinder_subset_closedCylinder ha)).trans
      (isClosed_closedCylinder a n).closure_eq.subset)
    (closure_openCylinder ha ▸ closure_mono (openCylinder_subset_digitCylinder ha))

/-- Interior of `digitCylinder a n` equals `openCylinder a n`. -/
theorem interior_digitCylinder : interior (digitCylinder a n) = openCylinder a n :=
  Subset.antisymm
    (interior_closedCylinder a n ▸ interior_mono (digitCylinder_subset_closedCylinder ha))
    ((isOpen_openCylinder a n).interior_eq ▸ interior_mono (openCylinder_subset_digitCylinder ha))

/-- Exact Lebesgue volume of `digitCylinder a n`: `1 / (q_n * (q_n + q_{n-1}))`. -/
theorem volume_digitCylinder :
    volume (digitCylinder a n) =
      ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) :=
  le_antisymm
    ((measure_mono (digitCylinder_subset_closedCylinder ha)).trans_eq (volume_closedCylinder ha))
    ((volume_openCylinder ha).symm.trans_le (measure_mono (openCylinder_subset_digitCylinder ha)))

/-- Exact Lebesgue volume of `digitCylinder a n` for `1 ≤ n` in terms of `q_{n-1}`. -/
theorem volume_digitCylinder_of_pos (hn : 1 ≤ n) :
    volume (digitCylinder a n) = ENNReal.ofReal
      (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ)))) := by
  rw [volume_digitCylinder ha, cfDenPrev_eq_sub_one a hn]

/-- Real-valued Lebesgue volume of `digitCylinder a n`. -/
theorem toReal_volume_digitCylinder :
    (volume (digitCylinder a n)).toReal =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [volume_digitCylinder ha, ENNReal.toReal_ofReal (by positivity)]

/-- Extended metric diameter of `digitCylinder a n`: `1 / (q_n * (q_n + q_{n-1}))`. -/
theorem ediam_digitCylinder :
    Metric.ediam (digitCylinder a n) =
      ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [← Metric.ediam_closure, closure_digitCylinder ha, ediam_closedCylinder ha]

/-- Extended metric diameter of `digitCylinder a n` for `1 ≤ n` in terms of `q_{n-1}`. -/
theorem ediam_digitCylinder_of_pos (hn : 1 ≤ n) :
    Metric.ediam (digitCylinder a n) = ENNReal.ofReal
      (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ)))) := by
  rw [ediam_digitCylinder ha, cfDenPrev_eq_sub_one a hn]

/-- Metric diameter of `digitCylinder a n`: `1 / (q_n * (q_n + q_{n-1}))`. -/
theorem diam_digitCylinder :
    Metric.diam (digitCylinder a n) =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [← Metric.diam_closure, closure_digitCylinder ha, diam_closedCylinder ha]

/-- Metric diameter of `digitCylinder a n` for `1 ≤ n` in terms of `q_{n-1}`. -/
theorem diam_digitCylinder_of_pos (hn : 1 ≤ n) :
    Metric.diam (digitCylinder a n) =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ))) := by
  rw [diam_digitCylinder ha, cfDenPrev_eq_sub_one a hn]

end DigitCylinderEnclosures

section DigitCylinderEndpointIdentities

/-- When `1 ≤ n` and `2 ≤ a n`, `digitCylinder a n` coincides with `cylinder a n`. -/
theorem digitCylinder_eq_cylinder_of_two_le {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) (h2 : 2 ≤ a n) :
    digitCylinder a n = cylinder a n := by
  refine Subset.antisymm (digitCylinder_subset_cylinder ha) fun x hx ↦ ?_
  obtain ⟨hx01, hd⟩ := (mem_cylinder_iff_of_two_le hn ha h2).mp hx
  refine ⟨⟨lt_of_le_of_ne hx01.1 fun h0 ↦ ?_, hx01.2⟩, hd⟩
  have hd1 := hd 1 le_rfl hn; rw [← h0, cfDigit_witness.1] at hd1
  have ha1 := ha 1 le_rfl hn; omega

/-- When `1 ≤ n` and `a n = 1`, the convergent endpoint `p_n / q_n` is excluded (either `p_1 / q_1 =
1 ∉ (0, 1)` at `n = 1` or trailing-one collapse `[0; a_1, …, a_{n-1}, 1] = [0; a_1, …, a_{n-1} + 1]`
changes the `(n - 1)`-st digit for `n ≥ 2`), so `digitCylinder a n = openCylinder a n`. -/
theorem digitCylinder_eq_openCylinder_of_eq_one {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) (h1 : a n = 1) :
    digitCylinder a n = openCylinder a n := by
  refine Subset.antisymm (fun x hx ↦ ?_) (openCylinder_subset_digitCylinder ha)
  have hcyl : x ∈ cylinder a n := digitCylinder_subset_cylinder ha hx
  have hne : x ≠ (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n := by
    intro heq
    rcases eq_or_lt_of_le hn with rfl | h2n
    · rw [cfNumSeqInt_one, cfDenSeq_one, h1] at heq; norm_num at heq; exact hx.1.2.ne heq
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      let b : ℕ → ℕ := Function.update a (k + 1) (a (k + 1) + 1)
      have hb : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ b j := fun j hj1 _ ↦ by
        dsimp [b]
        by_cases hj : j = k + 1
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact ha j hj1 (by omega)
      have hb2 : 2 ≤ b (k + 1) := by
        have := ha (k + 1) (by omega) (by omega); dsimp [b]; simp; omega
      have hnum : cfNumSeqInt 0 a (k + 2) = cfNumSeqInt 0 b (k + 1) := by
        have hbk : cfNumSeqInt 0 b k = cfNumSeqInt 0 a k :=
          cfNumSeqInt_zero_congr fun j _ hjk ↦ Function.update_of_ne (by omega) _ _
        have hbp : cfNumZeroPrev b k = cfNumZeroPrev a k :=
          cfNumZeroPrev_congr fun j _ hjk ↦ Function.update_of_ne (by omega) _ _
        rw [cfNumSeqInt_add_two, h1, cfNumSeqInt_zero_succ_eq_mul_add_prev b k,
          cfNumSeqInt_zero_succ_eq_mul_add_prev a k, hbk, hbp]
        dsimp [b]; simp only [Function.update_self]; push_cast; ring
      have hden : cfDenSeq a (k + 2) = cfDenSeq b (k + 1) := by
        have hbk : cfDenSeq b k = cfDenSeq a k :=
          cfDenSeq_congr fun j _ hjk ↦ Function.update_of_ne (by omega) _ _
        have hbp : cfDenPrev b k = cfDenPrev a k :=
          cfDenPrev_congr fun j _ hjk ↦ Function.update_of_ne (by omega) _ _
        rw [cfDenSeq_add_two, h1, cfDenSeq_succ_eq_mul_add_prev b k,
          cfDenSeq_succ_eq_mul_add_prev a k, hbk, hbp]
        dsimp [b]; simp only [Function.update_self]; ring
      have hx_param : x = cylinderParamEval b (k + 1) 0 := by
        rw [cylinderParamEval_at_zero, ← hnum, ← hden, heq]
      have hdig_b := (cfDigit_eq_of_cylinderParamEval hb le_rfl zero_lt_one (Or.inr (Or.inr hb2))).2
        (k + 1) (by omega) le_rfl
      rw [← hx_param, hx.2 (k + 1) (by omega) (by omega)] at hdig_b
      dsimp [b] at hdig_b; simp only [Function.update_self] at hdig_b; omega
  rw [cylinder_def] at hcyl; rw [openCylinder_def]
  rcases Nat.even_or_odd n with he | ho
  · simp only [he, ↓reduceIte] at hcyl
    exact ⟨lt_of_le_of_ne hcyl.1 (by rwa [cylinderLeft_of_even a he, ne_comm]), hcyl.2⟩
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hcyl
    exact ⟨hcyl.1, lt_of_le_of_ne hcyl.2 (by rwa [cylinderRight_of_odd a ho])⟩

end DigitCylinderEndpointIdentities

section BinetAndProductBounds

private lemma golden_sq_eq :
    ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 ∧ ((1 - √5) / 2) ^ 2 = (1 - √5) / 2 + 1 := by
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  exact ⟨by linear_combination h5 / 4, by linear_combination h5 / 4⟩

private lemma sqrt_five_bounds : (2 : ℝ) < √5 ∧ √5 < 3 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- **Binet Fibonacci lower bound for `cfDenSeq`**: for positive partial quotients `1 ≤ a k`
(`1 ≤ k ≤ n`), `(((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5 ≤ cfDenSeq a n`. -/
theorem binet_le_cfDenSeq {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5 ≤ (cfDenSeq a n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : (((1 + √5) / 2) ^ 1 - ((1 - √5) / 2) ^ 1) / √5 = 1 := by field_simp [hs5.ne']; ring
      rw [h1, cfDenSeq_one]; exact_mod_cast ha 1 le_rfl le_rfl
    · obtain ⟨hφ2, hψ2⟩ := golden_sq_eq
      have hpφ : ((1 + √5) / 2) ^ (k + 2) = ((1 + √5) / 2) ^ (k + 1) + ((1 + √5) / 2) ^ k := by
        calc ((1 + √5) / 2) ^ (k + 2) = ((1 + √5) / 2) ^ k * ((1 + √5) / 2) ^ 2 := by ring
          _ = ((1 + √5) / 2) ^ (k + 1) + ((1 + √5) / 2) ^ k := by rw [hφ2]; ring
      have hpψ : ((1 - √5) / 2) ^ (k + 2) = ((1 - √5) / 2) ^ (k + 1) + ((1 - √5) / 2) ^ k := by
        calc ((1 - √5) / 2) ^ (k + 2) = ((1 - √5) / 2) ^ k * ((1 - √5) / 2) ^ 2 := by ring
          _ = ((1 - √5) / 2) ^ (k + 1) + ((1 - √5) / 2) ^ k := by rw [hψ2]; ring
      have ih1 := ih (k + 1) (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have ih0 := ih k (by omega) fun j h1 h2 ↦ ha j h1 (by omega)
      have hak : (1 : ℝ) ≤ a (k + 2) := by exact_mod_cast ha (k + 2) (by omega) le_rfl
      have _hqpos : (0 : ℝ) ≤ cfDenSeq a (k + 1) := Nat.cast_nonneg _
      rw [hpφ, hpψ, show (((1 + √5) / 2) ^ (k + 1) + ((1 + √5) / 2) ^ k -
          (((1 - √5) / 2) ^ (k + 1) + ((1 - √5) / 2) ^ k)) / √5 =
          (((1 + √5) / 2) ^ (k + 1) - ((1 - √5) / 2) ^ (k + 1)) / √5 +
          (((1 + √5) / 2) ^ k - ((1 - √5) / 2) ^ k) / √5 by ring, cfDenSeq_add_two]
      push_cast; nlinarith

/-- For `1 ≤ n`, `((1 + √5) / 2) ^ n / (2 * √5) ≤ (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5`.
-/
theorem golden_pow_div_le_binet {n : ℕ} (hn : 1 ≤ n) :
    ((1 + √5) / 2) ^ n / (2 * √5) ≤ (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5 := by
  obtain ⟨h25, h53⟩ := sqrt_five_bounds
  have hs5 : (0 : ℝ) < √5 := by linarith
  rw [div_le_div_iff₀ (by positivity) hs5]
  suffices h : 2 * ((1 - √5) / 2) ^ n ≤ ((1 + √5) / 2) ^ n by nlinarith
  rcases eq_or_lt_of_le hn with rfl | h2n
  · simp only [pow_one]; linarith
  · have hψ_abs : |(1 - √5) / 2| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
    have hψ_le : ((1 - √5) / 2) ^ n ≤ ((1 - √5) / 2) ^ 2 :=
      (le_abs_self _).trans ((abs_pow _ n).trans_le
        ((pow_le_pow_of_le_one (abs_nonneg _) hψ_abs h2n).trans_eq (sq_abs _)))
    have hφ_ge : ((1 + √5) / 2) ^ 2 ≤ ((1 + √5) / 2) ^ n := pow_le_pow_right₀ (by linarith) h2n
    obtain ⟨hφ2, _hψ2⟩ := golden_sq_eq; linarith

/-- Uniform golden-ratio exponential lower bound `((1 + √5) / 2) ^ n / (2 * √5) ≤ cfDenSeq a n`
for all `n : ℕ` (including `n = 0`, where `1 / (2 * √5) ≤ 1 = q_0`). -/
theorem golden_pow_div_le_cfDenSeq {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    ((1 + √5) / 2) ^ n / (2 * √5) ≤ (cfDenSeq a n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain ⟨h25, _⟩ := sqrt_five_bounds
    simp only [pow_zero, cfDenSeq_zero, Nat.cast_one]
    rw [div_le_one (by positivity)]; linarith
  · exact (golden_pow_div_le_binet (Nat.pos_of_ne_zero hn0)).trans (binet_le_cfDenSeq ha)

/-- Upper comparison bound `Metric.diam (digitCylinder a n) ≤ 1 / (cfDenSeq a n : ℝ) ^ 2`. -/
theorem diam_digitCylinder_le_one_div_sq {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    Metric.diam (digitCylinder a n) ≤ 1 / (cfDenSeq a n : ℝ) ^ 2 := by
  rw [diam_digitCylinder ha, ← diam_cylinder ha]; exact diam_cylinder_le_one_div_sq ha

/-- Golden-ratio upper bound on `1 / (cfDenSeq a n : ℝ) ^ 2`:
`1 / q_n ^ 2 ≤ 20 * ((1 + √5) / 2) ^ (-(2 * n))`. -/
theorem one_div_cfDenSeq_sq_le_twenty_mul_golden_rpow {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    1 / (cfDenSeq a n : ℝ) ^ 2 ≤ 20 * ((1 + √5) / 2) ^ (-(2 * (n : ℝ))) := by
  obtain ⟨h25, _⟩ := sqrt_five_bounds
  have hφ : (0 : ℝ) < (1 + √5) / 2 := by linarith
  have hlo_pos : 0 < ((1 + √5) / 2) ^ n / (2 * √5) := by positivity
  have hsq : (((1 + √5) / 2) ^ n / (2 * √5)) ^ 2 ≤ (cfDenSeq a n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlo_pos.le (golden_pow_div_le_cfDenSeq ha) 2
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq_eq : (((1 + √5) / 2) ^ n / (2 * √5)) ^ 2 = (((1 + √5) / 2) ^ (2 * n)) / 20 := by
    rw [div_pow, mul_pow, h5, ← pow_mul, mul_comm n 2]; norm_num
  rw [hsq_eq] at hsq
  have hdiv := one_div_le_one_div_of_le (by positivity) hsq
  have hrhs : 1 / ((((1 + √5) / 2) ^ (2 * n)) / 20) =
      20 * ((1 + √5) / 2) ^ (-(2 * (n : ℝ))) := by
    rw [Real.rpow_neg hφ.le, show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    field_simp [(pow_pos hφ (2 * n)).ne']
  rwa [hrhs] at hdiv

/-- Uniform golden-ratio exponential upper bound on `Metric.diam (digitCylinder a n)`. -/
theorem diam_digitCylinder_le_twenty_mul_golden_rpow {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    Metric.diam (digitCylinder a n) ≤ 20 * ((1 + √5) / 2) ^ (-(2 * (n : ℝ))) :=
  (diam_digitCylinder_le_one_div_sq ha).trans (one_div_cfDenSeq_sq_le_twenty_mul_golden_rpow ha)

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, f k = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]

/-- Product lower bound `∏ k ∈ Finset.Icc 1 n, a k ≤ cfDenSeq a n` for `1`-indexed continuants. -/
theorem prod_Icc_le_cfDenSeq (a : ℕ → ℕ) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, a k ≤ cfDenSeq a n := by
  rw [prod_Icc_one_eq_prod_range, cfDenSeq_def]; exact prod_le_cfDen fun _ _ ↦ Nat.zero_le _

/-- Inductive product upper bound `cfDenSeq a n + cfDenPrev a n ≤ 2 ^ n * ∏ k ∈ Finset.Icc 1 n, a k`
for positive partial quotients `1 ≤ a k` (`1 ≤ k ≤ n`). -/
theorem cfDenSeq_add_cfDenPrev_le_two_pow_mul_prod {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    cfDenSeq a n + cfDenPrev a n ≤ 2 ^ n * ∏ k ∈ Finset.Icc 1 n, a k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have ihm := ih fun k hk1 _ ↦ ha k hk1 (by omega)
    have ham : 1 ≤ a (m + 1) := ha (m + 1) (by omega) le_rfl
    rw [cfDenSeq_succ_eq_mul_add_prev, cfDenPrev_succ, Finset.prod_Icc_succ_top (by omega),
      pow_succ]
    calc a (m + 1) * cfDenSeq a m + cfDenPrev a m + cfDenSeq a m
        = (a (m + 1) + 1) * cfDenSeq a m + cfDenPrev a m := by ring
      _ ≤ 2 * a (m + 1) * cfDenSeq a m + 2 * a (m + 1) * cfDenPrev a m :=
          add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
      _ = 2 * a (m + 1) * (cfDenSeq a m + cfDenPrev a m) := by ring
      _ ≤ 2 * a (m + 1) * (2 ^ m * ∏ k ∈ Finset.Icc 1 m, a k) := Nat.mul_le_mul_left _ ihm
      _ = 2 ^ m * 2 * ((∏ k ∈ Finset.Icc 1 m, a k) * a (m + 1)) := by ring

/-- `1 ≤ n` form of `cfDenSeq_add_cfDenPrev_le_two_pow_mul_prod`:
`cfDenSeq a n + cfDenSeq a (n - 1) ≤ 2 ^ n * ∏ k ∈ Finset.Icc 1 n, a k`. -/
theorem cfDenSeq_add_pred_le_two_pow_mul_prod {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    cfDenSeq a n + cfDenSeq a (n - 1) ≤ 2 ^ n * ∏ k ∈ Finset.Icc 1 n, a k := by
  rw [← cfDenPrev_eq_sub_one a hn]; exact cfDenSeq_add_cfDenPrev_le_two_pow_mul_prod ha

private lemma rpow_neg_two_eq_one_div_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-2 : ℝ) = 1 / x ^ 2 := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast, one_div]

/-- **Product lower bound on digit-cylinder diameter**:
`((2 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (a k : ℝ)) ^ (-2 : ℝ) ≤ Metric.diam (digitCylinder a n)`. -/
theorem two_pow_mul_prod_rpow_neg_two_le_diam_digitCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    ((2 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (a k : ℝ)) ^ (-2 : ℝ) ≤
      Metric.diam (digitCylinder a n) := by
  have hsum_le : (cfDenSeq a n : ℝ) + cfDenPrev a n ≤
      (2 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (a k : ℝ) := by
    exact_mod_cast cfDenSeq_add_cfDenPrev_le_two_pow_mul_prod ha
  let P : ℝ := (2 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (a k : ℝ)
  have hprod_pos : (0 : ℝ) < ∏ k ∈ Finset.Icc 1 n, (a k : ℝ) :=
    Finset.prod_pos fun k hk ↦ Nat.cast_pos.mpr
      (ha k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  have hP_pos : 0 < P := mul_pos (pow_pos (by norm_num) n) hprod_pos
  have hq_pos : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp_nn : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hq_le : (cfDenSeq a n : ℝ) ≤ P := (le_add_of_nonneg_right hqp_nn).trans hsum_le
  rw [rpow_neg_two_eq_one_div_sq hP_pos, diam_digitCylinder ha]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hq_le])

/-- **Product upper bound on digit-cylinder diameter**:
`Metric.diam (digitCylinder a n) ≤ (∏ k ∈ Finset.Icc 1 n, (a k : ℝ)) ^ (-2 : ℝ)`. -/
theorem diam_digitCylinder_le_prod_rpow_neg_two {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    Metric.diam (digitCylinder a n) ≤ (∏ k ∈ Finset.Icc 1 n, (a k : ℝ)) ^ (-2 : ℝ) := by
  have hQ_le : (∏ k ∈ Finset.Icc 1 n, (a k : ℝ)) ≤ cfDenSeq a n := by
    exact_mod_cast prod_Icc_le_cfDenSeq a n
  let Q : ℝ := ∏ k ∈ Finset.Icc 1 n, (a k : ℝ)
  have hQ_pos : 0 < Q := Finset.prod_pos fun k hk ↦ Nat.cast_pos.mpr
    (ha k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  rw [rpow_neg_two_eq_one_div_sq hQ_pos]
  exact (diam_digitCylinder_le_one_div_sq ha).trans
    (one_div_le_one_div_of_le (pow_pos hQ_pos 2) (pow_le_pow_left₀ hQ_pos.le hQ_le 2))

end BinetAndProductBounds

/-! ### 3. Almost-Everywhere Logarithmic Limsup Law -/

section LogLimsupLaw

/-- **Almost-everywhere logarithmic limsup law for continued-fraction partial quotients**:
for Lebesgue-almost every `x ∈ (0, 1)`,
`limsup_{n → ∞} (log (cfDigit x n) / log n) = 1` in `EReal`. -/
theorem ae_limsup_log_cfDigit_div_log_eq_one :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Filter.limsup (fun n : ℕ ↦ ((Real.log (cfDigit x n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
        atTop = 1 := by
  have hae_lo : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∃ᶠ n in atTop, n ≤ cfDigit x n :=
    borelBernstein_harmonic_witness.2.2
  have hae_hi : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ m : ℕ,
      Irrational x ∧ ∀ᶠ n in atTop,
        (cfDigit x n : ℝ) < (n : ℝ) ^ (1 + 1 / ((m : ℝ) + 1)) := by
    rw [eventually_countable_forall]; intro m
    have hp : 1 < 1 + 1 / ((m : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    exact ae_eventually_cfDigit_lt_of_summable
      (fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
      (Real.summable_one_div_nat_rpow.mpr hp)
  have hae_Ioo := (ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ico_self (hae_lo.and hae_hi))
  refine hae_Ioo.mono fun x ⟨hx, hfreq, hall⟩ ↦ ?_
  set u : ℕ → EReal := fun n ↦ ((Real.log (cfDigit x n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)
  refine le_antisymm ?_ ?_
  · have hbound : ∀ m : ℕ, Filter.limsup u atTop ≤ ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
      intro m
      obtain ⟨hirr, hev⟩ := hall m
      have hdig1 := (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr
      rw [Filter.limsup_eq]
      refine sInf_le ?_
      filter_upwards [hev, eventually_ge_atTop 2] with n hlt hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hc_pos : (0 : ℝ) < cfDigit x n := Nat.cast_pos.mpr (hdig1 n (by omega))
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_le : Real.log (cfDigit x n : ℝ) ≤
          (1 + 1 / ((m : ℝ) + 1)) * Real.log (n : ℝ) := by
        rw [← Real.log_rpow hn_pos]; exact Real.log_le_log hc_pos hlt.le
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hlog_pos).mpr hlog_le)
    induction hL : Filter.limsup u atTop using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      change ((r : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      by_contra hgt; push Not at hgt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have hrm : r ≤ 1 + 1 / ((m : ℝ) + 1) := EReal.coe_le_coe_iff.mp (hL ▸ hbound m)
      linarith
    | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp (hL ▸ hbound 0)))
  · have hfreq1 : ∃ᶠ n in atTop, (1 : EReal) ≤ u n := by
      refine (hfreq.and_eventually (eventually_ge_atTop 2)).mono fun n ⟨hn_le, hn2⟩ ↦ ?_
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hle : Real.log (n : ℝ) ≤ Real.log (cfDigit x n : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast hn_le)
      change ((1 : ℝ) : EReal) ≤ u n
      exact EReal.coe_le_coe_iff.mpr ((one_le_div hlog_pos).mpr hle)
    rw [Filter.limsup_eq]
    refine le_sInf fun a ha ↦ ?_
    obtain ⟨n, h1n, hna⟩ := (hfreq1.and_eventually ha).exists
    exact h1n.trans hna

end LogLimsupLaw

/-! ### 4. Good's and Ramharter's `1 / 2` Hausdorff Dimension Upper Bounds -/

section GoodAndRamharter

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma dimH_le_one_half_of_forall_gt {S : Set ℝ}
    (h : ∀ s : ℝ, 1 / 2 < s → dimH S ≤ ENNReal.ofReal s) : dimH S ≤ 1 / 2 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hs : (1 / 2 : ℝ) < 1 / 2 + (ε : ℝ) := by linarith
  have hof : ENNReal.ofReal (1 / 2 + (ε : ℝ)) = (1 / 2 : ℝ≥0∞) + ε := by
    rw [ENNReal.ofReal_add (by norm_num) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  exact hof ▸ h (1 / 2 + (ε : ℝ)) hs

private lemma tsum_pi_fin_prod_ennreal {α : Type*} (g : α → ℝ≥0∞) :
    ∀ d : ℕ, (∑' u : Fin d → α, ∏ i : Fin d, g (u i)) = (∑' a : α, g a) ^ d
  | 0 => by simp [tsum_fintype]
  | d + 1 => by
    let e := Fin.consEquiv fun _ : Fin (d + 1) ↦ α
    rw [← e.tsum_eq]
    have hprod : ∀ p : α × (Fin d → α),
        (∏ i : Fin (d + 1), g (e p i)) = g p.1 * ∏ i : Fin d, g (p.2 i) := fun p ↦ by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hprod]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, tsum_pi_fin_prod_ennreal g d]
    rw [ENNReal.tsum_mul_right, ← pow_succ']

private lemma exists_cutoff_tsum_rpow_le_one {s : ℝ} (hs : 1 / 2 < s) :
    ∃ M : ℕ, 2 ≤ M ∧
      (∑' m : {m : ℕ // M ≤ m}, ENNReal.ofReal (((m : ℕ) : ℝ) ^ (-(2 * s)))) ≤ 1 := by
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (-(2 * s))
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hf_sum : Summable f := by
    have heq : f = fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * s) := funext fun m ↦ by
      dsimp [f]; rw [Real.rpow_neg (Nat.cast_nonneg m), one_div]
    rw [heq]; exact Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hlt : (∑' m, f m) - 1 < ∑' m, f m := sub_lt_self _ zero_lt_one
  obtain ⟨M₀, hM₀⟩ := (hf_sum.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hlt)).exists
  let M := max 2 M₀
  refine ⟨M, le_max_left 2 M₀, ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf_nn x.1]
  have hF_le : ∑ x ∈ F, f x.1 ≤ 1 := by
    let F' : Finset ℕ := F.image Subtype.val
    have hdisj : Disjoint (Finset.range M₀) F' := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rw [Finset.mem_range] at hm1
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm2
      have _hxM : M ≤ x.1 := x.2
      have : M₀ ≤ M := le_max_right 2 M₀
      omega
    have hunion := hf_sum.sum_le_tsum (Finset.range M₀ ∪ F') fun m _ ↦ hf_nn m
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hunion
    linarith
  exact (ENNReal.ofReal_le_ofReal hF_le).trans_eq ENNReal.ofReal_one

/-- The set of points in `(0, 1)` whose continued-fraction partial quotients diverge to infinity:
`{x ∈ (0, 1) | Tendsto (cfDigit x) atTop atTop}`. -/
def divergingDigitSet : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | Tendsto (cfDigit x) atTop atTop}

/-- Definitional unfolding of `PaperLib.GenContFract.divergingDigitSet`. -/
theorem divergingDigitSet_def :
    divergingDigitSet = {x ∈ Ioo (0 : ℝ) 1 | Tendsto (cfDigit x) atTop atTop} := by rfl

@[grind =]
theorem mem_divergingDigitSet_iff {x : ℝ} :
    x ∈ divergingDigitSet ↔ x ∈ Ioo (0 : ℝ) 1 ∧ Tendsto (cfDigit x) atTop atTop := Iff.rfl

/-- Inclusion `divergingDigitSet ⊆ (0, 1)`. -/
theorem divergingDigitSet_subset_Ioo : divergingDigitSet ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- Every point of `divergingDigitSet` is irrational. -/
theorem irrational_of_mem_divergingDigitSet {x : ℝ}
    (hx : x ∈ divergingDigitSet) : Irrational x := by
  by_contra hrat
  have hev0 := eventually_cfDigit_eq_zero_of_not_irrational (Ioo_subset_Ico_self hx.1) hrat
  obtain ⟨n, h0, h1⟩ := (hev0.and (hx.2.eventually (eventually_ge_atTop 1))).exists
  omega

private def extPrefixTail {N M k : ℕ} (w : Fin N → {d : ℕ // 1 ≤ d})
    (u : Fin k → {m : ℕ // M ≤ m}) (j : ℕ) : ℕ :=
  if h1 : 1 ≤ j ∧ j ≤ N then (w ⟨j - 1, by omega⟩).1
  else if h2 : N < j ∧ j ≤ N + k then (u ⟨j - N - 1, by omega⟩).1
  else 1

private lemma one_le_extPrefixTail {N M k : ℕ} (hM : 1 ≤ M)
    (w : Fin N → {d : ℕ // 1 ≤ d}) (u : Fin k → {m : ℕ // M ≤ m}) (j : ℕ) :
    1 ≤ extPrefixTail w u j := by
  unfold extPrefixTail; split_ifs with h1 h2
  · exact (w ⟨j - 1, by omega⟩).2
  · exact hM.trans (u ⟨j - N - 1, by omega⟩).2
  · exact le_rfl

private lemma extPrefixTail_of_le {N M k : ℕ} (w : Fin N → {d : ℕ // 1 ≤ d})
    (u : Fin k → {m : ℕ // M ≤ m}) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    extPrefixTail w u j = (w ⟨j - 1, by omega⟩).1 := by
  unfold extPrefixTail
  split_ifs with h1 _
  · rfl
  · exact absurd ⟨hj1, hjN⟩ h1
  · exact absurd ⟨hj1, hjN⟩ h1

private lemma extPrefixTail_of_gt {N M k : ℕ} (w : Fin N → {d : ℕ // 1 ≤ d})
    (u : Fin k → {m : ℕ // M ≤ m}) {j : ℕ} (hjN : N < j) (hjk : j ≤ N + k) :
    extPrefixTail w u j = (u ⟨j - N - 1, by omega⟩).1 := by
  unfold extPrefixTail
  split_ifs with h1 h2
  · omega
  · rfl
  · exact absurd ⟨hjN, hjk⟩ h2

private lemma prod_tail_le_prod_extPrefixTail {N M d : ℕ} (hM : 1 ≤ M)
    (w : Fin N → {c : ℕ // 1 ≤ c}) (u : Fin d → {m : ℕ // M ≤ m}) :
    (∏ i : Fin d, (u i).1) ≤ ∏ j ∈ Finset.Icc 1 (N + d), extPrefixTail w u j := by
  have hsplit : Finset.Icc 1 (N + d) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + d) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + d)) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hpre : 1 ≤ ∏ j ∈ Finset.Icc 1 N, extPrefixTail w u j :=
    Finset.one_le_prod fun j _ ↦ one_le_extPrefixTail hM w u j
  have hbij : (∏ i : Fin d, (u i).1) = ∏ j ∈ Finset.Icc (N + 1) (N + d), extPrefixTail w u j := by
    refine Finset.prod_bij (fun i _ ↦ N + i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - N - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hj; dsimp; omega⟩)
      fun i _ ↦ ?_
    rw [extPrefixTail_of_gt w u (by omega) (by have := i.2; omega)]
    exact congrArg (fun idx ↦ (u idx).1) (Fin.ext (by dsimp; omega))
  rw [← hbij]
  exact Nat.le_mul_of_pos_left _ hpre

/-- **Good's theorem (upper bound, 1941)**: the set of points in `(0, 1)` whose continued-fraction
partial quotients tend to infinity has Hausdorff dimension at most `1 / 2`. -/
theorem dimH_divergingDigitSet_le : dimH divergingDigitSet ≤ 1 / 2 := by
  refine dimH_le_one_half_of_forall_gt fun s hs ↦ ?_
  have hs0 : 0 < s := by linarith
  obtain ⟨M, hM2, hMsum⟩ := exists_cutoff_tsum_rpow_le_one hs
  have hM1 : 1 ≤ M := by omega
  let piece (N : ℕ) (w : Fin N → {d : ℕ // 1 ≤ d}) : Set ℝ :=
    {x ∈ Ioo (0 : ℝ) 1 | (∀ i : Fin N, cfDigit x (i.1 + 1) = (w i).1) ∧
      ∀ j, N < j → M ≤ cfDigit x j}
  have hcov_all : divergingDigitSet ⊆ ⋃ (N : ℕ) (w : Fin N → {d : ℕ // 1 ≤ d}), piece N w := by
    intro x hx
    have hdig1 := (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx.1)).mp
      (irrational_of_mem_divergingDigitSet hx)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx.2.eventually (eventually_ge_atTop M))
    let w : Fin N → {d : ℕ // 1 ≤ d} := fun i ↦ ⟨cfDigit x (i.1 + 1), hdig1 (i.1 + 1) (by omega)⟩
    exact mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨w, hx.1, fun _ ↦ rfl, fun j hj ↦ hN j (by omega)⟩⟩
  refine (dimH_mono hcov_all).trans ?_
  rw [dimH_iUnion]; refine iSup_le fun N ↦ ?_
  rw [dimH_iUnion]; refine iSup_le fun w ↦ ?_
  let t (k : ℕ) (u : Fin (k + 1) → {m : ℕ // M ≤ m}) : Set ℝ :=
    digitCylinder (extPrefixTail w u) (N + (k + 1))
  let r (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using Tendsto.const_mul (4 : ℝ)⁻¹
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hs0.le hr t (M := 1) ENNReal.one_ne_top
    (fun k u ↦ ?_) (fun k x hx ↦ ?_) (fun k ↦ ?_)
  · have ha : ∀ j, 1 ≤ j → j ≤ N + (k + 1) → 1 ≤ extPrefixTail w u j :=
      fun j _ _ ↦ one_le_extPrefixTail hM1 w u j
    have h2pow_nat : 2 ^ (k + 1) ≤ ∏ j ∈ Finset.Icc 1 (N + (k + 1)), extPrefixTail w u j := by
      have h2u : 2 ^ (k + 1) ≤ ∏ i : Fin (k + 1), (u i).1 := by
        simpa using Finset.prod_le_prod fun i (_ : i ∈ Finset.univ) ↦ hM2.trans (u i).2
      exact h2u.trans (prod_tail_le_prod_extPrefixTail hM1 w u)
    have hprod_ge : (2 : ℝ) ^ (k + 1) ≤
        ∏ j ∈ Finset.Icc 1 (N + (k + 1)), (extPrefixTail w u j : ℝ) := by
      exact_mod_cast h2pow_nat
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have h4 : (∏ j ∈ Finset.Icc 1 (N + (k + 1)), (extPrefixTail w u j : ℝ)) ^ (-2 : ℝ) ≤
        (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k := by
      calc (∏ j ∈ Finset.Icc 1 (N + (k + 1)), (extPrefixTail w u j : ℝ)) ^ (-2 : ℝ)
          ≤ ((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hpos hprod_ge (by norm_num)
        _ = (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k := by
            rw [rpow_neg_two_eq_one_div_sq hpos, one_div, ← pow_mul, mul_comm, pow_mul,
              show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ', mul_inv, inv_pow]
    rw [ediam_digitCylinder ha, ← diam_digitCylinder ha]
    exact ENNReal.ofReal_le_ofReal ((diam_digitCylinder_le_prod_rpow_neg_two ha).trans h4)
  · obtain ⟨hx01, hpre, htail⟩ := hx
    let u : Fin (k + 1) → {m : ℕ // M ≤ m} :=
      fun i ↦ ⟨cfDigit x (N + i.1 + 1), htail (N + i.1 + 1) (by omega)⟩
    refine mem_iUnion.mpr ⟨u, hx01, fun j hj1 hjk ↦ ?_⟩
    by_cases hjN : j ≤ N
    · rw [extPrefixTail_of_le w u hj1 hjN]
      simpa [show j - 1 + 1 = j by omega] using hpre ⟨j - 1, by omega⟩
    · rw [extPrefixTail_of_gt w u (by omega) hjk]; dsimp [u]; congr 1; omega
  · let gM : {m : ℕ // M ≤ m} → ℝ≥0∞ :=
      fun m ↦ ENNReal.ofReal (((m : ℕ) : ℝ) ^ (-(2 * s)))
    have hterm : ∀ u : Fin (k + 1) → {m : ℕ // M ≤ m}, Metric.ediam (t k u) ^ s ≤
        ∏ i : Fin (k + 1), gM (u i) := by
      intro u
      have ha : ∀ j, 1 ≤ j → j ≤ N + (k + 1) → 1 ≤ extPrefixTail w u j :=
        fun j _ _ ↦ one_le_extPrefixTail hM1 w u j
      have hprod_ge : ∏ i : Fin (k + 1), ((u i : ℕ) : ℝ) ≤
          ∏ j ∈ Finset.Icc 1 (N + (k + 1)), (extPrefixTail w u j : ℝ) := by
        exact_mod_cast prod_tail_le_prod_extPrefixTail hM1 w u
      have hu_pos : 0 < ∏ i : Fin (k + 1), ((u i : ℕ) : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hM1.trans (u i).2)
      have hdiam_le := (diam_digitCylinder_le_prod_rpow_neg_two ha).trans
        (Real.rpow_le_rpow_of_nonpos hu_pos hprod_ge (by norm_num))
      have hrpow_le : Metric.diam (t k u) ^ s ≤
          ∏ i : Fin (k + 1), ((u i : ℕ) : ℝ) ^ (-(2 * s)) := by
        calc Metric.diam (t k u) ^ s
            ≤ ((∏ i : Fin (k + 1), ((u i : ℕ) : ℝ)) ^ (-2 : ℝ)) ^ s :=
              Real.rpow_le_rpow Metric.diam_nonneg hdiam_le hs0.le
          _ = (∏ i : Fin (k + 1), ((u i : ℕ) : ℝ)) ^ (-(2 * s)) := by
              rw [← Real.rpow_mul hu_pos.le]; ring_nf
          _ = ∏ i : Fin (k + 1), ((u i : ℕ) : ℝ) ^ (-(2 * s)) :=
              prod_rpow_nonneg _ (fun i _ ↦ Nat.cast_nonneg _) _
      dsimp only [gM]
      rw [ediam_digitCylinder ha, ← diam_digitCylinder ha,
        ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs0.le,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _]
      exact ENNReal.ofReal_le_ofReal hrpow_le
    calc (∑' u : Fin (k + 1) → {m : ℕ // M ≤ m}, Metric.ediam (t k u) ^ s)
        ≤ ∑' u : Fin (k + 1) → {m : ℕ // M ≤ m}, ∏ i : Fin (k + 1), gM (u i) :=
          tsum_le_tsum hterm
      _ = (∑' m : {m : ℕ // M ≤ m}, gM m) ^ (k + 1) := tsum_pi_fin_prod_ennreal gM (k + 1)
      _ ≤ 1 ^ (k + 1) := pow_le_pow_left' hMsum (k + 1)
      _ = 1 := one_pow (k + 1)

/-- The set `Λ` of points in `(0, 1)` with non-decreasing continued-fraction partial quotients:
`{x ∈ (0, 1) | ∀ n ≥ 1, cfDigit x n ≤ cfDigit x (n + 1)}`. -/
def nondecDigitSet : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → cfDigit x n ≤ cfDigit x (n + 1)}

/-- Definitional unfolding of `PaperLib.GenContFract.nondecDigitSet`. -/
theorem nondecDigitSet_def :
    nondecDigitSet = {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → cfDigit x n ≤ cfDigit x (n + 1)} := by rfl

@[grind =]
theorem mem_nondecDigitSet_iff {x : ℝ} :
    x ∈ nondecDigitSet ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ n, 1 ≤ n → cfDigit x n ≤ cfDigit x (n + 1) := Iff.rfl

/-- Inclusion `nondecDigitSet ⊆ (0, 1)`. -/
theorem nondecDigitSet_subset_Ioo : nondecDigitSet ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- Every point `x ∈ nondecDigitSet` has positive partial quotients `1 ≤ cfDigit x n` for `1 ≤ n`.
-/
theorem one_le_cfDigit_of_mem_nondecDigitSet {x : ℝ} (hx : x ∈ nondecDigitSet) {n : ℕ}
    (hn : 1 ≤ n) : 1 ≤ cfDigit x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => exact (one_le_cfDigit_succ_iff (Ioo_subset_Ico_self hx.1) 0).mpr hx.1.1
  | succ m ih => exact (ih (by omega)).trans (hx.2 (m + 1) (by omega))

/-- Every point `x ∈ nondecDigitSet` is irrational. -/
theorem irrational_of_mem_nondecDigitSet {x : ℝ} (hx : x ∈ nondecDigitSet) : Irrational x :=
  irrational_of_one_le_cfDigit (Ioo_subset_Ico_self hx.1)
    fun _ hn ↦ one_le_cfDigit_of_mem_nondecDigitSet hx hn

/-- Monotonicity of `cfDigit x` on `[1, ∞)` for `x ∈ nondecDigitSet`. -/
theorem cfDigit_mono_of_mem_nondecDigitSet {x : ℝ} (hx : x ∈ nondecDigitSet) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : cfDigit x m ≤ cfDigit x n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ k ih => exact (ih (by omega)).trans (hx.2 (m + k) (by omega))

private abbrev NondecWord (m : ℕ) := {w : Fin m → ℕ // (∀ i, 1 ≤ w i) ∧ Monotone w}

private abbrev NondecTwoWord (k : ℕ) := {b : Fin k → ℕ // (∀ i, 2 ≤ b i) ∧ Monotone b}

private def wordExt {m : ℕ} (w : NondecWord m) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ m then w.1 ⟨k - 1, by omega⟩ else 1

private lemma one_le_wordExt {m : ℕ} (w : NondecWord m) (k : ℕ) : 1 ≤ wordExt w k := by
  unfold wordExt; split_ifs with h <;> [exact w.2.1 ⟨k - 1, by omega⟩; exact le_rfl]

private lemma wordExt_apply {m : ℕ} (w : NondecWord m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    wordExt w k = w.1 ⟨k - 1, by omega⟩ := by
  unfold wordExt; split_ifs with h <;> [rfl; exact absurd ⟨hk1, hkm⟩ h]

private lemma monotone_fin_le_iff_lt_card {k : ℕ} {b : Fin k → ℕ} (hb : Monotone b)
    (i : Fin k) (m : ℕ) :
    b i ≤ m ↔ i.1 < (Finset.univ.filter fun j : Fin k ↦ b j ≤ m).card := by
  set S := Finset.univ.filter fun j : Fin k ↦ b j ≤ m
  refine ⟨fun him ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ i.1) ⊆ S := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, (hb (Fin.le_def.mpr hj.2)).trans him⟩
    have hcard : (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ i.1).card = i.1 + 1 := by
      have heq : (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ i.1).image Fin.val =
          Finset.range (i.1 + 1) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨j, hj, hjt⟩ ↦ by omega,
          fun ht ↦ ⟨⟨t, by have := i.2; omega⟩, by dsimp; omega, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    have hle := Finset.card_le_card hsub; omega
  · by_contra hgt; push Not at hgt
    have hsub : S ⊆ Finset.univ.filter fun j : Fin k ↦ j.1 < i.1 := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      exact not_le_of_gt hgt ((hb (Fin.le_def.mpr (le_of_not_gt hge))).trans hj.2)
    have hcard : (Finset.univ.filter fun j : Fin k ↦ j.1 < i.1).card = i.1 := by
      have heq : (Finset.univ.filter fun j : Fin k ↦ j.1 < i.1).image Fin.val =
          Finset.range i.1 := by
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨j, hj, hjt⟩ ↦ by omega,
          fun ht ↦ ⟨⟨t, by have := i.2; omega⟩, ht, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    have hle := Finset.card_le_card hsub; omega

private lemma sum_geom_le_inv_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ c ∈ Finset.range n, x ^ c ≤ (1 - x)⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [← one_div, le_div_iff₀ h1x]
  have hid := geom_sum_mul_neg x n
  have hpow : 0 ≤ x ^ n := pow_nonneg hx0 n
  linarith

private lemma sum_bounded_nondecTwo_rpow_le_exp {s : ℝ} (hs : 1 / 2 < s) {M k : ℕ}
    (F' : Finset (Fin k → ℕ))
    (hF'_mem : ∀ b ∈ F', (∀ j, 2 ≤ b j ∧ b j ≤ M) ∧ Monotone b) :
    (∑ b ∈ F', ∏ j : Fin k, ((b j : ℕ) : ℝ) ^ (-(2 * s))) ≤
      Real.exp (2 * ∑' m : ℕ, (m : ℝ) ^ (-(2 * s))) := by
  classical
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (-(2 * s))
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hf_sum : Summable f := by
    have heq : f = fun m : ℕ ↦ 1 / (m : ℝ) ^ (2 * s) := funext fun m ↦ by
      dsimp [f]; rw [Real.rpow_neg (Nat.cast_nonneg m), one_div]
    rw [heq]; exact Real.summable_one_div_nat_rpow.mpr (by linarith)
  let mult (b : Fin k → ℕ) : Fin (M - 1) → Fin (k + 1) := fun t ↦
    ⟨(Finset.univ.filter fun j : Fin k ↦ b j = t.1 + 2).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩
  have hmult_inj : Set.InjOn mult F' := by
    intro b₁ hb₁ b₂ hb₂ hmeq
    obtain ⟨hb₁_bd, hb₁_mono⟩ := hF'_mem b₁ hb₁
    obtain ⟨hb₂_bd, hb₂_mono⟩ := hF'_mem b₂ hb₂
    have hcum : ∀ m ∈ Finset.Icc 2 M,
        (Finset.univ.filter fun j : Fin k ↦ b₁ j ≤ m).card =
          (Finset.univ.filter fun j : Fin k ↦ b₂ j ≤ m).card := by
      intro m _
      have hpart : ∀ b : Fin k → ℕ, (∀ j, 2 ≤ b j ∧ b j ≤ M) →
          (Finset.univ.filter fun j : Fin k ↦ b j ≤ m).card =
            ∑ v ∈ (Finset.Icc 2 M).filter (· ≤ m),
              (Finset.univ.filter fun j : Fin k ↦ b j = v).card := fun b hbd ↦ by
        rw [← Finset.card_biUnion]
        · congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc]
          exact ⟨fun hjm ↦ ⟨b j, ⟨hbd j, hjm⟩, rfl⟩, fun ⟨_v, ⟨_, hvm⟩, hjv⟩ ↦ hjv ▸ hvm⟩
        · intro v₁ _ v₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
          exact fun _ hj₁ hj₂ ↦ hne (hj₁.2.symm.trans hj₂.2)
      rw [hpart b₁ hb₁_bd, hpart b₂ hb₂_bd]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_bd := Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1
      have hpt := congrArg Fin.val (congrFun hmeq ⟨v - 2, by omega⟩)
      dsimp only [mult] at hpt
      simpa [show v - 2 + 2 = v by omega] using hpt
    ext i
    have hi₁ : b₁ i ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr (hb₁_bd i)
    have hi₂ : b₂ i ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr (hb₂_bd i)
    have hle₁ : b₁ i ≤ b₂ i := by
      rw [monotone_fin_le_iff_lt_card hb₁_mono, hcum (b₂ i) hi₂,
        ← monotone_fin_le_iff_lt_card hb₂_mono]
    have hle₂ : b₂ i ≤ b₁ i := by
      rw [monotone_fin_le_iff_lt_card hb₂_mono, ← hcum (b₁ i) hi₁,
        ← monotone_fin_le_iff_lt_card hb₁_mono]
    exact le_antisymm hle₁ hle₂
  have hprod_eq : ∀ b ∈ F',
      ∏ j : Fin k, f (b j) = ∏ t : Fin (M - 1), (f (t.1 + 2)) ^ (mult b t).1 := by
    intro b hb
    have hto : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        (⟨b j - 2, by have := (hF'_mem b hb).1 j; omega⟩ : Fin (M - 1)) ∈ Finset.univ :=
      fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.prod_fiberwise_of_maps_to hto (fun j ↦ f (b j))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hfilt : (Finset.univ.filter fun j : Fin k ↦
        (⟨b j - 2, by have := (hF'_mem b hb).1 j; omega⟩ : Fin (M - 1)) = t) =
        Finset.univ.filter fun j : Fin k ↦ b j = t.1 + 2 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have := (hF'_mem b hb).1 j; omega
    rw [hfilt, Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
      Finset.prod_const]
  calc ∑ b ∈ F', ∏ j : Fin k, f (b j)
      = ∑ b ∈ F', ∏ t : Fin (M - 1), (f (t.1 + 2)) ^ (mult b t).1 := Finset.sum_congr rfl hprod_eq
    _ = ∑ c ∈ F'.image mult, ∏ t : Fin (M - 1), (f (t.1 + 2)) ^ (c t).1 :=
        (Finset.sum_image
          (f := fun c : Fin (M - 1) → Fin (k + 1) ↦ ∏ t : Fin (M - 1), (f (t.1 + 2)) ^ (c t).1)
          hmult_inj).symm
    _ ≤ ∑ c : Fin (M - 1) → Fin (k + 1), ∏ t : Fin (M - 1), (f (t.1 + 2)) ^ (c t).1 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦
          Finset.prod_nonneg fun t _ ↦ pow_nonneg (hf_nn (t.1 + 2)) _
    _ = ∏ t : Fin (M - 1), ∑ c ∈ Finset.range (k + 1), (f (t.1 + 2)) ^ c := by
        rw [(Fintype.prod_sum fun (t : Fin (M - 1)) (c : Fin (k + 1)) ↦ (f (t.1 + 2)) ^ c.1).symm]
        exact Finset.prod_congr rfl fun t _ ↦
          Fin.sum_univ_eq_sum_range (fun c ↦ (f (t.1 + 2)) ^ c) (k + 1)
    _ ≤ ∏ t : Fin (M - 1), Real.exp (2 * f (t.1 + 2)) := by
        refine Finset.prod_le_prod₀
          (fun t _ ↦ Finset.sum_nonneg fun c _ ↦ pow_nonneg (hf_nn (t.1 + 2)) c) fun t _ ↦ ?_
        have hm2 : (2 : ℝ) ≤ ((t.1 + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 t.1
        have hfm_half : f (t.1 + 2) ≤ 1 / 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -(2 * s) ≤ -1)).trans
            ((Real.rpow_le_rpow_of_nonpos zero_lt_two hm2 (by norm_num)).trans_eq (by norm_num))
        have h1f : 0 < 1 - f (t.1 + 2) := by linarith
        have hinv : (1 - f (t.1 + 2))⁻¹ ≤ 2 * f (t.1 + 2) + 1 := by
          rw [← one_div, div_le_iff₀ h1f]
          nlinarith [hf_nn (t.1 + 2)]
        exact (sum_geom_le_inv_sub (hf_nn (t.1 + 2)) (by linarith) (k + 1)).trans
          (hinv.trans (Real.add_one_le_exp (2 * f (t.1 + 2))))
    _ = Real.exp (2 * ∑ t : Fin (M - 1), f (t.1 + 2)) := by rw [← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ Real.exp (2 * ∑' m : ℕ, f m) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have hinj : Function.Injective (fun t : Fin (M - 1) ↦ t.1 + 2) :=
          fun _ _ h ↦ Fin.ext (by dsimp at h; omega)
        rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ hinj h)]
        exact hf_sum.sum_le_tsum _ fun m _ ↦ hf_nn m

private lemma tsum_nondecTwoWord_rpow_le_exp {s : ℝ} (hs : 1 / 2 < s) (k : ℕ) :
    (∑' b : NondecTwoWord k,
        ENNReal.ofReal (∏ j : Fin k, ((b.1 j : ℕ) : ℝ) ^ (-(2 * s)))) ≤
      ENNReal.ofReal (Real.exp (2 * ∑' m : ℕ, (m : ℝ) ^ (-(2 * s)))) := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ ↦
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg (b.1 j)) _]
  refine ENNReal.ofReal_le_ofReal ?_
  let M : ℕ := max 2 (F.sup fun b : NondecTwoWord k ↦ Finset.univ.sup b.1)
  let F' : Finset (Fin k → ℕ) := F.image Subtype.val
  rw [← Finset.sum_image (f := fun b : Fin k → ℕ ↦ ∏ j : Fin k, ((b j : ℕ) : ℝ) ^ (-(2 * s)))
    (fun _ _ _ _ h ↦ Subtype.ext h)]
  refine sum_bounded_nondecTwo_rpow_le_exp (M := M) hs F' fun b hb ↦ ?_
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
  refine ⟨fun j ↦ ⟨b₀.2.1 j, ?_⟩, b₀.2.2⟩
  calc b₀.1 j ≤ Finset.univ.sup b₀.1 := Finset.le_sup (Finset.mem_univ j)
    _ ≤ F.sup fun b' : NondecTwoWord k ↦ Finset.univ.sup b'.1 :=
        Finset.le_sup (f := fun b' : NondecTwoWord k ↦ Finset.univ.sup b'.1) hb₀
    _ ≤ M := le_max_right 2 _

private def onesCount {m : ℕ} (w : NondecWord m) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun i : Fin m ↦ w.1 i ≤ 1).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private def toTwoWord {m : ℕ} (c : Fin (m + 1))
    (w : {w : NondecWord m // onesCount w = c}) : NondecTwoWord (m - c.1) :=
  ⟨fun j ↦ w.1.1 ⟨c.1 + j.1, by omega⟩, ⟨fun j ↦ by
    have _hc_eq : (onesCount w.1).1 = c.1 := congrArg Fin.val w.2
    have hnot : ¬ w.1.1 ⟨c.1 + j.1, by omega⟩ ≤ 1 := by
      rw [monotone_fin_le_iff_lt_card w.1.2.2]
      change ¬ c.1 + j.1 < (onesCount w.1).1; omega
    dsimp only; omega,
    fun _ _ hj ↦ w.1.2.2 (Fin.le_def.mpr (by have := Fin.le_def.mp hj; dsimp; omega))⟩⟩

private lemma toTwoWord_injective {m : ℕ} (c : Fin (m + 1)) :
    Function.Injective (toTwoWord c) := by
  intro w₁ w₂ heq
  have _hc₁ : (onesCount w₁.1).1 = c.1 := congrArg Fin.val w₁.2
  have _hc₂ : (onesCount w₂.1).1 = c.1 := congrArg Fin.val w₂.2
  ext i
  by_cases hi : i.1 < c.1
  · have hi₁ : i.1 < (Finset.univ.filter fun j : Fin m ↦ w₁.1.1 j ≤ 1).card := by
      change i.1 < (onesCount w₁.1).1; omega
    have hi₂ : i.1 < (Finset.univ.filter fun j : Fin m ↦ w₂.1.1 j ≤ 1).card := by
      change i.1 < (onesCount w₂.1).1; omega
    have h1 := (monotone_fin_le_iff_lt_card w₁.1.2.2 i 1).mpr hi₁
    have h2 := (monotone_fin_le_iff_lt_card w₂.1.2.2 i 1).mpr hi₂
    have := w₁.1.2.1 i; have := w₂.1.2.1 i; omega
  · have hpt := congrFun (congrArg Subtype.val heq) ⟨i.1 - c.1, by have := i.2; omega⟩
    dsimp [toTwoWord] at hpt
    simpa [show c.1 + (i.1 - c.1) = i.1 by omega] using hpt

private lemma ediam_digitCylinder_wordExt_rpow_le {m : ℕ} {s : ℝ} (hs0 : 0 < s)
    (c : Fin (m + 1)) (w : {w : NondecWord m // onesCount w = c}) :
    Metric.ediam (digitCylinder (wordExt w.1) m) ^ s ≤
      ENNReal.ofReal ((20 : ℝ) ^ s * (((1 + √5) / 2) ^ (-(2 * s))) ^ c.1) *
        ENNReal.ofReal (∏ j : Fin (m - c.1),
          (((toTwoWord c w).1 j : ℕ) : ℝ) ^ (-(2 * s))) := by
  obtain ⟨h25, _⟩ := sqrt_five_bounds
  set φ : ℝ := (1 + √5) / 2
  have hφ0 : 0 < φ := by dsimp [φ]; linarith
  have hc_le : c.1 ≤ m := Nat.lt_succ_iff.mp c.2
  have ha : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ wordExt w.1 k := fun k _ _ ↦ one_le_wordExt w.1 k
  have hconcat : cfDenSeq (wordExt w.1) c.1 *
      cfDenSeq (fun j ↦ wordExt w.1 (c.1 + j)) (m - c.1) ≤ cfDenSeq (wordExt w.1) m := by
    simpa [Nat.add_sub_of_le hc_le] using cfDenSeq_mul_le (wordExt w.1) c.1 (m - c.1)
  have hfac1 : φ ^ c.1 / (2 * √5) ≤ (cfDenSeq (wordExt w.1) c.1 : ℝ) :=
    golden_pow_div_le_cfDenSeq fun k _ _ ↦ one_le_wordExt w.1 k
  have hfac2 : (∏ j : Fin (m - c.1), (w.1.1 ⟨c.1 + j.1, by omega⟩ : ℝ)) ≤
      (cfDenSeq (fun j ↦ wordExt w.1 (c.1 + j)) (m - c.1) : ℝ) := by
    have hnat := prod_Icc_le_cfDenSeq (fun j ↦ wordExt w.1 (c.1 + j)) (m - c.1)
    rw [prod_Icc_one_eq_prod_range, ← Fin.prod_univ_eq_prod_range] at hnat
    have heq_p : (∏ j : Fin (m - c.1), wordExt w.1 (c.1 + (j.1 + 1))) =
        ∏ j : Fin (m - c.1), w.1.1 ⟨c.1 + j.1, by omega⟩ :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [wordExt_apply w.1 (by omega) (by have := j.2; omega)]
        exact congrArg w.1.1 (Fin.ext (by simp only; omega))
    rw [heq_p] at hnat; exact_mod_cast hnat
  let P : ℝ := ∏ j : Fin (m - c.1), (w.1.1 ⟨c.1 + j.1, by omega⟩ : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w.1.2.1 ⟨c.1 + j.1, by omega⟩)
  have hq_lo : (φ ^ c.1 / (2 * √5)) * P ≤ (cfDenSeq (wordExt w.1) m : ℝ) :=
    (mul_le_mul hfac1 hfac2 hP_pos.le (Nat.cast_nonneg _)).trans (by exact_mod_cast hconcat)
  have hlo_pos : 0 < (φ ^ c.1 / (2 * √5)) * P := by positivity
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hdiam_le : Metric.diam (digitCylinder (wordExt w.1) m) ≤
      20 * φ ^ (-(2 * (c.1 : ℝ))) * P ^ (-2 : ℝ) := by
    calc Metric.diam (digitCylinder (wordExt w.1) m) ≤ 1 / (cfDenSeq (wordExt w.1) m : ℝ) ^ 2 :=
          diam_digitCylinder_le_one_div_sq ha
      _ ≤ 1 / (((φ ^ c.1 / (2 * √5)) * P) ^ 2) :=
          one_div_le_one_div_of_le (pow_pos hlo_pos 2) (pow_le_pow_left₀ hlo_pos.le hq_lo 2)
      _ = 20 * φ ^ (-(2 * (c.1 : ℝ))) * P ^ (-2 : ℝ) := by
          rw [rpow_neg_two_eq_one_div_sq hP_pos, Real.rpow_neg hφ0.le,
            show (2 * (c.1 : ℝ)) = ((2 * c.1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            mul_pow, div_pow, mul_pow, h5, ← pow_mul, mul_comm c.1 2]
          field_simp [(pow_pos hφ0 (2 * c.1)).ne', (pow_pos hP_pos 2).ne']; norm_num
  have hrpow_le : Metric.diam (digitCylinder (wordExt w.1) m) ^ s ≤
      ((20 : ℝ) ^ s * (φ ^ (-(2 * s))) ^ c.1) *
        ∏ j : Fin (m - c.1), ((w.1.1 ⟨c.1 + j.1, by omega⟩ : ℝ) ^ (-(2 * s))) := by
    calc Metric.diam (digitCylinder (wordExt w.1) m) ^ s
        ≤ (20 * φ ^ (-(2 * (c.1 : ℝ))) * P ^ (-2 : ℝ)) ^ s :=
          Real.rpow_le_rpow Metric.diam_nonneg hdiam_le hs0.le
      _ = ((20 : ℝ) ^ s * (φ ^ (-(2 * s))) ^ c.1) *
          ∏ j : Fin (m - c.1), ((w.1.1 ⟨c.1 + j.1, by omega⟩ : ℝ) ^ (-(2 * s))) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hP_pos.le _),
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hφ0.le _),
            ← Real.rpow_mul hφ0.le, ← Real.rpow_mul hP_pos.le,
            ← Real.rpow_natCast (φ ^ (-(2 * s))) c.1, ← Real.rpow_mul hφ0.le,
            show -(2 * (c.1 : ℝ)) * s = -(2 * s) * (c.1 : ℝ) by ring,
            show (-2 : ℝ) * s = -(2 * s) by ring,
            prod_rpow_nonneg _ (fun j _ ↦ Nat.cast_nonneg _) _]
  rw [ediam_digitCylinder ha, ← diam_digitCylinder ha,
    ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs0.le]
  dsimp [toTwoWord]
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hrpow_le

/-- **Ramharter's theorem (upper bound, 1985)**: the set `Λ = nondecDigitSet` of points in `(0, 1)`
with non-decreasing continued-fraction partial quotients has Hausdorff dimension at most `1 / 2`. -/
theorem dimH_nondecDigitSet_le : dimH nondecDigitSet ≤ 1 / 2 := by
  refine dimH_le_one_half_of_forall_gt fun s hs ↦ ?_
  have hs0 : 0 < s := by linarith
  obtain ⟨h25, _⟩ := sqrt_five_bounds
  set φ : ℝ := (1 + √5) / 2
  have hφ1 : 1 < φ := by dsimp [φ]; linarith
  have hφ0 : 0 < φ := by linarith
  set q : ℝ := φ ^ (-(2 * s))
  have hq0 : 0 < q := Real.rpow_pos_of_pos hφ0 _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hφ1 (by linarith)
  let Cprod : ℝ := Real.exp (2 * ∑' m : ℕ, (m : ℝ) ^ (-(2 * s)))
  let Mbound : ℝ≥0∞ := ENNReal.ofReal ((20 : ℝ) ^ s * (1 - q)⁻¹ * Cprod)
  let t (n : ℕ) (w : NondecWord (n + 1)) : Set ℝ := digitCylinder (wordExt w) (n + 1)
  let r (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((20 * φ ^ (-2 : ℝ)) * (φ ^ (-2 : ℝ)) ^ n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hlt : φ ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hφ1 (by norm_num)
    have hpos : 0 ≤ φ ^ (-2 : ℝ) := Real.rpow_nonneg hφ0.le _
    have h0 : Tendsto (fun n : ℕ ↦ (20 * φ ^ (-2 : ℝ)) * (φ ^ (-2 : ℝ)) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        Tendsto.const_mul (20 * φ ^ (-2 : ℝ)) (tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hs0.le hr t (M := Mbound) ENNReal.ofReal_ne_top
    (fun n w ↦ ?_) (fun n x hx ↦ ?_) (fun n ↦ ?_)
  · have ha : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ wordExt w k := fun k _ _ ↦ one_le_wordExt w k
    rw [ediam_digitCylinder ha, ← diam_digitCylinder ha]
    refine ENNReal.ofReal_le_ofReal ((diam_digitCylinder_le_twenty_mul_golden_rpow ha).trans_eq ?_)
    rw [show (20 * φ ^ (-2 : ℝ)) * (φ ^ (-2 : ℝ)) ^ n = 20 * (φ ^ (-2 : ℝ)) ^ (n + 1) by
      rw [pow_succ']; ring]
    rw [← Real.rpow_natCast (φ ^ (-2 : ℝ)) (n + 1), ← Real.rpow_mul hφ0.le]
    congr 2; ring
  · let w : NondecWord (n + 1) :=
      ⟨fun i ↦ cfDigit x (i.1 + 1),
        ⟨fun i ↦ one_le_cfDigit_of_mem_nondecDigitSet hx (by omega),
         fun i j hij ↦ cfDigit_mono_of_mem_nondecDigitSet hx (by omega)
           (by have := Fin.le_def.mp hij; omega)⟩⟩
    refine mem_iUnion.mpr ⟨w, hx.1, fun k hk1 hkn ↦ ?_⟩
    rw [wordExt_apply w hk1 hkn]; dsimp [w]; congr 1; omega
  · set m := n + 1
    calc (∑' w : NondecWord m, Metric.ediam (t n w) ^ s)
        = ∑' p : (Σ c : Fin (m + 1), {w : NondecWord m // onesCount w = c}),
            Metric.ediam (t n p.2.1) ^ s := by
          rw [← (Equiv.sigmaFiberEquiv (onesCount (m := m))).tsum_eq]; rfl
      _ = ∑ c : Fin (m + 1), ∑' w : {w : NondecWord m // onesCount w = c},
            Metric.ediam (t n w.1) ^ s := by
          rw [tsum_sigma', tsum_fintype]
      _ ≤ ∑ c : Fin (m + 1), ENNReal.ofReal ((20 : ℝ) ^ s * q ^ c.1) * ENNReal.ofReal Cprod := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hdom_c : (∑' w : {w : NondecWord m // onesCount w = c},
              Metric.ediam (t n w.1) ^ s) ≤
              ENNReal.ofReal ((20 : ℝ) ^ s * q ^ c.1) *
                ∑' b : NondecTwoWord (m - c.1),
                  ENNReal.ofReal (∏ j : Fin (m - c.1), ((b.1 j : ℕ) : ℝ) ^ (-(2 * s))) := by
            refine (tsum_le_tsum (ediam_digitCylinder_wordExt_rpow_le hs0 c)).trans ?_
            rw [ENNReal.tsum_mul_left]
            change ENNReal.ofReal ((20 : ℝ) ^ s * q ^ c.1) * _ ≤ _
            gcongr
            let hb_fn : NondecTwoWord (m - c.1) → ℝ≥0∞ :=
              fun b ↦ ENNReal.ofReal (∏ j : Fin (m - c.1), ((b.1 j : ℕ) : ℝ) ^ (-(2 * s)))
            change (∑' w : {w : NondecWord m // onesCount w = c}, hb_fn (toTwoWord c w)) ≤
              ∑' b : NondecTwoWord (m - c.1), hb_fn b
            rw [tsum_eq_iSup_sum]
            refine iSup_le fun F ↦ ?_
            rw [← Finset.sum_image (f := hb_fn) (fun _ _ _ _ h ↦ toTwoWord_injective c h)]
            exact sum_le_tsum (F.image (toTwoWord c))
          exact hdom_c.trans (by gcongr; exact tsum_nondecTwoWord_rpow_le_exp hs (m - c.1))
      _ ≤ Mbound := by
          have hsum_eq : (∑ c : Fin (m + 1),
              ENNReal.ofReal ((20 : ℝ) ^ s * q ^ c.1) * ENNReal.ofReal Cprod) =
              ENNReal.ofReal ((20 : ℝ) ^ s * (∑ c ∈ Finset.range (m + 1), q ^ c) * Cprod) := by
            simp_rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (20 : ℝ) ^ s * q ^ _)]
            rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ by positivity,
              Fin.sum_univ_eq_sum_range (fun c ↦ (20 : ℝ) ^ s * q ^ c * Cprod) (m + 1)]
            congr 1; rw [Finset.mul_sum, Finset.sum_mul]
          rw [hsum_eq]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_geom_le_inv_sub hq0.le hq1 (m + 1)) (by positivity))
            (Real.exp_pos _).le)

end GoodAndRamharter

/-! ### 5. Concrete Domain Witnesses -/

section DigitCylinderWitnesses

/-- Concrete witness contrasting `a n ≥ 2` (`digitCylinder (fun _ ↦ 2) 1 = Ioc (1 / 3) (1 / 2)`)
with `a n = 1` (`digitCylinder (fun _ ↦ 1) 1 = Ioo (1 / 2) 1` and
`digitCylinder (fun _ ↦ 1) 2 = Ioo (1 / 2) (2 / 3)`). -/
private theorem digitCylinder_endpoint_witness :
    digitCylinder (fun _ ↦ 2) 1 = Ioc (1 / 3 : ℝ) (1 / 2) ∧
      digitCylinder (fun _ ↦ 1) 1 = Ioo (1 / 2 : ℝ) 1 ∧
      digitCylinder (fun _ ↦ 1) 2 = Ioo (1 / 2 : ℝ) (2 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [digitCylinder_eq_cylinder_of_two_le le_rfl (fun _ _ _ ↦ by omega) (by omega), cylinder_one]
    norm_num
  · rw [digitCylinder_eq_openCylinder_of_eq_one le_rfl (fun _ _ _ ↦ le_rfl) rfl,
      openCylinder_def, cylinderLeft_of_odd _ odd_one, cylinderRight_of_odd _ odd_one]
    simp [cfNumZeroPrev_one, cfDenPrev_one]; norm_num
  · have hcyl2 : cylinder (fun _ : ℕ ↦ 1) 2 = Ico (1 / 2 : ℝ) (2 / 3) :=
      erratum_cylinder_endpoint_counterexample.2.1
    rw [digitCylinder_eq_openCylinder_of_eq_one (by omega) (fun _ _ _ ↦ le_rfl) rfl,
      ← interior_cylinder, hcyl2, interior_Ico]

/-- The golden-ratio conjugate `(√5 - 1) / 2 = [0; 1, 1, …]` belongs to `nondecDigitSet`. -/
theorem golden_conj_mem_nondecDigitSet : (√5 - 1) / 2 ∈ nondecDigitSet := by
  obtain ⟨heq, _, hlo, hhi, _, hdig⟩ := golden_ratio_infEval_witness
  rw [heq] at hlo hhi
  exact ⟨⟨by linarith, hhi⟩, fun n hn ↦ by rw [hdig n hn, hdig (n + 1) (by omega)]⟩

/-- Rational non-membership witness: `(1 / 2 : ℝ) ∉ nondecDigitSet`. -/
theorem not_mem_nondecDigitSet_half : (1 / 2 : ℝ) ∉ nondecDigitSet := fun hx ↦
  irrational_of_mem_nondecDigitSet hx ⟨1 / 2, by norm_num⟩

/-- Concrete witness for `divergingDigitSet`: `infEvalInt 0 (fun n ↦ n) = [0; 1, 2, 3, …]` belongs
to both `divergingDigitSet` and `nondecDigitSet`, whereas `(√5 - 1) / 2 ∉ divergingDigitSet`. -/
private theorem divergingDigitSet_witness :
    infEvalInt 0 (fun n ↦ n) ∈ divergingDigitSet ∧
      infEvalInt 0 (fun n ↦ n) ∈ nondecDigitSet ∧
      (√5 - 1) / 2 ∉ divergingDigitSet := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ (fun n : ℕ ↦ n) i := fun _ hi ↦ hi
  have hx01 : infEvalInt 0 (fun n ↦ n) ∈ Ioo (0 : ℝ) 1 :=
    ⟨infEvalInt_zero_pos ha, infEvalInt_zero_lt_one ha⟩
  have hdig : ∀ n, 1 ≤ n → cfDigit (infEvalInt 0 (fun n ↦ n)) n = n :=
    fun n hn ↦ cfDigit_infEvalInt_zero ha hn
  have htend_id : Tendsto (cfDigit (infEvalInt 0 (fun n ↦ n))) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
      ⟨max 1 B, fun n hn ↦ by
        rw [hdig n ((le_max_left 1 B).trans hn)]; exact le_of_max_le_right hn⟩
  refine ⟨⟨hx01, htend_id⟩,
    ⟨hx01, fun n hn ↦ by rw [hdig n hn, hdig (n + 1) (by omega)]; omega⟩,
    fun ⟨_, htend⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (eventually_ge_atTop 2))
  have h1 := golden_ratio_infEval_witness.2.2.2.2.2 (max 1 N) (le_max_left 1 N)
  have h2 := hN (max 1 N) (le_max_right 1 N)
  omega

end DigitCylinderWitnesses

end PaperLib.GenContFract
