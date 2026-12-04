/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import PaperLib.RingTheory.Valuation.AbstractKeyPolynomial.ExpChar

/-!
# Hasse--Schmidt Level, Maximizing Orders, and Abstract Key Polynomials

This module develops Hasse--Schmidt slopes, the polynomial level, maximizing derivative order sets,
and abstract key polynomials for `WithTop ℝ`-valued domain additive valuations on `K[X]` over a
field `K` under standard Lean axioms.

For `ν : AddValuation K[X] (WithTop ℝ)` with trivial support `ν.supp = ⊥`, we define
`PaperLib.AddValuation.hasseSlope`, the **Hasse--Schmidt level**
`(ν(f) - ν(∂_b f)) / b` maximized over `b ≥ 1` (`PaperLib.AddValuation.polyLevel` and
`PaperLib.AddValuation.polyLevelReal`), the maximizing order set
(`PaperLib.AddValuation.maxHasseOrderFinset`, `PaperLib.AddValuation.maxHasseOrderSet`, and
`PaperLib.AddValuation.maxHasseOrder`), and `PaperLib.AddValuation.IsAbstractKeyPolynomial`.
We prove the fundamental slope inequality characterizations, scalar invariance of the level and
maximizing orders, multiplicativity `polyLevel ν (f * g) = max (polyLevel ν f) (polyLevel ν g)`
together with the three-way formula for `maxHasseOrder ν (f * g)`, irreducibility of abstract key
polynomials, degree-one key polynomials, and positive/negative witnesses on `ℚ[X]`.

## Main definitions

* `PaperLib.AddValuation.hasseSlope`: the `b`-th Hasse--Schmidt slope `(ν f - ν (∂_b f)) / b` in
  `WithBot ℝ`.
* `PaperLib.AddValuation.polyLevel`: the Hasse--Schmidt level `⨆ b ≥ 1, hasseSlope ν f b` in
  `WithBot ℝ`.
* `PaperLib.AddValuation.polyLevelReal`: real-value extraction `(polyLevel ν f).unbotD 0`.
* `PaperLib.AddValuation.maxHasseOrderFinset`: finite subset of `{1, ..., f.natDegree}` attaining
  `polyLevel ν f`.
* `PaperLib.AddValuation.maxHasseOrderSet`: set of positive orders attaining a non-`⊥` level.
* `PaperLib.AddValuation.maxHasseOrder`: largest Hasse derivative order attaining `polyLevel ν f`.
* `PaperLib.AddValuation.IsAbstractKeyPolynomial`: predicate that `Q` is monic of positive degree
  and strictly exceeds in level every nonzero polynomial of smaller degree.

## Main results

* `PaperLib.AddValuation.polyLevel_eq_iSup`: supremum characterization of `polyLevel`.
* `PaperLib.AddValuation.hasseDeriv_val_ge`,
  `PaperLib.AddValuation.hasseDeriv_val_eq_iff_mem_maxHasseOrderFinset`,
  `PaperLib.AddValuation.polyLevel_le_coe_iff`, `PaperLib.AddValuation.polyLevel_lt_coe_iff`,
  `PaperLib.AddValuation.hasseDeriv_val_gt_of_polyLevel_lt_polyLevel`: slope inequality and level
  characterizations.
* `PaperLib.AddValuation.polyLevel_C_mul`, `PaperLib.AddValuation.maxHasseOrderFinset_C_mul`,
  `PaperLib.AddValuation.maxHasseOrderSet_C_mul`, `PaperLib.AddValuation.maxHasseOrder_C_mul`:
  invariance under nonzero scalar multiplication.
* `PaperLib.AddValuation.polyLevel_mul`, `PaperLib.AddValuation.polyLevel_pow`,
  `PaperLib.AddValuation.maxHasseOrder_mul`, `PaperLib.AddValuation.maxHasseOrder_pow`:
  multiplicativity of `polyLevel` and the three-way formula for `maxHasseOrder` of products/powers.
* `PaperLib.AddValuation.IsAbstractKeyPolynomial.irreducible`: every abstract key polynomial is
  irreducible in `K[X]`.
* `PaperLib.AddValuation.isAbstractKeyPolynomial_of_monic_of_natDegree_eq_one`,
  `PaperLib.AddValuation.isAbstractKeyPolynomial_X_add_C`: degree-one abstract key polynomials.

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  40 (1936), 363–395, DOI: `10.1090/s0002-9947-1936-1501879-8`.
* N. Bourbaki, *Commutative Algebra. Chapters 1–7*, Springer-Verlag, Berlin (1989),
  ISBN `3-540-19371-5`.
* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. 359 (2007), 3439–3481,
  DOI: `10.1090/s0002-9947-07-04184-0`.
* J. Novacoski and M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra
  495 (2018), 199–219, DOI: `10.1016/j.jalgebra.2017.11.006`.

## Tags

additive valuation, Hasse-Schmidt derivative, polynomial level, abstract key polynomial,
irreducibility
-/

open scoped Polynomial

public section

namespace PaperLib.AddValuation

open _root_.AddValuation (toValuation mem_supp_iff top_iff ne_top_iff)
open _root_.Polynomial (C X C_ne_zero C_1 monic_X monic_X_add_C natDegree_zero natDegree_C
  natDegree_C_mul natDegree_mul natDegree_pow natDegree_X natDegree_X_add_C
  natDegree_eq_zero_of_isUnit isUnit_iff_degree_eq_zero degree_eq_natDegree
  leadingCoeff_ne_zero smul_eq_C_mul hasseDeriv_eq_zero_of_lt_natDegree
  hasseDeriv_natDegree_eq_C hasseDeriv_mul)
open PaperLib.Polynomial (gaussTrailAddValuation supp_gaussTrailAddValuation)

/-! ### 1. Hasse--Schmidt slopes and polynomial level -/

section Level

variable {K : Type*} [Field K]

section ExplicitVal

variable (ν : AddValuation K[X] (WithTop ℝ))

/-- The `b`-th Hasse--Schmidt slope `(ν f - ν (f.hasseDeriv b)) / b` of `f`, returning `⊥`
(`-∞`) when `b = 0`, `ν f = ⊤`, or `ν (f.hasseDeriv b) = ⊤`. -/
@[expose] noncomputable def hasseSlope (f : K[X]) (b : ℕ) : WithBot ℝ :=
  if b = 0 ∨ ν f = ⊤ ∨ ν (f.hasseDeriv b) = ⊤ then ⊥
  else (((valReal ν f - valReal ν (f.hasseDeriv b)) / (b : ℝ) : ℝ) : WithBot ℝ)

/-- Definitional unfolding of `PaperLib.AddValuation.hasseSlope`. -/
theorem hasseSlope_def (f : K[X]) (b : ℕ) :
    hasseSlope ν f b =
      if b = 0 ∨ ν f = ⊤ ∨ ν (f.hasseDeriv b) = ⊤ then ⊥
      else (((valReal ν f - valReal ν (f.hasseDeriv b)) / (b : ℝ) : ℝ) : WithBot ℝ) := rfl

/-- The `0`-th Hasse--Schmidt slope of any polynomial is `⊥`. -/
@[simp, grind =]
theorem hasseSlope_zero_order (f : K[X]) : hasseSlope ν f 0 = ⊥ := by simp [hasseSlope_def]

/-- Every Hasse--Schmidt slope of the zero polynomial is `⊥`. -/
@[simp, grind =]
theorem hasseSlope_zero_poly (b : ℕ) : hasseSlope ν 0 b = ⊥ := by simp [hasseSlope_def]

/-- For orders strictly exceeding `f.natDegree`, the Hasse derivative vanishes and the slope is
`⊥`. -/
theorem hasseSlope_eq_bot_of_natDegree_lt {f : K[X]} {b : ℕ} (hb : f.natDegree < b) :
    hasseSlope ν f b = ⊥ := by
  rw [hasseSlope_def, hasseDeriv_eq_zero_of_lt_natDegree f b hb, ν.map_zero]; simp

/-- Explicit formula for `hasseSlope` when `0 < b` and `ν f`, `ν (f.hasseDeriv b)` are finite. -/
theorem hasseSlope_of_ne_top {f : K[X]} {b : ℕ} (hb : 0 < b) (hf : ν f ≠ ⊤)
    (hd : ν (f.hasseDeriv b) ≠ ⊤) :
    hasseSlope ν f b =
      (((valReal ν f - valReal ν (f.hasseDeriv b)) / (b : ℝ) : ℝ) : WithBot ℝ) := by
  rw [hasseSlope_def, ite_eq_right]; push Not; exact ⟨hb.ne', hf, hd⟩

/-- The Hasse--Schmidt level `max_{b ≥ 1} (ν f - ν (f.hasseDeriv b)) / b` of `f`, valued in
`WithBot ℝ` (taking `⊥` on constants and `0`). -/
@[expose] noncomputable def polyLevel (f : K[X]) : WithBot ℝ :=
  (Finset.Icc 1 f.natDegree).sup (hasseSlope ν f)

/-- Definitional unfolding of `PaperLib.AddValuation.polyLevel`. -/
theorem polyLevel_def (f : K[X]) :
    polyLevel ν f = (Finset.Icc 1 f.natDegree).sup (hasseSlope ν f) := rfl

/-- Real extraction of `polyLevel ν f`, returning `0` when the level is `⊥` and the underlying
real number otherwise. -/
@[expose] noncomputable def polyLevelReal (f : K[X]) : ℝ := (polyLevel ν f).unbotD 0

/-- Definitional unfolding of `PaperLib.AddValuation.polyLevelReal`. -/
theorem polyLevelReal_def (f : K[X]) : polyLevelReal ν f = (polyLevel ν f).unbotD 0 := rfl

/-- Every degree-zero polynomial has Hasse--Schmidt level `⊥`. -/
@[simp, grind =]
theorem polyLevel_eq_bot_of_natDegree_eq_zero {f : K[X]} (hf : f.natDegree = 0) :
    polyLevel ν f = ⊥ := by simp [polyLevel_def, hf]

/-- The zero polynomial has Hasse--Schmidt level `⊥`. -/
@[simp, grind =]
theorem polyLevel_zero : polyLevel ν 0 = ⊥ :=
  polyLevel_eq_bot_of_natDegree_eq_zero ν natDegree_zero

/-- Every constant polynomial has Hasse--Schmidt level `⊥`. -/
@[grind =]
theorem polyLevel_C (c : K) : polyLevel ν (C c) = ⊥ :=
  polyLevel_eq_bot_of_natDegree_eq_zero ν (natDegree_C c)

/-- Every positive-order Hasse--Schmidt slope of `f` is bounded above by `polyLevel ν f`. -/
theorem le_polyLevel_of_pos {f : K[X]} {b : ℕ} (hb : 0 < b) :
    hasseSlope ν f b ≤ polyLevel ν f := by
  by_cases hle : b ≤ f.natDegree
  · exact Finset.le_sup (f := hasseSlope ν f) (Finset.mem_Icc.mpr ⟨hb, hle⟩)
  · rw [hasseSlope_eq_bot_of_natDegree_lt ν (not_le.mp hle)]; exact bot_le

/-- `polyLevel ν f ≤ x` iff every positive-order Hasse--Schmidt slope of `f` is at most `x`. -/
theorem polyLevel_le_iff {f : K[X]} {x : WithBot ℝ} :
    polyLevel ν f ≤ x ↔ ∀ b : ℕ, 0 < b → hasseSlope ν f b ≤ x :=
  ⟨fun h _ hb ↦ (le_polyLevel_of_pos ν hb).trans h,
    fun h ↦ Finset.sup_le fun b hb ↦ h b (Finset.mem_Icc.mp hb).1⟩

/-- `polyLevel ν f` equals the supremum of `hasseSlope ν f b` over all `b : {b : ℕ // 0 < b}`. -/
theorem polyLevel_eq_iSup (f : K[X]) :
    polyLevel ν f = ⨆ b : {b : ℕ // 0 < b}, hasseSlope ν f b.1 := by
  have hbdd : BddAbove (Set.range fun b : {b : ℕ // 0 < b} ↦ hasseSlope ν f b.1) :=
    ⟨polyLevel ν f, by rintro _ ⟨b, rfl⟩; exact le_polyLevel_of_pos ν b.2⟩
  refine le_antisymm ?_ (ciSup_le fun b ↦ le_polyLevel_of_pos ν b.2)
  rw [polyLevel_le_iff]; exact fun b hb ↦ le_ciSup hbdd ⟨b, hb⟩

/-- The finite set of orders in `{1, ..., f.natDegree}` attaining `polyLevel ν f`. -/
@[expose] noncomputable def maxHasseOrderFinset (f : K[X]) : Finset ℕ :=
  (Finset.Icc 1 f.natDegree).filter (fun b ↦ hasseSlope ν f b = polyLevel ν f)

/-- Definitional unfolding of `PaperLib.AddValuation.maxHasseOrderFinset`. -/
theorem maxHasseOrderFinset_def (f : K[X]) :
    maxHasseOrderFinset ν f =
      (Finset.Icc 1 f.natDegree).filter (fun b ↦ hasseSlope ν f b = polyLevel ν f) := rfl

/-- The set of positive Hasse derivative orders attaining a finite level `polyLevel ν f ≠ ⊥`,
evaluating to `∅` on constants and zero. -/
@[expose] def maxHasseOrderSet (f : K[X]) : Set ℕ :=
  {b : ℕ | 0 < b ∧ hasseSlope ν f b = polyLevel ν f ∧ polyLevel ν f ≠ ⊥}

/-- Definitional unfolding of `PaperLib.AddValuation.maxHasseOrderSet`. -/
theorem maxHasseOrderSet_def (f : K[X]) :
    maxHasseOrderSet ν f =
      {b : ℕ | 0 < b ∧ hasseSlope ν f b = polyLevel ν f ∧ polyLevel ν f ≠ ⊥} := rfl

/-- Membership characterization for `PaperLib.AddValuation.maxHasseOrderSet`. -/
@[grind =]
theorem mem_maxHasseOrderSet_iff (f : K[X]) (b : ℕ) :
    b ∈ maxHasseOrderSet ν f ↔
      0 < b ∧ hasseSlope ν f b = polyLevel ν f ∧ polyLevel ν f ≠ ⊥ := Iff.rfl

/-- The largest order attaining the Hasse--Schmidt level of `f` (or `0` when
`maxHasseOrderFinset ν f` is empty). -/
@[expose] noncomputable def maxHasseOrder (f : K[X]) : ℕ := (maxHasseOrderFinset ν f).sup id

/-- Definitional unfolding of `PaperLib.AddValuation.maxHasseOrder`. -/
theorem maxHasseOrder_def (f : K[X]) :
    maxHasseOrder ν f = (maxHasseOrderFinset ν f).sup id := rfl

/-- The maximizing order finset of a degree-zero polynomial is empty. -/
@[simp, grind =]
theorem maxHasseOrderFinset_eq_empty_of_natDegree_eq_zero {f : K[X]} (hf : f.natDegree = 0) :
    maxHasseOrderFinset ν f = ∅ := by simp [maxHasseOrderFinset_def, hf]

/-- The maximizing order set of a degree-zero polynomial is empty. -/
@[simp, grind =]
theorem maxHasseOrderSet_eq_empty_of_natDegree_eq_zero {f : K[X]} (hf : f.natDegree = 0) :
    maxHasseOrderSet ν f = ∅ := by
  ext b; simp [mem_maxHasseOrderSet_iff, polyLevel_eq_bot_of_natDegree_eq_zero ν hf]

/-- The largest maximizing order of a degree-zero polynomial is `0`. -/
@[simp, grind =]
theorem maxHasseOrder_eq_zero_of_natDegree_eq_zero {f : K[X]} (hf : f.natDegree = 0) :
    maxHasseOrder ν f = 0 := by
  simp [maxHasseOrder_def, maxHasseOrderFinset_eq_empty_of_natDegree_eq_zero ν hf]

/-- For a nonconstant polynomial, `maxHasseOrderFinset ν f` is nonempty. -/
theorem maxHasseOrderFinset_nonempty {f : K[X]} (hf : 0 < f.natDegree) :
    (maxHasseOrderFinset ν f).Nonempty := by
  obtain ⟨b, hb_mem, hb_eq⟩ :=
    Finset.exists_mem_eq_sup _ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hf⟩⟩ (hasseSlope ν f)
  exact ⟨b, Finset.mem_filter.mpr ⟨hb_mem, hb_eq.symm⟩⟩

/-- For a nonconstant polynomial, `maxHasseOrder ν f` attains the level `polyLevel ν f`. -/
theorem maxHasseOrder_mem {f : K[X]} (hf : 0 < f.natDegree) :
    maxHasseOrder ν f ∈ maxHasseOrderFinset ν f := by
  obtain ⟨b, hb_mem, hb_eq⟩ :=
    Finset.exists_mem_eq_sup _ (maxHasseOrderFinset_nonempty ν hf) id
  rwa [maxHasseOrder_def, hb_eq]

/-- Every maximizing Hasse order is at most `maxHasseOrder ν f`. -/
theorem le_maxHasseOrder {f : K[X]} {b : ℕ} (hb : b ∈ maxHasseOrderFinset ν f) :
    b ≤ maxHasseOrder ν f := Finset.le_sup (f := id) hb

/-- The largest maximizing order never exceeds `f.natDegree`. -/
theorem maxHasseOrder_le_natDegree (f : K[X]) : maxHasseOrder ν f ≤ f.natDegree :=
  Finset.sup_le fun _ hb ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2

end ExplicitVal

/-! ### 2. Fundamental slope inequalities and maximizing Hasse orders -/

section DomainVal

variable {ν : AddValuation K[X] (WithTop ℝ)}

/-- Explicit formula for `hasseSlope` under `ν.supp = ⊥` when `0 < b`, `f ≠ 0`, and
`f.hasseDeriv b ≠ 0`. -/
theorem hasseSlope_of_ne_zero (hν : ν.supp = ⊥) {f : K[X]} {b : ℕ} (hb : 0 < b) (hf : f ≠ 0)
    (hd : f.hasseDeriv b ≠ 0) :
    hasseSlope ν f b =
      (((valReal ν f - valReal ν (f.hasseDeriv b)) / (b : ℝ) : ℝ) : WithBot ℝ) :=
  hasseSlope_of_ne_top ν hb ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr hf)
    ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr hd)

/-- Equivalence between `hasseSlope ν f b ≤ c` and the lower bound
`ν f - b * c ≤ ν (f.hasseDeriv b)` for `0 < b` and nonzero `f`. -/
theorem hasseSlope_le_coe_iff (hν : ν.supp = ⊥) {f : K[X]} {b : ℕ} (hb : 0 < b) (hf : f ≠ 0)
    (c : ℝ) :
    hasseSlope ν f b ≤ (c : WithBot ℝ) ↔
      ((valReal ν f - (b : ℝ) * c : ℝ) : WithTop ℝ) ≤ ν (f.hasseDeriv b) := by
  by_cases hd : f.hasseDeriv b = 0
  · rw [hasseSlope_def, hd, ν.map_zero]; simp
  · rw [hasseSlope_of_ne_zero hν hb hf hd, WithBot.coe_le_coe, ← coe_valReal_of_ne_zero hν hd,
      WithTop.coe_le_coe, div_le_iff₀ (Nat.cast_pos.mpr hb)]
    constructor <;> intro h <;> linarith

/-- Equivalence between `hasseSlope ν f b < c` and the strict lower bound
`ν f - b * c < ν (f.hasseDeriv b)` for `0 < b` and nonzero `f`. -/
theorem hasseSlope_lt_coe_iff (hν : ν.supp = ⊥) {f : K[X]} {b : ℕ} (hb : 0 < b) (hf : f ≠ 0)
    (c : ℝ) :
    hasseSlope ν f b < (c : WithBot ℝ) ↔
      ((valReal ν f - (b : ℝ) * c : ℝ) : WithTop ℝ) < ν (f.hasseDeriv b) := by
  by_cases hd : f.hasseDeriv b = 0
  · rw [hasseSlope_def, hd, ν.map_zero]
    exact ⟨fun _ ↦ WithTop.coe_lt_top _, fun _ ↦ by simp [WithBot.bot_lt_coe]⟩
  · rw [hasseSlope_of_ne_zero hν hb hf hd, WithBot.coe_lt_coe, ← coe_valReal_of_ne_zero hν hd,
      WithTop.coe_lt_coe, div_lt_iff₀ (Nat.cast_pos.mpr hb)]
    constructor <;> intro h <;> linarith

/-- Equivalence between `hasseSlope ν f b = c` and `ν (f.hasseDeriv b) = ν f - b * c` for
`0 < b` and nonzero `f`. -/
theorem hasseSlope_eq_coe_iff (hν : ν.supp = ⊥) {f : K[X]} {b : ℕ} (hb : 0 < b) (hf : f ≠ 0)
    (c : ℝ) :
    hasseSlope ν f b = (c : WithBot ℝ) ↔
      ν (f.hasseDeriv b) = ((valReal ν f - (b : ℝ) * c : ℝ) : WithTop ℝ) := by
  by_cases hd : f.hasseDeriv b = 0
  · rw [hasseSlope_def, hd, ν.map_zero, ite_eq_left (Or.inr (Or.inr rfl))]
    exact ⟨fun h ↦ absurd h WithBot.bot_ne_coe, fun h ↦ absurd h WithTop.top_ne_coe⟩
  · rw [hasseSlope_of_ne_zero hν hb hf hd, WithBot.coe_eq_coe, ← coe_valReal_of_ne_zero hν hd,
      WithTop.coe_eq_coe, div_eq_iff (Nat.cast_pos.mpr hb).ne']
    constructor <;> intro h <;> linarith

/-- Hasse--Schmidt slopes are invariant under nonzero scalar multiplication. -/
@[simp]
theorem hasseSlope_C_mul (hν : ν.supp = ⊥) {c : K} (hc : c ≠ 0) (f : K[X]) (b : ℕ) :
    hasseSlope ν (C c * f) b = hasseSlope ν f b := by
  have hCc : C c ≠ 0 := C_ne_zero.mpr hc
  have hderiv : (C c * f).hasseDeriv b = C c * f.hasseDeriv b := by
    rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  by_cases hb : b = 0; · subst hb; simp
  by_cases hf : f = 0; · subst hf; simp
  by_cases hd : f.hasseDeriv b = 0
  · rw [hasseSlope_def, hasseSlope_def, hderiv, hd, mul_zero, ν.map_zero]; simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    rw [hasseSlope_of_ne_zero hν hb_pos (mul_ne_zero hCc hf) (hderiv ▸ mul_ne_zero hCc hd),
      hasseSlope_of_ne_zero hν hb_pos hf hd, hderiv, valReal_mul hν hCc hf, valReal_mul hν hCc hd]
    congr 1; ring

/-- Every nonconstant polynomial has finite (non-`⊥`) level when `ν.supp = ⊥`. -/
theorem polyLevel_ne_bot (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) :
    polyLevel ν f ≠ ⊥ := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  have htop : f.hasseDeriv f.natDegree ≠ 0 := by
    rw [hasseDeriv_natDegree_eq_C]
    exact C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf0)
  have hsl : hasseSlope ν f f.natDegree ≠ ⊥ := by
    rw [hasseSlope_of_ne_zero hν hf hf0 htop]; exact WithBot.coe_ne_bot
  exact fun hbot ↦ hsl (le_bot_iff.mp (hbot ▸ le_polyLevel_of_pos ν hf))

/-- Every nonconstant polynomial has strictly larger-than-`⊥` level when `ν.supp = ⊥`. -/
theorem bot_lt_polyLevel (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) :
    ⊥ < polyLevel ν f := bot_lt_iff_ne_bot.mpr (polyLevel_ne_bot hν hf)

/-- Coercing `polyLevelReal ν f` back to `WithBot ℝ` recovers `polyLevel ν f` for nonconstant
`f`. -/
@[simp]
theorem coe_polyLevelReal (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) :
    (polyLevelReal ν f : WithBot ℝ) = polyLevel ν f := by
  rw [polyLevelReal_def]
  cases h : polyLevel ν f with
  | bot => exact absurd h (polyLevel_ne_bot hν hf)
  | coe r => simp [WithBot.unbotD_coe]

/-- The Hasse--Schmidt level is invariant under nonzero scalar multiplication. -/
@[simp]
theorem polyLevel_C_mul (hν : ν.supp = ⊥) {c : K} (hc : c ≠ 0) (f : K[X]) :
    polyLevel ν (C c * f) = polyLevel ν f := by
  refine le_antisymm ?_ ?_ <;> rw [polyLevel_le_iff] <;> intro _ hb
  · rw [hasseSlope_C_mul hν hc]; exact le_polyLevel_of_pos ν hb
  · rw [← hasseSlope_C_mul hν hc]; exact le_polyLevel_of_pos ν hb

/-- Real-extracted Hasse--Schmidt level is invariant under nonzero scalar multiplication. -/
@[simp]
theorem polyLevelReal_C_mul (hν : ν.supp = ⊥) {c : K} (hc : c ≠ 0) (f : K[X]) :
    polyLevelReal ν (C c * f) = polyLevelReal ν f := by
  simp [polyLevelReal_def, polyLevel_C_mul hν hc]

/-- For nonconstant polynomials, `polyLevelReal` preserves nonstrict inequalities. -/
theorem polyLevelReal_le_iff (hν : ν.supp = ⊥) {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) :
    polyLevelReal ν f ≤ polyLevelReal ν g ↔ polyLevel ν f ≤ polyLevel ν g := by
  rw [← coe_polyLevelReal hν hf, ← coe_polyLevelReal hν hg, WithBot.coe_le_coe]

/-- For nonconstant polynomials, `polyLevelReal` preserves strict inequalities. -/
theorem polyLevelReal_lt_iff (hν : ν.supp = ⊥) {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) :
    polyLevelReal ν f < polyLevelReal ν g ↔ polyLevel ν f < polyLevel ν g := by
  rw [← coe_polyLevelReal hν hf, ← coe_polyLevelReal hν hg, WithBot.coe_lt_coe]

/-- **Slope inequality from an upper bound on level**: if `f ≠ 0` and `polyLevel ν f ≤ c`, then
`ν (f.hasseDeriv b) ≥ ν f - b * c` for every `b ≥ 0`. -/
theorem hasseDeriv_val_ge_of_polyLevel_le (hν : ν.supp = ⊥) {f : K[X]} (hf : f ≠ 0) {c : ℝ}
    (hc : polyLevel ν f ≤ (c : WithBot ℝ)) (b : ℕ) :
    ((valReal ν f - (b : ℝ) * c : ℝ) : WithTop ℝ) ≤ ν (f.hasseDeriv b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [coe_valReal_of_ne_zero hν hf]
  · exact (hasseSlope_le_coe_iff hν hb hf c).mp ((le_polyLevel_of_pos ν hb).trans hc)

/-- **Fundamental slope inequality**: for nonconstant `f` under `ν.supp = ⊥` and any `b ≥ 0`,
`ν (f.hasseDeriv b) ≥ ν f - b * polyLevelReal ν f`. -/
theorem hasseDeriv_val_ge (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) (b : ℕ) :
    ((valReal ν f - (b : ℝ) * polyLevelReal ν f : ℝ) : WithTop ℝ) ≤ ν (f.hasseDeriv b) :=
  hasseDeriv_val_ge_of_polyLevel_le hν (fun h ↦ by simp [h] at hf)
    (coe_polyLevelReal hν hf).symm.le b

/-- For nonzero `f` and `γ : ℝ`, `polyLevel ν f ≤ γ` iff
`ν (f.hasseDeriv b) ≥ ν f - b * γ` for all `b ≥ 1`. -/
theorem polyLevel_le_coe_iff (hν : ν.supp = ⊥) {f : K[X]} (hf : f ≠ 0) (γ : ℝ) :
    polyLevel ν f ≤ (γ : WithBot ℝ) ↔
      ∀ b : ℕ, 0 < b → ((valReal ν f - (b : ℝ) * γ : ℝ) : WithTop ℝ) ≤ ν (f.hasseDeriv b) := by
  rw [polyLevel_le_iff]; exact forall₂_congr fun _ hb ↦ hasseSlope_le_coe_iff hν hb hf γ

/-- For nonzero `f` and `γ : ℝ`, `polyLevel ν f ≤ γ` iff
`ν (f.hasseDeriv b) ≥ ν f - b * γ` for all `b : ℕ`. -/
theorem polyLevel_le_coe_iff_forall (hν : ν.supp = ⊥) {f : K[X]} (hf : f ≠ 0) (γ : ℝ) :
    polyLevel ν f ≤ (γ : WithBot ℝ) ↔
      ∀ b : ℕ, ((valReal ν f - (b : ℝ) * γ : ℝ) : WithTop ℝ) ≤ ν (f.hasseDeriv b) :=
  ⟨fun h b ↦ hasseDeriv_val_ge_of_polyLevel_le hν hf h b,
    fun h ↦ (polyLevel_le_coe_iff hν hf γ).mpr fun b _ ↦ h b⟩

/-- **Strict slope inequality from a strict level bound**: if `f ≠ 0` and `polyLevel ν f < c`, then
`ν (f.hasseDeriv b) > ν f - b * c` for every `b ≥ 1`. -/
theorem hasseDeriv_val_gt_of_polyLevel_lt (hν : ν.supp = ⊥) {f : K[X]} (hf : f ≠ 0) {c : ℝ}
    (hc : polyLevel ν f < (c : WithBot ℝ)) {b : ℕ} (hb : 0 < b) :
    ((valReal ν f - (b : ℝ) * c : ℝ) : WithTop ℝ) < ν (f.hasseDeriv b) :=
  (hasseSlope_lt_coe_iff hν hb hf c).mp ((le_polyLevel_of_pos ν hb).trans_lt hc)

/-- **Strict slope inequality between polynomial levels**: if `f ≠ 0`, `0 < g.natDegree`, and
`polyLevel ν f < polyLevel ν g`, then `ν (f.hasseDeriv b) > ν f - b * polyLevelReal ν g` for
every `b ≥ 1`. -/
theorem hasseDeriv_val_gt_of_polyLevel_lt_polyLevel (hν : ν.supp = ⊥) {f g : K[X]} (hf : f ≠ 0)
    (hg : 0 < g.natDegree) (hfg : polyLevel ν f < polyLevel ν g) {b : ℕ} (hb : 0 < b) :
    ((valReal ν f - (b : ℝ) * polyLevelReal ν g : ℝ) : WithTop ℝ) < ν (f.hasseDeriv b) :=
  hasseDeriv_val_gt_of_polyLevel_lt hν hf (by rwa [coe_polyLevelReal hν hg]) hb

/-- For a nonconstant polynomial under `ν.supp = ⊥`, `maxHasseOrderFinset ν f` coincides with
`maxHasseOrderSet ν f`. -/
theorem coe_maxHasseOrderFinset (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) :
    (maxHasseOrderFinset ν f : Set ℕ) = maxHasseOrderSet ν f := by
  ext b; have hne := polyLevel_ne_bot hν hf
  simp only [Finset.mem_coe, maxHasseOrderFinset_def, Finset.mem_filter, Finset.mem_Icc,
    mem_maxHasseOrderSet_iff]
  refine ⟨fun ⟨⟨hb, _⟩, heq⟩ ↦ ⟨hb, heq, hne⟩, fun ⟨hb, heq, _⟩ ↦ ⟨⟨hb, ?_⟩, heq⟩⟩
  by_contra hgt
  exact hne (heq.symm.trans (hasseSlope_eq_bot_of_natDegree_lt ν (not_le.mp hgt)))

/-- Under `ν.supp = ⊥`, `maxHasseOrderFinset ν f` coincides with `maxHasseOrderSet ν f` for all
`f`. -/
theorem coe_maxHasseOrderFinset_of_supp_eq_bot (hν : ν.supp = ⊥) (f : K[X]) :
    (maxHasseOrderFinset ν f : Set ℕ) = maxHasseOrderSet ν f := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · simp [maxHasseOrderFinset_eq_empty_of_natDegree_eq_zero ν h0,
      maxHasseOrderSet_eq_empty_of_natDegree_eq_zero ν h0]
  · exact coe_maxHasseOrderFinset hν hpos

/-- Membership characterization for `maxHasseOrderFinset` of a nonconstant polynomial. -/
theorem mem_maxHasseOrderFinset_iff (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) {b : ℕ} :
    b ∈ maxHasseOrderFinset ν f ↔
      0 < b ∧ ν (f.hasseDeriv b) =
        ((valReal ν f - (b : ℝ) * polyLevelReal ν f : ℝ) : WithTop ℝ) := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  rw [← Finset.mem_coe, coe_maxHasseOrderFinset hν hf, mem_maxHasseOrderSet_iff]
  refine ⟨fun ⟨hb, heq, _⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, heq⟩ ↦ ⟨hb, ?_, polyLevel_ne_bot hν hf⟩⟩
  · rw [← coe_polyLevelReal hν hf] at heq
    exact (hasseSlope_eq_coe_iff hν hb hf0 (polyLevelReal ν f)).mp heq
  · rw [← coe_polyLevelReal hν hf]
    exact (hasseSlope_eq_coe_iff hν hb hf0 (polyLevelReal ν f)).mpr heq

/-- For nonconstant `f` and `0 < b`, equality holds in the slope inequality iff
`b ∈ maxHasseOrderFinset ν f`. -/
theorem hasseDeriv_val_eq_iff_mem_maxHasseOrderFinset (hν : ν.supp = ⊥) {f : K[X]}
    (hf : 0 < f.natDegree) {b : ℕ} (hb : 0 < b) :
    ν (f.hasseDeriv b) = ((valReal ν f - (b : ℝ) * polyLevelReal ν f : ℝ) : WithTop ℝ) ↔
      b ∈ maxHasseOrderFinset ν f := by
  rw [mem_maxHasseOrderFinset_iff hν hf, and_iff_right hb]

/-- For nonconstant `f` and `0 < b`, equality holds in the slope inequality iff
`b ∈ maxHasseOrderSet ν f`. -/
theorem hasseDeriv_val_eq_iff_mem_maxHasseOrderSet (hν : ν.supp = ⊥) {f : K[X]}
    (hf : 0 < f.natDegree) {b : ℕ} (hb : 0 < b) :
    ν (f.hasseDeriv b) = ((valReal ν f - (b : ℝ) * polyLevelReal ν f : ℝ) : WithTop ℝ) ↔
      b ∈ maxHasseOrderSet ν f := by
  rw [← coe_maxHasseOrderFinset hν hf, Finset.mem_coe,
    hasseDeriv_val_eq_iff_mem_maxHasseOrderFinset hν hf hb]

/-- The maximizing order finset is invariant under nonzero scalar multiplication. -/
@[simp]
theorem maxHasseOrderFinset_C_mul (hν : ν.supp = ⊥) {c : K} (hc : c ≠ 0) (f : K[X]) :
    maxHasseOrderFinset ν (C c * f) = maxHasseOrderFinset ν f := by
  simp [maxHasseOrderFinset_def, natDegree_C_mul hc, hasseSlope_C_mul hν hc,
    polyLevel_C_mul hν hc]

/-- The maximizing order set is invariant under nonzero scalar multiplication. -/
@[simp]
theorem maxHasseOrderSet_C_mul (hν : ν.supp = ⊥) {c : K} (hc : c ≠ 0) (f : K[X]) :
    maxHasseOrderSet ν (C c * f) = maxHasseOrderSet ν f := by
  ext b; simp [mem_maxHasseOrderSet_iff, hasseSlope_C_mul hν hc, polyLevel_C_mul hν hc]

/-- The largest maximizing order is invariant under nonzero scalar multiplication. -/
@[simp]
theorem maxHasseOrder_C_mul (hν : ν.supp = ⊥) {c : K} (hc : c ≠ 0) (f : K[X]) :
    maxHasseOrder ν (C c * f) = maxHasseOrder ν f := by
  simp [maxHasseOrder_def, maxHasseOrderFinset_C_mul hν hc]

/-- For a nonconstant polynomial under a domain valuation, `0 < maxHasseOrder ν f`. -/
theorem maxHasseOrder_pos (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) :
    0 < maxHasseOrder ν f :=
  ((mem_maxHasseOrderFinset_iff hν hf).mp (maxHasseOrder_mem ν hf)).1

/-- For nonzero `f` and `γ : ℝ`, `polyLevel ν f < γ` iff
`ν (f.hasseDeriv b) > ν f - b * γ` for all `b ≥ 1`. -/
theorem polyLevel_lt_coe_iff (hν : ν.supp = ⊥) {f : K[X]} (hf : f ≠ 0) (γ : ℝ) :
    polyLevel ν f < (γ : WithBot ℝ) ↔
      ∀ b : ℕ, 0 < b → ((valReal ν f - (b : ℝ) * γ : ℝ) : WithTop ℝ) < ν (f.hasseDeriv b) := by
  refine ⟨fun h _ hb ↦ hasseDeriv_val_gt_of_polyLevel_lt hν hf h hb, fun hall ↦ ?_⟩
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [polyLevel_eq_bot_of_natDegree_eq_zero ν h0]; exact WithBot.bot_lt_coe γ
  · have hslope : hasseSlope ν f (maxHasseOrder ν f) = polyLevel ν f :=
      (Finset.mem_filter.mp (maxHasseOrder_mem ν hpos)).2
    rw [← hslope, hasseSlope_lt_coe_iff hν (maxHasseOrder_pos hν hpos) hf γ]
    exact hall (maxHasseOrder ν f) (maxHasseOrder_pos hν hpos)

/-- Beyond the largest maximizing order `maxHasseOrder ν f`, the slope inequality is strict. -/
theorem hasseDeriv_val_gt_of_maxHasseOrder_lt (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree)
    {b : ℕ} (hb : maxHasseOrder ν f < b) :
    ((valReal ν f - (b : ℝ) * polyLevelReal ν f : ℝ) : WithTop ℝ) < ν (f.hasseDeriv b) := by
  refine lt_of_le_of_ne (hasseDeriv_val_ge hν hf b) fun heq ↦ hb.not_ge <|
    le_maxHasseOrder ν ((mem_maxHasseOrderFinset_iff hν hf).mpr ⟨Nat.zero_lt_of_lt hb, heq.symm⟩)

/-! ### 3. Multiplicativity of the level and maximal Hasse order -/

private lemma exists_max_attaining_order (hν : ν.supp = ⊥) {p : K[X]} (hp : p ≠ 0) {ε : ℝ}
    (hε : polyLevel ν p ≤ (ε : WithBot ℝ)) :
    ∃ b : ℕ, (polyLevel ν p = (ε : WithBot ℝ) → 0 < b) ∧
      ν (p.hasseDeriv b) = ((valReal ν p - (b : ℝ) * ε : ℝ) : WithTop ℝ) ∧
      (∀ k : ℕ, b < k → ((valReal ν p - (k : ℝ) * ε : ℝ) : WithTop ℝ) < ν (p.hasseDeriv k)) := by
  by_cases heq : polyLevel ν p = (ε : WithBot ℝ)
  · have hdeg : 0 < p.natDegree := by
      by_contra h0
      rw [polyLevel_eq_bot_of_natDegree_eq_zero ν (Nat.eq_zero_of_not_pos h0)] at heq
      exact WithBot.bot_ne_coe heq
    have hreal : polyLevelReal ν p = ε := by
      rw [← WithBot.coe_eq_coe, coe_polyLevelReal hν hdeg, heq]
    refine ⟨maxHasseOrder ν p, fun _ ↦ maxHasseOrder_pos hν hdeg, ?_, fun k hk ↦ ?_⟩
    · rw [← hreal]; exact ((mem_maxHasseOrderFinset_iff hν hdeg).mp (maxHasseOrder_mem ν hdeg)).2
    · rw [← hreal]; exact hasseDeriv_val_gt_of_maxHasseOrder_lt hν hdeg hk
  · exact ⟨0, fun h ↦ absurd h heq, by simp [coe_valReal_of_ne_zero hν hp],
      fun k hk ↦ hasseDeriv_val_gt_of_polyLevel_lt hν hp (lt_of_le_of_ne hε heq) hk⟩

private lemma hasseDeriv_mul_term_gt (hν : ν.supp = ⊥) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    {ε : ℝ} (hf_le : polyLevel ν f ≤ (ε : WithBot ℝ)) (hg_le : polyLevel ν g ≤ (ε : WithBot ℝ))
    {b₁ b₂ i j b : ℕ} (hij : i + j = b) (hcase : b₁ < i ∨ b₂ < j)
    (hb₁_gt : ∀ k : ℕ, b₁ < k →
      ((valReal ν f - (k : ℝ) * ε : ℝ) : WithTop ℝ) < ν (f.hasseDeriv k))
    (hb₂_gt : ∀ k : ℕ, b₂ < k →
      ((valReal ν g - (k : ℝ) * ε : ℝ) : WithTop ℝ) < ν (g.hasseDeriv k)) :
    ((valReal ν (f * g) - (b : ℝ) * ε : ℝ) : WithTop ℝ) <
      ν (f.hasseDeriv i * g.hasseDeriv j) := by
  have hcast : (i : ℝ) + (j : ℝ) = (b : ℝ) := by exact_mod_cast hij
  have hreal : valReal ν (f * g) - (b : ℝ) * ε =
      (valReal ν f - (i : ℝ) * ε) + (valReal ν g - (j : ℝ) * ε) := by
    rw [valReal_mul hν hf hg, ← hcast]; ring
  rw [hreal, WithTop.coe_add, ν.map_mul]
  rcases hcase with hlt1 | hlt2
  · exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top (hb₁_gt i hlt1)
      (hasseDeriv_val_ge_of_polyLevel_le hν hg hg_le j)
  · exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top
      (hasseDeriv_val_ge_of_polyLevel_le hν hf hf_le i) (hb₂_gt j hlt2)

private lemma hasseDeriv_mul_val_eq_of_max_attaining (hν : ν.supp = ⊥) {f g : K[X]} (hf : f ≠ 0)
    (hg : g ≠ 0) {ε : ℝ} (hf_le : polyLevel ν f ≤ (ε : WithBot ℝ))
    (hg_le : polyLevel ν g ≤ (ε : WithBot ℝ)) {b₁ b₂ : ℕ}
    (hb₁_eq : ν (f.hasseDeriv b₁) = ((valReal ν f - (b₁ : ℝ) * ε : ℝ) : WithTop ℝ))
    (hb₁_gt : ∀ k : ℕ, b₁ < k →
      ((valReal ν f - (k : ℝ) * ε : ℝ) : WithTop ℝ) < ν (f.hasseDeriv k))
    (hb₂_eq : ν (g.hasseDeriv b₂) = ((valReal ν g - (b₂ : ℝ) * ε : ℝ) : WithTop ℝ))
    (hb₂_gt : ∀ k : ℕ, b₂ < k →
      ((valReal ν g - (k : ℝ) * ε : ℝ) : WithTop ℝ) < ν (g.hasseDeriv k)) :
    ν ((f * g).hasseDeriv (b₁ + b₂)) =
      ((valReal ν (f * g) - ((b₁ + b₂ : ℕ) : ℝ) * ε : ℝ) : WithTop ℝ) := by
  have hterm0 : ν (f.hasseDeriv b₁ * g.hasseDeriv b₂) =
      ((valReal ν (f * g) - ((b₁ + b₂ : ℕ) : ℝ) * ε : ℝ) : WithTop ℝ) := by
    rw [ν.map_mul, hb₁_eq, hb₂_eq, ← WithTop.coe_add]
    congr 1; rw [valReal_mul hν hf hg, Nat.cast_add]; ring
  rw [hasseDeriv_mul]
  have hmem : (b₁, b₂) ∈ Finset.antidiagonal (b₁ + b₂) := Finset.mem_antidiagonal.mpr rfl
  let term : ℕ × ℕ → K[X] := fun ij ↦ f.hasseDeriv ij.1 * g.hasseDeriv ij.2
  refine (map_sum_eq_inf_of_unique_min ν (f := term) hmem ?_).trans hterm0
  rintro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij
  change ν (f.hasseDeriv b₁ * g.hasseDeriv b₂) < ν (f.hasseDeriv i * g.hasseDeriv j); rw [hterm0]
  have hcase : b₁ < i ∨ b₂ < j := by
    by_contra hnot; push Not at hnot; exact hne (Prod.ext (by omega) (by omega))
  exact hasseDeriv_mul_term_gt hν hf hg hf_le hg_le hij hcase hb₁_gt hb₂_gt

/-- **Multiplicativity of the Hasse--Schmidt level**: for any domain additive valuation
`ν : AddValuation K[X] (WithTop ℝ)` and nonzero polynomials `f, g : K[X]`,
`polyLevel ν (f * g) = max (polyLevel ν f) (polyLevel ν g)`. -/
theorem polyLevel_mul (hν : ν.supp = ⊥) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyLevel ν (f * g) = max (polyLevel ν f) (polyLevel ν g) := by
  by_cases hdeg : f.natDegree = 0 ∧ g.natDegree = 0
  · have hfg : (f * g).natDegree = 0 := by rw [natDegree_mul hf hg, hdeg.1, hdeg.2]
    rw [polyLevel_eq_bot_of_natDegree_eq_zero ν hfg, polyLevel_eq_bot_of_natDegree_eq_zero ν hdeg.1,
      polyLevel_eq_bot_of_natDegree_eq_zero ν hdeg.2, max_self]
  · have hmax_ne_bot : max (polyLevel ν f) (polyLevel ν g) ≠ ⊥ := fun hbot ↦ by
      rcases not_and_or.mp hdeg with hf0 | hg0
      · exact polyLevel_ne_bot hν (Nat.pos_of_ne_zero hf0) (le_bot_iff.mp (hbot ▸ le_max_left _ _))
      · exact polyLevel_ne_bot hν (Nat.pos_of_ne_zero hg0) (le_bot_iff.mp (hbot ▸ le_max_right _ _))
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, max (polyLevel ν f) (polyLevel ν g) = (ε : WithBot ℝ) := by
      cases h : max (polyLevel ν f) (polyLevel ν g) with
      | bot => exact absurd h hmax_ne_bot
      | coe r => exact ⟨r, rfl⟩
    have hf_le : polyLevel ν f ≤ (ε : WithBot ℝ) := hε ▸ le_max_left _ _
    have hg_le : polyLevel ν g ≤ (ε : WithBot ℝ) := hε ▸ le_max_right _ _
    have hfg_ne : f * g ≠ 0 := mul_ne_zero hf hg
    rw [hε]; refine le_antisymm ?_ ?_
    · rw [polyLevel_le_coe_iff hν hfg_ne ε]; intro b _
      rw [hasseDeriv_mul]; refine ν.map_le_sum fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      have hsum := add_le_add (hasseDeriv_val_ge_of_polyLevel_le hν hf hf_le ij.1)
        (hasseDeriv_val_ge_of_polyLevel_le hν hg hg_le ij.2)
      rw [← WithTop.coe_add, ← ν.map_mul] at hsum
      have hcast : (ij.1 : ℝ) + (ij.2 : ℝ) = (b : ℝ) := by exact_mod_cast hij
      have hreal : valReal ν f - (ij.1 : ℝ) * ε + (valReal ν g - (ij.2 : ℝ) * ε) =
          valReal ν (f * g) - (b : ℝ) * ε := by rw [valReal_mul hν hf hg, ← hcast]; ring
      rwa [hreal] at hsum
    · obtain ⟨b₁, hb₁_pos, hb₁_eq, hb₁_gt⟩ := exists_max_attaining_order hν hf hf_le
      obtain ⟨b₂, hb₂_pos, hb₂_eq, hb₂_gt⟩ := exists_max_attaining_order hν hg hg_le
      have hb_pos : 0 < b₁ + b₂ := (max_choice (polyLevel ν f) (polyLevel ν g)).elim
        (fun hfl ↦ Nat.add_pos_left (hb₁_pos (hfl.symm.trans hε)) b₂)
        (fun hgl ↦ Nat.add_pos_right b₁ (hb₂_pos (hgl.symm.trans hε)))
      have hval_b := hasseDeriv_mul_val_eq_of_max_attaining hν hf hg hf_le hg_le
        hb₁_eq hb₁_gt hb₂_eq hb₂_gt
      rw [← (hasseSlope_eq_coe_iff hν hb_pos hfg_ne ε).mpr hval_b]
      exact le_polyLevel_of_pos ν hb_pos

/-- Positive powers of a nonzero polynomial have the same level as the base polynomial. -/
theorem polyLevel_pow (hν : ν.supp = ⊥) {f : K[X]} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    polyLevel ν (f ^ n) = polyLevel ν f := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [pow_succ, polyLevel_mul hν (pow_ne_zero m hf) hf, ih hm, max_self]

private lemma maxHasseOrder_mul_eq_add (hν : ν.supp = ⊥) {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) {ε : ℝ} (hε : polyLevel ν (f * g) = (ε : WithBot ℝ))
    (hf_le : polyLevel ν f ≤ (ε : WithBot ℝ)) (hg_le : polyLevel ν g ≤ (ε : WithBot ℝ))
    {b₁ b₂ : ℕ} (hb_pos : 0 < b₁ + b₂)
    (hb₁_eq : ν (f.hasseDeriv b₁) = ((valReal ν f - (b₁ : ℝ) * ε : ℝ) : WithTop ℝ))
    (hb₁_gt : ∀ k : ℕ, b₁ < k →
      ((valReal ν f - (k : ℝ) * ε : ℝ) : WithTop ℝ) < ν (f.hasseDeriv k))
    (hb₂_eq : ν (g.hasseDeriv b₂) = ((valReal ν g - (b₂ : ℝ) * ε : ℝ) : WithTop ℝ))
    (hb₂_gt : ∀ k : ℕ, b₂ < k →
      ((valReal ν g - (k : ℝ) * ε : ℝ) : WithTop ℝ) < ν (g.hasseDeriv k)) :
    maxHasseOrder ν (f * g) = b₁ + b₂ := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hfg_deg : 0 < (f * g).natDegree := by rw [natDegree_mul hf0 hg0]; omega
  have hreal : polyLevelReal ν (f * g) = ε := by
    rw [← WithBot.coe_eq_coe, coe_polyLevelReal hν hfg_deg, hε]
  have hmem : b₁ + b₂ ∈ maxHasseOrderFinset ν (f * g) := by
    rw [mem_maxHasseOrderFinset_iff hν hfg_deg, hreal]
    exact ⟨hb_pos, hasseDeriv_mul_val_eq_of_max_attaining hν hf0 hg0 hf_le hg_le
      hb₁_eq hb₁_gt hb₂_eq hb₂_gt⟩
  refine le_antisymm ?_ (le_maxHasseOrder ν hmem)
  by_contra hgt
  have hlt : ((valReal ν (f * g) - (maxHasseOrder ν (f * g) : ℝ) * ε : ℝ) : WithTop ℝ) <
      ν ((f * g).hasseDeriv (maxHasseOrder ν (f * g))) := by
    rw [hasseDeriv_mul]; refine ν.map_lt_sum WithTop.coe_ne_top fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    exact hasseDeriv_mul_term_gt hν hf0 hg0 hf_le hg_le hij (by omega) hb₁_gt hb₂_gt
  have heq := ((mem_maxHasseOrderFinset_iff hν hfg_deg).mp (maxHasseOrder_mem ν hfg_deg)).2
  rw [hreal] at heq; exact lt_irrefl _ (heq ▸ hlt)

/-- If `polyLevel ν g < polyLevel ν f` for nonconstant `f, g`, then
`maxHasseOrder ν (f * g) = maxHasseOrder ν f`. -/
theorem maxHasseOrder_mul_of_gt (hν : ν.supp = ⊥) {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (hlt : polyLevel ν g < polyLevel ν f) :
    maxHasseOrder ν (f * g) = maxHasseOrder ν f := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hfg : polyLevel ν (f * g) = (polyLevelReal ν f : WithBot ℝ) := by
    rw [polyLevel_mul hν hf0 hg0, max_eq_left hlt.le, coe_polyLevelReal hν hf]
  have hlt_coe : polyLevel ν g < (polyLevelReal ν f : WithBot ℝ) := by
    rwa [coe_polyLevelReal hν hf]
  simpa using maxHasseOrder_mul_eq_add hν hf hg hfg
    (coe_polyLevelReal hν hf).symm.le hlt_coe.le (maxHasseOrder_pos hν hf)
    ((mem_maxHasseOrderFinset_iff hν hf).mp (maxHasseOrder_mem ν hf)).2
    (fun _ hk ↦ hasseDeriv_val_gt_of_maxHasseOrder_lt hν hf hk)
    (by simp [coe_valReal_of_ne_zero hν hg0])
    (fun _ hk ↦ hasseDeriv_val_gt_of_polyLevel_lt hν hg0 hlt_coe hk)

/-- If `polyLevel ν f < polyLevel ν g` for nonconstant `f, g`, then
`maxHasseOrder ν (f * g) = maxHasseOrder ν g`. -/
theorem maxHasseOrder_mul_of_lt (hν : ν.supp = ⊥) {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (hlt : polyLevel ν f < polyLevel ν g) :
    maxHasseOrder ν (f * g) = maxHasseOrder ν g := by
  rw [mul_comm]; exact maxHasseOrder_mul_of_gt hν hg hf hlt

/-- If `polyLevel ν f = polyLevel ν g` for nonconstant `f, g`, then
`maxHasseOrder ν (f * g) = maxHasseOrder ν f + maxHasseOrder ν g`. -/
theorem maxHasseOrder_mul_of_eq (hν : ν.supp = ⊥) {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) (heq : polyLevel ν f = polyLevel ν g) :
    maxHasseOrder ν (f * g) = maxHasseOrder ν f + maxHasseOrder ν g := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hreal : polyLevelReal ν g = polyLevelReal ν f := by
    rw [← WithBot.coe_eq_coe, coe_polyLevelReal hν hg, coe_polyLevelReal hν hf, heq]
  have hfg : polyLevel ν (f * g) = (polyLevelReal ν f : WithBot ℝ) := by
    rw [polyLevel_mul hν hf0 hg0, heq, max_self, ← heq, coe_polyLevelReal hν hf]
  exact maxHasseOrder_mul_eq_add hν hf hg hfg
    (coe_polyLevelReal hν hf).symm.le (heq ▸ (coe_polyLevelReal hν hf).symm.le)
    (Nat.add_pos_left (maxHasseOrder_pos hν hf) _)
    ((mem_maxHasseOrderFinset_iff hν hf).mp (maxHasseOrder_mem ν hf)).2
    (fun _ hk ↦ hasseDeriv_val_gt_of_maxHasseOrder_lt hν hf hk)
    (hreal ▸ ((mem_maxHasseOrderFinset_iff hν hg).mp (maxHasseOrder_mem ν hg)).2)
    (fun _ hk ↦ hreal ▸ hasseDeriv_val_gt_of_maxHasseOrder_lt hν hg hk)

/-- **Maximal Hasse order of a product**: for nonconstant `f, g : K[X]` under `ν.supp = ⊥`,
`maxHasseOrder ν (f * g)` equals `maxHasseOrder ν f` when `polyLevel ν g < polyLevel ν f`,
`maxHasseOrder ν g` when `polyLevel ν f < polyLevel ν g`, and
`maxHasseOrder ν f + maxHasseOrder ν g` when `polyLevel ν f = polyLevel ν g`. -/
theorem maxHasseOrder_mul (hν : ν.supp = ⊥) {f g : K[X]} (hf : 0 < f.natDegree)
    (hg : 0 < g.natDegree) :
    maxHasseOrder ν (f * g) =
      if polyLevel ν g < polyLevel ν f then maxHasseOrder ν f
      else if polyLevel ν f < polyLevel ν g then maxHasseOrder ν g
      else maxHasseOrder ν f + maxHasseOrder ν g := by
  by_cases hgt : polyLevel ν g < polyLevel ν f
  · rw [ite_eq_left hgt]; exact maxHasseOrder_mul_of_gt hν hf hg hgt
  · rw [ite_eq_right hgt]
    by_cases hlt : polyLevel ν f < polyLevel ν g
    · rw [ite_eq_left hlt]; exact maxHasseOrder_mul_of_lt hν hf hg hlt
    · rw [ite_eq_right hlt]
      exact maxHasseOrder_mul_of_eq hν hf hg (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt))

/-- For any nonconstant polynomial `f` and any `n : ℕ`,
`maxHasseOrder ν (f ^ n) = n * maxHasseOrder ν f`. -/
theorem maxHasseOrder_pow (hν : ν.supp = ⊥) {f : K[X]} (hf : 0 < f.natDegree) (n : ℕ) :
    maxHasseOrder ν (f ^ n) = n * maxHasseOrder ν f := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  induction n with
  | zero => simp
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hdeg : 0 < (f ^ m).natDegree := by
          rw [natDegree_pow]; exact Nat.mul_pos hm hf
        rw [pow_succ, maxHasseOrder_mul_of_eq hν hdeg hf (polyLevel_pow hν hf0 hm), ih]; ring

end DomainVal

end Level

/-! ### 4. Abstract key polynomials, irreducibility, and degree-one key polynomials -/

section AbstractKeyPolynomial

variable {K : Type*} [Field K]

/-- A polynomial `Q : K[X]` is an **abstract key polynomial** for `ν` if `Q` is monic of positive
degree and every nonzero `f : K[X]` with `f.natDegree < Q.natDegree` satisfies
`polyLevel ν f < polyLevel ν Q`. -/
@[expose] def IsAbstractKeyPolynomial (ν : AddValuation K[X] (WithTop ℝ)) (Q : K[X]) : Prop :=
  Q.Monic ∧ 0 < Q.natDegree ∧
    ∀ f : K[X], f ≠ 0 → f.natDegree < Q.natDegree → polyLevel ν f < polyLevel ν Q

/-- Definitional characterization of `PaperLib.AddValuation.IsAbstractKeyPolynomial`. -/
theorem isAbstractKeyPolynomial_def (ν : AddValuation K[X] (WithTop ℝ)) (Q : K[X]) :
    IsAbstractKeyPolynomial ν Q ↔ Q.Monic ∧ 0 < Q.natDegree ∧
      ∀ f : K[X], f ≠ 0 → f.natDegree < Q.natDegree → polyLevel ν f < polyLevel ν Q := Iff.rfl

/-- Characterization of `PaperLib.AddValuation.IsAbstractKeyPolynomial`. -/
@[grind =]
theorem isAbstractKeyPolynomial_iff (ν : AddValuation K[X] (WithTop ℝ)) (Q : K[X]) :
    IsAbstractKeyPolynomial ν Q ↔ Q.Monic ∧ 0 < Q.natDegree ∧
      ∀ f : K[X], f ≠ 0 → f.natDegree < Q.natDegree → polyLevel ν f < polyLevel ν Q := Iff.rfl

section DotApi

variable {ν : AddValuation K[X] (WithTop ℝ)}

/-- An abstract key polynomial is monic. -/
theorem IsAbstractKeyPolynomial.monic {Q : K[X]} (hQ : IsAbstractKeyPolynomial ν Q) :
    Q.Monic := hQ.1

/-- An abstract key polynomial has positive degree. -/
theorem IsAbstractKeyPolynomial.natDegree_pos {Q : K[X]} (hQ : IsAbstractKeyPolynomial ν Q) :
    0 < Q.natDegree := hQ.2.1

/-- An abstract key polynomial is nonzero. -/
theorem IsAbstractKeyPolynomial.ne_zero {Q : K[X]} (hQ : IsAbstractKeyPolynomial ν Q) :
    Q ≠ 0 := hQ.monic.ne_zero

/-- Every nonzero polynomial of strictly smaller degree than an abstract key polynomial `Q` has
strictly smaller level than `Q`. -/
theorem IsAbstractKeyPolynomial.polyLevel_lt_of_natDegree_lt {Q f : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hdeg : f.natDegree < Q.natDegree) :
    polyLevel ν f < polyLevel ν Q := hQ.2.2 f hf hdeg

/-- Real-valued strict level drop for nonconstant polynomials of smaller degree than `Q`. -/
theorem IsAbstractKeyPolynomial.polyLevelReal_lt_of_natDegree_lt (hν : ν.supp = ⊥) {Q f : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : 0 < f.natDegree) (hdeg : f.natDegree < Q.natDegree) :
    polyLevelReal ν f < polyLevelReal ν Q :=
  (polyLevelReal_lt_iff hν hf hQ.natDegree_pos).mpr
    (hQ.polyLevel_lt_of_natDegree_lt (fun h ↦ by simp [h] at hf) hdeg)

/-- Strict Hasse-derivative lower bound for nonzero polynomials of smaller degree than `Q`. -/
theorem IsAbstractKeyPolynomial.strict_hasseDeriv_bound (hν : ν.supp = ⊥) {Q f : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hdeg : f.natDegree < Q.natDegree) {b : ℕ}
    (hb : 0 < b) :
    ((valReal ν f - (b : ℝ) * polyLevelReal ν Q : ℝ) : WithTop ℝ) < ν (f.hasseDeriv b) :=
  hasseDeriv_val_gt_of_polyLevel_lt_polyLevel hν hf hQ.natDegree_pos
    (hQ.polyLevel_lt_of_natDegree_lt hf hdeg) hb

/-- **Irreducibility of abstract key polynomials**: every abstract key polynomial for a domain
additive valuation `ν : AddValuation K[X] (WithTop ℝ)` is irreducible in `K[X]`. -/
theorem IsAbstractKeyPolynomial.irreducible (hν : ν.supp = ⊥) {Q : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) : Irreducible Q := by
  refine ⟨fun hu ↦ hQ.natDegree_pos.ne' (natDegree_eq_zero_of_isUnit hu),
    fun f g hfg ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hf0 : f ≠ 0 := fun h ↦ hQ.ne_zero (by rw [hfg, h, zero_mul])
  have hg0 : g ≠ 0 := fun h ↦ hQ.ne_zero (by rw [hfg, h, mul_zero])
  have pos_deg {p : K[X]} (hp : p ≠ 0) (hu : ¬ IsUnit p) : 0 < p.natDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hu <| isUnit_iff_degree_eq_zero.mpr
      ((degree_eq_natDegree hp).trans (by simp [h0]))
  have hf_deg := pos_deg hf0 hnot.1; have hg_deg := pos_deg hg0 hnot.2
  have hsum_deg : Q.natDegree = f.natDegree + g.natDegree := by
    rw [hfg, natDegree_mul hf0 hg0]
  have hmax : max (polyLevel ν f) (polyLevel ν g) < polyLevel ν Q :=
    max_lt (hQ.polyLevel_lt_of_natDegree_lt hf0 (by omega))
      (hQ.polyLevel_lt_of_natDegree_lt hg0 (by omega))
  rw [hfg, polyLevel_mul hν hf0 hg0] at hmax; exact lt_irrefl _ hmax

/-- Every monic degree-one polynomial is an abstract key polynomial when `ν.supp = ⊥`. -/
theorem isAbstractKeyPolynomial_of_monic_of_natDegree_eq_one (hν : ν.supp = ⊥) {Q : K[X]}
    (hmon : Q.Monic) (hdeg : Q.natDegree = 1) : IsAbstractKeyPolynomial ν Q := by
  refine ⟨hmon, by omega, fun f _ hfdeg ↦ ?_⟩
  rw [polyLevel_eq_bot_of_natDegree_eq_zero ν (by omega)]; exact bot_lt_polyLevel hν (by omega)

/-- Every monic linear polynomial `X + C c` is an abstract key polynomial when `ν.supp = ⊥`. -/
theorem isAbstractKeyPolynomial_X_add_C (hν : ν.supp = ⊥) (c : K) :
    IsAbstractKeyPolynomial ν (X + C c) :=
  isAbstractKeyPolynomial_of_monic_of_natDegree_eq_one hν (monic_X_add_C c)
    (natDegree_X_add_C c)

/-- A monic degree-one polynomial has level equal to its valuation `valReal ν Q`. -/
theorem polyLevel_of_monic_of_natDegree_eq_one (hν : ν.supp = ⊥) {Q : K[X]} (hmon : Q.Monic)
    (hdeg : Q.natDegree = 1) : polyLevel ν Q = (valReal ν Q : WithBot ℝ) := by
  have hd1 : Q.hasseDeriv 1 = 1 := by
    have h := hasseDeriv_natDegree_eq_C (f := Q)
    rwa [hdeg, hmon.leadingCoeff, C_1] at h
  rw [polyLevel_def, hdeg, Finset.Icc_self, Finset.sup_singleton,
    hasseSlope_of_ne_zero hν Nat.one_pos hmon.ne_zero (hd1 ▸ one_ne_zero), hd1]; simp

/-- A monic degree-one polynomial has real-extracted level equal to `valReal ν Q`. -/
theorem polyLevelReal_of_monic_of_natDegree_eq_one (hν : ν.supp = ⊥) {Q : K[X]} (hmon : Q.Monic)
    (hdeg : Q.natDegree = 1) : polyLevelReal ν Q = valReal ν Q := by
  rw [polyLevelReal_def, polyLevel_of_monic_of_natDegree_eq_one hν hmon hdeg]
  exact WithBot.unbotD_coe 0 _

end DotApi

/-- The maximizing Hasse derivative order set of a degree-one polynomial is `{1}`. -/
theorem maxHasseOrderFinset_of_natDegree_eq_one (ν : AddValuation K[X] (WithTop ℝ))
    {Q : K[X]} (hdeg : Q.natDegree = 1) : maxHasseOrderFinset ν Q = {1} := by
  have hsub : maxHasseOrderFinset ν Q ⊆ {1} := fun _ hb ↦ by
    rw [maxHasseOrderFinset_def, Finset.mem_filter, hdeg, Finset.Icc_self] at hb; exact hb.1
  obtain ⟨b, hb⟩ := maxHasseOrderFinset_nonempty ν (show 0 < Q.natDegree by omega)
  exact Finset.Subset.antisymm hsub
    (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hb) ▸ hb))

end AbstractKeyPolynomial

/-! ### 5. Positive and negative witnesses on `ℚ[X]` -/

/-- Positive witness: `X` is an abstract key polynomial for the `X`-adic trailing-degree valuation
on `ℚ[X]`. -/
private theorem isAbstractKeyPolynomial_X_gaussTrail_rat :
    IsAbstractKeyPolynomial (gaussTrailAddValuation ℚ) (X : ℚ[X]) :=
  isAbstractKeyPolynomial_of_monic_of_natDegree_eq_one (supp_gaussTrailAddValuation ℚ)
    monic_X natDegree_X

/-- Negative witness: `X ^ 2` is monic of positive degree yet fails to be an abstract key
polynomial for the `X`-adic trailing-degree valuation on `ℚ[X]`. -/
private theorem not_isAbstractKeyPolynomial_X_sq_gaussTrail_rat :
    ¬ IsAbstractKeyPolynomial (gaussTrailAddValuation ℚ) ((X : ℚ[X]) ^ 2) := by
  intro hkey
  have hirr := hkey.irreducible (supp_gaussTrailAddValuation ℚ)
  have hX : ¬ IsUnit (X : ℚ[X]) := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu; simp at this
  rcases hirr.isUnit_or_isUnit (sq (X : ℚ[X])) with hu | hu <;> exact hX hu

end PaperLib.AddValuation
