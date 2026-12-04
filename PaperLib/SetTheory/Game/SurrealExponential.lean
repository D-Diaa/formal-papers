module

public import PaperLib.SetTheory.Game.OmegaSignExpansion

import PaperLib.SetTheory.Game.SurrealHahnExp

/-!
# Kruskal–Gonshor Surreal Exponential Function

This module establishes the Kruskal–Gonshor exponential existence theorem
`SetTheory.Surreal.exists_kruskalGonshorExp` on `SetTheory.Surreal.{u}` (Gonshor 1986, Ch. 10;
van den Dries & Ehrlich 2001), together with its consequences (`nonempty_orderedExpField_surreal`
and `exists_kruskalGonshorExp_omega_tower`), a strict growth bound for exponential structures on
surreal numbers (`SetTheory.OrderedExpField.omegaMap_lt_exp`), and existence/nonexistence results
for ordered exponential field structures on `ℝ` and `ℚ`
(`SetTheory.OrderedExpField.exists_orderedExpField_real` and
`SetTheory.OrderedExpField.not_orderedExpField_rat`).

## Main declarations

* `SetTheory.OrderedExpField.omegaMap_lt_exp`,
  `SetTheory.OrderedExpField.exists_orderedExpField_real`,
  `SetTheory.OrderedExpField.not_orderedExpField_rat`
* `SetTheory.Surreal.exists_kruskalGonshorExp`,
  `SetTheory.Surreal.nonempty_orderedExpField_surreal`,
  `SetTheory.Surreal.exists_kruskalGonshorExp_omega_tower`

## References

* [H. Gonshor, *An Introduction to the Theory of Surreal Numbers*][gonshor1986]
* [L. van den Dries and P. Ehrlich, *Fields of surreal numbers and
  exponentiation*][vandendries2001]
-/

public section

universe u

namespace SetTheory

namespace OrderedExpField

/-- Strict growth bound `ω^x < E.exp (ω^x)` for every ordered exponential structure `E` on
`SetTheory.Surreal.{u}` and every surreal number `x`, proved directly from `1 + y ≤ E.exp y`. -/
theorem omegaMap_lt_exp (E : OrderedExpField Surreal.{u}) (x : Surreal.{u}) :
    Surreal.omegaMap x < E.exp (Surreal.omegaMap x) := by
  have hpos : (0 : Surreal.{u}) < 1 := zero_lt_one
  exact (lt_add_of_pos_left (Surreal.omegaMap x) hpos).trans_le
    (E.one_add_le_exp (Surreal.omegaMap x))

/-- The real numbers `ℝ` admit an `OrderedExpField` structure with `E.exp 0 = 1`, `E.exp 1 ≠ 1`,
and `1 + x ≤ E.exp x` for all `x : ℝ`. -/
theorem exists_orderedExpField_real :
    ∃ E : OrderedExpField ℝ, E.exp 0 = 1 ∧ E.exp 1 ≠ 1 ∧ ∀ x : ℝ, 1 + x ≤ E.exp x :=
  ⟨instOrderedExpFieldReal, Real.exp_zero,
    ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one),
    fun x ↦ by rw [add_comm]; exact Real.add_one_le_exp x⟩

/-- The rational numbers `ℚ` admit no `OrderedExpField` structure. -/
theorem not_orderedExpField_rat : ¬ Nonempty (OrderedExpField ℚ) :=
  fun ⟨E⟩ ↦ isEmpty_orderedExpField_rat.false E

end OrderedExpField

namespace Surreal

/-- **Kruskal–Gonshor Exponential Theorem on Surreal Numbers.** There exists an ordered
exponential-logarithmic structure `E : OrderedExpField Surreal.{u}` extending Conway's `ω`-map at
every positive integer `n ≥ 1` (`E.exp (ω^n) = ω^(ω^n)`), at `ω` (`E.exp (ω^ω) = ω^(ω^ω)`), and
satisfying `E.log ω = ω^(ω^(-1))`.

See H. Gonshor, *An Introduction to the Theory of Surreal Numbers*, Cambridge University Press,
1986, Chapter 10, and L. van den Dries and P. Ehrlich, *Fields of surreal numbers and
exponentiation*, Fundamenta Mathematicae 167 (2001), 173–188. -/
theorem exists_kruskalGonshorExp :
    ∃ E : OrderedExpField Surreal.{u},
      (∀ n : ℕ, 1 ≤ n →
        E.exp (omegaMap (n : Surreal.{u})) = omegaMap (omegaMap (n : Surreal.{u}))) ∧
      E.exp (omegaMap (omegaMap (1 : Surreal.{u}))) =
        omegaMap (omegaMap (omegaMap (1 : Surreal.{u}))) ∧
      E.log (omegaMap (1 : Surreal.{u})) = omegaMap (omegaMap (-1)) :=
  ⟨PaperLib.SetTheory.Surreal.kruskalGonshorOrderedExpField.{u},
    PaperLib.SetTheory.Surreal.kruskalGonshorExp_omegaMap_nat.{u},
    PaperLib.SetTheory.Surreal.kruskalGonshorExp_omegaMap_omega.{u},
    PaperLib.SetTheory.Surreal.kruskalGonshorLog_omega.{u}⟩

/-- The surreal numbers `SetTheory.Surreal.{u}` admit an `OrderedExpField` structure. -/
theorem nonempty_orderedExpField_surreal : Nonempty (OrderedExpField Surreal.{u}) :=
  ⟨exists_kruskalGonshorExp.choose⟩

/-- Existence of a Kruskal–Gonshor exponential field on `SetTheory.Surreal.{u}` with explicit
`ω`-tower values and strict growth `ω^x < E.exp (ω^x)` for all `x`. -/
theorem exists_kruskalGonshorExp_omega_tower :
    ∃ E : OrderedExpField Surreal.{u},
      E.exp (omegaMap (1 : Surreal.{u})) = omegaMap (omegaMap (1 : Surreal.{u})) ∧
      E.exp (omegaMap (omegaMap (1 : Surreal.{u}))) =
        omegaMap (omegaMap (omegaMap (1 : Surreal.{u}))) ∧
      E.log (omegaMap (1 : Surreal.{u})) = omegaMap (omegaMap (-1)) ∧
      ∀ x : Surreal.{u}, omegaMap x < E.exp (omegaMap x) := by
  obtain ⟨E, hn, hww, hlog⟩ := exists_kruskalGonshorExp.{u}
  exact ⟨E, by simpa using hn 1 le_rfl, hww, hlog, fun x ↦ OrderedExpField.omegaMap_lt_exp E x⟩

end Surreal

end SetTheory
