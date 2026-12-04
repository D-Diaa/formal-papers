/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.RapidUltrafilter

/-!
# Absence of $p$-Points

This module defines the $\mathrm{ZFC}$-independent *absence of $p$-points* hypothesis
(`Ultrafilter.NoPPoints`), asserting that no ultrafilter on `ℕ` is a $p$-point
(`Ultrafilter.IsPPoint`), and proves its basic consequences for $p$-points, selective
ultrafilters, and pushforwards along bijections `α ≃ ℕ`, as well as its refutation under the
Continuum Hypothesis `(𝔠 : Cardinal.{0}) = ℵ₁`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Ultrafilter.NoPPoints`: the absence of $p$-points hypothesis asserting
  `¬ ∃ U : Ultrafilter ℕ, U.IsPPoint`.

## Main results

- `Ultrafilter.noPPoints_def`, `Ultrafilter.noPPoints_iff`: definitional unfolding and
  universal-quantifier characterization of `Ultrafilter.NoPPoints`.
- `Ultrafilter.NoPPoints.not_isPPoint`, `Ultrafilter.NoPPoints.not_isSelective`,
  `Ultrafilter.NoPPoints.not_isPPoint_map_equiv`: elimination lemmas ruling out $p$-points,
  selective ultrafilters, and $p$-point pushforwards along bijections `α ≃ ℕ`.
- `Ultrafilter.not_noPPoints_iff_exists_isPPoint`,
  `Ultrafilter.not_noPPoints_of_continuum_eq_aleph_one`: negation equivalence and refutation
  under $2^{\aleph_0} = \aleph_1$.

## References

* S. Shelah, *Proper and Improper Forcing* (1998), Springer-Verlag, Berlin, Ch. VI, §4, ISBN
  978-3-540-51700-9.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters* (1974), Grundlehren der
  mathematischen Wissenschaften 211, Chapter 9, ISBN 3-540-06604-7.
* T. Jech, *Set Theory* (2003), Springer-Verlag, Berlin, Ch. 7 & Ch. 31, ISBN 978-3-540-44085-7.

## Tags

ultrafilter, p-point, selective ultrafilter, Continuum Hypothesis, independence
-/

public section

open scoped Cardinal

namespace Ultrafilter

/-- The $\mathrm{ZFC}$-independent *absence of $p$-points* hypothesis asserting that no ultrafilter
on $\mathbb{N}$ is a $p$-point. -/
@[expose] def NoPPoints : Prop := ¬ ∃ U : Ultrafilter ℕ, U.IsPPoint

/-- Definitional unfolding of `Ultrafilter.NoPPoints`. -/
lemma noPPoints_def : NoPPoints = ¬ ∃ U : Ultrafilter ℕ, U.IsPPoint := rfl

/-- Universal-quantifier characterization of `Ultrafilter.NoPPoints`. -/
lemma noPPoints_iff : NoPPoints ↔ ∀ U : Ultrafilter ℕ, ¬ U.IsPPoint := not_exists

/-- Elimination of `Ultrafilter.NoPPoints` on an arbitrary ultrafilter on $\mathbb{N}$. -/
theorem NoPPoints.not_isPPoint (h : NoPPoints) (U : Ultrafilter ℕ) : ¬ U.IsPPoint :=
  noPPoints_iff.mp h U

/-- Under `Ultrafilter.NoPPoints`, no ultrafilter on $\mathbb{N}$ is selective. -/
theorem NoPPoints.not_isSelective (h : NoPPoints) (U : Ultrafilter ℕ) : ¬ U.IsSelective :=
  fun hU ↦ h.not_isPPoint U hU.isPPoint

/-- Under $2^{\aleph_0} = \aleph_1$ (`𝔠 = ℵ₁`), `Ultrafilter.NoPPoints` fails. -/
theorem not_noPPoints_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ¬ NoPPoints :=
  fun h ↦ let ⟨U, hU⟩ := exists_isPPoint_of_continuum_eq_aleph_one hCH; h.not_isPPoint U hU

/-- `Ultrafilter.NoPPoints` fails if and only if there exists a $p$-point on $\mathbb{N}$. -/
theorem not_noPPoints_iff_exists_isPPoint :
    ¬ NoPPoints ↔ ∃ U : Ultrafilter ℕ, U.IsPPoint :=
  not_not

/-- Under `Ultrafilter.NoPPoints`, no pushforward of an ultrafilter on a countable type along a
bijection `e : α ≃ ℕ` is a $p$-point. -/
theorem NoPPoints.not_isPPoint_map_equiv (h : NoPPoints) {α : Type*} (e : α ≃ ℕ)
    (U : Ultrafilter α) : ¬ (Ultrafilter.map e U).IsPPoint :=
  h.not_isPPoint (Ultrafilter.map e U)

end Ultrafilter
