module

import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.SplitIfs

/-!
# Stolz, Furuta–Kametani, and John Jones Arithmetic Level Formulas

This module develops the arithmetic formulas and residue-offset comparisons for Stolz's
$\mathbb{Z}/2\mathbb{Z}$-level of $\mathbb{RP}^{2m-1}$
(`PaperLib.Topology.BorsukUlam.unsplitStolzFormula`,
`PaperLib.Topology.BorsukUlam.stolzLevelFormula`,
`PaperLib.Topology.BorsukUlam.stolzOffsetFour`), the Furuta–Kametani $10/8$-theorem lower bound
(`PaperLib.Topology.BorsukUlam.furutaKametaniOffset`,
`PaperLib.Topology.BorsukUlam.furutaKametaniFormula`), and John Jones's conjecture for the
$\mathbb{Z}/2\mathbb{Z}$-level of $\mathbb{CP}^{2k-1}$
(`PaperLib.Topology.BorsukUlam.johnJonesOffset`,
`PaperLib.Topology.BorsukUlam.johnJonesFormula`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Topology.BorsukUlam.unsplitStolzFormula`,
  `PaperLib.Topology.BorsukUlam.stolzLevelFormula`,
  `PaperLib.Topology.BorsukUlam.stolzOffsetFour`: the $8$-periodic unsplit Stolz formula, the
  Stolz level formula incorporating the $m = 1$ value, and the $4$-periodic Stolz offset governing
  even indices $m = 2k$.
* `PaperLib.Topology.BorsukUlam.furutaKametaniOffset`,
  `PaperLib.Topology.BorsukUlam.furutaKametaniFormula`: the $4$-periodic Furuta–Kametani residue
  offset and arithmetic level formula $2k + \delta_{\mathrm{FK}}(k)$.
* `PaperLib.Topology.BorsukUlam.johnJonesOffset`,
  `PaperLib.Topology.BorsukUlam.johnJonesFormula`: the John Jones residue offset and arithmetic
  level formula $2k + \delta_{\mathrm{JJ}}(k)$.

## Main results

* `PaperLib.Topology.BorsukUlam.stolzLevelFormula_two_mul`,
  `PaperLib.Topology.BorsukUlam.stolzLevelFormula_two_mul_le_three_mul`: reduction of the Stolz
  formula at even indices $2k$ to $2k + \delta_{\mathrm{Stolz}}(k)$ and upper bound $3k$.
* `PaperLib.Topology.BorsukUlam.stolzLevelFormula_two_mul_le_furutaKametaniFormula`,
  `PaperLib.Topology.BorsukUlam.furutaKametaniFormula_eq_stolzLevelFormula_of_mod_four_ne_zero`:
  exact residue-class comparison between the Furuta–Kametani and Stolz formulas (including the
  $+2$ shift at $k \equiv 0 \pmod 4$).
* `PaperLib.Topology.BorsukUlam.furutaKametaniFormula_le_johnJonesFormula`,
  `PaperLib.Topology.BorsukUlam.furutaKametaniFormula_eq_johnJonesFormula_iff`,
  `PaperLib.Topology.BorsukUlam.furutaKametaniFormula_lt_johnJonesFormula_iff`,
  `PaperLib.Topology.BorsukUlam.johnJonesFormula_eq_three_mul_iff`,
  `PaperLib.Topology.BorsukUlam.furutaKametaniFormula_lt_three_mul_of_four_le`: hierarchy and
  exact equality/strict-inequality characterizations comparing the Stolz, Furuta–Kametani, and
  John Jones formulas against $3k$.

## References

* Z. D. Dai and T. Y. Lam, *Levels in algebra and topology*, Comment. Math. Helv. 59(1) (1984),
  376–424, doi:10.1007/bf02566358.
* S. Stolz, *The level of real projective spaces*, Comment. Math. Helv. 64(1) (1989), 661–674,
  doi:10.1007/bf02564700.
* M. Furuta and Y. Kametani, *Equivariant maps between sphere bundles over tori and KO-degree*
  (2005), doi:10.48550/arxiv.math/0502511.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, Berlin (1987),
  doi:10.1515/9783110858372.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Universitext, Springer, Berlin (2008),
  doi:10.1007/978-3-540-76649-0.

## Tags

Borsuk-Ulam, equivariant level, Stolz formula, Furuta-Kametani, John Jones
-/

public section

namespace PaperLib.Topology.BorsukUlam

section StolzFormulas

/-- The unsplit mod-$8$ Stolz formula assigns $m + 1$ for $m \equiv 0, 2 \pmod 8$, $m + 3$ for
$m \equiv 6 \pmod 8$, and $m + 2$ for $m \equiv 1, 3, 4, 5, 7 \pmod 8$. -/
@[expose] def unsplitStolzFormula (m : ℕ) : ℕ :=
  if m % 8 = 0 ∨ m % 8 = 2 then m + 1
  else if m % 8 = 6 then m + 3
  else m + 2

/-- Explicit piecewise formula for `unsplitStolzFormula`. -/
lemma unsplitStolzFormula_def (m : ℕ) :
    unsplitStolzFormula m =
      if m % 8 = 0 ∨ m % 8 = 2 then m + 1 else if m % 8 = 6 then m + 3 else m + 2 :=
  rfl

/-- At $m = 0$, `unsplitStolzFormula` evaluates to $1$. -/
@[simp, grind =]
lemma unsplitStolzFormula_zero : unsplitStolzFormula 0 = 1 := rfl

/-- At $m = 1$, `unsplitStolzFormula` evaluates to $3$. -/
@[simp, grind =]
lemma unsplitStolzFormula_one : unsplitStolzFormula 1 = 3 := rfl

/-- At $m = 2$, `unsplitStolzFormula` evaluates to $3$. -/
@[simp, grind =]
lemma unsplitStolzFormula_two : unsplitStolzFormula 2 = 3 := rfl

/-- Whenever $m \equiv 0 \pmod 8$, `unsplitStolzFormula m` equals $m + 1$. -/
@[simp, grind =]
lemma unsplitStolzFormula_of_mod_eight_eq_zero {m : ℕ} (hm : m % 8 = 0) :
    unsplitStolzFormula m = m + 1 := by
  simp [unsplitStolzFormula, hm]

/-- Whenever $m \equiv 2 \pmod 8$, `unsplitStolzFormula m` equals $m + 1$. -/
@[simp, grind =]
lemma unsplitStolzFormula_of_mod_eight_eq_two {m : ℕ} (hm : m % 8 = 2) :
    unsplitStolzFormula m = m + 1 := by
  simp [unsplitStolzFormula, hm]

/-- Whenever $m \equiv 4 \pmod 8$, `unsplitStolzFormula m` equals $m + 2$. -/
@[simp, grind =]
lemma unsplitStolzFormula_of_mod_eight_eq_four {m : ℕ} (hm : m % 8 = 4) :
    unsplitStolzFormula m = m + 2 := by
  simp [unsplitStolzFormula, hm]

/-- Whenever $m \equiv 6 \pmod 8$, `unsplitStolzFormula m` equals $m + 3$. -/
@[simp, grind =]
lemma unsplitStolzFormula_of_mod_eight_eq_six {m : ℕ} (hm : m % 8 = 6) :
    unsplitStolzFormula m = m + 3 := by
  simp [unsplitStolzFormula, hm]

/-- For every odd natural number $m$, `unsplitStolzFormula m` equals $m + 2$. -/
@[simp, grind =]
lemma unsplitStolzFormula_of_odd {m : ℕ} (hm : m % 2 = 1) :
    unsplitStolzFormula m = m + 2 := by
  unfold unsplitStolzFormula; split_ifs <;> omega

/-- Shifting $m$ by $8$ adds $8$ to `unsplitStolzFormula`. -/
@[simp, grind =]
lemma unsplitStolzFormula_add_eight (m : ℕ) :
    unsplitStolzFormula (m + 8) = unsplitStolzFormula m + 8 := by
  unfold unsplitStolzFormula; split_ifs <;> omega

/-- For every $m \in \mathbb{N}$, `unsplitStolzFormula m` is at least $m + 1$. -/
lemma add_one_le_unsplitStolzFormula (m : ℕ) : m + 1 ≤ unsplitStolzFormula m := by
  unfold unsplitStolzFormula; split_ifs <;> omega

/-- For every $m \in \mathbb{N}$, `unsplitStolzFormula m` is at most $m + 3$. -/
lemma unsplitStolzFormula_le_add_three (m : ℕ) : unsplitStolzFormula m ≤ m + 3 := by
  unfold unsplitStolzFormula; split_ifs <;> omega

/-- Stolz's $\mathbb{Z}/2\mathbb{Z}$-level formula for $\mathbb{RP}^{2m-1}$, equal to $2$ at
$m = 1$ and agreeing with `unsplitStolzFormula` for all $m \neq 1$. -/
@[expose] def stolzLevelFormula (m : ℕ) : ℕ :=
  if m = 1 then 2 else unsplitStolzFormula m

/-- Explicit piecewise formula for `stolzLevelFormula`. -/
lemma stolzLevelFormula_def (m : ℕ) :
    stolzLevelFormula m = if m = 1 then 2 else unsplitStolzFormula m :=
  rfl

/-- At $m = 0$, `stolzLevelFormula` evaluates to $1$. -/
@[simp, grind =]
lemma stolzLevelFormula_zero : stolzLevelFormula 0 = 1 := rfl

/-- At $m = 1$, `stolzLevelFormula` evaluates to $2$. -/
@[simp, grind =]
lemma stolzLevelFormula_one : stolzLevelFormula 1 = 2 := rfl

/-- At $m = 2$, `stolzLevelFormula` evaluates to $3$. -/
@[simp, grind =]
lemma stolzLevelFormula_two : stolzLevelFormula 2 = 3 := rfl

/-- At $m = 1$, `stolzLevelFormula` ($2$) differs from `unsplitStolzFormula` ($3$). -/
theorem stolzLevelFormula_one_ne_unsplitStolzFormula :
    stolzLevelFormula 1 ≠ unsplitStolzFormula 1 := by
  decide

/-- For every $m \neq 1$, `stolzLevelFormula m` coincides with `unsplitStolzFormula m`. -/
lemma stolzLevelFormula_eq_unsplitStolzFormula_of_ne_one {m : ℕ} (hm : m ≠ 1) :
    stolzLevelFormula m = unsplitStolzFormula m := by
  simp [stolzLevelFormula, hm]

/-- For every odd natural number $m \neq 1$, `stolzLevelFormula m` equals $m + 2$. -/
lemma stolzLevelFormula_of_odd_of_ne_one {m : ℕ} (hm_odd : m % 2 = 1) (hm : m ≠ 1) :
    stolzLevelFormula m = m + 2 := by
  rw [stolzLevelFormula_eq_unsplitStolzFormula_of_ne_one hm, unsplitStolzFormula_of_odd hm_odd]

/-- For every $m \in \mathbb{N}$, `stolzLevelFormula m` is at least $m + 1$. -/
theorem add_one_le_stolzLevelFormula (m : ℕ) : m + 1 ≤ stolzLevelFormula m := by
  by_cases hm : m = 1
  · subst hm; decide
  · rw [stolzLevelFormula_eq_unsplitStolzFormula_of_ne_one hm]
    exact add_one_le_unsplitStolzFormula m

/-- For every $m \in \mathbb{N}$, `stolzLevelFormula m` is at most $m + 3$. -/
lemma stolzLevelFormula_le_add_three (m : ℕ) : stolzLevelFormula m ≤ m + 3 := by
  by_cases hm : m = 1
  · subst hm; decide
  · rw [stolzLevelFormula_eq_unsplitStolzFormula_of_ne_one hm]
    exact unsplitStolzFormula_le_add_three m

/-- For every $m \in \mathbb{N}$, `stolzLevelFormula m` is strictly positive. -/
lemma stolzLevelFormula_pos (m : ℕ) : 0 < stolzLevelFormula m :=
  Nat.lt_of_lt_of_le (Nat.succ_pos m) (add_one_le_stolzLevelFormula m)

/-- For every $m \in \mathbb{N}$, `stolzLevelFormula m` is at least $1$. -/
lemma one_le_stolzLevelFormula (m : ℕ) : 1 ≤ stolzLevelFormula m :=
  stolzLevelFormula_pos m

/-- For every $m \ge 1$, `stolzLevelFormula m` is at least $2$. -/
theorem two_le_stolzLevelFormula {m : ℕ} (hm : 1 ≤ m) : 2 ≤ stolzLevelFormula m :=
  Nat.le_trans (Nat.add_le_add_right hm 1) (add_one_le_stolzLevelFormula m)

/-- For every $m \ge 2$, `stolzLevelFormula m` is at least $3$. -/
theorem three_le_stolzLevelFormula {m : ℕ} (hm : 2 ≤ m) : 3 ≤ stolzLevelFormula m :=
  Nat.le_trans (Nat.add_le_add_right hm 1) (add_one_le_stolzLevelFormula m)

/-- The $4$-periodic Stolz offset on $k \in \mathbb{N}$ governing
$\mathrm{level}(\mathbb{RP}^{4k-1})$, equal to $1$ if $k \equiv 0, 1 \pmod 4$, $2$ if
$k \equiv 2 \pmod 4$, and $3$ if $k \equiv 3 \pmod 4$. -/
@[expose] def stolzOffsetFour (k : ℕ) : ℕ :=
  if k % 4 = 0 ∨ k % 4 = 1 then 1
  else if k % 4 = 2 then 2
  else 3

/-- Explicit piecewise formula for `stolzOffsetFour`. -/
lemma stolzOffsetFour_def (k : ℕ) :
    stolzOffsetFour k = if k % 4 = 0 ∨ k % 4 = 1 then 1 else if k % 4 = 2 then 2 else 3 :=
  rfl

/-- At $k = 0$, `stolzOffsetFour` evaluates to $1$. -/
@[simp, grind =]
lemma stolzOffsetFour_zero : stolzOffsetFour 0 = 1 := rfl

/-- At $k = 1$, `stolzOffsetFour` evaluates to $1$. -/
@[simp, grind =]
lemma stolzOffsetFour_one : stolzOffsetFour 1 = 1 := rfl

/-- At $k = 2$, `stolzOffsetFour` evaluates to $2$. -/
@[simp, grind =]
lemma stolzOffsetFour_two : stolzOffsetFour 2 = 2 := rfl

/-- At $k = 3$, `stolzOffsetFour` evaluates to $3$. -/
@[simp, grind =]
lemma stolzOffsetFour_three : stolzOffsetFour 3 = 3 := rfl

/-- Whenever $k \equiv 0 \pmod 4$, `stolzOffsetFour k` equals $1$. -/
@[simp, grind =]
lemma stolzOffsetFour_of_mod_four_eq_zero {k : ℕ} (hk : k % 4 = 0) : stolzOffsetFour k = 1 := by
  simp [stolzOffsetFour, hk]

/-- Whenever $k \equiv 1 \pmod 4$, `stolzOffsetFour k` equals $1$. -/
@[simp, grind =]
lemma stolzOffsetFour_of_mod_four_eq_one {k : ℕ} (hk : k % 4 = 1) : stolzOffsetFour k = 1 := by
  simp [stolzOffsetFour, hk]

/-- Whenever $k \equiv 2 \pmod 4$, `stolzOffsetFour k` equals $2$. -/
@[simp, grind =]
lemma stolzOffsetFour_of_mod_four_eq_two {k : ℕ} (hk : k % 4 = 2) : stolzOffsetFour k = 2 := by
  simp [stolzOffsetFour, hk]

/-- Whenever $k \equiv 3 \pmod 4$, `stolzOffsetFour k` equals $3$. -/
@[simp, grind =]
lemma stolzOffsetFour_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) : stolzOffsetFour k = 3 := by
  simp [stolzOffsetFour, hk]

/-- The Stolz offset `stolzOffsetFour` is $4$-periodic. -/
@[simp, grind =]
lemma stolzOffsetFour_add_four (k : ℕ) : stolzOffsetFour (k + 4) = stolzOffsetFour k := by
  simp [stolzOffsetFour_def]

/-- For every $k \in \mathbb{N}$, `stolzOffsetFour k` is at least $1$. -/
lemma one_le_stolzOffsetFour (k : ℕ) : 1 ≤ stolzOffsetFour k := by
  unfold stolzOffsetFour; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `stolzOffsetFour k` is at most $3$. -/
lemma stolzOffsetFour_le_three (k : ℕ) : stolzOffsetFour k ≤ 3 := by
  unfold stolzOffsetFour; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `stolzLevelFormula (2 * k)` equals
$2k + \delta_{\mathrm{Stolz}}(k)$. -/
theorem stolzLevelFormula_two_mul (k : ℕ) :
    stolzLevelFormula (2 * k) = 2 * k + stolzOffsetFour k := by
  unfold stolzLevelFormula unsplitStolzFormula stolzOffsetFour; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `stolzLevelFormula (2 * k)` is at least $2k + 1$. -/
lemma two_mul_add_one_le_stolzLevelFormula_two_mul (k : ℕ) :
    2 * k + 1 ≤ stolzLevelFormula (2 * k) := by
  rw [stolzLevelFormula_two_mul]
  exact Nat.add_le_add_left (one_le_stolzOffsetFour k) (2 * k)

/-- For every $k \ge 1$, `stolzLevelFormula (2 * k)` is at most $3k$. -/
theorem stolzLevelFormula_two_mul_le_three_mul {k : ℕ} (hk : 1 ≤ k) :
    stolzLevelFormula (2 * k) ≤ 3 * k := by
  rw [stolzLevelFormula_two_mul]
  unfold stolzOffsetFour; split_ifs <;> omega

end StolzFormulas

section FurutaKametaniFormulas

/-- The $4$-periodic Furuta–Kametani residue offset on $k \in \mathbb{N}$, equal to $1$ when
$k \equiv 1 \pmod 4$, $2$ when $k \equiv 2 \pmod 4$, and $3$ when $k \equiv 0, 3 \pmod 4$. -/
@[expose] def furutaKametaniOffset (k : ℕ) : ℕ :=
  if k % 4 = 1 then 1 else if k % 4 = 2 then 2 else 3

/-- Explicit piecewise formula for `furutaKametaniOffset`. -/
lemma furutaKametaniOffset_def (k : ℕ) :
    furutaKametaniOffset k = if k % 4 = 1 then 1 else if k % 4 = 2 then 2 else 3 :=
  rfl

/-- The Furuta–Kametani arithmetic level formula on $k \in \mathbb{N}$ for $\mathbb{RP}^{4k-1}$
and $\mathbb{CP}^{2k-1}$, defined as $2k + \delta_{\mathrm{FK}}(k)$. -/
@[expose] def furutaKametaniFormula (k : ℕ) : ℕ :=
  2 * k + furutaKametaniOffset k

/-- Explicit decomposition of `furutaKametaniFormula` as $2k$ plus `furutaKametaniOffset`. -/
lemma furutaKametaniFormula_def (k : ℕ) :
    furutaKametaniFormula k = 2 * k + furutaKametaniOffset k :=
  rfl

/-- At $k = 0$, `furutaKametaniOffset` evaluates to $3$. -/
@[simp, grind =]
lemma furutaKametaniOffset_zero : furutaKametaniOffset 0 = 3 := rfl

/-- At $k = 1$, `furutaKametaniOffset` evaluates to $1$. -/
@[simp, grind =]
lemma furutaKametaniOffset_one : furutaKametaniOffset 1 = 1 := rfl

/-- At $k = 2$, `furutaKametaniOffset` evaluates to $2$. -/
@[simp, grind =]
lemma furutaKametaniOffset_two : furutaKametaniOffset 2 = 2 := rfl

/-- At $k = 3$, `furutaKametaniOffset` evaluates to $3$. -/
@[simp, grind =]
lemma furutaKametaniOffset_three : furutaKametaniOffset 3 = 3 := rfl

/-- Whenever $k \equiv 0 \pmod 4$, `furutaKametaniOffset k` equals $3$. -/
@[simp, grind =]
lemma furutaKametaniOffset_of_mod_four_eq_zero {k : ℕ} (hk : k % 4 = 0) :
    furutaKametaniOffset k = 3 := by
  simp [furutaKametaniOffset, hk]

/-- Whenever $k \equiv 1 \pmod 4$, `furutaKametaniOffset k` equals $1$. -/
@[simp, grind =]
lemma furutaKametaniOffset_of_mod_four_eq_one {k : ℕ} (hk : k % 4 = 1) :
    furutaKametaniOffset k = 1 := by
  simp [furutaKametaniOffset, hk]

/-- Whenever $k \equiv 2 \pmod 4$, `furutaKametaniOffset k` equals $2$. -/
@[simp, grind =]
lemma furutaKametaniOffset_of_mod_four_eq_two {k : ℕ} (hk : k % 4 = 2) :
    furutaKametaniOffset k = 2 := by
  simp [furutaKametaniOffset, hk]

/-- Whenever $k \equiv 3 \pmod 4$, `furutaKametaniOffset k` equals $3$. -/
@[simp, grind =]
lemma furutaKametaniOffset_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) :
    furutaKametaniOffset k = 3 := by
  simp [furutaKametaniOffset, hk]

/-- The Furuta–Kametani residue offset `furutaKametaniOffset` is $4$-periodic. -/
@[simp, grind =]
lemma furutaKametaniOffset_add_four (k : ℕ) :
    furutaKametaniOffset (k + 4) = furutaKametaniOffset k := by
  simp [furutaKametaniOffset_def]

/-- For every $k \in \mathbb{N}$, `furutaKametaniOffset k` is at least $1$. -/
lemma one_le_furutaKametaniOffset (k : ℕ) : 1 ≤ furutaKametaniOffset k := by
  unfold furutaKametaniOffset; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `furutaKametaniOffset k` is at most $3$. -/
lemma furutaKametaniOffset_le_three (k : ℕ) : furutaKametaniOffset k ≤ 3 := by
  unfold furutaKametaniOffset; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `stolzOffsetFour k` is at most `furutaKametaniOffset k`. -/
theorem stolzOffsetFour_le_furutaKametaniOffset (k : ℕ) :
    stolzOffsetFour k ≤ furutaKametaniOffset k := by
  unfold stolzOffsetFour furutaKametaniOffset; split_ifs <;> omega

/-- Whenever $k \not\equiv 0 \pmod 4$, `furutaKametaniOffset k` equals `stolzOffsetFour k`. -/
theorem furutaKametaniOffset_eq_stolzOffsetFour_of_mod_four_ne_zero {k : ℕ} (h : k % 4 ≠ 0) :
    furutaKametaniOffset k = stolzOffsetFour k := by
  unfold furutaKametaniOffset stolzOffsetFour; split_ifs <;> omega

/-- Whenever $k \equiv 0 \pmod 4$, `furutaKametaniOffset k` equals `stolzOffsetFour k + 2`. -/
theorem furutaKametaniOffset_eq_stolzOffsetFour_add_two_of_mod_four_eq_zero {k : ℕ}
    (h : k % 4 = 0) :
    furutaKametaniOffset k = stolzOffsetFour k + 2 := by
  simp [h]

/-- At $k = 0$, `furutaKametaniFormula` evaluates to $3$. -/
@[simp, grind =]
lemma furutaKametaniFormula_zero : furutaKametaniFormula 0 = 3 := rfl

/-- At $k = 1$, `furutaKametaniFormula` evaluates to $3$. -/
@[simp, grind =]
lemma furutaKametaniFormula_one : furutaKametaniFormula 1 = 3 := rfl

/-- At $k = 2$, `furutaKametaniFormula` evaluates to $6$. -/
@[simp, grind =]
lemma furutaKametaniFormula_two : furutaKametaniFormula 2 = 6 := rfl

/-- At $k = 3$, `furutaKametaniFormula` evaluates to $9$. -/
@[simp, grind =]
lemma furutaKametaniFormula_three : furutaKametaniFormula 3 = 9 := rfl

/-- Whenever $k \equiv 0 \pmod 4$, `furutaKametaniFormula k` equals $2k + 3$. -/
@[simp, grind =]
lemma furutaKametaniFormula_of_mod_four_eq_zero {k : ℕ} (hk : k % 4 = 0) :
    furutaKametaniFormula k = 2 * k + 3 := by
  rw [furutaKametaniFormula_def, furutaKametaniOffset_of_mod_four_eq_zero hk]

/-- Whenever $k \equiv 1 \pmod 4$, `furutaKametaniFormula k` equals $2k + 1$. -/
@[simp, grind =]
lemma furutaKametaniFormula_of_mod_four_eq_one {k : ℕ} (hk : k % 4 = 1) :
    furutaKametaniFormula k = 2 * k + 1 := by
  rw [furutaKametaniFormula_def, furutaKametaniOffset_of_mod_four_eq_one hk]

/-- Whenever $k \equiv 2 \pmod 4$, `furutaKametaniFormula k` equals $2k + 2$. -/
@[simp, grind =]
lemma furutaKametaniFormula_of_mod_four_eq_two {k : ℕ} (hk : k % 4 = 2) :
    furutaKametaniFormula k = 2 * k + 2 := by
  rw [furutaKametaniFormula_def, furutaKametaniOffset_of_mod_four_eq_two hk]

/-- Whenever $k \equiv 3 \pmod 4$, `furutaKametaniFormula k` equals $2k + 3$. -/
@[simp, grind =]
lemma furutaKametaniFormula_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) :
    furutaKametaniFormula k = 2 * k + 3 := by
  rw [furutaKametaniFormula_def, furutaKametaniOffset_of_mod_four_eq_three hk]

/-- Shifting $k$ by $4$ adds $8$ to `furutaKametaniFormula`. -/
@[simp, grind =]
lemma furutaKametaniFormula_add_four (k : ℕ) :
    furutaKametaniFormula (k + 4) = furutaKametaniFormula k + 8 := by
  rw [furutaKametaniFormula_def, furutaKametaniFormula_def, furutaKametaniOffset_add_four]
  omega

/-- For every $k \in \mathbb{N}$, `furutaKametaniFormula k` is at least $2k + 1$. -/
lemma two_mul_add_one_le_furutaKametaniFormula (k : ℕ) :
    2 * k + 1 ≤ furutaKametaniFormula k :=
  Nat.add_le_add_left (one_le_furutaKametaniOffset k) (2 * k)

/-- For every $k \in \mathbb{N}$, `furutaKametaniFormula k` is at least $1$. -/
theorem one_le_furutaKametaniFormula (k : ℕ) : 1 ≤ furutaKametaniFormula k :=
  Nat.le_trans (Nat.le_add_left 1 (2 * k)) (two_mul_add_one_le_furutaKametaniFormula k)

/-- For every $k \in \mathbb{N}$, `furutaKametaniFormula k` is at least $3$. -/
theorem three_le_furutaKametaniFormula (k : ℕ) : 3 ≤ furutaKametaniFormula k := by
  rcases k with _ | k'
  · exact Nat.le_refl 3
  · have h := two_mul_add_one_le_furutaKametaniFormula (k' + 1); omega

/-- For every $k \in \mathbb{N}$, `stolzLevelFormula (2 * k)` is at most
`furutaKametaniFormula k`. -/
theorem stolzLevelFormula_two_mul_le_furutaKametaniFormula (k : ℕ) :
    stolzLevelFormula (2 * k) ≤ furutaKametaniFormula k := by
  rw [stolzLevelFormula_two_mul, furutaKametaniFormula_def]
  exact Nat.add_le_add_left (stolzOffsetFour_le_furutaKametaniOffset k) (2 * k)

/-- Whenever $k \not\equiv 0 \pmod 4$, `furutaKametaniFormula k` coincides with
`stolzLevelFormula (2 * k)`. -/
theorem furutaKametaniFormula_eq_stolzLevelFormula_of_mod_four_ne_zero {k : ℕ} (h : k % 4 ≠ 0) :
    furutaKametaniFormula k = stolzLevelFormula (2 * k) := by
  rw [furutaKametaniFormula_def, stolzLevelFormula_two_mul,
    furutaKametaniOffset_eq_stolzOffsetFour_of_mod_four_ne_zero h]

/-- Whenever $k \equiv 0 \pmod 4$, `furutaKametaniFormula k` equals
`stolzLevelFormula (2 * k) + 2`. -/
theorem furutaKametaniFormula_eq_stolzLevelFormula_add_two_of_mod_four_eq_zero {k : ℕ}
    (hk : k % 4 = 0) :
    furutaKametaniFormula k = stolzLevelFormula (2 * k) + 2 := by
  rw [furutaKametaniFormula_def, stolzLevelFormula_two_mul,
    furutaKametaniOffset_eq_stolzOffsetFour_add_two_of_mod_four_eq_zero hk, ← Nat.add_assoc]

end FurutaKametaniFormulas

section JohnJonesComparison

/-- The John Jones residue offset on $k \in \mathbb{N}$ in John Jones's conjecture for the
$\mathbb{Z}/2\mathbb{Z}$-level of $\mathbb{CP}^{2k-1}$, equal to $1$ at $k = 1$, $2$ for
$k \equiv 1, 2 \pmod 4$ with $k > 1$, $3$ for $k \equiv 3 \pmod 4$, and $4$ for
$k \equiv 0 \pmod 4$. -/
@[expose] def johnJonesOffset (k : ℕ) : ℕ :=
  if k = 1 then 1
  else if k % 4 = 1 ∨ k % 4 = 2 then 2
  else if k % 4 = 3 then 3
  else 4

/-- Explicit piecewise formula for `johnJonesOffset`. -/
lemma johnJonesOffset_def (k : ℕ) :
    johnJonesOffset k =
      if k = 1 then 1 else if k % 4 = 1 ∨ k % 4 = 2 then 2 else if k % 4 = 3 then 3 else 4 :=
  rfl

/-- The John Jones arithmetic level formula on $k \in \mathbb{N}$, defined as
$2k + \delta_{\mathrm{JJ}}(k)$. -/
@[expose] def johnJonesFormula (k : ℕ) : ℕ :=
  2 * k + johnJonesOffset k

/-- Explicit decomposition of `johnJonesFormula` as $2k$ plus `johnJonesOffset`. -/
lemma johnJonesFormula_def (k : ℕ) :
    johnJonesFormula k = 2 * k + johnJonesOffset k :=
  rfl

/-- At $k = 0$, `johnJonesOffset` evaluates to $4$. -/
@[simp, grind =]
lemma johnJonesOffset_zero : johnJonesOffset 0 = 4 := rfl

/-- At $k = 1$, `johnJonesOffset` evaluates to $1$. -/
@[simp, grind =]
lemma johnJonesOffset_one : johnJonesOffset 1 = 1 := rfl

/-- At $k = 2$, `johnJonesOffset` evaluates to $2$. -/
@[simp, grind =]
lemma johnJonesOffset_two : johnJonesOffset 2 = 2 := rfl

/-- At $k = 3$, `johnJonesOffset` evaluates to $3$. -/
@[simp, grind =]
lemma johnJonesOffset_three : johnJonesOffset 3 = 3 := rfl

/-- Whenever $k \equiv 0 \pmod 4$, `johnJonesOffset k` equals $4$. -/
@[simp, grind =]
lemma johnJonesOffset_of_mod_four_eq_zero {k : ℕ} (hk : k % 4 = 0) : johnJonesOffset k = 4 := by
  unfold johnJonesOffset; split_ifs <;> omega

/-- Whenever $k > 1$ and $k \equiv 1 \pmod 4$, `johnJonesOffset k` equals $2$. -/
@[simp, grind =]
lemma johnJonesOffset_of_mod_four_eq_one_of_one_lt {k : ℕ} (hk1 : 1 < k) (hk : k % 4 = 1) :
    johnJonesOffset k = 2 := by
  unfold johnJonesOffset; split_ifs <;> omega

/-- Whenever $k \equiv 2 \pmod 4$, `johnJonesOffset k` equals $2$. -/
@[simp, grind =]
lemma johnJonesOffset_of_mod_four_eq_two {k : ℕ} (hk : k % 4 = 2) : johnJonesOffset k = 2 := by
  unfold johnJonesOffset; split_ifs <;> omega

/-- Whenever $k \equiv 3 \pmod 4$, `johnJonesOffset k` equals $3$. -/
@[simp, grind =]
lemma johnJonesOffset_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) : johnJonesOffset k = 3 := by
  unfold johnJonesOffset; split_ifs <;> omega

/-- For every $k \neq 1$, shifting $k$ by $4$ preserves `johnJonesOffset`. -/
lemma johnJonesOffset_add_four_of_ne_one {k : ℕ} (hk : k ≠ 1) :
    johnJonesOffset (k + 4) = johnJonesOffset k := by
  unfold johnJonesOffset; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `johnJonesOffset k` is at least $1$. -/
lemma one_le_johnJonesOffset (k : ℕ) : 1 ≤ johnJonesOffset k := by
  unfold johnJonesOffset; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `johnJonesOffset k` is at most $4$. -/
lemma johnJonesOffset_le_four (k : ℕ) : johnJonesOffset k ≤ 4 := by
  unfold johnJonesOffset; split_ifs <;> omega

/-- At $k = 0$, `johnJonesFormula` evaluates to $4$. -/
@[simp, grind =]
lemma johnJonesFormula_zero : johnJonesFormula 0 = 4 := rfl

/-- At $k = 1$, `johnJonesFormula` evaluates to $3$. -/
@[simp, grind =]
lemma johnJonesFormula_one : johnJonesFormula 1 = 3 := rfl

/-- At $k = 2$, `johnJonesFormula` evaluates to $6$. -/
@[simp, grind =]
lemma johnJonesFormula_two : johnJonesFormula 2 = 6 := rfl

/-- At $k = 3$, `johnJonesFormula` evaluates to $9$. -/
@[simp, grind =]
lemma johnJonesFormula_three : johnJonesFormula 3 = 9 := rfl

/-- Whenever $k \equiv 0 \pmod 4$, `johnJonesFormula k` equals $2k + 4$. -/
@[simp, grind =]
lemma johnJonesFormula_of_mod_four_eq_zero {k : ℕ} (hk : k % 4 = 0) :
    johnJonesFormula k = 2 * k + 4 := by
  rw [johnJonesFormula_def, johnJonesOffset_of_mod_four_eq_zero hk]

/-- Whenever $k > 1$ and $k \equiv 1 \pmod 4$, `johnJonesFormula k` equals $2k + 2$. -/
@[simp, grind =]
lemma johnJonesFormula_of_mod_four_eq_one_of_one_lt {k : ℕ} (hk1 : 1 < k) (hk : k % 4 = 1) :
    johnJonesFormula k = 2 * k + 2 := by
  rw [johnJonesFormula_def, johnJonesOffset_of_mod_four_eq_one_of_one_lt hk1 hk]

/-- Whenever $k \equiv 2 \pmod 4$, `johnJonesFormula k` equals $2k + 2$. -/
@[simp, grind =]
lemma johnJonesFormula_of_mod_four_eq_two {k : ℕ} (hk : k % 4 = 2) :
    johnJonesFormula k = 2 * k + 2 := by
  rw [johnJonesFormula_def, johnJonesOffset_of_mod_four_eq_two hk]

/-- Whenever $k \equiv 3 \pmod 4$, `johnJonesFormula k` equals $2k + 3$. -/
@[simp, grind =]
lemma johnJonesFormula_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) :
    johnJonesFormula k = 2 * k + 3 := by
  rw [johnJonesFormula_def, johnJonesOffset_of_mod_four_eq_three hk]

/-- For every $k \neq 1$, shifting $k$ by $4$ adds $8$ to `johnJonesFormula`. -/
lemma johnJonesFormula_add_four_of_ne_one {k : ℕ} (hk : k ≠ 1) :
    johnJonesFormula (k + 4) = johnJonesFormula k + 8 := by
  rw [johnJonesFormula_def, johnJonesFormula_def, johnJonesOffset_add_four_of_ne_one hk]
  omega

/-- For every $k \in \mathbb{N}$, `johnJonesFormula k` is at least $2k + 1$. -/
lemma two_mul_add_one_le_johnJonesFormula (k : ℕ) : 2 * k + 1 ≤ johnJonesFormula k :=
  Nat.add_le_add_left (one_le_johnJonesOffset k) (2 * k)

/-- For every $k \in \mathbb{N}$, `johnJonesFormula k` is at least $1$. -/
lemma one_le_johnJonesFormula (k : ℕ) : 1 ≤ johnJonesFormula k :=
  Nat.le_trans (Nat.le_add_left 1 (2 * k)) (two_mul_add_one_le_johnJonesFormula k)

/-- For every $k \in \mathbb{N}$, `furutaKametaniOffset k` is at most `johnJonesOffset k`. -/
theorem furutaKametaniOffset_le_johnJonesOffset (k : ℕ) :
    furutaKametaniOffset k ≤ johnJonesOffset k := by
  unfold furutaKametaniOffset johnJonesOffset; split_ifs <;> omega

/-- For every $k \in \mathbb{N}$, `stolzOffsetFour k` is at most `johnJonesOffset k`. -/
theorem stolzOffsetFour_le_johnJonesOffset (k : ℕ) :
    stolzOffsetFour k ≤ johnJonesOffset k :=
  Nat.le_trans (stolzOffsetFour_le_furutaKametaniOffset k)
    (furutaKametaniOffset_le_johnJonesOffset k)

/-- For every $k \in \mathbb{N}$, `furutaKametaniFormula k` is at most `johnJonesFormula k`. -/
theorem furutaKametaniFormula_le_johnJonesFormula (k : ℕ) :
    furutaKametaniFormula k ≤ johnJonesFormula k :=
  Nat.add_le_add_left (furutaKametaniOffset_le_johnJonesOffset k) (2 * k)

/-- For every $k \in \mathbb{N}$, `johnJonesFormula k` is at least $3$. -/
theorem three_le_johnJonesFormula (k : ℕ) : 3 ≤ johnJonesFormula k :=
  Nat.le_trans (three_le_furutaKametaniFormula k) (furutaKametaniFormula_le_johnJonesFormula k)

/-- For every $k \in \mathbb{N}$, `stolzLevelFormula (2 * k)` is at most `johnJonesFormula k`. -/
theorem stolzLevelFormula_two_mul_le_johnJonesFormula (k : ℕ) :
    stolzLevelFormula (2 * k) ≤ johnJonesFormula k :=
  Nat.le_trans (stolzLevelFormula_two_mul_le_furutaKametaniFormula k)
    (furutaKametaniFormula_le_johnJonesFormula k)

/-- Exact characterization of equality between `furutaKametaniFormula` and `johnJonesFormula`:
they coincide at $k$ if and only if $k = 1$ or $k \equiv 2, 3 \pmod 4$. -/
theorem furutaKametaniFormula_eq_johnJonesFormula_iff {k : ℕ} :
    furutaKametaniFormula k = johnJonesFormula k ↔ k = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
  unfold furutaKametaniFormula johnJonesFormula furutaKametaniOffset johnJonesOffset
  split_ifs <;> omega

/-- Whenever $k \equiv 2 \pmod 4$, `furutaKametaniFormula k` equals `johnJonesFormula k`. -/
theorem furutaKametaniFormula_eq_johnJonesFormula_of_mod_four_eq_two {k : ℕ} (hk : k % 4 = 2) :
    furutaKametaniFormula k = johnJonesFormula k :=
  furutaKametaniFormula_eq_johnJonesFormula_iff.mpr (Or.inr (Or.inl hk))

/-- Whenever $k \equiv 3 \pmod 4$, `furutaKametaniFormula k` equals `johnJonesFormula k`. -/
theorem furutaKametaniFormula_eq_johnJonesFormula_of_mod_four_eq_three {k : ℕ} (hk : k % 4 = 3) :
    furutaKametaniFormula k = johnJonesFormula k :=
  furutaKametaniFormula_eq_johnJonesFormula_iff.mpr (Or.inr (Or.inr hk))

/-- For $1 \le k \le 3$, `furutaKametaniFormula k` coincides with `johnJonesFormula k`. -/
theorem furutaKametaniFormula_eq_johnJonesFormula_of_le_three {k : ℕ} (hk1 : 1 ≤ k)
    (hk3 : k ≤ 3) :
    furutaKametaniFormula k = johnJonesFormula k :=
  furutaKametaniFormula_eq_johnJonesFormula_iff.mpr (by omega)

/-- Exact characterization of strict inequality between `furutaKametaniFormula` and
`johnJonesFormula`: `furutaKametaniFormula k < johnJonesFormula k` if and only if
$k \equiv 0 \pmod 4$ or ($k > 1$ and $k \equiv 1 \pmod 4$). -/
theorem furutaKametaniFormula_lt_johnJonesFormula_iff {k : ℕ} :
    furutaKametaniFormula k < johnJonesFormula k ↔ k % 4 = 0 ∨ (1 < k ∧ k % 4 = 1) := by
  unfold furutaKametaniFormula johnJonesFormula furutaKametaniOffset johnJonesOffset
  split_ifs <;> omega

/-- Whenever $k \equiv 0 \pmod 4$, `furutaKametaniFormula k` is strictly less than
`johnJonesFormula k`. -/
theorem furutaKametaniFormula_lt_johnJonesFormula_of_mod_four_eq_zero {k : ℕ} (hk : k % 4 = 0) :
    furutaKametaniFormula k < johnJonesFormula k :=
  furutaKametaniFormula_lt_johnJonesFormula_iff.mpr (Or.inl hk)

/-- Whenever $k > 1$ and $k \equiv 1 \pmod 4$, `furutaKametaniFormula k` is strictly less than
`johnJonesFormula k`. -/
theorem furutaKametaniFormula_lt_johnJonesFormula_of_mod_four_eq_one {k : ℕ} (hk1 : 1 < k)
    (hk : k % 4 = 1) :
    furutaKametaniFormula k < johnJonesFormula k :=
  furutaKametaniFormula_lt_johnJonesFormula_iff.mpr (Or.inr ⟨hk1, hk⟩)

/-- For $k \ge 1$, `johnJonesFormula k` equals $3k$ if and only if $k \le 4$. -/
theorem johnJonesFormula_eq_three_mul_iff {k : ℕ} (hk : 1 ≤ k) :
    johnJonesFormula k = 3 * k ↔ k ≤ 4 := by
  unfold johnJonesFormula johnJonesOffset; split_ifs <;> omega

/-- For $1 \le k \le 4$, `johnJonesFormula k` equals $3k$. -/
theorem johnJonesFormula_eq_three_mul_of_le_four {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    johnJonesFormula k = 3 * k :=
  (johnJonesFormula_eq_three_mul_iff hk1).mpr hk4

/-- For $k \ge 5$, `johnJonesFormula k` is strictly less than $3k$. -/
theorem johnJonesFormula_lt_three_mul_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    johnJonesFormula k < 3 * k := by
  unfold johnJonesFormula johnJonesOffset; split_ifs <;> omega

/-- For every $k \ge 1$, `johnJonesFormula k` is at most $3k$. -/
theorem johnJonesFormula_le_three_mul {k : ℕ} (hk : 1 ≤ k) : johnJonesFormula k ≤ 3 * k := by
  by_cases hk4 : k ≤ 4
  · exact Nat.le_of_eq (johnJonesFormula_eq_three_mul_of_le_four hk hk4)
  · exact Nat.le_of_lt (johnJonesFormula_lt_three_mul_of_five_le (by omega))

/-- For $k \ge 1$, `furutaKametaniFormula k` equals $3k$ if and only if $k \le 3$. -/
theorem furutaKametaniFormula_eq_three_mul_iff {k : ℕ} (hk : 1 ≤ k) :
    furutaKametaniFormula k = 3 * k ↔ k ≤ 3 := by
  unfold furutaKametaniFormula furutaKametaniOffset; split_ifs <;> omega

/-- For every $k \ge 1$, `furutaKametaniFormula k` is at most $3k$. -/
theorem furutaKametaniFormula_le_three_mul {k : ℕ} (hk : 1 ≤ k) :
    furutaKametaniFormula k ≤ 3 * k :=
  Nat.le_trans (furutaKametaniFormula_le_johnJonesFormula k) (johnJonesFormula_le_three_mul hk)

/-- For $k \ge 4$, `furutaKametaniFormula k` is strictly less than $3k$. -/
theorem furutaKametaniFormula_lt_three_mul_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    furutaKametaniFormula k < 3 * k := by
  have h := furutaKametaniOffset_le_three k
  rw [furutaKametaniFormula_def]; omega

end JohnJonesComparison

end PaperLib.Topology.BorsukUlam
