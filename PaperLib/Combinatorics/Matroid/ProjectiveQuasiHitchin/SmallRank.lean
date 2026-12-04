/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.KazhdanLusztigStanley
public import PaperLib.Algebra.Polynomial.LefschetzPolynomial

import Mathlib.Data.Finset.Interval

/-!
# Low-Rank Kazhdan–Lusztig–Stanley Formulas, Lefschetz Positivity, and Sign Witnesses

Closed universal formulas for the Möbius function, characteristic $P$-kernel, classical left
Kazhdan–Lusztig–Stanley (KLS) function, and Proudfoot–Wakefield–Young $Z$-function on intervals of
relative rank at most $3$ in any locally finite `ℤ`-graded partial order, proved unconditionally
under standard Lean axioms:

- Interval rank fibers (`PaperLib.IncidenceAlgebra.intervalRankFinset`), Whitney counts
  (`PaperLib.IncidenceAlgebra.whitneyCount`), positivity
  (`PaperLib.IncidenceAlgebra.whitneyCount_pos_of_le`), and order-dual symmetry
  (`PaperLib.IncidenceAlgebra.whitneyCount_eq_of_orderIso_dual`).
- Universal constant-term identity $(f_L(a, b))_0 = 1$
  (`PaperLib.IncidenceAlgebra.IsLeftKLS.coeff_zero_of_charKernel`), unit triviality $f_L(a, b) = 1$
  for relative rank $\le 2$ (`PaperLib.IncidenceAlgebra.leftKLS_charKernel_of_relRank_le_two`), and
  closed rank-$1$ and rank-$2$ formulas for `mu`, `charKernel`, and `zFunction`.
- Rank-$3$ incidence cancellation $P_{\mathrm{KL}}(a, b) = 1 + (w_2 - w_1) X$ and
  $Z(a, b) = 1 + w_2 X + w_2 X^2 + X^3$
  (`PaperLib.IncidenceAlgebra.leftKLS_charKernel_of_relRank_eq_three`,
  `PaperLib.IncidenceAlgebra.zFunction_charKernel_of_relRank_eq_three`) and self-dual linear
  vanishing (`PaperLib.IncidenceAlgebra.leftKLS_charKernel_eq_one_of_orderIso_dual`).
- Unconditional Hard Lefschetz positivity of $Z(\zeta, P_{\mathrm{KL}})(a, b)$ up to rank $3$ over
  ordered rings (`PaperLib.IncidenceAlgebra.isLefschetzAt_zFunction_charKernel_of_relRank_le_three`)
  and finite rank-$3$ bounded poset sign witnesses over `ℤ`
  (`PaperLib.IncidenceAlgebra.UniformThreeFourFlat` with $1 + 2 X$ and
  `PaperLib.IncidenceAlgebra.NegativeKLPoset` with $1 - X$).

## Main definitions

* `PaperLib.IncidenceAlgebra.intervalRankFinset`, `PaperLib.IncidenceAlgebra.whitneyCount`:
  rank-$k$ stratum and Whitney number $w_k(a, b)$ of `[a, b]` in a locally finite `ℤ`-graded poset.
* `PaperLib.IncidenceAlgebra.UniformThreeFourFlat`: flat poset of the rank-$3$ uniform matroid
  $U_{3, 4}$ realizing $P_{\mathrm{KL}}(\bot, \top) = 1 + 2 X$ over `ℤ`.
* `PaperLib.IncidenceAlgebra.NegativeKLPoset`: $5$-element rank-$3$ bounded poset realizing
  $P_{\mathrm{KL}}(\bot, \top) = 1 - X$ over `ℤ`.

## Main results

* `PaperLib.IncidenceAlgebra.whitneyCount_zero_of_le`,
  `PaperLib.IncidenceAlgebra.whitneyCount_relRank_of_le`,
  `PaperLib.IncidenceAlgebra.whitneyCount_pos_of_le`,
  `PaperLib.IncidenceAlgebra.relRank_orderIso_dual_Icc`,
  `PaperLib.IncidenceAlgebra.whitneyCount_eq_of_orderIso_dual`,
  `PaperLib.IncidenceAlgebra.whitneyCount_one_eq_two_of_orderIso_dual`: Whitney counts, positivity,
  and order-dual symmetry on closed intervals.
* `PaperLib.IncidenceAlgebra.mu_of_relRank_eq_one`,
  `PaperLib.IncidenceAlgebra.mu_of_relRank_eq_two`,
  `PaperLib.IncidenceAlgebra.charKernel_of_relRank_eq_one`,
  `PaperLib.IncidenceAlgebra.charKernel_of_relRank_eq_two`: closed low-rank Möbius and
  characteristic kernel formulas.
* `PaperLib.IncidenceAlgebra.IsLeftKLS.coeff_zero_of_charKernel`,
  `PaperLib.IncidenceAlgebra.coeff_zero_leftKLS_charKernel`,
  `PaperLib.IncidenceAlgebra.IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two`,
  `PaperLib.IncidenceAlgebra.leftKLS_charKernel_of_relRank_le_two`: universal constant term $1$ and
  triviality for relative rank at most $2$.
* `PaperLib.IncidenceAlgebra.IsLeftKLS.eq_of_charKernel_of_relRank_eq_three`,
  `PaperLib.IncidenceAlgebra.leftKLS_charKernel_of_relRank_eq_three`,
  `PaperLib.IncidenceAlgebra.IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_three`,
  `PaperLib.IncidenceAlgebra.zFunction_charKernel_of_relRank_eq_three`,
  `PaperLib.IncidenceAlgebra.leftKLS_charKernel_eq_one_of_orderIso_dual`: rank-$3$ incidence
  cancellation and self-dual linear vanishing.
* `PaperLib.IncidenceAlgebra.IsLeftKLS.isLefschetzAt_zFunction_of_charKernel_of_relRank_le_three`,
  `PaperLib.IncidenceAlgebra.isLefschetzAt_zFunction_charKernel_of_relRank_le_three`:
  unconditional Hard Lefschetz positivity of $Z(\zeta, P_{\mathrm{KL}})(a, b)$ up to rank $3$.
* `PaperLib.IncidenceAlgebra.UniformThreeFourFlat.leftKLS_charKernel_bot_top`,
  `PaperLib.IncidenceAlgebra.NegativeKLPoset.leftKLS_charKernel_bot_top`,
  `PaperLib.IncidenceAlgebra.NegativeKLPoset.coeff_one_leftKLS_charKernel_bot_top_neg`,
  `PaperLib.IncidenceAlgebra.NegativeKLPoset.isLefschetzAt_zFunction_charKernel_bot_top`: positive
  and negative linear KLS sign witnesses over `ℤ`.

## References

* [A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*][bjorner2005] (2005), Graduate Texts
  in Mathematics 231, Ch. 5 (Kazhdan–Lusztig and R-polynomials), ISBN 3-540-44238-3, MR2133266.
* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press, Ch. 1–2 (Flats and
  uniform matroids), doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 9780198566946.
* N. Proudfoot, M. Wakefield, and B. Young, *Intersection cohomology of the symmetric reciprocal
  plane* (2016), Journal of Algebraic Combinatorics 43(1), 129–138, Section 2 (Z-polynomials).
* R. P. Stanley, *Subdivisions and local h-vectors* (1992), Journal of the American Mathematical
  Society 5(4), 805–851, Section 6 (Kazhdan–Lusztig–Stanley polynomials).
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Ch. 3 (Incidence algebras and Möbius inversion), ISBN 978-1-107-60262-5.

## Tags

incidence algebra, Kazhdan-Lusztig-Stanley polynomial, Z-function, Whitney number, Lefschetz
-/

public section

open Finset OrderDual
open _root_.IncidenceAlgebra
open scoped Polynomial

namespace PaperLib.IncidenceAlgebra

/-! ### Part 1: Interval Rank Strata, Whitney Numbers, and Order-Dual Symmetry -/

section WhitneyCounts
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

/-- The finite stratum $\{z \in [a, b] \mid \mathrm{relRank}(a, z) = k\}$ of elements at relative
rank $k$ above $a$ inside a closed interval $[a, b]$. -/
def intervalRankFinset (a b : α) (k : ℕ) : Finset α := (Icc a b).filter (fun z ↦ relRank a z = k)

/-- Definitional equality for `PaperLib.IncidenceAlgebra.intervalRankFinset`. -/
lemma intervalRankFinset_def (a b : α) (k : ℕ) :
    intervalRankFinset a b k = (Icc a b).filter (fun z ↦ relRank a z = k) := by
  rw [intervalRankFinset]

/-- Membership characterization for `PaperLib.IncidenceAlgebra.intervalRankFinset`. -/
@[simp, grind =]
lemma mem_intervalRankFinset {a b z : α} {k : ℕ} :
    z ∈ intervalRankFinset a b k ↔ z ∈ Icc a b ∧ relRank a z = k := mem_filter

/-- The $k$-th Whitney count $w_k(a, b) = |\{z \in [a, b] \mid \mathrm{relRank}(a, z) = k\}|$ of an
interval $[a, b]$ in a locally finite `ℤ`-graded partial order. -/
def whitneyCount (a b : α) (k : ℕ) : ℕ := #(intervalRankFinset a b k)

/-- Definitional equality for `PaperLib.IncidenceAlgebra.whitneyCount`. -/
lemma whitneyCount_def (a b : α) (k : ℕ) :
    whitneyCount a b k = #(intervalRankFinset a b k) := by rw [whitneyCount]

private lemma intervalRankFinset_zero_of_le {a b : α} (hab : a ≤ b) :
    intervalRankFinset a b 0 = {a} := by
  ext z; rw [mem_intervalRankFinset, mem_singleton, mem_Icc]
  refine ⟨fun ⟨⟨haz, _⟩, hr⟩ ↦ ((relRank_eq_zero_iff_of_le haz).1 hr).symm, ?_⟩
  rintro rfl; exact ⟨⟨le_rfl, hab⟩, relRank_self z⟩

private lemma intervalRankFinset_relRank_of_le {a b : α} (hab : a ≤ b) :
    intervalRankFinset a b (relRank a b) = {b} := by
  ext z; rw [mem_intervalRankFinset, mem_singleton, mem_Icc]
  refine ⟨fun ⟨⟨haz, hzb⟩, hr⟩ ↦ ?_, ?_⟩
  · have hadd := relRank_add_relRank haz hzb
    exact (relRank_eq_zero_iff_of_le hzb).1 (by omega)
  · rintro rfl; exact ⟨⟨hab, le_rfl⟩, rfl⟩

/-- On any nonempty interval $a \le b$, the $0$-th Whitney count equals $1$. -/
@[simp]
theorem whitneyCount_zero_of_le {a b : α} (hab : a ≤ b) : whitneyCount a b 0 = 1 := by
  rw [whitneyCount_def, intervalRankFinset_zero_of_le hab, card_singleton]

/-- On any nonempty interval $a \le b$, the top Whitney count at `relRank a b` equals $1$. -/
theorem whitneyCount_relRank_of_le {a b : α} (hab : a ≤ b) :
    whitneyCount a b (relRank a b) = 1 := by
  rw [whitneyCount_def, intervalRankFinset_relRank_of_le hab, card_singleton]

/-- Every intermediate Whitney count $w_k(a, b)$ with $0 \le k \le \mathrm{relRank}(a, b)$ on a
nonempty interval $a \le b$ is strictly positive. -/
theorem whitneyCount_pos_of_le {a b : α} (hab : a ≤ b) {k : ℕ} (hk : k ≤ relRank a b) :
    0 < whitneyCount a b k := by
  obtain ⟨z, hz_mem, hzr, _⟩ := exists_mem_Icc_relRank_eq hab hk
  exact card_pos.2 ⟨z, mem_intervalRankFinset.2 ⟨hz_mem, hzr⟩⟩

private lemma sum_Icc_eq_sum_range_intervalRankFinset {M : Type*} [AddCommMonoid M]
    (a b : α) (g : α → M) :
    ∑ z ∈ Icc a b, g z = ∑ k ∈ range (relRank a b + 1), ∑ z ∈ intervalRankFinset a b k, g z := by
  refine (sum_fiberwise_of_maps_to (fun z hz ↦ ?_) g).symm
  obtain ⟨haz, hzb⟩ := mem_Icc.1 hz
  have hadd := relRank_add_relRank haz hzb
  exact mem_range.2 (by omega)

/-- On an interval of relative rank $1$, the open interval $(a, b)$ is empty. -/
theorem Ioo_eq_empty_of_relRank_eq_one {a b : α} (hr : relRank a b = 1) : Ioo a b = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro z hz; obtain ⟨haz, hzb⟩ := mem_Ioo.1 hz
  have haz_pos := relRank_pos_of_lt haz
  have hzb_pos := relRank_pos_of_lt hzb
  have hadd := relRank_add_relRank haz.le hzb.le
  omega

private lemma Icc_eq_pair_of_relRank_eq_one [DecidableEq α] {a b : α} (hab : a ≤ b)
    (hr : relRank a b = 1) : Icc a b = {a, b} := by
  ext z; rw [mem_Icc, mem_insert, mem_singleton]; refine ⟨fun ⟨haz, hzb⟩ ↦ ?_, ?_⟩
  · obtain rfl | haz_lt := haz.eq_or_lt; · exact .inl rfl
    obtain rfl | hzb_lt := hzb.eq_or_lt; · exact .inr rfl
    exact (notMem_empty z (Ioo_eq_empty_of_relRank_eq_one hr ▸ mem_Ioo.2 ⟨haz_lt, hzb_lt⟩)).elim
  · rintro (rfl | rfl); · exact ⟨le_rfl, hab⟩
    exact ⟨hab, le_rfl⟩

end WhitneyCounts

section OrderDualWhitney
variable {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [PartialOrder β] [LocallyFiniteOrder β] [GradeOrder ℤ β]

/-- An order anti-isomorphism $e : [a, b] \simeq_o [c, d]^{\mathrm{op}}$ between closed intervals
in locally finite `ℤ`-graded partial orders sends relative rank $k$ above $a$ to relative rank
$\mathrm{relRank}(c, d) - k$ above $c$. -/
theorem relRank_orderIso_dual_Icc {a b : α} {c d : β}
    (e : Icc a b ≃o (Icc c d)ᵒᵈ) (x : Icc a b) :
    relRank a x.1 + relRank c (ofDual (e x)).1 = relRank c d := by
  obtain ⟨hax, hxb⟩ := mem_Icc.1 x.2
  generalize hk : relRank a x.1 = k
  induction k generalizing x with
  | zero =>
    -- Step 1: Base case `relRank a x = 0`, so `x = a` maps to the top element `d`.
    let a' : Icc a b := ⟨a, mem_Icc.2 ⟨le_rfl, hax.trans hxb⟩⟩
    rw [show x = a' from Subtype.ext ((relRank_eq_zero_iff_of_le hax).1 hk).symm, zero_add]
    have hcd : c ≤ d := (mem_Icc.1 (ofDual (e a')).2).1.trans (mem_Icc.1 (ofDual (e a')).2).2
    let d_sub : Icc c d := ⟨d, mem_Icc.2 ⟨hcd, le_rfl⟩⟩
    have hd_eq : ofDual (e a') = d_sub := by
      refine le_antisymm (Subtype.coe_le_coe.1 (mem_Icc.1 (ofDual (e a')).2).2) ?_
      have h_le_a : a' ≤ e.symm (toDual d_sub) :=
        Subtype.coe_le_coe.1 (mem_Icc.1 (e.symm (toDual d_sub)).2).1
      exact (by simpa only [e.apply_symm_apply] using e.monotone h_le_a : e a' ≤ toDual d_sub)
    rw [hd_eq]
  | succ k ih =>
    -- Step 2: Inductive step: pick a lower cover `u ⋖ x`, dualize to `e x ⋖ e u`, and apply IH.
    obtain ⟨u, hu_mem, hau_rk, hux_rk⟩ :=
      exists_mem_Icc_relRank_eq hax (by omega : k ≤ relRank a x.1)
    obtain ⟨hau, hux⟩ := mem_Icc.1 hu_mem
    have hux_one : relRank u x.1 = 1 := by omega
    have hux_cov : u ⋖ x.1 := by
      rw [covBy_iff_lt_covBy_grade (𝕆 := ℤ)]
      refine ⟨hux.lt_of_ne (by rintro rfl; simp at hux_one), ?_⟩
      rw [Order.covBy_iff_add_one_eq]
      have h_int := intCast_relRank_of_le hux
      omega
    let u' : Icc a b := ⟨u, mem_Icc.2 ⟨hau, hux.trans hxb⟩⟩
    have he_lt : e u' < e x := e.lt_iff_lt.2 (Subtype.coe_lt_coe.1 hux_cov.lt)
    have hdual_cov : (ofDual (e x)).1 ⋖ (ofDual (e u')).1 := by
      refine ⟨Subtype.coe_lt_coe.2 (ofDual_lt_ofDual.2 he_lt), fun w hw1 hw2 ↦ ?_⟩
      let w_sub : Icc c d := ⟨w, mem_Icc.2
        ⟨(mem_Icc.1 (ofDual (e x)).2).1.trans hw1.le,
          hw2.le.trans (mem_Icc.1 (ofDual (e u')).2).2⟩⟩
      have hw2' : e u' < toDual w_sub := ofDual_lt_ofDual.1 (Subtype.coe_lt_coe.1 hw2)
      have hw1' : toDual w_sub < e x := ofDual_lt_ofDual.1 (Subtype.coe_lt_coe.1 hw1)
      have h1 : u' < e.symm (toDual w_sub) := by
        simpa only [e.symm_apply_apply] using e.symm.lt_iff_lt.2 hw2'
      have h2 : e.symm (toDual w_sub) < x := by
        simpa only [e.symm_apply_apply] using e.symm.lt_iff_lt.2 hw1'
      exact hux_cov.2 (Subtype.coe_lt_coe.2 h1) (Subtype.coe_lt_coe.2 h2)
    have hβ_rk := relRank_eq_one_of_covBy hdual_cov
    have hadd_β := relRank_add_relRank (mem_Icc.1 (ofDual (e x)).2).1 hdual_cov.le
    have ih_u := ih u' hau (hux.trans hxb) hau_rk
    omega

/-- Under an order anti-isomorphism $e : [a, b] \simeq_o [c, d]^{\mathrm{op}}$, the $k$-th Whitney
count of $[a, b]$ equals the $(\mathrm{relRank}(c, d) - k)$-th Whitney count of $[c, d]$. -/
theorem whitneyCount_eq_of_orderIso_dual {a b : α} {c d : β}
    (e : Icc a b ≃o (Icc c d)ᵒᵈ) {k : ℕ} (hk : k ≤ relRank c d) :
    whitneyCount a b k = whitneyCount c d (relRank c d - k) := by
  rw [whitneyCount_def, whitneyCount_def]
  refine Finset.card_bij (fun x hx ↦ (ofDual (e ⟨x, (mem_intervalRankFinset.1 hx).1⟩)).1) ?_ ?_ ?_
  · intro x hx; obtain ⟨hxm, hxr⟩ := mem_intervalRankFinset.1 hx
    have hsum := relRank_orderIso_dual_Icc e ⟨x, hxm⟩; dsimp only at hsum
    exact mem_intervalRankFinset.2 ⟨(ofDual (e ⟨x, hxm⟩)).2, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    exact congrArg Subtype.val (e.injective (ofDual.injective (Subtype.ext hEq)))
  · intro y hy; obtain ⟨hym, hyr⟩ := mem_intervalRankFinset.1 hy
    let x' : Icc a b := e.symm (toDual ⟨y, hym⟩)
    have hsum := relRank_orderIso_dual_Icc e x'
    rw [show (ofDual (e x')).1 = y by simp [x']] at hsum
    exact ⟨x'.1, mem_intervalRankFinset.2 ⟨x'.2, by omega⟩, by simp [x']⟩

/-- On any self-dual rank-$3$ interval $[a, b] \simeq_o [a, b]^{\mathrm{op}}$ (such as a rank-$3$
Boolean interval or the subspace lattice of a finite projective plane $\mathrm{PG}(2, q)$), the
rank-$1$ and rank-$2$ Whitney counts coincide. -/
theorem whitneyCount_one_eq_two_of_orderIso_dual {a b : α} (hr : relRank a b = 3)
    (e : Icc a b ≃o (Icc a b)ᵒᵈ) : whitneyCount a b 1 = whitneyCount a b 2 := by
  simpa [hr] using whitneyCount_eq_of_orderIso_dual e (k := 1) (by omega)

end OrderDualWhitney

/-! ### Part 2: Universal Constant Term and Low-Rank Möbius, Characteristic, and KLS Formulas -/

section LowRankMu
variable {R α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α] [DecidableEq α]

/-- On an interval $a \le b$ of relative rank $1$, $\mu(a, b) = -1$. -/
theorem mu_of_relRank_eq_one [AddCommGroup R] [One R] {a b : α} (hab : a ≤ b)
    (hr : relRank a b = 1) : mu R a b = -1 := by
  have hne : a ≠ b := by rintro rfl; simp at hr
  have hico : Ico a b = {a} := by
    ext z; rw [mem_Ico, mem_singleton]
    refine ⟨fun ⟨haz, hzb⟩ ↦ ?_, ?_⟩
    · have hz := mem_Icc.2 ⟨haz, hzb.le⟩
      rw [Icc_eq_pair_of_relRank_eq_one hab hr, mem_insert, mem_singleton] at hz
      exact hz.resolve_right hzb.ne
    · rintro rfl; exact ⟨le_rfl, hab.lt_of_ne hne⟩
  rw [mu_eq_neg_sum_Ico_of_ne hne, hico, sum_singleton, mu_self]

/-- On an interval $a \le b$ of relative rank $2$, $\mu(a, b) = w_1(a, b) - 1$. -/
theorem mu_of_relRank_eq_two [Ring R] {a b : α} (hab : a ≤ b) (hr : relRank a b = 2) :
    mu R a b = (whitneyCount a b 1 : R) - 1 := by
  have hne : a ≠ b := by rintro rfl; simp at hr
  have hsum : ∑ z ∈ Icc a b, mu R a z = 0 := by rw [sum_Icc_mu_right, ite_eq_right hne]
  rw [sum_Icc_eq_sum_range_intervalRankFinset, hr, sum_range_succ, sum_range_succ,
    sum_range_one, intervalRankFinset_zero_of_le hab, sum_singleton, mu_self,
    ← hr, intervalRankFinset_relRank_of_le hab, sum_singleton] at hsum
  have hv1 : ∑ z ∈ intervalRankFinset a b 1, mu R a z = -(whitneyCount a b 1 : R) := by
    have h1 : ∀ z ∈ intervalRankFinset a b 1, mu R a z = -1 := fun z hz ↦ by
      obtain ⟨hzm, hzr⟩ := mem_intervalRankFinset.1 hz
      exact mu_of_relRank_eq_one (mem_Icc.1 hzm).1 hzr
    rw [sum_congr rfl h1, sum_const, whitneyCount_def, nsmul_eq_mul, mul_neg, mul_one]
  rw [hv1] at hsum
  have hcancel : (1 + -(whitneyCount a b 1 : R)) + ((whitneyCount a b 1 : R) - 1) = 0 := by
    rw [← sub_eq_add_neg, sub_add_sub_cancel, sub_self]
  exact add_left_cancel (hsum.trans hcancel.symm)

end LowRankMu

section ZFunctionDiag
variable {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableLE α]

/-- Every diagonal entry $Z(\zeta, f_L)(a, a)$ of a unitriangular element $f_L$ equals $1$. -/
theorem zFunction_zeta_self {fL : IncidenceAlgebra R[X] α} (hfL : IsUnitriangular fL) (a : α) :
    zFunction (zeta R[X]) fL a a = 1 := (IsUnitriangular.zeta.zFunction hfL).apply_self a

end ZFunctionDiag

section LowRankKLSAndCharKernel
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α] [DecidableLE α]

/-- On an interval $a \le b$ of relative rank $1$, $\chi_{\mathrm{char}}(a, b) = X - 1$. -/
theorem charKernel_of_relRank_eq_one {a b : α} (hab : a ≤ b) (hr : relRank a b = 1) :
    charKernel R α a b = Polynomial.X - 1 := by
  have hne : a ≠ b := by rintro rfl; simp at hr
  rw [charKernel_eq_sum_Icc, Icc_eq_pair_of_relRank_eq_one hab hr,
    sum_pair hne, mu_self, hr, pow_one, one_mul, relRank_self, pow_zero, mul_one,
    mu_polynomial_eq_C, mu_of_relRank_eq_one hab hr, map_neg, map_one, sub_eq_add_neg]

/-- On an interval $a \le b$ of relative rank $2$,
$\chi_{\mathrm{char}}(a, b) = X^2 - w_1(a, b) X + (w_1(a, b) - 1)$. -/
theorem charKernel_of_relRank_eq_two {a b : α} (hab : a ≤ b) (hr : relRank a b = 2) :
    charKernel R α a b = Polynomial.X ^ 2 - (whitneyCount a b 1 : R[X]) * Polynomial.X +
      ((whitneyCount a b 1 : R[X]) - 1) := by
  rw [charKernel_eq_sum_Icc, sum_Icc_eq_sum_range_intervalRankFinset, hr,
    sum_range_succ, sum_range_succ, sum_range_one,
    intervalRankFinset_zero_of_le hab, sum_singleton, mu_self, hr, one_mul,
    ← hr, intervalRankFinset_relRank_of_le hab, sum_singleton, relRank_self, pow_zero, mul_one,
    mu_polynomial_eq_C, mu_of_relRank_eq_two hab hr, map_sub, map_natCast, map_one]
  have hv1 : ∑ z ∈ intervalRankFinset a b 1, mu R[X] a z * Polynomial.X ^ relRank z b =
      -(whitneyCount a b 1 : R[X]) * Polynomial.X := by
    have h1 : ∀ z ∈ intervalRankFinset a b 1,
        mu R[X] a z * (Polynomial.X : R[X]) ^ relRank z b = -Polynomial.X := fun z hz ↦ by
      obtain ⟨hzm, hzr⟩ := mem_intervalRankFinset.1 hz
      obtain ⟨haz, hzb⟩ := mem_Icc.1 hzm
      have hadd := relRank_add_relRank haz hzb
      have hzb_rk : relRank z b = 1 := by omega
      rw [mu_polynomial_eq_C, mu_of_relRank_eq_one haz hzr, map_neg, map_one, hzb_rk, pow_one,
        neg_one_mul]
    rw [sum_congr rfl h1, sum_const, whitneyCount_def, nsmul_eq_mul, mul_neg, neg_mul]
  rw [hv1, neg_mul, ← sub_eq_add_neg]

/-- *Universal Constant Term (general left KLS form)*: for any left KLS function $f_L$ of
`charKernel R α` over any associative unital ring $R$ and every interval $a \le b$, the constant
term $(f_L(a, b))_0$ equals $1$. -/
theorem IsLeftKLS.coeff_zero_of_charKernel {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} (hab : a ≤ b) :
    (fL a b).coeff 0 = 1 := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain rfl | hlt := hab.eq_or_lt
    · rw [hfL.isUnitriangular.apply_self a, Polynomial.coeff_one, ite_eq_left rfl]
    · have hlhs : (gradeReflect fL a b).coeff 0 = 0 :=
        hfL.hasStrictHalfRankDegree.coeff_zero_gradeReflect_eq_zero hlt
      have href := congrArg (fun p : R[X] ↦ p.coeff 0)
        (congrFun (DFunLike.congr_fun hfL.gradeReflect_eq a) b)
      rw [hlhs, IncidenceAlgebra.mul_apply, Polynomial.finsetSum_coeff, Icc_eq_cons_Ioc hab,
        sum_cons, charKernel_self, one_mul] at href
      have htail : ∑ x ∈ Ioc a b, (charKernel R α a x * fL x b).coeff 0 =
          ∑ x ∈ Ioc a b, mu R a x := by
        refine sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hax, hxb⟩ := mem_Ioc.1 hx
        have hcard : #(Icc x b) < n := hn ▸ card_lt_card (Icc_ssubset_Icc_left hab hax le_rfl)
        rw [Polynomial.coeff_mul, Nat.antidiagonal_zero, sum_singleton,
          coeff_zero_charKernel, ih #(Icc x b) hcard hxb rfl, mul_one]
      have hmu_sum : 1 + ∑ x ∈ Ioc a b, mu R a x = 0 := by
        simpa [Icc_eq_cons_Ioc hab, hlt.ne] using sum_Icc_mu_right (𝕜 := R) a b
      rw [htail] at href
      exact add_right_cancel (href.symm.trans hmu_sum.symm)

/-- *Universal Constant Term*: over a $2$-torsion-free ring $R$, the constant term of
`leftKLS (charKernel R α) a b` equals $1$ for every $a \le b$. -/
theorem coeff_zero_leftKLS_charKernel (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α} (hab : a ≤ b) :
    (leftKLS (charKernel R α) a b).coeff 0 = 1 :=
  IsLeftKLS.coeff_zero_of_charKernel (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab

/-- Specialization of `coeff_zero_leftKLS_charKernel` to `[IsAddTorsionFree R]`. -/
theorem coeff_zero_leftKLS_charKernel_of_torsionFree [IsAddTorsionFree R] {a b : α} (hab : a ≤ b) :
    (leftKLS (charKernel R α) a b).coeff 0 = 1 :=
  IsLeftKLS.coeff_zero_of_charKernel IsPKernel.charKernel.isLeftKLS_leftKLS_of_torsionFree hab

/-- Any left KLS function $f_L$ of `charKernel R α` equals $1$ on every interval $a \le b$ of
relative rank at most $2$. -/
theorem IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} (hab : a ≤ b) (hr : relRank a b ≤ 2) :
    fL a b = 1 := by
  obtain rfl | hlt := hab.eq_or_lt
  · exact hfL.isUnitriangular.apply_self a
  · ext k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [IsLeftKLS.coeff_zero_of_charKernel hfL hab, Polynomial.coeff_one, ite_eq_left rfl]
    · rw [hfL.hasStrictHalfRankDegree.coeff_eq_zero hlt (by omega),
        Polynomial.coeff_one, ite_eq_right hk]

/-- Over a $2$-torsion-free ring $R$, `leftKLS (charKernel R α) a b = 1` whenever $a \le b$ and
$\mathrm{relRank}(a, b) \le 2$. -/
theorem leftKLS_charKernel_of_relRank_le_two (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α}
    (hab : a ≤ b) (hr : relRank a b ≤ 2) : leftKLS (charKernel R α) a b = 1 :=
  IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two
    (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab hr

/-- Specialization of `leftKLS_charKernel_of_relRank_le_two` to `[IsAddTorsionFree R]`. -/
theorem leftKLS_charKernel_of_relRank_le_two_of_torsionFree [IsAddTorsionFree R] {a b : α}
    (hab : a ≤ b) (hr : relRank a b ≤ 2) : leftKLS (charKernel R α) a b = 1 :=
  IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two
    IsPKernel.charKernel.isLeftKLS_leftKLS_of_torsionFree hab hr

private lemma sum_rankZeta_mul_eq_whitneyCount_X_pow {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} {k : ℕ} (hr : relRank a b ≤ k + 2) :
    ∑ z ∈ intervalRankFinset a b k, rankZeta R α a z * fL z b =
      (whitneyCount a b k : R[X]) * Polynomial.X ^ k := by
  have hterm : ∀ z ∈ intervalRankFinset a b k, rankZeta R α a z * fL z b = Polynomial.X ^ k :=
    fun z hz ↦ by
      obtain ⟨hzm, hzr⟩ := mem_intervalRankFinset.1 hz
      obtain ⟨haz, hzb⟩ := mem_Icc.1 hzm
      have hadd := relRank_add_relRank haz hzb
      rw [rankZeta_of_le haz, hzr,
        IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two hfL hzb (by omega), mul_one]
  rw [sum_congr rfl hterm, sum_const, whitneyCount_def, nsmul_eq_mul]

/-- For any left KLS function $f_L$ of `charKernel R α` and an interval $a \le b$ of relative rank
$1$, $Z(\zeta, f_L)(a, b) = 1 + X$. -/
theorem IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_one {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} (hab : a ≤ b) (hr : relRank a b = 1) :
    zFunction (zeta R[X]) fL a b = 1 + Polynomial.X := by
  rw [zFunction_zeta_eq_rankZeta_mul, IncidenceAlgebra.mul_apply,
    sum_Icc_eq_sum_range_intervalRankFinset, hr, sum_range_succ, sum_range_one,
    intervalRankFinset_zero_of_le hab, sum_singleton,
    ← hr, intervalRankFinset_relRank_of_le hab, sum_singleton,
    rankZeta_self, one_mul, IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two hfL hab (by omega),
    rankZeta_of_le hab, hr, pow_one, hfL.isUnitriangular.apply_self b, mul_one]

/-- Over a $2$-torsion-free ring $R$, $Z(\zeta, P_{\mathrm{KL}})(a, b) = 1 + X$ at rank $1$. -/
theorem zFunction_charKernel_of_relRank_eq_one (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 1) :
    zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b = 1 + Polynomial.X :=
  IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_one
    (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab hr

/-- Specialization of `zFunction_charKernel_of_relRank_eq_one` to `[IsAddTorsionFree R]`. -/
theorem zFunction_charKernel_of_relRank_eq_one_of_torsionFree [IsAddTorsionFree R] {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 1) :
    zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b = 1 + Polynomial.X :=
  IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_one
    IsPKernel.charKernel.isLeftKLS_leftKLS_of_torsionFree hab hr

/-- For any left KLS function $f_L$ of `charKernel R α` and an interval $a \le b$ of relative rank
$2$, $Z(\zeta, f_L)(a, b) = 1 + w_1(a, b) X + X^2$. -/
theorem IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_two {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} (hab : a ≤ b) (hr : relRank a b = 2) :
    zFunction (zeta R[X]) fL a b =
      1 + (whitneyCount a b 1 : R[X]) * Polynomial.X + Polynomial.X ^ 2 := by
  rw [zFunction_zeta_eq_rankZeta_mul, IncidenceAlgebra.mul_apply,
    sum_Icc_eq_sum_range_intervalRankFinset, hr, sum_range_succ, sum_range_succ, sum_range_one,
    intervalRankFinset_zero_of_le hab, sum_singleton, rankZeta_self, one_mul,
    IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two hfL hab (by omega),
    ← hr, intervalRankFinset_relRank_of_le hab, sum_singleton, rankZeta_of_le hab, hr,
    hfL.isUnitriangular.apply_self b, mul_one,
    sum_rankZeta_mul_eq_whitneyCount_X_pow hfL (by omega), pow_one]

/-- Over a $2$-torsion-free ring $R$,
$Z(\zeta, P_{\mathrm{KL}})(a, b) = 1 + w_1(a, b) X + X^2$ on any interval $a \le b$ of relative
rank $2$. -/
theorem zFunction_charKernel_of_relRank_eq_two (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 2) :
    zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b =
      1 + (whitneyCount a b 1 : R[X]) * Polynomial.X + Polynomial.X ^ 2 :=
  IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_two
    (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab hr

/-- Specialization of `zFunction_charKernel_of_relRank_eq_two` to `[IsAddTorsionFree R]`. -/
theorem zFunction_charKernel_of_relRank_eq_two_of_torsionFree [IsAddTorsionFree R] {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 2) :
    zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b =
      1 + (whitneyCount a b 1 : R[X]) * Polynomial.X + Polynomial.X ^ 2 :=
  IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_two
    IsPKernel.charKernel.isLeftKLS_leftKLS_of_torsionFree hab hr

/-! ### Part 3: Rank-$3$ Incidence Cancellation and Self-Dual Vanishing -/

/-- *Rank-$3$ Incidence Cancellation (general left KLS form)*: for any left KLS function $f_L$ of
`charKernel R α` over any associative unital ring $R$ and any interval $a \le b$ of relative rank
$3$, pairwise incidences between rank-$1$ and rank-$2$ elements cancel so that
$f_L(a, b) = 1 + (w_2(a, b) - w_1(a, b)) X$. -/
theorem IsLeftKLS.eq_of_charKernel_of_relRank_eq_three {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} (hab : a ≤ b) (hr : relRank a b = 3) :
    fL a b = 1 + ((whitneyCount a b 2 : R[X]) - (whitneyCount a b 1 : R[X])) * Polynomial.X := by
  have hlt : a < b := hab.lt_of_ne (by rintro rfl; simp at hr)
  -- Step 1: Express `fL a b` as `1 + c * X` using `coeff 0 = 1` and strict half-rank degree.
  have hfL_form : fL a b = 1 + Polynomial.C ((fL a b).coeff 1) * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · rw [IsLeftKLS.coeff_zero_of_charKernel hfL hab, Polynomial.coeff_add, Polynomial.coeff_one,
        ite_eq_left rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, add_zero]
    · change (fL a b).coeff 1 = (1 + Polynomial.C ((fL a b).coeff 1) * Polynomial.X).coeff 1
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, zero_add]
    · rw [hfL.hasStrictHalfRankDegree.coeff_eq_zero hlt (by omega),
        Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega), zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by omega), mul_zero]
  -- Step 2: Expand the degree-2 coefficient of `gradeReflect fL a b = (charKernel * fL) a b`.
  have hlhs : (gradeReflect fL a b).coeff 2 = (fL a b).coeff 1 := by
    rw [gradeReflect_apply, hr, Polynomial.coeff_reflect, Polynomial.revAt_le (by decide : 2 ≤ 3)]
  have hrhs_eq := congrArg (fun p : R[X] ↦ p.coeff 2)
    (congrFun (DFunLike.congr_fun hfL.gradeReflect_eq a) b)
  rw [hlhs, IncidenceAlgebra.mul_apply, sum_Icc_eq_sum_range_intervalRankFinset, hr,
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add] at hrhs_eq
  -- Step 3: Evaluate the four rank-stratum contributions (0, 0, w₂, and -w₁).
  have hs0 : (∑ z ∈ intervalRankFinset a b 0, charKernel R α a z * fL z b).coeff 2 = 0 := by
    rw [intervalRankFinset_zero_of_le hab, sum_singleton, charKernel_self, one_mul]
    exact hfL.hasStrictHalfRankDegree.coeff_eq_zero hlt (by omega)
  have hs1 : (∑ z ∈ intervalRankFinset a b 1, charKernel R α a z * fL z b).coeff 2 = 0 := by
    rw [Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun z hz ↦ ?_
    obtain ⟨hzm, hzr⟩ := mem_intervalRankFinset.1 hz
    obtain ⟨haz, hzb⟩ := mem_Icc.1 hzm
    have hadd := relRank_add_relRank haz hzb
    rw [IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two hfL hzb (by omega), mul_one,
      charKernel_of_relRank_eq_one haz hzr, Polynomial.coeff_sub,
      Polynomial.coeff_X, ite_eq_right (by decide), Polynomial.coeff_one,
      ite_eq_right (by decide), sub_zero]
  have hs2 : (∑ z ∈ intervalRankFinset a b 2, charKernel R α a z * fL z b).coeff 2 =
      (whitneyCount a b 2 : R) := by
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ z ∈ intervalRankFinset a b 2,
        (charKernel R α a z * fL z b).coeff 2 = 1 := fun z hz ↦ by
      obtain ⟨hzm, hzr⟩ := mem_intervalRankFinset.1 hz
      obtain ⟨haz, hzb⟩ := mem_Icc.1 hzm
      have hadd := relRank_add_relRank haz hzb
      rw [IsLeftKLS.eq_one_of_charKernel_of_relRank_le_two hfL hzb (by omega), mul_one,
        charKernel_of_relRank_eq_two haz hzr, ← Polynomial.C_eq_natCast,
        Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_left rfl,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by decide), mul_zero, sub_zero,
        Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by decide), Polynomial.coeff_one,
        ite_eq_right (by decide), sub_zero, add_zero]
    rw [sum_congr rfl hterm, sum_const, whitneyCount_def, nsmul_eq_mul, mul_one]
  have hs3 : (∑ z ∈ intervalRankFinset a b 3, charKernel R α a z * fL z b).coeff 2 =
      -(whitneyCount a b 1 : R) := by
    rw [← hr, intervalRankFinset_relRank_of_le hab, sum_singleton,
      hfL.isUnitriangular.apply_self b, mul_one, charKernel_eq_sum_Icc, Polynomial.finsetSum_coeff]
    have hsplit : ∑ u ∈ Icc a b, (mu R[X] a u * (Polynomial.X : R[X]) ^ relRank u b).coeff 2 =
        ∑ u ∈ intervalRankFinset a b 1, (-1 : R) := by
      rw [← sum_filter_add_sum_filter_not (Icc a b) (fun u ↦ relRank a u = 1),
        ← intervalRankFinset_def]
      have h_in : ∀ u ∈ intervalRankFinset a b 1,
          (mu R[X] a u * (Polynomial.X : R[X]) ^ relRank u b).coeff 2 = -1 := fun u hu ↦ by
        obtain ⟨hum, hur⟩ := mem_intervalRankFinset.1 hu
        obtain ⟨hau, hub⟩ := mem_Icc.1 hum
        have hadd := relRank_add_relRank hau hub
        rw [mu_polynomial_eq_C, mu_of_relRank_eq_one hau hur, show relRank u b = 2 by omega,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      have h_out : ∑ u ∈ (Icc a b).filter (fun u ↦ ¬ relRank a u = 1),
          (mu R[X] a u * (Polynomial.X : R[X]) ^ relRank u b).coeff 2 = 0 :=
        sum_eq_zero fun u hu ↦ by
          obtain ⟨hum, hne1⟩ := mem_filter.1 hu
          obtain ⟨hau, hub⟩ := mem_Icc.1 hum
          have hadd := relRank_add_relRank hau hub
          rw [mu_polynomial_eq_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right (by omega), mul_zero]
      rw [sum_congr rfl h_in, h_out, add_zero]
    rw [hsplit, sum_const, whitneyCount_def, nsmul_eq_mul, mul_neg, mul_one]
  -- Step 4: Conclude `(fL a b).coeff 1 = w₂ - w₁`.
  rw [hs0, hs1, hs2, hs3, zero_add, zero_add, ← sub_eq_add_neg] at hrhs_eq
  rw [hfL_form, hrhs_eq, map_sub, map_natCast, map_natCast]

/-- *Rank-$3$ Incidence Cancellation*: over a $2$-torsion-free ring $R$, on any interval $a \le b$
of relative rank $3$,
`leftKLS (charKernel R α) a b = 1 + (whitneyCount a b 2 - whitneyCount a b 1) * X`. -/
theorem leftKLS_charKernel_of_relRank_eq_three (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 3) :
    leftKLS (charKernel R α) a b =
      1 + ((whitneyCount a b 2 : R[X]) - (whitneyCount a b 1 : R[X])) * Polynomial.X :=
  IsLeftKLS.eq_of_charKernel_of_relRank_eq_three (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab hr

/-- Specialization of `leftKLS_charKernel_of_relRank_eq_three` to `[IsAddTorsionFree R]`. -/
theorem leftKLS_charKernel_of_relRank_eq_three_of_torsionFree [IsAddTorsionFree R] {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 3) :
    leftKLS (charKernel R α) a b =
      1 + ((whitneyCount a b 2 : R[X]) - (whitneyCount a b 1 : R[X])) * Polynomial.X :=
  IsLeftKLS.eq_of_charKernel_of_relRank_eq_three
    IsPKernel.charKernel.isLeftKLS_leftKLS_of_torsionFree hab hr

/-- *Rank-$3$ $Z$-Function Formula (general left KLS form)*: for any left KLS function $f_L$ of
`charKernel R α` and any interval $a \le b$ of relative rank $3$, $w_1(a, b)$ cancels out so that
$Z(\zeta, f_L)(a, b) = 1 + w_2(a, b) X + w_2(a, b) X^2 + X^3$. -/
theorem IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_three {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} (hab : a ≤ b) (hr : relRank a b = 3) :
    zFunction (zeta R[X]) fL a b =
      1 + (whitneyCount a b 2 : R[X]) * Polynomial.X +
        (whitneyCount a b 2 : R[X]) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [zFunction_zeta_eq_rankZeta_mul, IncidenceAlgebra.mul_apply,
    sum_Icc_eq_sum_range_intervalRankFinset, hr, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_one,
    intervalRankFinset_zero_of_le hab, sum_singleton, rankZeta_self, one_mul,
    IsLeftKLS.eq_of_charKernel_of_relRank_eq_three hfL hab hr,
    ← hr, intervalRankFinset_relRank_of_le hab, sum_singleton, rankZeta_of_le hab, hr,
    hfL.isUnitriangular.apply_self b, mul_one,
    sum_rankZeta_mul_eq_whitneyCount_X_pow hfL (by omega), pow_one,
    sum_rankZeta_mul_eq_whitneyCount_X_pow hfL (by omega), sub_mul]
  rw [add_assoc (1 : R[X]), sub_add_cancel]

/-- Over a $2$-torsion-free ring $R$, on any interval $a \le b$ of relative rank $3$,
$Z(\zeta, P_{\mathrm{KL}})(a, b) = 1 + w_2(a, b) X + w_2(a, b) X^2 + X^3$. -/
theorem zFunction_charKernel_of_relRank_eq_three (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 3) :
    zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b =
      1 + (whitneyCount a b 2 : R[X]) * Polynomial.X +
        (whitneyCount a b 2 : R[X]) * Polynomial.X ^ 2 + Polynomial.X ^ 3 :=
  IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_three
    (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab hr

/-- Specialization of `zFunction_charKernel_of_relRank_eq_three` to `[IsAddTorsionFree R]`. -/
theorem zFunction_charKernel_of_relRank_eq_three_of_torsionFree [IsAddTorsionFree R] {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 3) :
    zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b =
      1 + (whitneyCount a b 2 : R[X]) * Polynomial.X +
        (whitneyCount a b 2 : R[X]) * Polynomial.X ^ 2 + Polynomial.X ^ 3 :=
  IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_three
    IsPKernel.charKernel.isLeftKLS_leftKLS_of_torsionFree hab hr

/-- When $w_1(a, b) = w_2(a, b)$ on a rank-$3$ interval $a \le b$, any left KLS function $f_L$ of
`charKernel R α` satisfies $f_L(a, b) = 1$. -/
theorem IsLeftKLS.eq_one_of_charKernel_of_whitneyCount_eq {fL : IncidenceAlgebra R[X] α}
    (hfL : IsLeftKLS (charKernel R α) fL) {a b : α} (hab : a ≤ b) (hr : relRank a b = 3)
    (hw : whitneyCount a b 1 = whitneyCount a b 2) : fL a b = 1 := by
  rw [IsLeftKLS.eq_of_charKernel_of_relRank_eq_three hfL hab hr, hw, sub_self, zero_mul, add_zero]

/-- Over a $2$-torsion-free ring $R$, whenever $a \le b$ has relative rank $3$ and
$w_1(a, b) = w_2(a, b)$, `leftKLS (charKernel R α) a b = 1`. -/
theorem leftKLS_charKernel_eq_one_of_whitneyCount_eq (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 3) (hw : whitneyCount a b 1 = whitneyCount a b 2) :
    leftKLS (charKernel R α) a b = 1 :=
  IsLeftKLS.eq_one_of_charKernel_of_whitneyCount_eq
    (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab hr hw

/-- Over a $2$-torsion-free ring $R$, on any self-dual rank-$3$ interval
$[a, b] \simeq_o [a, b]^{\mathrm{op}}$ (such as a rank-$3$ Boolean interval or the subspace
lattice of a finite projective plane $\mathrm{PG}(2, q)$), `leftKLS (charKernel R α) a b = 1`. -/
theorem leftKLS_charKernel_eq_one_of_orderIso_dual (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α}
    (hab : a ≤ b) (hr : relRank a b = 3) (e : Icc a b ≃o (Icc a b)ᵒᵈ) :
    leftKLS (charKernel R α) a b = 1 :=
  leftKLS_charKernel_eq_one_of_whitneyCount_eq h2 hab hr
    (whitneyCount_one_eq_two_of_orderIso_dual hr e)

end LowRankKLSAndCharKernel

/-! ### Part 4: Unconditional Low-Rank Hard Lefschetz Positivity and Rank-$3$ Sign Witnesses -/

section SymmIntervalSmallRank
variable {R : Type*} [Ring R]

private lemma symmInterval_one_zero : Polynomial.symmInterval R 1 0 = 1 + Polynomial.X := by
  rw [Polynomial.symmInterval_def, show Icc 0 (1 - 0) = ({0, 1} : Finset ℕ) by decide]
  simp

private lemma symmInterval_two_zero :
    Polynomial.symmInterval R 2 0 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [Polynomial.symmInterval_def, show Icc 0 (2 - 0) = ({0, 1, 2} : Finset ℕ) by decide,
    sum_insert (by decide), sum_insert (by decide), sum_singleton, pow_zero, pow_one, add_assoc]

private lemma symmInterval_two_one : Polynomial.symmInterval R 2 1 = Polynomial.X := by
  rw [Polynomial.symmInterval_def, show Icc 1 (2 - 1) = ({1} : Finset ℕ) by decide,
    sum_singleton, pow_one]

private lemma symmInterval_three_zero :
    Polynomial.symmInterval R 3 0 = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [Polynomial.symmInterval_def, show Icc 0 (3 - 0) = ({0, 1, 2, 3} : Finset ℕ) by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    pow_zero, pow_one]
  ac_rfl

private lemma symmInterval_three_one :
    Polynomial.symmInterval R 3 1 = Polynomial.X + Polynomial.X ^ 2 := by
  rw [Polynomial.symmInterval_def, show Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) by decide,
    sum_insert (by decide), sum_singleton, pow_one]

end SymmIntervalSmallRank

section LowRankLefschetz
variable {R α : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α] [DecidableEq α] [DecidableLE α]

/-- *Unconditional Low-Rank Hard Lefschetz Positivity (general left KLS form)*: over any partially
ordered ring $R$, for any left KLS function $f_L$ of `charKernel R α` and every interval $a \le b$
with $\mathrm{relRank}(a, b) \le 3$, the $Z$-polynomial $Z(\zeta, f_L)(a, b)$ is Lefschetz at
formal degree `relRank a b`. -/
theorem IsLeftKLS.isLefschetzAt_zFunction_of_charKernel_of_relRank_le_three
    {fL : IncidenceAlgebra R[X] α} (hfL : IsLeftKLS (charKernel R α) fL) {a b : α}
    (hab : a ≤ b) (hr : relRank a b ≤ 3) :
    PaperLib.Polynomial.IsLefschetzAt (relRank a b) (zFunction (zeta R[X]) fL a b) := by
  rcases h : relRank a b with _ | _ | _ | _ | n
  · -- Step 1: Rank 0 (`a = b`, `Z = 1`).
    obtain rfl : a = b := (relRank_eq_zero_iff_of_le hab).1 h
    rw [zFunction_zeta_self hfL.isUnitriangular]
    exact PaperLib.Polynomial.IsLefschetzAt.one_zero
  · -- Step 2: Rank 1 (`Z = 1 + X = symmInterval R 1 0`).
    rw [IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_one hfL hab h]
    exact (symmInterval_one_zero (R := R)) ▸
      PaperLib.Polynomial.isLefschetzAt_symmInterval (by decide)
  · -- Step 3: Rank 2 (`Z = symmInterval R 2 0 + (w₁ - 1) * symmInterval R 2 1`, `w₁ ≥ 1`).
    rw [IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_two hfL hab h]
    have hw1_pos := whitneyCount_pos_of_le hab (k := 1) (by omega)
    have hw1 : whitneyCount a b 1 = 1 + (whitneyCount a b 1 - 1) := by omega
    have hdecomp : 1 + (whitneyCount a b 1 : R[X]) * Polynomial.X + Polynomial.X ^ 2 =
        PaperLib.Polynomial.symmInterval R 2 0 +
          Polynomial.C ((whitneyCount a b 1 - 1 : ℕ) : R) *
            PaperLib.Polynomial.symmInterval R 2 1 := by
      rw [symmInterval_two_zero, symmInterval_two_one, Polynomial.C_eq_natCast]
      conv_lhs => rw [hw1]
      push_cast; rw [add_mul, one_mul]; ac_rfl
    rw [hdecomp]
    exact (PaperLib.Polynomial.isLefschetzAt_symmInterval (d := 2) (by decide)).add
      ((PaperLib.Polynomial.isLefschetzAt_symmInterval (d := 2) (by decide)).C_mul_of_nonneg
        (Nat.cast_nonneg _))
  · -- Step 4: Rank 3 (`Z = symmInterval R 3 0 + (w₂ - 1) * symmInterval R 3 1`, `w₂ ≥ 1`).
    rw [IsLeftKLS.zFunction_of_charKernel_of_relRank_eq_three hfL hab h]
    have hw2_pos := whitneyCount_pos_of_le hab (k := 2) (by omega)
    have hw2 : whitneyCount a b 2 = 1 + (whitneyCount a b 2 - 1) := by omega
    have hdecomp : 1 + (whitneyCount a b 2 : R[X]) * Polynomial.X +
          (whitneyCount a b 2 : R[X]) * Polynomial.X ^ 2 + Polynomial.X ^ 3 =
        PaperLib.Polynomial.symmInterval R 3 0 +
          Polynomial.C ((whitneyCount a b 2 - 1 : ℕ) : R) *
            PaperLib.Polynomial.symmInterval R 3 1 := by
      rw [symmInterval_three_zero, symmInterval_three_one, Polynomial.C_eq_natCast, mul_add]
      conv_lhs => rw [hw2]
      push_cast; rw [add_mul, add_mul, one_mul, one_mul]; ac_rfl
    rw [hdecomp]
    exact (PaperLib.Polynomial.isLefschetzAt_symmInterval (d := 3) (by decide)).add
      ((PaperLib.Polynomial.isLefschetzAt_symmInterval (d := 3) (by decide)).C_mul_of_nonneg
        (Nat.cast_nonneg _))
  · omega

/-- *Unconditional Low-Rank Hard Lefschetz Positivity*: over a $2$-torsion-free partially ordered
ring $R$, $Z(\zeta, P_{\mathrm{KL}})(a, b)$ is Lefschetz at formal degree `relRank a b` for every
interval $a \le b$ with $\mathrm{relRank}(a, b) \le 3$. -/
theorem isLefschetzAt_zFunction_charKernel_of_relRank_le_three
    (h2 : ∀ r : R, r + r = 0 → r = 0) {a b : α} (hab : a ≤ b) (hr : relRank a b ≤ 3) :
    PaperLib.Polynomial.IsLefschetzAt (relRank a b)
      (zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b) :=
  IsLeftKLS.isLefschetzAt_zFunction_of_charKernel_of_relRank_le_three
    (IsPKernel.charKernel.isLeftKLS_leftKLS h2) hab hr

/-- Specialization of `isLefschetzAt_zFunction_charKernel_of_relRank_le_three` to
`[IsAddTorsionFree R]`. -/
theorem isLefschetzAt_zFunction_charKernel_of_relRank_le_three_of_torsionFree
    [IsAddTorsionFree R] {a b : α} (hab : a ≤ b) (hr : relRank a b ≤ 3) :
    PaperLib.Polynomial.IsLefschetzAt (relRank a b)
      (zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b) :=
  IsLeftKLS.isLefschetzAt_zFunction_of_charKernel_of_relRank_le_three
    IsPKernel.charKernel.isLeftKLS_leftKLS_of_torsionFree hab hr

/-- Whenever every interval $a \le b$ in $\alpha$ has relative rank at most $3$, every interval
entry of $Z(\zeta, P_{\mathrm{KL}})$ is Lefschetz at formal degree `relRank a b`. -/
theorem isLefschetzAt_zFunction_charKernel_of_forall_relRank_le_three
    (h2 : ∀ r : R, r + r = 0 → r = 0) (hr : ∀ ⦃a b : α⦄, a ≤ b → relRank a b ≤ 3)
    {a b : α} (hab : a ≤ b) :
    PaperLib.Polynomial.IsLefschetzAt (relRank a b)
      (zFunction (zeta R[X]) (leftKLS (charKernel R α)) a b) :=
  isLefschetzAt_zFunction_charKernel_of_relRank_le_three h2 hab (hr hab)

end LowRankLefschetz

section SignWitnesses

/-- The flat poset of the rank-$3$ uniform matroid $U_{3, 4}$ on `Fin 4`, realized as subsets of
`Fin 4` of cardinality different from $3$ ordered by inclusion. -/
@[ext]
structure UniformThreeFourFlat : Type where
  /-- Underlying subset of `Fin 4`. -/
  carrier : Finset (Fin 4)
  /-- Proper hyperplanes of cardinality $3$ are excluded. -/
  card_ne_three : #carrier ≠ 3

namespace UniformThreeFourFlat

/-- Decidable equality on `PaperLib.IncidenceAlgebra.UniformThreeFourFlat`. -/
instance instDecidableEq : DecidableEq UniformThreeFourFlat :=
  fun x y ↦ decidable_of_iff (x.carrier = y.carrier)
    ⟨fun h ↦ UniformThreeFourFlat.ext h, congrArg carrier⟩

/-- Inclusion partial order on `PaperLib.IncidenceAlgebra.UniformThreeFourFlat`. -/
instance instPartialOrder : PartialOrder UniformThreeFourFlat where
  le x y := x.carrier ⊆ y.carrier
  lt x y := x.carrier ⊂ y.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_not_subset
  le_antisymm _ _ h1 h2 := UniformThreeFourFlat.ext (Subset.antisymm h1 h2)

/-- Computable decidable order relation on `PaperLib.IncidenceAlgebra.UniformThreeFourFlat`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : UniformThreeFourFlat → UniformThreeFourFlat → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.carrier ⊆ y.carrier))

/-- Computable decidable strict order relation on
`PaperLib.IncidenceAlgebra.UniformThreeFourFlat`. -/
instance instDecidableLT :
    DecidableRel ((· < ·) : UniformThreeFourFlat → UniformThreeFourFlat → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.carrier ⊂ y.carrier))

/-- Finite enumeration of `PaperLib.IncidenceAlgebra.UniformThreeFourFlat`. -/
instance instFintype : Fintype UniformThreeFourFlat :=
  Fintype.ofEquiv {s : Finset (Fin 4) // #s ≠ 3}
    ⟨fun s ↦ ⟨s.1, s.2⟩, fun s ↦ ⟨s.carrier, s.card_ne_three⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Computable locally finite order on `PaperLib.IncidenceAlgebra.UniformThreeFourFlat`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder UniformThreeFourFlat :=
  LocallyFiniteOrder.ofIcc UniformThreeFourFlat
    (fun a b ↦ Finset.univ.filter fun x ↦ a ≤ x ∧ x ≤ b)
    (fun a b x ↦ by simp only [mem_filter, mem_univ, true_and])

/-- Bounded order structure on `PaperLib.IncidenceAlgebra.UniformThreeFourFlat` with
$\bot = \emptyset$ and $\top = \mathrm{univ}$. -/
instance instBoundedOrder : BoundedOrder UniformThreeFourFlat where
  top := ⟨univ, by decide⟩
  le_top x := subset_univ x.carrier
  bot := ⟨∅, by decide⟩
  bot_le x := empty_subset x.carrier

/-- Matroid-rank `ℕ`-grading on `PaperLib.IncidenceAlgebra.UniformThreeFourFlat` sending `univ` to
$3$ and proper flats $s$ to `#s`. -/
instance instGradeOrderNat : GradeOrder ℕ UniformThreeFourFlat where
  grade x := if #(x.carrier) = 4 then 3 else #(x.carrier)
  grade_strictMono := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ hlt
    have hcard : #s < #t := card_lt_card hlt
    have ht_le : #t ≤ 4 := by simpa using card_le_univ t
    dsimp only; split_ifs <;> omega
  covBy_grade := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    have hst : s ⊂ t := h.lt
    have hcard : #s < #t := card_lt_card hst
    have ht_le : #t ≤ 4 := by simpa using card_le_univ t
    rw [Order.covBy_iff_add_one_eq]; dsimp only
    by_cases hs2 : #s < 2
    · obtain ⟨a, hat, has⟩ := exists_of_ssubset hst
      have hins_card : #(insert a s) = #s + 1 := card_insert_of_notMem has
      let u : UniformThreeFourFlat := ⟨insert a s, by omega⟩
      have hsu : (⟨s, hs⟩ : UniformThreeFourFlat) < u := ssubset_insert has
      have hut_le : u ≤ ⟨t, ht⟩ := insert_subset hat hst.subset
      obtain hut_eq | hut_lt := hut_le.eq_or_lt
      · have hins_eq : insert a s = t := congrArg carrier hut_eq
        have ht_card : #t = #s + 1 := hins_eq ▸ hins_card
        split_ifs <;> omega
      · exact absurd hut_lt (h.2 hsu)
    · split_ifs <;> omega

@[simp]
private lemma grade_int_eq (x : UniformThreeFourFlat) :
    grade ℤ x = ((if #(x.carrier) = 4 then 3 else #(x.carrier) : ℕ) : ℤ) := rfl

/-- The full interval $[\bot, \top]$ in `UniformThreeFourFlat` has relative rank $3$. -/
@[simp]
theorem relRank_bot_top : relRank (⊥ : UniformThreeFourFlat) ⊤ = 3 := by
  rw [relRank_def, grade_int_eq, grade_int_eq]; decide

/-- `UniformThreeFourFlat` has $w_1(\bot, \top) = 4$ atoms. -/
theorem whitneyCount_one :
    whitneyCount (⊥ : UniformThreeFourFlat) ⊤ 1 = 4 := by
  simp only [whitneyCount_def, intervalRankFinset_def, relRank_def, grade_int_eq]; decide

/-- `UniformThreeFourFlat` has $w_2(\bot, \top) = 6$ rank-$2$ flats. -/
theorem whitneyCount_two :
    whitneyCount (⊥ : UniformThreeFourFlat) ⊤ 2 = 6 := by
  simp only [whitneyCount_def, intervalRankFinset_def, relRank_def, grade_int_eq]; decide

/-- Positive linear KLS witness over `ℤ`: on $U_{3, 4}$, $P_{\mathrm{KL}}(\bot, \top) = 1 + 2 X$. -/
theorem leftKLS_charKernel_bot_top :
    leftKLS (charKernel ℤ UniformThreeFourFlat) ⊥ ⊤ = 1 + 2 * Polynomial.X := by
  rw [leftKLS_charKernel_of_relRank_eq_three_of_torsionFree bot_le
    relRank_bot_top, whitneyCount_one, whitneyCount_two]; norm_num

/-- On $U_{3, 4}$ over `ℤ`, $Z(\zeta, P_{\mathrm{KL}})(\bot, \top) = 1 + 6 X + 6 X^2 + X^3$. -/
theorem zFunction_charKernel_bot_top :
    zFunction (zeta ℤ[X]) (leftKLS (charKernel ℤ UniformThreeFourFlat)) ⊥ ⊤ =
      1 + 6 * Polynomial.X + 6 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [zFunction_charKernel_of_relRank_eq_three_of_torsionFree bot_le
    relRank_bot_top, whitneyCount_two]; norm_num

end UniformThreeFourFlat

/-- Explicit $5$-element finite rank-$3$ bounded poset
$\{\emptyset, \{0\}, \{1\}, \{0, 1\}, \{0, 1, 2\}\} \subseteq \mathcal{P}(\mathrm{Fin}\, 3)$
ordered by inclusion, realizing a negative linear classical KLS coefficient. -/
@[ext]
structure NegativeKLPoset : Type where
  /-- Underlying subset of `Fin 3`. -/
  carrier : Finset (Fin 3)
  /-- Membership in the $5$-element poset $\{\emptyset, \{0\}, \{1\}, \{0, 1\}, \{0, 1, 2\}\}$. -/
  mem_poset :
    carrier = ∅ ∨ carrier = {0} ∨ carrier = {1} ∨ carrier = {0, 1} ∨ carrier = univ

namespace NegativeKLPoset

/-- Decidable equality on `PaperLib.IncidenceAlgebra.NegativeKLPoset`. -/
instance instDecidableEq : DecidableEq NegativeKLPoset :=
  fun x y ↦ decidable_of_iff (x.carrier = y.carrier)
    ⟨fun h ↦ NegativeKLPoset.ext h, congrArg carrier⟩

/-- Inclusion partial order on `PaperLib.IncidenceAlgebra.NegativeKLPoset`. -/
instance instPartialOrder : PartialOrder NegativeKLPoset where
  le x y := x.carrier ⊆ y.carrier
  lt x y := x.carrier ⊂ y.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_not_subset
  le_antisymm _ _ h1 h2 := NegativeKLPoset.ext (Subset.antisymm h1 h2)

/-- Computable decidable order relation on `PaperLib.IncidenceAlgebra.NegativeKLPoset`. -/
instance instDecidableLE :
    DecidableRel ((· ≤ ·) : NegativeKLPoset → NegativeKLPoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.carrier ⊆ y.carrier))

/-- Computable decidable strict order relation on
`PaperLib.IncidenceAlgebra.NegativeKLPoset`. -/
instance instDecidableLT :
    DecidableRel ((· < ·) : NegativeKLPoset → NegativeKLPoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.carrier ⊂ y.carrier))

/-- Finite enumeration of `PaperLib.IncidenceAlgebra.NegativeKLPoset`. -/
instance instFintype : Fintype NegativeKLPoset :=
  Fintype.ofEquiv
    {s : Finset (Fin 3) // s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} ∨ s = univ}
    ⟨fun s ↦ ⟨s.1, s.2⟩, fun s ↦ ⟨s.carrier, s.mem_poset⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Computable locally finite order on `PaperLib.IncidenceAlgebra.NegativeKLPoset`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder NegativeKLPoset :=
  LocallyFiniteOrder.ofIcc NegativeKLPoset
    (fun a b ↦ Finset.univ.filter fun x ↦ a ≤ x ∧ x ≤ b)
    (fun a b x ↦ by simp only [mem_filter, mem_univ, true_and])

/-- Bounded order structure on `PaperLib.IncidenceAlgebra.NegativeKLPoset` with $\bot = \emptyset$
and $\top = \mathrm{univ}$. -/
instance instBoundedOrder : BoundedOrder NegativeKLPoset where
  top := ⟨univ, .inr (.inr (.inr (.inr rfl)))⟩
  le_top x := subset_univ x.carrier
  bot := ⟨∅, .inl rfl⟩
  bot_le x := empty_subset x.carrier

/-- Subset-cardinality `ℕ`-grading on `PaperLib.IncidenceAlgebra.NegativeKLPoset`. -/
instance instGradeOrderNat : GradeOrder ℕ NegativeKLPoset where
  grade x := #(x.carrier)
  grade_strictMono _ _ hlt := card_lt_card hlt
  covBy_grade := by
    intro x y h; rw [Order.covBy_iff_add_one_eq]
    let a0 : NegativeKLPoset := ⟨{0}, .inr (.inl rfl)⟩
    let b1 : NegativeKLPoset := ⟨{0, 1}, .inr (.inr (.inr (.inl rfl)))⟩
    rcases x with ⟨s, rfl | rfl | rfl | rfl | rfl⟩ <;>
      rcases y with ⟨t, rfl | rfl | rfl | rfl | rfl⟩
    all_goals try exact absurd h.lt (by decide)
    all_goals try decide
    · exact absurd (by decide : a0 < b1) (h.2 (by decide))
    · exact absurd (by decide : a0 < ⊤) (h.2 (by decide))
    · exact absurd (by decide : b1 < ⊤) (h.2 (by decide))
    · exact absurd (by decide : b1 < ⊤) (h.2 (by decide))

@[simp]
private lemma grade_int_eq (x : NegativeKLPoset) :
    grade ℤ x = (#(x.carrier) : ℤ) := rfl

/-- The full interval $[\bot, \top]$ in `NegativeKLPoset` has relative rank $3$. -/
@[simp]
theorem relRank_bot_top : relRank (⊥ : NegativeKLPoset) ⊤ = 3 := by
  rw [relRank_def, grade_int_eq, grade_int_eq]; decide

/-- `NegativeKLPoset` has $w_1(\bot, \top) = 2$ rank-$1$ elements. -/
theorem whitneyCount_one : whitneyCount (⊥ : NegativeKLPoset) ⊤ 1 = 2 := by
  simp only [whitneyCount_def, intervalRankFinset_def, relRank_def, grade_int_eq]; decide

/-- `NegativeKLPoset` has $w_2(\bot, \top) = 1$ rank-$2$ element. -/
theorem whitneyCount_two : whitneyCount (⊥ : NegativeKLPoset) ⊤ 2 = 1 := by
  simp only [whitneyCount_def, intervalRankFinset_def, relRank_def, grade_int_eq]; decide

/-- Negative linear KLS witness over `ℤ`: on `NegativeKLPoset`,
$P_{\mathrm{KL}}(\bot, \top) = 1 - X$. -/
theorem leftKLS_charKernel_bot_top :
    leftKLS (charKernel ℤ NegativeKLPoset) ⊥ ⊤ = 1 - Polynomial.X := by
  have hcoeff : ((1 : ℕ) : ℤ[X]) - ((2 : ℕ) : ℤ[X]) = -1 := by norm_num
  rw [leftKLS_charKernel_of_relRank_eq_three_of_torsionFree bot_le relRank_bot_top,
    whitneyCount_one, whitneyCount_two, hcoeff, neg_one_mul, ← sub_eq_add_neg]

/-- The linear coefficient of `leftKLS (charKernel ℤ NegativeKLPoset) ⊥ ⊤` is $-1 < 0$. -/
theorem coeff_one_leftKLS_charKernel_bot_top_neg :
    (leftKLS (charKernel ℤ NegativeKLPoset) ⊥ ⊤).coeff 1 < 0 := by
  rw [leftKLS_charKernel_bot_top, Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right (by decide : (1 : ℕ) ≠ 0), Polynomial.coeff_X_one]; decide

/-- On `NegativeKLPoset` over `ℤ`, $Z(\zeta, P_{\mathrm{KL}})(\bot, \top) = 1 + X + X^2 + X^3$. -/
theorem zFunction_charKernel_bot_top :
    zFunction (zeta ℤ[X]) (leftKLS (charKernel ℤ NegativeKLPoset)) ⊥ ⊤ =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [zFunction_charKernel_of_relRank_eq_three_of_torsionFree bot_le relRank_bot_top,
    whitneyCount_two]; simp

/-- Despite the negative linear coefficient of $P_{\mathrm{KL}}(\bot, \top)$ on `NegativeKLPoset`,
$Z(\zeta, P_{\mathrm{KL}})(\bot, \top)$ is $3$-Lefschetz over `ℤ`. -/
theorem isLefschetzAt_zFunction_charKernel_bot_top :
    PaperLib.Polynomial.IsLefschetzAt 3
      (zFunction (zeta ℤ[X]) (leftKLS (charKernel ℤ NegativeKLPoset)) ⊥ ⊤) := by
  simpa only [relRank_bot_top] using
    isLefschetzAt_zFunction_charKernel_of_relRank_le_three_of_torsionFree
      (R := ℤ) (a := (⊥ : NegativeKLPoset)) (b := ⊤) bot_le (by rw [relRank_bot_top])

end NegativeKLPoset

end SignWitnesses

end PaperLib.IncidenceAlgebra
end
