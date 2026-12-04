module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Pseudo-Pisot Numbers

A real algebraic number `α` is *pseudo-Pisot* (in the sense of Corvaja and Zannier) if `1 < |α|`,
every complex Galois conjugate `z ≠ α` of `α` lies strictly inside the open unit disc (`‖z‖ < 1`),
and the sum of all complex roots of `minpoly ℚ α` counted with multiplicity — equivalently,
`-(minpoly ℚ α).nextCoeff` or the field trace `Algebra.trace ℚ ℚ⟮α⟯ α` — is a rational integer.

Every Pisot number (`TauCeti.IsPisot`) is pseudo-Pisot, as is `-θ` for any Pisot number `θ`. More
substantively, non-integral algebraic numbers such as `1 + Real.sqrt 2 / 2` (minimal polynomial
`X ^ 2 - 2 * X + 1 / 2`, conjugate `1 - Real.sqrt 2 / 2 ∈ (0, 1)`, trace `2`, norm `1 / 2 ∉ ℤ`)
are pseudo-Pisot without being algebraic integers. Over `ℚ`, however, a rational number `q` has no
other conjugates and trace `q`, so `(q : ℝ)` is pseudo-Pisot if and only if `1 < |(q : ℝ)|` and `q`
is an integer; in particular, any rational with `0 < Real.distInt (q : ℝ)` is not pseudo-Pisot. All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.DiophantineApproximation.IsPseudoPisot`: predicate that `α : ℝ` is a pseudo-Pisot
  number.

## Main results

* `PaperLib.DiophantineApproximation.isPseudoPisot_iff`,
  `PaperLib.DiophantineApproximation.isPseudoPisot_iff_nextCoeff`,
  `PaperLib.DiophantineApproximation.isPseudoPisot_iff_trace`: characterizations of
  `PaperLib.DiophantineApproximation.IsPseudoPisot` via complex conjugate sums,
  `Polynomial.nextCoeff`, and `Algebra.trace ℚ ℚ⟮α⟯`.
* `PaperLib.DiophantineApproximation.IsPseudoPisot.isIntegral`,
  `PaperLib.DiophantineApproximation.IsPseudoPisot.ne_zero`,
  `PaperLib.DiophantineApproximation.IsPseudoPisot.eq_of_one_le_norm`: rational integrality,
  nonvanishing, and uniqueness of the dominant root outside the open unit disc.
* `PaperLib.DiophantineApproximation.sum_aroots_minpoly_rat_eq_neg_nextCoeff`,
  `PaperLib.DiophantineApproximation.trace_adjoinSimple_eq_neg_nextCoeff_minpoly_rat`,
  `PaperLib.DiophantineApproximation.trace_adjoinSimple_eq_sum_aroots_minpoly_rat`: identities
  equating the sum of complex roots of `minpoly ℚ α`, `-(minpoly ℚ α).nextCoeff`, and
  `Algebra.trace ℚ ℚ⟮α⟯` for algebraic `α : ℝ`.
* `PaperLib.DiophantineApproximation.IsPseudoPisot.neg`,
  `PaperLib.DiophantineApproximation.isPseudoPisot_neg_iff`: negation symmetry.
* `PaperLib.DiophantineApproximation.IsPisot.isPseudoPisot`: every Pisot number is pseudo-Pisot.
* `PaperLib.DiophantineApproximation.isPseudoPisot_ratCast_iff`,
  `PaperLib.DiophantineApproximation.isPseudoPisot_intCast_iff`,
  `PaperLib.DiophantineApproximation.isPseudoPisot_natCast_iff`,
  `PaperLib.DiophantineApproximation.isPseudoPisot_ofNat`,
  `PaperLib.DiophantineApproximation.not_isPseudoPisot_ratCast_of_distInt_pos`: rational, integer,
  and nearest-integer distance criteria.
* `PaperLib.DiophantineApproximation.isPseudoPisot_one_add_half_sqrt_two`,
  `PaperLib.DiophantineApproximation.not_isPisot_one_add_half_sqrt_two`,
  `PaperLib.DiophantineApproximation.not_isPseudoPisot_three_div_two`,
  `PaperLib.DiophantineApproximation.not_isPseudoPisot_sqrt_two`,
  `PaperLib.DiophantineApproximation.not_isPseudoPisot_one`,
  `PaperLib.DiophantineApproximation.not_isPseudoPisot_zero`: non-integral quadratic separation
  witness and negative witnesses.

## References

* Pietro Corvaja and Umberto Zannier, *On the rational approximations to the powers of an algebraic
  number: Solution of two problems of Mahler and Mendès France*, Acta Math. **193** (2004),
  175–191, `doi:10.1007/bf02392563`.
* Kurt Mahler, *On the fractional parts of the powers of a rational number (II)*, Mathematika **4**
  (1957), 122–124, `doi:10.1112/s0025579300001170`.
* M.-J. Bertin, A. Decomps-Guilloux, M. Grandet-Hugot, M. Pathiaux-Delefosse, and J.-P. Schreiber,
  *Pisot and Salem Numbers*, Birkhäuser, 1992, `doi:10.1007/978-3-0348-8632-1`,
  `ISBN 9783034897068`.
* Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2001, `doi:10.1017/cbo9780511542879`, `ISBN 9780521846158`.
-/

public section

open Polynomial
open scoped IntermediateField

namespace PaperLib.DiophantineApproximation

open TauCeti

/-- A real number `α` is *pseudo-Pisot* if it is algebraic over `ℚ`, satisfies `1 < |α|`, has
every other complex Galois conjugate `z ≠ α` in the open unit disc (`‖z‖ < 1`), and has rational
integer trace (the sum of the complex roots of `minpoly ℚ α` with multiplicity is in `ℤ`). -/
structure IsPseudoPisot (α : ℝ) : Prop where
  /-- A pseudo-Pisot number is algebraic over `ℚ`. -/
  isAlgebraic : IsAlgebraic ℚ α
  /-- A pseudo-Pisot number has absolute value strictly greater than `1`. -/
  one_lt_abs : 1 < |α|
  /-- Every complex conjugate of a pseudo-Pisot number other than itself lies in the open unit
  disc. -/
  norm_lt_one ⦃z : ℂ⦄ : z ∈ (minpoly ℚ α).aroots ℂ → z ≠ α → ‖z‖ < 1
  /-- The sum of the complex roots of `minpoly ℚ α` counted with multiplicity is an integer. -/
  exists_int_sum_aroots : ∃ m : ℤ, ((minpoly ℚ α).aroots ℂ).sum = (m : ℂ)

/-- Unfolding characterization of `PaperLib.DiophantineApproximation.IsPseudoPisot`. -/
@[grind =]
theorem isPseudoPisot_iff {α : ℝ} :
    IsPseudoPisot α ↔
      IsAlgebraic ℚ α ∧ 1 < |α| ∧ (∀ z ∈ (minpoly ℚ α).aroots ℂ, z ≠ α → ‖z‖ < 1) ∧
        ∃ m : ℤ, ((minpoly ℚ α).aroots ℂ).sum = (m : ℂ) :=
  ⟨fun h ↦ ⟨h.isAlgebraic, h.one_lt_abs, fun _ hz hne ↦ h.norm_lt_one hz hne,
      h.exists_int_sum_aroots⟩,
    fun ⟨halg, h1, hnorm, hsum⟩ ↦ ⟨halg, h1, fun _ hz hne ↦ hnorm _ hz hne, hsum⟩⟩

namespace IsPseudoPisot

variable {α : ℝ}

/-- Every pseudo-Pisot number is integral over `ℚ`. -/
theorem isIntegral (h : IsPseudoPisot α) : IsIntegral ℚ α :=
  h.isAlgebraic.isIntegral

/-- Every pseudo-Pisot number is nonzero. -/
theorem ne_zero (h : IsPseudoPisot α) : α ≠ 0 := by
  intro h0
  have habs := h.one_lt_abs
  rw [h0, abs_zero] at habs
  exact (zero_lt_one.trans habs).false

/-- A pseudo-Pisot number `α` is the unique root of `minpoly ℚ α` in `ℂ` outside the open unit
disc. -/
theorem eq_of_one_le_norm (h : IsPseudoPisot α) {z : ℂ} (hz : z ∈ (minpoly ℚ α).aroots ℂ)
    (hz1 : 1 ≤ ‖z‖) : z = α :=
  of_not_not fun hne ↦ (h.norm_lt_one hz hne).not_ge hz1

end IsPseudoPisot

/-! ### Sum of conjugates, `nextCoeff`, and field trace characterizations -/

/-- For `α : ℝ` algebraic over `ℚ`, the sum of the complex roots of `minpoly ℚ α` counted with
multiplicity equals `-(minpoly ℚ α).nextCoeff` cast to `ℂ`. -/
theorem sum_aroots_minpoly_rat_eq_neg_nextCoeff {α : ℝ} (hα : IsAlgebraic ℚ α) :
    ((minpoly ℚ α).aroots ℂ).sum = -(((minpoly ℚ α).nextCoeff : ℚ) : ℂ) := by
  have hm : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic hα.isIntegral).map (algebraMap ℚ ℂ)
  have hsp : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).Splits :=
    IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ ℂ))
  have hnext := hsp.nextCoeff_eq_neg_sum_roots_of_monic hm
  rw [nextCoeff_map (algebraMap ℚ ℂ).injective, eq_ratCast, ← aroots_def] at hnext
  exact neg_eq_iff_eq_neg.mp hnext.symm

/-- For `α : ℝ` algebraic over `ℚ`, the field trace of the canonical generator of `ℚ⟮α⟯` over `ℚ`
equals `-(minpoly ℚ α).nextCoeff`. -/
theorem trace_adjoinSimple_eq_neg_nextCoeff_minpoly_rat {α : ℝ} (hα : IsAlgebraic ℚ α) :
    Algebra.trace ℚ ℚ⟮α⟯ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ =
      -(minpoly ℚ α).nextCoeff :=
  trace_adjoinSimpleGen hα.isIntegral

/-- For `α : ℝ` algebraic over `ℚ`, the field trace of the canonical generator of `ℚ⟮α⟯` over `ℚ`,
cast to `ℂ`, equals the sum of the complex roots of `minpoly ℚ α` counted with multiplicity. -/
theorem trace_adjoinSimple_eq_sum_aroots_minpoly_rat {α : ℝ} (hα : IsAlgebraic ℚ α) :
    (Algebra.trace ℚ ℚ⟮α⟯ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : ℂ) =
      ((minpoly ℚ α).aroots ℂ).sum := by
  rw [trace_adjoinSimple_eq_neg_nextCoeff_minpoly_rat hα, Rat.cast_neg,
    sum_aroots_minpoly_rat_eq_neg_nextCoeff hα]

/-- Characterization of `PaperLib.DiophantineApproximation.IsPseudoPisot` via the subleading
coefficient `nextCoeff` of `minpoly ℚ α`. -/
theorem isPseudoPisot_iff_nextCoeff {α : ℝ} :
    IsPseudoPisot α ↔
      IsAlgebraic ℚ α ∧ 1 < |α| ∧ (∀ z ∈ (minpoly ℚ α).aroots ℂ, z ≠ α → ‖z‖ < 1) ∧
        ∃ m : ℤ, -(minpoly ℚ α).nextCoeff = (m : ℚ) := by
  rw [isPseudoPisot_iff]
  refine and_congr_right fun hα ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [sum_aroots_minpoly_rat_eq_neg_nextCoeff hα]
  refine exists_congr fun m ↦ ?_
  rw [← Rat.cast_neg, ← Rat.cast_intCast (α := ℂ) m, Rat.cast_inj]

/-- Characterization of `PaperLib.DiophantineApproximation.IsPseudoPisot` via the field trace
`Algebra.trace ℚ ℚ⟮α⟯` of `α`. -/
theorem isPseudoPisot_iff_trace {α : ℝ} :
    IsPseudoPisot α ↔
      IsAlgebraic ℚ α ∧ 1 < |α| ∧ (∀ z ∈ (minpoly ℚ α).aroots ℂ, z ≠ α → ‖z‖ < 1) ∧
        ∃ m : ℤ,
          Algebra.trace ℚ ℚ⟮α⟯ ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ = (m : ℚ) := by
  rw [isPseudoPisot_iff_nextCoeff]
  refine and_congr_right fun hα ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [trace_adjoinSimple_eq_neg_nextCoeff_minpoly_rat hα]

/-! ### Negation symmetry -/

private lemma aroots_minpoly_rat_neg (α : ℝ) :
    (minpoly ℚ (-α)).aroots ℂ = ((minpoly ℚ α).aroots ℂ).map Neg.neg := by
  have hpow : ((-1 : ℂ) ^ (minpoly ℚ α).natDegree) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [aroots_def, minpoly.neg, Polynomial.map_mul,
    show ((-1 : ℚ[X]) ^ (minpoly ℚ α).natDegree).map (algebraMap ℚ ℂ) =
      C ((-1 : ℂ) ^ (minpoly ℚ α).natDegree) by simp,
    roots_C_mul _ hpow, Polynomial.map_comp, Polynomial.map_neg, map_X, roots_comp_neg_X,
    ← aroots_def]

/-- If `α` is pseudo-Pisot, then `-α` is also pseudo-Pisot. -/
theorem IsPseudoPisot.neg {α : ℝ} (h : IsPseudoPisot α) : IsPseudoPisot (-α) := by
  refine ⟨h.isAlgebraic.neg, by simpa only [abs_neg] using h.one_lt_abs, ?_, ?_⟩
  · intro z hz hne
    rw [aroots_minpoly_rat_neg, Multiset.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw_ne : w ≠ α := by
      intro hw_eq
      apply hne
      rw [hw_eq, Complex.ofReal_neg]
    simpa only [norm_neg] using h.norm_lt_one hw hw_ne
  · obtain ⟨m, hm⟩ := h.exists_int_sum_aroots
    refine ⟨-m, ?_⟩
    rw [aroots_minpoly_rat_neg, Multiset.sum_map_neg', hm, Int.cast_neg]

/-- A real number `-α` is pseudo-Pisot if and only if `α` is pseudo-Pisot. -/
@[simp, grind =]
theorem isPseudoPisot_neg_iff {α : ℝ} : IsPseudoPisot (-α) ↔ IsPseudoPisot α :=
  ⟨fun h ↦ neg_neg α ▸ h.neg, IsPseudoPisot.neg⟩

/-! ### Bridges to Pisot numbers, rationals, integers, and `Real.distInt` -/

/-- Every Pisot number is a pseudo-Pisot number. -/
theorem IsPisot.isPseudoPisot {θ : ℝ} (h : IsPisot θ) : IsPseudoPisot θ := by
  obtain ⟨hint, h1, hroots⟩ := isPisot_iff_minpoly_rat.mp h
  refine isPseudoPisot_iff_nextCoeff.mpr ⟨hint.tower_top.isAlgebraic, h1.trans_le (le_abs_self θ),
    hroots, -(minpoly ℤ θ).nextCoeff, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
    nextCoeff_map (RingHom.injective_int (algebraMap ℤ ℚ)), eq_intCast, Int.cast_neg]

/-- A rational number `q` is pseudo-Pisot when cast to `ℝ` if and only if `1 < |(q : ℝ)|` and `q`
is an integer. -/
@[grind =]
theorem isPseudoPisot_ratCast_iff {q : ℚ} :
    IsPseudoPisot (q : ℝ) ↔ 1 < |(q : ℝ)| ∧ ∃ m : ℤ, q = m := by
  have hmin : minpoly ℚ (q : ℝ) = X - C q := minpoly.eq_X_sub_C ℝ q
  rw [isPseudoPisot_iff, hmin, aroots_X_sub_C]
  refine ⟨fun ⟨_, h1, _, m, hm⟩ ↦ ⟨h1, m, ?_⟩, fun ⟨h1, m, hm⟩ ↦ ?_⟩
  · rw [Multiset.sum_singleton, eq_ratCast, ← Rat.cast_intCast (α := ℂ) m, Rat.cast_inj] at hm
    exact hm
  · refine ⟨isAlgebraic_algebraMap q, h1, fun z hz hne ↦ ?_, m, ?_⟩
    · rw [Multiset.mem_singleton, eq_ratCast] at hz
      exact absurd (hz.trans (Complex.ofReal_ratCast q).symm) hne
    · rw [Multiset.sum_singleton, eq_ratCast, hm, Rat.cast_intCast]

/-- An integer `m` is pseudo-Pisot when cast to `ℝ` if and only if `1 < |m|`. -/
@[simp, grind =]
theorem isPseudoPisot_intCast_iff {m : ℤ} : IsPseudoPisot (m : ℝ) ↔ 1 < |m| := by
  rw [← Rat.cast_intCast m, isPseudoPisot_ratCast_iff, Rat.cast_intCast]
  refine ⟨fun ⟨h1, _⟩ ↦ by exact_mod_cast h1, fun h1 ↦ ⟨by exact_mod_cast h1, m, rfl⟩⟩

/-- A natural number `n` is pseudo-Pisot when cast to `ℝ` if and only if `2 ≤ n`. -/
@[simp, grind =]
theorem isPseudoPisot_natCast_iff {n : ℕ} : IsPseudoPisot (n : ℝ) ↔ 2 ≤ n := by
  rw [← Int.cast_natCast n, isPseudoPisot_intCast_iff, abs_of_nonneg (Int.natCast_nonneg n)]
  omega

/-- Every numeral `n ≥ 2` is pseudo-Pisot. -/
@[simp]
theorem isPseudoPisot_ofNat (n : ℕ) [n.AtLeastTwo] : IsPseudoPisot (ofNat(n) : ℝ) :=
  isPseudoPisot_natCast_iff.mpr Nat.AtLeastTwo.prop

/-- Any rational number `q` with positive distance to the nearest integer (`0 < Real.distInt q`) is
not pseudo-Pisot. -/
theorem not_isPseudoPisot_ratCast_of_distInt_pos {q : ℚ} (hq : 0 < Real.distInt (q : ℝ)) :
    ¬ IsPseudoPisot (q : ℝ) := by
  intro h
  obtain ⟨_, m, rfl⟩ := isPseudoPisot_ratCast_iff.mp h
  rw [Rat.cast_intCast, Real.distInt_intCast] at hq
  exact lt_irrefl 0 hq

/-! ### Concrete positive and negative witnesses -/

private lemma minpoly_rat_one_add_half_sqrt_two :
    minpoly ℚ (1 + Real.sqrt 2 / 2) = X ^ 2 - 2 * X + C (1 / 2) := by
  set α : ℝ := 1 + Real.sqrt 2 / 2
  set P : ℚ[X] := X ^ 2 - 2 * X + C (1 / 2)
  have hP_monic : P.Monic := by
    dsimp only [P]
    monicity!
  have hP_deg : P.natDegree = 2 := by
    dsimp only [P]
    compute_degree!
  have haeval : aeval α P = 0 := by
    have hsq : (α - 1) ^ 2 = 1 / 2 := by
      rw [show α - 1 = Real.sqrt 2 / 2 by dsimp only [α]; ring, div_pow,
        Real.sq_sqrt zero_le_two]
      norm_num
    dsimp only [P]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat, eq_ratCast]
    push_cast
    linarith
  have hint : IsIntegral ℚ α := ⟨P, hP_monic, haeval⟩
  have hnot_rat : α ∉ Set.range (algebraMap ℚ ℝ) := by
    rintro ⟨q, hq⟩
    have hsqrt : Real.sqrt 2 = ((2 * q - 2 : ℚ) : ℝ) := by
      rw [eq_ratCast] at hq
      push_cast
      dsimp only [α] at hq
      linarith
    exact irrational_sqrt_two.ne_rat (2 * q - 2) hsqrt
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP_monic
    (minpoly.dvd ℚ α haeval) ?_).symm
  rw [hP_deg]
  exact (minpoly.two_le_natDegree_iff hint).mpr hnot_rat

/-- The non-integral quadratic irrational `1 + Real.sqrt 2 / 2` is pseudo-Pisot: its minimal
polynomial over `ℚ` is `X ^ 2 - 2 * X + 1 / 2`, its conjugate `1 - Real.sqrt 2 / 2` lies in
`(0, 1)`, and its trace over `ℚ` is `2`. -/
theorem isPseudoPisot_one_add_half_sqrt_two : IsPseudoPisot (1 + Real.sqrt 2 / 2) := by
  set α : ℝ := 1 + Real.sqrt 2 / 2
  set α' : ℝ := 1 - Real.sqrt 2 / 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt_two : Real.sqrt 2 < 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmin : minpoly ℚ α = X ^ 2 - 2 * X + C (1 / 2) := minpoly_rat_one_add_half_sqrt_two
  have halg : IsAlgebraic ℚ α :=
    ⟨X ^ 2 - 2 * X + C (1 / 2),
      (by monicity! : (X ^ 2 - 2 * X + C (1 / 2) : ℚ[X]).Monic).ne_zero,
      hmin ▸ minpoly.aeval ℚ α⟩
  refine isPseudoPisot_iff_nextCoeff.mpr ⟨halg, ?_, ?_, 2, ?_⟩
  · have h1 : 1 < α := by dsimp only [α]; linarith
    exact h1.trans_le (le_abs_self α)
  · intro z hz hne
    rw [hmin, mem_aroots] at hz
    obtain ⟨_, heval⟩ := hz
    have hfac : aeval z (X ^ 2 - 2 * X + C (1 / 2) : ℚ[X]) =
        (z - (α : ℂ)) * (z - (α' : ℂ)) := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt zero_le_two
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat, eq_ratCast]
      dsimp only [α, α']
      push_cast
      linear_combination hsq / 4
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at heval
    rcases heval with rfl | rfl
    · exact absurd rfl hne
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      dsimp only [α']
      exact ⟨by linarith, by linarith⟩
  · have hdeg : (X ^ 2 - 2 * X + C (1 / 2) : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hmin, nextCoeff_of_natDegree_pos (by omega)]
    rw [hdeg]
    simp only [Nat.add_one_sub_one, coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X,
      coeff_C]
    norm_num

/-- The pseudo-Pisot number `1 + Real.sqrt 2 / 2` is not a Pisot number because its constant minimal
polynomial coefficient `1 / 2` is not an integer. -/
theorem not_isPisot_one_add_half_sqrt_two : ¬ IsPisot (1 + Real.sqrt 2 / 2) := by
  intro h
  have heq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.isIntegral
  rw [minpoly_rat_one_add_half_sqrt_two] at heq
  have hc0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) heq
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_C,
    coeff_map, eq_intCast] at hc0
  norm_num at hc0
  have hmul : (2 * (minpoly ℤ (1 + Real.sqrt 2 / 2)).coeff 0 : ℚ) = 1 := by linarith
  have hmul_int : 2 * (minpoly ℤ (1 + Real.sqrt 2 / 2)).coeff 0 = 1 := by exact_mod_cast hmul
  omega

/-- The rational number `3 / 2` is not pseudo-Pisot. -/
theorem not_isPseudoPisot_three_div_two : ¬ IsPseudoPisot (3 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = ((3 / 2 : ℚ) : ℝ) by norm_num, isPseudoPisot_ratCast_iff]
  rintro ⟨_, m, hm⟩
  have hmul : (2 * m : ℚ) = 3 := by linarith
  have hmul_int : 2 * m = 3 := by exact_mod_cast hmul
  omega

/-- `Real.sqrt 2` is not pseudo-Pisot because its conjugate `-Real.sqrt 2` lies outside the closed
unit disc. -/
theorem not_isPseudoPisot_sqrt_two : ¬ IsPseudoPisot (Real.sqrt 2) := by
  intro h
  have hmin : minpoly ℚ (Real.sqrt 2) = X ^ 2 - C 2 := by
    have hP : (X ^ 2 - C 2 : ℚ[X]).Monic := by monicity!
    have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have haeval : aeval (Real.sqrt 2) (X ^ 2 - C 2 : ℚ[X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
      norm_num [Real.sq_sqrt zero_le_two]
    have hnot_rat : Real.sqrt 2 ∉ Set.range (algebraMap ℚ ℝ) := by
      rintro ⟨q, hq⟩
      exact irrational_sqrt_two ⟨q, by simpa using hq⟩
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h.isIntegral) hP
      (minpoly.dvd ℚ (Real.sqrt 2) haeval) ?_).symm
    rw [hdeg]
    exact (minpoly.two_le_natDegree_iff h.isIntegral).mpr hnot_rat
  have hroot : ((-Real.sqrt 2 : ℝ) : ℂ) ∈ (minpoly ℚ (Real.sqrt 2)).aroots ℂ := by
    rw [hmin, mem_aroots]
    refine ⟨X_pow_sub_C_ne_zero two_pos (2 : ℚ), ?_⟩
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    rw [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Complex.ofReal_neg, neg_sq, hsq]
    norm_num
  have hne : ((-Real.sqrt 2 : ℝ) : ℂ) ≠ (Real.sqrt 2 : ℂ) := by
    exact_mod_cast (by linarith [Real.one_lt_sqrt_two] : -Real.sqrt 2 ≠ Real.sqrt 2)
  have hlt := h.norm_lt_one hroot hne
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (zero_lt_one.trans Real.one_lt_sqrt_two)] at hlt
  exact Real.one_lt_sqrt_two.not_gt hlt

/-- The real number `1` is not pseudo-Pisot because the inequality `1 < |α|` is strict. -/
theorem not_isPseudoPisot_one : ¬ IsPseudoPisot 1 :=
  fun h ↦ lt_irrefl (1 : ℝ) (by simpa using h.one_lt_abs)

/-- The real number `0` is not pseudo-Pisot. -/
theorem not_isPseudoPisot_zero : ¬ IsPseudoPisot 0 :=
  fun h ↦ h.ne_zero rfl

end PaperLib.DiophantineApproximation
