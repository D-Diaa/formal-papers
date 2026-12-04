module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder

import Mathlib.Data.ZMod.Units
import PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover.OutAutSeries
import PaperLib.Meta.Megatheorem
import TauCeti.GroupTheory.Solvable

/-!
# Outer Automorphism Structure and Order Tables of Finite Simple Groups

This module formalizes the Steinberg–Gorenstein–Lyons–Solomon outer automorphism structure theorem
across the full classification index `TauCeti.CFSGIndex` of finite simple groups, together with
the exact diagonal and field–graph outer automorphism order tables, the unconditional cubic
inequality $o(i)^3 < N(i)$ on all non-cyclic classification indices, and corollaries unifying
Schreier's derived-length-$3$ theorem, Fawcett's cubic outer automorphism bound, and triviality of
outer automorphism groups such as $\mathrm{Out}(\mathrm{Co}_3) = 1$.

## Main declarations

- Expected order tables: `expectedSporadicOutAutOrder`, `expectedLieOutDiagOrder`,
  `expectedLieFieldGraphOrder`, `expectedOutDiagOrder`, `expectedFieldGraphOrder`,
  `expectedOutAutOrder` (with `_def` and `@[simp]` constructor characterizations).
- Unconditional arithmetic and cubic bound: `two_mul_exponent_le_card`, `expectedOutAutOrder_pos`,
  `expectedOutAutOrder_cubed_lt_expectedOrder_of_not_isCyclicFamily`.
- Canonical megatheorem: `exists_outDiag_normal_series_cfsgIndex`.
- Corollaries: `derivedSeries_outAut_three_cfsgIndex`, `natCard_outAut_eq_expectedOutAutOrder`,
  `subsingleton_outAut_of_expectedOutAutOrder_eq_one`.
- Unconditional base-case and sharpness witnesses:
  `exists_outDiag_normal_series_cfsgIndex_cyclic`,
  `not_exists_abelian_metabelian_series_fin_five_pi_zmod_two`,
  `not_expectedOutAutOrder_cubed_lt_expectedOrder_cyclic_five`.

- `\label{def:fsg-outaut-struct-orders}`: `expectedSporadicOutAutOrder`,
  `expectedSporadicOutAutOrder_def`, `expectedLieOutDiagOrder`, `expectedLieOutDiagOrder_def`,
  `expectedLieFieldGraphOrder`, `expectedLieFieldGraphOrder_def`, `expectedOutDiagOrder`,
  `expectedOutDiagOrder_def`, `expectedFieldGraphOrder`, `expectedFieldGraphOrder_def`,
  `expectedOutAutOrder`, `expectedOutAutOrder_def`, `expectedOutAutOrder_cyclic`,
  `expectedOutAutOrder_alternating`, `expectedOutAutOrder_lie`, `expectedOutAutOrder_sporadic`.
- `\label{prop:fsg-outaut-struct-cubic}`: `two_mul_exponent_le_card`, `expectedOutAutOrder_pos`,
  `expectedOutAutOrder_cubed_lt_expectedOrder_of_not_isCyclicFamily`.
- `\label{thm:fsg-outaut-struct-pillar}`: `exists_outDiag_normal_series_cfsgIndex`.
- `\label{cor:fsg-outaut-struct-corollaries}`: `derivedSeries_outAut_three_cfsgIndex`,
  `natCard_outAut_eq_expectedOutAutOrder`, `subsingleton_outAut_of_expectedOutAutOrder_eq_one`.
- `\label{prop:fsg-outaut-struct-witnesses}`: `exists_outDiag_normal_series_cfsgIndex_cyclic`,
  `not_exists_abelian_metabelian_series_fin_five_pi_zmod_two`,
  `not_expectedOutAutOrder_cubed_lt_expectedOrder_cyclic_five`.

## References

- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups,
  Number 3* (Part I, Chapter A: Almost Simple $K$-Groups), Mathematical Surveys and Monographs
  **40**, Number 3, American Mathematical Society, Providence, RI, 1998, Theorem 2.5.12 (pp. 58–59),
  Proposition 5.2.1, and Section 5.3 (Table 5.3), `doi:10.1090/surv/040.3`.
- R. Steinberg, *Automorphisms of Finite Linear Groups*, *Canad. J. Math.* **12** (1960),
  606–615, `doi:10.4153/cjm-1960-054-6`.
- R. Steinberg, *Lectures on Chevalley Groups*, Yale University Lecture Notes (1967–1968),
  reprinted in University Lecture Series **66**, American Mathematical Society, Providence, RI,
  2016, Section 10 (Theorem 30) and Section 11, `doi:10.1090/ulect/066`.
- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson, *ATLAS of Finite
  Groups*, Oxford University Press, Oxford, 1985, ISBN `0-19-853199-0`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**,
  Springer-Verlag, London, 2009, Section 4.9.3 and Chapters 3–5, `doi:10.1007/978-1-84800-988-2`.
-/

public section

open scoped commutatorElement

namespace PaperLib.GroupTheory.FiniteSimpleGroup

/-! ### 1. Expected Diagonal, Field–Graph, and Outer Automorphism Order Tables -/

section ExpectedOrderTables

/-- Exact expected outer automorphism order $|\mathrm{Out}(S)| \in \{1, 2\}$ for each of the
twenty-six sporadic simple groups (ATLAS 1985; Gorenstein–Lyons–Solomon Number 3, Table 5.3). -/
@[expose] def expectedSporadicOutAutOrder : TauCeti.SporadicName → ℕ
  | .M12 | .M22 | .J2 | .J3 | .HS | .McL | .He | .Suz | .ONan | .Fi22 | .Fi24Prime | .HN => 2
  | .M11 | .M23 | .M24 | .J1 | .J4 | .Ru | .Co1 | .Co2 | .Co3 | .Fi23 | .Ly | .Th | .B | .M => 1

/-- Definitional equality unfolding `expectedSporadicOutAutOrder`. -/
theorem expectedSporadicOutAutOrder_def (s : TauCeti.SporadicName) :
    expectedSporadicOutAutOrder s =
      match s with
      | .M12 | .M22 | .J2 | .J3 | .HS | .McL | .He | .Suz | .ONan | .Fi22 | .Fi24Prime | .HN => 2
      | .M11 | .M23 | .M24 | .J1 | .J4 | .Ru | .Co1 | .Co2 | .Co3 | .Fi23 | .Ly | .Th | .B
      | .M => 1 := rfl

/-- Exact expected diagonal outer automorphism order $|\mathrm{Outdiag}(G)| = z(d)$ for a finite
simple group of Lie type indexed by `d : TauCeti.LieTypeIndex`. -/
@[expose] def expectedLieOutDiagOrder (d : TauCeti.LieTypeIndex) : ℕ :=
  d.centerOrder

/-- Definitional equality unfolding `expectedLieOutDiagOrder`. -/
theorem expectedLieOutDiagOrder_def (d : TauCeti.LieTypeIndex) :
    expectedLieOutDiagOrder d = d.centerOrder := rfl

/-- Exact expected field–graph outer automorphism factor $|\mathrm{Out}(G)/\mathrm{Outdiag}(G)|$
for a finite simple group of Lie type indexed by `d : TauCeti.LieTypeIndex`
(Gorenstein–Lyons–Solomon Number 3, Theorem 2.5.12). -/
@[expose] def expectedLieFieldGraphOrder : TauCeti.LieTypeIndex → ℕ
  | .A r q => if r = 1 then q.exponent else 2 * q.exponent
  | .twistedA _ q => 2 * q.exponent
  | .B r q => if r = 2 ∧ q.p = 2 then 2 * q.exponent else q.exponent
  | .C _ q => q.exponent
  | .D r q => if r = 4 then 6 * q.exponent else 2 * q.exponent
  | .twistedD _ q => 2 * q.exponent
  | .E6 q => 2 * q.exponent
  | .twistedE6 q => 2 * q.exponent
  | .E7 q => q.exponent
  | .E8 q => q.exponent
  | .F4 q => if q.p = 2 then 2 * q.exponent else q.exponent
  | .G2 q => if q.p = 3 then 2 * q.exponent else q.exponent
  | .trialityD4 q => 3 * q.exponent
  | .suzuki m | .reeG2 m | .reeF4 m => 2 * m + 1
  | .tits => 2

/-- Definitional equality unfolding `expectedLieFieldGraphOrder`. -/
theorem expectedLieFieldGraphOrder_def (d : TauCeti.LieTypeIndex) :
    expectedLieFieldGraphOrder d =
      match d with
      | .A r q => if r = 1 then q.exponent else 2 * q.exponent
      | .twistedA _ q => 2 * q.exponent
      | .B r q => if r = 2 ∧ q.p = 2 then 2 * q.exponent else q.exponent
      | .C _ q => q.exponent
      | .D r q => if r = 4 then 6 * q.exponent else 2 * q.exponent
      | .twistedD _ q => 2 * q.exponent
      | .E6 q => 2 * q.exponent
      | .twistedE6 q => 2 * q.exponent
      | .E7 q => q.exponent
      | .E8 q => q.exponent
      | .F4 q => if q.p = 2 then 2 * q.exponent else q.exponent
      | .G2 q => if q.p = 3 then 2 * q.exponent else q.exponent
      | .trialityD4 q => 3 * q.exponent
      | .suzuki m | .reeG2 m | .reeF4 m => 2 * m + 1
      | .tits => 2 := rfl

/-- Exact expected order of the distinguished normal abelian subgroup
$D \trianglelefteq \mathrm{Out}(G_i)$ across all four families of `TauCeti.CFSGIndex`. -/
@[expose] def expectedOutDiagOrder : TauCeti.CFSGIndex → ℕ
  | .cyclic p _ => p - 1
  | .alternating _ _ => 1
  | .lie d => expectedLieOutDiagOrder d.1
  | .sporadic _ => 1

/-- Definitional equality unfolding `expectedOutDiagOrder`. -/
theorem expectedOutDiagOrder_def (i : TauCeti.CFSGIndex) :
    expectedOutDiagOrder i =
      match i with
      | .cyclic p _ => p - 1
      | .alternating _ _ => 1
      | .lie d => expectedLieOutDiagOrder d.1
      | .sporadic _ => 1 := rfl

/-- Exact expected order of the metabelian quotient $\mathrm{Out}(G_i) / D$ across all four
families of `TauCeti.CFSGIndex`. -/
@[expose] def expectedFieldGraphOrder : TauCeti.CFSGIndex → ℕ
  | .cyclic _ _ => 1
  | .alternating n _ => if n = 6 then 4 else 2
  | .lie d => expectedLieFieldGraphOrder d.1
  | .sporadic s => expectedSporadicOutAutOrder s

/-- Definitional equality unfolding `expectedFieldGraphOrder`. -/
theorem expectedFieldGraphOrder_def (i : TauCeti.CFSGIndex) :
    expectedFieldGraphOrder i =
      match i with
      | .cyclic _ _ => 1
      | .alternating n _ => if n = 6 then 4 else 2
      | .lie d => expectedLieFieldGraphOrder d.1
      | .sporadic s => expectedSporadicOutAutOrder s := rfl

/-- Exact expected total order $|\mathrm{Out}(G_i)| = d(i) g(i)$ across `TauCeti.CFSGIndex`. -/
@[expose] def expectedOutAutOrder (i : TauCeti.CFSGIndex) : ℕ :=
  expectedOutDiagOrder i * expectedFieldGraphOrder i

/-- Definitional equality unfolding `expectedOutAutOrder`. -/
theorem expectedOutAutOrder_def (i : TauCeti.CFSGIndex) :
    expectedOutAutOrder i = expectedOutDiagOrder i * expectedFieldGraphOrder i := rfl

/-- Expected outer automorphism order of a prime-order cyclic simple group is $p - 1$. -/
@[simp]
theorem expectedOutAutOrder_cyclic (p : ℕ) (hp : p.Prime) :
    expectedOutAutOrder (.cyclic p hp) = p - 1 := by
  simp [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder]

/-- Expected outer automorphism order of an alternating simple group $A_n$ ($n \ge 5$). -/
@[simp]
theorem expectedOutAutOrder_alternating (n : ℕ) (hn : 5 ≤ n) :
    expectedOutAutOrder (.alternating n hn) = if n = 6 then 4 else 2 := by
  simp [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder]

/-- Expected outer automorphism order of a valid Lie-type simple group. -/
@[simp]
theorem expectedOutAutOrder_lie (d : TauCeti.ValidLieTypeIndex) :
    expectedOutAutOrder (.lie d) =
      expectedLieOutDiagOrder d.1 * expectedLieFieldGraphOrder d.1 := rfl

/-- Expected outer automorphism order of a sporadic simple group. -/
@[simp]
theorem expectedOutAutOrder_sporadic (s : TauCeti.SporadicName) :
    expectedOutAutOrder (.sporadic s) = expectedSporadicOutAutOrder s := by
  simp [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder]

end ExpectedOrderTables

/-! ### 2. Unconditional Arithmetic Positivity and Cubic Order Bound -/

section ArithmeticCubicBound

private lemma two_mul_le_two_pow {f : ℕ} (hf : 1 ≤ f) : 2 * f ≤ 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

private lemma four_mul_le_two_pow {f : ℕ} (hf : 4 ≤ f) : 4 * f ≤ 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- For every prime power $q = p^f$ ($p$ prime, $f \ge 1$), one has $2f \le q$. -/
theorem two_mul_exponent_le_card (q : TauCeti.PrimePower) : 2 * q.exponent ≤ q.card := by
  have h1 : 2 * q.exponent ≤ 2 ^ q.exponent := two_mul_le_two_pow q.exponent_pos
  have h2 : 2 ^ q.exponent ≤ q.p ^ q.exponent := Nat.pow_le_pow_left q.prime_p.two_le q.exponent
  simpa [TauCeti.PrimePower.card_def] using h1.trans h2

private lemma four_mul_exponent_le_card {q : TauCeti.PrimePower} (hf : 4 ≤ q.exponent) :
    4 * q.exponent ≤ q.card := by
  have h1 : 4 * q.exponent ≤ 2 ^ q.exponent := four_mul_le_two_pow hf
  have h2 : 2 ^ q.exponent ≤ q.p ^ q.exponent := Nat.pow_le_pow_left q.prime_p.two_le q.exponent
  simpa [TauCeti.PrimePower.card_def] using h1.trans h2

private lemma expectedSporadicOutAutOrder_pos (s : TauCeti.SporadicName) :
    0 < expectedSporadicOutAutOrder s := by
  cases s <;> decide

private lemma expectedSporadicOutAutOrder_le_two (s : TauCeti.SporadicName) :
    expectedSporadicOutAutOrder s ≤ 2 := by
  cases s <;> decide

private lemma expectedLieFieldGraphOrder_pos (d : TauCeti.LieTypeIndex) :
    0 < expectedLieFieldGraphOrder d := by
  cases d with
  | A r q =>
    simp only [expectedLieFieldGraphOrder]
    split_ifs <;> have := q.exponent_pos <;> omega
  | B r q =>
    simp only [expectedLieFieldGraphOrder]
    split_ifs <;> have := q.exponent_pos <;> omega
  | D r q =>
    simp only [expectedLieFieldGraphOrder]
    split_ifs <;> have := q.exponent_pos <;> omega
  | F4 q | G2 q =>
    simp only [expectedLieFieldGraphOrder]
    split_ifs <;> have := q.exponent_pos <;> omega
  | twistedA _ q | C _ q | twistedD _ q | E6 q | twistedE6 q | E7 q | E8 q | trialityD4 q =>
    simp only [expectedLieFieldGraphOrder]
    have := q.exponent_pos
    omega
  | suzuki m | reeG2 m | reeF4 m =>
    simp only [expectedLieFieldGraphOrder]
    omega
  | tits => decide

/-- Every classification index has strictly positive expected outer automorphism order. -/
theorem expectedOutAutOrder_pos (i : TauCeti.CFSGIndex) : 0 < expectedOutAutOrder i := by
  cases i with
  | cyclic p hp =>
    have hp2 := hp.two_le
    simp only [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder]
    omega
  | alternating n _ =>
    simp only [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder]
    split_ifs <;> decide
  | lie d =>
    exact Nat.mul_pos d.1.centerOrder_pos (expectedLieFieldGraphOrder_pos d.1)
  | sporadic s =>
    simpa [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder] using
      expectedSporadicOutAutOrder_pos s

private lemma succ_pow_four_lt_twentyOne_mul_two_pow {r : ℕ} (hr : 4 ≤ r) :
    (r + 1) ^ 4 < 21 * 2 ^ (2 * r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    have hstep : (k + 2) ^ 4 ≤ 4 * (k + 1) ^ 4 := by
      calc (k + 2) ^ 4 = ((k + 2) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (k + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hsq 2
        _ = 4 * (k + 1) ^ 4 := by ring
    have hexp : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
      have : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    rw [hexp]
    linarith

private lemma two_mul_sub_one_le_tri_sub_three {r : ℕ} (hr : 4 ≤ r) :
    2 * r - 1 ≤ r * (r + 1) / 2 - 3 := by
  have h : 4 * r + 4 ≤ r * (r + 1) := by nlinarith
  omega

private lemma prod_Icc_ge_twentyOne {f : ℕ → ℕ} {r : ℕ} (hr : 4 ≤ r)
    (h2 : 3 ≤ f 2) (h3 : 7 ≤ f 3) (hpos : ∀ i ∈ Finset.Icc 2 (r + 1), 1 ≤ f i) :
    21 ≤ ∏ i ∈ Finset.Icc 2 (r + 1), f i := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 2 (r + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
    omega
  have hprod : ∏ i ∈ ({2, 3} : Finset ℕ), f i ≤ ∏ i ∈ Finset.Icc 2 (r + 1), f i := by
    have hmul := Finset.prod_sdiff hsub (f := f)
    have hsdiff : 1 ≤ ∏ i ∈ Finset.Icc 2 (r + 1) \ {2, 3}, f i :=
      Finset.one_le_prod fun i hi ↦ hpos i (Finset.sdiff_subset hi)
    rw [← hmul]
    exact Nat.le_mul_of_pos_left _ hsdiff
  rw [Finset.prod_pair (by decide)] at hprod
  nlinarith

private lemma prod_Icc_two_pow_ge_fortyFive {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    45 ≤ ∏ i ∈ Finset.Icc 1 r, (q ^ (2 * i) - 1) := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
    omega
  have hpos : ∀ i ∈ Finset.Icc 1 r, 1 ≤ q ^ (2 * i) - 1 := fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpow : 4 ≤ q ^ (2 * i) :=
      le_trans (by decide : 4 ≤ 2 ^ 2)
        (le_trans (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2 * i))
          (Nat.pow_le_pow_left hq (2 * i)))
    omega
  have hprod : ∏ i ∈ ({1, 2} : Finset ℕ), (q ^ (2 * i) - 1) ≤
      ∏ i ∈ Finset.Icc 1 r, (q ^ (2 * i) - 1) := by
    have hmul := Finset.prod_sdiff hsub (f := fun i ↦ q ^ (2 * i) - 1)
    have hsdiff : 1 ≤ ∏ i ∈ Finset.Icc 1 r \ {1, 2}, (q ^ (2 * i) - 1) :=
      Finset.one_le_prod fun i hi ↦ hpos i (Finset.sdiff_subset hi)
    rw [← hmul]
    exact Nat.le_mul_of_pos_left _ hsdiff
  rw [Finset.prod_pair (by decide)] at hprod
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hq4 : 16 ≤ q ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
  have h1 : 3 ≤ q ^ (2 * 1) - 1 := by simp only [mul_one]; omega
  have h2 : 15 ≤ q ^ (2 * 2) - 1 := by simp only [show 2 * 2 = 4 by rfl]; omega
  nlinarith

private lemma lie_A1_cubic_bound (q : TauCeti.PrimePower)
    (h4 : 4 ≤ q.card) (hdup : ¬ (q.card = 4 ∨ q.card = 5 ∨ q.card = 9)) :
    (TauCeti.LieTypeIndex.A 1 q).centerOrder ^ 4 *
        expectedLieFieldGraphOrder (.A 1 q) ^ 3 <
      (TauCeti.LieTypeIndex.A 1 q).chevalleyOrder := by
  have hU : (TauCeti.LieTypeIndex.A 1 q).chevalleyOrder = q.card * (q.card ^ 2 - 1) := by
    simp [TauCeti.LieTypeIndex.chevalleyOrder_A, Finset.Icc_self]
  have hz : (TauCeti.LieTypeIndex.A 1 q).centerOrder ≤ 2 :=
    Nat.gcd_le_left _ (by decide)
  have hg : expectedLieFieldGraphOrder (.A 1 q) = q.exponent := by
    simp [expectedLieFieldGraphOrder]
  rw [hU, hg]
  have hq7 : 7 ≤ q.card := by
    have hne6 : q.card ≠ 6 := fun h6 ↦ by
      have hpp := q.isPrimePow_card
      rw [h6] at hpp
      exact (by decide : ¬ IsPrimePow 6) hpp
    omega
  have hz4 : (TauCeti.LieTypeIndex.A 1 q).centerOrder ^ 4 ≤ 16 := by
    calc (TauCeti.LieTypeIndex.A 1 q).centerOrder ^ 4 ≤ 2 ^ 4 := Nat.pow_le_pow_left hz 4
      _ = 16 := by norm_num
  have h48 : 48 ≤ q.card ^ 2 - 1 := by
    have : 49 ≤ q.card ^ 2 := by nlinarith
    omega
  by_cases hf1 : q.exponent = 1
  · rw [hf1]
    nlinarith
  · by_cases hf2 : q.exponent = 2
    · have hp5 : 5 ≤ q.p := by
        have hp2 := q.prime_p.two_le
        by_contra hlt
        have hp234 : q.p = 2 ∨ q.p = 3 ∨ q.p = 4 := by omega
        rcases hp234 with hp2' | hp3' | hp4'
        · exact hdup (Or.inl (by simp [TauCeti.PrimePower.card_def, hp2', hf2]))
        · exact hdup (Or.inr (Or.inr (by simp [TauCeti.PrimePower.card_def, hp3', hf2])))
        · exact absurd (hp4' ▸ q.prime_p) (by decide)
      have hq25 : 25 ≤ q.card := by
        rw [TauCeti.PrimePower.card_def, hf2]
        nlinarith
      rw [hf2]
      nlinarith
    · by_cases hf3 : q.exponent = 3
      · by_cases hp2 : q.p = 2
        · have hq8 : q.card = 8 := by simp [TauCeti.PrimePower.card_def, hp2, hf3]
          have hz1 : (TauCeti.LieTypeIndex.A 1 q).centerOrder = 1 := by
            rw [TauCeti.LieTypeIndex.centerOrder_A, hq8]
            decide
          rw [hz1, hf3, hq8]
          norm_num
        · have hp3 : 3 ≤ q.p := by have := q.prime_p.two_le; omega
          have hq27 : 27 ≤ q.card := by
            rw [TauCeti.PrimePower.card_def, hf3]
            exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left hp3 3)
          rw [hf3]
          nlinarith
      · have hf4 : 4 ≤ q.exponent := by have := q.exponent_pos; omega
        have h4f : 4 * q.exponent ≤ q.card := four_mul_exponent_le_card hf4
        have h64 : 64 * q.exponent ^ 3 ≤ q.card ^ 3 := by
          calc 64 * q.exponent ^ 3 = (4 * q.exponent) ^ 3 := by ring
            _ ≤ q.card ^ 3 := Nat.pow_le_pow_left h4f 3
        have h16f : 16 * q.exponent ^ 3 * 4 ≤ q.card ^ 3 := by linarith
        have hmul : (TauCeti.LieTypeIndex.A 1 q).centerOrder ^ 4 * q.exponent ^ 3 ≤
            16 * q.exponent ^ 3 := Nat.mul_le_mul_right _ hz4
        have hqsub : q.card * (q.card ^ 2 - 1) = q.card ^ 3 - q.card := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
        rw [hqsub]
        have hq16 : 16 ≤ q.card := by omega
        have hqlt : q.card * 4 < q.card ^ 3 := by
          have hsq : 256 ≤ q.card ^ 2 :=
            le_trans (by decide : 256 ≤ 16 ^ 2) (Nat.pow_le_pow_left hq16 2)
          have h4 : 4 < q.card ^ 2 := by omega
          simpa [pow_succ'] using Nat.mul_lt_mul_of_pos_left h4 (by omega : 0 < q.card)
        omega

private lemma pow_sub_one_pos {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) : 0 < q ^ k - 1 := by
  have h2 : 2 ≤ q ^ k :=
    le_trans (by decide : 2 ≤ 2 ^ 1)
      (le_trans (Nat.pow_le_pow_right (by decide) hk) (Nat.pow_le_pow_left hq k))
  omega

private lemma lie_A_cubic_bound (r : ℕ) (q : TauCeti.PrimePower)
    (hrange : 1 ≤ r ∧ (r = 1 → 4 ≤ q.card))
    (hndup : ¬ ((r = 1 ∧ (q.card = 4 ∨ q.card = 5 ∨ q.card = 9)) ∨
      (r = 2 ∧ q.card = 2) ∨ (r = 3 ∧ q.card = 2))) :
    (TauCeti.LieTypeIndex.A r q).centerOrder ^ 4 *
        expectedLieFieldGraphOrder (.A r q) ^ 3 <
      (TauCeti.LieTypeIndex.A r q).chevalleyOrder := by
  have hq2 := q.isPrimePow_card.two_le
  have h2f := two_mul_exponent_le_card q
  by_cases hr1 : r = 1
  · subst hr1
    exact lie_A1_cubic_bound q (hrange.2 rfl) fun h ↦ hndup (Or.inl ⟨rfl, h⟩)
  · have hz : (TauCeti.LieTypeIndex.A r q).centerOrder ≤ r + 1 :=
      Nat.gcd_le_left _ (Nat.succ_pos r)
    have hg : expectedLieFieldGraphOrder (.A r q) = 2 * q.exponent := by
      simp [expectedLieFieldGraphOrder, hr1]
    rw [hg]
    have hlhs : (TauCeti.LieTypeIndex.A r q).centerOrder ^ 4 * (2 * q.exponent) ^ 3 ≤
        (r + 1) ^ 4 * q.card ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hz 4) (Nat.pow_le_pow_left h2f 3)
    by_cases hr2 : r = 2
    · subst hr2
      have hq3 : 3 ≤ q.card := by
        by_contra hlt
        exact hndup (Or.inr (Or.inl ⟨rfl, by omega⟩))
      have hIcc : Finset.Icc 2 (2 + 1) = {2, 3} := by decide
      have hU : (TauCeti.LieTypeIndex.A 2 q).chevalleyOrder =
          q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 - 1)) := by
        simp [TauCeti.LieTypeIndex.chevalleyOrder_A, hIcc]
      rw [hU]
      have h8 : 8 ≤ q.card ^ 2 - 1 := by
        have : 9 ≤ q.card ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hq3 2)
        omega
      have h26 : 26 ≤ q.card ^ 3 - 1 := by
        have : 27 ≤ q.card ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left hq3 3)
        omega
      have h208 : 208 ≤ (q.card ^ 2 - 1) * (q.card ^ 3 - 1) := by nlinarith
      have h81 : (2 + 1) ^ 4 * q.card ^ 3 = 81 * q.card ^ 3 := by ring
      have hq3pos : 0 < q.card ^ 3 := by positivity
      nlinarith
    · by_cases hr3 : r = 3
      · subst hr3
        have hq3 : 3 ≤ q.card := by
          by_contra hlt
          exact hndup (Or.inr (Or.inr ⟨rfl, by omega⟩))
        have hIcc : Finset.Icc 2 (3 + 1) = {2, 3, 4} := by decide
        have hU : (TauCeti.LieTypeIndex.A 3 q).chevalleyOrder =
            q.card ^ 6 * ((q.card ^ 2 - 1) * ((q.card ^ 3 - 1) * (q.card ^ 4 - 1))) := by
          simp [TauCeti.LieTypeIndex.chevalleyOrder_A, hIcc]
        rw [hU]
        have h8 : 8 ≤ q.card ^ 2 - 1 := by
          have : 9 ≤ q.card ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hq3 2)
          omega
        have h26 : 26 ≤ q.card ^ 3 - 1 := by
          have : 27 ≤ q.card ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left hq3 3)
          omega
        have h80 : 80 ≤ q.card ^ 4 - 1 := by
          have : 81 ≤ q.card ^ 4 := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_left hq3 4)
          omega
        have hfac : 2080 ≤ (q.card ^ 2 - 1) * ((q.card ^ 3 - 1) * (q.card ^ 4 - 1)) := by
          have h1 : 26 * 80 ≤ (q.card ^ 3 - 1) * (q.card ^ 4 - 1) := Nat.mul_le_mul h26 h80
          exact le_trans (by decide : 2080 ≤ 8 * (26 * 80)) (Nat.mul_le_mul h8 h1)
        have hq6 : q.card ^ 3 ≤ q.card ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        have h256 : (3 + 1) ^ 4 * q.card ^ 3 = 256 * q.card ^ 3 := by ring
        have hq3pos : 0 < q.card ^ 3 := by positivity
        nlinarith
      · have hr4 : 4 ≤ r := by omega
        have hprod : 21 ≤ ∏ i ∈ Finset.Icc 2 (r + 1), (q.card ^ i - 1) := by
          refine prod_Icc_ge_twentyOne hr4 ?_ ?_ fun i hi ↦ ?_
          · have : 4 ≤ q.card ^ 2 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hq2 2)
            omega
          · have : 8 ≤ q.card ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hq2 3)
            omega
          · exact pow_sub_one_pos hq2 (by have := (Finset.mem_Icc.mp hi).1; omega)
        have htri : 3 + (2 * r - 1) ≤ r * (r + 1) / 2 := by
          have := two_mul_sub_one_le_tri_sub_three hr4; omega
        have hpow : q.card ^ 3 * 2 ^ (2 * r - 1) ≤ q.card ^ (r * (r + 1) / 2) := by
          calc q.card ^ 3 * 2 ^ (2 * r - 1)
              ≤ q.card ^ 3 * q.card ^ (2 * r - 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 _)
            _ = q.card ^ (3 + (2 * r - 1)) := (pow_add _ _ _).symm
            _ ≤ q.card ^ (r * (r + 1) / 2) := Nat.pow_le_pow_right (by omega) htri
        have hbound : (r + 1) ^ 4 < 21 * 2 ^ (2 * r - 1) :=
          succ_pow_four_lt_twentyOne_mul_two_pow hr4
        have hq3pos : 0 < q.card ^ 3 := by positivity
        calc (TauCeti.LieTypeIndex.A r q).centerOrder ^ 4 * (2 * q.exponent) ^ 3
            ≤ (r + 1) ^ 4 * q.card ^ 3 := hlhs
          _ < 21 * 2 ^ (2 * r - 1) * q.card ^ 3 := Nat.mul_lt_mul_of_pos_right hbound hq3pos
          _ = q.card ^ 3 * 2 ^ (2 * r - 1) * 21 := by ring
          _ ≤ q.card ^ (r * (r + 1) / 2) *
                ∏ i ∈ Finset.Icc 2 (r + 1), (q.card ^ i - 1) := Nat.mul_le_mul hpow hprod

private lemma lie_twistedA_cubic_bound (r : ℕ) (q : TauCeti.PrimePower)
    (hrange : 2 ≤ r ∧ (r = 2 → 3 ≤ q.card)) :
    (TauCeti.LieTypeIndex.twistedA r q).centerOrder ^ 4 *
        expectedLieFieldGraphOrder (.twistedA r q) ^ 3 <
      (TauCeti.LieTypeIndex.twistedA r q).chevalleyOrder := by
  have hq2 := q.isPrimePow_card.two_le
  have h2f := two_mul_exponent_le_card q
  have hz : (TauCeti.LieTypeIndex.twistedA r q).centerOrder ≤ r + 1 :=
    Nat.gcd_le_left _ (Nat.succ_pos r)
  have hg : expectedLieFieldGraphOrder (.twistedA r q) = 2 * q.exponent := rfl
  rw [hg]
  have hlhs : (TauCeti.LieTypeIndex.twistedA r q).centerOrder ^ 4 * (2 * q.exponent) ^ 3 ≤
      (r + 1) ^ 4 * q.card ^ 3 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hz 4) (Nat.pow_le_pow_left h2f 3)
  by_cases hr2 : r = 2
  · subst hr2
    have hq3 : 3 ≤ q.card := hrange.2 rfl
    have hIcc : Finset.Icc 2 (2 + 1) = {2, 3} := by decide
    have hU : (TauCeti.LieTypeIndex.twistedA 2 q).chevalleyOrder =
        q.card ^ 3 * ((q.card ^ 2 - 1) * (q.card ^ 3 + 1)) := by
      simp only [TauCeti.LieTypeIndex.chevalleyOrder_twistedA, hIcc,
        Finset.prod_pair (by decide : (2 : ℕ) ≠ 3),
        show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte]
    rw [hU]
    have h8 : 8 ≤ q.card ^ 2 - 1 := by
      have : 9 ≤ q.card ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hq3 2)
      omega
    have h28 : 28 ≤ q.card ^ 3 + 1 := by
      have : 27 ≤ q.card ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left hq3 3)
      omega
    have h224 : 224 ≤ (q.card ^ 2 - 1) * (q.card ^ 3 + 1) := by nlinarith
    have h81 : (2 + 1) ^ 4 * q.card ^ 3 = 81 * q.card ^ 3 := by ring
    have hq3pos : 0 < q.card ^ 3 := by positivity
    nlinarith
  · by_cases hr3 : r = 3
    · subst hr3
      have hIcc : Finset.Icc 2 (3 + 1) = {2, 3, 4} := by decide
      have hU : (TauCeti.LieTypeIndex.twistedA 3 q).chevalleyOrder =
          q.card ^ 6 * ((q.card ^ 2 - 1) * ((q.card ^ 3 + 1) * (q.card ^ 4 - 1))) := by
        simp only [TauCeti.LieTypeIndex.chevalleyOrder_twistedA, hIcc,
          Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
          Finset.prod_pair (by decide : (3 : ℕ) ≠ 4),
          show Even 2 by decide, show ¬ Even 3 by decide, show Even 4 by decide, ↓reduceIte]
      rw [hU]
      have h3 : 3 ≤ q.card ^ 2 - 1 := by
        have : 4 ≤ q.card ^ 2 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hq2 2)
        omega
      have h9 : 9 ≤ q.card ^ 3 + 1 := by
        have : 8 ≤ q.card ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hq2 3)
        omega
      have h15 : 15 ≤ q.card ^ 4 - 1 := by
        have : 16 ≤ q.card ^ 4 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hq2 4)
        omega
      have hfac : 405 ≤ (q.card ^ 2 - 1) * ((q.card ^ 3 + 1) * (q.card ^ 4 - 1)) := by
        have h1 : 9 * 15 ≤ (q.card ^ 3 + 1) * (q.card ^ 4 - 1) := Nat.mul_le_mul h9 h15
        exact le_trans (by decide : 405 ≤ 3 * (9 * 15)) (Nat.mul_le_mul h3 h1)
      have hq6 : q.card ^ 3 ≤ q.card ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
      have h256 : (3 + 1) ^ 4 * q.card ^ 3 = 256 * q.card ^ 3 := by ring
      have hq3pos : 0 < q.card ^ 3 := by positivity
      nlinarith
    · have hr4 : 4 ≤ r := by omega
      have hprod : 21 ≤ ∏ i ∈ Finset.Icc 2 (r + 1),
          (if Even i then q.card ^ i - 1 else q.card ^ i + 1) := by
        refine prod_Icc_ge_twentyOne hr4 ?_ ?_ fun i hi ↦ ?_
        · simp only [show Even 2 by decide, ↓reduceIte]
          have : 4 ≤ q.card ^ 2 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hq2 2)
          omega
        · simp only [show ¬ Even 3 by decide, ↓reduceIte]
          have : 8 ≤ q.card ^ 3 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hq2 3)
          omega
        · split_ifs
          · exact pow_sub_one_pos hq2 (by have := (Finset.mem_Icc.mp hi).1; omega)
          · omega
      have htri : 3 + (2 * r - 1) ≤ r * (r + 1) / 2 := by
        have := two_mul_sub_one_le_tri_sub_three hr4; omega
      have hpow : q.card ^ 3 * 2 ^ (2 * r - 1) ≤ q.card ^ (r * (r + 1) / 2) := by
        calc q.card ^ 3 * 2 ^ (2 * r - 1)
            ≤ q.card ^ 3 * q.card ^ (2 * r - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 _)
          _ = q.card ^ (3 + (2 * r - 1)) := (pow_add _ _ _).symm
          _ ≤ q.card ^ (r * (r + 1) / 2) := Nat.pow_le_pow_right (by omega) htri
      have hbound : (r + 1) ^ 4 < 21 * 2 ^ (2 * r - 1) :=
        succ_pow_four_lt_twentyOne_mul_two_pow hr4
      have hq3pos : 0 < q.card ^ 3 := by positivity
      calc (TauCeti.LieTypeIndex.twistedA r q).centerOrder ^ 4 * (2 * q.exponent) ^ 3
          ≤ (r + 1) ^ 4 * q.card ^ 3 := hlhs
        _ < 21 * 2 ^ (2 * r - 1) * q.card ^ 3 := Nat.mul_lt_mul_of_pos_right hbound hq3pos
        _ = q.card ^ 3 * 2 ^ (2 * r - 1) * 21 := by ring
        _ ≤ q.card ^ (r * (r + 1) / 2) *
              ∏ i ∈ Finset.Icc 2 (r + 1),
                (if Even i then q.card ^ i - 1 else q.card ^ i + 1) := Nat.mul_le_mul hpow hprod

private lemma lie_BC_cubic_bound (r : ℕ) (q : TauCeti.PrimePower) (hr2 : 2 ≤ r) {g : ℕ}
    (hg : g ≤ q.card) :
    Nat.gcd 2 (q.card - 1) ^ 4 * g ^ 3 <
      q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) := by
  have hq2 := q.isPrimePow_card.two_le
  have hz : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
  have hz4 : Nat.gcd 2 (q.card - 1) ^ 4 ≤ 16 := (Nat.pow_le_pow_left hz 4).trans (by decide)
  have hlhs : Nat.gcd 2 (q.card - 1) ^ 4 * g ^ 3 ≤ 16 * q.card ^ 3 :=
    Nat.mul_le_mul hz4 (Nat.pow_le_pow_left hg 3)
  have hr2sq : 4 ≤ r ^ 2 := by nlinarith
  have hq4 : q.card ^ 4 ≤ q.card ^ (r ^ 2) := Nat.pow_le_pow_right (by omega) hr2sq
  have hprod : 45 ≤ ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) :=
    prod_Icc_two_pow_ge_fortyFive hq2 hr2
  have hq3pos : 0 < q.card ^ 3 := by positivity
  have hq4ge : 2 * q.card ^ 3 ≤ q.card ^ 4 := by
    calc 2 * q.card ^ 3 ≤ q.card * q.card ^ 3 := Nat.mul_le_mul_right _ hq2
      _ = q.card ^ 4 := by ring
  have hU : 45 * (2 * q.card ^ 3) ≤
      q.card ^ (r ^ 2) * ∏ i ∈ Finset.Icc 1 r, (q.card ^ (2 * i) - 1) :=
    (Nat.mul_le_mul (hq4ge.trans hq4) hprod).trans_eq' (by ring)
  linarith

private lemma lie_D_cubic_bound (r : ℕ) (q : TauCeti.PrimePower) (hr4 : 4 ≤ r) {z g m : ℕ}
    (hz : z ≤ 4) (hg : g ≤ 3 * q.card) (hm : 15 ≤ m) :
    z ^ 4 * g ^ 3 <
      q.card ^ (r * (r - 1)) * m * ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) := by
  have hq2 := q.isPrimePow_card.two_le
  have hz4 : z ^ 4 ≤ 256 := (Nat.pow_le_pow_left hz 4).trans (by decide)
  have hg3 : g ^ 3 ≤ 27 * q.card ^ 3 := by
    calc g ^ 3 ≤ (3 * q.card) ^ 3 := Nat.pow_le_pow_left hg 3
      _ = 27 * q.card ^ 3 := by ring
  have hlhs : z ^ 4 * g ^ 3 ≤ 6912 * q.card ^ 3 := by
    calc z ^ 4 * g ^ 3 ≤ 256 * (27 * q.card ^ 3) := Nat.mul_le_mul hz4 hg3
      _ = 6912 * q.card ^ 3 := by ring
  have hrr : 12 ≤ r * (r - 1) :=
    le_trans (by decide : 12 ≤ 4 * 3) (Nat.mul_le_mul hr4 (by omega))
  have hq12 : q.card ^ 12 ≤ q.card ^ (r * (r - 1)) := Nat.pow_le_pow_right (by omega) hrr
  have hq12ge : 512 * q.card ^ 3 ≤ q.card ^ 12 := by
    have h29 : 512 ≤ q.card ^ 9 :=
      le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_left hq2 9)
    calc 512 * q.card ^ 3 ≤ q.card ^ 9 * q.card ^ 3 := Nat.mul_le_mul_right _ h29
      _ = q.card ^ 12 := by ring
  have hprod : 45 ≤ ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) :=
    prod_Icc_two_pow_ge_fortyFive hq2 (by omega)
  have hq3pos : 0 < q.card ^ 3 := by positivity
  have hU : 512 * q.card ^ 3 * 15 * 45 ≤
      q.card ^ (r * (r - 1)) * m * ∏ i ∈ Finset.Icc 1 (r - 1), (q.card ^ (2 * i) - 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (hq12ge.trans hq12) hm) hprod
  linarith

private lemma lie_unipotent_cubic_bound {q : TauCeti.PrimePower} {z g e tail : ℕ}
    (hz4 : z ^ 4 * g ^ 3 < 2 ^ (e - 3) * q.card ^ 3) (he : 3 ≤ e) (htail : 0 < tail) :
    z ^ 4 * g ^ 3 < q.card ^ e * tail := by
  have hq2 := q.isPrimePow_card.two_le
  have hpow : 2 ^ (e - 3) * q.card ^ 3 ≤ q.card ^ e := by
    calc 2 ^ (e - 3) * q.card ^ 3
        ≤ q.card ^ (e - 3) * q.card ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq2 _)
      _ = q.card ^ ((e - 3) + 3) := (pow_add _ _ _).symm
      _ = q.card ^ e := by congr 1; omega
  exact hz4.trans_le (hpow.trans (Nat.le_mul_of_pos_right _ htail))

private lemma lie_valid_cubic_bound (d : TauCeti.ValidLieTypeIndex) :
    (expectedOutAutOrder (.lie d)) ^ 3 < d.expectedOrder := by
  have hmul_ord := d.centerOrder_mul_expectedOrder
  obtain ⟨d, hvalid⟩ := d
  have hgoal : d.centerOrder ^ 4 * expectedLieFieldGraphOrder d ^ 3 <
      d.chevalleyOrder →
      (expectedOutAutOrder (.lie ⟨d, hvalid⟩)) ^ 3 <
        TauCeti.ValidLieTypeIndex.expectedOrder ⟨d, hvalid⟩ := by
    intro hlt
    have h1 : TauCeti.ValidLieTypeIndex.centerOrder ⟨d, hvalid⟩ *
          (expectedOutAutOrder (.lie ⟨d, hvalid⟩)) ^ 3 <
        TauCeti.ValidLieTypeIndex.centerOrder ⟨d, hvalid⟩ *
          TauCeti.ValidLieTypeIndex.expectedOrder ⟨d, hvalid⟩ := by
      rw [hmul_ord]
      simpa only [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder,
        expectedLieOutDiagOrder, TauCeti.ValidLieTypeIndex.centerOrder_mk,
        TauCeti.ValidLieTypeIndex.chevalleyOrder_mk, mul_pow, ← mul_assoc, ← pow_succ'] using hlt
    exact Nat.lt_of_mul_lt_mul_left h1
  apply hgoal
  obtain ⟨hrange, hndup⟩ := (TauCeti.LieTypeIndex.valid_iff d).mp hvalid
  rw [TauCeti.LieTypeIndex.inStandardRange_iff] at hrange
  rw [TauCeti.LieTypeIndex.isDuplicateRepresentative_iff] at hndup
  cases d with
  | A r q => exact lie_A_cubic_bound r q hrange hndup
  | twistedA r q => exact lie_twistedA_cubic_bound r q hrange
  | B r q =>
    have h2f := two_mul_exponent_le_card q
    exact lie_BC_cubic_bound r q hrange.1
      (by simp only [expectedLieFieldGraphOrder]; split_ifs <;> omega)
  | C r q =>
    have h2f := two_mul_exponent_le_card q
    exact lie_BC_cubic_bound r q (by omega) (by simp only [expectedLieFieldGraphOrder]; omega)
  | D r q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hqr : 16 ≤ q.card ^ r :=
      le_trans (by decide : 16 ≤ 2 ^ 4)
        (le_trans (Nat.pow_le_pow_right (by decide) hrange) (Nat.pow_le_pow_left hq2 r))
    exact lie_D_cubic_bound r q hrange (Nat.gcd_le_left _ (by decide))
      (by simp only [expectedLieFieldGraphOrder]; split_ifs <;> omega) (by omega)
  | twistedD r q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hqr : 16 ≤ q.card ^ r :=
      le_trans (by decide : 16 ≤ 2 ^ 4)
        (le_trans (Nat.pow_le_pow_right (by decide) hrange) (Nat.pow_le_pow_left hq2 r))
    exact lie_D_cubic_bound r q hrange (Nat.gcd_le_left _ (by decide))
      (by simp only [expectedLieFieldGraphOrder]; omega) (by omega)
  | E6 q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hz4 : Nat.gcd 3 (q.card - 1) ^ 4 ≤ 81 :=
      (Nat.pow_le_pow_left (Nat.gcd_le_left _ (by decide)) 4).trans (by decide)
    have hq3pos : 0 < q.card ^ 3 := by positivity
    refine lie_unipotent_cubic_bound (e := 36) ?_ (by decide) ?_
    · have hlhs := Nat.mul_le_mul hz4 (Nat.pow_le_pow_left h2f 3)
      have h33 : 81 < 2 ^ (36 - 3) := by decide
      exact hlhs.trans_lt (Nat.mul_lt_mul_of_pos_right h33 hq3pos)
    · have h1 := pow_sub_one_pos hq2 (k := 2) (by decide)
      have h2 := pow_sub_one_pos hq2 (k := 5) (by decide)
      have h3 := pow_sub_one_pos hq2 (k := 6) (by decide)
      have h4 := pow_sub_one_pos hq2 (k := 8) (by decide)
      have h5 := pow_sub_one_pos hq2 (k := 9) (by decide)
      have h6 := pow_sub_one_pos hq2 (k := 12) (by decide)
      positivity
  | twistedE6 q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hz4 : Nat.gcd 3 (q.card + 1) ^ 4 ≤ 81 :=
      (Nat.pow_le_pow_left (Nat.gcd_le_left _ (by decide)) 4).trans (by decide)
    have hq3pos : 0 < q.card ^ 3 := by positivity
    refine lie_unipotent_cubic_bound (e := 36) ?_ (by decide) ?_
    · have hlhs := Nat.mul_le_mul hz4 (Nat.pow_le_pow_left h2f 3)
      have h33 : 81 < 2 ^ (36 - 3) := by decide
      exact hlhs.trans_lt (Nat.mul_lt_mul_of_pos_right h33 hq3pos)
    · have h1 := pow_sub_one_pos hq2 (k := 2) (by decide)
      have h3 := pow_sub_one_pos hq2 (k := 6) (by decide)
      have h4 := pow_sub_one_pos hq2 (k := 8) (by decide)
      have h6 := pow_sub_one_pos hq2 (k := 12) (by decide)
      positivity
  | E7 q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hz4 : Nat.gcd 2 (q.card - 1) ^ 4 ≤ 16 :=
      (Nat.pow_le_pow_left (Nat.gcd_le_left _ (by decide)) 4).trans (by decide)
    have hq3pos : 0 < q.card ^ 3 := by positivity
    refine lie_unipotent_cubic_bound (e := 63) ?_ (by decide) ?_
    · have hlhs := Nat.mul_le_mul hz4 (Nat.pow_le_pow_left (by omega : q.exponent ≤ q.card) 3)
      have h60 : 16 < 2 ^ (63 - 3) := by norm_num
      exact hlhs.trans_lt (Nat.mul_lt_mul_of_pos_right h60 hq3pos)
    · have h1 := pow_sub_one_pos hq2 (k := 2) (by decide)
      have h2 := pow_sub_one_pos hq2 (k := 6) (by decide)
      have h3 := pow_sub_one_pos hq2 (k := 8) (by decide)
      have h4 := pow_sub_one_pos hq2 (k := 10) (by decide)
      have h5 := pow_sub_one_pos hq2 (k := 12) (by decide)
      have h6 := pow_sub_one_pos hq2 (k := 14) (by decide)
      have h7 := pow_sub_one_pos hq2 (k := 18) (by decide)
      positivity
  | E8 q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hq3pos : 0 < q.card ^ 3 := by positivity
    refine lie_unipotent_cubic_bound (e := 120) ?_ (by decide) ?_
    · have hlhs : 1 ^ 4 * q.exponent ^ 3 ≤ 1 * q.card ^ 3 := by
        simpa using Nat.pow_le_pow_left (by omega : q.exponent ≤ q.card) 3
      have h117 : 1 < 2 ^ (120 - 3) := by norm_num
      exact hlhs.trans_lt (Nat.mul_lt_mul_of_pos_right h117 hq3pos)
    · have h1 := pow_sub_one_pos hq2 (k := 2) (by decide)
      have h2 := pow_sub_one_pos hq2 (k := 8) (by decide)
      have h3 := pow_sub_one_pos hq2 (k := 12) (by decide)
      have h4 := pow_sub_one_pos hq2 (k := 14) (by decide)
      have h5 := pow_sub_one_pos hq2 (k := 18) (by decide)
      have h6 := pow_sub_one_pos hq2 (k := 20) (by decide)
      have h7 := pow_sub_one_pos hq2 (k := 24) (by decide)
      have h8 := pow_sub_one_pos hq2 (k := 30) (by decide)
      positivity
  | F4 q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hg : expectedLieFieldGraphOrder (.F4 q) ≤ q.card := by
      simp only [expectedLieFieldGraphOrder]; split_ifs <;> omega
    have hq3pos : 0 < q.card ^ 3 := by positivity
    simp only [TauCeti.LieTypeIndex.centerOrder_F4, TauCeti.LieTypeIndex.chevalleyOrder_F4,
      mul_assoc]
    refine lie_unipotent_cubic_bound (e := 24) ?_ (by decide) ?_
    · have hlhs : 1 ^ 4 * expectedLieFieldGraphOrder (.F4 q) ^ 3 ≤ 1 * q.card ^ 3 := by
        simpa using Nat.pow_le_pow_left hg 3
      have h21 : 1 < 2 ^ (24 - 3) := by decide
      exact hlhs.trans_lt (Nat.mul_lt_mul_of_pos_right h21 hq3pos)
    · have h1 := pow_sub_one_pos hq2 (k := 2) (by decide)
      have h2 := pow_sub_one_pos hq2 (k := 6) (by decide)
      have h3 := pow_sub_one_pos hq2 (k := 8) (by decide)
      have h4 := pow_sub_one_pos hq2 (k := 12) (by decide)
      positivity
  | G2 q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hg : expectedLieFieldGraphOrder (.G2 q) ≤ q.card := by
      simp only [expectedLieFieldGraphOrder]; split_ifs <;> omega
    have hq3pos : 0 < q.card ^ 3 := by positivity
    simp only [TauCeti.LieTypeIndex.centerOrder_G2, TauCeti.LieTypeIndex.chevalleyOrder_G2,
      mul_assoc]
    refine lie_unipotent_cubic_bound (e := 6) ?_ (by decide) ?_
    · have hlhs : 1 ^ 4 * expectedLieFieldGraphOrder (.G2 q) ^ 3 ≤ 1 * q.card ^ 3 := by
        simpa using Nat.pow_le_pow_left hg 3
      have h3 : 1 < 2 ^ (6 - 3) := by decide
      exact hlhs.trans_lt (Nat.mul_lt_mul_of_pos_right h3 hq3pos)
    · have h1 := pow_sub_one_pos hq2 (k := 2) (by decide)
      have h2 := pow_sub_one_pos hq2 (k := 6) (by decide)
      positivity
  | trialityD4 q =>
    have hq2 := q.isPrimePow_card.two_le
    have h2f := two_mul_exponent_le_card q
    have hg : expectedLieFieldGraphOrder (.trialityD4 q) ≤ 2 * q.card := by
      simp only [expectedLieFieldGraphOrder]; omega
    have hq3pos : 0 < q.card ^ 3 := by positivity
    simp only [TauCeti.LieTypeIndex.centerOrder_trialityD4,
      TauCeti.LieTypeIndex.chevalleyOrder_trialityD4, mul_assoc]
    refine lie_unipotent_cubic_bound (e := 12) ?_ (by decide) ?_
    · have hlhs : 1 ^ 4 * expectedLieFieldGraphOrder (.trialityD4 q) ^ 3 ≤ 8 * q.card ^ 3 := by
        calc 1 ^ 4 * expectedLieFieldGraphOrder (.trialityD4 q) ^ 3
            ≤ (2 * q.card) ^ 3 := by simpa using Nat.pow_le_pow_left hg 3
          _ = 8 * q.card ^ 3 := by ring
      have h9 : 8 < 2 ^ (12 - 3) := by decide
      exact hlhs.trans_lt (Nat.mul_lt_mul_of_pos_right h9 hq3pos)
    · have h1 := pow_sub_one_pos hq2 (k := 2) (by decide)
      have h2 := pow_sub_one_pos hq2 (k := 6) (by decide)
      positivity
  | suzuki m =>
    have hm : 1 ≤ m := hrange
    set q2 : ℕ := 2 ^ (2 * m + 1)
    have hq8 : 8 ≤ q2 :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2g : 2 * (2 * m + 1) ≤ q2 := two_mul_le_two_pow (by omega)
    have hg3 : (2 * m + 1) ^ 3 ≤ q2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hfac : q2 < (q2 ^ 2 + 1) * (q2 - 1) := by
      have h1 : 7 ≤ q2 - 1 := by omega
      nlinarith
    simp only [TauCeti.LieTypeIndex.centerOrder_suzuki, expectedLieFieldGraphOrder,
      TauCeti.LieTypeIndex.chevalleyOrder_suzuki, one_pow, one_mul]
    change (2 * m + 1) ^ 3 < q2 ^ 2 * (q2 ^ 2 + 1) * (q2 - 1)
    have hq2pos : 0 < q2 ^ 2 := by positivity
    calc (2 * m + 1) ^ 3 ≤ q2 ^ 3 := hg3
      _ = q2 ^ 2 * q2 := by ring
      _ < q2 ^ 2 * ((q2 ^ 2 + 1) * (q2 - 1)) := Nat.mul_lt_mul_of_pos_left hfac hq2pos
      _ = q2 ^ 2 * (q2 ^ 2 + 1) * (q2 - 1) := by ring
  | reeG2 m =>
    have hm : 1 ≤ m := hrange
    set q3 : ℕ := 3 ^ (2 * m + 1)
    have hq27 : 27 ≤ q3 :=
      le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2g : 2 * (2 * m + 1) ≤ q3 :=
      (two_mul_le_two_pow (by omega)).trans (Nat.pow_le_pow_left (by decide) _)
    have hg3 : (2 * m + 1) ^ 3 ≤ q3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hfac : 1 < (q3 ^ 3 + 1) * (q3 - 1) := by
      have h1 : 26 ≤ q3 - 1 := by omega
      exact lt_of_lt_of_le (by decide : 1 < 1 * 26) (Nat.mul_le_mul (by omega) h1)
    simp only [TauCeti.LieTypeIndex.centerOrder_reeG2, expectedLieFieldGraphOrder,
      TauCeti.LieTypeIndex.chevalleyOrder_reeG2, one_pow, one_mul]
    change (2 * m + 1) ^ 3 < q3 ^ 3 * (q3 ^ 3 + 1) * (q3 - 1)
    have hq3pos : 0 < q3 ^ 3 := by positivity
    calc (2 * m + 1) ^ 3 ≤ q3 ^ 3 := hg3
      _ = q3 ^ 3 * 1 := (mul_one _).symm
      _ < q3 ^ 3 * ((q3 ^ 3 + 1) * (q3 - 1)) := Nat.mul_lt_mul_of_pos_left hfac hq3pos
      _ = q3 ^ 3 * (q3 ^ 3 + 1) * (q3 - 1) := by ring
  | reeF4 m =>
    have hm : 1 ≤ m := hrange
    set q2 : ℕ := 2 ^ (2 * m + 1)
    have hq8 : 8 ≤ q2 :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2g : 2 * (2 * m + 1) ≤ q2 := two_mul_le_two_pow (by omega)
    have hg3 : (2 * m + 1) ^ 3 ≤ q2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hq12 : q2 ^ 3 < q2 ^ 12 := Nat.pow_lt_pow_right (by omega) (by decide)
    have h2 : 0 < q2 ^ 4 - 1 := pow_sub_one_pos (by omega) (k := 4) (by decide)
    have h4 : 0 < q2 - 1 := by omega
    simp only [TauCeti.LieTypeIndex.centerOrder_reeF4, expectedLieFieldGraphOrder,
      TauCeti.LieTypeIndex.chevalleyOrder_reeF4, one_pow, one_mul]
    change (2 * m + 1) ^ 3 < q2 ^ 12 * (q2 ^ 6 + 1) * (q2 ^ 4 - 1) * (q2 ^ 3 + 1) * (q2 - 1)
    have hU : q2 ^ 12 ≤ q2 ^ 12 * (q2 ^ 6 + 1) * (q2 ^ 4 - 1) * (q2 ^ 3 + 1) * (q2 - 1) := by
      rw [mul_assoc, mul_assoc, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  | tits =>
    simp only [TauCeti.LieTypeIndex.centerOrder_tits, expectedLieFieldGraphOrder,
      TauCeti.LieTypeIndex.chevalleyOrder_tits]
    norm_num

/-- Unconditionally under standard Lean axioms, every non-cyclic classification index $i$ on
`TauCeti.CFSGIndex` satisfies the cubic outer-automorphism inequality
`expectedOutAutOrder i ^ 3 < i.expectedOrder`. -/
theorem expectedOutAutOrder_cubed_lt_expectedOrder_of_not_isCyclicFamily
    (i : TauCeti.CFSGIndex) (hi : ¬ i.IsCyclicFamily) :
    expectedOutAutOrder i ^ 3 < i.expectedOrder := by
  cases i with
  | cyclic p hp => exact False.elim (hi trivial)
  | alternating n hn =>
    simp only [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder, one_mul,
      TauCeti.CFSGIndex.expectedOrder_alternating]
    by_cases hn6 : n = 6
    · subst hn6
      decide
    · simp only [hn6, ↓reduceIte]
      have h120 : 120 ≤ n.factorial :=
        (by decide : 120 ≤ Nat.factorial 5).trans (Nat.factorial_le hn)
      omega
  | lie d => exact lie_valid_cubic_bound d
  | sporadic s =>
    simp only [expectedOutAutOrder, expectedOutDiagOrder, expectedFieldGraphOrder, one_mul,
      TauCeti.CFSGIndex.expectedOrder_sporadic]
    have hle : expectedSporadicOutAutOrder s ^ 3 ≤ 8 :=
      (Nat.pow_le_pow_left (expectedSporadicOutAutOrder_le_two s) 3).trans (by decide)
    have h7920 := s.seven_thousand_nine_hundred_twenty_le_expectedOrder
    omega

end ArithmeticCubicBound

/-! ### 3. Steinberg–Gorenstein–Lyons–Solomon Outer Automorphism Structure Megatheorem -/

section OuterAutomorphismStructurePillar

/-- **Steinberg–Gorenstein–Lyons–Solomon Outer Automorphism Structure Theorem**: for every finite
simple group classification index `i : TauCeti.CFSGIndex`, there exists a normal abelian subgroup
$D \trianglelefteq \mathrm{Out}(G_i)$ (equal to $\mathrm{Out}(C_p)$ in the cyclic case, trivial in
the alternating and sporadic cases, and the diagonal outer automorphism subgroup
$\mathrm{Outdiag}(G_i)$ in the Lie-type case) such that the quotient $\mathrm{Out}(G_i) / D$ is
metabelian ($(\mathrm{Out}(G_i)/D)^{(2)} = \bot$), $|D| = \mathrm{expectedOutDiagOrder}(i)$, and
$|\mathrm{Out}(G_i)/D| = \mathrm{expectedFieldGraphOrder}(i)$.

References:
- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups,
  Number 3*, Math. Surveys Monogr. **40**, Number 3, AMS, Providence, RI, 1998, Theorem 2.5.12
  (pp. 58–59), Proposition 5.2.1, and Section 5.3 (Table 5.3), `doi:10.1090/surv/040.3`.
- R. Steinberg, *Automorphisms of Finite Linear Groups*, *Canad. J. Math.* **12** (1960),
  606–615, `doi:10.4153/cjm-1960-054-6`.
- R. Steinberg, *Lectures on Chevalley Groups*, Yale University Lecture Notes (1967–1968),
  reprinted in Univ. Lecture Ser. **66**, AMS, Providence, RI, 2016, Section 10 (Theorem 30) and
  Section 11, `doi:10.1090/ulect/066`.
- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson, *ATLAS of Finite
  Groups*, Oxford University Press, Oxford, 1985, ISBN `0-19-853199-0`.
- R. A. Wilson, *The Finite Simple Groups*, GTM **251**, Springer-Verlag, London, 2009,
  Section 4.9.3 and Chapters 3–5, `doi:10.1007/978-1-84800-988-2`. -/
megatheorem exists_outDiag_normal_series_cfsgIndex (i : TauCeti.CFSGIndex) :
    ∃ (D : Subgroup (MulAut.OutAut i.Group)) (hD : D.Normal),
      have := hD
      IsMulCommutative D ∧
        Subgroup.derivedSeries (MulAut.OutAut i.Group ⧸ D) 2 = ⊥ ∧
        Nat.card D = expectedOutDiagOrder i ∧
        Nat.card (MulAut.OutAut i.Group ⧸ D) = expectedFieldGraphOrder i

private theorem derivedSeries_three_of_abelian_metabelian {G : Type*} [Group G]
    {D : Subgroup G} [D.Normal] [IsMulCommutative D]
    (hQ : Subgroup.derivedSeries (G ⧸ D) 2 = ⊥) :
    Subgroup.derivedSeries G 3 = ⊥ := by
  have hle : Subgroup.derivedSeries G 2 ≤ D := by
    rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective D) 2,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hQ
    exact hQ
  have hcomm : ⁅D, D⁆ = ⊥ := by
    have hbot : commutator ↥D = ⊥ := (commutator_eq_bot_iff ↥D).mpr inferInstance
    rw [← D.range_subtype, ← Subgroup.map_top, ← Subgroup.map_commutator, ← commutator_def, hbot,
      Subgroup.map_bot]
  exact le_antisymm
    ((Subgroup.derivedSeries_succ G 2 ▸ Subgroup.commutator_mono hle hle).trans hcomm.le) bot_le

/-- Every classification carrier `i.Group` on `TauCeti.CFSGIndex` satisfies
$\mathrm{Out}(G_i)^{(3)} = \bot$. -/
@[megatheorem_corollary]
theorem derivedSeries_outAut_three_cfsgIndex (i : TauCeti.CFSGIndex) :
    Subgroup.derivedSeries (MulAut.OutAut i.Group) 3 = ⊥ := by
  obtain ⟨D, hD, hcomm, hQ, _, _⟩ := exists_outDiag_normal_series_cfsgIndex i
  exact derivedSeries_three_of_abelian_metabelian hQ

/-- Every classification carrier `i.Group` on `TauCeti.CFSGIndex` has exact outer automorphism
order `Nat.card (MulAut.OutAut i.Group) = expectedOutAutOrder i`. -/
@[megatheorem_corollary]
theorem natCard_outAut_eq_expectedOutAutOrder (i : TauCeti.CFSGIndex) :
    Nat.card (MulAut.OutAut i.Group) = expectedOutAutOrder i := by
  obtain ⟨D, hD, _, _, hcardD, hcardQ⟩ := exists_outDiag_normal_series_cfsgIndex i
  have hlag := Subgroup.card_mul_index D
  rw [Subgroup.index_eq_card, hcardD, hcardQ] at hlag
  exact hlag.symm

/-- Whenever `expectedOutAutOrder i = 1`, the outer automorphism group `MulAut.OutAut i.Group` is
trivial (a `Subsingleton`). -/
@[megatheorem_corollary]
theorem subsingleton_outAut_of_expectedOutAutOrder_eq_one {i : TauCeti.CFSGIndex}
    (h1 : expectedOutAutOrder i = 1) :
    Subsingleton (MulAut.OutAut i.Group) := by
  have hcard : Nat.card (MulAut.OutAut i.Group) = 1 :=
    (natCard_outAut_eq_expectedOutAutOrder i).trans h1
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

end OuterAutomorphismStructurePillar

/-! ### 4. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndSharpness

private lemma mulAut_zmod_apply (p : ℕ) [NeZero p] (φ : MulAut (Multiplicative (ZMod p)))
    (x : ZMod p) :
    Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) =
      x * Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) := by
  have hx : Multiplicative.ofAdd x = (Multiplicative.ofAdd (1 : ZMod p)) ^ x.val := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

private def mulAutMultiplicativeZModEquivUnits (p : ℕ) [NeZero p] :
    MulAut (Multiplicative (ZMod p)) ≃ (ZMod p)ˣ where
  toFun φ :=
    { val := Multiplicative.toAdd (φ (Multiplicative.ofAdd 1))
      inv := Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd 1))
      val_inv := by
        have h1 := mulAut_zmod_apply p φ (Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd 1)))
        simp only [ofAdd_toAdd, MulEquiv.apply_symm_apply, toAdd_ofAdd] at h1
        rw [mul_comm]
        exact h1.symm
      inv_val := by
        have h1 := mulAut_zmod_apply p φ.symm (Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)))
        simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, toAdd_ofAdd] at h1
        rw [mul_comm]
        exact h1.symm }
  invFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : ZMod p) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc]
      map_mul' := fun x y ↦ by simp [mul_add] }
  left_inv φ := by
    ext x
    change Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) * Multiplicative.toAdd x =
      Multiplicative.toAdd (φ x)
    have h1 := mulAut_zmod_apply p φ (Multiplicative.toAdd x)
    rw [ofAdd_toAdd] at h1
    rw [mul_comm]
    exact h1.symm
  right_inv u := by
    ext
    simp

/-- Unconditionally under standard Lean axioms, the conclusion of
`exists_outDiag_normal_series_cfsgIndex` holds for every prime-order cyclic index
`TauCeti.CFSGIndex.cyclic p hp` with $D = \top$. -/
theorem exists_outDiag_normal_series_cfsgIndex_cyclic (p : ℕ) (hp : p.Prime) :
    ∃ (D : Subgroup (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group)) (hD : D.Normal),
      have := hD
      IsMulCommutative D ∧
        Subgroup.derivedSeries (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group ⧸ D) 2 = ⊥ ∧
        Nat.card D = expectedOutDiagOrder (.cyclic p hp) ∧
        Nat.card (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group ⧸ D) =
          expectedFieldGraphOrder (.cyclic p hp) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsub : Subsingleton (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group ⧸
      (⊤ : Subgroup (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group))) :=
    ⟨fun x y ↦ QuotientGroup.induction_on x fun _ ↦ QuotientGroup.induction_on y fun _ ↦
      QuotientGroup.eq.mpr trivial⟩
  refine ⟨⊤, inferInstance, ?_, ?_, ?_, ?_⟩
  · have hcomm : IsMulCommutative (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group) := by
      have h1 : Subgroup.derivedSeries (MulAut.OutAut (Multiplicative (ZMod p))) 1 = ⊥ :=
        Group.derivedSeries_outAut_one_of_isCyclic (Multiplicative (ZMod p))
      rw [Subgroup.derivedSeries_one] at h1
      exact (commutator_eq_bot_iff _).mp h1
    infer_instance
  · exact le_antisymm (fun x _ ↦ Subsingleton.elim x 1 ▸ Subgroup.one_mem _) bot_le
  · have hinner : MulAut.innerAut (Multiplicative (ZMod p)) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨g, rfl⟩
      ext x
      simp [MulAut.conj_apply]
    have eOut : MulAut.OutAut (Multiplicative (ZMod p)) ≃* MulAut (Multiplicative (ZMod p)) :=
      (QuotientGroup.quotientMulEquivOfEq hinner).trans QuotientGroup.quotientBot
    calc Nat.card (⊤ : Subgroup (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group))
        = Nat.card (MulAut.OutAut (Multiplicative (ZMod p))) :=
          Nat.card_congr Subgroup.topEquiv.toEquiv
      _ = Nat.card (MulAut (Multiplicative (ZMod p))) := Nat.card_congr eOut.toEquiv
      _ = Nat.card (ZMod p)ˣ := Nat.card_congr (mulAutMultiplicativeZModEquivUnits p)
      _ = Nat.totient p := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      _ = p - 1 := Nat.totient_prime hp
  · have : Unique (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group ⧸
        (⊤ : Subgroup (MulAut.OutAut (TauCeti.CFSGIndex.cyclic p hp).Group))) :=
      uniqueOfSubsingleton 1
    exact Nat.card_unique

/-- Unconditionally under standard Lean axioms, hypothesis-sharpness witness showing simplicity
cannot be dropped from `exists_outDiag_normal_series_cfsgIndex`: the finite non-simple elementary
abelian group $(\mathbb{Z}/2\mathbb{Z})^5$ admits no normal abelian subgroup
$D \trianglelefteq \mathrm{Out}((\mathbb{Z}/2\mathbb{Z})^5)$ with metabelian quotient. -/
theorem not_exists_abelian_metabelian_series_fin_five_pi_zmod_two :
    ¬ ∃ (D : Subgroup (MulAut.OutAut (Fin 5 → Multiplicative (ZMod 2)))) (hD : D.Normal),
        have := hD
        IsMulCommutative D ∧
          Subgroup.derivedSeries
            (MulAut.OutAut (Fin 5 → Multiplicative (ZMod 2)) ⧸ D) 2 = ⊥ := by
  rintro ⟨D, hD, hcomm, hQ⟩
  exact Group.derivedSeries_outAut_three_ne_bot_fin_five_pi_zmod_two
    (derivedSeries_three_of_abelian_metabelian hQ)

/-- Unconditionally under standard Lean axioms, hypothesis-sharpness witness showing the
non-cyclicity hypothesis `¬ i.IsCyclicFamily` cannot be dropped from
`expectedOutAutOrder_cubed_lt_expectedOrder_of_not_isCyclicFamily`: at the cyclic index $C_5$,
$o(C_5)^3 = 64 \not< 5 = N(C_5)$. -/
theorem not_expectedOutAutOrder_cubed_lt_expectedOrder_cyclic_five :
    ¬ (expectedOutAutOrder (.cyclic 5 Nat.prime_five) ^ 3 <
        (TauCeti.CFSGIndex.cyclic 5 Nat.prime_five).expectedOrder) := by
  decide

end BaseCasesAndSharpness

end PaperLib.GroupTheory.FiniteSimpleGroup
