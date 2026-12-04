/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.MinimalIndexBounds
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.LieSL2Bounds
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.MinimalIndexTools
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.SmallCasePSL34
import PaperLib.GroupTheory.FiniteSimpleGroup.OutAutBounds.SmallCases
import PaperLib.Meta.Megatheorem
import Mathlib.Tactic.NormNum.Prime

/-!
# Holt–Tracey Minimal-Index Bound Across the CFSG Index Family

This module proves Holt–Tracey's outer-automorphism vs. minimal proper subgroup index inequality
$3 |\mathrm{Out}(S)| \le 2 m(S)$ uniformly across all non-cyclic indices `i : TauCeti.CFSGIndex`:

```lean
theorem three_mul_expectedOutAutOrder_le_two_mul_minimalProperIndex (i : TauCeti.CFSGIndex)
    (hi : ¬ i.IsCyclicFamily) :
    3 * expectedOutAutOrder i ≤ 2 * Group.minimalProperIndex i.Group
```

The proof combines:
- Factorial bounds for alternating groups ($n \ge 5$) and the $26$ sporadic groups;
- Legendre's $p$-adic valuation lower bound $(p - 1) N f + 1 \le m(G)$ applied to the unipotent
  radical of order $q^N = p^{N f}$ across all $17$ Lie-type families (handling all exceptional,
  Ree, Suzuki, Tits, $B_r$, $C_r$, ${}^2 D_r$, $D_r$ ($r \ge 5$), and high-rank / odd-characteristic
  $A_r$, ${}^2 A_r$ cases directly);
- Elementary $\mathrm{SL}_2$-embedding bounds (`LieSL2Bounds`) for $A_1(q)$, $A_2(2^f)$,
  $A_4(2^f)$, ${}^2 A_2(2^f)$, ${}^2 A_4(2^f)$, and $D_4(3^f)$ ($f \ge 6$);
- Large prime divisors of cyclotomic factors for the remaining finite parameter values
  ($D_4(3^f)$ for $f \in \{2, 3, 4, 5\}$, $A_4(16)$, ${}^2 A_4(4)$, ${}^2 A_4(64)$,
  ${}^2 A_2(32)$, and $A_1(9)$);
- Burness–Guralnick remainder bounds (`FixedPointRatio.MinimalIndexBounds`), the $D_4(3)$
  index-$28$ exclusion $m(D_4(3)) \ne 28$ (`SmallCases`), and the $\mathrm{PSL}_3(4)$
  maximal-subgroup bound (`SmallCasePSL34`) for the four critical small groups
  $\mathrm{PSL}_3(16)$, $\mathrm{PSU}_3(8)$, $D_4(3)$, and $\mathrm{PSL}_3(4)$.

## Main results

- `three_mul_expectedOutAutOrder_le_two_mul_minimalProperIndex`

## References

- D. F. Holt and G. Tracey, *Minimal sized generating sets of permutation groups*, J. Algebra
  **703** (2026), 128–139, `doi:10.1016/j.jalgebra.2026.01.003`.
- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups,
  Number 3*, Math. Surveys Monogr. **40.3**, Amer. Math. Soc., Providence, RI, 1998,
  `doi:10.1090/surv/040.3`.
- R. A. Wilson, *The Finite Simple Groups*, Grad. Texts in Math. **251**, Springer-Verlag,
  London, 2009, `doi:10.1007/978-1-84800-988-2`.

## Tags

finite simple groups, outer automorphisms, minimal proper index, classification
-/

public section

namespace PaperLib.GroupTheory.FiniteSimpleGroup

section MinimalIndexHelpers

private lemma not_two_dvd_two_pow_sub_one {f : ℕ} (hf : 1 ≤ f) : ¬ 2 ∣ 2 ^ f - 1 := by
  have h2 : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
  have hpos : 1 ≤ 2 ^ f := Nat.one_le_pow f 2 (by decide)
  intro hd
  have : 2 ∣ 2 ^ f - (2 ^ f - 1) := Nat.dvd_sub h2 hd
  have heq : 2 ^ f - (2 ^ f - 1) = 1 := by omega
  rw [heq] at this
  exact absurd this (by decide)

private lemma not_two_dvd_two_pow_add_one {f : ℕ} (hf : 1 ≤ f) : ¬ 2 ∣ 2 ^ f + 1 := by
  have h2 : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
  intro hd
  have : 2 ∣ (2 ^ f + 1) - 2 ^ f := Nat.dvd_sub hd h2
  have heq : (2 ^ f + 1) - 2 ^ f = 1 := by omega
  rw [heq] at this
  exact absurd this (by decide)

private lemma coprime_prime_pow_sub_one {p q k : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hq : 0 < q)
    (hk : 1 ≤ k) : Nat.Coprime p (q ^ k - 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hqk : p ∣ q ^ k := hpq.trans (dvd_pow_self q (by omega))
  have hpos : 1 ≤ q ^ k := Nat.one_le_pow k q hq
  have h1 : p ∣ q ^ k - (q ^ k - 1) := Nat.dvd_sub hqk hd
  have heq : q ^ k - (q ^ k - 1) = 1 := by omega
  rw [heq] at h1
  exact hp.not_dvd_one h1

private lemma coprime_prime_pow_add_one {p q k : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hk : 1 ≤ k) :
    Nat.Coprime p (q ^ k + 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hqk : p ∣ q ^ k := hpq.trans (dvd_pow_self q (by omega))
  have h1 : p ∣ (q ^ k + 1) - q ^ k := Nat.dvd_sub hd hqk
  have heq : (q ^ k + 1) - q ^ k = 1 := by omega
  rw [heq] at h1
  exact hp.not_dvd_one h1

private lemma gcd_two_of_not_two_dvd {n : ℕ} (h : ¬ 2 ∣ n) : Nat.gcd 2 n = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 n) with h1 | h2
  · exact h1
  · exact absurd (h2 ▸ Nat.gcd_dvd_right 2 n) h

private lemma gcd_four_of_not_two_dvd {n : ℕ} (h : ¬ 2 ∣ n) : Nat.gcd 4 n = 1 := by
  have hd : Nat.gcd 4 n ∣ 4 := Nat.gcd_dvd_left 4 n
  have hle : Nat.gcd 4 n ≤ 4 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < Nat.gcd 4 n := Nat.gcd_pos_of_pos_left _ (by decide)
  have hnot2 : ¬ 2 ∣ Nat.gcd 4 n := fun h2 ↦ h (h2.trans (Nat.gcd_dvd_right 4 n))
  have hcases : Nat.gcd 4 n = 1 ∨ Nat.gcd 4 n = 2 ∨ Nat.gcd 4 n = 3 ∨ Nat.gcd 4 n = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · exact h1
  · exact absurd (by rw [h2]) hnot2
  · rw [h3] at hd; exact absurd hd (by decide)
  · exact absurd (by rw [h4]; decide) hnot2

private lemma gcd_six_of_not_two_dvd {n : ℕ} (h : ¬ 2 ∣ n) : Nat.gcd 6 n ≤ 3 := by
  have hd : Nat.gcd 6 n ∣ 6 := Nat.gcd_dvd_left 6 n
  have hle : Nat.gcd 6 n ≤ 6 := Nat.le_of_dvd (by decide) hd
  have hnot2 : ¬ 2 ∣ Nat.gcd 6 n := fun h2 ↦ h (h2.trans (Nat.gcd_dvd_right 6 n))
  by_contra hgt
  have hcases : Nat.gcd 6 n = 4 ∨ Nat.gcd 6 n = 5 ∨ Nat.gcd 6 n = 6 := by omega
  rcases hcases with h4 | h5 | h6
  · rw [h4] at hd; exact absurd hd (by decide)
  · rw [h5] at hd; exact absurd hd (by decide)
  · exact absurd (by rw [h6]; decide) hnot2

@[megatheorem_corollary]
private lemma legendre_of_chevalley_pow (d : TauCeti.ValidLieTypeIndex) {p e : ℕ} (hp : p.Prime)
    (hdvd : p ^ e ∣ d.chevalleyOrder) (hcop : Nat.Coprime p d.centerOrder) :
    (p - 1) * e + 1 ≤ Group.minimalProperIndex (TauCeti.CFSGIndex.lie d).Group := by
  let i : TauCeti.CFSGIndex := .lie d
  have : Finite i.Group := i.finite_group
  have : IsSimpleGroup i.Group := i.isSimpleGroup_group
  have hcop_pow : Nat.Coprime (p ^ e) d.centerOrder := hcop.pow_left e
  have hdvd_exp : p ^ e ∣ d.expectedOrder :=
    hcop_pow.dvd_of_dvd_mul_left (d.centerOrder_mul_expectedOrder.symm ▸ hdvd)
  have hdvd_card : p ^ e ∣ Nat.card i.Group := by
    rw [i.natCard_group_eq_expectedOrder, TauCeti.CFSGIndex.expectedOrder_lie]
    exact hdvd_exp
  exact legendre_le_minimalProperIndex_of_prime_pow_dvd hp hdvd_card

@[megatheorem_corollary]
private lemma prime_le_of_chevalley (d : TauCeti.ValidLieTypeIndex) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ d.chevalleyOrder) (hcop : Nat.Coprime ℓ d.centerOrder) :
    ℓ ≤ Group.minimalProperIndex (TauCeti.CFSGIndex.lie d).Group := by
  let i : TauCeti.CFSGIndex := .lie d
  have : Finite i.Group := i.finite_group
  have : IsSimpleGroup i.Group := i.isSimpleGroup_group
  have hdvd_exp : ℓ ∣ d.expectedOrder :=
    hcop.dvd_of_dvd_mul_left (d.centerOrder_mul_expectedOrder.symm ▸ hdvd)
  have hdvd_card : ℓ ∣ Nat.card i.Group := by
    rw [i.natCard_group_eq_expectedOrder, TauCeti.CFSGIndex.expectedOrder_lie]
    exact hdvd_exp
  exact le_minimalProperIndex_of_prime_dvd_card hℓ hdvd_card

@[megatheorem_corollary]
private lemma legendre_of_qcard_pow (d : TauCeti.ValidLieTypeIndex) (q : TauCeti.PrimePower)
    (N : ℕ) (hdvd : q.card ^ N ∣ d.chevalleyOrder) (hcop : Nat.Coprime q.p d.centerOrder) :
    (q.p - 1) * (N * q.exponent) + 1 ≤
      Group.minimalProperIndex (TauCeti.CFSGIndex.lie d).Group := by
  have hpow : q.p ^ (N * q.exponent) = q.card ^ N := by
    rw [TauCeti.PrimePower.card_def, ← pow_mul, mul_comm]
  exact legendre_of_chevalley_pow d q.prime_p (hpow ▸ hdvd) hcop

private lemma three_mul_le_two_mul_two_pow {f : ℕ} (hf : 2 ≤ f) : 3 * f ≤ 2 * 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma six_mul_le_three_pow_add_one {f : ℕ} (hf : 3 ≤ f) : 6 * f ≤ 3 ^ f + 1 := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma six_mul_le_five_pow_add_one {f : ℕ} (hf : 1 ≤ f) : 6 * f ≤ 5 ^ f + 1 := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma nine_mul_le_two_pow {f : ℕ} (hf : 6 ≤ f) : 9 * f ≤ 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma fifteen_mul_le_two_pow {f : ℕ} (hf : 7 ≤ f) : 15 * f ≤ 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma seventy_two_mul_le_three_pow_add_one {f : ℕ} (hf : 6 ≤ f) :
    72 * f ≤ 3 ^ f + 1 := by
  induction f, hf using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma prime_dvd_qcard (q : TauCeti.PrimePower) : q.p ∣ q.card := by
  rw [TauCeti.PrimePower.card_def]
  exact dvd_pow_self q.p q.exponent_pos.ne'

private lemma not_mersenne_nineteen : ¬ ∃ f, 3 ≤ f ∧ 19 = 2 ^ f - 1 := by
  rintro ⟨f, _, hf⟩
  have hlt : f < 5 := by
    by_contra hge
    have : 2 ^ 5 ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases f <;> simp at hf

@[megatheorem_corollary]
private lemma burnessGuralnick_mod_le_lie (d : TauCeti.ValidLieTypeIndex) {N : ℕ}
    (hcard : Nat.card d.Group = N) (hout : 4 < expectedOutAutOrder (.lie d))
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ N)
    (hne : Group.minimalProperIndex d.Group ≠ p + 2 ∨ ¬ ∃ f, 3 ≤ f ∧ p = 2 ^ f - 1) :
    p * (Group.minimalProperIndex d.Group % p) ≤ Group.minimalProperIndex d.Group := by
  let i : TauCeti.CFSGIndex := .lie d
  have : Finite i.Group := i.finite_group
  have : Group.IsNonabelianSimple i.Group :=
    i.isNonabelianSimple_iff_not_isCyclicFamily.mpr (by simp [i])
  have hout' : 4 < Nat.card (MulAut.OutAut i.Group) := by
    rw [natCard_outAut_eq_expectedOutAutOrder i]; exact hout
  exact burnessGuralnick_mod_le_of_minimalProperIndex_of_four_lt_outAut hout' hp hp5
    (hcard ▸ hdvd) hne

@[megatheorem_corollary]
private lemma minimalProperIndex_psl3_16_ge (q : TauCeti.PrimePower) (hp : q.p = 2)
    (hf : q.exponent = 4) (hv : (TauCeti.LieTypeIndex.A 2 q).Valid) :
    36 ≤ Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.A 2 q, hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨TauCeti.LieTypeIndex.A 2 q, hv⟩
  have : Finite d.Group := (TauCeti.CFSGIndex.lie d).finite_group
  have : IsSimpleGroup d.Group := (TauCeti.CFSGIndex.lie d).isSimpleGroup_group
  have hq : q.card = 16 := by rw [TauCeti.PrimePower.card_def, hp, hf]; decide
  have hcard : Nat.card d.Group = 1425715200 := by
    rw [show d.Group = (TauCeti.CFSGIndex.lie d).Group from rfl,
      (TauCeti.CFSGIndex.lie d).natCard_group_eq_expectedOrder]
    simp only [d, TauCeti.CFSGIndex.expectedOrder_lie,
      TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_A,
      TauCeti.LieTypeIndex.centerOrder_A, hq, Finset.prod_Icc_succ_top (by decide : 2 ≤ 3),
      Finset.Icc_self, Finset.prod_singleton]
    norm_num
  have hout : 4 < expectedOutAutOrder (.lie d) := by
    simp only [d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
      expectedLieFieldGraphOrder_def, TauCeti.LieTypeIndex.centerOrder_A, hq, hf]
    decide
  set m := Group.minimalProperIndex d.Group
  have hm17 : 17 ≤ m :=
    le_minimalProperIndex_of_prime_dvd_card (by norm_num) (by rw [hcard]; norm_num)
  by_contra hlt
  have hle35 : m ≤ 35 := by omega
  have h7 := burnessGuralnick_mod_le_lie d hcard hout 7 (by decide) (by decide)
    (by norm_num) (Or.inl (by omega))
  have h13 := burnessGuralnick_mod_le_lie d hcard hout 13 (by decide) (by decide)
    (by norm_num) (Or.inl (by omega))
  have h17 := burnessGuralnick_mod_le_lie d hcard hout 17 (by norm_num) (by decide)
    (by norm_num) (Or.inl (by omega))
  omega

@[megatheorem_corollary]
private lemma minimalProperIndex_psu3_8_ge (q : TauCeti.PrimePower) (hp : q.p = 2)
    (hf : q.exponent = 3) (hv : (TauCeti.LieTypeIndex.twistedA 2 q).Valid) :
    27 ≤ Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.twistedA 2 q, hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨TauCeti.LieTypeIndex.twistedA 2 q, hv⟩
  have : Finite d.Group := (TauCeti.CFSGIndex.lie d).finite_group
  have : IsSimpleGroup d.Group := (TauCeti.CFSGIndex.lie d).isSimpleGroup_group
  have hq : q.card = 8 := by rw [TauCeti.PrimePower.card_def, hp, hf]; decide
  have hcard : Nat.card d.Group = 5515776 := by
    rw [show d.Group = (TauCeti.CFSGIndex.lie d).Group from rfl,
      (TauCeti.CFSGIndex.lie d).natCard_group_eq_expectedOrder]
    simp only [d, TauCeti.CFSGIndex.expectedOrder_lie,
      TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_twistedA,
      TauCeti.LieTypeIndex.centerOrder_twistedA, hq,
      Finset.prod_Icc_succ_top (by decide : 2 ≤ 3), Finset.Icc_self, Finset.prod_singleton,
      show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte]
    norm_num
  have hout : 4 < expectedOutAutOrder (.lie d) := by
    simp only [d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
      expectedLieFieldGraphOrder_def, TauCeti.LieTypeIndex.centerOrder_twistedA, hq, hf]
    decide
  set m := Group.minimalProperIndex d.Group
  have hm2 : 2 ≤ m := Group.two_le_minimalProperIndex d.Group
  by_contra hlt
  have hle26 : m ≤ 26 := by omega
  have h19 := burnessGuralnick_mod_le_lie d hcard hout 19 (by norm_num) (by decide)
    (by norm_num) (Or.inr not_mersenne_nineteen)
  have h7 := burnessGuralnick_mod_le_lie d hcard hout 7 (by decide) (by decide)
    (by norm_num) (Or.inl (by omega))
  omega

@[megatheorem_corollary]
private lemma minimalProperIndex_D4_3_ge (q : TauCeti.PrimePower) (hp : q.p = 3)
    (hf : q.exponent = 1) (hv : (TauCeti.LieTypeIndex.D 4 q).Valid) :
    36 ≤ Group.minimalProperIndex
      (TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩) := by
  let d : TauCeti.ValidLieTypeIndex := ⟨TauCeti.LieTypeIndex.D 4 q, hv⟩
  have : Finite d.Group := (TauCeti.CFSGIndex.lie d).finite_group
  have : IsSimpleGroup d.Group := (TauCeti.CFSGIndex.lie d).isSimpleGroup_group
  have hq : q.card = 3 := by rw [TauCeti.PrimePower.card_def, hp, hf]; decide
  have hcard : Nat.card d.Group = 4952179814400 := by
    rw [show d.Group = (TauCeti.CFSGIndex.lie d).Group from rfl,
      (TauCeti.CFSGIndex.lie d).natCard_group_eq_expectedOrder]
    simp only [d, TauCeti.CFSGIndex.expectedOrder_lie,
      TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_D,
      TauCeti.LieTypeIndex.centerOrder_D, hq, show 4 - 1 = 3 by rfl,
      Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
    norm_num
  have hout : 4 < expectedOutAutOrder (.lie d) := by
    simp only [d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
      expectedLieFieldGraphOrder_def, TauCeti.LieTypeIndex.centerOrder_D, hq, hf]
    decide
  set m := Group.minimalProperIndex d.Group
  have hm25 : 25 ≤ m := by
    have h3 : (3 - 1) * 12 + 1 ≤ m :=
      legendre_le_minimalProperIndex_of_prime_pow_dvd Nat.prime_three
        (by rw [hcard]; norm_num : 3 ^ 12 ∣ Nat.card d.Group)
    omega
  have hne28 : m ≠ 28 := minimalProperIndex_D4_3_ne_28 q hp hf hv
  by_contra hlt
  have hle35 : m ≤ 35 := by omega
  have h7 := burnessGuralnick_mod_le_lie d hcard hout 7 (by decide) (by decide)
    (by norm_num) (Or.inl (by omega))
  have h13 := burnessGuralnick_mod_le_lie d hcard hout 13 (by decide) (by decide)
    (by norm_num) (Or.inl (by omega))
  omega

end MinimalIndexHelpers

section LieFamilyBounds

@[megatheorem_corollary]
private lemma bound_lie_A (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A r q).Valid) :
    3 * expectedOutAutOrder (.lie ⟨.A r q, hv⟩) ≤
      2 * Group.minimalProperIndex (TauCeti.CFSGIndex.lie ⟨.A r q, hv⟩).Group := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.A r q, hv⟩
  let i : TauCeti.CFSGIndex := .lie d
  have : Finite d.Group := i.finite_group
  have : IsSimpleGroup d.Group := i.isSimpleGroup_group
  change 3 * expectedOutAutOrder i ≤ 2 * Group.minimalProperIndex i.Group
  have hstd : (TauCeti.LieTypeIndex.A r q).InStandardRange :=
    ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  obtain ⟨hr1, hq1⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
  have hf1 : 1 ≤ q.exponent := q.exponent_pos
  have hp2 : 2 ≤ q.p := q.prime_p.two_le
  have hcop : Nat.Coprime q.p d.centerOrder := by
    change Nat.Coprime q.p (Nat.gcd (r + 1) (q.card - 1))
    have h1 := coprime_prime_pow_sub_one q.prime_p (prime_dvd_qcard q) q.isPrimePow_card.pos
      (show 1 ≤ 1 by decide)
    simpa using h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hleg : (q.p - 1) * (r * (r + 1) / 2 * q.exponent) + 1 ≤
      Group.minimalProperIndex i.Group :=
    legendre_of_qcard_pow d q (r * (r + 1) / 2) (dvd_mul_right _ _) hcop
  have h2tri : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
  have hleg2 : (q.p - 1) * (r * (r + 1)) * q.exponent + 2 ≤
      2 * Group.minimalProperIndex i.Group := by
    have : 2 * ((q.p - 1) * (r * (r + 1) / 2 * q.exponent) + 1) =
        (q.p - 1) * (2 * (r * (r + 1) / 2)) * q.exponent + 2 := by ring
    rw [h2tri] at this
    omega
  rcases eq_or_lt_of_le hr1 with rfl | hr2_lt
  · have hq4 : 4 ≤ q.card := hq1 rfl
    have hout : expectedOutAutOrder i = Nat.gcd 2 (q.card - 1) * q.exponent := by
      simp [i, d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def]
    rw [hout]
    by_cases hp_eq2 : q.p = 2
    · have hf2 : 2 ≤ q.exponent := by
        by_contra hlt; have : q.exponent = 1 := by omega
        have : q.card = 2 := by rw [TauCeti.PrimePower.card_def, hp_eq2, this]; decide
        omega
      have hgcd1 : Nat.gcd 2 (q.card - 1) = 1 := by
        rw [TauCeti.PrimePower.card_def, hp_eq2]
        exact gcd_two_of_not_two_dvd (not_two_dvd_two_pow_sub_one hf1)
      have hm : q.card ≤ Group.minimalProperIndex i.Group :=
        minimalProperIndex_groupA_charTwo_ge 1 q hv hp_eq2 hf2
      have hcard : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp_eq2]
      have h3 := three_mul_le_two_mul_two_pow hf2
      rw [hgcd1, one_mul]
      rw [hcard] at hm
      omega
    · have hgcd2 : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
      by_cases hp_eq3 : q.p = 3
      · have hf2 : 2 ≤ q.exponent := by
          by_contra hlt; have : q.exponent = 1 := by omega
          have : q.card = 3 := by rw [TauCeti.PrimePower.card_def, hp_eq3, this]; decide
          omega
        by_cases hf_eq2 : q.exponent = 2
        · have hq9 : q.card = 9 := by rw [TauCeti.PrimePower.card_def, hp_eq3, hf_eq2]; decide
          have hcard360 : Nat.card i.Group = 360 := by
            rw [i.natCard_group_eq_expectedOrder]
            simp only [i, d, TauCeti.CFSGIndex.expectedOrder_lie,
              TauCeti.ValidLieTypeIndex.expectedOrder_mk, TauCeti.LieTypeIndex.chevalleyOrder_A,
              TauCeti.LieTypeIndex.centerOrder_A, hq9]
            norm_num
          have hfac := card_le_minimalProperIndex_factorial i.Group
          rw [hcard360] at hfac
          have hm6 : 6 ≤ Group.minimalProperIndex i.Group := by
            by_contra hlt
            have hle5 : Group.minimalProperIndex i.Group ≤ 5 := by omega
            have := Nat.factorial_le hle5
            have h5 : Nat.factorial 5 = 120 := by decide
            omega
          rw [hf_eq2]
          nlinarith
        · have hf3 : 3 ≤ q.exponent := by omega
          have hm : q.card + 1 ≤ 2 * Group.minimalProperIndex i.Group :=
            minimalProperIndex_groupA_ge 1 q hv hq4
          have hcard : q.card = 3 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp_eq3]
          have h6 := six_mul_le_three_pow_add_one hf3
          have h3bound : 3 * (Nat.gcd 2 (q.card - 1) * q.exponent) ≤ 6 * q.exponent := by
            have := Nat.mul_le_mul_right (3 * q.exponent) hgcd2; linarith
          rw [hcard] at hm
          omega
      · have hp5 : 5 ≤ q.p := by
          have : q.p ≠ 4 := fun h4 ↦ absurd (h4 ▸ q.prime_p) (by decide)
          omega
        have hm : q.card + 1 ≤ 2 * Group.minimalProperIndex i.Group :=
          minimalProperIndex_groupA_ge 1 q hv hq4
        have hpow5 : 5 ^ q.exponent ≤ q.card := by
          rw [TauCeti.PrimePower.card_def]; exact Nat.pow_le_pow_left hp5 _
        have h6 := six_mul_le_five_pow_add_one hf1
        have h3bound : 3 * (Nat.gcd 2 (q.card - 1) * q.exponent) ≤ 6 * q.exponent := by
          have := Nat.mul_le_mul_right (3 * q.exponent) hgcd2; linarith
        omega
  · have hr2 : 2 ≤ r := hr2_lt
    have hout : expectedOutAutOrder i = Nat.gcd (r + 1) (q.card - 1) * (2 * q.exponent) := by
      simp [i, d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def, show r ≠ 1 by omega]
    rw [hout]
    have hgcd_le : Nat.gcd (r + 1) (q.card - 1) ≤ r + 1 := Nat.gcd_le_left _ (Nat.succ_pos r)
    by_cases hp5 : 5 ≤ q.p
    · have hp4 : 4 ≤ q.p - 1 := by omega
      have hpr : 6 ≤ (q.p - 1) * r := by nlinarith
      have h1 : 6 * (r + 1) ≤ (q.p - 1) * (r * (r + 1)) :=
        (Nat.mul_le_mul_right (r + 1) hpr).trans_eq (mul_assoc _ _ _)
      have h2 : 6 * (r + 1) * q.exponent ≤ (q.p - 1) * (r * (r + 1)) * q.exponent :=
        Nat.mul_le_mul_right _ h1
      have h3 : 3 * (Nat.gcd (r + 1) (q.card - 1) * (2 * q.exponent)) ≤
          6 * (r + 1) * q.exponent := by
        have := Nat.mul_le_mul_right (6 * q.exponent) hgcd_le
        linarith
      omega
    · have hp23 : q.p = 2 ∨ q.p = 3 := by
        have : q.p ≠ 4 := fun h4 ↦ absurd (h4 ▸ q.prime_p) (by decide)
        omega
      rcases hp23 with hp2 | hp3
      · by_cases hr6 : 6 ≤ r
        · have h1 : 6 * (r + 1) ≤ (q.p - 1) * (r * (r + 1)) := by rw [hp2]; nlinarith
          have h2 : 6 * (r + 1) * q.exponent ≤ (q.p - 1) * (r * (r + 1)) * q.exponent :=
            Nat.mul_le_mul_right _ h1
          have h3 : 3 * (Nat.gcd (r + 1) (q.card - 1) * (2 * q.exponent)) ≤
              6 * (r + 1) * q.exponent := by
            have := Nat.mul_le_mul_right (6 * q.exponent) hgcd_le
            linarith
          omega
        · have hnot2 : ¬ 2 ∣ q.card - 1 := by
            rw [TauCeti.PrimePower.card_def, hp2]; exact not_two_dvd_two_pow_sub_one hf1
          have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
          rcases hr_cases with rfl | rfl | rfl | rfl
          · -- r = 2, p = 2
            rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (q.card - 1)) with
              hg1 | hg3
            · rw [hg1]; rw [hp2] at hleg2; omega
            · rw [hg3]
              have h3dvd : 3 ∣ 2 ^ q.exponent - 1 := by
                have := hg3 ▸ Nat.gcd_dvd_right 3 (q.card - 1)
                rwa [TauCeti.PrimePower.card_def, hp2] at this
              by_cases hf6 : 6 ≤ q.exponent
              · have hm : q.card ≤ Group.minimalProperIndex i.Group :=
                  minimalProperIndex_groupA_charTwo_ge 2 q hv hp2 (by omega)
                have hcard : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp2]
                have h9 := nine_mul_le_two_pow hf6
                rw [hcard] at hm
                omega
              · have hfle5 : q.exponent ≤ 5 := by omega
                have hf_cases : q.exponent = 2 ∨ q.exponent = 4 := by
                  set f := q.exponent
                  interval_cases f <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h3dvd (by decide)
                rcases hf_cases with hf2 | hf4
                · have hm : 18 ≤ Group.minimalProperIndex i.Group :=
                    minimalProperIndex_psl3_4_ge q hp2 hf2 hv
                  rw [hf2]; omega
                · have hm : 36 ≤ Group.minimalProperIndex i.Group :=
                    minimalProperIndex_psl3_16_ge q hp2 hf4 hv
                  rw [hf4]; omega
          · -- r = 3, p = 2
            have hg1 : Nat.gcd 4 (q.card - 1) = 1 := gcd_four_of_not_two_dvd hnot2
            rw [hg1]; rw [hp2] at hleg2; omega
          · -- r = 4, p = 2
            rcases (Nat.dvd_prime Nat.prime_five).mp (Nat.gcd_dvd_left 5 (q.card - 1)) with
              hg1 | hg5
            · rw [hg1]; rw [hp2] at hleg2; omega
            · rw [hg5]
              have h5dvd : 5 ∣ 2 ^ q.exponent - 1 := by
                have := hg5 ▸ Nat.gcd_dvd_right 5 (q.card - 1)
                rwa [TauCeti.PrimePower.card_def, hp2] at this
              by_cases hf7 : 7 ≤ q.exponent
              · have hm : q.card ≤ Group.minimalProperIndex i.Group :=
                  minimalProperIndex_groupA_charTwo_ge 4 q hv hp2 (by omega)
                have hcard : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp2]
                have h15 := fifteen_mul_le_two_pow hf7
                rw [hcard] at hm
                omega
              · have hfle6 : q.exponent ≤ 6 := by omega
                have hf4 : q.exponent = 4 := by
                  set f := q.exponent
                  interval_cases f <;> first | rfl | exact absurd h5dvd (by decide)
                have hq16 : q.card = 16 := by rw [TauCeti.PrimePower.card_def, hp2, hf4]; decide
                have h257 : 257 ∣ d.chevalleyOrder := by
                  change 257 ∣ q.card ^ (4 * 5 / 2) * ∏ j ∈ Finset.Icc 2 5, (q.card ^ j - 1)
                  have h4mem : 4 ∈ Finset.Icc 2 5 := by decide
                  have hdvd_prod := Finset.dvd_prod_of_mem (fun j ↦ q.card ^ j - 1) h4mem
                  exact (show 257 ∣ q.card ^ 4 - 1 by rw [hq16]; decide).trans
                    (hdvd_prod.trans (dvd_mul_left _ _))
                have hcop257 : Nat.Coprime 257 d.centerOrder := by
                  change Nat.Coprime 257 (Nat.gcd 5 (q.card - 1))
                  exact (by decide : Nat.Coprime 257 5).coprime_dvd_right (Nat.gcd_dvd_left 5 _)
                have hm : 257 ≤ Group.minimalProperIndex i.Group :=
                  prime_le_of_chevalley d (by norm_num : Nat.Prime 257) h257 hcop257
                rw [hf4]; omega
          · -- r = 5, p = 2
            have hg3 : Nat.gcd (5 + 1) (q.card - 1) ≤ 3 := gcd_six_of_not_two_dvd hnot2
            rw [hp2] at hleg2
            have h3 : 3 * (Nat.gcd (5 + 1) (q.card - 1) * (2 * q.exponent)) ≤
                18 * q.exponent := by
              have := Nat.mul_le_mul_right (6 * q.exponent) hg3; linarith
            omega
      · -- p = 3, r ≥ 2
        by_cases hr3 : 3 ≤ r
        · have h1 : 6 * (r + 1) ≤ (q.p - 1) * (r * (r + 1)) := by rw [hp3]; nlinarith
          have h2 : 6 * (r + 1) * q.exponent ≤ (q.p - 1) * (r * (r + 1)) * q.exponent :=
            Nat.mul_le_mul_right _ h1
          have h3 : 3 * (Nat.gcd (r + 1) (q.card - 1) * (2 * q.exponent)) ≤
              6 * (r + 1) * q.exponent := by
            have := Nat.mul_le_mul_right (6 * q.exponent) hgcd_le
            linarith
          omega
        · have hr_eq2 : r = 2 := by omega
          subst hr_eq2
          have hgcd1 : Nat.gcd 3 (q.card - 1) = 1 := by
            have hc3 := coprime_prime_pow_sub_one q.prime_p (prime_dvd_qcard q)
              q.isPrimePow_card.pos (show 1 ≤ 1 by decide)
            rw [hp3] at hc3
            simpa using hc3.gcd_eq_one
          rw [hgcd1]; rw [hp3] at hleg2; omega

@[megatheorem_corollary]
private lemma bound_lie_twistedA (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedA r q).Valid) :
    3 * expectedOutAutOrder (.lie ⟨.twistedA r q, hv⟩) ≤
      2 * Group.minimalProperIndex (TauCeti.CFSGIndex.lie ⟨.twistedA r q, hv⟩).Group := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.twistedA r q, hv⟩
  let i : TauCeti.CFSGIndex := .lie d
  have : Finite d.Group := i.finite_group
  have : IsSimpleGroup d.Group := i.isSimpleGroup_group
  change 3 * expectedOutAutOrder i ≤ 2 * Group.minimalProperIndex i.Group
  have hstd : (TauCeti.LieTypeIndex.twistedA r q).InStandardRange :=
    ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  obtain ⟨hr2, hq2r⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
  have hf1 : 1 ≤ q.exponent := q.exponent_pos
  have hp2 : 2 ≤ q.p := q.prime_p.two_le
  have hcop : Nat.Coprime q.p d.centerOrder := by
    change Nat.Coprime q.p (Nat.gcd (r + 1) (q.card + 1))
    have h1 := coprime_prime_pow_add_one q.prime_p (prime_dvd_qcard q) (show 1 ≤ 1 by decide)
    simpa using h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hleg : (q.p - 1) * (r * (r + 1) / 2 * q.exponent) + 1 ≤
      Group.minimalProperIndex i.Group :=
    legendre_of_qcard_pow d q (r * (r + 1) / 2) (dvd_mul_right _ _) hcop
  have h2tri : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
  have hleg2 : (q.p - 1) * (r * (r + 1)) * q.exponent + 2 ≤
      2 * Group.minimalProperIndex i.Group := by
    have : 2 * ((q.p - 1) * (r * (r + 1) / 2 * q.exponent) + 1) =
        (q.p - 1) * (2 * (r * (r + 1) / 2)) * q.exponent + 2 := by ring
    rw [h2tri] at this
    omega
  have hout : expectedOutAutOrder i = Nat.gcd (r + 1) (q.card + 1) * (2 * q.exponent) := by
    simp [i, d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
      expectedLieFieldGraphOrder_def]
  rw [hout]
  have hgcd_le : Nat.gcd (r + 1) (q.card + 1) ≤ r + 1 := Nat.gcd_le_left _ (Nat.succ_pos r)
  by_cases hp5 : 5 ≤ q.p
  · have h1 : 6 * (r + 1) ≤ (q.p - 1) * (r * (r + 1)) := by
      have hp4 : 4 ≤ q.p - 1 := by omega
      have hpr : 6 ≤ (q.p - 1) * r := by nlinarith
      exact (Nat.mul_le_mul_right (r + 1) hpr).trans_eq (mul_assoc _ _ _)
    have h2 : 6 * (r + 1) * q.exponent ≤ (q.p - 1) * (r * (r + 1)) * q.exponent :=
      Nat.mul_le_mul_right _ h1
    have h3 : 3 * (Nat.gcd (r + 1) (q.card + 1) * (2 * q.exponent)) ≤
        6 * (r + 1) * q.exponent := by
      have := Nat.mul_le_mul_right (6 * q.exponent) hgcd_le
      linarith
    omega
  · have hp23 : q.p = 2 ∨ q.p = 3 := by
      have : q.p ≠ 4 := fun h4 ↦ absurd (h4 ▸ q.prime_p) (by decide)
      omega
    rcases hp23 with hp2 | hp3
    · by_cases hr6 : 6 ≤ r
      · have h1 : 6 * (r + 1) ≤ (q.p - 1) * (r * (r + 1)) := by rw [hp2]; nlinarith
        have h2 : 6 * (r + 1) * q.exponent ≤ (q.p - 1) * (r * (r + 1)) * q.exponent :=
          Nat.mul_le_mul_right _ h1
        have h3 : 3 * (Nat.gcd (r + 1) (q.card + 1) * (2 * q.exponent)) ≤
            6 * (r + 1) * q.exponent := by
          have := Nat.mul_le_mul_right (6 * q.exponent) hgcd_le
          linarith
        omega
      · have hnot2 : ¬ 2 ∣ q.card + 1 := by
          rw [TauCeti.PrimePower.card_def, hp2]; exact not_two_dvd_two_pow_add_one hf1
        have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · -- r = 2, p = 2
          have hq3 : 3 ≤ q.card := hq2r rfl
          have hf2 : 2 ≤ q.exponent := by
            by_contra hlt; have : q.exponent = 1 := by omega
            have : q.card = 2 := by rw [TauCeti.PrimePower.card_def, hp2, this]; decide
            omega
          rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (q.card + 1)) with
            hg1 | hg3
          · rw [hg1]; rw [hp2] at hleg2; omega
          · rw [hg3]
            have h3dvd : 3 ∣ 2 ^ q.exponent + 1 := by
              have := hg3 ▸ Nat.gcd_dvd_right 3 (q.card + 1)
              rwa [TauCeti.PrimePower.card_def, hp2] at this
            by_cases hf6 : 6 ≤ q.exponent
            · have hm : q.card ≤ Group.minimalProperIndex i.Group :=
                minimalProperIndex_twistedA_charTwo_ge 2 q hv hp2 (by omega)
              have hcard : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp2]
              have h9 := nine_mul_le_two_pow hf6
              rw [hcard] at hm
              omega
            · have hf_all : q.exponent = 2 ∨ q.exponent = 3 ∨
                  q.exponent = 4 ∨ q.exponent = 5 := by omega
              rcases hf_all with hf2' | hf3 | hf4 | hf5
              · rw [hf2'] at h3dvd; exact absurd h3dvd (by decide)
              · have hm : 27 ≤ Group.minimalProperIndex i.Group :=
                  minimalProperIndex_psu3_8_ge q hp2 hf3 hv
                rw [hf3]; omega
              · rw [hf4] at h3dvd; exact absurd h3dvd (by decide)
              · have hq32 : q.card = 32 := by rw [TauCeti.PrimePower.card_def, hp2, hf5]; decide
                have h331 : 331 ∣ d.chevalleyOrder := by
                  change 331 ∣ q.card ^ (2 * 3 / 2) *
                    ∏ j ∈ Finset.Icc 2 3, (if Even j then q.card ^ j - 1 else q.card ^ j + 1)
                  have h3mem : 3 ∈ Finset.Icc 2 3 := by decide
                  have hdvd_prod := Finset.dvd_prod_of_mem
                    (fun j ↦ if Even j then q.card ^ j - 1 else q.card ^ j + 1) h3mem
                  have hdvd3 : 331 ∣ (if Even 3 then q.card ^ 3 - 1 else q.card ^ 3 + 1) := by
                    simp only [show ¬ Even 3 by decide, ↓reduceIte, hq32]; decide
                  exact hdvd3.trans (hdvd_prod.trans (dvd_mul_left _ _))
                have hcop331 : Nat.Coprime 331 d.centerOrder :=
                  (by decide : Nat.Coprime 331 3).coprime_dvd_right (Nat.gcd_dvd_left 3 _)
                have hm : 331 ≤ Group.minimalProperIndex i.Group :=
                  prime_le_of_chevalley d (by norm_num : Nat.Prime 331) h331 hcop331
                rw [hf5]; omega
        · -- r = 3, p = 2
          have hg1 : Nat.gcd 4 (q.card + 1) = 1 := gcd_four_of_not_two_dvd hnot2
          rw [hg1]; rw [hp2] at hleg2; omega
        · -- r = 4, p = 2
          rcases (Nat.dvd_prime Nat.prime_five).mp (Nat.gcd_dvd_left 5 (q.card + 1)) with
            hg1 | hg5
          · rw [hg1]; rw [hp2] at hleg2; omega
          · rw [hg5]
            have h5dvd : 5 ∣ 2 ^ q.exponent + 1 := by
              have := hg5 ▸ Nat.gcd_dvd_right 5 (q.card + 1)
              rwa [TauCeti.PrimePower.card_def, hp2] at this
            by_cases hf7 : 7 ≤ q.exponent
            · have hm : q.card ≤ Group.minimalProperIndex i.Group :=
                minimalProperIndex_twistedA_charTwo_ge 4 q hv hp2 (by omega)
              have hcard : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp2]
              have h15 := fifteen_mul_le_two_pow hf7
              rw [hcard] at hm
              omega
            · have hf_all : q.exponent = 1 ∨ q.exponent = 2 ∨ q.exponent = 3 ∨
                  q.exponent = 4 ∨ q.exponent = 5 ∨ q.exponent = 6 := by omega
              rcases hf_all with hf1' | hf2 | hf3 | hf4 | hf5 | hf6
              · rw [hf1'] at h5dvd; exact absurd h5dvd (by decide)
              · have hq4 : q.card = 4 := by rw [TauCeti.PrimePower.card_def, hp2, hf2]; decide
                have h41 : 41 ∣ d.chevalleyOrder := by
                  change 41 ∣ q.card ^ (4 * 5 / 2) *
                    ∏ j ∈ Finset.Icc 2 5, (if Even j then q.card ^ j - 1 else q.card ^ j + 1)
                  have h5mem : 5 ∈ Finset.Icc 2 5 := by decide
                  have hdvd_prod := Finset.dvd_prod_of_mem
                    (fun j ↦ if Even j then q.card ^ j - 1 else q.card ^ j + 1) h5mem
                  have hdvd5 : 41 ∣ (if Even 5 then q.card ^ 5 - 1 else q.card ^ 5 + 1) := by
                    simp only [show ¬ Even 5 by decide, ↓reduceIte, hq4]; decide
                  exact hdvd5.trans (hdvd_prod.trans (dvd_mul_left _ _))
                have hcop41 : Nat.Coprime 41 d.centerOrder :=
                  (by decide : Nat.Coprime 41 5).coprime_dvd_right (Nat.gcd_dvd_left 5 _)
                have hm : 41 ≤ Group.minimalProperIndex i.Group :=
                  prime_le_of_chevalley d (by decide : Nat.Prime 41) h41 hcop41
                rw [hf2]; omega
              · rw [hf3] at h5dvd; exact absurd h5dvd (by decide)
              · rw [hf4] at h5dvd; exact absurd h5dvd (by decide)
              · rw [hf5] at h5dvd; exact absurd h5dvd (by decide)
              · have hq64 : q.card = 64 := by rw [TauCeti.PrimePower.card_def, hp2, hf6]; decide
                have h241 : 241 ∣ d.chevalleyOrder := by
                  change 241 ∣ q.card ^ (4 * 5 / 2) *
                    ∏ j ∈ Finset.Icc 2 5, (if Even j then q.card ^ j - 1 else q.card ^ j + 1)
                  have h4mem : 4 ∈ Finset.Icc 2 5 := by decide
                  have hdvd_prod := Finset.dvd_prod_of_mem
                    (fun j ↦ if Even j then q.card ^ j - 1 else q.card ^ j + 1) h4mem
                  have hdvd4 : 241 ∣ (if Even 4 then q.card ^ 4 - 1 else q.card ^ 4 + 1) := by
                    simp only [show Even 4 by decide, ↓reduceIte, hq64]; decide
                  exact hdvd4.trans (hdvd_prod.trans (dvd_mul_left _ _))
                have hcop241 : Nat.Coprime 241 d.centerOrder :=
                  (by decide : Nat.Coprime 241 5).coprime_dvd_right (Nat.gcd_dvd_left 5 _)
                have hm : 241 ≤ Group.minimalProperIndex i.Group :=
                  prime_le_of_chevalley d (by norm_num : Nat.Prime 241) h241 hcop241
                rw [hf6]; omega
        · -- r = 5, p = 2
          have hg3 : Nat.gcd (5 + 1) (q.card + 1) ≤ 3 := gcd_six_of_not_two_dvd hnot2
          have h3 : 3 * (Nat.gcd (5 + 1) (q.card + 1) * (2 * q.exponent)) ≤ 18 * q.exponent := by
            have := Nat.mul_le_mul_right (6 * q.exponent) hg3
            linarith
          rw [hp2] at hleg2
          omega
    · -- p = 3, r ≥ 2
      by_cases hr3 : 3 ≤ r
      · have h1 : 6 * (r + 1) ≤ (q.p - 1) * (r * (r + 1)) := by rw [hp3]; nlinarith
        have h2 : 6 * (r + 1) * q.exponent ≤ (q.p - 1) * (r * (r + 1)) * q.exponent :=
          Nat.mul_le_mul_right _ h1
        have h3 : 3 * (Nat.gcd (r + 1) (q.card + 1) * (2 * q.exponent)) ≤
            6 * (r + 1) * q.exponent := by
          have := Nat.mul_le_mul_right (6 * q.exponent) hgcd_le
          linarith
        omega
      · have hr_eq2 : r = 2 := by omega
        subst hr_eq2
        have hgcd1 : Nat.gcd 3 (q.card + 1) = 1 := by
          have hc3 := coprime_prime_pow_add_one q.prime_p (prime_dvd_qcard q) (show 1 ≤ 1 by decide)
          rw [hp3] at hc3
          simpa using hc3.gcd_eq_one
        rw [hgcd1]; rw [hp3] at hleg2; omega

@[megatheorem_corollary]
private lemma bound_lie_D (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.D r q).Valid) :
    3 * expectedOutAutOrder (.lie ⟨.D r q, hv⟩) ≤
      2 * Group.minimalProperIndex (TauCeti.CFSGIndex.lie ⟨.D r q, hv⟩).Group := by
  let d : TauCeti.ValidLieTypeIndex := ⟨.D r q, hv⟩
  let i : TauCeti.CFSGIndex := .lie d
  have : Finite d.Group := i.finite_group
  have : IsSimpleGroup d.Group := i.isSimpleGroup_group
  change 3 * expectedOutAutOrder i ≤ 2 * Group.minimalProperIndex i.Group
  have hstd : (TauCeti.LieTypeIndex.D r q).InStandardRange :=
    ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  have hr4 : 4 ≤ r := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
  have hf1 : 1 ≤ q.exponent := q.exponent_pos
  have hp2 : 2 ≤ q.p := q.prime_p.two_le
  have hcop : Nat.Coprime q.p d.centerOrder := by
    change Nat.Coprime q.p (Nat.gcd 4 (q.card ^ r - 1))
    have h1 := coprime_prime_pow_sub_one q.prime_p (prime_dvd_qcard q) q.isPrimePow_card.pos
      (by omega : 1 ≤ r)
    exact h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hleg : (q.p - 1) * (r * (r - 1) * q.exponent) + 1 ≤
      Group.minimalProperIndex i.Group :=
    legendre_of_qcard_pow d q (r * (r - 1))
      ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) hcop
  have hgcd4 : Nat.gcd 4 (q.card ^ r - 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
  rcases eq_or_lt_of_le hr4 with rfl | hr5_lt
  · have hout : expectedOutAutOrder i = Nat.gcd 4 (q.card ^ 4 - 1) * (6 * q.exponent) := by
      simp [i, d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def]
    rw [hout]
    have h43 : 4 * (4 - 1) = 12 := rfl
    rw [h43] at hleg
    by_cases hp5 : 5 ≤ q.p
    · have h1 : 72 * q.exponent ≤ 2 * ((q.p - 1) * (12 * q.exponent) + 1) := by
        have hp4 : 4 ≤ q.p - 1 := by omega
        have := Nat.mul_le_mul_right (12 * q.exponent) hp4
        omega
      have h2 : 3 * (Nat.gcd 4 (q.card ^ 4 - 1) * (6 * q.exponent)) ≤ 72 * q.exponent := by
        have := Nat.mul_le_mul_right (18 * q.exponent) hgcd4
        linarith
      omega
    · have hp23 : q.p = 2 ∨ q.p = 3 := by
        have : q.p ≠ 4 := fun h4 ↦ absurd (h4 ▸ q.prime_p) (by decide)
        omega
      rcases hp23 with hp2' | hp3
      · have hnot2 : ¬ 2 ∣ q.card ^ 4 - 1 := by
          rw [TauCeti.PrimePower.card_def, hp2', ← pow_mul]
          exact not_two_dvd_two_pow_sub_one (by omega)
        have hg1 : Nat.gcd 4 (q.card ^ 4 - 1) = 1 := gcd_four_of_not_two_dvd hnot2
        rw [hg1]; rw [hp2'] at hleg; omega
      · -- D_4(3^f)
        have h3bound : 3 * (Nat.gcd 4 (q.card ^ 4 - 1) * (6 * q.exponent)) ≤
            72 * q.exponent := by
          have := Nat.mul_le_mul_right (18 * q.exponent) hgcd4
          linarith
        by_cases hf6 : 6 ≤ q.exponent
        · have hcard : q.card = 3 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp3]
          have hq4 : 4 ≤ q.card := by
            rw [hcard]
            exact le_trans (by decide : 4 ≤ 3 ^ 6) (Nat.pow_le_pow_right (by decide) hf6)
          have hm : q.card + 1 ≤ 2 * Group.minimalProperIndex i.Group :=
            minimalProperIndex_D4_ge q hv hq4
          have h72 := seventy_two_mul_le_three_pow_add_one hf6
          rw [hcard] at hm
          omega
        · have hf_cases : q.exponent = 1 ∨ q.exponent = 2 ∨ q.exponent = 3 ∨
              q.exponent = 4 ∨ q.exponent = 5 := by omega
          rcases hf_cases with hf1' | hf2' | hf3' | hf4' | hf5'
          · have hm : 36 ≤ Group.minimalProperIndex i.Group :=
              minimalProperIndex_D4_3_ge q hp3 hf1' hv
            rw [hf1'] at h3bound ⊢
            omega
          · have hq9 : q.card = 9 := by rw [TauCeti.PrimePower.card_def, hp3, hf2']; decide
            have h73 : 73 ∣ d.chevalleyOrder := by
              change 73 ∣ q.card ^ (4 * 3) * (q.card ^ 4 - 1) *
                ∏ j ∈ Finset.Icc 1 3, (q.card ^ (2 * j) - 1)
              have hdvd_prod := Finset.dvd_prod_of_mem (fun j ↦ q.card ^ (2 * j) - 1)
                (by decide : 3 ∈ Finset.Icc 1 3)
              exact (show 73 ∣ q.card ^ (2 * 3) - 1 by rw [hq9]; decide).trans
                (hdvd_prod.trans (dvd_mul_left _ _))
            have hcop73 : Nat.Coprime 73 d.centerOrder :=
              (by decide : Nat.Coprime 73 4).coprime_dvd_right (Nat.gcd_dvd_left 4 _)
            have hm : 73 ≤ Group.minimalProperIndex i.Group :=
              prime_le_of_chevalley d (by norm_num : Nat.Prime 73) h73 hcop73
            rw [hf2'] at h3bound ⊢; omega
          · have hq27 : q.card = 27 := by rw [TauCeti.PrimePower.card_def, hp3, hf3']; decide
            have h757 : 757 ∣ d.chevalleyOrder := by
              change 757 ∣ q.card ^ (4 * 3) * (q.card ^ 4 - 1) *
                ∏ j ∈ Finset.Icc 1 3, (q.card ^ (2 * j) - 1)
              have hdvd_prod := Finset.dvd_prod_of_mem (fun j ↦ q.card ^ (2 * j) - 1)
                (by decide : 3 ∈ Finset.Icc 1 3)
              have hfac : q.card ^ (2 * 3) - 1 = (q.card ^ 3 + 1) * (q.card ^ 3 - 1) := by
                rw [show q.card ^ (2 * 3) = (q.card ^ 3) ^ 2 by ring]
                simpa using Nat.sq_sub_sq (q.card ^ 3) 1
              have hdvd3 : 757 ∣ q.card ^ (2 * 3) - 1 := by
                rw [hfac]
                exact dvd_mul_of_dvd_right (by rw [hq27]; decide) _
              exact hdvd3.trans (hdvd_prod.trans (dvd_mul_left _ _))
            have hcop757 : Nat.Coprime 757 d.centerOrder :=
              (by decide : Nat.Coprime 757 4).coprime_dvd_right (Nat.gcd_dvd_left 4 _)
            have hm : 757 ≤ Group.minimalProperIndex i.Group :=
              prime_le_of_chevalley d (by norm_num : Nat.Prime 757) h757 hcop757
            rw [hf3'] at h3bound ⊢; omega
          · have hq81 : q.card = 81 := by rw [TauCeti.PrimePower.card_def, hp3, hf4']; decide
            have h193 : 193 ∣ d.chevalleyOrder := by
              change 193 ∣ q.card ^ (4 * 3) * (q.card ^ 4 - 1) *
                ∏ j ∈ Finset.Icc 1 3, (q.card ^ (2 * j) - 1)
              have hfac : q.card ^ 4 - 1 = (q.card ^ 2 + 1) * (q.card ^ 2 - 1) := by
                rw [show q.card ^ 4 = (q.card ^ 2) ^ 2 by ring]
                simpa using Nat.sq_sub_sq (q.card ^ 2) 1
              have hdvd4 : 193 ∣ q.card ^ 4 - 1 := by
                rw [hfac]
                exact dvd_mul_of_dvd_left (by rw [hq81]; decide) _
              exact hdvd4.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
            have hcop193 : Nat.Coprime 193 d.centerOrder :=
              (by decide : Nat.Coprime 193 4).coprime_dvd_right (Nat.gcd_dvd_left 4 _)
            have hm : 193 ≤ Group.minimalProperIndex i.Group :=
              prime_le_of_chevalley d (by norm_num : Nat.Prime 193) h193 hcop193
            rw [hf4'] at h3bound ⊢; omega
          · have hq243 : q.card = 243 := by rw [TauCeti.PrimePower.card_def, hp3, hf5']; decide
            have h1181 : 1181 ∣ d.chevalleyOrder := by
              change 1181 ∣ q.card ^ (4 * 3) * (q.card ^ 4 - 1) *
                ∏ j ∈ Finset.Icc 1 3, (q.card ^ (2 * j) - 1)
              have hfac : q.card ^ 4 - 1 = (q.card ^ 2 + 1) * (q.card ^ 2 - 1) := by
                rw [show q.card ^ 4 = (q.card ^ 2) ^ 2 by ring]
                simpa using Nat.sq_sub_sq (q.card ^ 2) 1
              have hdvd4 : 1181 ∣ q.card ^ 4 - 1 := by
                rw [hfac]
                exact dvd_mul_of_dvd_left (by rw [hq243]; decide) _
              exact hdvd4.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
            have hcop1181 : Nat.Coprime 1181 d.centerOrder :=
              (by decide : Nat.Coprime 1181 4).coprime_dvd_right (Nat.gcd_dvd_left 4 _)
            have hm : 1181 ≤ Group.minimalProperIndex i.Group :=
              prime_le_of_chevalley d (by norm_num : Nat.Prime 1181) h1181 hcop1181
            rw [hf5'] at h3bound ⊢; omega
  · have hr5 : 5 ≤ r := hr5_lt
    have hout : expectedOutAutOrder i = Nat.gcd 4 (q.card ^ r - 1) * (2 * q.exponent) := by
      simp [i, d, expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def, show r ≠ 4 by omega]
    rw [hout]
    have h20 : 20 ≤ r * (r - 1) := by
      have : 4 ≤ r - 1 := by omega
      nlinarith
    have h1 : 20 * q.exponent ≤ (q.p - 1) * (r * (r - 1) * q.exponent) := by
      have : 1 ≤ q.p - 1 := by omega
      have h2 : 20 * q.exponent ≤ r * (r - 1) * q.exponent := Nat.mul_le_mul_right _ h20
      nlinarith
    have h2 : 3 * (Nat.gcd 4 (q.card ^ r - 1) * (2 * q.exponent)) ≤ 24 * q.exponent := by
      have := Nat.mul_le_mul_right (6 * q.exponent) hgcd4
      linarith
    omega

end LieFamilyBounds

/-- **Holt–Tracey Bound on `TauCeti.CFSGIndex`**: for every non-cyclic classification index `i`,
$3 |\mathrm{Out}(G_i)| \le 2 m(G_i)$. -/
@[megatheorem_corollary]
theorem three_mul_expectedOutAutOrder_le_two_mul_minimalProperIndex (i : TauCeti.CFSGIndex)
    (hi : ¬ i.IsCyclicFamily) :
    3 * expectedOutAutOrder i ≤ 2 * Group.minimalProperIndex i.Group := by
  cases i with
  | cyclic p hp => exact (hi (by simp)).elim
  | alternating n hn =>
    let j : TauCeti.CFSGIndex := .alternating n hn
    have : Finite j.Group := j.finite_group
    have : IsSimpleGroup j.Group := j.isSimpleGroup_group
    change 3 * expectedOutAutOrder j ≤ 2 * Group.minimalProperIndex j.Group
    have hcard : Nat.card j.Group = n.factorial / 2 := by
      rw [j.natCard_group_eq_expectedOrder, TauCeti.CFSGIndex.expectedOrder_alternating]
    have hfac := card_le_minimalProperIndex_factorial j.Group
    rw [hcard] at hfac
    rw [expectedOutAutOrder_alternating]
    split_ifs with h6
    · subst h6
      have hm6 : 6 ≤ Group.minimalProperIndex j.Group := by
        by_contra hlt
        have hle5 : Group.minimalProperIndex j.Group ≤ 5 := by omega
        have := Nat.factorial_le hle5
        have h5 : Nat.factorial 5 = 120 := by decide
        have h6f : Nat.factorial 6 / 2 = 360 := by decide
        omega
      omega
    · have hm5 : 5 ≤ Group.minimalProperIndex j.Group := by
        by_contra hlt
        have hle4 : Group.minimalProperIndex j.Group ≤ 4 := by omega
        have h1 := Nat.factorial_le hle4
        have h2 := Nat.factorial_le hn
        have h4 : Nat.factorial 4 = 24 := by decide
        have h5 : Nat.factorial 5 = 120 := by decide
        omega
      omega
  | sporadic s =>
    let j : TauCeti.CFSGIndex := .sporadic s
    have : Finite j.Group := j.finite_group
    have : IsSimpleGroup j.Group := j.isSimpleGroup_group
    change 3 * expectedOutAutOrder j ≤ 2 * Group.minimalProperIndex j.Group
    have hout2 : expectedSporadicOutAutOrder s ≤ 2 := by cases s <;> decide
    have h7920 := TauCeti.SporadicName.seven_thousand_nine_hundred_twenty_le_expectedOrder s
    have hfac := card_le_minimalProperIndex_factorial j.Group
    rw [j.natCard_group_eq_expectedOrder, TauCeti.CFSGIndex.expectedOrder_sporadic] at hfac
    have hm3 : 3 ≤ Group.minimalProperIndex j.Group := by
      by_contra hlt
      have hle2 : Group.minimalProperIndex j.Group ≤ 2 := by omega
      have := Nat.factorial_le hle2
      have h2 : Nat.factorial 2 = 2 := by decide
      omega
    rw [expectedOutAutOrder_sporadic]
    omega
  | lie d =>
    obtain ⟨t, hv⟩ := d
    have hstd : t.InStandardRange := ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
    cases t with
    | A r q => exact bound_lie_A r q hv
    | twistedA r q => exact bound_lie_twistedA r q hv
    | D r q => exact bound_lie_D r q hv
    | B r q =>
      obtain ⟨hr2, _⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hcop : Nat.Coprime q.p (TauCeti.ValidLieTypeIndex.centerOrder ⟨.B r q, hv⟩) := by
        change Nat.Coprime q.p (Nat.gcd 2 (q.card - 1))
        have h1 := coprime_prime_pow_sub_one q.prime_p (prime_dvd_qcard q)
          q.isPrimePow_card.pos (show 1 ≤ 1 by decide)
        simpa using h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hleg := legendre_of_qcard_pow ⟨.B r q, hv⟩ q (r ^ 2) (dvd_mul_right _ _) hcop
      have h4 : 4 ≤ r ^ 2 := by nlinarith
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 4 * q.exponent ≤ (q.p - 1) * (r ^ 2 * q.exponent) := by
        have h2 : 4 * q.exponent ≤ r ^ 2 * q.exponent := Nat.mul_le_mul_right _ h4
        nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_B]
      split_ifs with h22
      · rcases h22 with ⟨_, hp2⟩
        have hgcd1 : Nat.gcd 2 (q.card - 1) = 1 := by
          rw [TauCeti.PrimePower.card_def, hp2]
          exact gcd_two_of_not_two_dvd (not_two_dvd_two_pow_sub_one q.exponent_pos)
        rw [hgcd1]; omega
      · have hgcd2 : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
        have h3 : 3 * (Nat.gcd 2 (q.card - 1) * q.exponent) ≤ 6 * q.exponent := by
          have := Nat.mul_le_mul_right (3 * q.exponent) hgcd2
          linarith
        omega
    | C r q =>
      obtain ⟨hr3, _⟩ := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hcop : Nat.Coprime q.p (TauCeti.ValidLieTypeIndex.centerOrder ⟨.C r q, hv⟩) := by
        change Nat.Coprime q.p (Nat.gcd 2 (q.card - 1))
        have h1 := coprime_prime_pow_sub_one q.prime_p (prime_dvd_qcard q)
          q.isPrimePow_card.pos (show 1 ≤ 1 by decide)
        simpa using h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hleg := legendre_of_qcard_pow ⟨.C r q, hv⟩ q (r ^ 2) (dvd_mul_right _ _) hcop
      have h9 : 9 ≤ r ^ 2 := by nlinarith
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 9 * q.exponent ≤ (q.p - 1) * (r ^ 2 * q.exponent) := by
        have h2 : 9 * q.exponent ≤ r ^ 2 * q.exponent := Nat.mul_le_mul_right _ h9
        nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_C]
      have hgcd2 : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
      have h3 : 3 * (Nat.gcd 2 (q.card - 1) * q.exponent) ≤ 6 * q.exponent := by
        have := Nat.mul_le_mul_right (3 * q.exponent) hgcd2
        linarith
      omega
    | twistedD r q =>
      have hr4 : 4 ≤ r := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp hstd
      have hcop : Nat.Coprime q.p (TauCeti.ValidLieTypeIndex.centerOrder ⟨.twistedD r q, hv⟩) := by
        change Nat.Coprime q.p (Nat.gcd 4 (q.card ^ r + 1))
        have h1 := coprime_prime_pow_add_one q.prime_p (prime_dvd_qcard q) (by omega : 1 ≤ r)
        exact h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hleg := legendre_of_qcard_pow ⟨.twistedD r q, hv⟩ q (r * (r - 1))
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) hcop
      have h12 : 12 ≤ r * (r - 1) := by
        have : 3 ≤ r - 1 := by omega
        nlinarith
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 12 * q.exponent ≤ (q.p - 1) * (r * (r - 1) * q.exponent) := by
        have h2 : 12 * q.exponent ≤ r * (r - 1) * q.exponent := Nat.mul_le_mul_right _ h12
        nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_twistedD]
      have hgcd4 : Nat.gcd 4 (q.card ^ r + 1) ≤ 4 := Nat.gcd_le_left _ (by decide)
      have h3 : 3 * (Nat.gcd 4 (q.card ^ r + 1) * (2 * q.exponent)) ≤ 24 * q.exponent := by
        have := Nat.mul_le_mul_right (6 * q.exponent) hgcd4
        linarith
      omega
    | E6 q =>
      have hcop : Nat.Coprime q.p (TauCeti.ValidLieTypeIndex.centerOrder ⟨.E6 q, hv⟩) := by
        change Nat.Coprime q.p (Nat.gcd 3 (q.card - 1))
        have h1 := coprime_prime_pow_sub_one q.prime_p (prime_dvd_qcard q)
          q.isPrimePow_card.pos (show 1 ≤ 1 by decide)
        simpa using h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hleg := legendre_of_qcard_pow ⟨.E6 q, hv⟩ q 36 (dvd_mul_right _ _) hcop
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 36 * q.exponent ≤ (q.p - 1) * (36 * q.exponent) := by nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_E6]
      have hgcd3 : Nat.gcd 3 (q.card - 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
      have h3 : 3 * (Nat.gcd 3 (q.card - 1) * (2 * q.exponent)) ≤ 18 * q.exponent := by
        have := Nat.mul_le_mul_right (6 * q.exponent) hgcd3
        linarith
      omega
    | twistedE6 q =>
      have hcop : Nat.Coprime q.p (TauCeti.ValidLieTypeIndex.centerOrder ⟨.twistedE6 q, hv⟩) := by
        change Nat.Coprime q.p (Nat.gcd 3 (q.card + 1))
        have h1 := coprime_prime_pow_add_one q.prime_p (prime_dvd_qcard q) (show 1 ≤ 1 by decide)
        simpa using h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hleg := legendre_of_qcard_pow ⟨.twistedE6 q, hv⟩ q 36 (dvd_mul_right _ _) hcop
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 36 * q.exponent ≤ (q.p - 1) * (36 * q.exponent) := by nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_twistedE6]
      have hgcd3 : Nat.gcd 3 (q.card + 1) ≤ 3 := Nat.gcd_le_left _ (by decide)
      have h3 : 3 * (Nat.gcd 3 (q.card + 1) * (2 * q.exponent)) ≤ 18 * q.exponent := by
        have := Nat.mul_le_mul_right (6 * q.exponent) hgcd3
        linarith
      omega
    | E7 q =>
      have hcop : Nat.Coprime q.p (TauCeti.ValidLieTypeIndex.centerOrder ⟨.E7 q, hv⟩) := by
        change Nat.Coprime q.p (Nat.gcd 2 (q.card - 1))
        have h1 := coprime_prime_pow_sub_one q.prime_p (prime_dvd_qcard q)
          q.isPrimePow_card.pos (show 1 ≤ 1 by decide)
        simpa using h1.coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hleg := legendre_of_qcard_pow ⟨.E7 q, hv⟩ q 63 (dvd_mul_right _ _) hcop
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 63 * q.exponent ≤ (q.p - 1) * (63 * q.exponent) := by nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_E7]
      have hgcd2 : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ (by decide)
      have h3 : 3 * (Nat.gcd 2 (q.card - 1) * q.exponent) ≤ 6 * q.exponent := by
        have := Nat.mul_le_mul_right (3 * q.exponent) hgcd2
        linarith
      omega
    | E8 q =>
      have hleg := legendre_of_qcard_pow ⟨.E8 q, hv⟩ q 120 (dvd_mul_right _ _) (by simp)
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 120 * q.exponent ≤ (q.p - 1) * (120 * q.exponent) := by nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_E8]
      omega
    | F4 q =>
      have hleg := legendre_of_qcard_pow ⟨.F4 q, hv⟩ q 24
        (by
          change q.card ^ 24 ∣ q.card ^ 24 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) *
            (q.card ^ 8 - 1) * (q.card ^ 12 - 1)
          exact (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
            (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
        (by simp)
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 24 * q.exponent ≤ (q.p - 1) * (24 * q.exponent) := by nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_F4]
      split_ifs <;> omega
    | G2 q =>
      have hleg := legendre_of_qcard_pow ⟨.G2 q, hv⟩ q 6
        (by
          change q.card ^ 6 ∣ q.card ^ 6 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1)
          exact (dvd_mul_right _ _).trans (dvd_mul_right _ _))
        (by simp)
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 6 * q.exponent ≤ (q.p - 1) * (6 * q.exponent) := by nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_G2]
      split_ifs <;> omega
    | trialityD4 q =>
      have hleg := legendre_of_qcard_pow ⟨.trialityD4 q, hv⟩ q 12
        (by
          change q.card ^ 12 ∣ q.card ^ 12 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) *
            (q.card ^ 8 + q.card ^ 4 + 1)
          exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
        (by simp)
      have hp1 : 1 ≤ q.p - 1 := by have := q.prime_p.two_le; omega
      have h1 : 12 * q.exponent ≤ (q.p - 1) * (12 * q.exponent) := by nlinarith
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_trialityD4]
      omega
    | suzuki m =>
      have hleg := legendre_of_chevalley_pow ⟨.suzuki m, hv⟩ Nat.prime_two
        (e := 2 * (2 * m + 1))
        (by
          change 2 ^ (2 * (2 * m + 1)) ∣ (2 ^ (2 * m + 1)) ^ 2 * _ * _
          rw [mul_comm, pow_mul]
          exact (dvd_mul_right _ _).trans (dvd_mul_right _ _))
        (by simp)
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_suzuki]
      omega
    | reeG2 m =>
      have hleg := legendre_of_chevalley_pow ⟨.reeG2 m, hv⟩ Nat.prime_three
        (e := 3 * (2 * m + 1))
        (by
          change 3 ^ (3 * (2 * m + 1)) ∣ (3 ^ (2 * m + 1)) ^ 3 * _ * _
          rw [mul_comm, pow_mul]
          exact (dvd_mul_right _ _).trans (dvd_mul_right _ _))
        (by simp)
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_reeG2]
      omega
    | reeF4 m =>
      have hleg := legendre_of_chevalley_pow ⟨.reeF4 m, hv⟩ Nat.prime_two
        (e := 12 * (2 * m + 1))
        (by
          change 2 ^ (12 * (2 * m + 1)) ∣ (2 ^ (2 * m + 1)) ^ 12 * _ * _ * _ * _
          rw [mul_comm, pow_mul]
          exact (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
            (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
        (by simp)
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_reeF4]
      omega
    | tits =>
      have hleg := legendre_of_chevalley_pow ⟨.tits, hv⟩ Nat.prime_two (e := 11)
        (by change 2 ^ 11 ∣ 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13; decide) (by simp)
      simp only [expectedOutAutOrder_lie, expectedLieOutDiagOrder_def,
        expectedLieFieldGraphOrder_def,
        TauCeti.LieTypeIndex.centerOrder_tits]
      omega

end PaperLib.GroupTheory.FiniteSimpleGroup
