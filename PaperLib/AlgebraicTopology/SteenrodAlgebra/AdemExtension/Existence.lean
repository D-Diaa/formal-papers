/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.AdemExtension.Basic

/-!
# Explicit Boorman–Epstein and BBBCX Left $\mathcal{A}$-Module Extensions

This module constructs explicit left $\mathcal{A}$-module extensions of the Milnor action of
$\mathcal{A}(2)$ on the $32$-dimensional quotient coalgebra
$\mathcal{B}(2) = \mathcal{A}(2)//E[Q_2]$ (via the Boorman–Epstein transition table
`PaperLib.AlgebraicTopology.beSqB2`) and on the $64$-dimensional sub-Hopf algebra $\mathcal{A}(2)$
(via the lower-triangular BBBCX block action `PaperLib.AlgebraicTopology.bbbcxSqA2`), proving
`PaperLib.AlgebraicTopology.exists_isAdemExtensionB2` and
`PaperLib.AlgebraicTopology.exists_isAdemExtensionA2`. All constructions and theorems are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicTopology.ademRhsTerms`: Adem right-hand-side transition list associated to a
  graded transition list family.
- `PaperLib.AlgebraicTopology.bePairsB2`, `PaperLib.AlgebraicTopology.beTermsB2`,
  `PaperLib.AlgebraicTopology.beAdemRhsB2`, `PaperLib.AlgebraicTopology.beSqB2`: explicit
  Boorman–Epstein $(0, 0, 0, 0, 0)$ transition tables and $\mathbb{F}_2$-linear Steenrod square
  operator family on $\mathcal{B}(2)$.
- `PaperLib.AlgebraicTopology.bbbcxOffDiagPairsB2`,
  `PaperLib.AlgebraicTopology.bbbcxOffTermsB2`, `PaperLib.AlgebraicTopology.bbbcxOffSqB2`,
  `PaperLib.AlgebraicTopology.bbbcxSqA2`, `PaperLib.AlgebraicTopology.bbbcxOffCompB2`,
  `PaperLib.AlgebraicTopology.bbbcxOffAdemRhsB2`: lower-triangular BBBCX off-diagonal block
  tables and $\mathbb{F}_2$-linear Steenrod square operator family on $\mathcal{A}(2)$.

## Main results

- `PaperLib.AlgebraicTopology.sum_ademCoeff_linearMapOfList`: list-transition collapse for mod-$2$
  Adem relation sums.
- `PaperLib.AlgebraicTopology.deg_of_mem_beTermsB2`,
  `PaperLib.AlgebraicTopology.beTermsB2_flatMap_eq_nil_of_ge_seventeen`,
  `PaperLib.AlgebraicTopology.beAdemRhsB2_eq_nil_of_ge_seventeen`,
  `PaperLib.AlgebraicTopology.sum_ademCoeff_beSqB2_eq_linearMapOfList`,
  `PaperLib.AlgebraicTopology.instIsAdemExtensionB2BeSqB2`,
  `PaperLib.AlgebraicTopology.exists_isAdemExtensionB2`,
  `PaperLib.AlgebraicTopology.beSqB2_ne_zero`: degree-shift laws, Adem collapse, left
  $\mathcal{A}$-module extension instance, existence, and non-vanishing on $\mathcal{B}(2)$.
- `PaperLib.AlgebraicTopology.deg_of_mem_bbbcxOffTermsB2`,
  `PaperLib.AlgebraicTopology.bbbcxOffCompB2_eq_nil_of_ge_twenty_four`,
  `PaperLib.AlgebraicTopology.bbbcxOffAdemRhsB2_eq_nil_of_ge_twenty_four`,
  `PaperLib.AlgebraicTopology.sum_ademCoeff_bbbcxOffCompB2_eq_linearMapOfList`,
  `PaperLib.AlgebraicTopology.coeffQ2_comp_milnorSqA2_comp_embedB2`,
  `PaperLib.AlgebraicTopology.instIsAdemExtensionA2BbbcxSqA2`,
  `PaperLib.AlgebraicTopology.exists_isAdemExtensionA2`,
  `PaperLib.AlgebraicTopology.bbbcxSqA2_ne_zero`: off-diagonal degree shifts, $Q_2$-component
  agreement for $k \le 7$, Adem collapse, left $\mathcal{A}$-module extension instance, existence,
  and non-vanishing on $\mathcal{A}(2)$.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Section 4.L, ISBN 0-521-79540-0, Zbl 1044.55001.
* J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Natl. Acad. Sci.
  U.S.A. 38 (1952), 720–726.
* J. W. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), no. 1, 150–171.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50,
  Princeton University Press, 1962, Ch. I–II.
* H. R. Margolis, *Spectra and the Steenrod Algebra: Modules over the Steenrod Algebra and the
  Adams Spectral Sequence*, North-Holland Mathematical Library 29, North-Holland, 1983, Ch. 15–16.

## Tags

Steenrod algebra, Adem relations, Milnor basis, module extension, Boorman–Epstein, BBBCX
-/

public section

open AlgebraicTopology

namespace PaperLib.AlgebraicTopology

/-! ### Explicit Boorman–Epstein and BBBCX left $\mathcal{A}$-module extensions -/

section AdemExistence

/-- Adem right-hand-side transition list associated to a graded list-transition family
`terms : ℕ → ι → List ι`. -/
@[expose]
def ademRhsTerms {ι : Type*} (terms : ℕ → ι → List ι) (a b : ℕ) (r : ι) : List ι :=
  (List.range (a / 2 + 1)).flatMap fun j ↦
    if (b - 1 - j).choose (a - 2 * j) % 2 = 1 then
      (terms j r).flatMap (terms (a + b - j))
    else []

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.ademRhsTerms`. -/
theorem ademRhsTerms_def {ι : Type*} (terms : ℕ → ι → List ι) (a b : ℕ) (r : ι) :
    ademRhsTerms terms a b r =
      (List.range (a / 2 + 1)).flatMap fun j ↦
        if (b - 1 - j).choose (a - 2 * j) % 2 = 1 then
          (terms j r).flatMap (terms (a + b - j))
        else [] := rfl

private theorem sum_ademCoeff_linearMapOfList_aux {I : Type} [Fintype I] [DecidableEq I]
    (term : ℕ → I → List I) (a b : ℕ) :
    (∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • linearMapOfList (term j)) =
      linearMapOfList fun r ↦
        (List.range (a / 2 + 1)).flatMap fun j ↦
          if (b - 1 - j).choose (a - 2 * j) % 2 = 1 then term j r else [] := by
  generalize a / 2 + 1 = m
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, List.range_zero, List.flatMap_nil]
    exact linearMapOfList_zero.symm
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, linearMapOfList_smul, linearMapOfList_add]
    congr 1; funext r
    simp only [List.flatMap_append, List.flatMap_singleton, ademCoeff_eq_one_iff]

/-- Any Adem sum of compositions of list-induced $\mathbb{F}_2$-linear maps collapses to a single
`AlgebraicTopology.linearMapOfList` evaluation on
`PaperLib.AlgebraicTopology.ademRhsTerms`. -/
theorem sum_ademCoeff_linearMapOfList {I : Type} [Fintype I] [DecidableEq I]
    (terms : ℕ → I → List I) (a b : ℕ) :
    (∑ j ∈ Finset.range (a / 2 + 1),
      ademCoeff a b j •
        (linearMapOfList (terms (a + b - j)) ∘ₗ linearMapOfList (terms j))) =
      linearMapOfList (ademRhsTerms terms a b) := by
  simp_rw [linearMapOfList_comp]
  exact sum_ademCoeff_linearMapOfList_aux (fun j r ↦ (terms j r).flatMap (terms (a + b - j))) a b

/-- Explicit Milnor basis transition pairs for $s_8, \dots, s_{15}$ in the Boorman–Epstein
$(0, 0, 0, 0, 0)$ left $\mathcal{A}$-action on $\mathcal{B}(2)$. -/
@[expose]
def bePairsB2 : ℕ → List (MilnorBasisB2 × MilnorBasisB2)
  | 8 => [((1, 0), (6, 1)), ((2, 0), (4, 2)), ((3, 0), (2, 3)), ((3, 0), (5, 2)),
      ((2, 1), (4, 3)), ((6, 0), (5, 3)), ((3, 1), (5, 3)), ((7, 0), (6, 3)), ((1, 2), (6, 3))]
  | 9 => [((1, 0), (7, 1)), ((1, 2), (7, 3)), ((2, 0), (5, 2)), ((2, 1), (5, 3)),
      ((3, 0), (3, 3)), ((7, 0), (7, 3))]
  | 10 => [((0, 0), (7, 1)), ((0, 2), (7, 3)), ((2, 0), (6, 2)), ((2, 1), (6, 3)),
      ((3, 0), (4, 3)), ((3, 0), (7, 2)), ((3, 1), (7, 3))]
  | 11 => [((2, 0), (7, 2)), ((2, 1), (7, 3)), ((3, 0), (5, 3))]
  | 12 => [((0, 0), (6, 2)), ((0, 1), (6, 3)), ((1, 0), (7, 2)), ((1, 1), (7, 3)),
      ((2, 0), (5, 3)), ((3, 0), (6, 3)), ((4, 0), (7, 3))]
  | 13 => [((0, 0), (7, 2)), ((0, 1), (7, 3)), ((3, 0), (7, 3))]
  | 14 => [((0, 0), (5, 3)), ((1, 0), (6, 3))]
  | 15 => [((1, 0), (7, 3))]
  | _ => []

/-- The Boorman–Epstein transition pair table `PaperLib.AlgebraicTopology.bePairsB2` is empty in
degree $k \ge 16$. -/
@[simp, grind =]
theorem bePairsB2_eq_nil_of_ge_sixteen {k : ℕ} (hk : 16 ≤ k) : bePairsB2 k = [] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Transition list function for the Boorman–Epstein $(0, 0, 0, 0, 0)$ left $\mathcal{A}$-action on
$\mathcal{B}(2)$. -/
@[expose]
def beTermsB2 (k : ℕ) (r : MilnorBasisB2) : List MilnorBasisB2 :=
  if k < 8 then milnorSqTermsB2Direct k r else lookupPairsB2 (bePairsB2 k) r

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.beTermsB2`. -/
theorem beTermsB2_def (k : ℕ) (r : MilnorBasisB2) :
    beTermsB2 k r =
      if k < 8 then milnorSqTermsB2Direct k r else lookupPairsB2 (bePairsB2 k) r := rfl

/-- For $k < 8$, `PaperLib.AlgebraicTopology.beTermsB2` reduces to `milnorSqTermsB2Direct`. -/
@[simp, grind =]
theorem beTermsB2_of_lt_eight {k : ℕ} (hk : k < 8) (r : MilnorBasisB2) :
    beTermsB2 k r = milnorSqTermsB2Direct k r := by
  simp [beTermsB2, hk]

private theorem deg_of_mem_bePairsB2_aux (kFin : Fin 16) (r s : MilnorBasisB2)
    (hs : s ∈ lookupPairsB2 (bePairsB2 kFin.val) r) : s.deg = r.deg + kFin.val := by
  have hall : ((List.range 16).all fun k ↦
      allMilnorBasisB2.all fun r ↦
        (lookupPairsB2 (bePairsB2 k) r).all fun s ↦ decide (s.deg = r.deg + k)) = true := by
    decide
  have hk := List.all_eq_true.mp hall kFin.val (List.mem_range.mpr kFin.isLt)
  have hr := List.all_eq_true.mp hk r (mem_allMilnorBasisB2 r)
  exact of_decide_eq_true (List.all_eq_true.mp hr s hs)

/-- Every target $s$ in `PaperLib.AlgebraicTopology.beTermsB2` at $(k, r)$ has topological degree
$\deg r + k$. -/
theorem deg_of_mem_beTermsB2 {k : ℕ} {r s : MilnorBasisB2} (hs : s ∈ beTermsB2 k r) :
    s.deg = r.deg + k := by
  rw [beTermsB2_def] at hs
  split_ifs at hs with hk8
  · exact deg_of_mem_milnorSqTermsB2Direct hs
  · by_cases hk16 : k < 16
    · exact deg_of_mem_bePairsB2_aux ⟨k, hk16⟩ r s hs
    · rw [bePairsB2_eq_nil_of_ge_sixteen (by omega), lookupPairsB2_nil] at hs
      nomatch hs

/-- Composing `PaperLib.AlgebraicTopology.beTermsB2` in degrees $b$ and $a$ yields the empty list
whenever $a + b \ge 17$. -/
@[simp]
theorem beTermsB2_flatMap_eq_nil_of_ge_seventeen {a b : ℕ} (hab : 17 ≤ a + b)
    (r : MilnorBasisB2) : (beTermsB2 b r).flatMap (beTermsB2 a) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨t, ht, hs⟩
  have ht_deg := deg_of_mem_beTermsB2 ht
  have hs_deg := deg_of_mem_beTermsB2 hs
  have hs_le := MilnorBasisB2.deg_le_sixteen s
  omega

/-- Adem relation right-hand-side transition list for `PaperLib.AlgebraicTopology.beTermsB2` on
$\mathcal{B}(2)$. -/
@[expose]
def beAdemRhsB2 (a b : ℕ) (r : MilnorBasisB2) : List MilnorBasisB2 :=
  ademRhsTerms beTermsB2 a b r

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.beAdemRhsB2`. -/
theorem beAdemRhsB2_def (a b : ℕ) (r : MilnorBasisB2) :
    beAdemRhsB2 a b r = ademRhsTerms beTermsB2 a b r := rfl

/-- The Adem right-hand-side list `PaperLib.AlgebraicTopology.beAdemRhsB2` at $(a, b, r)$ vanishes
whenever $a + b \ge 17$. -/
@[simp, grind =]
theorem beAdemRhsB2_eq_nil_of_ge_seventeen {a b : ℕ} (hab : 17 ≤ a + b) (r : MilnorBasisB2) :
    beAdemRhsB2 a b r = [] := by
  rw [beAdemRhsB2, ademRhsTerms, List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨j, hj, hs⟩
  rw [List.mem_range] at hj
  split_ifs at hs with hodd
  · rw [beTermsB2_flatMap_eq_nil_of_ge_seventeen (by omega)] at hs; nomatch hs
  · nomatch hs

private theorem be_adem_chunk (aLo aHi : ℕ) {a b : ℕ}
    (haLo : aLo ≤ a) (haHi : a < aHi) (ha0 : 0 < a) (hab : a < 2 * b) (hab16 : a + b ≤ 16)
    (r s : MilnorBasisB2)
    (hs : s ∈ (beTermsB2 b r).flatMap (beTermsB2 a) ++ beAdemRhsB2 a b r)
    (hall : ((ademPairs aLo aHi 0 16 16).all fun p ↦
      allMilnorBasisB2.all fun r ↦
        ((beTermsB2 p.2 r).flatMap (beTermsB2 p.1) ++ beAdemRhsB2 p.1 p.2 r).all fun s ↦
          listOddCount ((beTermsB2 p.2 r).flatMap (beTermsB2 p.1)) s ==
            listOddCount (beAdemRhsB2 p.1 p.2 r) s) = true) :
    vecOfList ((beTermsB2 b r).flatMap (beTermsB2 a)) s = vecOfList (beAdemRhsB2 a b r) s :=
  vecOfList_eq_of_oddCount_all (ademPairs aLo aHi 0 16 16)
    (fun a b r ↦ (beTermsB2 b r).flatMap (beTermsB2 a)) beAdemRhsB2
    (mem_ademPairs haLo haHi (Nat.zero_le _) (by omega) ha0 hab hab16) r s hs hall

private theorem be_adem_lo_aux {a b : ℕ} (ha0 : 0 < a) (ha4 : a < 4) (hab : a < 2 * b)
    (hab16 : a + b ≤ 16) (r s : MilnorBasisB2)
    (hs : s ∈ (beTermsB2 b r).flatMap (beTermsB2 a) ++ beAdemRhsB2 a b r) :
    vecOfList ((beTermsB2 b r).flatMap (beTermsB2 a)) s = vecOfList (beAdemRhsB2 a b r) s := by
  by_cases ha2 : a < 2
  · exact be_adem_chunk 1 2 (by omega) ha2 ha0 hab hab16 r s hs (by decide)
  · by_cases ha3 : a < 3
    · exact be_adem_chunk 2 3 (by omega) ha3 ha0 hab hab16 r s hs (by decide)
    · exact be_adem_chunk 3 4 (by omega) ha4 ha0 hab hab16 r s hs (by decide)

private theorem be_adem_hi_aux {a b : ℕ} (ha4 : 4 ≤ a) (hab : a < 2 * b) (hab16 : a + b ≤ 16)
    (r s : MilnorBasisB2)
    (hs : s ∈ (beTermsB2 b r).flatMap (beTermsB2 a) ++ beAdemRhsB2 a b r) :
    vecOfList ((beTermsB2 b r).flatMap (beTermsB2 a)) s = vecOfList (beAdemRhsB2 a b r) s := by
  by_cases ha6 : a < 6
  · exact be_adem_chunk 4 6 ha4 ha6 (by omega) hab hab16 r s hs (by decide)
  · by_cases ha8 : a < 8
    · exact be_adem_chunk 6 8 (by omega) ha8 (by omega) hab hab16 r s hs (by decide)
    · exact be_adem_chunk 8 16 (by omega) (by omega) (by omega) hab hab16 r s hs (by decide)

/-- The Boorman–Epstein $(0, 0, 0, 0, 0)$ $\mathbb{F}_2$-linear Steenrod square operator family on
$\mathcal{B}(2)$. -/
@[expose]
def beSqB2 (k : ℕ) : SteenrodB2 →ₗ[ZMod 2] SteenrodB2 :=
  linearMapOfList (beTermsB2 k)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.beSqB2`. -/
theorem beSqB2_def (k : ℕ) : beSqB2 k = linearMapOfList (beTermsB2 k) := rfl

/-- Evaluating `PaperLib.AlgebraicTopology.beSqB2` on a Milnor basis vector `basisB2 r` gives
`vecOfList (beTermsB2 k r)`. -/
@[simp, grind =]
theorem beSqB2_basisB2 (k : ℕ) (r : MilnorBasisB2) :
    beSqB2 k (basisB2 r) = vecOfList (beTermsB2 k r) :=
  linearMapOfList_basisVec (beTermsB2 k) r

/-- Rewrites the Adem sum of `PaperLib.AlgebraicTopology.beSqB2` via
`AlgebraicTopology.linearMapOfList` and `PaperLib.AlgebraicTopology.beAdemRhsB2`. -/
theorem sum_ademCoeff_beSqB2_eq_linearMapOfList (a b : ℕ) :
    (∑ j ∈ Finset.range (a / 2 + 1),
      ademCoeff a b j • (beSqB2 (a + b - j) ∘ₗ beSqB2 j)) =
      linearMapOfList (beAdemRhsB2 a b) :=
  sum_ademCoeff_linearMapOfList beTermsB2 a b

/-- The Boorman–Epstein operator family `PaperLib.AlgebraicTopology.beSqB2` is a left
$\mathcal{A}$-module extension on $\mathcal{B}(2)$ extending $\mathcal{A}(2)$. -/
scoped instance instIsAdemExtensionB2BeSqB2 : IsAdemExtensionB2 beSqB2 where
  sq_deg k r s hne := by
    rw [beSqB2_basisB2]
    exact vecOfList_apply_eq_zero_of_not_mem fun hs ↦ hne (deg_of_mem_beTermsB2 hs)
  sq_milnor k hk := by
    have hk8 : k < 8 := by omega
    have heq : beTermsB2 k = milnorSqTermsB2Direct k := funext fun r ↦ by simp [beTermsB2, hk8]
    rw [beSqB2_def, milnorSqB2_def, heq, linearMapOfList_milnorSqTermsB2_eq_direct hk8]
  sq_adem a b ha hab := by
    rw [sum_ademCoeff_beSqB2_eq_linearMapOfList, beSqB2_def, beSqB2_def,
      linearMapOfList_comp, linearMapOfList_eq_iff]
    intro r s hs
    by_cases hab16 : a + b ≤ 16
    · by_cases ha4 : a < 4
      · exact be_adem_lo_aux ha ha4 hab hab16 r s hs
      · exact be_adem_hi_aux (Nat.le_of_not_lt ha4) hab hab16 r s hs
    · rw [beTermsB2_flatMap_eq_nil_of_ge_seventeen (by omega),
        beAdemRhsB2_eq_nil_of_ge_seventeen (by omega)] at hs
      nomatch hs

/-- Non-vacuity witness: there exists a left $\mathcal{A}$-module extension on $\mathcal{B}(2)$
extending the left Milnor action of $\mathcal{A}(2)$. -/
theorem exists_isAdemExtensionB2 :
    ∃ sq : ℕ → (SteenrodB2 →ₗ[ZMod 2] SteenrodB2), IsAdemExtensionB2 sq :=
  ⟨beSqB2, instIsAdemExtensionB2BeSqB2⟩

/-- The Boorman–Epstein operator family `PaperLib.AlgebraicTopology.beSqB2` is nonzero. -/
theorem beSqB2_ne_zero : beSqB2 ≠ 0 :=
  fun h ↦ not_isAdemExtensionB2_zero (h ▸ instIsAdemExtensionB2BeSqB2)

/-- Explicit Milnor basis transition pairs on $\mathcal{B}(2)$ for the lower-left
$(r_3 = 0 \to s_3 = 1)$ block of the BBBCX $(0, \dots, 0)$ action on $\mathcal{A}(2)$. -/
@[expose]
def bbbcxOffDiagPairsB2 : ℕ → List (MilnorBasisB2 × MilnorBasisB2)
  | 4 => [((0, 1), (0, 0)), ((0, 2), (0, 1)), ((0, 3), (0, 2)), ((1, 1), (1, 0)), ((1, 2), (1, 1)),
      ((1, 3), (1, 2)), ((2, 1), (2, 0)), ((2, 2), (2, 1)), ((2, 3), (2, 2)), ((3, 1), (3, 0)),
      ((3, 2), (3, 1)), ((3, 3), (3, 2)), ((4, 1), (4, 0)), ((4, 2), (4, 1)), ((4, 3), (4, 2)),
      ((5, 1), (5, 0)), ((5, 2), (5, 1)), ((5, 3), (5, 2)), ((6, 1), (6, 0)), ((6, 2), (6, 1)),
      ((6, 3), (6, 2)), ((7, 1), (7, 0)), ((7, 2), (7, 1)), ((7, 3), (7, 2))]
  | 5 => [((0, 1), (1, 0)), ((0, 2), (1, 1)), ((0, 3), (1, 2)), ((2, 1), (3, 0)), ((2, 2), (3, 1)),
      ((2, 3), (3, 2)), ((4, 1), (5, 0)), ((4, 2), (5, 1)), ((4, 3), (5, 2)), ((6, 1), (7, 0)),
      ((6, 2), (7, 1)), ((6, 3), (7, 2))]
  | 6 => [((0, 1), (2, 0)), ((0, 2), (2, 1)), ((0, 3), (2, 2)), ((1, 1), (0, 1)), ((1, 1), (3, 0)),
      ((1, 2), (3, 1)), ((1, 3), (0, 3)), ((1, 3), (3, 2)), ((2, 1), (1, 1)), ((2, 3), (1, 3)),
      ((3, 1), (2, 1)), ((3, 3), (2, 3)), ((4, 1), (3, 1)), ((4, 1), (6, 0)), ((4, 2), (6, 1)),
      ((4, 3), (3, 3)), ((4, 3), (6, 2)), ((5, 1), (4, 1)), ((5, 1), (7, 0)), ((5, 2), (7, 1)),
      ((5, 3), (4, 3)), ((5, 3), (7, 2)), ((6, 1), (5, 1)), ((6, 3), (5, 3)), ((7, 1), (6, 1)),
      ((7, 3), (6, 3))]
  | 7 => [((0, 1), (3, 0)), ((0, 2), (3, 1)), ((0, 3), (3, 2)), ((1, 1), (1, 1)), ((1, 3), (1, 3)),
      ((3, 1), (3, 1)), ((3, 3), (3, 3)), ((4, 1), (7, 0)), ((4, 2), (7, 1)), ((4, 3), (7, 2)),
      ((5, 1), (5, 1)), ((5, 3), (5, 3)), ((7, 1), (7, 1)), ((7, 3), (7, 3))]
  | 8 => [((0, 1), (4, 0)), ((0, 2), (4, 1)), ((0, 2), (7, 0)), ((0, 3), (4, 2)), ((0, 3), (7, 1)),
      ((1, 1), (2, 1)), ((1, 1), (5, 0)), ((1, 2), (5, 1)), ((1, 3), (2, 3)), ((1, 3), (5, 2)),
      ((2, 1), (0, 2)), ((2, 1), (3, 1)), ((2, 1), (6, 0)), ((2, 2), (0, 3)), ((2, 3), (3, 3)),
      ((2, 3), (6, 2)), ((3, 1), (1, 2)), ((3, 1), (7, 0)), ((3, 2), (1, 3)), ((3, 3), (7, 2)),
      ((4, 0), (2, 1)), ((4, 0), (5, 0)), ((4, 1), (2, 2)), ((4, 1), (5, 1)), ((4, 2), (2, 3)),
      ((5, 0), (3, 1)), ((5, 1), (3, 2)), ((5, 1), (6, 1)), ((5, 2), (3, 3)), ((5, 3), (6, 3)),
      ((6, 0), (4, 1)), ((6, 0), (7, 0)), ((6, 1), (4, 2)), ((6, 2), (4, 3)), ((6, 3), (7, 3)),
      ((7, 0), (5, 1)), ((7, 1), (5, 2)), ((7, 2), (5, 3))]
  | 9 => [((0, 1), (5, 0)), ((0, 2), (5, 1)), ((0, 3), (5, 2)), ((1, 1), (3, 1)), ((1, 3), (3, 3)),
      ((2, 1), (1, 2)), ((2, 1), (7, 0)), ((2, 2), (1, 3)), ((2, 3), (7, 2)), ((4, 0), (3, 1)),
      ((4, 1), (3, 2)), ((4, 2), (3, 3)), ((5, 1), (7, 1)), ((5, 3), (7, 3)), ((6, 0), (5, 1)),
      ((6, 1), (5, 2)), ((6, 2), (5, 3))]
  | 10 => [((0, 1), (6, 0)), ((0, 3), (6, 2)), ((1, 1), (4, 1)), ((1, 1), (7, 0)), ((1, 2), (7, 1)),
      ((1, 3), (4, 3)), ((1, 3), (7, 2)), ((2, 1), (2, 2)), ((2, 1), (5, 1)), ((2, 2), (2, 3)),
      ((2, 3), (5, 3)), ((3, 1), (0, 3)), ((3, 1), (3, 2)), ((3, 1), (6, 1)), ((3, 2), (3, 3)),
      ((3, 3), (6, 3)), ((4, 0), (4, 1)), ((4, 0), (7, 0)), ((4, 1), (1, 3)), ((4, 3), (7, 3)),
      ((5, 1), (2, 3)), ((6, 1), (3, 3)), ((6, 1), (6, 2)), ((6, 2), (6, 3)), ((7, 0), (7, 1)),
      ((7, 1), (4, 3)), ((7, 1), (7, 2)), ((7, 2), (7, 3))]
  | 11 => [((0, 1), (7, 0)), ((0, 3), (7, 2)), ((1, 1), (5, 1)), ((1, 3), (5, 3)), ((2, 1), (3, 2)),
      ((2, 2), (3, 3)), ((3, 1), (1, 3)), ((3, 1), (7, 1)), ((3, 3), (7, 3)), ((4, 0), (5, 1)),
      ((5, 1), (3, 3)), ((6, 1), (7, 2)), ((6, 2), (7, 3)), ((7, 1), (5, 3))]
  | 12 => [((0, 2), (5, 2)), ((0, 3), (5, 3)), ((1, 1), (6, 1)), ((1, 3), (6, 3)), ((2, 0), (7, 0)),
      ((2, 1), (4, 2)), ((2, 1), (7, 1)), ((2, 2), (7, 2)), ((2, 3), (7, 3)), ((3, 1), (2, 3)),
      ((3, 1), (5, 2)), ((4, 0), (6, 1)), ((4, 2), (6, 3)), ((5, 2), (7, 3)), ((6, 1), (5, 3)),
      ((7, 1), (6, 3))]
  | 13 => [((1, 1), (7, 1)), ((1, 3), (7, 3)), ((2, 1), (5, 2)), ((3, 1), (3, 3)), ((4, 0), (7, 1)),
      ((4, 2), (7, 3)), ((7, 1), (7, 3))]
  | 14 => [((0, 1), (7, 1)), ((0, 2), (4, 3)), ((0, 2), (7, 2)), ((2, 0), (6, 1)), ((2, 1), (6, 2)),
      ((2, 2), (6, 3)), ((3, 1), (4, 3)), ((3, 1), (7, 2))]
  | 15 => [((0, 2), (5, 3)), ((2, 0), (7, 1)), ((2, 1), (7, 2)), ((2, 2), (7, 3)), ((3, 1), (5, 3))]
  | 16 => [((0, 1), (6, 2)), ((0, 2), (6, 3)), ((1, 1), (7, 2)), ((2, 0), (5, 2)), ((3, 1), (6, 3)),
      ((4, 0), (7, 2))]
  | 17 => [((0, 1), (7, 2)), ((0, 2), (7, 3)), ((3, 1), (7, 3))]
  | 18 => [((0, 1), (5, 3)), ((1, 1), (6, 3)), ((2, 0), (4, 3)), ((2, 0), (7, 2)), ((2, 1), (7, 3)),
      ((4, 0), (6, 3))]
  | 19 => [((1, 1), (7, 3)), ((2, 0), (5, 3)), ((4, 0), (7, 3))]
  | 20 => [((0, 0), (4, 3)), ((0, 0), (7, 2)), ((0, 1), (7, 3)), ((1, 0), (5, 3)), ((3, 0), (7, 3))]
  | 21 => [((0, 0), (5, 3))]
  | 22 => [((1, 0), (7, 3))]
  | _ => []

/-- The off-diagonal transition table `PaperLib.AlgebraicTopology.bbbcxOffDiagPairsB2` is empty in
degree $k \ge 23$. -/
@[simp, grind =]
theorem bbbcxOffDiagPairsB2_eq_nil_of_ge_twenty_three {k : ℕ} (hk : 23 ≤ k) :
    bbbcxOffDiagPairsB2 k = [] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Transition list function on $\mathcal{B}(2)$ for the lower-left $(r_3 = 0 \to s_3 = 1)$ block
of the BBBCX $(0, \dots, 0)$ left $\mathcal{A}$-action on $\mathcal{A}(2)$. -/
@[expose]
def bbbcxOffTermsB2 (k : ℕ) (r : MilnorBasisB2) : List MilnorBasisB2 :=
  lookupPairsB2 (bbbcxOffDiagPairsB2 k) r

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bbbcxOffTermsB2`. -/
theorem bbbcxOffTermsB2_def (k : ℕ) (r : MilnorBasisB2) :
    bbbcxOffTermsB2 k r = lookupPairsB2 (bbbcxOffDiagPairsB2 k) r := rfl

/-- The lower-left $(r_3 = 0 \to s_3 = 1)$ linear operator $\mathcal{B}(2) \to \mathcal{B}(2)$ for
the BBBCX $(0, \dots, 0)$ left $\mathcal{A}$-action on $\mathcal{A}(2)$. -/
@[expose]
def bbbcxOffSqB2 (k : ℕ) : SteenrodB2 →ₗ[ZMod 2] SteenrodB2 :=
  linearMapOfList (bbbcxOffTermsB2 k)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bbbcxOffSqB2`. -/
theorem bbbcxOffSqB2_def (k : ℕ) : bbbcxOffSqB2 k = linearMapOfList (bbbcxOffTermsB2 k) := rfl

/-- Evaluating `PaperLib.AlgebraicTopology.bbbcxOffSqB2` on a Milnor basis vector `basisB2 r`
gives `vecOfList (bbbcxOffTermsB2 k r)`. -/
@[simp, grind =]
theorem bbbcxOffSqB2_basisB2 (k : ℕ) (r : MilnorBasisB2) :
    bbbcxOffSqB2 k (basisB2 r) = vecOfList (bbbcxOffTermsB2 k r) :=
  linearMapOfList_basisVec (bbbcxOffTermsB2 k) r

/-- The BBBCX $(0, \dots, 0)$ $\mathbb{F}_2$-linear Steenrod square operator family on
$\mathcal{A}(2)$. -/
@[expose]
def bbbcxSqA2 (k : ℕ) : SteenrodA2 →ₗ[ZMod 2] SteenrodA2 :=
  blockLinearMapA2 (beSqB2 k) (bbbcxOffSqB2 k)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bbbcxSqA2`. -/
theorem bbbcxSqA2_def (k : ℕ) :
    bbbcxSqA2 k = blockLinearMapA2 (beSqB2 k) (bbbcxOffSqB2 k) := rfl

private theorem deg_of_mem_bbbcxOffDiagPairsB2_aux (kFin : Fin 24) (r s : MilnorBasisB2)
    (hs : s ∈ lookupPairsB2 (bbbcxOffDiagPairsB2 kFin.val) r) :
    s.deg + 7 = r.deg + kFin.val := by
  have hall : ((List.range 24).all fun k ↦
      allMilnorBasisB2.all fun r ↦
        (lookupPairsB2 (bbbcxOffDiagPairsB2 k) r).all fun s ↦
          decide (s.deg + 7 = r.deg + k)) = true := by
    decide
  have hk := List.all_eq_true.mp hall kFin.val (List.mem_range.mpr kFin.isLt)
  have hr := List.all_eq_true.mp hk r (mem_allMilnorBasisB2 r)
  exact of_decide_eq_true (List.all_eq_true.mp hr s hs)

/-- Every target $s$ in `PaperLib.AlgebraicTopology.bbbcxOffTermsB2` at $(k, r)$ satisfies
$\deg s + 7 = \deg r + k$. -/
theorem deg_of_mem_bbbcxOffTermsB2 {k : ℕ} {r s : MilnorBasisB2} (hs : s ∈ bbbcxOffTermsB2 k r) :
    s.deg + 7 = r.deg + k := by
  rw [bbbcxOffTermsB2_def] at hs
  by_cases hk24 : k < 24
  · exact deg_of_mem_bbbcxOffDiagPairsB2_aux ⟨k, hk24⟩ r s hs
  · rw [bbbcxOffDiagPairsB2_eq_nil_of_ge_twenty_three (by omega), lookupPairsB2_nil] at hs
    nomatch hs

/-- Combined transition list for the lower-left block of $s_a \circ s_b$ in the BBBCX action on
$\mathcal{A}(2)$. -/
@[expose]
def bbbcxOffCompB2 (a b : ℕ) (r : MilnorBasisB2) : List MilnorBasisB2 :=
  (beTermsB2 b r).flatMap (bbbcxOffTermsB2 a) ++ (bbbcxOffTermsB2 b r).flatMap (beTermsB2 a)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bbbcxOffCompB2`. -/
theorem bbbcxOffCompB2_def (a b : ℕ) (r : MilnorBasisB2) :
    bbbcxOffCompB2 a b r =
      (beTermsB2 b r).flatMap (bbbcxOffTermsB2 a) ++
        (bbbcxOffTermsB2 b r).flatMap (beTermsB2 a) := rfl

/-- The off-diagonal composite list `PaperLib.AlgebraicTopology.bbbcxOffCompB2` at $(a, b, r)$ is
empty when $a + b \ge 24$. -/
@[simp, grind =]
theorem bbbcxOffCompB2_eq_nil_of_ge_twenty_four {a b : ℕ} (hab : 24 ≤ a + b) (r : MilnorBasisB2) :
    bbbcxOffCompB2 a b r = [] := by
  rw [bbbcxOffCompB2, List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap] at hs
  rcases hs with ⟨t, ht, hs⟩ | ⟨t, ht, hs⟩
  · have ht_deg := deg_of_mem_beTermsB2 ht
    have hs_deg := deg_of_mem_bbbcxOffTermsB2 hs
    have hs_le := MilnorBasisB2.deg_le_sixteen s
    omega
  · have ht_deg := deg_of_mem_bbbcxOffTermsB2 ht
    have hs_deg := deg_of_mem_beTermsB2 hs
    have hs_le := MilnorBasisB2.deg_le_sixteen s
    omega

/-- Adem relation right-hand-side transition list for the lower-left block
`PaperLib.AlgebraicTopology.bbbcxOffCompB2`. -/
@[expose]
def bbbcxOffAdemRhsB2 (a b : ℕ) (r : MilnorBasisB2) : List MilnorBasisB2 :=
  (List.range (a / 2 + 1)).flatMap fun j ↦
    if (b - 1 - j).choose (a - 2 * j) % 2 = 1 then bbbcxOffCompB2 (a + b - j) j r else []

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.bbbcxOffAdemRhsB2`. -/
theorem bbbcxOffAdemRhsB2_def (a b : ℕ) (r : MilnorBasisB2) :
    bbbcxOffAdemRhsB2 a b r =
      (List.range (a / 2 + 1)).flatMap fun j ↦
        if (b - 1 - j).choose (a - 2 * j) % 2 = 1 then bbbcxOffCompB2 (a + b - j) j r else [] := rfl

/-- The off-diagonal Adem list `PaperLib.AlgebraicTopology.bbbcxOffAdemRhsB2` at $(a, b, r)$ is
empty when $a + b \ge 24$. -/
@[simp, grind =]
theorem bbbcxOffAdemRhsB2_eq_nil_of_ge_twenty_four {a b : ℕ} (hab : 24 ≤ a + b)
    (r : MilnorBasisB2) : bbbcxOffAdemRhsB2 a b r = [] := by
  rw [bbbcxOffAdemRhsB2, List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [List.mem_flatMap] at hs
  rcases hs with ⟨j, hj, hs⟩
  rw [List.mem_range] at hj
  split_ifs at hs with hodd
  · rw [bbbcxOffCompB2_eq_nil_of_ge_twenty_four (by omega)] at hs; nomatch hs
  · nomatch hs

/-- Rewrites the off-diagonal Adem sum via `PaperLib.AlgebraicTopology.bbbcxOffAdemRhsB2`. -/
theorem sum_ademCoeff_bbbcxOffCompB2_eq_linearMapOfList (a b : ℕ) :
    (∑ j ∈ Finset.range (a / 2 + 1),
      ademCoeff a b j •
        (bbbcxOffSqB2 (a + b - j) ∘ₗ beSqB2 j +
          beSqB2 (a + b - j) ∘ₗ bbbcxOffSqB2 j)) =
      linearMapOfList (bbbcxOffAdemRhsB2 a b) := by
  simp_rw [bbbcxOffSqB2_def, beSqB2_def, linearMapOfList_comp, linearMapOfList_add]
  exact sum_ademCoeff_linearMapOfList_aux (fun j ↦ bbbcxOffCompB2 (a + b - j) j) a b

private theorem bbbcx_off_adem_chunk (aLo aHi bLo bHi : ℕ) {a b : ℕ}
    (haLo : aLo ≤ a) (haHi : a < aHi) (hbLo : bLo ≤ b) (hbHi : b < bHi)
    (ha0 : 0 < a) (hab : a < 2 * b) (hab23 : a + b ≤ 23) (r s : MilnorBasisB2)
    (hs : s ∈ bbbcxOffCompB2 a b r ++ bbbcxOffAdemRhsB2 a b r)
    (hall : ((ademPairs aLo aHi bLo bHi 23).all fun p ↦
      allMilnorBasisB2.all fun r ↦
        (bbbcxOffCompB2 p.1 p.2 r ++ bbbcxOffAdemRhsB2 p.1 p.2 r).all fun s ↦
          listOddCount (bbbcxOffCompB2 p.1 p.2 r) s ==
            listOddCount (bbbcxOffAdemRhsB2 p.1 p.2 r) s) = true) :
    vecOfList (bbbcxOffCompB2 a b r) s = vecOfList (bbbcxOffAdemRhsB2 a b r) s :=
  vecOfList_eq_of_oddCount_all (ademPairs aLo aHi bLo bHi 23) bbbcxOffCompB2 bbbcxOffAdemRhsB2
    (mem_ademPairs haLo haHi hbLo hbHi ha0 hab hab23) r s hs hall

private theorem bbbcx_off_adem_aux_1 {a b : ℕ} (ha0 : 0 < a) (ha3 : a < 3)
    (hab : a < 2 * b) (hab23 : a + b ≤ 23) (r s : MilnorBasisB2)
    (hs : s ∈ bbbcxOffCompB2 a b r ++ bbbcxOffAdemRhsB2 a b r) :
    vecOfList (bbbcxOffCompB2 a b r) s = vecOfList (bbbcxOffAdemRhsB2 a b r) s := by
  by_cases ha2 : a < 2
  · by_cases hb12 : b < 12
    · exact bbbcx_off_adem_chunk 1 2 0 12 (by omega) ha2 (Nat.zero_le _) hb12 ha0 hab hab23
        r s hs (by decide)
    · exact bbbcx_off_adem_chunk 1 2 12 24 (by omega) ha2 (by omega) (by omega) ha0 hab hab23
        r s hs (by decide)
  · exact bbbcx_off_adem_chunk 2 3 0 24 (by omega) ha3 (Nat.zero_le _) (by omega) ha0 hab hab23
      r s hs (by decide)

private theorem bbbcx_off_adem_aux_2 {a b : ℕ} (ha3 : 3 ≤ a) (ha5 : a < 5)
    (hab : a < 2 * b) (hab23 : a + b ≤ 23) (r s : MilnorBasisB2)
    (hs : s ∈ bbbcxOffCompB2 a b r ++ bbbcxOffAdemRhsB2 a b r) :
    vecOfList (bbbcxOffCompB2 a b r) s = vecOfList (bbbcxOffAdemRhsB2 a b r) s := by
  by_cases ha4 : a < 4
  · exact bbbcx_off_adem_chunk 3 4 0 24 ha3 ha4 (Nat.zero_le _) (by omega) (by omega) hab hab23
      r s hs (by decide)
  · exact bbbcx_off_adem_chunk 4 5 0 24 (by omega) ha5 (Nat.zero_le _) (by omega) (by omega)
      hab hab23 r s hs (by decide)

private theorem bbbcx_off_adem_aux_3 {a b : ℕ} (ha5 : 5 ≤ a) (ha7 : a < 7)
    (hab : a < 2 * b) (hab23 : a + b ≤ 23) (r s : MilnorBasisB2)
    (hs : s ∈ bbbcxOffCompB2 a b r ++ bbbcxOffAdemRhsB2 a b r) :
    vecOfList (bbbcxOffCompB2 a b r) s = vecOfList (bbbcxOffAdemRhsB2 a b r) s := by
  by_cases ha6 : a < 6
  · exact bbbcx_off_adem_chunk 5 6 0 24 ha5 ha6 (Nat.zero_le _) (by omega) (by omega) hab hab23
      r s hs (by decide)
  · exact bbbcx_off_adem_chunk 6 7 0 24 (by omega) ha7 (Nat.zero_le _) (by omega) (by omega)
      hab hab23 r s hs (by decide)

private theorem bbbcx_off_adem_aux_4 {a b : ℕ} (ha7 : 7 ≤ a) (ha10 : a < 10)
    (hab : a < 2 * b) (hab23 : a + b ≤ 23) (r s : MilnorBasisB2)
    (hs : s ∈ bbbcxOffCompB2 a b r ++ bbbcxOffAdemRhsB2 a b r) :
    vecOfList (bbbcxOffCompB2 a b r) s = vecOfList (bbbcxOffAdemRhsB2 a b r) s := by
  by_cases ha8 : a < 8
  · exact bbbcx_off_adem_chunk 7 8 0 24 ha7 ha8 (Nat.zero_le _) (by omega) (by omega) hab hab23
      r s hs (by decide)
  · by_cases ha9 : a < 9
    · exact bbbcx_off_adem_chunk 8 9 0 24 (by omega) ha9 (Nat.zero_le _) (by omega) (by omega)
        hab hab23 r s hs (by decide)
    · exact bbbcx_off_adem_chunk 9 10 0 24 (by omega) ha10 (Nat.zero_le _) (by omega) (by omega)
        hab hab23 r s hs (by decide)

private theorem bbbcx_off_adem_aux_5 {a b : ℕ} (ha10 : 10 ≤ a)
    (hab : a < 2 * b) (hab23 : a + b ≤ 23) (r s : MilnorBasisB2)
    (hs : s ∈ bbbcxOffCompB2 a b r ++ bbbcxOffAdemRhsB2 a b r) :
    vecOfList (bbbcxOffCompB2 a b r) s = vecOfList (bbbcxOffAdemRhsB2 a b r) s := by
  by_cases ha12 : a < 12
  · exact bbbcx_off_adem_chunk 10 12 0 24 ha10 ha12 (Nat.zero_le _) (by omega) (by omega)
      hab hab23 r s hs (by decide)
  · exact bbbcx_off_adem_chunk 12 24 0 24 (by omega) (by omega) (Nat.zero_le _) (by omega)
      (by omega) hab hab23 r s hs (by decide)

private theorem milnorSqTermsA2_coeffQ2_aux (kFin : Fin 8) (r s : MilnorBasisB2)
    (hs : s ∈ ((milnorSqTermsA2 kFin.val (r.1, r.2, 0)).flatMap
      fun t ↦ if t.snd.snd = 1 then [t.toB2] else []) ++
      lookupPairsB2 (bbbcxOffDiagPairsB2 kFin.val) r) :
    vecOfList ((milnorSqTermsA2 kFin.val (r.1, r.2, 0)).flatMap
      fun t ↦ if t.snd.snd = 1 then [t.toB2] else []) s =
      vecOfList (lookupPairsB2 (bbbcxOffDiagPairsB2 kFin.val) r) s := by
  have hall : ((List.range 8).all fun k ↦
      allMilnorBasisB2.all fun r ↦
        (((milnorSqTermsA2 k (r.1, r.2, 0)).flatMap
            fun t ↦ if t.snd.snd = 1 then [t.toB2] else []) ++
          lookupPairsB2 (bbbcxOffDiagPairsB2 k) r).all fun s ↦
          listOddCount ((milnorSqTermsA2 k (r.1, r.2, 0)).flatMap
              fun t ↦ if t.snd.snd = 1 then [t.toB2] else []) s ==
            listOddCount (lookupPairsB2 (bbbcxOffDiagPairsB2 k) r) s) = true := by
    decide
  have hk := List.all_eq_true.mp hall kFin.val (List.mem_range.mpr kFin.isLt)
  have hr := List.all_eq_true.mp hk r (mem_allMilnorBasisB2 r)
  have hb := beq_iff_eq.mp (List.all_eq_true.mp hr s hs)
  rw [vecOfList_apply_eq_cond_listOddCount, vecOfList_apply_eq_cond_listOddCount, hb]

/-- For $k \le 7$, the $Q_2$-component
$c_{Q_2} \circ \mathrm{Sq}^k_{\mathcal{A}(2)} \circ \iota_{\mathcal{B}(2)}$ equals
`PaperLib.AlgebraicTopology.bbbcxOffSqB2` at $k$. -/
theorem coeffQ2_comp_milnorSqA2_comp_embedB2 {k : ℕ} (hk : k ≤ 7) :
    coeffQ2 ∘ₗ milnorSqA2 k ∘ₗ embedB2 = bbbcxOffSqB2 k := by
  have h_lhs : coeffQ2 ∘ₗ milnorSqA2 k ∘ₗ embedB2 =
      linearMapOfList fun r ↦
        (milnorSqTermsA2 k (r.1, r.2, 0)).flatMap
          fun t ↦ if t.snd.snd = 1 then [t.toB2] else [] := by
    refine linearMap_ext_basisVec fun r _ ↦ ?_
    rcases r with ⟨r₁, r₂⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      (rfl : basisVec (r₁, r₂) = basisB2 (r₁, r₂)), embedB2_basisB2,
      milnorSqA2_basisA2, coeffQ2_vecOfList, linearMapOfList_basisVec]
  rw [bbbcxOffSqB2_def, h_lhs, linearMapOfList_eq_iff]
  intro r s hs
  rw [bbbcxOffTermsB2_def] at hs ⊢
  exact milnorSqTermsA2_coeffQ2_aux ⟨k, by omega⟩ r s hs

private theorem bbbcxSqA2_sq_deg (k : ℕ) (r s : MilnorBasisA2) (hne : s.deg ≠ r.deg + k) :
    bbbcxSqA2 k (basisA2 r) s = 0 := by
  rcases r with ⟨r₁, r₂, r₃⟩; rcases s with ⟨s₁, s₂, s₃⟩
  have h_deg_b2 := instIsAdemExtensionB2BeSqB2.sq_deg k (r₁, r₂) (s₁, s₂)
  have h_deg_off : MilnorBasisB2.deg (s₁, s₂) + 7 ≠ MilnorBasisB2.deg (r₁, r₂) + k →
      bbbcxOffSqB2 k (basisB2 (r₁, r₂)) (s₁, s₂) = 0 := fun hne_off ↦ by
    rw [bbbcxOffSqB2_basisB2]
    exact vecOfList_apply_eq_zero_of_not_mem fun hs ↦ hne_off (deg_of_mem_bbbcxOffTermsB2 hs)
  rcases eq_or_ne r₃ 0 with rfl | hr₃
  · rcases eq_or_ne s₃ 0 with rfl | hs₃
    · simp only [MilnorBasisA2.deg_mk, Fin.val_zero, mul_zero, add_zero] at hne
      rw [bbbcxSqA2_def, blockLinearMapA2_apply_eq_splitA2Equiv_symm]
      simp [-beSqB2_basisB2, h_deg_b2 hne]
    · obtain rfl := Fin.eq_one_of_ne_zero s₃ hs₃
      simp only [MilnorBasisA2.deg_mk, Fin.val_zero, Fin.val_one, mul_zero, mul_one,
        add_zero] at hne
      rw [bbbcxSqA2_def, blockLinearMapA2_apply_eq_splitA2Equiv_symm]
      simp [-bbbcxOffSqB2_basisB2, h_deg_off hne]
  · obtain rfl := Fin.eq_one_of_ne_zero r₃ hr₃
    rcases eq_or_ne s₃ 0 with rfl | hs₃
    · rw [bbbcxSqA2_def, blockLinearMapA2_apply_eq_splitA2Equiv_symm]
      simp
    · obtain rfl := Fin.eq_one_of_ne_zero s₃ hs₃
      simp only [MilnorBasisA2.deg_mk, Fin.val_one, mul_one] at hne
      have hne' : MilnorBasisB2.deg (s₁, s₂) ≠ MilnorBasisB2.deg (r₁, r₂) + k := by
        simp only [MilnorBasisB2.deg_mk]; omega
      rw [bbbcxSqA2_def, blockLinearMapA2_apply_eq_splitA2Equiv_symm]
      simp [-beSqB2_basisB2, h_deg_b2 hne']

private theorem bbbcxSqA2_sq_milnor (k : ℕ) (hk : k ≤ 7) :
    bbbcxSqA2 k = milnorSqA2 k := by
  refine LinearMap.ext fun x ↦ splitA2Equiv.injective ?_
  rw [splitA2Equiv_apply, splitA2Equiv_apply]; refine Prod.ext ?_ ?_
  · dsimp only
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, bbbcxSqA2_def,
      projB2_comp_blockLinearMapA2, instIsAdemExtensionB2BeSqB2.sq_milnor k hk,
      projB2_comp_milnorSqA2 k]
  · dsimp only
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, bbbcxSqA2_def,
      coeffQ2_comp_blockLinearMapA2, instIsAdemExtensionB2BeSqB2.sq_milnor k hk]
    conv_rhs => rw [← embedB2_projB2_add_iotaQ2_coeffQ2 x]
    rw [LinearMap.comp_apply, map_add, map_add, milnorSqA2_iotaQ2 k, coeffQ2_iotaQ2]
    have h_off := LinearMap.congr_fun (coeffQ2_comp_milnorSqA2_comp_embedB2 hk) (projB2 x)
    simp only [LinearMap.comp_apply] at h_off
    rw [h_off, add_comm]
    rfl

private theorem bbbcxSqA2_sq_adem (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b) :
    bbbcxSqA2 a ∘ₗ bbbcxSqA2 b =
      ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (bbbcxSqA2 (a + b - j) ∘ₗ bbbcxSqA2 j) := by
  simp only [bbbcxSqA2_def, blockLinearMapA2_comp, blockLinearMapA2_smul, blockLinearMapA2_sum]
  refine blockLinearMapA2_ext (instIsAdemExtensionB2BeSqB2.sq_adem a b ha hab) ?_
  rw [sum_ademCoeff_bbbcxOffCompB2_eq_linearMapOfList, bbbcxOffSqB2_def, bbbcxOffSqB2_def,
    beSqB2_def, beSqB2_def, linearMapOfList_comp, linearMapOfList_comp,
    linearMapOfList_add, linearMapOfList_eq_iff]
  intro r; rw [← bbbcxOffCompB2_def]; intro s hs
  by_cases hab23 : a + b ≤ 23
  · by_cases ha3 : a < 3
    · exact bbbcx_off_adem_aux_1 ha ha3 hab hab23 r s hs
    · by_cases ha5 : a < 5
      · exact bbbcx_off_adem_aux_2 (Nat.le_of_not_lt ha3) ha5 hab hab23 r s hs
      · by_cases ha7 : a < 7
        · exact bbbcx_off_adem_aux_3 (Nat.le_of_not_lt ha5) ha7 hab hab23 r s hs
        · by_cases ha10 : a < 10
          · exact bbbcx_off_adem_aux_4 (Nat.le_of_not_lt ha7) ha10 hab hab23 r s hs
          · exact bbbcx_off_adem_aux_5 (Nat.le_of_not_lt ha10) hab hab23 r s hs
  · rw [bbbcxOffCompB2_eq_nil_of_ge_twenty_four (by omega),
      bbbcxOffAdemRhsB2_eq_nil_of_ge_twenty_four (by omega)] at hs
    nomatch hs

/-- The BBBCX operator family `PaperLib.AlgebraicTopology.bbbcxSqA2` is a left $\mathcal{A}$-module
extension on $\mathcal{A}(2)$ extending $\mathcal{A}(2)$. -/
scoped instance instIsAdemExtensionA2BbbcxSqA2 : IsAdemExtensionA2 bbbcxSqA2 where
  sq_deg := bbbcxSqA2_sq_deg
  sq_milnor := bbbcxSqA2_sq_milnor
  sq_adem := bbbcxSqA2_sq_adem

/-- Non-vacuity witness: there exists a left $\mathcal{A}$-module extension on $\mathcal{A}(2)$
extending the left Milnor action of $\mathcal{A}(2)$. -/
theorem exists_isAdemExtensionA2 :
    ∃ sq : ℕ → (SteenrodA2 →ₗ[ZMod 2] SteenrodA2), IsAdemExtensionA2 sq :=
  ⟨bbbcxSqA2, instIsAdemExtensionA2BbbcxSqA2⟩

/-- The BBBCX operator family `PaperLib.AlgebraicTopology.bbbcxSqA2` is nonzero. -/
theorem bbbcxSqA2_ne_zero : bbbcxSqA2 ≠ 0 :=
  fun h ↦ not_isAdemExtensionA2_zero (h ▸ instIsAdemExtensionA2BbbcxSqA2)

end AdemExistence

section Examples

-- Non-degeneracy witnesses above degree 7: both `beSqB2 8` and the off-diagonal block of
-- `bbbcxSqA2 8` act nontrivially on Milnor basis elements.
example : beSqB2 8 (basisB2 (1, 0)) (6, 1) = 1 ∧
    bbbcxSqA2 8 (basisA2 (0, 1, 0)) (4, 0, 1) = 1 := by
  constructor
  · rw [beSqB2_basisB2, beTermsB2_def]
    decide
  · have hq : coeffQ2 (bbbcxSqA2 8 (basisA2 (0, 1, 0))) (4, 0) = 1 := by
      rw [← LinearMap.comp_apply, bbbcxSqA2_def, coeffQ2_comp_blockLinearMapA2,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        (rfl : basisA2 (0, 1, 0) = basisVec ((0 : Fin 8), (1 : Fin 4), (0 : Fin 2))),
        coeffQ2_basisA2_zero, map_zero, zero_add, projB2_basisA2_zero,
        (rfl : basisVec ((0 : Fin 8), (1 : Fin 4)) = basisB2 (0, 1)),
        bbbcxOffSqB2_basisB2, bbbcxOffTermsB2_def]
      decide
    simpa [coeffQ2_apply] using hq

end Examples

end PaperLib.AlgebraicTopology
