/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Vertex.GradingRestricted
public import PaperLib.Algebra.Vertex.Module.Basic
public import PaperLib.Algebra.Vertex.Module.Submodule
public import PaperLib.Algebra.Vertex.Morphism.Subalgebra
public import PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.LacingNumber
public import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions, Lie Invariants, and Isomorphism Classes for Holomorphic $c = 24$ VOAs

Foundational definitions, algebraic invariants, fixed-point vertex subalgebras, and non-vacuity
witnesses (proved under standard Lean axioms) for strongly regular holomorphic vertex operator
algebras of central charge $24$ and their weight-one Lie algebra structures:

## Main definitions

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.dualCoxeterNat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.lacingNat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.lieDimNat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.totalRankNat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.totalDimNat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.listLcmNat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.shortRootNormSqRat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsSchellekensLevelList`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.wElementShiftDen`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.wElementShiftDiff`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.wElementShiftNum`:
  Lie invariants and Schellekens' level equation on `TauCeti.DynkinType`.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.c2Submodule`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsC2Cofinite`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsCFTTypeVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsStronglyRegularHolomorphic`:
  $C_2$-cofiniteness, CFT-type VOAs, and strongly regular holomorphic VOAs.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.weightOneBracket`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HasNonAbelianWeightOne`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.ncoeffIterZero`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HasSimpleWeightOneFactor`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HasWeightOneDecomposition`:
  weight-one Lie bracket and simple affine ideal decomposition.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HolomorphicC24VOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HolomorphicC24VOA.IsLeechVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HolomorphicC24VOA.IsNiemeierVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HolomorphicC24VOA.IsLatticeVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HolomorphicC24VOA.Iso`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HolomorphicC24VOA.IsIso`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HolomorphicC24IsoClass`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.NonAbelianHolomorphicC24VOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.NonAbelianHolomorphicC24IsoClass`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.fixedSubmodule`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.fixedVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.fixedOmega`:
  bundled strongly regular holomorphic $c = 24$ VOAs, isomorphisms, and fixed-point subalgebras.

## Main results

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsSchellekensLevelList.twentyFour_lt_totalDimNat`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.wElementShift_unique`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HasWeightOneDecomposition.finrank_wt_one`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.HasWeightOneDecomposition.hasNonAbelianWeightOne`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.isConformalVector_fixedVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.holomorphicC24VOA_isIso_of_fixedVOA_one_equiv`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.isCFTTypeVOA_zeroDerivation_complex`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.isSchellekensLevelList_A1_two_sixteen`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.not_isSchellekensLevelList_A1_two_twentyFour`, and
`PaperLib.VertexOperatorAlgebra.HolomorphicC24.not_isCFTTypeVOA_twentyFour_zeroDerivation_complex`.

## References

* R. E. Borcherds, *Vertex algebras, Kac-Moody algebras, and the Monster*,
  Proc. Natl. Acad. Sci. USA 83 (1986), 3068–3071, doi:10.1073/pnas.83.10.3068.
* I. B. Frenkel, J. Lepowsky, and A. Meurman, *Vertex Operator Algebras and the Monster*,
  Pure Appl. Math., vol. 134, Academic Press, Boston, 1988.
* A. N. Schellekens, *Meromorphic $c = 24$ conformal field theories*,
  Comm. Math. Phys. 153 (1993), 159–185, doi:10.1007/BF02099044.
* H.-S. Li, *Symmetric invariant bilinear forms on vertex operator algebras*,
  J. Pure Appl. Algebra 96 (1994), 279–297, doi:10.1016/0022-4049(94)90104-X.
* Y. Zhu, *Modular invariance of characters of vertex operator algebras*,
  J. Amer. Math. Soc. 9 (1996), 237–302, doi:10.1090/S0894-0347-96-00182-8.
* C. Dong, H. Li, and G. Mason, *Regularity of rational vertex operator algebras*,
  Adv. Math. 132 (1997), 148–166, doi:10.1006/aima.1997.1681.
* C. Dong and G. Mason, *Holomorphic vertex operator algebras of small central charge*,
  Pacific J. Math. 213 (2004), 253–266, doi:10.2140/pjm.2004.213.253.
* T. Abe, G. Buhl, and C. Dong, *Rationality, regularity, and $C_2$-cofiniteness*,
  Trans. Amer. Math. Soc. 356 (2004), 3391–3402, doi:10.1090/S0002-9947-03-03413-5.
* J. van Ekeren, C. H. Lam, S. Möller, and H. Shimakura, *Schellekens' list and the very strange
  formula*, Adv. Math. 380 (2021), 107567, doi:10.1016/j.aim.2021.107567.
-/

public section

noncomputable section

namespace PaperLib.VertexOperatorAlgebra.HolomorphicC24

open TauCeti TauCeti.FormalVertexAxioms PaperLib.Algebra.Vertex
open scoped DirectSum VertexOperator

/-! ### 1. Lie invariants and Schellekens' level equation on `TauCeti.DynkinType` -/

/-- The dual Coxeter number $h^\vee(t)$ of a Dynkin type $t$. -/
@[expose] def dualCoxeterNat : DynkinType → ℕ
  | .A n => n + 1
  | .B n => 2 * n - 1
  | .C n => n + 1
  | .D n => 2 * n - 2
  | .E6 => 12
  | .E7 => 18
  | .E8 => 30
  | .F4 => 9
  | .G2 => 4

@[simp] theorem dualCoxeterNat_A (n : ℕ) : dualCoxeterNat (.A n) = n + 1 := rfl

@[simp] theorem dualCoxeterNat_B (n : ℕ) : dualCoxeterNat (.B n) = 2 * n - 1 := rfl

@[simp] theorem dualCoxeterNat_C (n : ℕ) : dualCoxeterNat (.C n) = n + 1 := rfl

@[simp] theorem dualCoxeterNat_D (n : ℕ) : dualCoxeterNat (.D n) = 2 * n - 2 := rfl

@[simp] theorem dualCoxeterNat_E6 : dualCoxeterNat .E6 = 12 := rfl

@[simp] theorem dualCoxeterNat_E7 : dualCoxeterNat .E7 = 18 := rfl

@[simp] theorem dualCoxeterNat_E8 : dualCoxeterNat .E8 = 30 := rfl

@[simp] theorem dualCoxeterNat_F4 : dualCoxeterNat .F4 = 9 := rfl

@[simp] theorem dualCoxeterNat_G2 : dualCoxeterNat .G2 = 4 := rfl

/-- Every valid Dynkin type has dual Coxeter number at least `2`. -/
theorem two_le_dualCoxeterNat {t : DynkinType} (ht : t.Valid) : 2 ≤ dualCoxeterNat t := by
  cases t <;> simp at ht ⊢ <;> omega

/-- Every valid Dynkin type has strictly positive dual Coxeter number. -/
theorem dualCoxeterNat_pos {t : DynkinType} (ht : t.Valid) : 0 < dualCoxeterNat t :=
  lt_of_lt_of_le (by decide) (two_le_dualCoxeterNat ht)

/-- For every valid Dynkin type, the rank is strictly less than the dual Coxeter number. -/
theorem rank_lt_dualCoxeterNat {t : DynkinType} (ht : t.Valid) :
    t.rank < dualCoxeterNat t := by
  cases t <;> simp at ht ⊢ <;> omega

/-- The natural-number lacing number $r(t) \in \{1, 2, 3\}$ of a Dynkin type $t$. -/
@[expose] def lacingNat : DynkinType → ℕ
  | .A _ | .D _ | .E6 | .E7 | .E8 => 1
  | .B _ | .C _ | .F4 => 2
  | .G2 => 3

@[simp] theorem lacingNat_A (n : ℕ) : lacingNat (.A n) = 1 := rfl

@[simp] theorem lacingNat_B (n : ℕ) : lacingNat (.B n) = 2 := rfl

@[simp] theorem lacingNat_C (n : ℕ) : lacingNat (.C n) = 2 := rfl

@[simp] theorem lacingNat_D (n : ℕ) : lacingNat (.D n) = 1 := rfl

@[simp] theorem lacingNat_E6 : lacingNat .E6 = 1 := rfl

@[simp] theorem lacingNat_E7 : lacingNat .E7 = 1 := rfl

@[simp] theorem lacingNat_E8 : lacingNat .E8 = 1 := rfl

@[simp] theorem lacingNat_F4 : lacingNat .F4 = 2 := rfl

@[simp] theorem lacingNat_G2 : lacingNat .G2 = 3 := rfl

/-- `lacingNat t` coerces to `TauCeti.DynkinType.lacingNumber`. -/
@[simp]
theorem intCast_lacingNat (t : DynkinType) : (lacingNat t : ℤ) = t.lacingNumber := by
  cases t <;> simp

/-- Every Dynkin type has strictly positive lacing number. -/
theorem lacingNat_pos (t : DynkinType) : 0 < lacingNat t := by
  cases t <;> simp

/-- Every Dynkin type has lacing number at most `3`. -/
theorem lacingNat_le_three (t : DynkinType) : lacingNat t ≤ 3 := by
  cases t <;> simp

/-- The Lie algebra dimension $\dim \mathfrak{g}(t) = \mathrm{rank}(t) + |\Phi(t)|$. -/
@[expose] def lieDimNat (t : DynkinType) : ℕ := t.rank + t.numRoots

@[simp] theorem lieDimNat_A (n : ℕ) : lieDimNat (.A n) = n + n * (n + 1) := rfl

@[simp] theorem lieDimNat_B (n : ℕ) : lieDimNat (.B n) = n + 2 * n ^ 2 := rfl

@[simp] theorem lieDimNat_C (n : ℕ) : lieDimNat (.C n) = n + 2 * n ^ 2 := rfl

@[simp] theorem lieDimNat_D (n : ℕ) : lieDimNat (.D n) = n + 2 * n * (n - 1) := rfl

@[simp] theorem lieDimNat_E6 : lieDimNat .E6 = 78 := rfl

@[simp] theorem lieDimNat_E7 : lieDimNat .E7 = 133 := rfl

@[simp] theorem lieDimNat_E8 : lieDimNat .E8 = 248 := rfl

@[simp] theorem lieDimNat_F4 : lieDimNat .F4 = 52 := rfl

@[simp] theorem lieDimNat_G2 : lieDimNat .G2 = 14 := rfl

/-- Every valid simple Lie algebra has dimension at least `3`. -/
theorem three_le_lieDimNat {t : DynkinType} (ht : t.Valid) : 3 ≤ lieDimNat t := by
  cases t with
  | A n | B n | C n => simp at ht ⊢; nlinarith
  | D n =>
    simp only [DynkinType.valid_D] at ht
    rw [lieDimNat_D, show 2 * n * (n - 1) = (2 * n) * (n - 1) by ring]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]
  | E6 | E7 | E8 | F4 | G2 => decide

/-- Total rank of a list of simple Dynkin types. -/
@[expose] def totalRankNat (g : List DynkinType) : ℕ := (g.map DynkinType.rank).sum

@[simp] theorem totalRankNat_nil : totalRankNat [] = 0 := rfl

@[simp] theorem totalRankNat_cons (t : DynkinType) (g : List DynkinType) :
    totalRankNat (t :: g) = t.rank + totalRankNat g := rfl

@[simp] theorem totalRankNat_append (g₁ g₂ : List DynkinType) :
    totalRankNat (g₁ ++ g₂) = totalRankNat g₁ + totalRankNat g₂ := by
  simp [totalRankNat]

/-- Permuting the factors preserves `totalRankNat`. -/
theorem totalRankNat_eq_of_perm {g₁ g₂ : List DynkinType} (h : g₁.Perm g₂) :
    totalRankNat g₁ = totalRankNat g₂ :=
  (h.map DynkinType.rank).sum_eq

/-- Total Lie algebra dimension of a list of simple Dynkin types. -/
@[expose] def totalDimNat (g : List DynkinType) : ℕ := (g.map lieDimNat).sum

@[simp] theorem totalDimNat_nil : totalDimNat [] = 0 := rfl

@[simp] theorem totalDimNat_cons (t : DynkinType) (g : List DynkinType) :
    totalDimNat (t :: g) = lieDimNat t + totalDimNat g := rfl

@[simp] theorem totalDimNat_append (g₁ g₂ : List DynkinType) :
    totalDimNat (g₁ ++ g₂) = totalDimNat g₁ + totalDimNat g₂ := by
  simp [totalDimNat]

/-- Permuting the factors preserves `totalDimNat`. -/
theorem totalDimNat_eq_of_perm {g₁ g₂ : List DynkinType} (h : g₁.Perm g₂) :
    totalDimNat g₁ = totalDimNat g₂ :=
  (h.map lieDimNat).sum_eq

/-- Least common multiple of a list of natural numbers (with `listLcmNat [] = 1`). -/
@[expose] def listLcmNat (l : List ℕ) : ℕ := l.foldr Nat.lcm 1

@[simp] theorem listLcmNat_nil : listLcmNat [] = 1 := rfl

@[simp] theorem listLcmNat_cons (a : ℕ) (l : List ℕ) :
    listLcmNat (a :: l) = Nat.lcm a (listLcmNat l) := rfl

/-- Permuting a list preserves `listLcmNat`. -/
theorem listLcmNat_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    listLcmNat l₁ = listLcmNat l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [listLcmNat_cons, ih]
  | swap a b _ => simp only [listLcmNat_cons, ← Nat.lcm_assoc]; rw [Nat.lcm_comm a b]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Squared norm $2 / (r(t) k)$ of a short root in a simple component of type $t$ and level $k$. -/
@[expose] def shortRootNormSqRat (t : DynkinType) (k : ℕ) : ℚ :=
  2 / ((lacingNat t * k : ℕ) : ℚ)

/-- A list of simple `(DynkinType, level)` pairs satisfies **Schellekens' level condition** if
every factor has a valid Dynkin type, strictly positive integer level $k_i > 0$, and satisfies
$24 h^\vee(t_i) = k_i (\dim \mathfrak{g} - 24)$. -/
def IsSchellekensLevelList (factors : List (DynkinType × ℕ)) : Prop :=
  ∀ p ∈ factors, p.1.Valid ∧ 0 < p.2 ∧
    24 * dualCoxeterNat p.1 = p.2 * (totalDimNat (factors.map Prod.fst) - 24)

/-- Definitional expansion of `IsSchellekensLevelList`. -/
theorem isSchellekensLevelList_iff (factors : List (DynkinType × ℕ)) :
    IsSchellekensLevelList factors ↔
      ∀ p ∈ factors, p.1.Valid ∧ 0 < p.2 ∧
        24 * dualCoxeterNat p.1 = p.2 * (totalDimNat (factors.map Prod.fst) - 24) :=
  Iff.rfl

/-- Every factor in a Schellekens list has a valid Dynkin type. -/
theorem IsSchellekensLevelList.valid_of_mem {factors : List (DynkinType × ℕ)}
    (h : IsSchellekensLevelList factors) {p : DynkinType × ℕ} (hp : p ∈ factors) : p.1.Valid :=
  (h p hp).1

/-- Every factor in a Schellekens list has strictly positive integer level. -/
theorem IsSchellekensLevelList.pos_of_mem {factors : List (DynkinType × ℕ)}
    (h : IsSchellekensLevelList factors) {p : DynkinType × ℕ} (hp : p ∈ factors) : 0 < p.2 :=
  (h p hp).2.1

/-- Any nonempty Schellekens list has total Lie algebra dimension strictly greater than `24`. -/
theorem IsSchellekensLevelList.twentyFour_lt_totalDimNat {factors : List (DynkinType × ℕ)}
    (h : IsSchellekensLevelList factors) (hne : factors ≠ []) :
    24 < totalDimNat (factors.map Prod.fst) := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil factors hne
  obtain ⟨hv, _hk, heq⟩ := h p hp
  have hd : 0 < dualCoxeterNat p.1 := dualCoxeterNat_pos hv
  have hmul : 0 < p.2 * (totalDimNat (factors.map Prod.fst) - 24) := by omega
  have hsub : 0 < totalDimNat (factors.map Prod.fst) - 24 := Nat.pos_of_mul_pos_left hmul
  omega

/-- Schellekens' level condition is preserved under permutation of factors. -/
theorem IsSchellekensLevelList.perm {f₁ f₂ : List (DynkinType × ℕ)}
    (h : IsSchellekensLevelList f₁) (hp : f₁.Perm f₂) : IsSchellekensLevelList f₂ := by
  intro p hp2
  obtain ⟨hv, hk, heq⟩ := h p (hp.symm.subset hp2)
  rw [totalDimNat_eq_of_perm (hp.map Prod.fst)] at heq
  exact ⟨hv, hk, heq⟩

/-- Positive Schellekens level witness: $A_1^{16}$ at level $k = 2$ ($\dim = 48$,
$24 h^\vee = 48 = 2 \cdot (48 - 24)$) satisfies `IsSchellekensLevelList`. -/
theorem isSchellekensLevelList_A1_two_sixteen :
    IsSchellekensLevelList (List.replicate 16 (.A 1, 2)) := by
  rw [isSchellekensLevelList_iff]
  intro p hp
  rcases List.eq_of_mem_replicate hp with rfl
  simp

/-- Sharpness counterexample: $A_1^{24}$ at level $k = 2$ ($\dim = 72$,
$24 h^\vee = 48 \ne 2 \cdot (72 - 24) = 96$) violates `IsSchellekensLevelList`. -/
theorem not_isSchellekensLevelList_A1_two_twentyFour :
    ¬ IsSchellekensLevelList (List.replicate 24 (.A 1, 2)) := by
  rw [isSchellekensLevelList_iff]
  intro h
  have h2 := (h (.A 1, 2) (List.mem_replicate.mpr ⟨by decide, rfl⟩)).2.2
  simp at h2

/-- Canonical W-element denominator $N_0 = (d - 24) / \gcd(24, d - 24)$ associated with weight-1
dimension $d > 24$. -/
@[expose] def wElementShiftDen (d : ℕ) : ℕ :=
  (d - 24) / Nat.gcd 24 (d - 24)

/-- Canonical W-element numerator excess $K_0 - N_0 = 24 / \gcd(24, d - 24)$ associated with
weight-1 dimension $d > 24$. -/
@[expose] def wElementShiftDiff (d : ℕ) : ℕ :=
  24 / Nat.gcd 24 (d - 24)

/-- Canonical W-element numerator $K_0 = N_0 + (K_0 - N_0)$ associated with weight-1 dimension
$d > 24$. -/
@[expose] def wElementShiftNum (d : ℕ) : ℕ :=
  wElementShiftDen d + wElementShiftDiff d

/-- For every `d > 24`, `wElementShiftDen d` is strictly positive. -/
theorem wElementShiftDen_pos {d : ℕ} (hd : 24 < d) : 0 < wElementShiftDen d := by
  rw [wElementShiftDen]
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right 24 (d - 24)))
    (Nat.gcd_pos_of_pos_left _ (by decide))

/-- Multiplication cancellation for `wElementShiftDen`: `gcd(24, d - 24) * wElementShiftDen d =
d - 24`. -/
theorem gcd_mul_wElementShiftDen (d : ℕ) :
    Nat.gcd 24 (d - 24) * wElementShiftDen d = d - 24 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right 24 (d - 24))

/-- For every `d`, `wElementShiftDiff d` is strictly positive. -/
theorem wElementShiftDiff_pos (d : ℕ) : 0 < wElementShiftDiff d := by
  rw [wElementShiftDiff]
  exact Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 24 (d - 24)))
    (Nat.gcd_pos_of_pos_left _ (by decide))

/-- Strict inequality `wElementShiftDen d < wElementShiftNum d`. -/
theorem wElementShiftDen_lt_wElementShiftNum (d : ℕ) :
    wElementShiftDen d < wElementShiftNum d := by
  rw [wElementShiftNum]
  exact Nat.lt_add_of_pos_right (wElementShiftDiff_pos d)

/-- Canonical W-element equation `(wElementShiftNum d - wElementShiftDen d) * (d - 24) =
24 * wElementShiftDen d`. -/
theorem wElementShiftDiff_mul_sub_twentyFour (d : ℕ) :
    (wElementShiftNum d - wElementShiftDen d) * (d - 24) = 24 * wElementShiftDen d := by
  set g := Nat.gcd 24 (d - 24)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
  rw [wElementShiftNum, Nat.add_sub_cancel_left, wElementShiftDiff, wElementShiftDen]
  refine Nat.eq_of_mul_eq_mul_left hg ?_
  calc
    g * ((24 / g) * (d - 24)) = (g * (24 / g)) * (d - 24) := by ring
    _ = 24 * (d - 24) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left 24 (d - 24))]
    _ = 24 * (g * ((d - 24) / g)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right 24 (d - 24))]
    _ = g * (24 * ((d - 24) / g)) := by ring

/-- Coprimality of `wElementShiftNum d` and `wElementShiftDen d` for `d > 24`. -/
theorem coprime_wElementShiftNum_wElementShiftDen {d : ℕ} (hd : 24 < d) :
    Nat.Coprime (wElementShiftNum d) (wElementShiftDen d) := by
  have hg : 0 < Nat.gcd 24 (d - 24) :=
    Nat.gcd_pos_of_pos_right 24 (Nat.sub_pos_of_lt hd)
  have hcop : Nat.Coprime (24 / Nat.gcd 24 (d - 24)) ((d - 24) / Nat.gcd 24 (d - 24)) :=
    Nat.coprime_div_gcd_div_gcd hg
  rw [wElementShiftNum, wElementShiftDen, wElementShiftDiff]
  exact Nat.coprime_self_add_left.mpr hcop

/-- Uniqueness of coprime W-element shift parameters `(N₀, K₀)`: any positive integers with
$N_0 < K_0$, $\gcd(K_0, N_0) = 1$, and $(K_0 - N_0)(d - 24) = 24 N_0$ ($d > 24$) are uniquely
given by `(wElementShiftDen d, wElementShiftNum d)`. -/
theorem wElementShift_unique {N₀ K₀ d : ℕ} (hd : 24 < d) (hN : 0 < N₀) (hNK : N₀ < K₀)
    (hcop : Nat.Coprime K₀ N₀) (heq : (K₀ - N₀) * (d - 24) = 24 * N₀) :
    N₀ = wElementShiftDen d ∧ K₀ = wElementShiftNum d := by
  set g := Nat.gcd 24 (d - 24)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right 24 (Nat.sub_pos_of_lt hd)
  have hcop_ab : Nat.Coprime (24 / g) ((d - 24) / g) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hcop_kN : Nat.Coprime (K₀ - N₀) N₀ :=
    Nat.coprime_self_add_left.mp
      (by rw [Nat.add_comm, Nat.sub_add_cancel (le_of_lt hNK)]; exact hcop)
  have hreduced : (K₀ - N₀) * ((d - 24) / g) = (24 / g) * N₀ := by
    refine Nat.eq_of_mul_eq_mul_left hg ?_
    calc g * ((K₀ - N₀) * ((d - 24) / g))
        = (K₀ - N₀) * (g * ((d - 24) / g)) := by ring
      _ = (K₀ - N₀) * (d - 24) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right 24 (d - 24))]
      _ = 24 * N₀ := heq
      _ = g * (24 / g) * N₀ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left 24 (d - 24))]
      _ = g * ((24 / g) * N₀) := by ring
  have hN_dvd : N₀ ∣ (d - 24) / g :=
    hcop_kN.symm.dvd_of_dvd_mul_left ⟨24 / g, by rw [mul_comm N₀, ← hreduced, mul_comm]⟩
  have hb_dvd : (d - 24) / g ∣ N₀ :=
    hcop_ab.symm.dvd_of_dvd_mul_left ⟨K₀ - N₀, by rw [mul_comm ((d - 24) / g), hreduced, mul_comm]⟩
  have hN_eq : N₀ = (d - 24) / g := Nat.dvd_antisymm hN_dvd hb_dvd
  have hKsub_eq : K₀ - N₀ = 24 / g := by
    have hmul : (K₀ - N₀) * N₀ = (24 / g) * N₀ := by
      calc (K₀ - N₀) * N₀ = (K₀ - N₀) * ((d - 24) / g) := by rw [← hN_eq]
        _ = (24 / g) * N₀ := hreduced
    exact Nat.eq_of_mul_eq_mul_right hN hmul
  exact ⟨hN_eq, by rw [wElementShiftNum, wElementShiftDen, wElementShiftDiff, ← hN_eq, ← hKsub_eq,
    Nat.add_sub_cancel' (le_of_lt hNK)]⟩

/-! ### 2. $C_2$-cofiniteness, CFT-type VOAs, and strongly regular holomorphic VOAs -/

section HolomorphicDefinitions

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The $C_2$-subspace $C_2(V) = \mathrm{span}_R \{ a_{(-2)} b \mid a, b \in V \}$ of a formal
vertex algebra `va`. -/
@[expose] def c2Submodule (va : FormalVertexAxioms R V) : Submodule R V :=
  Submodule.span R { x : V | ∃ a b : V, ((va.field a)[[-2]]) b = x }

/-- Every $(-2)$-mode product $a_{(-2)} b$ belongs to `c2Submodule va`. -/
@[simp]
theorem ncoeff_neg_two_mem_c2Submodule (va : FormalVertexAxioms R V) (a b : V) :
    ((va.field a)[[-2]]) b ∈ c2Submodule va :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- A formal vertex algebra `va` is **$C_2$-cofinite** (Zhu's finiteness condition) when the
quotient module $V / C_2(V)$ is finitely generated over the base ring $R$. -/
def IsC2Cofinite (va : FormalVertexAxioms R V) : Prop :=
  Module.Finite R (V ⧸ c2Submodule va)

/-- Definitional expansion of `IsC2Cofinite`. -/
theorem isC2Cofinite_iff (va : FormalVertexAxioms R V) :
    IsC2Cofinite va ↔ Module.Finite R (V ⧸ c2Submodule va) :=
  Iff.rfl

end HolomorphicDefinitions

section CFTAndHolomorphic

variable {R V : Type*} [Field R] [CharZero R] [AddCommGroup V] [Module R V]

/-- A formal vertex algebra `va` over a field $R$ of characteristic zero is of **CFT type** with
conformal vector `ω`, central charge `c`, and conformal weight spaces `wt : ℤ → Submodule R V`
when `ω` is a conformal vector of central charge `c`, `(va.virasoroMode ω 0, wt)` is
grading-restricted, negative weight spaces vanish, and the weight-$0$ space has dimension `1`. -/
def IsCFTTypeVOA (va : FormalVertexAxioms R V) (ω : V) (c : R)
    (wt : ℤ → Submodule R V) : Prop :=
  va.IsConformalVector ω c ∧
    va.IsGradingRestricted (va.virasoroMode ω 0) wt ∧
    (∀ n < 0, wt n = ⊥) ∧
    Module.finrank R (wt 0) = 1

/-- Explicit characterization of `IsCFTTypeVOA`. -/
theorem isCFTTypeVOA_iff {va : FormalVertexAxioms R V} {ω : V} {c : R}
    {wt : ℤ → Submodule R V} :
    IsCFTTypeVOA va ω c wt ↔
      va.IsConformalVector ω c ∧
      va.IsGradingRestricted (va.virasoroMode ω 0) wt ∧
      (∀ n < 0, wt n = ⊥) ∧
      Module.finrank R (wt 0) = 1 :=
  Iff.rfl

namespace IsCFTTypeVOA

variable {va : FormalVertexAxioms R V} {ω : V} {c : R} {wt : ℤ → Submodule R V}

/-- The conformal vector property extracted from `IsCFTTypeVOA`. -/
theorem isConformalVector (h : IsCFTTypeVOA va ω c wt) : va.IsConformalVector ω c :=
  h.1

/-- The grading-restricted property extracted from `IsCFTTypeVOA`. -/
theorem isGradingRestricted (h : IsCFTTypeVOA va ω c wt) :
    va.IsGradingRestricted (va.virasoroMode ω 0) wt :=
  h.2.1

/-- Vanishing of negative conformal weight spaces for a CFT-type VOA. -/
theorem wt_neg_eq_bot (h : IsCFTTypeVOA va ω c wt) {n : ℤ} (hn : n < 0) : wt n = ⊥ :=
  h.2.2.1 n hn

/-- One-dimensionality of the weight-$0$ subspace for a CFT-type VOA. -/
theorem finrank_wt_zero (h : IsCFTTypeVOA va ω c wt) : Module.finrank R (wt 0) = 1 :=
  h.2.2.2

/-- Every CFT-type VOA has a nontrivial state space. -/
theorem nontrivial (h : IsCFTTypeVOA va ω c wt) : Nontrivial V := by
  have hnt : Nontrivial (wt 0) := Module.nontrivial_of_finrank_eq_succ h.finrank_wt_zero
  obtain ⟨⟨x, _⟩, ⟨y, _⟩, hxy⟩ := hnt.exists_pair_ne
  exact ⟨⟨x, y, fun hEq ↦ hxy (Subtype.ext hEq)⟩⟩

/-- In any CFT-type VOA, the central charge is uniquely determined by `ω`. -/
theorem centralCharge_unique {c₁ c₂ : R} (h₁ : IsCFTTypeVOA va ω c₁ wt)
    (h₂ : IsCFTTypeVOA va ω c₂ wt) : c₁ = c₂ :=
  have := h₁.nontrivial
  h₁.isConformalVector.eq_of_nontrivial h₂.isConformalVector

end IsCFTTypeVOA

end CFTAndHolomorphic

section StronglyRegularHolomorphic

/-- A complex formal vertex algebra `va` with conformal vector `ω`, central charge `c`, and weight
grading `wt` is **strongly regular and holomorphic**: of CFT type, self-contragredient
($L_1 V_{(1)} = 0$, Li 1994, *J. Pure Appl. Algebra* 96, Theorem 3.1), $C_2$-cofinite, simple,
regular (every weak module is completely reducible, i.e. every vertex submodule admits a
complementary vertex submodule, Dong--Li--Mason 1997; Abe--Buhl--Dong 2004), and holomorphic
(`PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule va` is its unique irreducible module up to
isomorphism). -/
def IsStronglyRegularHolomorphic {V : Type} [AddCommGroup V] [Module ℂ V]
    (va : FormalVertexAxioms ℂ V) (ω : V) (c : ℂ) (wt : ℤ → Submodule ℂ V) : Prop :=
  IsCFTTypeVOA va ω c wt ∧
    (∀ v ∈ wt 1, va.virasoroMode ω 1 v = 0) ∧
    IsC2Cofinite va ∧
    va.IsSimple ∧
    (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (mod : FormalVertexModule va M)
      (U : Submodule ℂ M), mod.IsSubmodule U →
      ∃ W : Submodule ℂ M, mod.IsSubmodule W ∧ IsCompl U W) ∧
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (mod : FormalVertexModule va M),
      mod.IsIrreducible →
        Nonempty (FormalVertexModuleEquiv mod
          (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule va))

/-- Explicit characterization of `IsStronglyRegularHolomorphic`. -/
theorem isStronglyRegularHolomorphic_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    {va : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {wt : ℤ → Submodule ℂ V} :
    IsStronglyRegularHolomorphic va ω c wt ↔
      IsCFTTypeVOA va ω c wt ∧
      (∀ v ∈ wt 1, va.virasoroMode ω 1 v = 0) ∧
      IsC2Cofinite va ∧
      va.IsSimple ∧
      (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (mod : FormalVertexModule va M)
        (U : Submodule ℂ M), mod.IsSubmodule U →
        ∃ W : Submodule ℂ M, mod.IsSubmodule W ∧ IsCompl U W) ∧
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (mod : FormalVertexModule va M),
        mod.IsIrreducible →
          Nonempty (FormalVertexModuleEquiv mod
            (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule va)) :=
  Iff.rfl

namespace IsStronglyRegularHolomorphic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {va : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {wt : ℤ → Submodule ℂ V}

/-- The underlying CFT-type VOA property of a strongly regular holomorphic VOA. -/
theorem isCFTTypeVOA (h : IsStronglyRegularHolomorphic va ω c wt) : IsCFTTypeVOA va ω c wt :=
  h.1

/-- Self-contragredience ($L_1 V_{(1)} = 0$) of a strongly regular holomorphic VOA. -/
theorem virasoroMode_one_wt_one (h : IsStronglyRegularHolomorphic va ω c wt) {v : V}
    (hv : v ∈ wt 1) : va.virasoroMode ω 1 v = 0 :=
  h.2.1 v hv

/-- The $C_2$-cofiniteness property of a strongly regular holomorphic VOA. -/
theorem isC2Cofinite (h : IsStronglyRegularHolomorphic va ω c wt) : IsC2Cofinite va :=
  h.2.2.1

/-- The simplicity property of a strongly regular holomorphic VOA. -/
theorem isSimple (h : IsStronglyRegularHolomorphic va ω c wt) : va.IsSimple :=
  h.2.2.2.1

/-- Regularity (complete reducibility): every vertex submodule of a module over a strongly regular
holomorphic VOA admits a complementary vertex submodule. -/
theorem exists_isCompl_submodule (h : IsStronglyRegularHolomorphic va ω c wt)
    (M : Type) [AddCommGroup M] [Module ℂ M] (mod : FormalVertexModule va M)
    (U : Submodule ℂ M) (hU : mod.IsSubmodule U) :
    ∃ W : Submodule ℂ M, mod.IsSubmodule W ∧ IsCompl U W :=
  h.2.2.2.2.1 M mod U hU

/-- Every irreducible module over a strongly regular holomorphic VOA is isomorphic to the adjoint
module `PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule va`. -/
theorem uniqueIrreducibleModule (h : IsStronglyRegularHolomorphic va ω c wt)
    (M : Type) [AddCommGroup M] [Module ℂ M] (mod : FormalVertexModule va M)
    (hirr : mod.IsIrreducible) :
    Nonempty (FormalVertexModuleEquiv mod
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule va)) :=
  h.2.2.2.2.2 M mod hirr

end IsStronglyRegularHolomorphic

end StronglyRegularHolomorphic

/-! ### 3. Weight-one Lie bracket, non-abelian weight-one, and simple ideal decomposition -/

section WeightOneBracket

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- The Lie bracket $a_{(0)} b \in V_{(1)}$ on the weight-one subspace $V_{(1)}$ of a grading-
restricted vertex algebra. -/
@[expose] def weightOneBracket {va : FormalVertexAxioms R V} {L0 : V →ₗ[R] V}
    {wt : ℤ → Submodule R V} (hgr : va.IsGradingRestricted L0 wt)
    (a b : wt 1) : wt 1 :=
  ⟨((va.field a.1)[[0]]) b.1, by
    have hmem := hgr.ncoeff_mem 0 a.2 b.2
    rwa [show (1 : ℤ) + 1 - 0 - 1 = 1 by omega] at hmem⟩

@[simp]
theorem coe_weightOneBracket {va : FormalVertexAxioms R V} {L0 : V →ₗ[R] V}
    {wt : ℤ → Submodule R V} (hgr : va.IsGradingRestricted L0 wt) (a b : wt 1) :
    (weightOneBracket hgr a b : V) = ((va.field a.1)[[0]]) b.1 :=
  rfl

end WeightOneBracket

section NonAbelianWeightOne

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A graded vertex algebra has **non-abelian weight-one Lie algebra** when the $0$-mode bracket
$a_{(0)} b$ on $V_{(1)}$ does not identically vanish. -/
@[expose]
def HasNonAbelianWeightOne (va : FormalVertexAxioms R V) (wt : ℤ → Submodule R V) : Prop :=
  ∃ a b : wt 1, ((va.field a.1)[[0]]) b.1 ≠ 0

/-- Definitional expansion of `HasNonAbelianWeightOne`. -/
theorem hasNonAbelianWeightOne_iff (va : FormalVertexAxioms R V) (wt : ℤ → Submodule R V) :
    HasNonAbelianWeightOne va wt ↔ ∃ a b : wt 1, ((va.field a.1)[[0]]) b.1 ≠ 0 :=
  Iff.rfl

/-- If the weight-$1$ subspace vanishes, the weight-$1$ Lie algebra is abelian. -/
theorem not_hasNonAbelianWeightOne_of_wt_one_eq_bot {va : FormalVertexAxioms R V}
    {wt : ℤ → Submodule R V} (hbot : wt 1 = ⊥) : ¬ HasNonAbelianWeightOne va wt := by
  rintro ⟨⟨a, ha⟩, _, hne⟩
  rw [hbot, Submodule.mem_bot] at ha
  subst ha
  rw [map_zero] at hne
  exact hne rfl

end NonAbelianWeightOne

section AffineDecomposition

/-- Iterated $0$-mode adjoint action $(\mathrm{ad}\, x)^m(y) = x_{(0)}^m y$ in a formal vertex
algebra. -/
@[expose] def ncoeffIterZero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (va : FormalVertexAxioms ℂ V) (x : V) : ℕ → V → V
  | 0, y => y
  | m + 1, y => ((va.field x)[[0]]) (ncoeffIterZero va x m y)

@[simp]
theorem ncoeffIterZero_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (va : FormalVertexAxioms ℂ V) (x y : V) : ncoeffIterZero va x 0 y = y :=
  rfl

@[simp]
theorem ncoeffIterZero_succ {V : Type*} [AddCommGroup V] [Module ℂ V]
    (va : FormalVertexAxioms ℂ V) (x : V) (m : ℕ) (y : V) :
    ncoeffIterZero va x (m + 1) y = ((va.field x)[[0]]) (ncoeffIterZero va x m y) :=
  rfl

/-- A submodule `sub ≤ wt 1` realizes a **simple affine factor of Dynkin type `t` and positive
integer level `k`** when `t.Valid`, `0 < k`, `sub` is closed under $0$-modes with
`finrank ℂ sub = lieDimNat t`, and `sub` is generated by Chevalley elements $\{e_r, f_r, h_r\}$
satisfying the Chevalley--Serre relations of `t.cartanMatrix` (in the Bourbaki convention
$A_{s, r} = \langle \alpha_s, \alpha_r^\vee \rangle$, matching `t.rootLength`) together with the
level-`k` bilinear-form normalization on $1$-modes:
$$h_{r (1)} h_r = \frac{2 k\, r(t)}{|t|_r}\,\lvert 0 \rangle.$$ -/
def HasSimpleWeightOneFactor {V : Type} [AddCommGroup V] [Module ℂ V]
    (va : FormalVertexAxioms ℂ V) (wt : ℤ → Submodule ℂ V)
    (sub : Submodule ℂ V) (t : DynkinType) (k : ℕ) : Prop :=
  t.Valid ∧ 0 < k ∧ sub ≤ wt 1 ∧
    (∀ u ∈ sub, ∀ v ∈ sub, ((va.field u)[[0]]) v ∈ sub) ∧
    Module.finrank ℂ sub = lieDimNat t ∧
    ∃ (e f h : Fin t.rank → V),
      (∀ r, e r ∈ sub ∧ f r ∈ sub ∧ h r ∈ sub) ∧
      (∀ r s, ((va.field (h r))[[0]]) (h s) = 0) ∧
      (∀ r s, ((va.field (h r))[[0]]) (e s) = (t.cartanMatrix s r : ℂ) • e s) ∧
      (∀ r s, ((va.field (h r))[[0]]) (f s) = -(t.cartanMatrix s r : ℂ) • f s) ∧
      (∀ r s, ((va.field (e r))[[0]]) (f s) = if r = s then h r else 0) ∧
      (∀ r s, r ≠ s →
        ncoeffIterZero va (e r) (1 - t.cartanMatrix s r).natAbs (e s) = 0 ∧
        ncoeffIterZero va (f r) (1 - t.cartanMatrix s r).natAbs (f s) = 0) ∧
      (∀ r, ((va.field (h r))[[1]]) (h r) =
        (((2 : ℚ) * (k : ℚ) * t.lacingNumber / t.rootLength r : ℚ) : ℂ) • va.vacuum)

/-- The weight-one space `wt 1` admits a **semisimple affine decomposition** indexed by
`factors : List (DynkinType × ℕ)` if it is the internal direct sum of pairwise $0$-mode-commuting
simple affine ideals of types and levels given by `factors`. -/
def HasWeightOneDecomposition {V : Type} [AddCommGroup V] [Module ℂ V]
    (va : FormalVertexAxioms ℂ V) (wt : ℤ → Submodule ℂ V)
    (factors : List (DynkinType × ℕ)) : Prop :=
  ∃ sub : Fin factors.length → Submodule ℂ V,
    (∀ i, HasSimpleWeightOneFactor va wt (sub i) (factors[i].1) (factors[i].2)) ∧
    (∀ i j, i ≠ j → ∀ u ∈ sub i, ∀ v ∈ sub j, ((va.field u)[[0]]) v = 0) ∧
    DirectSum.IsInternal (fun i ↦ (sub i).submoduleOf (wt 1))

/-- Definitional expansion of `HasSimpleWeightOneFactor`. -/
theorem hasSimpleWeightOneFactor_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    {va : FormalVertexAxioms ℂ V} {wt : ℤ → Submodule ℂ V}
    {sub : Submodule ℂ V} {t : DynkinType} {k : ℕ} :
    HasSimpleWeightOneFactor va wt sub t k ↔
      t.Valid ∧ 0 < k ∧ sub ≤ wt 1 ∧
        (∀ u ∈ sub, ∀ v ∈ sub, ((va.field u)[[0]]) v ∈ sub) ∧
        Module.finrank ℂ sub = lieDimNat t ∧
        ∃ (e f h : Fin t.rank → V),
          (∀ r, e r ∈ sub ∧ f r ∈ sub ∧ h r ∈ sub) ∧
          (∀ r s, ((va.field (h r))[[0]]) (h s) = 0) ∧
          (∀ r s, ((va.field (h r))[[0]]) (e s) = (t.cartanMatrix s r : ℂ) • e s) ∧
          (∀ r s, ((va.field (h r))[[0]]) (f s) = -(t.cartanMatrix s r : ℂ) • f s) ∧
          (∀ r s, ((va.field (e r))[[0]]) (f s) = if r = s then h r else 0) ∧
          (∀ r s, r ≠ s →
            ncoeffIterZero va (e r) (1 - t.cartanMatrix s r).natAbs (e s) = 0 ∧
            ncoeffIterZero va (f r) (1 - t.cartanMatrix s r).natAbs (f s) = 0) ∧
          (∀ r, ((va.field (h r))[[1]]) (h r) =
            (((2 : ℚ) * (k : ℚ) * t.lacingNumber / t.rootLength r : ℚ) : ℂ) • va.vacuum) :=
  Iff.rfl

/-- Definitional expansion of `HasWeightOneDecomposition`. -/
theorem hasWeightOneDecomposition_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    {va : FormalVertexAxioms ℂ V} {wt : ℤ → Submodule ℂ V}
    {factors : List (DynkinType × ℕ)} :
    HasWeightOneDecomposition va wt factors ↔
      ∃ sub : Fin factors.length → Submodule ℂ V,
        (∀ i, HasSimpleWeightOneFactor va wt (sub i) (factors[i].1) (factors[i].2)) ∧
        (∀ i j, i ≠ j → ∀ u ∈ sub i, ∀ v ∈ sub j, ((va.field u)[[0]]) v = 0) ∧
        DirectSum.IsInternal (fun i ↦ (sub i).submoduleOf (wt 1)) :=
  Iff.rfl

/-- Every simple component in a weight-one decomposition has a valid Dynkin type. -/
theorem HasWeightOneDecomposition.valid_of_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    {va : FormalVertexAxioms ℂ V} {wt : ℤ → Submodule ℂ V}
    {factors : List (DynkinType × ℕ)} (h : HasWeightOneDecomposition va wt factors)
    {p : DynkinType × ℕ} (hp : p ∈ factors) : p.1.Valid := by
  obtain ⟨sub, hfac, -⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact (hfac ⟨i, hi⟩).1

/-- Every simple component in a weight-one decomposition has strictly positive level. -/
theorem HasWeightOneDecomposition.pos_of_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    {va : FormalVertexAxioms ℂ V} {wt : ℤ → Submodule ℂ V}
    {factors : List (DynkinType × ℕ)} (h : HasWeightOneDecomposition va wt factors)
    {p : DynkinType × ℕ} (hp : p ∈ factors) : 0 < p.2 := by
  obtain ⟨sub, hfac, -⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact (hfac ⟨i, hi⟩).2.1

private lemma sum_lieDimNat_eq (factors : List (DynkinType × ℕ)) :
    (∑ i : Fin factors.length, lieDimNat factors[i].1) =
      totalDimNat (factors.map Prod.fst) := by
  induction factors with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, List.map_cons, totalDimNat_cons, Fin.sum_univ_succ]
    rw [← ih]
    simp

/-- Dimension formula (under standard Lean axioms): the complex dimension of `wt 1` equals the
sum of simple Lie algebra dimensions `totalDimNat (factors.map Prod.fst)`. -/
theorem HasWeightOneDecomposition.finrank_wt_one {V : Type} [AddCommGroup V] [Module ℂ V]
    {va : FormalVertexAxioms ℂ V} {wt : ℤ → Submodule ℂ V}
    {factors : List (DynkinType × ℕ)} (h : HasWeightOneDecomposition va wt factors) :
    Module.finrank ℂ (wt 1) = totalDimNat (factors.map Prod.fst) := by
  rcases h with ⟨sub, hfac, -, hint⟩
  have hcomp : ∀ i : Fin factors.length,
      Module.finrank ℂ ((sub i).submoduleOf (wt 1)) = lieDimNat factors[i].1 := fun i ↦ by
    rw [LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe (hfac i).2.2.1),
      (hfac i).2.2.2.2.1]
  let hfin : ∀ i : Fin factors.length, Module.Finite ℂ ((sub i).submoduleOf (wt 1)) := fun i ↦
    Module.finite_of_finrank_pos (by
      rw [hcomp i]
      exact Nat.lt_of_lt_of_le (by decide) (three_le_lieDimNat (hfac i).1))
  have hds : Module.finrank ℂ (wt 1) =
      ∑ i : Fin factors.length, Module.finrank ℂ ((sub i).submoduleOf (wt 1)) := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hint)]
    exact @Module.finrank_directSum _ _ _ _ _
      (fun i ↦ ((sub i).submoduleOf (wt 1))) _ _ _ hfin
  rw [hds, Finset.sum_congr rfl fun i _ ↦ hcomp i, sum_lieDimNat_eq]

/-- Non-abelianness (under standard Lean axioms): any nonempty simple affine decomposition
implies `HasNonAbelianWeightOne va wt`. -/
theorem HasWeightOneDecomposition.hasNonAbelianWeightOne {V : Type} [AddCommGroup V] [Module ℂ V]
    {va : FormalVertexAxioms ℂ V} {wt : ℤ → Submodule ℂ V}
    {factors : List (DynkinType × ℕ)} (h : HasWeightOneDecomposition va wt factors)
    (hne : factors ≠ []) (hvac : va.vacuum ≠ 0) : HasNonAbelianWeightOne va wt := by
  obtain ⟨sub, hfac, -⟩ := h
  have hlen : 0 < factors.length := List.length_pos_of_ne_nil hne
  let i0 : Fin factors.length := ⟨0, hlen⟩
  obtain ⟨hv, hk, hle, _, _, e, f, hvec, hmem, _, _, _, hef, _, hnorm⟩ := hfac i0
  let r0 : Fin (factors[0].1).rank := ⟨0, DynkinType.rank_pos hv⟩
  have h0_ne : hvec r0 ≠ 0 := by
    intro hzero
    have h1 := hnorm r0
    rw [hzero, map_zero] at h1
    change (0 : V) = _ at h1
    have hpos_rat : (0 : ℚ) < (2 : ℚ) * (factors[0].2 : ℚ) *
        (factors[0].1).lacingNumber / (factors[0].1).rootLength r0 := by
      have hk_pos : (0 : ℚ) < (factors[0].2 : ℚ) := Nat.cast_pos.mpr hk
      have hlac_pos : (0 : ℚ) < ((factors[0].1).lacingNumber : ℤ) := by
        rw [← intCast_lacingNat, Int.cast_natCast]
        exact Nat.cast_pos.mpr (lacingNat_pos factors[0].1)
      have hlen_pos : (0 : ℚ) < (factors[0].1).rootLength r0 := by
        exact_mod_cast DynkinType.rootLength_pos (factors[0].1) r0
      positivity
    have hscalar_ne : (((2 : ℚ) * (factors[0].2 : ℚ) *
        (factors[0].1).lacingNumber / (factors[0].1).rootLength r0 : ℚ) : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr hpos_rat.ne'
    have hvac_eq : va.vacuum = 0 := by
      rcases smul_eq_zero.mp h1.symm with hs | hv0
      · exact absurd hs hscalar_ne
      · exact hv0
    exact hvac hvac_eq
  refine ⟨⟨e r0, hle (hmem r0).1⟩, ⟨f r0, hle (hmem r0).2.1⟩, ?_⟩
  simpa [hef r0 r0] using h0_ne

end AffineDecomposition

/-! ### 4. Bundled `HolomorphicC24VOA`, fixed-point subalgebras, and isomorphism classes -/

/-- A bundled **strongly regular holomorphic vertex operator algebra of central charge `24`**. -/
structure HolomorphicC24VOA : Type 1 where
  /-- Underlying complex state space of the VOA. -/
  carrier : Type
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- Complex vector space structure on `carrier`. -/
  [module : Module ℂ carrier]
  /-- Formal vertex algebra structure on `carrier`. -/
  va : FormalVertexAxioms ℂ carrier
  /-- Virasoro conformal vector of central charge `24`. -/
  ω : carrier
  /-- Conformal weight grading $V = \bigoplus_{n \in \mathbb{Z}} V_{(n)}$. -/
  wt : ℤ → Submodule ℂ carrier
  /-- Witness that `(va, ω, wt)` is strongly regular and holomorphic of central charge `24`. -/
  isHolomorphic : IsStronglyRegularHolomorphic va ω 24 wt

attribute [instance] HolomorphicC24VOA.addCommGroup HolomorphicC24VOA.module

namespace HolomorphicC24VOA

/-- Coerce a bundled `HolomorphicC24VOA` to its underlying state type. -/
instance : CoeSort HolomorphicC24VOA Type := ⟨HolomorphicC24VOA.carrier⟩

/-- A `HolomorphicC24VOA` has **non-abelian weight-one Lie algebra** if $0$-mode multiplication on
$V_{(1)}$ does not identically vanish. -/
@[expose] def HasNonAbelianWeightOne (V : HolomorphicC24VOA) : Prop :=
  HolomorphicC24.HasNonAbelianWeightOne V.va V.wt

/-- Predicate characterizing a strongly regular holomorphic $c = 24$ VOA of Leech type:
nonzero abelian weight-$1$ Lie algebra. -/
@[expose] def IsLeechVOA (V : HolomorphicC24VOA) : Prop :=
  ¬ V.HasNonAbelianWeightOne ∧ V.wt 1 ≠ ⊥

/-- Predicate characterizing a strongly regular holomorphic $c = 24$ VOA of rootful Niemeier type
`r : TauCeti.RootfulNiemeierType`: non-abelian weight-$1$ Lie algebra with level-$1$ simple affine
decomposition matching `r`. -/
@[expose] def IsNiemeierVOA (r : RootfulNiemeierType) (V : HolomorphicC24VOA) : Prop :=
  V.HasNonAbelianWeightOne ∧
    HolomorphicC24.HasWeightOneDecomposition V.va V.wt (r.components.map fun c ↦ (c.1, 1))

/-- Predicate characterizing the lattice VOA associated with a rank-$24$ even unimodular lattice
`P : IntegralLattice (Fin 24 → ℚ)`. -/
@[expose] def IsLatticeVOA (P : IntegralLattice (Fin 24 → ℚ)) (V : HolomorphicC24VOA) : Prop :=
  (Nonempty (IntegralLattice.Isometry P leechLattice) ∧ IsLeechVOA V) ∨
    (∃ r : RootfulNiemeierType,
      Nonempty (IntegralLattice.Isometry P r.lattice) ∧ IsNiemeierVOA r V)

/-- An **isomorphism** of strongly regular holomorphic $c = 24$ VOAs is a formal vertex algebra
equivalence preserving the conformal vector. -/
structure Iso (V₁ V₂ : HolomorphicC24VOA) : Type where
  /-- Underlying equivalence of formal vertex algebras. -/
  toEquiv : FormalVertexEquiv V₁.va V₂.va
  /-- Preservation of the conformal vector $\omega$. -/
  map_omega : toEquiv V₁.ω = V₂.ω

/-- Extensionality for `HolomorphicC24VOA.Iso`: isomorphisms agreeing on the underlying state space
are equal. -/
@[ext]
theorem Iso.ext {V₁ V₂ : HolomorphicC24VOA} {e₁ e₂ : Iso V₁ V₂}
    (h : ∀ x : V₁, e₁.toEquiv x = e₂.toEquiv x) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr 1
  exact FormalVertexEquiv.ext h

/-- Identity isomorphism of a `HolomorphicC24VOA`. -/
@[expose, refl]
def Iso.refl (V : HolomorphicC24VOA) : Iso V V where
  toEquiv := FormalVertexEquiv.refl V.va
  map_omega := FormalVertexEquiv.refl_apply (A := V.va) V.ω

/-- Inverse isomorphism of a `HolomorphicC24VOA.Iso`. -/
@[expose, symm]
def Iso.symm {V₁ V₂ : HolomorphicC24VOA} (e : Iso V₁ V₂) : Iso V₂ V₁ where
  toEquiv := e.toEquiv.symm
  map_omega := by rw [← e.map_omega, FormalVertexEquiv.symm_apply_apply]

/-- Composition of two `HolomorphicC24VOA.Iso`s. -/
@[expose, trans]
def Iso.trans {V₁ V₂ V₃ : HolomorphicC24VOA} (e₁ : Iso V₁ V₂) (e₂ : Iso V₂ V₃) : Iso V₁ V₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_omega := by
    simp only [FormalVertexEquiv.trans_apply, e₁.map_omega, e₂.map_omega]

/-- Automorphism group structure on `HolomorphicC24VOA.Iso V V`, with `(f * g).toEquiv x =
f.toEquiv (g.toEquiv x)`. -/
instance instGroupIso (V : HolomorphicC24VOA) : Group (Iso V V) where
  mul f g := g.trans f
  one := Iso.refl V
  inv f := f.symm
  mul_assoc a b c := Iso.ext fun x ↦ by
    change (c.trans (b.trans a)).toEquiv x = ((c.trans b).trans a).toEquiv x
    simp only [Iso.trans, FormalVertexEquiv.trans_apply]
  one_mul a := Iso.ext fun x ↦ by
    change (a.trans (Iso.refl V)).toEquiv x = a.toEquiv x
    simp only [Iso.trans, Iso.refl, FormalVertexEquiv.trans_apply, FormalVertexEquiv.refl_apply]
  mul_one a := Iso.ext fun x ↦ by
    change ((Iso.refl V).trans a).toEquiv x = a.toEquiv x
    simp only [Iso.trans, Iso.refl, FormalVertexEquiv.trans_apply, FormalVertexEquiv.refl_apply]
  inv_mul_cancel f := Iso.ext fun x ↦ by
    change (f.trans f.symm).toEquiv x = (Iso.refl V).toEquiv x
    simp only [Iso.trans, Iso.symm, Iso.refl, FormalVertexEquiv.trans_apply,
      FormalVertexEquiv.refl_apply, FormalVertexEquiv.symm_apply_apply]

@[simp]
theorem Iso.one_apply {V : HolomorphicC24VOA} (x : V) :
    ((1 : Iso V V).toEquiv) x = x := by
  change (Iso.refl V).toEquiv x = x
  exact FormalVertexEquiv.refl_apply (A := V.va) x

@[simp]
theorem Iso.mul_apply {V : HolomorphicC24VOA} (f g : Iso V V) (x : V) :
    ((f * g).toEquiv) x = f.toEquiv (g.toEquiv x) := by
  change (g.trans f).toEquiv x = f.toEquiv (g.toEquiv x)
  exact FormalVertexEquiv.trans_apply g.toEquiv f.toEquiv x

@[simp]
theorem Iso.inv_apply {V : HolomorphicC24VOA} (f : Iso V V) (x : V) :
    (f⁻¹.toEquiv) x = f.toEquiv.symm x := by
  change f.symm.toEquiv x = f.toEquiv.symm x
  rfl

@[simp]
theorem Iso.symm_apply {V₁ V₂ : HolomorphicC24VOA} (e : Iso V₁ V₂) (x : V₂) :
    e.symm.toEquiv x = e.toEquiv.symm x :=
  rfl

@[simp]
theorem Iso.trans_apply {V₁ V₂ V₃ : HolomorphicC24VOA} (e₁ : Iso V₁ V₂) (e₂ : Iso V₂ V₃)
    (x : V₁) : (e₁.trans e₂).toEquiv x = e₂.toEquiv (e₁.toEquiv x) :=
  FormalVertexEquiv.trans_apply e₁.toEquiv e₂.toEquiv x

/-- An isomorphism of holomorphic VOAs intertwines the conformal weight grading $L_0 = \omega_{(1)}$
and therefore preserves homogeneous conformal weights. -/
theorem Iso.map_wt_mem {V₁ V₂ : HolomorphicC24VOA} (e : Iso V₁ V₂) {n : ℤ} {v : V₁}
    (hv : v ∈ V₁.wt n) : e.toEquiv v ∈ V₂.wt n := by
  have h1 := V₁.isHolomorphic.isCFTTypeVOA.isGradingRestricted
  have h2 := V₂.isHolomorphic.isCFTTypeVOA.isGradingRestricted
  refine (h2.mem_weight_iff n (e.toEquiv v)).mpr ?_
  have hl0 : (V₂.va.virasoroMode V₂.ω 0) (e.toEquiv v) =
      e.toEquiv ((V₁.va.virasoroMode V₁.ω 0) v) := by
    rw [← e.map_omega, FormalVertexAxioms.virasoroMode_apply, FormalVertexAxioms.virasoroMode_apply,
      e.toEquiv.map_ncoeff]
  rw [hl0, h1.eigenspace n hv, map_smul]

/-- Homogeneous conformal-weight linear equivalence induced by a `HolomorphicC24VOA.Iso`. -/
def Iso.wtLinearEquiv {V₁ V₂ : HolomorphicC24VOA} (e : Iso V₁ V₂) (n : ℤ) :
    V₁.wt n ≃ₗ[ℂ] V₂.wt n where
  toFun v := ⟨e.toEquiv v, e.map_wt_mem v.2⟩
  invFun w := ⟨e.symm.toEquiv w, e.symm.map_wt_mem w.2⟩
  left_inv v := Subtype.ext (e.toEquiv.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.toEquiv.apply_symm_apply w.1)
  map_add' u v := Subtype.ext (map_add e.toEquiv u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul e.toEquiv c v.1)

/-- Two `HolomorphicC24VOA`s are **isomorphic** when there exists a `HolomorphicC24VOA.Iso`
between them. -/
@[expose] def IsIso (V₁ V₂ : HolomorphicC24VOA) : Prop :=
  Nonempty (Iso V₁ V₂)

/-- Definitional expansion of `HolomorphicC24VOA.IsIso`. -/
theorem isIso_iff (V₁ V₂ : HolomorphicC24VOA) : V₁.IsIso V₂ ↔ Nonempty (Iso V₁ V₂) :=
  Iff.rfl

/-- Isomorphism of `HolomorphicC24VOA`s is reflexive. -/
@[refl, simp]
theorem isIso_refl (V : HolomorphicC24VOA) : V.IsIso V :=
  ⟨Iso.refl V⟩

/-- Isomorphism of `HolomorphicC24VOA`s is symmetric. -/
@[symm]
theorem isIso_symm {V₁ V₂ : HolomorphicC24VOA} (h : V₁.IsIso V₂) : V₂.IsIso V₁ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

/-- Dot-notation alias for `isIso_symm`. -/
theorem IsIso.symm {V₁ V₂ : HolomorphicC24VOA} (h : V₁.IsIso V₂) : V₂.IsIso V₁ :=
  isIso_symm h

/-- Isomorphism of `HolomorphicC24VOA`s is transitive. -/
@[trans]
theorem isIso_trans {V₁ V₂ V₃ : HolomorphicC24VOA} (h₁ : V₁.IsIso V₂) (h₂ : V₂.IsIso V₃) :
    V₁.IsIso V₃ :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩

/-- Dot-notation alias for `isIso_trans`. -/
theorem IsIso.trans {V₁ V₂ V₃ : HolomorphicC24VOA} (h₁ : V₁.IsIso V₂) (h₂ : V₂.IsIso V₃) :
    V₁.IsIso V₃ :=
  isIso_trans h₁ h₂

/-- `HolomorphicC24VOA.IsIso` is an equivalence relation on `HolomorphicC24VOA`. -/
theorem equivalence_isIso : Equivalence IsIso where
  refl := isIso_refl
  symm := isIso_symm
  trans := isIso_trans

/-- Isomorphic holomorphic $c = 24$ VOAs simultaneously have or fail to have non-abelian
weight-one Lie algebras. -/
theorem hasNonAbelianWeightOne_iff_of_isIso {V₁ V₂ : HolomorphicC24VOA} (h : V₁.IsIso V₂) :
    V₁.HasNonAbelianWeightOne ↔ V₂.HasNonAbelianWeightOne := by
  suffices hfwd : ∀ A B : HolomorphicC24VOA, A.IsIso B →
      A.HasNonAbelianWeightOne → B.HasNonAbelianWeightOne from
    ⟨hfwd V₁ V₂ h, hfwd V₂ V₁ (isIso_symm h)⟩
  rintro A B ⟨e⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩, hne⟩
  refine ⟨⟨e.toEquiv a, e.map_wt_mem ha⟩, ⟨e.toEquiv b, e.map_wt_mem hb⟩, ?_⟩
  rw [← e.toEquiv.map_ncoeff]
  exact fun hzero ↦ hne (e.toEquiv.injective (by simpa using hzero))

/-- Isomorphic holomorphic $c = 24$ VOAs have equal conformal weight dimensions in every integer
degree `n : ℤ`. -/
theorem finrank_wt_eq_of_isIso {V₁ V₂ : HolomorphicC24VOA} (h : V₁.IsIso V₂) (n : ℤ) :
    Module.finrank ℂ (V₁.wt n) = Module.finrank ℂ (V₂.wt n) :=
  let ⟨e⟩ := h
  LinearEquiv.finrank_eq (e.wtLinearEquiv n)

/-- Isomorphic holomorphic $c = 24$ VOAs have equal weight-$1$ Lie algebra dimensions. -/
theorem finrank_wt_one_eq_of_isIso {V₁ V₂ : HolomorphicC24VOA} (h : V₁.IsIso V₂) :
    Module.finrank ℂ (V₁.wt 1) = Module.finrank ℂ (V₂.wt 1) :=
  finrank_wt_eq_of_isIso h 1

end HolomorphicC24VOA

section FixedSubVOA

/-- The fixed-point submodule $A^g = \{ v \in U \mid g(v) = v \}$ of an automorphism
`g : FormalVertexEquiv A A`. -/
@[expose] def fixedSubmodule {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) : Submodule ℂ U where
  carrier := { v : U | g v = v }
  zero_mem' := map_zero g
  add_mem' {u v} hu hv := by change g (u + v) = u + v; rw [map_add, hu, hv]
  smul_mem' c {v} hv := by change g (c • v) = c • v; rw [map_smul, hv]

@[simp]
theorem mem_fixedSubmodule_iff {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) (v : U) :
    v ∈ fixedSubmodule A g ↔ g v = v :=
  Iff.rfl

/-- The fixed-point subspace `fixedSubmodule A g` is a vertex subalgebra of `A`. -/
theorem isVertexSubalgebra_fixedSubmodule {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) :
    PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra A (fixedSubmodule A g) := by
  rw [PaperLib.Algebra.Vertex.FormalVertexAxioms.isVertexSubalgebra_iff]
  refine ⟨g.map_vacuum, fun a ha b hb n ↦ ?_⟩
  rw [mem_fixedSubmodule_iff] at ha hb ⊢
  rw [g.map_ncoeff, ha, hb]

/-- The orbifold fixed-point vertex subalgebra $A^g$ equipped with its induced
`FormalVertexAxioms ℂ` structure. -/
@[expose] def fixedVOA {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) :
    FormalVertexAxioms ℂ (fixedSubmodule A g) :=
  (isVertexSubalgebra_fixedSubmodule A g).formalVertexAxioms

/-- The conformal vector $\omega$ viewed inside the fixed-point subalgebra `fixedSubmodule V.va
g.toEquiv` for an automorphism `g : HolomorphicC24VOA.Iso V V`. -/
@[expose] def fixedOmega (V : HolomorphicC24VOA) (g : HolomorphicC24VOA.Iso V V) :
    fixedSubmodule V.va g.toEquiv :=
  ⟨V.ω, g.map_omega⟩

/-- The vector `fixedOmega V g` is a conformal vector of central charge `24` in the fixed-point
subalgebra `fixedVOA V.va g.toEquiv`. -/
theorem isConformalVector_fixedVOA (V : HolomorphicC24VOA) (g : HolomorphicC24VOA.Iso V V) :
    (fixedVOA V.va g.toEquiv).IsConformalVector (fixedOmega V g) 24 := by
  have hsub := isVertexSubalgebra_fixedSubmodule V.va g.toEquiv
  have hc := (V.va.isConformalVector_iff_field V.ω 24).mp
    V.isHolomorphic.isCFTTypeVOA.isConformalVector
  rw [FormalVertexAxioms.isConformalVector_iff_field]
  refine ⟨LinearMap.ext fun x ↦ Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_,
    Subtype.ext ?_, fun j hj ↦ Subtype.ext ?_⟩
  · change (((hsub.formalVertexAxioms.field (fixedOmega V g))[[0]]) x : V) =
      (hsub.formalVertexAxioms.translation x : V)
    rw [hsub.coe_ncoeff_formalVertexAxioms_field_apply, hsub.coe_formalVertexAxioms_translation]
    exact LinearMap.congr_fun hc.1 x.1
  · change (((hsub.formalVertexAxioms.field (fixedOmega V g))[[1]]) (fixedOmega V g) : V) =
      ((2 : ℂ) • fixedOmega V g : V)
    rw [hsub.coe_ncoeff_formalVertexAxioms_field_apply]
    exact hc.2.1
  · change (((hsub.formalVertexAxioms.field (fixedOmega V g))[[2]]) (fixedOmega V g) : V) = 0
    rw [hsub.coe_ncoeff_formalVertexAxioms_field_apply]
    exact hc.2.2.1
  · change (((hsub.formalVertexAxioms.field (fixedOmega V g))[[3]]) (fixedOmega V g) : V) =
      ((24 : ℂ) / 2) • (hsub.formalVertexAxioms.vacuum : V)
    rw [hsub.coe_ncoeff_formalVertexAxioms_field_apply, hsub.formalVertexAxioms_vacuum]
    exact hc.2.2.2.1
  · change (((hsub.formalVertexAxioms.field (fixedOmega V g))[[j]]) (fixedOmega V g) : V) = 0
    rw [hsub.coe_ncoeff_formalVertexAxioms_field_apply]
    exact hc.2.2.2.2 j hj

/-- Canonical conformal vertex algebra equivalence between `fixedVOA V.va g.toEquiv` and `V.va`
when `g = 1`. -/
@[expose]
def fixedVOAEquivSelfOfEqOne (V : HolomorphicC24VOA) {g : HolomorphicC24VOA.Iso V V}
    (hg : g = 1) : FormalVertexEquiv (fixedVOA V.va g.toEquiv) V.va :=
  let hsub := isVertexSubalgebra_fixedSubmodule V.va g.toEquiv
  let eLin : fixedSubmodule V.va g.toEquiv ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective hsub.subtypeHom.toLinearMap
      ⟨hsub.subtypeHom_injective, fun v ↦
        ⟨⟨v, by rw [mem_fixedSubmodule_iff, hg, HolomorphicC24VOA.Iso.one_apply]⟩,
          hsub.subtypeHom_apply _⟩⟩
  { toLinearEquiv := eLin
    map_vacuum' := hsub.subtypeHom.map_vacuum
    map_ncoeff' := fun a b n ↦ hsub.subtypeHom.map_ncoeff a b n }

@[simp]
theorem fixedVOAEquivSelfOfEqOne_fixedOmega (V : HolomorphicC24VOA)
    {g : HolomorphicC24VOA.Iso V V} (hg : g = 1) :
    fixedVOAEquivSelfOfEqOne V hg (fixedOmega V g) = V.ω := by
  dsimp [fixedVOAEquivSelfOfEqOne]
  exact (isVertexSubalgebra_fixedSubmodule V.va g.toEquiv).subtypeHom_apply (fixedOmega V g)

/-- If two `HolomorphicC24VOA`s have conformally equivalent fixed-point subalgebras under trivial
automorphisms `g₁ = 1` and `g₂ = 1`, then the ambient holomorphic VOAs are isomorphic. -/
theorem holomorphicC24VOA_isIso_of_fixedVOA_one_equiv {V₁ V₂ : HolomorphicC24VOA}
    {g₁ : HolomorphicC24VOA.Iso V₁ V₁} {g₂ : HolomorphicC24VOA.Iso V₂ V₂}
    (hg₁ : g₁ = 1) (hg₂ : g₂ = 1)
    (e : FormalVertexEquiv (fixedVOA V₁.va g₁.toEquiv) (fixedVOA V₂.va g₂.toEquiv))
    (he : e (fixedOmega V₁ g₁) = fixedOmega V₂ g₂) :
    V₁.IsIso V₂ := by
  refine ⟨⟨((fixedVOAEquivSelfOfEqOne V₁ hg₁).symm.trans e).trans
    (fixedVOAEquivSelfOfEqOne V₂ hg₂), ?_⟩⟩
  simp only [FormalVertexEquiv.trans_apply]
  have h1 : (fixedVOAEquivSelfOfEqOne V₁ hg₁).symm V₁.ω = fixedOmega V₁ g₁ := by
    rw [← fixedVOAEquivSelfOfEqOne_fixedOmega V₁ hg₁]
    exact (fixedVOAEquivSelfOfEqOne V₁ hg₁).symm_apply_apply (fixedOmega V₁ g₁)
  rw [h1, he, fixedVOAEquivSelfOfEqOne_fixedOmega]

end FixedSubVOA

/-- Canonical setoid on `HolomorphicC24VOA` given by VOA isomorphism. -/
def holomorphicC24Setoid : Setoid HolomorphicC24VOA where
  r := HolomorphicC24VOA.IsIso
  iseqv := HolomorphicC24VOA.equivalence_isIso

/-- The type of **isomorphism classes of strongly regular holomorphic VOAs of central charge
`24`**. -/
def HolomorphicC24IsoClass : Type 1 :=
  Quotient holomorphicC24Setoid

/-- The subtype of strongly regular holomorphic $c = 24$ VOAs with **non-abelian weight-one Lie
algebra** ($V_{(1)} \ne 0$). -/
def NonAbelianHolomorphicC24VOA : Type 1 :=
  { V : HolomorphicC24VOA // V.HasNonAbelianWeightOne }

/-- Canonical setoid on `NonAbelianHolomorphicC24VOA` given by VOA isomorphism. -/
def nonAbelianHolomorphicC24Setoid : Setoid NonAbelianHolomorphicC24VOA where
  r V₁ V₂ := V₁.1.IsIso V₂.1
  iseqv :=
    { refl := fun V ↦ HolomorphicC24VOA.isIso_refl V.1
      symm := fun h ↦ HolomorphicC24VOA.isIso_symm h
      trans := fun h₁ h₂ ↦ HolomorphicC24VOA.isIso_trans h₁ h₂ }

/-- The type of **isomorphism classes of strongly regular holomorphic VOAs of central charge `24`
with non-abelian weight-one Lie algebra**. -/
def NonAbelianHolomorphicC24IsoClass : Type 1 :=
  Quotient nonAbelianHolomorphicC24Setoid

/-! ### 5. Non-vacuity and sharpness witnesses on `ℂ` (under standard Lean axioms) -/

section ComplexWitnesses

/-- The canonical weight grading on the one-dimensional complex commutative vertex algebra `ℂ`,
placing all of `ℂ` in weight `0` and `⊥` in every nonzero weight. -/
@[expose] def zeroDerivationComplexGrading (n : ℤ) : Submodule ℂ ℂ :=
  if n = 0 then ⊤ else ⊥

@[simp]
theorem zeroDerivationComplexGrading_zero : zeroDerivationComplexGrading 0 = ⊤ :=
  rfl

@[simp]
theorem zeroDerivationComplexGrading_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    zeroDerivationComplexGrading n = ⊥ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- On the one-dimensional complex vertex algebra `(0 : Derivation ℂ ℂ ℂ).formalVertexAxioms`,
every negative mode vanishes, so $C_2(\mathbb{C}) = \bot$. -/
@[simp]
theorem c2Submodule_zeroDerivation_complex :
    c2Submodule (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms = ⊥ := by
  rw [c2Submodule, Submodule.span_eq_bot]
  rintro x ⟨a, b, rfl⟩
  rw [show (-2 : ℤ) = -((1 : ℕ) : ℤ) - 1 by decide,
    Derivation.ncoeff_formalVertexAxioms_field_neg]
  simp

/-- The one-dimensional complex vertex algebra `(0 : Derivation ℂ ℂ ℂ).formalVertexAxioms` is
$C_2$-cofinite. -/
theorem isC2Cofinite_zeroDerivation_complex :
    IsC2Cofinite (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms := by
  rw [isC2Cofinite_iff, c2Submodule_zeroDerivation_complex]
  infer_instance

/-- The one-dimensional complex vertex algebra `(0 : Derivation ℂ ℂ ℂ).formalVertexAxioms` is
simple. -/
theorem isSimple_zeroDerivation_complex :
    (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms.IsSimple := by
  rw [isSimple_iff]
  refine ⟨inferInstance, fun I _ ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact Or.inr (eq_top_iff.mpr fun y _ ↦
      by simpa [smul_eq_mul, inv_mul_cancel_right₀ hx0] using I.smul_mem (y * x⁻¹) hxI)

/-- Positive CFT-type VOA witness: `(0 : Derivation ℂ ℂ ℂ).formalVertexAxioms` with conformal
vector `0` and central charge `0` is a CFT-type VOA. -/
theorem isCFTTypeVOA_zeroDerivation_complex :
    IsCFTTypeVOA (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms 0 0 zeroDerivationComplexGrading := by
  have hL0 : (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms.virasoroMode 0 0 = 0 := by
    ext
    simp
  refine ⟨?_, ?_, fun n hn ↦ zeroDerivationComplexGrading_of_ne_zero hn.ne, ?_⟩
  · rw [isConformalVector_iff]
    refine ⟨?_, ?_, ?_, ?_, fun j _ ↦ ?_⟩ <;> simp
  · rw [hL0]
    exact isGradingRestricted_zero_derivation_complex.1
  · rw [zeroDerivationComplexGrading_zero, finrank_top, Module.finrank_self]

/-- Non-abelian weight-one negative witness: on `(0 : Derivation ℂ ℂ ℂ).formalVertexAxioms`,
the weight-$1$ space vanishes, so `HasNonAbelianWeightOne` is false. -/
theorem not_hasNonAbelianWeightOne_zeroDerivation_complex :
    HasNonAbelianWeightOne (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms
      zeroDerivationComplexGrading → False :=
  not_hasNonAbelianWeightOne_of_wt_one_eq_bot (zeroDerivationComplexGrading_of_ne_zero one_ne_zero)

/-- Central-charge sharpness counterexample: `(0 : Derivation ℂ ℂ ℂ).formalVertexAxioms` is
simple, $C_2$-cofinite, and of CFT type with central charge `0`, hence cannot have central
charge `24`. -/
theorem not_isCFTTypeVOA_twentyFour_zeroDerivation_complex :
    ¬ IsCFTTypeVOA (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms 0 24 zeroDerivationComplexGrading := by
  intro h24
  have hEq : (0 : ℂ) = 24 :=
    isCFTTypeVOA_zeroDerivation_complex.centralCharge_unique h24
  norm_num at hEq

end ComplexWitnesses

end PaperLib.VertexOperatorAlgebra.HolomorphicC24
