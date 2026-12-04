/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Newton Polygons and Stratification of the Genus-2 Siegel Modular Threefold

Formalizes the Newton polygon theory of genus-$2$ principally polarized abelian surfaces over
$\mathbb{F}_p$ and the resulting stratification of the special fiber
$\mathcal{A}_2 \otimes \mathbb{F}_p$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Symmetric Genus-2 Slope Sequences and Dieudonné--Manin Classification**: defines rational
   slope quadruples `NewtonPolySlopes`, lower convex polygon vertices `newtonPolyVertex`,
   symplectic reflection symmetry `NewtonPolyIsSymm`, and break-point integrality
   `NewtonPolyHasIntegralBreaks`. Proves from first principles that there are exactly three
   symmetric genus-$2$ Newton polygons: ordinary $(0, 0, 1, 1)$, $p$-rank $1$
   $(0, 1/2, 1/2, 1)$, and supersingular $(1/2, 1/2, 1/2, 1/2)$, together with convexity and
   the reflection identity $y_{4 - k} - y_k = 2 - k$.
2. **The Four Geometric Newton-Type Strata and Oort's Lattice-Point Formula**: models the three
   Newton polygons (`NewtonPolyPolygon`) and the four geometric strata (`NewtonPolyStratum`:
   ordinary, $p$-rank $1$, supersingular with $a = 1$, and superspecial with $a = 2$), defines the
   Oort lattice-point sets $\diamondsuit(\nu)$ and complementary Hodge--Newton gap points in
   $\mathbb{Z}^2$, proves exact complementarity $\dim + \mathrm{codim} = 3$, and recovers the
   exact dimensions $(3, 2, 1, 0)$ and codimensions $(0, 1, 2, 3)$ on
   $\mathcal{A}_2 \otimes \mathbb{F}_p$.
3. **Mazur's Inequality, Integral Frobenius Minors, and Weil Polynomial Hulls**: proves Mazur's
   inequality $y_\nu(k) \ge y_{\mathrm{Hodge}}(k)$ with endpoint coincidence $y_\nu(4) = 2$ for
   every symmetric slope sequence, proves integral $p$-power divisibility of $3 \times 3$ and
   $4 \times 4$ principal minors of Frobenius matrices $U \cdot \mathrm{diag}(1, 1, p, p)$, and
   constructs the exact lower convex hull of the $p$-adic valuation points of a genus-$2$ Weil
   polynomial $T^4 - a_1 T^3 + a_2 T^2 - p a_1 T + p^2 \in \mathbb{Z}[T]$, proving its universal
   convexity property and exact trichotomy by $p \mid a_1$ and $p \mid a_2$.
4. **Grothendieck--Katz Specialization Partial Order**: proves that the polygon-above relation
   `NewtonPolyLiesAbove` defines a partial order on slope sequences, constructs explicit
   linear orders on `NewtonPolyPolygon` and `NewtonPolyStratum` matching Zariski closure
   inclusions, and proves monotonicity of dimension, antitone codimension, and unit-codimension
   covering steps.
5. **Ground Realizations ($p = 2, 3, 5, 7$) and Sharpness Suite**: realizes all three Newton
   polygons by explicit Weil polynomials for every prime $p$ (specialized at $p = 2, 3, 5, 7$)
   and proves sharpness of break-point integrality, Mazur's lower bound, symplectic symmetry, and
   the $a$-number refinement separating supersingular and superspecial strata.

## Main definitions

* `NewtonPolySlopes`, `newtonPolyVertex`, `newtonPolyOrdSlopes`, `newtonPolyPRankOneSlopes`,
  `newtonPolySupersingSlopes`, `newtonPolyHodgeSlopes`, `NewtonPolyIsSymm`, `NewtonPolyIsBreak`,
  `NewtonPolyHasIntegralBreaks`, `newtonPolyPRank`.
* `NewtonPolyPolygon`, `NewtonPolyStratum`, `newtonPolySlopesOfPolygon`,
  `newtonPolyStratumToPolygon`, `newtonPolyStratumSlopes`, `newtonPolyStratumPRank`,
  `newtonPolyStratumANumber`, `newtonPolyOortTriangle`, `newtonPolyOortDimPoints`,
  `newtonPolyOortCodimPoints`, `newtonPolyPolygonDim`, `newtonPolyPolygonCodim`,
  `newtonPolyStratumCodim`, `newtonPolyStratumDim`.
* `NewtonPolyLiesAbove`, `NewtonPolySatisfiesMazur`, `newtonPolyFrobMat`, `newtonPolyCharE1`,
  `newtonPolyCharE2`, `newtonPolyMinor3`, `newtonPolyCharE3`, `newtonPolyCharE4`,
  `newtonPolyWeilPoly`, `newtonPolyPadicHeight`, `newtonPolyWeilPointVal`,
  `newtonPolyTruncVal`, `newtonPolyWeilHull`, `newtonPolyClassifyWeil`,
  `newtonPolyPolygonRank`, `newtonPolyStratumRank`.

## Main results

* `newtonPoly_vertex_zero`, `newtonPoly_vertex_explicit_and_symm`, `newtonPoly_symm_classification`,
  `newtonPoly_canonical_vertices_and_pranks`.
* `newtonPoly_oort_partition_and_counts`, `newtonPoly_stratum_invariants_and_codim`.
* `newtonPoly_mazur_inequality_symm`, `newtonPoly_mazur_matrix_minor_div`,
  `newtonPoly_weilHull_zero`, `newtonPoly_weilHull_four`,
  `newtonPoly_weilHull_universal_and_trichotomy`.
* `newtonPoly_liesAbove_partialOrder_on_monotone`, `newtonPoly_grothendieck_katz_specialization`.
* `newtonPoly_ground_realizations_and_primes`, `newtonPoly_sharpness_suite`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031.
* N. M. Katz, *Slope filtration of $F$-crystals*, Astérisque **63** (1979), 113--163.
* B. Mazur, *Frobenius and the Hodge filtration*, Bull. Amer. Math. Soc. **78** (1972),
  653--667, doi:10.1090/S0002-9904-1972-12976-8.
* B. Mazur, *Frobenius and the Hodge filtration (estimates)*, Ann. of Math. (2) **98** (1973),
  58--95, doi:10.2307/1970906.
* F. Oort, *A stratification of a moduli space of abelian varieties*, in *Moduli of Abelian
  Varieties* (Texel Island, 1999), Progr. Math. **195**, Birkhäuser, Basel, 2001, pp. 345--416,
  doi:10.1007/978-3-0348-8303-0_13.
* M. Rapoport and M. Richartz, *On the classification and specialization of $F$-isocrystals with
  additional structure*, Compositio Math. **103** (1996), no. 2, 153--181.

## Tags

Newton polygon, Hodge polygon, Mazur inequality, Grothendieck-Katz specialization,
supersingular locus, superspecial locus, Siegel modular threefold, abelian surface
-/

public section

open Matrix Finset Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Symmetric Genus-2 Slope Sequences and Dieudonné--Manin Classification -/

section SlopesAndClassification

/-- Ordered rational slope quadruple $(\nu_0, \nu_1, \nu_2, \nu_3) \in \mathbb{Q}^4$ of a
height-$4$ $F$-isocrystal (corresponding to a genus-$2$ abelian surface). -/
abbrev NewtonPolySlopes : Type :=
  Fin 4 → ℚ

/-- Cumulative lower convex polygon ordinate $y_k(\nu) = \sum_{i < k} \nu_i$ at horizontal
coordinate $k \in \{0, 1, 2, 3, 4\}$. -/
@[expose]
def newtonPolyVertex (ν : NewtonPolySlopes) (k : Fin 5) : ℚ :=
  ∑ i : Fin 4, if i.val < k.val then ν i else 0

/-- Ordinary genus-$2$ Newton polygon slopes $(0, 0, 1, 1)$. -/
@[expose]
def newtonPolyOrdSlopes : NewtonPolySlopes :=
  ![0, 0, 1, 1]

/-- Almost-ordinary ($p$-rank $1$) genus-$2$ Newton polygon slopes $(0, 1/2, 1/2, 1)$. -/
@[expose]
def newtonPolyPRankOneSlopes : NewtonPolySlopes :=
  ![0, 1 / 2, 1 / 2, 1]

/-- Supersingular genus-$2$ Newton polygon slopes $(1/2, 1/2, 1/2, 1/2)$. -/
@[expose]
def newtonPolySupersingSlopes : NewtonPolySlopes :=
  ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- Hodge polygon slopes $(0, 0, 1, 1)$ of a genus-$2$ principally polarized abelian surface. -/
@[expose]
def newtonPolyHodgeSlopes : NewtonPolySlopes :=
  ![0, 0, 1, 1]

/-- Symplectic symmetry and unit-interval monotonicity for a genus-$2$ slope quadruple:
$0 \le \nu_0 \le \nu_1 \le \nu_2 \le \nu_3 \le 1$ and $\nu_i + \nu_{3 - i} = 1$. -/
@[expose]
def NewtonPolyIsSymm (ν : NewtonPolySlopes) : Prop :=
  (∀ i : Fin 4, 0 ≤ ν i) ∧ (∀ i : Fin 4, ν i ≤ 1) ∧ Monotone ν ∧
    (∀ i : Fin 4, ν i + ν i.rev = 1)

/-- Break-point predicate on horizontal coordinates $k \in \{0, 1, 2, 3, 4\}$: endpoints $0, 4$
and interior vertices where the slope strictly increases ($\nu_{k - 1} < \nu_k$). -/
@[expose]
def NewtonPolyIsBreak (ν : NewtonPolySlopes) (k : Fin 5) : Prop :=
  k = 0 ∨ k = 4 ∨ (k = 1 ∧ ν 0 < ν 1) ∨ (k = 2 ∧ ν 1 < ν 2) ∨ (k = 3 ∧ ν 2 < ν 3)

/-- Dieudonné--Manin integrality condition: every break point of the Newton polygon has an
integer ordinate $y_k(\nu) \in \mathbb{Z}$. -/
@[expose]
def NewtonPolyHasIntegralBreaks (ν : NewtonPolySlopes) : Prop :=
  ∀ k : Fin 5, NewtonPolyIsBreak ν k → ∃ n : ℤ, newtonPolyVertex ν k = (n : ℚ)

/-- The $p$-rank of a slope sequence, defined as the multiplicity of slope $0$. -/
@[expose]
def newtonPolyPRank (ν : NewtonPolySlopes) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 ↦ ν i = 0)).card

private lemma fin5_cases : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  decide

private lemma fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

/-- Every Newton polygon begins at the origin $(0, 0)$. -/
@[simp]
theorem newtonPoly_vertex_zero (ν : NewtonPolySlopes) :
    newtonPolyVertex ν 0 = 0 := by
  simp [newtonPolyVertex]

private lemma newtonPolyVertex_val1 (ν : NewtonPolySlopes) :
    newtonPolyVertex ν 1 = ν 0 := by
  simp [newtonPolyVertex]

private lemma newtonPolyVertex_val2 (ν : NewtonPolySlopes) :
    newtonPolyVertex ν 2 = ν 0 + ν 1 := by
  simp [newtonPolyVertex, Fin.sum_univ_four]

private lemma newtonPolyVertex_val3 (ν : NewtonPolySlopes) :
    newtonPolyVertex ν 3 = ν 0 + ν 1 + ν 2 := by
  simp [newtonPolyVertex, Fin.sum_univ_four]

private lemma newtonPolyVertex_val4 (ν : NewtonPolySlopes) :
    newtonPolyVertex ν 4 = ν 0 + ν 1 + ν 2 + ν 3 := by
  simp [newtonPolyVertex, Fin.sum_univ_four]

private lemma int_cast_eq_zero_of_nonneg_lt_one {n : ℤ} {q : ℚ}
    (hq : q = (n : ℚ)) (h0 : 0 ≤ q) (h1 : q < 1) : q = 0 := by
  rw [hq] at h0 h1 ⊢
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast h0
  have hn1 : n < 1 := by exact_mod_cast h1
  have hn : n = 0 := by omega
  simp [hn]

private lemma no_int_strictly_between_zero_and_half {n : ℤ} {q : ℚ}
    (hq : q = (n : ℚ)) (h0 : 0 < q) (h1 : q < 1 / 2) : False := by
  rw [hq] at h0 h1
  have hn0 : (0 : ℤ) < n := by exact_mod_cast h0
  have h2 : (n : ℚ) < 1 := by linarith
  have hn1 : n < 1 := by exact_mod_cast h2
  omega

/-- Explicit vertex evaluation, lower convexity for monotone slopes, and symplectic endpoint
and reflection identities ($y_4 = 2$ and $y_{4 - k} - y_k = 2 - k$) for symmetric slopes. -/
theorem newtonPoly_vertex_explicit_and_symm (ν : NewtonPolySlopes) :
    newtonPolyVertex ν 0 = 0 ∧
      newtonPolyVertex ν 1 = ν 0 ∧
      newtonPolyVertex ν 2 = ν 0 + ν 1 ∧
      newtonPolyVertex ν 3 = ν 0 + ν 1 + ν 2 ∧
      newtonPolyVertex ν 4 = ν 0 + ν 1 + ν 2 + ν 3 ∧
      (Monotone ν →
        newtonPolyVertex ν 1 - newtonPolyVertex ν 0 ≤
          newtonPolyVertex ν 2 - newtonPolyVertex ν 1 ∧
        newtonPolyVertex ν 2 - newtonPolyVertex ν 1 ≤
          newtonPolyVertex ν 3 - newtonPolyVertex ν 2 ∧
        newtonPolyVertex ν 3 - newtonPolyVertex ν 2 ≤
          newtonPolyVertex ν 4 - newtonPolyVertex ν 3) ∧
      (NewtonPolyIsSymm ν →
        newtonPolyVertex ν 4 = 2 ∧
          ∀ k : Fin 5, newtonPolyVertex ν k.rev - newtonPolyVertex ν k = 2 - (k.val : ℚ)) := by
  refine ⟨newtonPoly_vertex_zero ν, newtonPolyVertex_val1 ν, newtonPolyVertex_val2 ν,
    newtonPolyVertex_val3 ν, newtonPolyVertex_val4 ν, ?_, ?_⟩
  · intro hmono
    rw [newtonPoly_vertex_zero, newtonPolyVertex_val1, newtonPolyVertex_val2,
      newtonPolyVertex_val3, newtonPolyVertex_val4]
    have h01 : ν 0 ≤ ν 1 := hmono (by decide)
    have h12 : ν 1 ≤ ν 2 := hmono (by decide)
    have h23 : ν 2 ≤ ν 3 := hmono (by decide)
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro ⟨_, _, _, hsym⟩
    have h03 : ν 0 + ν 3 = 1 := hsym 0
    have h12 : ν 1 + ν 2 = 1 := hsym 1
    refine ⟨by rw [newtonPolyVertex_val4]; linarith, fun k ↦ ?_⟩
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · change newtonPolyVertex ν 4 - newtonPolyVertex ν 0 = 2 - (0 : ℚ)
      rw [newtonPolyVertex_val4, newtonPoly_vertex_zero]; linarith
    · change newtonPolyVertex ν 3 - newtonPolyVertex ν 1 = 2 - (1 : ℚ)
      rw [newtonPolyVertex_val3, newtonPolyVertex_val1]; linarith
    · change newtonPolyVertex ν 2 - newtonPolyVertex ν 2 = 2 - (2 : ℚ); ring
    · change newtonPolyVertex ν 1 - newtonPolyVertex ν 3 = 2 - (3 : ℚ)
      rw [newtonPolyVertex_val1, newtonPolyVertex_val3]; linarith
    · change newtonPolyVertex ν 0 - newtonPolyVertex ν 4 = 2 - (4 : ℚ)
      rw [newtonPoly_vertex_zero, newtonPolyVertex_val4]; linarith

private lemma slopes_ext_four {ν μ : NewtonPolySlopes}
    (h0 : ν 0 = μ 0) (h1 : ν 1 = μ 1) (h2 : ν 2 = μ 2) (h3 : ν 3 = μ 3) : ν = μ := by
  funext i
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> assumption

private lemma not_break_of_eq {ν : NewtonPolySlopes} {k : Fin 5}
    (hk0 : k ≠ 0) (hk4 : k ≠ 4)
    (h1 : k = 1 → ¬ ν 0 < ν 1) (h2 : k = 2 → ¬ ν 1 < ν 2) (h3 : k = 3 → ¬ ν 2 < ν 3) :
    ¬ NewtonPolyIsBreak ν k := by
  rintro (rfl | rfl | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩)
  · exact hk0 rfl
  · exact hk4 rfl
  · exact h1 rfl hlt
  · exact h2 rfl hlt
  · exact h3 rfl hlt

private lemma newtonPoly_ord_symm_int :
    NewtonPolyIsSymm newtonPolyOrdSlopes ∧ NewtonPolyHasIntegralBreaks newtonPolyOrdSlopes := by
  refine ⟨⟨fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolyOrdSlopes],
    fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num [newtonPolyOrdSlopes],
    fun i j hij ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp_all [newtonPolyOrdSlopes],
    fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolyOrdSlopes, Fin.rev]⟩, fun k hk ↦ ?_⟩
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, newtonPoly_vertex_zero _⟩
  · exact False.elim (not_break_of_eq (by decide) (by decide)
      (fun _ ↦ by norm_num [newtonPolyOrdSlopes])
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) hk)
  · exact ⟨0, by simp [newtonPolyVertex_val2, newtonPolyOrdSlopes]⟩
  · exact False.elim (not_break_of_eq (by decide) (by decide)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun _ ↦ by norm_num [newtonPolyOrdSlopes]) hk)
  · exact ⟨2, by norm_num [newtonPolyVertex_val4, newtonPolyOrdSlopes]⟩

private lemma newtonPoly_prank1_symm_int :
    NewtonPolyIsSymm newtonPolyPRankOneSlopes ∧
      NewtonPolyHasIntegralBreaks newtonPolyPRankOneSlopes := by
  refine ⟨⟨fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolyPRankOneSlopes],
    fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolyPRankOneSlopes],
    fun i j hij ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp_all [newtonPolyPRankOneSlopes] <;> norm_num,
    fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolyPRankOneSlopes, Fin.rev]⟩, fun k hk ↦ ?_⟩
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, newtonPoly_vertex_zero _⟩
  · exact ⟨0, by simp [newtonPolyVertex_val1, newtonPolyPRankOneSlopes]⟩
  · exact False.elim (not_break_of_eq (by decide) (by decide)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ by norm_num [newtonPolyPRankOneSlopes])
      (fun h ↦ absurd h (by decide)) hk)
  · exact ⟨1, by norm_num [newtonPolyVertex_val3, newtonPolyPRankOneSlopes]⟩
  · exact ⟨2, by norm_num [newtonPolyVertex_val4, newtonPolyPRankOneSlopes]⟩

private lemma newtonPoly_supersing_symm_int :
    NewtonPolyIsSymm newtonPolySupersingSlopes ∧
      NewtonPolyHasIntegralBreaks newtonPolySupersingSlopes := by
  refine ⟨⟨fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolySupersingSlopes],
    fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolySupersingSlopes],
    fun i j hij ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp_all [newtonPolySupersingSlopes],
    fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [newtonPolySupersingSlopes, Fin.rev]⟩, fun k hk ↦ ?_⟩
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, newtonPoly_vertex_zero _⟩
  · exact False.elim (not_break_of_eq (by decide) (by decide)
      (fun _ ↦ by norm_num [newtonPolySupersingSlopes])
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) hk)
  · exact False.elim (not_break_of_eq (by decide) (by decide)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ by norm_num [newtonPolySupersingSlopes])
      (fun h ↦ absurd h (by decide)) hk)
  · exact False.elim (not_break_of_eq (by decide) (by decide)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun _ ↦ by norm_num [newtonPolySupersingSlopes]) hk)
  · exact ⟨2, by norm_num [newtonPolyVertex_val4, newtonPolySupersingSlopes]⟩

/-- Dieudonné--Manin classification of symmetric genus-$2$ Newton polygons: a slope quadruple
$\nu \in \mathbb{Q}^4$ satisfies symplectic symmetry and break-point integrality if and only if
$\nu$ is ordinary $(0, 0, 1, 1)$, $p$-rank $1$ $(0, 1/2, 1/2, 1)$, or supersingular
$(1/2, 1/2, 1/2, 1/2)$. -/
theorem newtonPoly_symm_classification (ν : NewtonPolySlopes) :
    (NewtonPolyIsSymm ν ∧ NewtonPolyHasIntegralBreaks ν) ↔
      ν = newtonPolyOrdSlopes ∨ ν = newtonPolyPRankOneSlopes ∨ ν = newtonPolySupersingSlopes := by
  constructor
  · rintro ⟨⟨hnn, _, hmono, hsym⟩, hint⟩
    have h03 : ν 0 + ν 3 = 1 := hsym 0
    have h12 : ν 1 + ν 2 = 1 := hsym 1
    have h01 : ν 0 ≤ ν 1 := hmono (by decide)
    have h12le : ν 1 ≤ ν 2 := hmono (by decide)
    have h0nn : 0 ≤ ν 0 := hnn 0
    -- Step 1: Split on whether ν 0 < ν 1 (break at k = 1) or ν 0 = ν 1.
    rcases lt_or_eq_of_le h01 with hlt01 | heq01
    · obtain ⟨n1, hn1⟩ := hint 1 (Or.inr (Or.inr (Or.inl ⟨rfl, hlt01⟩)))
      rw [newtonPolyVertex_val1] at hn1
      have hν0 : ν 0 = 0 := int_cast_eq_zero_of_nonneg_lt_one hn1 h0nn (by linarith)
      have hν3 : ν 3 = 1 := by linarith
      rcases lt_or_eq_of_le h12le with hlt12 | heq12
      · obtain ⟨n2, hn2⟩ := hint 2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hlt12⟩))))
        rw [newtonPolyVertex_val2, hν0, zero_add] at hn2
        exact False.elim (no_int_strictly_between_zero_and_half hn2 (by linarith) (by linarith))
      · exact Or.inr (Or.inl (slopes_ext_four hν0
          (by change ν 1 = 1 / 2; linarith) (by change ν 2 = 1 / 2; linarith) hν3))
    · -- Step 2: ν 0 = ν 1; split on whether ν 1 < ν 2 (break at k = 2) or ν 1 = ν 2.
      rcases lt_or_eq_of_le h12le with hlt12 | heq12
      · obtain ⟨n2, hn2⟩ := hint 2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hlt12⟩))))
        rw [newtonPolyVertex_val2] at hn2
        have hsum0 : ν 0 + ν 1 = 0 :=
          int_cast_eq_zero_of_nonneg_lt_one hn2 (by linarith) (by linarith)
        exact Or.inl (slopes_ext_four
          (by change ν 0 = 0; linarith) (by change ν 1 = 0; linarith)
          (by change ν 2 = 1; linarith) (by change ν 3 = 1; linarith))
      · exact Or.inr (Or.inr (slopes_ext_four
          (by change ν 0 = 1 / 2; linarith) (by change ν 1 = 1 / 2; linarith)
          (by change ν 2 = 1 / 2; linarith) (by change ν 3 = 1 / 2; linarith)))
  · rintro (rfl | rfl | rfl)
    · exact newtonPoly_ord_symm_int
    · exact newtonPoly_prank1_symm_int
    · exact newtonPoly_supersing_symm_int

/-- Explicit polygon vertex tables and $p$-rank counts ($2$, $1$, $0$) for the three canonical
symmetric genus-$2$ Newton polygons. -/
theorem newtonPoly_canonical_vertices_and_pranks :
    (fun k : Fin 5 ↦ newtonPolyVertex newtonPolyOrdSlopes k) = ![0, 0, 0, 1, 2] ∧
      (fun k : Fin 5 ↦ newtonPolyVertex newtonPolyPRankOneSlopes k) = ![0, 0, 1 / 2, 1, 2] ∧
      (fun k : Fin 5 ↦ newtonPolyVertex newtonPolySupersingSlopes k) =
        ![0, 1 / 2, 1, 3 / 2, 2] ∧
      newtonPolyPRank newtonPolyOrdSlopes = 2 ∧
      newtonPolyPRank newtonPolyPRankOneSlopes = 1 ∧
      newtonPolyPRank newtonPolySupersingSlopes = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext k
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [newtonPoly_vertex_zero, newtonPolyVertex_val1, newtonPolyVertex_val2,
        newtonPolyVertex_val3, newtonPolyVertex_val4, newtonPolyOrdSlopes]
  · funext k
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [newtonPoly_vertex_zero, newtonPolyVertex_val1, newtonPolyVertex_val2,
        newtonPolyVertex_val3, newtonPolyVertex_val4, newtonPolyPRankOneSlopes]
  · funext k
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [newtonPoly_vertex_zero, newtonPolyVertex_val1, newtonPolyVertex_val2,
        newtonPolyVertex_val3, newtonPolyVertex_val4, newtonPolySupersingSlopes]
  · have h : Finset.univ.filter (fun i : Fin 4 ↦ newtonPolyOrdSlopes i = 0) = {0, 1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num [newtonPolyOrdSlopes]
    simp [newtonPolyPRank, h]
  · have h : Finset.univ.filter (fun i : Fin 4 ↦ newtonPolyPRankOneSlopes i = 0) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num [newtonPolyPRankOneSlopes]
    simp [newtonPolyPRank, h]
  · have h : Finset.univ.filter (fun i : Fin 4 ↦ newtonPolySupersingSlopes i = 0) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num [newtonPolySupersingSlopes]
    simp [newtonPolyPRank, h]

end SlopesAndClassification

/-! ### 2. The Four Genus-2 Newton-Type Strata and Oort's Lattice-Point Formula -/

section StrataAndOortDimension

/-- The three symmetric Newton polygon types of genus-$2$ principally polarized abelian surfaces
over $\mathbb{F}_p$. -/
inductive NewtonPolyPolygon : Type
  | ordinary
  | pRankOne
  | supersingular
  deriving DecidableEq, Repr

instance instFintypeNewtonPolyPolygon : Fintype NewtonPolyPolygon where
  elems := {.ordinary, .pRankOne, .supersingular}
  complete x := by cases x <;> decide

/-- The four geometric Newton-type strata on $\mathcal{A}_2 \otimes \mathbb{F}_p$: ordinary
($f = 2, a = 0$), $p$-rank $1$ ($f = 1, a = 1$), general supersingular ($f = 0, a = 1$), and
superspecial ($f = 0, a = 2$). -/
inductive NewtonPolyStratum : Type
  | ordinary
  | pRankOne
  | supersingular
  | superspecial
  deriving DecidableEq, Repr

instance instFintypeNewtonPolyStratum : Fintype NewtonPolyStratum where
  elems := {.ordinary, .pRankOne, .supersingular, .superspecial}
  complete x := by cases x <;> decide

/-- Slope quadruple attached to each symmetric genus-$2$ Newton polygon type. -/
@[expose]
def newtonPolySlopesOfPolygon : NewtonPolyPolygon → NewtonPolySlopes
  | .ordinary => newtonPolyOrdSlopes
  | .pRankOne => newtonPolyPRankOneSlopes
  | .supersingular => newtonPolySupersingSlopes

/-- Underlying Newton polygon of each of the four geometric strata on
$\mathcal{A}_2 \otimes \mathbb{F}_p$, collapsing the supersingular and superspecial strata onto
the pure slope-$1/2$ polygon. -/
@[expose]
def newtonPolyStratumToPolygon : NewtonPolyStratum → NewtonPolyPolygon
  | .ordinary => .ordinary
  | .pRankOne => .pRankOne
  | .supersingular => .supersingular
  | .superspecial => .supersingular

/-- Slope quadruple of a geometric stratum on $\mathcal{A}_2 \otimes \mathbb{F}_p$. -/
@[expose]
def newtonPolyStratumSlopes (s : NewtonPolyStratum) : NewtonPolySlopes :=
  newtonPolySlopesOfPolygon (newtonPolyStratumToPolygon s)

/-- The $p$-rank $f(s) \in \{0, 1, 2\}$ of a geometric stratum, computed from its slopes. -/
@[expose]
def newtonPolyStratumPRank (s : NewtonPolyStratum) : ℕ :=
  newtonPolyPRank (newtonPolyStratumSlopes s)

/-- The $a$-number $a(s) = \dim_k \mathrm{Hom}(\alpha_p, A) \in \{0, 1, 2\}$ of each stratum. -/
@[expose]
def newtonPolyStratumANumber : NewtonPolyStratum → ℕ
  | .ordinary => 0
  | .pRankOne => 1
  | .supersingular => 1
  | .superspecial => 2

/-- Upper-left integral lattice triangle $\{(x, y) \mid 1 \le x \le 2,\; 0 \le y < x\}$ encoded
on `Fin 2 × Fin 2` via $(x, y) \mapsto (x + 1, y)$, of total cardinality
$\dim \mathcal{A}_2 = 3$. -/
@[expose]
def newtonPolyOortTriangle : Finset (Fin 2 × Fin 2) :=
  Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.2.val < p.1.val + 1)

/-- Oort's lattice-point set $\diamondsuit(\nu)$ of integral points $(x, y)$ ($1 \le x \le 2$,
$0 \le y < x$) lying on or above the Newton polygon $\nu$: $y_\nu(x) \le y$. -/
@[expose]
def newtonPolyOortDimPoints (ν : NewtonPolySlopes) : Finset (Fin 2 × Fin 2) :=
  newtonPolyOortTriangle.filter
    (fun p ↦ newtonPolyVertex ν ⟨p.1.val + 1, by omega⟩ ≤ (p.2.val : ℚ))

/-- Complementary Hodge--Newton lattice gap points $(x, y)$ ($1 \le x \le 2$, $0 \le y < x$)
lying strictly below the Newton polygon $\nu$: $y < y_\nu(x)$. -/
@[expose]
def newtonPolyOortCodimPoints (ν : NewtonPolySlopes) : Finset (Fin 2 × Fin 2) :=
  newtonPolyOortTriangle.filter
    (fun p ↦ (p.2.val : ℚ) < newtonPolyVertex ν ⟨p.1.val + 1, by omega⟩)

/-- Oort dimension $\dim(\mathcal{W}_P) = \#\diamondsuit(\nu(P))$ of a Newton polygon stratum
on $\mathcal{A}_2 \otimes \mathbb{F}_p$. -/
@[expose]
def newtonPolyPolygonDim (P : NewtonPolyPolygon) : ℕ :=
  (newtonPolyOortDimPoints (newtonPolySlopesOfPolygon P)).card

/-- Oort codimension $\mathrm{codim}_{\mathcal{A}_2}(\mathcal{W}_P)$ of a Newton polygon
stratum, counted by lattice points in the Hodge--Newton gap. -/
@[expose]
def newtonPolyPolygonCodim (P : NewtonPolyPolygon) : ℕ :=
  (newtonPolyOortCodimPoints (newtonPolySlopesOfPolygon P)).card

/-- Exact codimension of each of the four geometric strata on $\mathcal{A}_2 \otimes \mathbb{F}_p$:
Oort polygon codimension plus the superspecial $a$-number jump $(a(s) - 1)$. -/
@[expose]
def newtonPolyStratumCodim (s : NewtonPolyStratum) : ℕ :=
  newtonPolyPolygonCodim (newtonPolyStratumToPolygon s) + (newtonPolyStratumANumber s - 1)

/-- Exact dimension $3 - \mathrm{codim}(s)$ of each of the four geometric strata on
$\mathcal{A}_2 \otimes \mathbb{F}_p$. -/
@[expose]
def newtonPolyStratumDim (s : NewtonPolyStratum) : ℕ :=
  3 - newtonPolyStratumCodim s

/-- Oort's lattice-point partition theorem: for every slope quadruple $\nu$, the dimension points
$\diamondsuit(\nu)$ and gap points partition the $3$-element triangle
$\{(1, 0), (2, 0), (2, 1)\}$, yielding exact Newton polygon dimensions $(3, 2, 1)$ and
codimensions $(0, 1, 2)$. -/
theorem newtonPoly_oort_partition_and_counts :
    newtonPolyOortTriangle.card = 3 ∧
      (∀ ν : NewtonPolySlopes,
        Disjoint (newtonPolyOortDimPoints ν) (newtonPolyOortCodimPoints ν) ∧
          newtonPolyOortDimPoints ν ∪ newtonPolyOortCodimPoints ν = newtonPolyOortTriangle ∧
          (newtonPolyOortDimPoints ν).card + (newtonPolyOortCodimPoints ν).card = 3) ∧
      newtonPolyPolygonDim .ordinary = 3 ∧
      newtonPolyPolygonDim .pRankOne = 2 ∧
      newtonPolyPolygonDim .supersingular = 1 ∧
      newtonPolyPolygonCodim .ordinary = 0 ∧
      newtonPolyPolygonCodim .pRankOne = 1 ∧
      newtonPolyPolygonCodim .supersingular = 2 := by
  have htri : newtonPolyOortTriangle.card = 3 := by decide
  have hpart : ∀ ν : NewtonPolySlopes,
      Disjoint (newtonPolyOortDimPoints ν) (newtonPolyOortCodimPoints ν) ∧
        newtonPolyOortDimPoints ν ∪ newtonPolyOortCodimPoints ν = newtonPolyOortTriangle ∧
        (newtonPolyOortDimPoints ν).card + (newtonPolyOortCodimPoints ν).card = 3 := by
    intro ν
    have hdisj : Disjoint (newtonPolyOortDimPoints ν) (newtonPolyOortCodimPoints ν) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [newtonPolyOortDimPoints, newtonPolyOortCodimPoints, Finset.mem_filter] at hp1 hp2
      linarith [hp1.2, hp2.2]
    have hunion :
        newtonPolyOortDimPoints ν ∪ newtonPolyOortCodimPoints ν = newtonPolyOortTriangle := by
      ext p
      simp only [Finset.mem_union, newtonPolyOortDimPoints, newtonPolyOortCodimPoints,
        Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        rcases le_or_gt (newtonPolyVertex ν ⟨p.1.val + 1, by omega⟩) (p.2.val : ℚ) with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    have hcard :
        (newtonPolyOortDimPoints ν).card + (newtonPolyOortCodimPoints ν).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, htri]
    exact ⟨hdisj, hunion, hcard⟩
  have hord : newtonPolyOortDimPoints newtonPolyOrdSlopes = {(0, 0), (1, 0), (1, 1)} := by
    ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> norm_num [newtonPolyOortDimPoints,
      newtonPolyOortTriangle, newtonPolyVertex, newtonPolyOrdSlopes, Fin.sum_univ_four]
  have hpr1 : newtonPolyOortDimPoints newtonPolyPRankOneSlopes = {(0, 0), (1, 1)} := by
    ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> norm_num [newtonPolyOortDimPoints,
      newtonPolyOortTriangle, newtonPolyVertex, newtonPolyPRankOneSlopes, Fin.sum_univ_four]
  have hss : newtonPolyOortDimPoints newtonPolySupersingSlopes = {(1, 1)} := by
    ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> norm_num [newtonPolyOortDimPoints,
      newtonPolyOortTriangle, newtonPolyVertex, newtonPolySupersingSlopes, Fin.sum_univ_four]
  have hd_ord : newtonPolyPolygonDim .ordinary = 3 := by
    simp [newtonPolyPolygonDim, newtonPolySlopesOfPolygon, hord]
  have hd_pr1 : newtonPolyPolygonDim .pRankOne = 2 := by
    simp [newtonPolyPolygonDim, newtonPolySlopesOfPolygon, hpr1]
  have hd_ss : newtonPolyPolygonDim .supersingular = 1 := by
    simp [newtonPolyPolygonDim, newtonPolySlopesOfPolygon, hss]
  have hsum_poly : ∀ P : NewtonPolyPolygon,
      newtonPolyPolygonDim P + newtonPolyPolygonCodim P = 3 :=
    fun P ↦ (hpart (newtonPolySlopesOfPolygon P)).2.2
  exact ⟨htri, hpart, hd_ord, hd_pr1, hd_ss,
    by have := hsum_poly .ordinary; omega,
    by have := hsum_poly .pRankOne; omega,
    by have := hsum_poly .supersingular; omega⟩

/-- Complete table of invariants for the four geometric strata on
$\mathcal{A}_2 \otimes \mathbb{F}_p$: exact $p$-ranks $(2, 1, 0, 0)$, $a$-numbers
$(0, 1, 1, 2)$, codimensions $(0, 1, 2, 3)$, dimensions $(3, 2, 1, 0)$, sum law
$\dim(s) + \mathrm{codim}(s) = 3$, and the abelian-surface inequality $f(s) + a(s) \le 2$ with
$a(s) = 0 \iff f(s) = 2$. -/
theorem newtonPoly_stratum_invariants_and_codim :
    Fintype.card NewtonPolyPolygon = 3 ∧
      Fintype.card NewtonPolyStratum = 4 ∧
      newtonPolyStratumCodim .ordinary = 0 ∧
      newtonPolyStratumCodim .pRankOne = 1 ∧
      newtonPolyStratumCodim .supersingular = 2 ∧
      newtonPolyStratumCodim .superspecial = 3 ∧
      newtonPolyStratumDim .ordinary = 3 ∧
      newtonPolyStratumDim .pRankOne = 2 ∧
      newtonPolyStratumDim .supersingular = 1 ∧
      newtonPolyStratumDim .superspecial = 0 ∧
      newtonPolyStratumPRank .ordinary = 2 ∧
      newtonPolyStratumPRank .pRankOne = 1 ∧
      newtonPolyStratumPRank .supersingular = 0 ∧
      newtonPolyStratumPRank .superspecial = 0 ∧
      (∀ s : NewtonPolyStratum,
        newtonPolyStratumDim s + newtonPolyStratumCodim s = 3 ∧
          newtonPolyStratumPRank s + newtonPolyStratumANumber s ≤ 2 ∧
          (newtonPolyStratumANumber s = 0 ↔ newtonPolyStratumPRank s = 2)) := by
  obtain ⟨_, _, _, _, _, hc_ord, hc_pr1, hc_ss⟩ := newtonPoly_oort_partition_and_counts
  obtain ⟨_, _, _, hp_ord, hp_pr1, hp_ss⟩ := newtonPoly_canonical_vertices_and_pranks
  have hco0 : newtonPolyStratumCodim .ordinary = 0 := by
    simp [newtonPolyStratumCodim, newtonPolyStratumToPolygon, newtonPolyStratumANumber, hc_ord]
  have hco1 : newtonPolyStratumCodim .pRankOne = 1 := by
    simp [newtonPolyStratumCodim, newtonPolyStratumToPolygon, newtonPolyStratumANumber, hc_pr1]
  have hco2 : newtonPolyStratumCodim .supersingular = 2 := by
    simp [newtonPolyStratumCodim, newtonPolyStratumToPolygon, newtonPolyStratumANumber, hc_ss]
  have hco3 : newtonPolyStratumCodim .superspecial = 3 := by
    simp [newtonPolyStratumCodim, newtonPolyStratumToPolygon, newtonPolyStratumANumber, hc_ss]
  refine ⟨by decide, by decide, hco0, hco1, hco2, hco3,
    by simp [newtonPolyStratumDim, hco0], by simp [newtonPolyStratumDim, hco1],
    by simp [newtonPolyStratumDim, hco2], by simp [newtonPolyStratumDim, hco3],
    hp_ord, hp_pr1, hp_ss, hp_ss, fun s ↦ ?_⟩
  cases s <;> simp [newtonPolyStratumDim, newtonPolyStratumANumber, newtonPolyStratumPRank,
    newtonPolyStratumSlopes, newtonPolyStratumToPolygon, newtonPolySlopesOfPolygon,
    hco0, hco1, hco2, hco3, hp_ord, hp_pr1, hp_ss]

end StrataAndOortDimension

/-! ### 3. Mazur's Inequality, Integral Minors, and Weil Polynomial Hulls -/

section MazurAndWeilHull

/-- Polygon dominance relation: $\nu_1$ lies on or above $\nu_2$ with matching terminal
endpoint ($y_{\nu_2}(k) \le y_{\nu_1}(k)$ for all $k \in \{0, \dots, 4\}$ and
$y_{\nu_1}(4) = y_{\nu_2}(4)$). -/
@[expose]
def NewtonPolyLiesAbove (ν₁ ν₂ : NewtonPolySlopes) : Prop :=
  (∀ k : Fin 5, newtonPolyVertex ν₂ k ≤ newtonPolyVertex ν₁ k) ∧
    newtonPolyVertex ν₁ 4 = newtonPolyVertex ν₂ 4

/-- Mazur's inequality for a genus-$2$ Newton polygon: $\nu$ lies on or above the Hodge polygon
$(0, 0, 1, 1)$ with shared endpoint $(4, 2)$. -/
@[expose]
def NewtonPolySatisfiesMazur (ν : NewtonPolySlopes) : Prop :=
  NewtonPolyLiesAbove ν newtonPolyHodgeSlopes

/-- Mazur's inequality for all symmetric genus-$2$ slope sequences: every symmetric slope
quadruple lies on or above the Hodge polygon $(0, 0, 1, 1)$ with shared endpoint $(4, 2)$;
equality holds iff $\nu$ is ordinary (equivalently $y_\nu(2) = 0$); the $p$-rank-$1$ polygon
has strict elevation at $k = 2$; and the supersingular polygon has strict elevation at all
three interior vertices $k = 1, 2, 3$. -/
theorem newtonPoly_mazur_inequality_symm :
    (∀ ν : NewtonPolySlopes, NewtonPolyIsSymm ν → NewtonPolySatisfiesMazur ν) ∧
      (∀ ν : NewtonPolySlopes, NewtonPolyIsSymm ν →
        (ν = newtonPolyHodgeSlopes ↔ newtonPolyVertex ν 2 = 0)) ∧
      newtonPolyVertex newtonPolyHodgeSlopes 2 < newtonPolyVertex newtonPolyPRankOneSlopes 2 ∧
      (∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 →
        newtonPolyVertex newtonPolyHodgeSlopes k <
          newtonPolyVertex newtonPolySupersingSlopes k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν ⟨hnn, hle1, _, href⟩
    have h03 : ν 0 + ν 3 = 1 := href 0
    have h12 : ν 1 + ν 2 = 1 := href 1
    have h0nn : 0 ≤ ν 0 := hnn 0
    have h1nn : 0 ≤ ν 1 := hnn 1
    have h3le : ν 3 ≤ 1 := hle1 3
    have h4 : newtonPolyHodgeSlopes 0 + newtonPolyHodgeSlopes 1 +
        newtonPolyHodgeSlopes 2 + newtonPolyHodgeSlopes 3 = 2 := by
      norm_num [newtonPolyHodgeSlopes]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · simp [newtonPoly_vertex_zero]
      · simp [newtonPolyVertex_val1, newtonPolyHodgeSlopes, h0nn]
      · rw [newtonPolyVertex_val2, newtonPolyVertex_val2]
        have hh : newtonPolyHodgeSlopes 0 + newtonPolyHodgeSlopes 1 = 0 := by
          norm_num [newtonPolyHodgeSlopes]
        linarith [h0nn, h1nn, hh]
      · rw [newtonPolyVertex_val3, newtonPolyVertex_val3]
        have hh : newtonPolyHodgeSlopes 0 + newtonPolyHodgeSlopes 1 +
            newtonPolyHodgeSlopes 2 = 1 := by norm_num [newtonPolyHodgeSlopes]
        linarith [h03, h12, h3le, hh]
      · rw [newtonPolyVertex_val4, newtonPolyVertex_val4]
        linarith [h03, h12, h4]
    · rw [newtonPolyVertex_val4, newtonPolyVertex_val4]
      linarith [h03, h12, h4]
  · intro ν ⟨hnn, _, _, href⟩
    have h03 : ν 0 + ν 3 = 1 := href 0
    have h12 : ν 1 + ν 2 = 1 := href 1
    constructor
    · intro heq; rw [heq, newtonPolyVertex_val2]; norm_num [newtonPolyHodgeSlopes]
    · intro hy2
      rw [newtonPolyVertex_val2] at hy2
      have h0nn : 0 ≤ ν 0 := hnn 0
      have h1nn : 0 ≤ ν 1 := hnn 1
      exact slopes_ext_four
        (by change ν 0 = 0; linarith) (by change ν 1 = 0; linarith)
        (by change ν 2 = 1; linarith) (by change ν 3 = 1; linarith)
  · norm_num [newtonPolyVertex_val2, newtonPolyHodgeSlopes, newtonPolyPRankOneSlopes]
  · intro k hk
    rcases hk with rfl | rfl | rfl <;>
      norm_num [newtonPolyVertex_val1, newtonPolyVertex_val2, newtonPolyVertex_val3,
        newtonPolyHodgeSlopes, newtonPolySupersingSlopes]

/-- Integral crystalline Frobenius matrix $A = U \cdot \mathrm{diag}(1, 1, p, p)$ of Hodge
type $(0, 0, 1, 1)$ over a commutative ring $R$. -/
@[expose]
def newtonPolyFrobMat {R : Type*} [CommRing R] (p : R) (U : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  U * Matrix.diagonal ![1, 1, p, p]

/-- Trace $e_1(A) = \sum_{i = 0}^{3} A_{i, i}$ of a $4 \times 4$ matrix. -/
@[expose]
def newtonPolyCharE1 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  Matrix.trace A

/-- Sum $e_2(A)$ of the six $2 \times 2$ principal minors of a $4 \times 4$ matrix. -/
@[expose]
def newtonPolyCharE2 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 0 0 * A 3 3 - A 0 3 * A 3 0) + (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
    (A 1 1 * A 3 3 - A 1 3 * A 3 1) + (A 2 2 * A 3 3 - A 2 3 * A 3 2)

/-- Principal $3 \times 3$ minor of a $4 \times 4$ matrix indexed by $(i, j, k)$. -/
@[expose]
def newtonPolyMinor3 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (i j k : Fin 4) : R :=
  A i i * (A j j * A k k - A j k * A k j) -
    A i j * (A j i * A k k - A j k * A k i) +
    A i k * (A j i * A k j - A j j * A k i)

/-- Sum $e_3(A)$ of the four $3 \times 3$ principal minors of a $4 \times 4$ matrix. -/
@[expose]
def newtonPolyCharE3 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  newtonPolyMinor3 A 0 1 2 + newtonPolyMinor3 A 0 1 3 +
    newtonPolyMinor3 A 0 2 3 + newtonPolyMinor3 A 1 2 3

/-- Determinant $e_4(A) = \det(A)$ of a $4 \times 4$ matrix. -/
@[expose]
def newtonPolyCharE4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  Matrix.det A

/-- Mazur's integral minor divisibility for Hodge type $(0, 0, 1, 1)$: for any commutative ring
$R$, any $p \in R$, and any $U \in M_4(R)$, the Frobenius matrix
$A = U \cdot \mathrm{diag}(1, 1, p, p)$ satisfies $p \mid e_3(A)$ and $e_4(A) = \det(U) p^2$
(hence $p^2 \mid e_4(A)$), enforcing the Hodge lower bound $(0, 0, 0, 1, 2)$ on characteristic
polynomial coefficients. -/
theorem newtonPoly_mazur_matrix_minor_div {R : Type*} [CommRing R] (p : R)
    (U : Matrix (Fin 4) (Fin 4) R) :
    p ∣ newtonPolyCharE3 (newtonPolyFrobMat p U) ∧
      newtonPolyCharE4 (newtonPolyFrobMat p U) = Matrix.det U * p ^ 2 ∧
      p ^ 2 ∣ newtonPolyCharE4 (newtonPolyFrobMat p U) := by
  have hcol : ∀ (i : Fin 4),
      newtonPolyFrobMat p U i 0 = U i 0 ∧ newtonPolyFrobMat p U i 1 = U i 1 ∧
      newtonPolyFrobMat p U i 2 = U i 2 * p ∧ newtonPolyFrobMat p U i 3 = U i 3 * p :=
    fun i ↦ by simp [newtonPolyFrobMat, Matrix.mul_diagonal]
  have hm012 : newtonPolyMinor3 (newtonPolyFrobMat p U) 0 1 2 = p * newtonPolyMinor3 U 0 1 2 := by
    simp only [newtonPolyMinor3, (hcol 0).1, (hcol 0).2.1, (hcol 0).2.2.1, (hcol 1).1,
      (hcol 1).2.1, (hcol 1).2.2.1, (hcol 2).1, (hcol 2).2.1, (hcol 2).2.2.1]; ring
  have hm013 : newtonPolyMinor3 (newtonPolyFrobMat p U) 0 1 3 = p * newtonPolyMinor3 U 0 1 3 := by
    simp only [newtonPolyMinor3, (hcol 0).1, (hcol 0).2.1, (hcol 0).2.2.2, (hcol 1).1,
      (hcol 1).2.1, (hcol 1).2.2.2, (hcol 3).1, (hcol 3).2.1, (hcol 3).2.2.2]; ring
  have hm023 :
      newtonPolyMinor3 (newtonPolyFrobMat p U) 0 2 3 = p ^ 2 * newtonPolyMinor3 U 0 2 3 := by
    simp only [newtonPolyMinor3, (hcol 0).1, (hcol 0).2.2.1, (hcol 0).2.2.2, (hcol 2).1,
      (hcol 2).2.2.1, (hcol 2).2.2.2, (hcol 3).1, (hcol 3).2.2.1, (hcol 3).2.2.2]; ring
  have hm123 :
      newtonPolyMinor3 (newtonPolyFrobMat p U) 1 2 3 = p ^ 2 * newtonPolyMinor3 U 1 2 3 := by
    simp only [newtonPolyMinor3, (hcol 1).2.1, (hcol 1).2.2.1, (hcol 1).2.2.2, (hcol 2).2.1,
      (hcol 2).2.2.1, (hcol 2).2.2.2, (hcol 3).2.1, (hcol 3).2.2.1, (hcol 3).2.2.2]; ring
  have he3 : p ∣ newtonPolyCharE3 (newtonPolyFrobMat p U) :=
    ⟨newtonPolyMinor3 U 0 1 2 + newtonPolyMinor3 U 0 1 3 +
      p * (newtonPolyMinor3 U 0 2 3 + newtonPolyMinor3 U 1 2 3),
      by rw [newtonPolyCharE3, hm012, hm013, hm023, hm123]; ring⟩
  have he4 : newtonPolyCharE4 (newtonPolyFrobMat p U) = Matrix.det U * p ^ 2 := by
    rw [newtonPolyCharE4, newtonPolyFrobMat, Matrix.det_mul, Matrix.det_diagonal,
      Fin.prod_univ_four]
    change Matrix.det U * (1 * 1 * p * p) = Matrix.det U * p ^ 2; ring
  exact ⟨he3, he4, ⟨Matrix.det U, by rw [he4, mul_comm]⟩⟩

/-- Palindromic genus-$2$ Frobenius characteristic polynomial
$P_{p, a_1, a_2}(T) = T^4 - a_1 T^3 + a_2 T^2 - p a_1 T + p^2 \in \mathbb{Z}[T]$. -/
@[expose]
noncomputable def newtonPolyWeilPoly (p : ℕ) (a1 a2 : ℤ) : ℤ[X] :=
  X ^ 4 - C a1 * X ^ 3 + C a2 * X ^ 2 - C ((p : ℤ) * a1) * X + C ((p : ℤ) ^ 2)

/-- Extended $p$-adic valuation height $v_p(a) \in \mathbb{Q} \cup \{\infty\}$ of an integer
$a \in \mathbb{Z}$ (returning $\top$ at $a = 0$ and the exact $p$-adic valuation otherwise). -/
@[expose]
noncomputable def newtonPolyPadicHeight (p : ℕ) (a : ℤ) : WithTop ℚ :=
  if a = 0 then ⊤ else ((padicValInt p a : ℕ) : ℚ)

/-- Extended $p$-adic valuation heights of the five coefficients
$(1, -a_1, a_2, -p a_1, p^2)$ of $P_{p, a_1, a_2}(T)$ at $k \in \{0, 1, 2, 3, 4\}$. -/
@[expose]
noncomputable def newtonPolyWeilPointVal (p : ℕ) (a1 a2 : ℤ) (k : Fin 5) : WithTop ℚ :=
  match k with
  | 0 => (0 : ℚ)
  | 1 => newtonPolyPadicHeight p a1
  | 2 => newtonPolyPadicHeight p a2
  | 3 => (1 : ℚ) + newtonPolyPadicHeight p a1
  | 4 => (2 : ℚ)

/-- Truncated rational $p$-adic height $\min(2, v_p(a)) \in [0, 2]$ used to evaluate the finite
lower convex hull of $P_{p, a_1, a_2}(T)$ cleanly in $\mathbb{Q}$. -/
@[expose]
noncomputable def newtonPolyTruncVal (p : ℕ) (a : ℤ) : ℚ :=
  if a = 0 then 2 else min 2 ((padicValInt p a : ℕ) : ℚ)

/-- Exact lower convex hull ordinate at $k \in \{0, 1, 2, 3, 4\}$ of the five $p$-adic
valuation points of $P_{p, a_1, a_2}(T) = T^4 - a_1 T^3 + a_2 T^2 - p a_1 T + p^2$. -/
@[expose]
noncomputable def newtonPolyWeilHull (p : ℕ) (a1 a2 : ℤ) (k : Fin 5) : ℚ :=
  let v1 := newtonPolyTruncVal p a1
  let v2 := newtonPolyTruncVal p a2
  match k with
  | 0 => 0
  | 1 => min v1 (min (v2 / 2) (1 / 2))
  | 2 => min v2 (min (1 / 2 + v1) 1)
  | 3 => min (1 + v1) (min (1 + v2 / 2) (3 / 2))
  | 4 => 2

/-- The lower convex hull of a genus-$2$ Weil polynomial starts at height $0$ at $k = 0$. -/
@[simp]
theorem newtonPoly_weilHull_zero (p : ℕ) (a1 a2 : ℤ) :
    newtonPolyWeilHull p a1 a2 0 = 0 :=
  rfl

/-- The lower convex hull of a genus-$2$ Weil polynomial terminates at height $2$ at $k = 4$. -/
@[simp]
theorem newtonPoly_weilHull_four (p : ℕ) (a1 a2 : ℤ) :
    newtonPolyWeilHull p a1 a2 4 = 2 :=
  rfl

/-- Newton polygon classifier for $P_{p, a_1, a_2}(T)$ over $\mathbb{F}_p$ via the divisibility
of $a_1$ and $a_2$ by $p$. -/
@[expose]
def newtonPolyClassifyWeil (p : ℕ) (a1 a2 : ℤ) : NewtonPolyPolygon :=
  if ¬ ((p : ℤ) ∣ a2) then .ordinary
  else if ¬ ((p : ℤ) ∣ a1) then .pRankOne
  else .supersingular

private lemma padicHeight_eq_zero_iff {p : ℕ} (hp : p.Prime) (a : ℤ) :
    newtonPolyPadicHeight p a = ((0 : ℚ) : WithTop ℚ) ↔ ¬ ((p : ℤ) ∣ a) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold newtonPolyPadicHeight
  split_ifs with ha
  · subst ha; simp
  · rw [WithTop.coe_eq_coe, Nat.cast_eq_zero, padicValInt.eq_zero_iff]
    constructor
    · intro h hdvd
      rcases h with hp1 | ha0 | hndvd
      · exact hp.ne_one hp1
      · exact ha ha0
      · exact hndvd hdvd
    · intro hndvd; exact Or.inr (Or.inr hndvd)

private lemma padicHeight_ge_one_iff {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ((1 : ℚ) : WithTop ℚ) ≤ newtonPolyPadicHeight p a ↔ (p : ℤ) ∣ a := by
  have h0 := padicHeight_eq_zero_iff hp a
  unfold newtonPolyPadicHeight at h0 ⊢
  split_ifs with ha
  · subst ha; simp
  · simp only [ha, ↓reduceIte, WithTop.coe_eq_coe, Nat.cast_eq_zero] at h0
    rw [WithTop.coe_le_coe]
    have hnat : (1 : ℚ) ≤ (padicValInt p a : ℚ) ↔ 1 ≤ padicValInt p a := by exact_mod_cast Iff.rfl
    rw [hnat, Nat.one_le_iff_ne_zero, ne_eq, h0, not_not]

private lemma truncVal_eq_zero_of_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ}
    (h : ¬ ((p : ℤ) ∣ a)) : newtonPolyTruncVal p a = 0 := by
  have h0 := (padicHeight_eq_zero_iff hp a).mpr h
  have ha : a ≠ 0 := fun hzero ↦ h (hzero ▸ dvd_zero _)
  simp only [newtonPolyPadicHeight, ha, ↓reduceIte, WithTop.coe_eq_coe] at h0
  simp only [newtonPolyTruncVal, ha, ↓reduceIte, h0]
  norm_num

private lemma truncVal_ge_one_of_dvd {p : ℕ} (hp : p.Prime) {a : ℤ}
    (h : (p : ℤ) ∣ a) : 1 ≤ newtonPolyTruncVal p a := by
  have h1 := (padicHeight_ge_one_iff hp a).mpr h
  unfold newtonPolyTruncVal
  split_ifs with ha
  · norm_num
  · simp only [newtonPolyPadicHeight, ha, ↓reduceIte, WithTop.coe_le_coe] at h1
    exact le_min (by norm_num) h1

private lemma truncVal_le_padicHeight (p : ℕ) (a : ℤ) :
    ((newtonPolyTruncVal p a : ℚ) : WithTop ℚ) ≤ newtonPolyPadicHeight p a := by
  unfold newtonPolyTruncVal newtonPolyPadicHeight
  split_ifs
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (min_le_right _ _)

private lemma convex_below_point_bound {f : Fin 5 → ℚ} {a b : ℚ}
    (hconv : f 1 - f 0 ≤ f 2 - f 1 ∧ f 2 - f 1 ≤ f 3 - f 2 ∧ f 3 - f 2 ≤ f 4 - f 3)
    (h0 : f 0 ≤ 0) (h1 : f 1 ≤ a) (h2 : f 2 ≤ b) (h3 : f 3 ≤ 1 + a) (h4 : f 4 ≤ 2) :
    f 1 ≤ min a (min (b / 2) (1 / 2)) ∧
      f 2 ≤ min b (min (1 / 2 + a) 1) ∧
      f 3 ≤ min (1 + a) (min (1 + b / 2) (3 / 2)) := by
  obtain ⟨hc1, hc2, hc3⟩ := hconv
  refine ⟨le_min h1 (le_min ?_ ?_), le_min h2 (le_min ?_ ?_), le_min h3 (le_min ?_ ?_)⟩ <;>
    linarith

/-- Universal lower-convex-hull theorem and exact Newton trichotomy for genus-$2$ Weil
polynomials $P_{p, a_1, a_2}(T) = T^4 - a_1 T^3 + a_2 T^2 - p a_1 T + p^2$ at every prime $p$:
(i) `newtonPolyWeilHull p a1 a2` lies on or below every valuation point of $P_{p, a_1, a_2}$,
(ii) it is lower-convex and dominates every convex function lying below those valuation points,
(iii) it coincides identically with the vertex function of `newtonPolyClassifyWeil p a1 a2`,
and (iv) the three Newton polygons are characterized by $p \nmid a_2$ (ordinary),
$p \mid a_2 \land p \nmid a_1$ ($p$-rank $1$), and $p \mid a_1 \land p \mid a_2$
(supersingular). -/
theorem newtonPoly_weilHull_universal_and_trichotomy {p : ℕ} (hp : p.Prime) (a1 a2 : ℤ) :
    (∀ k : Fin 5,
        ((newtonPolyWeilHull p a1 a2 k : ℚ) : WithTop ℚ) ≤
          newtonPolyWeilPointVal p a1 a2 k) ∧
      (newtonPolyWeilHull p a1 a2 1 - newtonPolyWeilHull p a1 a2 0 ≤
        newtonPolyWeilHull p a1 a2 2 - newtonPolyWeilHull p a1 a2 1 ∧
      newtonPolyWeilHull p a1 a2 2 - newtonPolyWeilHull p a1 a2 1 ≤
        newtonPolyWeilHull p a1 a2 3 - newtonPolyWeilHull p a1 a2 2 ∧
      newtonPolyWeilHull p a1 a2 3 - newtonPolyWeilHull p a1 a2 2 ≤
        newtonPolyWeilHull p a1 a2 4 - newtonPolyWeilHull p a1 a2 3) ∧
      (∀ f : Fin 5 → ℚ,
        (f 1 - f 0 ≤ f 2 - f 1 ∧ f 2 - f 1 ≤ f 3 - f 2 ∧ f 3 - f 2 ≤ f 4 - f 3) →
        (∀ k : Fin 5, ((f k : ℚ) : WithTop ℚ) ≤ newtonPolyWeilPointVal p a1 a2 k) →
        ∀ k : Fin 5, f k ≤ newtonPolyWeilHull p a1 a2 k) ∧
      newtonPolyWeilHull p a1 a2 =
        newtonPolyVertex (newtonPolySlopesOfPolygon (newtonPolyClassifyWeil p a1 a2)) ∧
      (newtonPolyClassifyWeil p a1 a2 = .ordinary ↔ ¬ ((p : ℤ) ∣ a2)) ∧
      (newtonPolyClassifyWeil p a1 a2 = .pRankOne ↔ (p : ℤ) ∣ a2 ∧ ¬ ((p : ℤ) ∣ a1)) ∧
      (newtonPolyClassifyWeil p a1 a2 = .supersingular ↔ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a1) := by
  -- Step 1: Identify newtonPolyWeilHull with the canonical vertex function in all three cases.
  have hmatch : newtonPolyWeilHull p a1 a2 =
      newtonPolyVertex (newtonPolySlopesOfPolygon (newtonPolyClassifyWeil p a1 a2)) := by
    by_cases h2 : (p : ℤ) ∣ a2
    · by_cases h1 : (p : ℤ) ∣ a1
      · have hv1 : 1 ≤ newtonPolyTruncVal p a1 := truncVal_ge_one_of_dvd hp h1
        have hv2 : 1 ≤ newtonPolyTruncVal p a2 := truncVal_ge_one_of_dvd hp h2
        have hcls : newtonPolyClassifyWeil p a1 a2 = .supersingular := by
          simp [newtonPolyClassifyWeil, h2, h1]
        rw [hcls]; funext k
        rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
        · simp [newtonPolyWeilHull, newtonPoly_vertex_zero]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          have hm : min (newtonPolyTruncVal p a2 / 2) (1 / 2) = 1 / 2 := min_eq_right (by linarith)
          rw [newtonPolyVertex_val1, hm, min_eq_right (by linarith)]
          norm_num [newtonPolySupersingSlopes]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          have hm : min (1 / 2 + newtonPolyTruncVal p a1) 1 = 1 := min_eq_right (by linarith)
          rw [newtonPolyVertex_val2, hm, min_eq_right (by linarith)]
          norm_num [newtonPolySupersingSlopes]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          have hm : min (1 + newtonPolyTruncVal p a2 / 2) (3 / 2) = 3 / 2 :=
            min_eq_right (by linarith)
          rw [newtonPolyVertex_val3, hm, min_eq_right (by linarith)]
          norm_num [newtonPolySupersingSlopes]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          rw [newtonPolyVertex_val4]; norm_num [newtonPolySupersingSlopes]
      · have hv1 : newtonPolyTruncVal p a1 = 0 := truncVal_eq_zero_of_not_dvd hp h1
        have hv2 : 1 ≤ newtonPolyTruncVal p a2 := truncVal_ge_one_of_dvd hp h2
        have hcls : newtonPolyClassifyWeil p a1 a2 = .pRankOne := by
          simp [newtonPolyClassifyWeil, h2, h1]
        rw [hcls]; funext k
        rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
        · simp [newtonPolyWeilHull, newtonPoly_vertex_zero]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          rw [hv1, newtonPolyVertex_val1, min_eq_left (le_min (by linarith) (by norm_num))]
          norm_num [newtonPolyPRankOneSlopes]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          rw [hv1, newtonPolyVertex_val2, add_zero, min_eq_left (by norm_num : (1 / 2 : ℚ) ≤ 1),
            min_eq_right (by linarith)]
          norm_num [newtonPolyPRankOneSlopes]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          rw [hv1, newtonPolyVertex_val3, add_zero,
            min_eq_left (le_min (by linarith) (by norm_num))]
          norm_num [newtonPolyPRankOneSlopes]
        · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
          rw [newtonPolyVertex_val4]; norm_num [newtonPolyPRankOneSlopes]
    · have hv2 : newtonPolyTruncVal p a2 = 0 := truncVal_eq_zero_of_not_dvd hp h2
      have hv1nn : 0 ≤ newtonPolyTruncVal p a1 := by
        unfold newtonPolyTruncVal
        split_ifs
        · norm_num
        · exact le_min (by norm_num) (Nat.cast_nonneg _)
      have hcls : newtonPolyClassifyWeil p a1 a2 = .ordinary := by
        simp [newtonPolyClassifyWeil, h2]
      rw [hcls]; funext k
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · simp [newtonPolyWeilHull, newtonPoly_vertex_zero]
      · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
        rw [hv2, newtonPolyVertex_val1]
        have h0 : (0 : ℚ) / 2 = 0 := by norm_num
        rw [h0, min_eq_left (by norm_num : (0 : ℚ) ≤ 1 / 2), min_eq_right hv1nn]
        norm_num [newtonPolyOrdSlopes]
      · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
        rw [hv2, newtonPolyVertex_val2, min_eq_left (le_min (by linarith) (by norm_num))]
        norm_num [newtonPolyOrdSlopes]
      · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
        rw [hv2, newtonPolyVertex_val3]
        have h0 : (1 : ℚ) + 0 / 2 = 1 := by norm_num
        rw [h0, min_eq_left (by norm_num : (1 : ℚ) ≤ 3 / 2), min_eq_right (by linarith)]
        norm_num [newtonPolyOrdSlopes]
      · dsimp only [newtonPolyWeilHull, newtonPolySlopesOfPolygon]
        rw [newtonPolyVertex_val4]; norm_num [newtonPolyOrdSlopes]
  -- Step 2: Derive below-point property, convexity, universal maximality, and trichotomy.
  have hbelow : ∀ k : Fin 5,
      ((newtonPolyWeilHull p a1 a2 k : ℚ) : WithTop ℚ) ≤ newtonPolyWeilPointVal p a1 a2 k := by
    intro k
    have ht1 := truncVal_le_padicHeight p a1
    have ht2 := truncVal_le_padicHeight p a2
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · simp [newtonPolyWeilHull, newtonPolyWeilPointVal]
    · exact le_trans (WithTop.coe_le_coe.mpr (min_le_left _ _)) ht1
    · exact le_trans (WithTop.coe_le_coe.mpr (min_le_left _ _)) ht2
    · have hle : newtonPolyWeilHull p a1 a2 3 ≤ 1 + newtonPolyTruncVal p a1 := min_le_left _ _
      have hcast : ((1 + newtonPolyTruncVal p a1 : ℚ) : WithTop ℚ) =
          ((1 : ℚ) : WithTop ℚ) + ((newtonPolyTruncVal p a1 : ℚ) : WithTop ℚ) := rfl
      exact le_trans (WithTop.coe_le_coe.mpr hle)
        (hcast ▸ add_le_add (le_refl ((1 : ℚ) : WithTop ℚ)) ht1)
    · simp [newtonPolyWeilHull, newtonPolyWeilPointVal]
  have hconv : newtonPolyWeilHull p a1 a2 1 - newtonPolyWeilHull p a1 a2 0 ≤
      newtonPolyWeilHull p a1 a2 2 - newtonPolyWeilHull p a1 a2 1 ∧
      newtonPolyWeilHull p a1 a2 2 - newtonPolyWeilHull p a1 a2 1 ≤
        newtonPolyWeilHull p a1 a2 3 - newtonPolyWeilHull p a1 a2 2 ∧
      newtonPolyWeilHull p a1 a2 3 - newtonPolyWeilHull p a1 a2 2 ≤
        newtonPolyWeilHull p a1 a2 4 - newtonPolyWeilHull p a1 a2 3 := by
    rw [hmatch]
    have hmono : Monotone (newtonPolySlopesOfPolygon (newtonPolyClassifyWeil p a1 a2)) := by
      cases newtonPolyClassifyWeil p a1 a2
      · exact newtonPoly_ord_symm_int.1.2.2.1
      · exact newtonPoly_prank1_symm_int.1.2.2.1
      · exact newtonPoly_supersing_symm_int.1.2.2.1
    exact (newtonPoly_vertex_explicit_and_symm _).2.2.2.2.2.1 hmono
  have hmax : ∀ f : Fin 5 → ℚ,
      (f 1 - f 0 ≤ f 2 - f 1 ∧ f 2 - f 1 ≤ f 3 - f 2 ∧ f 3 - f 2 ≤ f 4 - f 3) →
      (∀ k : Fin 5, ((f k : ℚ) : WithTop ℚ) ≤ newtonPolyWeilPointVal p a1 a2 k) →
      ∀ k : Fin 5, f k ≤ newtonPolyWeilHull p a1 a2 k := by
    intro f hfc hfb k
    have hf0 : f 0 ≤ 0 := WithTop.coe_le_coe.mp (hfb 0)
    have hf4 : f 4 ≤ 2 := WithTop.coe_le_coe.mp (hfb 4)
    have hf1_le2 : f 1 ≤ 1 / 2 := by linarith [hfc.1, hfc.2.1, hfc.2.2, hf0, hf4]
    have hf2_le2 : f 2 ≤ 1 := by linarith [hfc.1, hfc.2.1, hfc.2.2, hf0, hf4]
    have hf3_le2 : f 3 ≤ 3 / 2 := by linarith [hfc.1, hfc.2.1, hfc.2.2, hf0, hf4]
    have hf1_tv : f 1 ≤ newtonPolyTruncVal p a1 := by
      unfold newtonPolyTruncVal
      split_ifs with ha1
      · linarith [hf1_le2]
      · have h1 := hfb 1
        simp only [newtonPolyWeilPointVal, newtonPolyPadicHeight, ha1, ↓reduceIte] at h1
        exact le_min (by linarith [hf1_le2]) (WithTop.coe_le_coe.mp h1)
    have hf2_tv : f 2 ≤ newtonPolyTruncVal p a2 := by
      unfold newtonPolyTruncVal
      split_ifs with ha2
      · linarith [hf2_le2]
      · have h2 := hfb 2
        simp only [newtonPolyWeilPointVal, newtonPolyPadicHeight, ha2, ↓reduceIte] at h2
        exact le_min (by linarith [hf2_le2]) (WithTop.coe_le_coe.mp h2)
    have hf3_tv : f 3 ≤ 1 + newtonPolyTruncVal p a1 := by
      unfold newtonPolyTruncVal
      split_ifs with ha1
      · linarith [hf3_le2]
      · have h3 := hfb 3
        simp only [newtonPolyWeilPointVal, newtonPolyPadicHeight, ha1, ↓reduceIte] at h3
        have h3q : f 3 ≤ 1 + ((padicValInt p a1 : ℕ) : ℚ) := WithTop.coe_le_coe.mp h3
        rw [add_min]
        exact le_min (by linarith [hf3_le2]) h3q
    obtain ⟨hb1, hb2, hb3⟩ := convex_below_point_bound hfc hf0 hf1_tv hf2_tv hf3_tv hf4
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hf4
  have htri1 : newtonPolyClassifyWeil p a1 a2 = .ordinary ↔ ¬ ((p : ℤ) ∣ a2) := by
    unfold newtonPolyClassifyWeil; split_ifs <;> simp_all
  have htri2 : newtonPolyClassifyWeil p a1 a2 = .pRankOne ↔ (p : ℤ) ∣ a2 ∧ ¬ ((p : ℤ) ∣ a1) := by
    unfold newtonPolyClassifyWeil; split_ifs <;> simp_all
  have htri3 : newtonPolyClassifyWeil p a1 a2 = .supersingular ↔ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a1 := by
    unfold newtonPolyClassifyWeil; split_ifs <;> simp_all
  exact ⟨hbelow, hconv, hmax, hmatch, htri1, htri2, htri3⟩

end MazurAndWeilHull

/-! ### 4. Grothendieck--Katz Specialization Partial Order -/

section GrothendieckKatzOrder

/-- Reflexivity, transitivity, and antisymmetry of `NewtonPolyLiesAbove` on slope sequences
(with antisymmetry unconditional on all slope quadruples since vertex sums uniquely determine
each slope). -/
theorem newtonPoly_liesAbove_partialOrder_on_monotone :
    (∀ ν : NewtonPolySlopes, NewtonPolyLiesAbove ν ν) ∧
      (∀ ν₁ ν₂ ν₃ : NewtonPolySlopes,
        NewtonPolyLiesAbove ν₁ ν₂ → NewtonPolyLiesAbove ν₂ ν₃ → NewtonPolyLiesAbove ν₁ ν₃) ∧
      (∀ ν₁ ν₂ : NewtonPolySlopes,
        NewtonPolyLiesAbove ν₁ ν₂ → NewtonPolyLiesAbove ν₂ ν₁ → ν₁ = ν₂) := by
  refine ⟨fun ν ↦ ⟨fun _ ↦ le_rfl, rfl⟩, ?_, ?_⟩
  · intro ν₁ ν₂ ν₃ ⟨h12, he12⟩ ⟨h23, he23⟩
    exact ⟨fun k ↦ le_trans (h23 k) (h12 k), he12.trans he23⟩
  · intro ν₁ ν₂ ⟨h12, _⟩ ⟨h21, _⟩
    have hv : ∀ k : Fin 5, newtonPolyVertex ν₁ k = newtonPolyVertex ν₂ k :=
      fun k ↦ le_antisymm (h21 k) (h12 k)
    have h1 := hv 1; have h2 := hv 2; have h3 := hv 3; have h4 := hv 4
    rw [newtonPolyVertex_val1, newtonPolyVertex_val1] at h1
    rw [newtonPolyVertex_val2, newtonPolyVertex_val2] at h2
    rw [newtonPolyVertex_val3, newtonPolyVertex_val3] at h3
    rw [newtonPolyVertex_val4, newtonPolyVertex_val4] at h4
    exact slopes_ext_four h1 (by linarith) (by linarith) (by linarith)

/-- Integer rank encoding of the Grothendieck--Katz specialization order on `NewtonPolyPolygon`
(`supersingular = 0 < pRankOne = 1 < ordinary = 2`, matching Zariski closure inclusion
$\mathcal{W}_{P_1} \subseteq \overline{\mathcal{W}_{P_2}}$). -/
@[expose]
def newtonPolyPolygonRank : NewtonPolyPolygon → ℕ
  | .supersingular => 0
  | .pRankOne => 1
  | .ordinary => 2

/-- Integer rank encoding of the geometric closure order on `NewtonPolyStratum`
(`superspecial = 0 < supersingular = 1 < pRankOne = 2 < ordinary = 3`, matching dimension and
Zariski closure inclusion). -/
@[expose]
def newtonPolyStratumRank : NewtonPolyStratum → ℕ
  | .superspecial => 0
  | .supersingular => 1
  | .pRankOne => 2
  | .ordinary => 3

instance instLENewtonPolyPolygon : LE NewtonPolyPolygon where
  le a b := newtonPolyPolygonRank a ≤ newtonPolyPolygonRank b

instance instLTNewtonPolyPolygon : LT NewtonPolyPolygon where
  lt a b := newtonPolyPolygonRank a < newtonPolyPolygonRank b

instance instDecidableLEPolygon : DecidableRel ((· ≤ ·) : NewtonPolyPolygon → _ → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (newtonPolyPolygonRank a ≤ newtonPolyPolygonRank b))

instance instDecidableLTPolygon : DecidableRel ((· < ·) : NewtonPolyPolygon → _ → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (newtonPolyPolygonRank a < newtonPolyPolygonRank b))

instance instLinearOrderNewtonPolyPolygon : LinearOrder NewtonPolyPolygon where
  le_refl a := Nat.le_refl (newtonPolyPolygonRank a)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := newtonPolyPolygonRank a)
  le_antisymm a b hab hba := by
    have heq : newtonPolyPolygonRank a = newtonPolyPolygonRank b := Nat.le_antisymm hab hba
    cases a <;> cases b <;> first | rfl | exact absurd heq (by decide)
  le_total a b := le_total (newtonPolyPolygonRank a) (newtonPolyPolygonRank b)
  toDecidableLE := instDecidableLEPolygon
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableLTPolygon

instance instLENewtonPolyStratum : LE NewtonPolyStratum where
  le a b := newtonPolyStratumRank a ≤ newtonPolyStratumRank b

instance instLTNewtonPolyStratum : LT NewtonPolyStratum where
  lt a b := newtonPolyStratumRank a < newtonPolyStratumRank b

instance instDecidableLEStratum : DecidableRel ((· ≤ ·) : NewtonPolyStratum → _ → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (newtonPolyStratumRank a ≤ newtonPolyStratumRank b))

instance instDecidableLTStratum : DecidableRel ((· < ·) : NewtonPolyStratum → _ → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (newtonPolyStratumRank a < newtonPolyStratumRank b))

instance instLinearOrderNewtonPolyStratum : LinearOrder NewtonPolyStratum where
  le_refl a := Nat.le_refl (newtonPolyStratumRank a)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := newtonPolyStratumRank a)
  le_antisymm a b hab hba := by
    have heq : newtonPolyStratumRank a = newtonPolyStratumRank b := Nat.le_antisymm hab hba
    cases a <;> cases b <;> first | rfl | exact absurd heq (by decide)
  le_total a b := le_total (newtonPolyStratumRank a) (newtonPolyStratumRank b)
  toDecidableLE := instDecidableLEStratum
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableLTStratum

private lemma liesAbove_prank1_ord :
    NewtonPolyLiesAbove newtonPolyPRankOneSlopes newtonPolyOrdSlopes := by
  refine ⟨fun k ↦ ?_, by norm_num [newtonPolyVertex_val4, newtonPolyPRankOneSlopes,
    newtonPolyOrdSlopes]⟩
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [newtonPoly_vertex_zero, newtonPolyVertex_val1, newtonPolyVertex_val2,
      newtonPolyVertex_val3, newtonPolyVertex_val4, newtonPolyPRankOneSlopes, newtonPolyOrdSlopes]

private lemma liesAbove_supersing_prank1 :
    NewtonPolyLiesAbove newtonPolySupersingSlopes newtonPolyPRankOneSlopes := by
  refine ⟨fun k ↦ ?_, by norm_num [newtonPolyVertex_val4, newtonPolySupersingSlopes,
    newtonPolyPRankOneSlopes]⟩
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [newtonPoly_vertex_zero, newtonPolyVertex_val1, newtonPolyVertex_val2,
      newtonPolyVertex_val3, newtonPolyVertex_val4, newtonPolySupersingSlopes,
      newtonPolyPRankOneSlopes]

/-- Grothendieck--Katz specialization theorem on $\mathcal{A}_2 \otimes \mathbb{F}_p$:
(i) on `NewtonPolyPolygon`, `P₁ ≤ P₂` is equivalent to `NewtonPolyLiesAbove (slopes P₁) (slopes P₂)`
and forms the linear chain `supersingular < pRankOne < ordinary`;
(ii) on `NewtonPolyStratum`, `s₁ ≤ s₂` forms the linear chain
`superspecial < supersingular < pRankOne < ordinary`;
(iii) `newtonPolyStratumToPolygon` is monotone;
(iv) `s₁ ≤ s₂ ↔ dim s₁ ≤ dim s₂ ↔ codim s₂ ≤ codim s₁`, with exact unit-codimension covering
steps $(0 \to 1 \to 2 \to 3)$. -/
theorem newtonPoly_grothendieck_katz_specialization :
    (∀ P₁ P₂ : NewtonPolyPolygon,
        P₁ ≤ P₂ ↔
          NewtonPolyLiesAbove (newtonPolySlopesOfPolygon P₁) (newtonPolySlopesOfPolygon P₂)) ∧
      ((NewtonPolyPolygon.supersingular : NewtonPolyPolygon) < .pRankOne ∧
        (NewtonPolyPolygon.pRankOne : NewtonPolyPolygon) < .ordinary) ∧
      ((NewtonPolyStratum.superspecial : NewtonPolyStratum) < .supersingular ∧
        (NewtonPolyStratum.supersingular : NewtonPolyStratum) < .pRankOne ∧
        (NewtonPolyStratum.pRankOne : NewtonPolyStratum) < .ordinary) ∧
      Monotone newtonPolyStratumToPolygon ∧
      (∀ s₁ s₂ : NewtonPolyStratum,
        (s₁ ≤ s₂ ↔ newtonPolyStratumDim s₁ ≤ newtonPolyStratumDim s₂) ∧
          (s₁ ≤ s₂ ↔ newtonPolyStratumCodim s₂ ≤ newtonPolyStratumCodim s₁)) ∧
      (newtonPolyStratumCodim .pRankOne - newtonPolyStratumCodim .ordinary = 1 ∧
        newtonPolyStratumCodim .supersingular - newtonPolyStratumCodim .pRankOne = 1 ∧
        newtonPolyStratumCodim .superspecial - newtonPolyStratumCodim .supersingular = 1) := by
  obtain ⟨_, _, hc0, hc1, hc2, hc3, hd0, hd1, hd2, hd3, _, _, _, _, _⟩ :=
    newtonPoly_stratum_invariants_and_codim
  have hrefl := newtonPoly_liesAbove_partialOrder_on_monotone.1
  have htrans := newtonPoly_liesAbove_partialOrder_on_monotone.2.1
  have hss_ord : NewtonPolyLiesAbove newtonPolySupersingSlopes newtonPolyOrdSlopes :=
    htrans _ _ _ liesAbove_supersing_prank1 liesAbove_prank1_ord
  refine ⟨?_, ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro P₁ P₂
    cases P₁ <;> cases P₂
    · exact ⟨fun _ ↦ hrefl _, fun _ ↦ le_rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hv, _⟩ ↦ by
        have h2 := hv 2; norm_num [newtonPolySlopesOfPolygon, newtonPolyVertex_val2,
          newtonPolyOrdSlopes, newtonPolyPRankOneSlopes] at h2⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hv, _⟩ ↦ by
        have h2 := hv 2; norm_num [newtonPolySlopesOfPolygon, newtonPolyVertex_val2,
          newtonPolyOrdSlopes, newtonPolySupersingSlopes] at h2⟩
    · exact ⟨fun _ ↦ liesAbove_prank1_ord, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ hrefl _, fun _ ↦ le_rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun ⟨hv, _⟩ ↦ by
        have h2 := hv 2; norm_num [newtonPolySlopesOfPolygon, newtonPolyVertex_val2,
          newtonPolyPRankOneSlopes, newtonPolySupersingSlopes] at h2⟩
    · exact ⟨fun _ ↦ hss_ord, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ liesAbove_supersing_prank1, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ hrefl _, fun _ ↦ le_rfl⟩
  · intro s₁ s₂ hs
    cases s₁ <;> cases s₂ <;> first | decide | exact absurd hs (by decide)
  · intro s₁ s₂
    have hdim : ∀ s : NewtonPolyStratum, newtonPolyStratumDim s = newtonPolyStratumRank s := by
      intro s; cases s <;> simp [newtonPolyStratumRank, hd0, hd1, hd2, hd3]
    have hcod : ∀ s : NewtonPolyStratum,
        newtonPolyStratumCodim s = 3 - newtonPolyStratumRank s := by
      intro s; cases s <;> simp [newtonPolyStratumRank, hc0, hc1, hc2, hc3]
    have hle : ∀ s : NewtonPolyStratum, newtonPolyStratumRank s ≤ 3 := by
      intro s; cases s <;> decide
    rw [hdim s₁, hdim s₂, hcod s₁, hcod s₂]
    have h1 := hle s₁
    have h2 := hle s₂
    change (newtonPolyStratumRank s₁ ≤ newtonPolyStratumRank s₂ ↔ _) ∧
      (newtonPolyStratumRank s₁ ≤ newtonPolyStratumRank s₂ ↔ _)
    exact ⟨Iff.rfl, by omega⟩
  · omega

end GrothendieckKatzOrder

/-! ### 5. Ground Realizations ($p = 2, 3, 5, 7$) and Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- Universal prime-parametric Weil realizations of all three genus-$2$ Newton polygons:
$(T^2 - T + p)^2$ (ordinary), $(T^2 - T + p)(T^2 + p)$ ($p$-rank $1$), and $(T^2 + p)^2$
(supersingular) for every prime $p$, together with concrete specializations at
$p \in \{2, 3, 5, 7\}$. -/
theorem newtonPoly_ground_realizations_and_primes :
    (∀ p : ℕ, p.Prime →
        newtonPolyClassifyWeil p 2 (2 * (p : ℤ) + 1) = .ordinary ∧
        newtonPolyClassifyWeil p 1 (2 * (p : ℤ)) = .pRankOne ∧
        newtonPolyClassifyWeil p 0 (2 * (p : ℤ)) = .supersingular ∧
        newtonPolyWeilPoly p 2 (2 * (p : ℤ) + 1) = (X ^ 2 - X + C (p : ℤ)) ^ 2 ∧
        newtonPolyWeilPoly p 1 (2 * (p : ℤ)) = (X ^ 2 - X + C (p : ℤ)) * (X ^ 2 + C (p : ℤ)) ∧
        newtonPolyWeilPoly p 0 (2 * (p : ℤ)) = (X ^ 2 + C (p : ℤ)) ^ 2) ∧
      (newtonPolyClassifyWeil 2 2 5 = .ordinary ∧
        newtonPolyClassifyWeil 3 1 6 = .pRankOne ∧
        newtonPolyClassifyWeil 5 0 10 = .supersingular ∧
        newtonPolyClassifyWeil 7 0 0 = .supersingular) := by
  have huniv : ∀ p : ℕ, p.Prime →
      newtonPolyClassifyWeil p 2 (2 * (p : ℤ) + 1) = .ordinary ∧
      newtonPolyClassifyWeil p 1 (2 * (p : ℤ)) = .pRankOne ∧
      newtonPolyClassifyWeil p 0 (2 * (p : ℤ)) = .supersingular ∧
      newtonPolyWeilPoly p 2 (2 * (p : ℤ) + 1) = (X ^ 2 - X + C (p : ℤ)) ^ 2 ∧
      newtonPolyWeilPoly p 1 (2 * (p : ℤ)) = (X ^ 2 - X + C (p : ℤ)) * (X ^ 2 + C (p : ℤ)) ∧
      newtonPolyWeilPoly p 0 (2 * (p : ℤ)) = (X ^ 2 + C (p : ℤ)) ^ 2 := by
    intro p hp
    have hp_gt1 : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
    have hndvd1 : ¬ ((p : ℤ) ∣ 1) := by
      intro hdvd
      have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
      omega
    have hndvd2p1 : ¬ ((p : ℤ) ∣ (2 * (p : ℤ) + 1)) := by
      intro hdvd
      have h1 : (p : ℤ) ∣ 1 := by
        have hsub := dvd_sub hdvd (dvd_mul_left (p : ℤ) 2)
        simpa using hsub
      exact hndvd1 h1
    have hdvd2p : (p : ℤ) ∣ (2 * (p : ℤ)) := dvd_mul_left (p : ℤ) 2
    have htr := newtonPoly_weilHull_universal_and_trichotomy hp
    refine ⟨(htr 2 (2 * (p : ℤ) + 1)).2.2.2.2.1.mpr hndvd2p1,
      (htr 1 (2 * (p : ℤ))).2.2.2.2.2.1.mpr ⟨hdvd2p, hndvd1⟩,
      (htr 0 (2 * (p : ℤ))).2.2.2.2.2.2.mpr ⟨hdvd2p, dvd_zero _⟩, ?_, ?_, ?_⟩
    · simp only [newtonPolyWeilPoly, map_add, map_mul, map_ofNat, map_one, map_pow]; ring
    · simp only [newtonPolyWeilPoly, map_mul, map_ofNat, map_one, map_pow]; ring
    · simp only [newtonPolyWeilPoly, map_zero, map_mul, map_ofNat, map_pow, zero_mul, sub_zero,
        mul_zero]; ring
  refine ⟨huniv, (huniv 2 (by norm_num)).1, (huniv 3 (by norm_num)).2.1,
    (huniv 5 (by norm_num)).2.2.1, ?_⟩
  exact (newtonPoly_weilHull_universal_and_trichotomy (by norm_num : Nat.Prime 7) 0 0
    ).2.2.2.2.2.2.mpr ⟨dvd_zero _, dvd_zero _⟩

/-- Four-way sharpness obstructions proving that each hypothesis of the classification and
Mazur theorems is essential:
(i) $(0, 1/3, 2/3, 1)$ is symmetric and satisfies Mazur's inequality but fails break-point
integrality at $k = 2$;
(ii) $(-1/2, 1/2, 1/2, 3/2)$ satisfies reflection symmetry and break-point integrality but
violates $[0, 1]$ slope bounds and Mazur's inequality at $k = 1$;
(iii) $(0, 0, 0, 2)$ is monotone with integral break points and endpoint $(4, 2)$ but fails
symplectic symmetry and Mazur's inequality at $k = 3$;
(iv) supersingular and superspecial strata share the identical slope-$1/2$ Newton polygon yet
have strictly distinct $a$-numbers ($1 \ne 2$), dimensions ($1 \ne 0$), and codimensions
($2 \ne 3$). -/
theorem newtonPoly_sharpness_suite :
    (NewtonPolyIsSymm ![0, 1 / 3, 2 / 3, 1] ∧
        NewtonPolySatisfiesMazur ![0, 1 / 3, 2 / 3, 1] ∧
        ¬ NewtonPolyHasIntegralBreaks ![0, 1 / 3, 2 / 3, 1]) ∧
      (¬ NewtonPolyIsSymm ![-1 / 2, 1 / 2, 1 / 2, 3 / 2] ∧
        ¬ NewtonPolySatisfiesMazur ![-1 / 2, 1 / 2, 1 / 2, 3 / 2]) ∧
      (Monotone (![0, 0, 0, 2] : NewtonPolySlopes) ∧
        NewtonPolyHasIntegralBreaks ![0, 0, 0, 2] ∧
        newtonPolyVertex ![0, 0, 0, 2] 4 = 2 ∧
        ¬ NewtonPolyIsSymm ![0, 0, 0, 2] ∧
        ¬ NewtonPolySatisfiesMazur ![0, 0, 0, 2]) ∧
      (newtonPolyStratumToPolygon .supersingular = newtonPolyStratumToPolygon .superspecial ∧
        newtonPolyStratumANumber .supersingular ≠ newtonPolyStratumANumber .superspecial ∧
        newtonPolyStratumDim .supersingular ≠ newtonPolyStratumDim .superspecial ∧
        newtonPolyStratumCodim .supersingular ≠ newtonPolyStratumCodim .superspecial) := by
  obtain ⟨_, _, _, _, hc2, hc3, _, _, hd2, hd3, _, _, _, _, _⟩ :=
    newtonPoly_stratum_invariants_and_codim
  have h1_sym : NewtonPolyIsSymm ![0, 1 / 3, 2 / 3, 1] :=
    ⟨fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num,
      fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num,
      fun i j hij ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp_all <;> norm_num,
      fun i ↦ by rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num [Fin.rev]⟩
  have h1_nint : ¬ NewtonPolyHasIntegralBreaks ![0, 1 / 3, 2 / 3, 1] := fun hint ↦ by
    obtain ⟨n, hn⟩ := hint 2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))))
    rw [newtonPolyVertex_val2] at hn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hn
    exact no_int_strictly_between_zero_and_half hn (by norm_num) (by norm_num)
  have h2_nmaz : ¬ NewtonPolySatisfiesMazur ![-1 / 2, 1 / 2, 1 / 2, 3 / 2] := fun ⟨hv, _⟩ ↦ by
    have h1 := hv 1; norm_num [newtonPolyVertex_val1, newtonPolyHodgeSlopes] at h1
  have h2_nsym : ¬ NewtonPolyIsSymm ![-1 / 2, 1 / 2, 1 / 2, 3 / 2] := fun hsym ↦ by
    have h0 := hsym.1 0; norm_num at h0
  have h3_mono : Monotone (![0, 0, 0, 2] : NewtonPolySlopes) := fun i j hij ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp_all
  have h3_int : NewtonPolyHasIntegralBreaks ![0, 0, 0, 2] := fun k hk ↦ by
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, newtonPoly_vertex_zero _⟩
    · exact False.elim (not_break_of_eq (by decide) (by decide)
        (fun _ ↦ by norm_num) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) hk)
    · exact False.elim (not_break_of_eq (by decide) (by decide)
        (fun h ↦ absurd h (by decide)) (fun _ ↦ by norm_num) (fun h ↦ absurd h (by decide)) hk)
    · exact ⟨0, by norm_num [newtonPolyVertex_val3]⟩
    · exact ⟨2, by norm_num [newtonPolyVertex_val4]⟩
  have h3_nsym : ¬ NewtonPolyIsSymm ![0, 0, 0, 2] := fun hsym ↦ by
    have h3 := hsym.2.1 3; norm_num at h3
  have h3_nmaz : ¬ NewtonPolySatisfiesMazur ![0, 0, 0, 2] := fun ⟨hv, _⟩ ↦ by
    have h3 := hv 3; norm_num [newtonPolyVertex_val3, newtonPolyHodgeSlopes] at h3
  refine ⟨⟨h1_sym, newtonPoly_mazur_inequality_symm.1 _ h1_sym, h1_nint⟩,
    ⟨h2_nsym, h2_nmaz⟩,
    ⟨h3_mono, h3_int, by norm_num [newtonPolyVertex_val4], h3_nsym, h3_nmaz⟩,
    ⟨rfl, by decide, by rw [hd2, hd3]; decide, by rw [hc2, hc3]; decide⟩⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
