module

public import PaperLib.KnotTheory.Grid.Symmetry
public import TauCeti.KnotTheory.Alexander
public import TauCeti.KnotTheory.Grid.FigureEight
public import TauCeti.KnotTheory.Grid.TorusLink.UnknottingNumber

import Mathlib.Algebra.Field.ZMod
import TauCeti.KnotTheory.Grid.TorusLink.EulerCharacteristic

/-!
# Grid Link Gordian Distance, Concordance Symmetries, and Torus Knot Bounds

Let `TauCeti.GridLink` be the type of grid links — toroidal grid diagrams of arbitrary size modulo
cyclic permutations, row and column commutations, and corner stabilizations and destabilizations.
Two distinct grid links are adjacent in `TauCeti.GridLink.crossingChangeGraph` when they are
represented by grid diagrams of the same size related by a single row or column cross-commutation
(`TauCeti.GridLink.IsCrossingChange`). This module develops the two-variable extended Gordian
distance on `TauCeti.GridLink`, the diagram-symmetry invariance of the Ozsváth–Stipsicz–Szabó
concordance invariant `τ`, the division-free concordance formula and Milnor unknotting comparison
on standard torus knot grids together with infinite grid-knot separation, and the unique
stabilization factorization comparing fully blocked grid Euler characteristics with Seifert-matrix
Alexander polynomials.

## Main declarations

* `TauCeti.GridLink.gordianEdist`: the two-variable extended Gordian distance
  $d_{\mathrm{G}}(L, L') \in \mathbb{N}_\infty$ on grid links, defined as extended graph distance in
  `TauCeti.GridLink.crossingChangeGraph`.
* `TauCeti.GridLink.gordianEdist_self`, `TauCeti.GridLink.gordianEdist_eq_zero_iff`,
  `TauCeti.GridLink.gordianEdist_comm`, `TauCeti.GridLink.gordianEdist_triangle`,
  `TauCeti.GridLink.IsCrossingChange.gordianEdist_le_one`,
  `TauCeti.GridLink.gordianEdist_eq_one_iff`, `TauCeti.GridLink.gordianEdist_le_one_iff`:
  extended metric laws and single-crossing-change characterizations of Gordian distance.
* `TauCeti.GridLink.gordianEdist_unknot_right`, `TauCeti.GridLink.gordianEdist_unknot_left`,
  `TauCeti.GridLink.unknottingNumber_le_gordianEdist_add`: specialization of Gordian distance at
  `TauCeti.GridLink.unknot` to `TauCeti.GridLink.unknottingNumber` and the Lipschitz inequality
  $u(L) \le d_{\mathrm{G}}(L, L') + u(L')$.
* `TauCeti.GridLink.gordianEdist_transpose`,
  `TauCeti.GridLink.componentCount_eq_of_gordianEdist_ne_top`,
  `TauCeti.GridLink.isKnot_iff_of_gordianEdist_ne_top`,
  `TauCeti.GridLink.gordianEdist_eq_top_of_componentCount_ne`,
  `TauCeti.GridLink.gordianEdist_toGridLink_torusLink_one_one_of_isKnot`: diagonal-reflection
  isometry, component-count conservation, and infinite-distance witnesses between multi-component
  torus links and knots.
* `TauCeti.GridDiagram.IsKnot.tau_rotate`,
  `TauCeti.GridDiagram.IsKnot.tau_of_isKnot_transpose`,
  `TauCeti.GridLink.IsKnot.tau_of_isKnot_transpose` (with `TauCeti.GridDiagram.IsKnot.tau_transpose`
  and `TauCeti.GridLink.IsKnot.tau_transpose` re-exported from `TauCeti`): invariance of $\tau_K$
  under diagonal reflection and toroidal half-turn over any commutative ring `K` of characteristic
  two.
* `TauCeti.GridDiagram.even_mul_of_coprime_add_one`,
  `TauCeti.GridDiagram.two_dvd_mul_of_coprime_add_one`,
  `TauCeti.GridDiagram.natAbs_tau_torusLink`,
  `TauCeti.GridDiagram.abs_tau_torusLink`,
  `TauCeti.GridLink.natAbs_tau_toGridLink_torusLink`,
  `TauCeti.GridLink.unknottingNumber_toGridLink_torusLink_le_natAbs_tau`: parity of $pq$,
  division-free integer formula $\tau_K(G_{p,q}) = \tau_K(L_{p,q}) = -(pq / 2)$, and the Milnor
  unknotting upper bound $u(L_{p,q}) \le |\tau_K(L_{p,q})|$ over a field `K` of characteristic two.
* `TauCeti.GridDiagram.tau_torusLink_one_two_mul`,
  `TauCeti.GridLink.tau_toGridLink_torusLink_one_two_mul`,
  `TauCeti.GridLink.injective_toGridLink_torusLink_one_two_mul`,
  `TauCeti.GridLink.toGridLink_torusLink_one_two_mul_eq_unknot_iff`,
  `TauCeti.GridLink.toGridLink_torusLink_one_two_ne_unknot`,
  `TauCeti.GridLink.unknottingNumber_toGridLink_torusLink_one_two`,
  `TauCeti.GridLink.gordianEdist_toGridLink_torusLink_one_two_mul_succ`: exact concordance values,
  injectivity of $k \mapsto L_{1, 2k}$ into `TauCeti.GridLink`, exact unknotting number $1$ of the
  trefoil grid link, and exact unit Gordian distance between consecutive $(2, 2k + 1)$ torus knots.
* `LaurentPolynomial.one_sub_T_ne_zero`, `LaurentPolynomial.one_sub_T_neg_two_ne_zero`,
  `LaurentPolynomial.one_sub_T_pow_ne_zero`, `LaurentPolynomial.one_sub_T_neg_two_pow_ne_zero`,
  `LaurentPolynomial.mul_right_inj_of_one_sub_T_pow`,
  `LaurentPolynomial.mul_right_inj_of_one_sub_T_neg_two_pow`,
  `TauCeti.OddComponentGridDiagram.gradedHomologyEulerChar_torusLink_one_two_eq_mul_alexander`,
  `TauCeti.OddComponentGridDiagram.gradedHomologyEulerChar_figureEight_eq_mul_alexander`:
  regularity of $(1 - T^{-2})^k$ and unique factorization of the trefoil and figure-eight fully
  blocked grid Euler characteristics via variable-doubled Seifert-matrix Alexander polynomials.
-/

public section

open LaurentPolynomial

/-! ### Two-variable Gordian distance on grid links -/

namespace TauCeti.GridLink

/-- The extended Gordian distance $d_{\mathrm{G}}(L, L') \in \mathbb{N}_\infty$ between two grid
links `L` and `L'`: the extended graph distance between `L` and `L'` in the crossing-change graph
`crossingChangeGraph`, equal to the minimum length of a crossing-change sequence joining `L` to `L'`
or `⊤` when no such sequence exists. -/
noncomputable def gordianEdist (L L' : GridLink) : ℕ∞ :=
  crossingChangeGraph.edist L L'

/-- The Gordian distance between two grid links is their extended distance in
`crossingChangeGraph`. -/
theorem gordianEdist_def (L L' : GridLink) :
    gordianEdist L L' = crossingChangeGraph.edist L L' :=
  (rfl)

/-- Every grid link has Gordian distance zero from itself. -/
@[simp]
theorem gordianEdist_self (L : GridLink) : gordianEdist L L = 0 :=
  SimpleGraph.edist_self

/-- Two grid links have Gordian distance zero if and only if they are equal. -/
@[simp]
theorem gordianEdist_eq_zero_iff {L L' : GridLink} :
    gordianEdist L L' = 0 ↔ L = L' :=
  SimpleGraph.edist_eq_zero_iff

/-- Two grid links have nonzero Gordian distance if and only if they are distinct. -/
theorem gordianEdist_ne_zero_iff {L L' : GridLink} :
    gordianEdist L L' ≠ 0 ↔ L ≠ L' :=
  gordianEdist_eq_zero_iff.not

/-- Two grid links have positive Gordian distance if and only if they are distinct. -/
theorem gordianEdist_pos_iff {L L' : GridLink} :
    0 < gordianEdist L L' ↔ L ≠ L' :=
  pos_iff_ne_zero.trans gordianEdist_ne_zero_iff

/-- Gordian distance on grid links is symmetric. -/
theorem gordianEdist_comm (L L' : GridLink) :
    gordianEdist L L' = gordianEdist L' L :=
  SimpleGraph.edist_comm

/-- Gordian distance satisfies the extended triangle inequality on grid links. -/
theorem gordianEdist_triangle (L L' L'' : GridLink) :
    gordianEdist L L'' ≤ gordianEdist L L' + gordianEdist L' L'' :=
  SimpleGraph.edist_triangle

/-- Two grid links related by a single crossing change have Gordian distance at most `1`. -/
theorem IsCrossingChange.gordianEdist_le_one {L L' : GridLink} (h : IsCrossingChange L L') :
    gordianEdist L L' ≤ 1 :=
  h.edist_le_one

/-- Two grid links have Gordian distance `1` if and only if they are distinct and differ by a
single crossing change. -/
theorem gordianEdist_eq_one_iff {L L' : GridLink} :
    gordianEdist L L' = 1 ↔ L ≠ L' ∧ IsCrossingChange L L' := by
  rw [gordianEdist_def, SimpleGraph.edist_eq_one_iff_adj, crossingChangeGraph_adj]

/-- Two grid links have Gordian distance at most `1` if and only if they are equal or differ by a
single crossing change. -/
theorem gordianEdist_le_one_iff {L L' : GridLink} :
    gordianEdist L L' ≤ 1 ↔ L = L' ∨ IsCrossingChange L L' := by
  rw [gordianEdist_def, SimpleGraph.edist_le_one_iff_adj_or_eq, crossingChangeGraph_adj]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | h)
    · exact Or.inr rfl
    · by_cases hne : L = L'
      · exact Or.inr hne
      · exact Or.inl ⟨hne, h⟩

/-- The grid links presented by two diagrams of the same size related by a cross-commutation have
Gordian distance at most `1`. -/
theorem _root_.TauCeti.GridDiagram.IsCrossCommutation.gordianEdist_toGridLink_le_one {n : ℕ}
    {G G' : GridDiagram n} (h : G.IsCrossCommutation G') :
    gordianEdist G.toGridLink G'.toGridLink ≤ 1 :=
  h.isCrossingChange.gordianEdist_le_one

/-- The Gordian distance from a grid link `L` to `unknot` equals its unknotting number. -/
@[simp]
theorem gordianEdist_unknot_right (L : GridLink) :
    gordianEdist L unknot = L.unknottingNumber :=
  (unknottingNumber_def L).symm

/-- The Gordian distance from `unknot` to a grid link `L` equals its unknotting number. -/
@[simp]
theorem gordianEdist_unknot_left (L : GridLink) :
    gordianEdist unknot L = L.unknottingNumber := by
  rw [gordianEdist_comm, gordianEdist_unknot_right]

/-- The unknotting number of `L` is bounded above by the Gordian distance from `L` to `L'` plus
the unknotting number of `L'`. -/
theorem unknottingNumber_le_gordianEdist_add (L L' : GridLink) :
    L.unknottingNumber ≤ gordianEdist L L' + L'.unknottingNumber := by
  rw [← gordianEdist_unknot_right, ← gordianEdist_unknot_right]
  exact gordianEdist_triangle L L' unknot

/-- Symmetric form of the Gordian Lipschitz bound for unknotting number. -/
theorem unknottingNumber_le_add_gordianEdist (L L' : GridLink) :
    L.unknottingNumber ≤ L'.unknottingNumber + gordianEdist L L' := by
  rw [add_comm]
  exact unknottingNumber_le_gordianEdist_add L L'

/-- Diagonal reflection is an isometry of the extended Gordian distance on grid links. -/
@[simp]
theorem gordianEdist_transpose (L L' : GridLink) :
    gordianEdist L.transpose L'.transpose = gordianEdist L L' := by
  rw [gordianEdist_def, gordianEdist_def, crossingChangeGraph_edist_transpose]

/-- Moving diagonal reflection from the first argument to the second preserves Gordian distance. -/
theorem gordianEdist_transpose_left (L L' : GridLink) :
    gordianEdist L.transpose L' = gordianEdist L L'.transpose := by
  rw [← gordianEdist_transpose L.transpose L', transpose_transpose]

/-- Simultaneously exchanging the winding parameters of two standard torus link grids preserves
the Gordian distance between their grid links. -/
theorem gordianEdist_toGridLink_torusLink_comm (p q p' q' : ℕ) :
    gordianEdist (GridDiagram.torusLink q p).toGridLink
        (GridDiagram.torusLink q' p').toGridLink =
      gordianEdist (GridDiagram.torusLink p q).toGridLink
        (GridDiagram.torusLink p' q').toGridLink := by
  rw [← toGridLink_transpose_torusLink, ← toGridLink_transpose_torusLink,
    ← transpose_toGridLink, ← transpose_toGridLink, gordianEdist_transpose]

/-- Removing one full twist on `p + 1` strands from a standard torus link grid changes the grid link
by Gordian distance at most `(p + 1).choose 2`. -/
theorem gordianEdist_torusLink_add_le (p q : ℕ) :
    gordianEdist (GridDiagram.torusLink p (q + (p + 1))).toGridLink
      (GridDiagram.torusLink p q).toGridLink ≤ (p + 1).choose 2 := by
  rw [gordianEdist_def]
  exact crossingChangeGraph_edist_torusLink_add_le p q

private theorem componentCount_eq_of_crossingChange_reachable {L L' : GridLink}
    (h : crossingChangeGraph.Reachable L L') : L.componentCount = L'.componentCount := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (crossingChangeGraph_adj.mp hadj).2.componentCount_eq.symm

/-- Grid links at finite Gordian distance have the same number of link components. -/
theorem componentCount_eq_of_gordianEdist_ne_top {L L' : GridLink}
    (h : gordianEdist L L' ≠ ⊤) : L.componentCount = L'.componentCount := by
  rw [gordianEdist_def] at h
  exact componentCount_eq_of_crossingChange_reachable (SimpleGraph.reachable_of_edist_ne_top h)

/-- Being a knot (`componentCount = 1`) is invariant across finite Gordian distance. -/
theorem isKnot_iff_of_gordianEdist_ne_top {L L' : GridLink}
    (h : gordianEdist L L' ≠ ⊤) : L.IsKnot ↔ L'.IsKnot := by
  rw [isKnot_def, componentCount_eq_of_gordianEdist_ne_top h, isKnot_def]

/-- Grid links with different numbers of link components lie at infinite Gordian distance. -/
theorem gordianEdist_eq_top_of_componentCount_ne {L L' : GridLink}
    (h : L.componentCount ≠ L'.componentCount) : gordianEdist L L' = ⊤ := by
  by_contra hne
  exact h (componentCount_eq_of_gordianEdist_ne_top hne)

/-- A knot grid link and a non-knot grid link lie at infinite Gordian distance. -/
theorem gordianEdist_eq_top_of_isKnot_of_not_isKnot {L L' : GridLink}
    (hL : L.IsKnot) (hL' : ¬L'.IsKnot) : gordianEdist L L' = ⊤ := by
  by_contra hne
  exact hL' ((isKnot_iff_of_gordianEdist_ne_top hne).mp hL)

/-- A non-knot grid link and a knot grid link lie at infinite Gordian distance. -/
theorem gordianEdist_eq_top_of_not_isKnot_of_isKnot {L L' : GridLink}
    (hL : ¬L.IsKnot) (hL' : L'.IsKnot) : gordianEdist L L' = ⊤ := by
  rw [gordianEdist_comm]
  exact gordianEdist_eq_top_of_isKnot_of_not_isKnot hL' hL

/-- Concrete infinite-distance witness: the two-component Hopf grid link
`(GridDiagram.torusLink 1 1).toGridLink` has Gordian distance `⊤` from every grid knot. -/
theorem gordianEdist_toGridLink_torusLink_one_one_of_isKnot {L : GridLink} (hL : L.IsKnot) :
    gordianEdist (GridDiagram.torusLink 1 1).toGridLink L = ⊤ := by
  refine gordianEdist_eq_top_of_not_isKnot_of_isKnot ?_ hL
  rw [isKnot_toGridLink]
  exact GridDiagram.not_isKnot_torusLink_one_one

/-- Symmetric form of `gordianEdist_toGridLink_torusLink_one_one_of_isKnot`: every grid knot has
Gordian distance `⊤` to the Hopf grid link `(GridDiagram.torusLink 1 1).toGridLink`. -/
theorem gordianEdist_of_isKnot_toGridLink_torusLink_one_one {L : GridLink} (hL : L.IsKnot) :
    gordianEdist L (GridDiagram.torusLink 1 1).toGridLink = ⊤ := by
  rw [gordianEdist_comm]
  exact gordianEdist_toGridLink_torusLink_one_one_of_isKnot hL

/-- Concrete multi-component witness: the two-component Hopf grid link `(torusLink 1 1).toGridLink`
and the three-component `(3, 3)` torus grid link `(torusLink 2 2).toGridLink` have Gordian distance
`⊤`. -/
theorem gordianEdist_toGridLink_torusLink_one_one_torusLink_two_two :
    gordianEdist (GridDiagram.torusLink 1 1).toGridLink
      (GridDiagram.torusLink 2 2).toGridLink = ⊤ := by
  apply gordianEdist_eq_top_of_componentCount_ne
  rw [componentCount_toGridLink, componentCount_toGridLink,
    GridDiagram.componentCount_torusLink_one_one, GridDiagram.componentCount_torusLink]
  decide

end TauCeti.GridLink

/-! ### Diagonal reflection and half-turn symmetries of the grid concordance invariant `τ` -/

namespace TauCeti.GridDiagram.IsKnot

section Symmetries

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (K : Type*) [CommRing K] [CharP K 2]

/-- Toroidal half-turn rotation preserves the concordance invariant `τ` of a knot grid diagram over
any commutative ring of characteristic two. -/
@[simp]
theorem tau_rotate : ((G.isKnot_rotate).mpr hG).tau K = hG.tau K :=
  (hG.unblockedHomologyIsomorphic_rotate K).tau_eq.symm

end Symmetries

/-- Evaluating `τ` on any knot witness for `G.transpose` agrees with `τ` on `G`. -/
theorem tau_of_isKnot_transpose {n : ℕ} {G : GridDiagram n} (hG' : G.transpose.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] :
    hG'.tau K = ((G.isKnot_transpose).mp hG').tau K :=
  tau_transpose K hG'

/-- Evaluating `τ` on any knot witness for `G.rotate` agrees with `τ` on `G`. -/
theorem tau_of_isKnot_rotate {n : ℕ} {G : GridDiagram n} (hG' : G.rotate.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] :
    hG'.tau K = ((G.isKnot_rotate).mp hG').tau K := by
  have heq : hG' = (G.isKnot_rotate).mpr ((G.isKnot_rotate).mp hG') :=
    Subsingleton.elim _ _
  rw [heq, tau_rotate]

end TauCeti.GridDiagram.IsKnot

namespace TauCeti.GridLink.IsKnot

/-- Evaluating `τ` on any knot witness for `L.transpose` agrees with `τ` on `L`. -/
theorem tau_of_isKnot_transpose {L : GridLink} (hL' : L.transpose.IsKnot)
    (K : Type*) [CommRing K] [CharP K 2] :
    hL'.tau K = (GridLink.isKnot_transpose.mp hL').tau K :=
  tau_transpose K hL'

end TauCeti.GridLink.IsKnot

/-! ### Division-free torus knot concordance formula, Milnor bound, and infinite knot separation -/

namespace TauCeti.GridDiagram

/-- If `p + 1` and `q + 1` are coprime, then the product `p * q` is even: `p + 1` and `q + 1`
cannot both be even, so `p` and `q` cannot both be odd. -/
theorem even_mul_of_coprime_add_one {p q : ℕ} (h : (p + 1).Coprime (q + 1)) :
    Even (p * q) := by
  rw [Nat.even_mul]
  by_contra! hodd
  rcases hodd with ⟨hp, hq⟩
  exact Nat.not_coprime_of_dvd_of_dvd one_lt_two
    (Odd.add_odd hp ⟨0, rfl⟩).two_dvd (Odd.add_odd hq ⟨0, rfl⟩).two_dvd h

/-- If `p + 1` and `q + 1` are coprime, then `2` divides `p * q`. -/
theorem two_dvd_mul_of_coprime_add_one {p q : ℕ} (h : (p + 1).Coprime (q + 1)) :
    2 ∣ p * q :=
  (even_mul_of_coprime_add_one h).two_dvd

section TorusKnotTau

variable {p q : ℕ} (h : (p + 1).Coprime (q + 1))

/-- On the standard `(p + 1, q + 1)` torus knot grid with `(p + 1).Coprime (q + 1)`, the `X`-marking
state sits in exact integer Alexander degree `p * q / 2`. -/
theorem alexanderℤ_torusLink_X :
    ((isKnot_torusLink_iff p q).mpr h).toOddComponentGridDiagram.alexanderℤ
        (torusLink p q).X = ((p * q / 2 : ℕ) : ℤ) := by
  have hdvd : 2 * (p * q / 2) = p * q :=
    Nat.mul_div_cancel' (two_dvd_mul_of_coprime_add_one h)
  have hcast : 2 * ((p * q / 2 : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by
    exact_mod_cast hdvd
  have h2 := two_mul_alexanderℤ_torusLink_X h
  omega

variable (K : Type*) [Field K] [CharP K 2]

/-- On every standard torus knot grid over a field of characteristic two, `τ_K ≤ 0`. -/
theorem tau_torusLink_nonpos :
    ((isKnot_torusLink_iff p q).mpr h).tau K ≤ 0 := by
  rw [tau_torusLink]
  omega

/-- On the standard `(p + 1, q + 1)` torus knot grid over a field `K` of characteristic two, the
natural-number magnitude of `τ_K` equals `p * q / 2`. -/
theorem natAbs_tau_torusLink :
    (((isKnot_torusLink_iff p q).mpr h).tau K).natAbs = p * q / 2 := by
  rw [tau_torusLink, Int.natAbs_neg, Int.natAbs_natCast]

/-- On the standard `(p + 1, q + 1)` torus knot grid over a field `K` of characteristic two, the
integer absolute value `|τ_K|` equals `p * q / 2`. -/
theorem abs_tau_torusLink :
    |((isKnot_torusLink_iff p q).mpr h).tau K| = ((p * q / 2 : ℕ) : ℤ) := by
  rw [tau_torusLink, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

end TorusKnotTau

/-- For every `k : ℕ`, the standard `(2, 2k + 1)` torus link grid `torusLink 1 (2 * k)` represents
a knot. -/
@[simp]
theorem isKnot_torusLink_one_two_mul (k : ℕ) : (torusLink 1 (2 * k)).IsKnot := by
  rw [isKnot_torusLink_iff, Nat.mul_comm]
  exact (Nat.coprime_mul_right_add_right 2 1 k).mpr (Nat.coprime_one_right 2)

/-- For every `k : ℕ`, the standard `(2k + 1, 2)` torus link grid `torusLink (2 * k) 1` represents
a knot. -/
@[simp]
theorem isKnot_torusLink_two_mul_one (k : ℕ) : (torusLink (2 * k) 1).IsKnot := by
  rw [isKnot_torusLink_iff, Nat.mul_comm]
  exact ((Nat.coprime_mul_right_add_right 2 1 k).mpr (Nat.coprime_one_right 2)).symm

/-- Over a field `K` of characteristic two, the `(2, 2k + 1)` torus knot grid `torusLink 1 (2 * k)`
has `τ_K = -k`. -/
@[simp]
theorem tau_torusLink_one_two_mul (K : Type*) [Field K] [CharP K 2] (k : ℕ)
    (hG : (torusLink 1 (2 * k)).IsKnot) :
    hG.tau K = -(k : ℤ) := by
  rw [tau_torusLink hG K, one_mul, Nat.mul_div_right k Nat.zero_lt_two]

/-- Over a field `K` of characteristic two, the `(2k + 1, 2)` torus knot grid `torusLink (2 * k) 1`
has `τ_K = -k`. -/
@[simp]
theorem tau_torusLink_two_mul_one (K : Type*) [Field K] [CharP K 2] (k : ℕ)
    (hG : (torusLink (2 * k) 1).IsKnot) :
    hG.tau K = -(k : ℤ) := by
  rw [tau_torusLink hG K, mul_one, Nat.mul_div_right k Nat.zero_lt_two]

end TauCeti.GridDiagram

namespace TauCeti.GridLink

section TorusKnotTau

variable (K : Type*) [Field K] [CharP K 2] {p q : ℕ} (h : (p + 1).Coprime (q + 1))

/-- On the grid knot presented by `GridDiagram.torusLink p q` over a field `K` of characteristic
two, the natural-number magnitude of `τ_K` equals `p * q / 2`. -/
theorem natAbs_tau_toGridLink_torusLink :
    (((isKnot_toGridLink _).mpr ((GridDiagram.isKnot_torusLink_iff p q).mpr h)).tau K).natAbs =
      p * q / 2 := by
  rw [IsKnot.tau_toGridLink]
  exact GridDiagram.natAbs_tau_torusLink h K

/-- On the grid knot presented by `GridDiagram.torusLink p q` over a field `K` of characteristic
two, the integer absolute value `|τ_K|` equals `p * q / 2`. -/
theorem abs_tau_toGridLink_torusLink :
    |((isKnot_toGridLink _).mpr ((GridDiagram.isKnot_torusLink_iff p q).mpr h)).tau K| =
      ((p * q / 2 : ℕ) : ℤ) := by
  rw [IsKnot.tau_toGridLink]
  exact GridDiagram.abs_tau_torusLink h K

/-- Milnor unknotting upper-bound comparison with `|τ_K|`: for coprime `p + 1` and `q + 1` over a
field `K` of characteristic two, the unknotting number of `(GridDiagram.torusLink p q).toGridLink`
is bounded above by `|τ_K| = p * q / 2`. -/
theorem unknottingNumber_toGridLink_torusLink_le_natAbs_tau :
    (GridDiagram.torusLink p q).toGridLink.unknottingNumber ≤
      (((isKnot_toGridLink _).mpr
        ((GridDiagram.isKnot_torusLink_iff p q).mpr h)).tau K).natAbs := by
  rw [natAbs_tau_toGridLink_torusLink K h]
  exact unknottingNumber_toGridLink_torusLink_le p q h

end TorusKnotTau

/-- For every `k : ℕ`, the grid link `(GridDiagram.torusLink 1 (2 * k)).toGridLink` of the
`(2, 2k + 1)` torus link is a grid knot. -/
theorem isKnot_toGridLink_torusLink_one_two_mul (k : ℕ) :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink.IsKnot :=
  (isKnot_toGridLink _).mpr (GridDiagram.isKnot_torusLink_one_two_mul k)

/-- Over a field `K` of characteristic two, the `(2, 2k + 1)` torus grid knot has `τ_K = -k`. -/
theorem tau_toGridLink_torusLink_one_two_mul (K : Type*) [Field K] [CharP K 2] (k : ℕ)
    (hL : (GridDiagram.torusLink 1 (2 * k)).toGridLink.IsKnot) :
    hL.tau K = -(k : ℤ) := by
  rw [IsKnot.tau_toGridLink, GridDiagram.tau_torusLink_one_two_mul]

/-- Over a field `K` of characteristic two, the `(2, 2k + 1)` torus grid knot has `|τ_K| = k`. -/
theorem natAbs_tau_toGridLink_torusLink_one_two_mul (K : Type*) [Field K] [CharP K 2] (k : ℕ)
    (hL : (GridDiagram.torusLink 1 (2 * k)).toGridLink.IsKnot) :
    (hL.tau K).natAbs = k := by
  rw [tau_toGridLink_torusLink_one_two_mul K k hL, Int.natAbs_neg, Int.natAbs_natCast]

/-- On the `(2, 2k + 1)` torus grid knot over a field `K` of characteristic two, the grid
unknotting number is bounded above by `|τ_K| = k`. -/
theorem unknottingNumber_toGridLink_torusLink_one_two_mul_le_natAbs_tau
    (K : Type*) [Field K] [CharP K 2] (k : ℕ)
    (hL : (GridDiagram.torusLink 1 (2 * k)).toGridLink.IsKnot) :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink.unknottingNumber ≤ (hL.tau K).natAbs := by
  rw [natAbs_tau_toGridLink_torusLink_one_two_mul K k hL]
  exact unknottingNumber_toGridLink_torusLink_one_two_mul_le k

/-- Infinite separation of grid knots: the family `k ↦ (GridDiagram.torusLink 1 (2 * k)).toGridLink`
of `(2, 2k + 1)` torus grid knots is injective from `ℕ` into `GridLink`, so its members are
pairwise non-equivalent under arbitrary sequences of cyclic permutations, commutations, and
stabilizations. -/
theorem injective_toGridLink_torusLink_one_two_mul :
    Function.Injective (fun k : ℕ ↦ (GridDiagram.torusLink 1 (2 * k)).toGridLink) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k m h
  have hmoves : (GridDiagram.torusLink 1 (2 * k)).MovesTo (GridDiagram.torusLink 1 (2 * m)) :=
    (GridDiagram.toGridLink_eq_iff_movesTo _).mp h
  have htau := (GridDiagram.isKnot_torusLink_one_two_mul k).tau_eq_of_movesTo (ZMod 2)
    (GridDiagram.isKnot_torusLink_one_two_mul m) hmoves
  rw [GridDiagram.tau_torusLink_one_two_mul, GridDiagram.tau_torusLink_one_two_mul] at htau
  omega

/-- Two `(2, 2k + 1)` torus grid knots are equal in `GridLink` if and only if their parameters `k`
coincide. -/
@[simp]
theorem toGridLink_torusLink_one_two_mul_eq_iff {k m : ℕ} :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink =
      (GridDiagram.torusLink 1 (2 * m)).toGridLink ↔ k = m :=
  injective_toGridLink_torusLink_one_two_mul.eq_iff

/-- There are infinitely many pairwise non-equivalent grid knots in `{L : GridLink // L.IsKnot}`. -/
instance instInfiniteSubtypeIsKnot : Infinite {L : GridLink // L.IsKnot} :=
  Infinite.of_injective
    (fun k : ℕ ↦ ⟨(GridDiagram.torusLink 1 (2 * k)).toGridLink,
      isKnot_toGridLink_torusLink_one_two_mul k⟩)
    fun _ _ h ↦ injective_toGridLink_torusLink_one_two_mul (congrArg Subtype.val h)

/-- There are infinitely many pairwise non-equivalent grid links in `GridLink`. -/
instance instInfiniteGridLink : Infinite GridLink :=
  Infinite.of_injective _ injective_toGridLink_torusLink_one_two_mul

/-- The `(2, 2k + 1)` torus grid knot `(GridDiagram.torusLink 1 (2 * k)).toGridLink` equals `unknot`
if and only if `k = 0`. -/
@[simp]
theorem toGridLink_torusLink_one_two_mul_eq_unknot_iff {k : ℕ} :
    (GridDiagram.torusLink 1 (2 * k)).toGridLink = unknot ↔ k = 0 := by
  have hunknot : unknot = (GridDiagram.torusLink 1 (2 * 0)).toGridLink := by
    rw [mul_zero, GridDiagram.torusLink_zero_right, GridDiagram.toGridLink_unknot]
  rw [hunknot, toGridLink_torusLink_one_two_mul_eq_iff]

/-- The trefoil grid link `(GridDiagram.torusLink 1 2).toGridLink` is not equivalent to `unknot`
under grid moves. -/
theorem toGridLink_torusLink_one_two_ne_unknot :
    (GridDiagram.torusLink 1 2).toGridLink ≠ unknot := by
  simpa using toGridLink_torusLink_one_two_mul_eq_unknot_iff (k := 1) |>.not.mpr one_ne_zero

/-- The `5 × 5` trefoil grid link `(GridDiagram.torusLink 1 2).toGridLink` has exact grid
unknotting number `1`. -/
@[simp]
theorem unknottingNumber_toGridLink_torusLink_one_two :
    (GridDiagram.torusLink 1 2).toGridLink.unknottingNumber = 1 := by
  have hle : (GridDiagram.torusLink 1 2).toGridLink.unknottingNumber ≤ 1 := by
    simpa using unknottingNumber_toGridLink_torusLink_one_two_mul_le 1
  have hne : (GridDiagram.torusLink 1 2).toGridLink.unknottingNumber ≠ 0 :=
    unknottingNumber_eq_zero_iff.not.mpr toGridLink_torusLink_one_two_ne_unknot
  exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))

/-- The transposed `(3, 2)` trefoil grid link `(GridDiagram.torusLink 2 1).toGridLink` has exact
grid unknotting number `1`. -/
@[simp]
theorem unknottingNumber_toGridLink_torusLink_two_one :
    (GridDiagram.torusLink 2 1).toGridLink.unknottingNumber = 1 := by
  rw [unknottingNumber_toGridLink_torusLink_comm, unknottingNumber_toGridLink_torusLink_one_two]

/-- Consecutive `(2, 2k + 1)` torus grid knots `(GridDiagram.torusLink 1 (2 * (k + 1))).toGridLink`
and `(GridDiagram.torusLink 1 (2 * k)).toGridLink` have exact Gordian distance `1`. -/
theorem gordianEdist_toGridLink_torusLink_one_two_mul_succ (k : ℕ) :
    gordianEdist (GridDiagram.torusLink 1 (2 * (k + 1))).toGridLink
      (GridDiagram.torusLink 1 (2 * k)).toGridLink = 1 := by
  exact gordianEdist_eq_one_iff.mpr
    ⟨toGridLink_torusLink_one_two_mul_eq_iff.not.mpr (Nat.succ_ne_self k),
      isCrossingChange_toGridLink_torusLink_one_add_two (2 * k)⟩

/-- Consecutive `(2k + 1, 2)` torus grid knots `(GridDiagram.torusLink (2 * (k + 1)) 1).toGridLink`
and `(GridDiagram.torusLink (2 * k) 1).toGridLink` have exact Gordian distance `1`. -/
theorem gordianEdist_toGridLink_torusLink_two_mul_succ_one (k : ℕ) :
    gordianEdist (GridDiagram.torusLink (2 * (k + 1)) 1).toGridLink
      (GridDiagram.torusLink (2 * k) 1).toGridLink = 1 := by
  rw [gordianEdist_toGridLink_torusLink_comm]
  exact gordianEdist_toGridLink_torusLink_one_two_mul_succ k

/-- Any two `(2, 2k + 1)` torus grid knots have finite Gordian distance bounded above by
`|k - m|`. -/
theorem gordianEdist_toGridLink_torusLink_one_two_mul_le (k m : ℕ) :
    gordianEdist (GridDiagram.torusLink 1 (2 * k)).toGridLink
      (GridDiagram.torusLink 1 (2 * m)).toGridLink ≤ ((k : ℤ) - m).natAbs := by
  have aux : ∀ (a d : ℕ),
      gordianEdist (GridDiagram.torusLink 1 (2 * (a + d))).toGridLink
        (GridDiagram.torusLink 1 (2 * a)).toGridLink ≤ d := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        gordianEdist (GridDiagram.torusLink 1 (2 * (a + d + 1))).toGridLink
            (GridDiagram.torusLink 1 (2 * a)).toGridLink ≤
          gordianEdist (GridDiagram.torusLink 1 (2 * (a + d + 1))).toGridLink
              (GridDiagram.torusLink 1 (2 * (a + d))).toGridLink +
            gordianEdist (GridDiagram.torusLink 1 (2 * (a + d))).toGridLink
              (GridDiagram.torusLink 1 (2 * a)).toGridLink :=
          gordianEdist_triangle _ _ _
        _ ≤ 1 + (d : ℕ∞) :=
          add_le_add (gordianEdist_toGridLink_torusLink_one_two_mul_succ (a + d)).le ih
        _ = ((d + 1 : ℕ) : ℕ∞) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm]
  rcases le_total m k with hmk | hkm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have hd : ((m + d : ℕ) : ℤ) - m = d := by omega
    rw [hd, Int.natAbs_natCast]
    exact aux m d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hd : (k : ℤ) - ((k + d : ℕ) : ℤ) = -(d : ℤ) := by omega
    rw [gordianEdist_comm, hd, Int.natAbs_neg, Int.natAbs_natCast]
    exact aux k d

end TauCeti.GridLink

/-! ### Stabilization factor regularity and Seifert-matrix Alexander comparison -/

namespace LaurentPolynomial

/-- Over any nontrivial ring `R`, `1 - T n` is nonzero in `R[T;T⁻¹]` whenever `n ≠ 0`. -/
theorem one_sub_T_ne_zero {R : Type*} [Ring R] [Nontrivial R] {n : ℤ} (hn : n ≠ 0) :
    (1 - T n : R[T;T⁻¹]) ≠ 0 := by
  rw [← T_zero]
  exact T_sub_T_ne_zero hn.symm

/-- Over any nontrivial ring `R`, the fully blocked stabilization factor `1 - T (-2)` is nonzero in
`R[T;T⁻¹]`. -/
theorem one_sub_T_neg_two_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    (1 - T (-2) : R[T;T⁻¹]) ≠ 0 :=
  one_sub_T_ne_zero (by decide)

/-- Over an integral domain `R`, every power `(1 - T n) ^ k` with `n ≠ 0` is nonzero in
`R[T;T⁻¹]`. -/
theorem one_sub_T_pow_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℤ} (hn : n ≠ 0)
    (k : ℕ) : (1 - T n : R[T;T⁻¹]) ^ k ≠ 0 :=
  pow_ne_zero k (one_sub_T_ne_zero hn)

/-- Over an integral domain `R`, every stabilization power `(1 - T (-2)) ^ k` is nonzero in
`R[T;T⁻¹]`. -/
theorem one_sub_T_neg_two_pow_ne_zero {R : Type*} [CommRing R] [IsDomain R] (k : ℕ) :
    (1 - T (-2) : R[T;T⁻¹]) ^ k ≠ 0 :=
  pow_ne_zero k one_sub_T_neg_two_ne_zero

/-- Left-cancellation of `(1 - T n) ^ k` (`n ≠ 0`) in `R[T;T⁻¹]` over an integral domain `R`. -/
theorem mul_right_inj_of_one_sub_T_pow {R : Type*} [CommRing R] [IsDomain R] {n : ℤ}
    (hn : n ≠ 0) (k : ℕ) {P Q : R[T;T⁻¹]} :
    (1 - T n) ^ k * P = (1 - T n) ^ k * Q ↔ P = Q :=
  mul_right_inj' (one_sub_T_pow_ne_zero hn k)

/-- Left-cancellation of the stabilization power `(1 - T (-2)) ^ k` in `R[T;T⁻¹]` over an integral
domain `R`. -/
theorem mul_right_inj_of_one_sub_T_neg_two_pow {R : Type*} [CommRing R] [IsDomain R] (k : ℕ)
    {P Q : R[T;T⁻¹]} :
    (1 - T (-2)) ^ k * P = (1 - T (-2)) ^ k * Q ↔ P = Q :=
  mul_right_inj' (one_sub_T_neg_two_pow_ne_zero k)

end LaurentPolynomial

namespace TauCeti.KnotTheory

/-- Applying the variable-doubling homomorphism `T m ↦ T (2 * m)` (`AddMonoidHom.mulRight 2`) to
the Seifert-matrix Alexander polynomial of the trefoil yields `T 2 - 1 + T (-2)`. -/
theorem mapDomainAlgHom_mulRight_two_alexander_trefoilSeifertMatrix :
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
        (alexander trefoilSeifertMatrix) =
      T 2 - 1 + T (-2) := by
  rw [alexander_trefoilSeifertMatrix, map_add, map_sub, map_one,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

/-- Applying the variable-doubling homomorphism `T m ↦ T (2 * m)` (`AddMonoidHom.mulRight 2`) to
the Seifert-matrix Alexander polynomial of the figure-eight knot yields `-T 2 + 3 - T (-2)`. -/
theorem mapDomainAlgHom_mulRight_two_alexander_figureEightSeifertMatrix :
    AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
        (alexander figureEightSeifertMatrix) =
      -T 2 + 3 - T (-2) := by
  rw [alexander_figureEightSeifertMatrix, map_sub, map_add, map_neg, map_ofNat,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T,
    LaurentPolynomial.mapDomainAlgHom_mulRight_T]
  norm_num

end TauCeti.KnotTheory

namespace TauCeti.OddComponentGridDiagram

/-- The graded Euler characteristic of fully blocked homology on the `5 × 5` trefoil grid
`GridDiagram.torusLink 1 2` equals `(1 - T (-2)) ^ 4` times the variable-doubled Seifert-matrix
Alexander polynomial of the trefoil. -/
theorem gradedHomologyEulerChar_torusLink_one_two_eq_mul_alexander :
    (GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram).gradedHomologyEulerChar =
      (1 - T (-2)) ^ 4 *
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
          (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix) := by
  rw [gradedHomologyEulerChar_torusLink_one_two,
    TauCeti.KnotTheory.mapDomainAlgHom_mulRight_two_alexander_trefoilSeifertMatrix]

/-- Uniqueness of the stabilization cofactor for the `5 × 5` trefoil grid: a Laurent polynomial
`P` satisfies `gradedHomologyEulerChar = (1 - T (-2)) ^ 4 * P` if and only if `P` is the
variable-doubled Seifert-matrix Alexander polynomial of the trefoil. -/
theorem gradedHomologyEulerChar_torusLink_one_two_eq_mul_iff (P : ℤ[T;T⁻¹]) :
    (GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram).gradedHomologyEulerChar =
        (1 - T (-2)) ^ 4 * P ↔
      P = AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
        (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.trefoilSeifertMatrix) := by
  rw [gradedHomologyEulerChar_torusLink_one_two_eq_mul_alexander,
    LaurentPolynomial.mul_right_inj_of_one_sub_T_neg_two_pow, eq_comm]

/-- The graded Euler characteristic of fully blocked homology on the `6 × 6` figure-eight grid
`GridDiagram.figureEight` equals `(1 - T (-2)) ^ 5` times the variable-doubled Seifert-matrix
Alexander polynomial of the figure-eight knot. -/
theorem gradedHomologyEulerChar_figureEight_eq_mul_alexander :
    (GridDiagram.isKnot_figureEight.toOddComponentGridDiagram).gradedHomologyEulerChar =
      (1 - T (-2)) ^ 5 *
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
          (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix) := by
  rw [gradedHomologyEulerChar_figureEight,
    TauCeti.KnotTheory.mapDomainAlgHom_mulRight_two_alexander_figureEightSeifertMatrix]

/-- Uniqueness of the stabilization cofactor for the `6 × 6` figure-eight grid: a Laurent
polynomial `P` satisfies `gradedHomologyEulerChar = (1 - T (-2)) ^ 5 * P` if and only if `P` is
the variable-doubled Seifert-matrix Alexander polynomial of the figure-eight knot. -/
theorem gradedHomologyEulerChar_figureEight_eq_mul_iff (P : ℤ[T;T⁻¹]) :
    (GridDiagram.isKnot_figureEight.toOddComponentGridDiagram).gradedHomologyEulerChar =
        (1 - T (-2)) ^ 5 * P ↔
      P = AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight 2)
        (TauCeti.KnotTheory.alexander TauCeti.KnotTheory.figureEightSeifertMatrix) := by
  rw [gradedHomologyEulerChar_figureEight_eq_mul_alexander,
    LaurentPolynomial.mul_right_inj_of_one_sub_T_neg_two_pow, eq_comm]

end TauCeti.OddComponentGridDiagram
